//! Zero-allocation concrete scan evaluator for `ScanMachine`.

use crate::ir::{
    Expr, ObligationId, ScanMachine, Val, eval_binary_total, eval_cast_total, eval_unary_total,
};

/// Mutable concrete state of a `ScanMachine` across scans.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MachineState {
    pub state: Vec<Val>,
    pub outputs: Vec<Val>,
    pub scan_index: i32,
}

impl MachineState {
    pub fn cold_start(machine: &ScanMachine) -> Self {
        Self {
            state: machine.state.iter().map(|s| s.init).collect(),
            outputs: machine.outputs.iter().map(|o| o.default).collect(),
            scan_index: 0,
        }
    }

    /// Reset to cold-start state in place (zero allocations).
    pub fn reset_cold_start(&mut self, machine: &ScanMachine) {
        self.state.clear();
        self.state.extend(machine.state.iter().map(|s| s.init));
        self.outputs.clear();
        self.outputs
            .extend(machine.outputs.iter().map(|o| o.default));
        self.scan_index = 0;
    }

    /// Apply a `PowerCycle` fault immediately before scan `k >= 1`:
    /// resets all non-retained, non-observer state slots and all outputs to defaults.
    pub fn apply_power_cycle(&mut self, machine: &ScanMachine) {
        for (slot, val) in machine.state.iter().zip(self.state.iter_mut()) {
            if !slot.retain && !slot.observer {
                *val = slot.init;
            }
        }
        for (port, val) in machine.outputs.iter().zip(self.outputs.iter_mut()) {
            *val = port.default;
        }
    }
}

/// Reusable scratch buffers for zero-allocation scan evaluation.
#[derive(Debug, Clone)]
pub struct EvalWorkspace {
    node_vals: Vec<Val>,
    next_state: Vec<Val>,
    next_outputs: Vec<Val>,
    violated: Vec<ObligationId>,
}

impl EvalWorkspace {
    pub fn new(machine: &ScanMachine) -> Self {
        Self {
            node_vals: vec![Val::Bool(false); machine.nodes.len()],
            next_state: vec![Val::Bool(false); machine.state.len()],
            next_outputs: vec![Val::Bool(false); machine.outputs.len()],
            violated: Vec::with_capacity(machine.obligations.len()),
        }
    }

    /// Execute one scan `Step(s, x, dt) -> s'` in place with zero heap allocations.
    ///
    /// Returns the slice of `ObligationId`s violated on this scan.
    pub fn step(
        &mut self,
        machine: &ScanMachine,
        cur: &mut MachineState,
        inputs: &[Val],
        dt_ms: i32,
        power_cycle: bool,
    ) -> &[ObligationId] {
        debug_assert_eq!(inputs.len(), machine.inputs.len());
        debug_assert_eq!(cur.state.len(), machine.state.len());
        debug_assert_eq!(cur.outputs.len(), machine.outputs.len());
        debug_assert!(dt_ms >= 1, "dt_ms must be >= 1, got {dt_ms}");
        debug_assert!(
            !(power_cycle && cur.scan_index == 0),
            "PowerCycle is only valid on scan_index >= 1"
        );

        let power_cycled = if power_cycle && cur.scan_index >= 1 {
            cur.apply_power_cycle(machine);
            true
        } else {
            false
        };

        let scan_index = cur.scan_index;

        // Single linear pass over the topologically sorted SSA DAG.
        for (idx, expr) in machine.nodes.iter().enumerate() {
            let v = match *expr {
                Expr::Const(c) => c,
                Expr::Input(id) => inputs[id.0 as usize],
                Expr::State(id) => cur.state[id.0 as usize],
                Expr::OutputPrev(id) => cur.outputs[id.0 as usize],
                Expr::Dt => Val::I32(dt_ms),
                Expr::ScanIndex => Val::I32(scan_index),
                Expr::PowerCycled => Val::Bool(power_cycled),
                Expr::Unary { op, arg } => eval_unary_total(op, self.node_vals[arg.0 as usize]),
                Expr::Binary { op, lhs, rhs } => eval_binary_total(
                    op,
                    self.node_vals[lhs.0 as usize],
                    self.node_vals[rhs.0 as usize],
                ),
                Expr::Cast { arg, target } => {
                    eval_cast_total(self.node_vals[arg.0 as usize], target)
                }
                Expr::Ite {
                    cond,
                    then_val,
                    else_val,
                } => {
                    if self.node_vals[cond.0 as usize].as_bool() {
                        self.node_vals[then_val.0 as usize]
                    } else {
                        self.node_vals[else_val.0 as usize]
                    }
                }
            };
            self.node_vals[idx] = v;
        }

        for (i, &nid) in machine.next_state.iter().enumerate() {
            self.next_state[i] = self.node_vals[nid.0 as usize];
        }
        for (i, &nid) in machine.next_outputs.iter().enumerate() {
            self.next_outputs[i] = self.node_vals[nid.0 as usize];
        }

        cur.state.copy_from_slice(&self.next_state);
        cur.outputs.copy_from_slice(&self.next_outputs);
        cur.scan_index = cur.scan_index.saturating_add(1);

        self.violated.clear();
        for ob in &machine.obligations {
            let g = self.node_vals[ob.guard.0 as usize].as_bool();
            let c = self.node_vals[ob.cond.0 as usize].as_bool();
            if g && !c {
                self.violated.push(ob.id);
            }
        }

        &self.violated
    }

    /// Inspect the last evaluated value of any DAG node (e.g., for coverage or debugging).
    #[inline]
    pub fn node_val(&self, id: crate::ir::NodeId) -> Val {
        self.node_vals[id.0 as usize]
    }

    /// Inspect the obligations violated on the most recently evaluated scan (zero allocations).
    #[inline]
    pub fn violated(&self) -> &[ObligationId] {
        &self.violated
    }

    /// Returns `true` iff all `[[assume]]` predicates held on the most recently evaluated scan.
    #[inline]
    pub fn assumes_hold(&self, machine: &ScanMachine) -> bool {
        machine
            .assumes
            .iter()
            .all(|a| self.node_vals[a.cond.0 as usize].as_bool())
    }
}
