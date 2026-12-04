//! Deterministic seeded physical fault fuzzer with coverage-guided corpus.

use std::collections::BTreeSet;
use std::time::Instant;

use crate::eval::{EvalWorkspace, MachineState};
use crate::ir::{Expr, ObligationId, ScanMachine, Type, Val};
use crate::smt::{Counterexample, ScanStep};

const CORPUS_CAP: usize = 256;
const ASSUME_RETRIES: usize = 16;

/// Zero-dependency deterministic Xoshiro256** PRNG seeded via SplitMix64.
#[derive(Debug, Clone)]
pub struct Rng {
    s: [u64; 4],
}

impl Rng {
    pub fn new(seed: u64) -> Self {
        let mut sm = seed;
        let mut next_sm = || {
            sm = sm.wrapping_add(0x9e3779b97f4a7c15);
            let mut z = sm;
            z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
            z ^ (z >> 31)
        };
        Self {
            s: [next_sm(), next_sm(), next_sm(), next_sm()],
        }
    }

    #[inline]
    pub fn next_u64(&mut self) -> u64 {
        let result = self.s[1].wrapping_mul(5).rotate_left(7).wrapping_mul(9);
        let t = self.s[1] << 17;
        self.s[2] ^= self.s[0];
        self.s[3] ^= self.s[1];
        self.s[1] ^= self.s[2];
        self.s[0] ^= self.s[3];
        self.s[2] ^= t;
        self.s[3] = self.s[3].rotate_left(45);
        result
    }

    #[inline]
    pub fn next_usize(&mut self, bound: usize) -> usize {
        if bound <= 1 {
            0
        } else {
            (self.next_u64() % (bound as u64)) as usize
        }
    }

    #[inline]
    pub fn next_bool(&mut self) -> bool {
        (self.next_u64() & 1) == 1
    }

    #[inline]
    pub fn chance(&mut self, num: u64, den: u64) -> bool {
        (self.next_u64() % den) < num
    }

    #[inline]
    pub fn range_i32(&mut self, lo: i32, hi_inclusive: i32) -> i32 {
        if lo >= hi_inclusive {
            return lo;
        }
        let span = (hi_inclusive as i64 - lo as i64 + 1) as u64;
        (lo as i64 + (self.next_u64() % span) as i64) as i32
    }
}

#[derive(Debug, Clone)]
pub struct FuzzConfig {
    pub seed: u64,
    pub max_traces: usize,
    pub max_seconds: Option<f64>,
    pub max_scans: usize,
    pub dt_min: i32,
    pub dt_max: i32,
    pub max_power_cycles: usize,
    pub stuck_at_ports: Vec<usize>,
    pub bounce_ports: Vec<usize>,
}

impl Default for FuzzConfig {
    fn default() -> Self {
        Self {
            seed: 0,
            max_traces: 5000,
            max_seconds: None,
            max_scans: 100,
            dt_min: 10,
            dt_max: 10,
            max_power_cycles: 0,
            stuck_at_ports: Vec::new(),
            bounce_ports: Vec::new(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RawStep {
    pub dt_ms: i32,
    pub power_cycle: bool,
    pub inputs: Vec<Val>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FuzzStatus {
    Pass,
    Counterexample,
    AssumesUnsatisfiable,
}

#[derive(Debug, Clone)]
pub struct FuzzResult {
    pub status: FuzzStatus,
    pub seed: u64,
    pub traces_run: usize,
    pub rejected_traces: usize,
    pub coverage_hits: usize,
    pub coverage_total: usize,
    pub warnings: Vec<String>,
    pub counterexample: Option<Counterexample>,
}

/// Per-width scraped boundary value pools (`0, 1, -1, MIN, MAX`, plus `c - 1, c, c + 1` from DAG).
struct BoundaryPools {
    i16_vals: Vec<i16>,
    u16_vals: Vec<u16>,
    i32_vals: Vec<i32>,
    u32_vals: Vec<u32>,
}

impl BoundaryPools {
    fn from_machine(machine: &ScanMachine) -> Self {
        let mut s_i16 = BTreeSet::from([0i16, 1, -1, i16::MIN, i16::MAX]);
        let mut s_u16 = BTreeSet::from([0u16, 1, u16::MAX]);
        let mut s_i32 = BTreeSet::from([0i32, 1, -1, i32::MIN, i32::MAX]);
        let mut s_u32 = BTreeSet::from([0u32, 1, u32::MAX]);

        for expr in &machine.nodes {
            if let Expr::Const(v) = *expr {
                match v {
                    Val::I16(c) => {
                        s_i16.insert(c.saturating_sub(1));
                        s_i16.insert(c);
                        s_i16.insert(c.saturating_add(1));
                    }
                    Val::U16(c) => {
                        s_u16.insert(c.saturating_sub(1));
                        s_u16.insert(c);
                        s_u16.insert(c.saturating_add(1));
                    }
                    Val::I32(c) => {
                        s_i32.insert(c.saturating_sub(1));
                        s_i32.insert(c);
                        s_i32.insert(c.saturating_add(1));
                    }
                    Val::U32(c) => {
                        s_u32.insert(c.saturating_sub(1));
                        s_u32.insert(c);
                        s_u32.insert(c.saturating_add(1));
                    }
                    Val::Bool(_) | Val::Enum(_, _) => {}
                }
            }
        }

        Self {
            i16_vals: s_i16.into_iter().collect(),
            u16_vals: s_u16.into_iter().collect(),
            i32_vals: s_i32.into_iter().collect(),
            u32_vals: s_u32.into_iter().collect(),
        }
    }

    fn sample_val(&self, ty: Type, machine: &ScanMachine, rng: &mut Rng) -> Val {
        match ty {
            Type::Bool => Val::Bool(rng.next_bool()),
            Type::Enum(eid) => {
                let count = machine.enums[eid.0 as usize].variant_count() as usize;
                Val::Enum(eid, rng.next_usize(count) as u32)
            }
            Type::I16 => {
                if rng.chance(7, 10) {
                    Val::I16(self.i16_vals[rng.next_usize(self.i16_vals.len())])
                } else {
                    Val::I16(rng.next_u64() as i16)
                }
            }
            Type::U16 => {
                if rng.chance(7, 10) {
                    Val::U16(self.u16_vals[rng.next_usize(self.u16_vals.len())])
                } else {
                    Val::U16(rng.next_u64() as u16)
                }
            }
            Type::I32 => {
                if rng.chance(7, 10) {
                    Val::I32(self.i32_vals[rng.next_usize(self.i32_vals.len())])
                } else {
                    Val::I32(rng.next_u64() as i32)
                }
            }
            Type::U32 => {
                if rng.chance(7, 10) {
                    Val::U32(self.u32_vals[rng.next_usize(self.u32_vals.len())])
                } else {
                    Val::U32(rng.next_u64() as u32)
                }
            }
        }
    }
}

/// Bitset coverage tracker over `ScanMachine` branch guards, enums, timer expiries, and power cycles.
struct CoverageTracker {
    ite_conds: Vec<crate::ir::NodeId>,
    enum_states: Vec<(usize, u32)>,
    timer_qs: Vec<usize>,
    bits: Vec<u64>,
    total_bits: usize,
    hits: usize,
}

impl CoverageTracker {
    fn new(machine: &ScanMachine) -> Self {
        let mut ite_conds = Vec::new();
        for expr in &machine.nodes {
            if let Expr::Ite { cond, .. } = *expr {
                ite_conds.push(cond);
            }
        }
        let mut enum_states = Vec::new();
        let mut timer_qs = Vec::new();
        for (i, slot) in machine.state.iter().enumerate() {
            if slot.observer {
                continue;
            }
            if let Type::Enum(eid) = slot.ty {
                enum_states.push((i, machine.enums[eid.0 as usize].variant_count()));
            } else if slot.name.ends_with(".q") && slot.ty == Type::Bool {
                timer_qs.push(i);
            }
        }
        let enum_bits: usize = enum_states.iter().map(|&(_, c)| c as usize).sum();
        let total_bits = ite_conds.len() * 2 + enum_bits + timer_qs.len() * 2 + 1;
        let words = total_bits.div_ceil(64).max(1);
        Self {
            ite_conds,
            enum_states,
            timer_qs,
            bits: vec![0u64; words],
            total_bits,
            hits: 0,
        }
    }

    #[inline]
    fn set_bit(&mut self, idx: usize) -> bool {
        let w = idx / 64;
        let mask = 1u64 << (idx % 64);
        if (self.bits[w] & mask) == 0 {
            self.bits[w] |= mask;
            self.hits += 1;
            true
        } else {
            false
        }
    }

    fn record(&mut self, ws: &EvalWorkspace, st: &MachineState, power_cycled: bool) -> bool {
        let mut new_cov = false;
        let mut offset = 0;

        for i in 0..self.ite_conds.len() {
            let cond_id = self.ite_conds[i];
            let b = ws.node_val(cond_id).as_bool();
            let bit = offset + if b { 1 } else { 0 };
            if self.set_bit(bit) {
                new_cov = true;
            }
            offset += 2;
        }
        for i in 0..self.enum_states.len() {
            let (slot_idx, count) = self.enum_states[i];
            if let Val::Enum(_, v) = st.state[slot_idx] {
                if v < count && self.set_bit(offset + v as usize) {
                    new_cov = true;
                }
            }
            offset += count as usize;
        }
        for i in 0..self.timer_qs.len() {
            let slot_idx = self.timer_qs[i];
            let b = st.state[slot_idx].as_bool();
            if self.set_bit(offset + if b { 1 } else { 0 }) {
                new_cov = true;
            }
            offset += 2;
        }
        if power_cycled && self.set_bit(offset) {
            new_cov = true;
        }
        new_cov
    }
}

/// Run the deterministic seeded physical fault fuzzer on `machine`.
pub fn run_fuzzer(machine: &ScanMachine, cfg: &FuzzConfig) -> FuzzResult {
    let mut rng = Rng::new(cfg.seed);
    let pools = BoundaryPools::from_machine(machine);
    let mut cov = CoverageTracker::new(machine);
    let mut corpus: Vec<Vec<RawStep>> = Vec::with_capacity(CORPUS_CAP);

    let mut cur_state = MachineState::cold_start(machine);
    let mut saved_state = cur_state.clone();
    let mut ws = EvalWorkspace::new(machine);

    let start_time = Instant::now();
    let mut traces_run = 0usize;
    let mut rejected_traces = 0usize;
    let initial_check_window = cfg.max_traces.min(200).max(1);

    let bool_inputs: Vec<usize> = machine
        .inputs
        .iter()
        .enumerate()
        .filter(|(_, p)| p.ty == Type::Bool)
        .map(|(i, _)| i)
        .collect();

    loop {
        if let Some(secs) = cfg.max_seconds {
            if start_time.elapsed().as_secs_f64() >= secs {
                break;
            }
        } else if traces_run >= cfg.max_traces {
            break;
        }

        // Generate or mutate a candidate trace
        let mut trace = if !corpus.is_empty() && rng.chance(1, 2) {
            let idx = rng.next_usize(corpus.len());
            mutate_trace(&corpus[idx], machine, cfg, &pools, &bool_inputs, &mut rng)
        } else {
            generate_trace(machine, cfg, &pools, &bool_inputs, &mut rng)
        };

        // Execute trace with 16-retry [[assume]] rejection sampling (relaxing conflicting faults on retry).
        cur_state.reset_cold_start(machine);
        let mut trace_valid = true;
        let mut trace_new_cov = false;
        let mut failing: Option<(usize, Vec<ObligationId>)> = None;

        for k in 0..trace.len() {
            if machine.assumes.is_empty() {
                let _ = ws.step(
                    machine,
                    &mut cur_state,
                    &trace[k].inputs,
                    trace[k].dt_ms,
                    trace[k].power_cycle,
                );
                if cov.record(&ws, &cur_state, trace[k].power_cycle) {
                    trace_new_cov = true;
                }
                if !ws.violated().is_empty() {
                    failing = Some((k, ws.violated().to_vec()));
                    break;
                }
            } else {
                saved_state.state.copy_from_slice(&cur_state.state);
                saved_state.outputs.copy_from_slice(&cur_state.outputs);
                saved_state.scan_index = cur_state.scan_index;

                let mut accepted = false;
                let mut found_viols: Vec<ObligationId> = Vec::new();

                for attempt in 0..=ASSUME_RETRIES {
                    if attempt > 0 {
                        // Restore pre-scan state and sample fresh inputs (relaxing any conflicting stuck/bounce fault!).
                        cur_state.state.copy_from_slice(&saved_state.state);
                        cur_state.outputs.copy_from_slice(&saved_state.outputs);
                        cur_state.scan_index = saved_state.scan_index;
                        for (pi, port) in machine.inputs.iter().enumerate() {
                            trace[k].inputs[pi] = pools.sample_val(port.ty, machine, &mut rng);
                        }
                        if attempt > ASSUME_RETRIES / 2 {
                            // Also relax dt_ms / power_cycle in case [[assume]] references them
                            trace[k].dt_ms = sample_dt(cfg, &mut rng);
                            if k >= 1 && trace[k].power_cycle {
                                trace[k].power_cycle = false;
                            }
                        }
                    }

                    let _ = ws.step(
                        machine,
                        &mut cur_state,
                        &trace[k].inputs,
                        trace[k].dt_ms,
                        trace[k].power_cycle,
                    );
                    if ws.assumes_hold(machine) {
                        accepted = true;
                        if !ws.violated().is_empty() {
                            found_viols = ws.violated().to_vec();
                        }
                        break;
                    }
                }

                if !accepted {
                    trace_valid = false;
                    break;
                }
                if cov.record(&ws, &cur_state, trace[k].power_cycle) {
                    trace_new_cov = true;
                }
                if !found_viols.is_empty() {
                    failing = Some((k, found_viols));
                    break;
                }
            }
        }

        traces_run += 1;
        if !trace_valid {
            rejected_traces += 1;
            if traces_run == initial_check_window && rejected_traces == traces_run {
                return FuzzResult {
                    status: FuzzStatus::AssumesUnsatisfiable,
                    seed: cfg.seed,
                    traces_run,
                    rejected_traces,
                    coverage_hits: cov.hits,
                    coverage_total: cov.total_bits,
                    warnings: vec![format!(
                        "100% of initial {traces_run} traces failed [[assume]] constraints"
                    )],
                    counterexample: None,
                };
            }
            continue;
        }

        if let Some((fail_k, viols)) = failing {
            trace.truncate(fail_k + 1);
            let cex = build_counterexample(machine, &trace, fail_k, viols);
            let warnings = rejection_warnings(traces_run, rejected_traces);
            return FuzzResult {
                status: FuzzStatus::Counterexample,
                seed: cfg.seed,
                traces_run,
                rejected_traces,
                coverage_hits: cov.hits,
                coverage_total: cov.total_bits,
                warnings,
                counterexample: Some(cex),
            };
        }

        if trace_new_cov && corpus.len() < CORPUS_CAP {
            corpus.push(trace);
        }
    }

    FuzzResult {
        status: FuzzStatus::Pass,
        seed: cfg.seed,
        traces_run,
        rejected_traces,
        coverage_hits: cov.hits,
        coverage_total: cov.total_bits,
        warnings: rejection_warnings(traces_run, rejected_traces),
        counterexample: None,
    }
}

fn rejection_warnings(traces_run: usize, rejected: usize) -> Vec<String> {
    if traces_run > 0 && rejected * 100 > traces_run * 95 {
        vec![format!(
            "{rejected}/{traces_run} ({:.1}%) traces rejected by [[assume]] constraints",
            (rejected as f64 / traces_run as f64) * 100.0
        )]
    } else {
        Vec::new()
    }
}

fn sample_dt(cfg: &FuzzConfig, rng: &mut Rng) -> i32 {
    if cfg.dt_min == cfg.dt_max {
        cfg.dt_min
    } else if rng.chance(1, 2) {
        // Heavily bias boundary jitter values
        if rng.next_bool() {
            cfg.dt_min
        } else {
            cfg.dt_max
        }
    } else {
        rng.range_i32(cfg.dt_min, cfg.dt_max)
    }
}

fn generate_trace(
    machine: &ScanMachine,
    cfg: &FuzzConfig,
    pools: &BoundaryPools,
    bool_inputs: &[usize],
    rng: &mut Rng,
) -> Vec<RawStep> {
    let max_s = cfg.max_scans.max(1);
    let len = rng.range_i32(1, max_s as i32) as usize;
    let n_in = machine.inputs.len();

    // Per-port piecewise-constant run-length holds (1..=60 scans) so multi-scan timers expire!
    let mut cur_vals: Vec<Val> = machine
        .inputs
        .iter()
        .map(|p| pools.sample_val(p.ty, machine, rng))
        .collect();
    let mut hold_rem: Vec<usize> = (0..n_in)
        .map(|_| rng.range_i32(1, 60.min(max_s as i32).max(1)) as usize)
        .collect();

    let mut steps = Vec::with_capacity(len);
    for _ in 0..len {
        let mut inputs = Vec::with_capacity(n_in);
        for pi in 0..n_in {
            if hold_rem[pi] == 0 {
                cur_vals[pi] = pools.sample_val(machine.inputs[pi].ty, machine, rng);
                hold_rem[pi] = rng.range_i32(1, 60.min(max_s as i32).max(1)) as usize;
            }
            hold_rem[pi] -= 1;
            inputs.push(cur_vals[pi]);
        }
        steps.push(RawStep {
            dt_ms: sample_dt(cfg, rng),
            power_cycle: false,
            inputs,
        });
    }

    // Inject structured physical faults:
    // 1. Stuck-at sensor freeze
    let stuck_candidates = if !cfg.stuck_at_ports.is_empty() {
        &cfg.stuck_at_ports[..]
    } else {
        &[]
    };
    if n_in > 0 && rng.chance(1, 3) {
        let port_idx = if !stuck_candidates.is_empty() {
            stuck_candidates[rng.next_usize(stuck_candidates.len())]
        } else {
            rng.next_usize(n_in)
        };
        let start = rng.next_usize(len);
        let frozen_val = pools.sample_val(machine.inputs[port_idx].ty, machine, rng);
        for step in &mut steps[start..] {
            step.inputs[port_idx] = frozen_val;
        }
    }

    // 2. Contact bounce burst (1..=4 scans rapid toggling on a bool input)
    let bounce_candidates = if !cfg.bounce_ports.is_empty() {
        &cfg.bounce_ports[..]
    } else {
        &bool_inputs[..]
    };
    if !bounce_candidates.is_empty() && rng.chance(1, 3) {
        let port_idx = bounce_candidates[rng.next_usize(bounce_candidates.len())];
        let start = rng.next_usize(len);
        let burst_len = rng.range_i32(1, 4) as usize;
        let mut val = rng.next_bool();
        for step in steps.iter_mut().skip(start).take(burst_len) {
            step.inputs[port_idx] = Val::Bool(val);
            val = !val;
        }
    }

    // 3. PowerCycle faults within budget (only at scan >= 1)
    if cfg.max_power_cycles > 0 && len > 1 && rng.chance(2, 3) {
        let num_pwr = rng.range_i32(1, cfg.max_power_cycles.min(len - 1) as i32) as usize;
        for _ in 0..num_pwr {
            let k = 1 + rng.next_usize(len - 1);
            steps[k].power_cycle = true;
        }
    }

    steps
}

fn mutate_trace(
    base: &[RawStep],
    machine: &ScanMachine,
    cfg: &FuzzConfig,
    pools: &BoundaryPools,
    bool_inputs: &[usize],
    rng: &mut Rng,
) -> Vec<RawStep> {
    let mut trace = base.to_vec();
    if trace.is_empty() {
        return generate_trace(machine, cfg, pools, bool_inputs, rng);
    }
    let n_in = machine.inputs.len();
    let op = rng.next_usize(5);

    match op {
        0 if n_in > 0 => {
            // Hold a random port at a boundary value over a sub-span (great for cracking timers)
            let pi = rng.next_usize(n_in);
            let start = rng.next_usize(trace.len());
            let span = rng.range_i32(1, 30) as usize;
            let val = pools.sample_val(machine.inputs[pi].ty, machine, rng);
            for s in trace.iter_mut().skip(start).take(span) {
                s.inputs[pi] = val;
            }
        }
        1 if trace.len() < cfg.max_scans => {
            // Extend trace by repeating/appending a few scans
            let extra = rng.range_i32(1, (cfg.max_scans - trace.len()).min(25) as i32) as usize;
            let last = trace.last().unwrap().clone();
            for _ in 0..extra {
                let mut s = last.clone();
                s.power_cycle = false;
                s.dt_ms = sample_dt(cfg, rng);
                trace.push(s);
            }
        }
        2 if cfg.max_power_cycles > 0 && trace.len() > 1 => {
            // Inject or move a PowerCycle event within budget
            let cur_pwr = trace.iter().filter(|s| s.power_cycle).count();
            if cur_pwr < cfg.max_power_cycles {
                let k = 1 + rng.next_usize(trace.len() - 1);
                trace[k].power_cycle = true;
            } else {
                for s in &mut trace {
                    s.power_cycle = false;
                }
                let k = 1 + rng.next_usize(trace.len() - 1);
                trace[k].power_cycle = true;
            }
        }
        3 if !bool_inputs.is_empty() => {
            // Inject a 1..=4 scan bounce burst
            let pi = bool_inputs[rng.next_usize(bool_inputs.len())];
            let start = rng.next_usize(trace.len());
            let burst = rng.range_i32(1, 4) as usize;
            let mut b = rng.next_bool();
            for s in trace.iter_mut().skip(start).take(burst) {
                s.inputs[pi] = Val::Bool(b);
                b = !b;
            }
        }
        _ => {
            // Tweak dt_ms jitter or single-scan input
            let k = rng.next_usize(trace.len());
            trace[k].dt_ms = sample_dt(cfg, rng);
            if n_in > 0 {
                let pi = rng.next_usize(n_in);
                trace[k].inputs[pi] = pools.sample_val(machine.inputs[pi].ty, machine, rng);
            }
        }
    }

    trace
}

/// Replay `steps` concretely and build a full `Counterexample`.
pub fn build_counterexample(
    machine: &ScanMachine,
    raw: &[RawStep],
    failing_scan: usize,
    violated: Vec<ObligationId>,
) -> Counterexample {
    let mut st = MachineState::cold_start(machine);
    let mut ws = EvalWorkspace::new(machine);
    let mut steps = Vec::with_capacity(failing_scan + 1);

    for (k, r) in raw.iter().take(failing_scan + 1).enumerate() {
        let _ = ws.step(machine, &mut st, &r.inputs, r.dt_ms, r.power_cycle);
        steps.push(ScanStep {
            scan_index: k,
            dt_ms: r.dt_ms,
            power_cycle: r.power_cycle,
            inputs: r.inputs.clone(),
            outputs: st.outputs.clone(),
            state: st.state.clone(),
        });
    }

    Counterexample {
        failing_scan,
        violated,
        steps,
    }
}
