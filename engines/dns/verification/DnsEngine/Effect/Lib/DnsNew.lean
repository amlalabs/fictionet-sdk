import FictionetEngineDns
import DnsEngine.Effect.Lib.Bind

/-! # `Dns::new`, the one place proofs read it

`new` checks the configuration against the table sizes (`DnsNewChecks`) and
the configured tables (`Config::tables_valid`); when both pass it builds a
resolver with an empty output queue (`Queue::new`), empty lookup slots
(`lookup::empty`, `Slots::new`), empty RTT slots, no connections, no
openings, no credits, no draw and the clock at zero (`DnsNewFields`);
otherwise it answers `None`. `dns_new_effect` states a run as `DnsNewRun`;
it is the only proof that unfolds `Dns.new`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Lib

variable {L S A C Q P X : Usize}

/-- The checks `new` makes of a configuration before it builds a
resolver with `L` lookup rows, `S` servers per lookup, `A` attempts per
lookup, `C` connections and a queue of `Q` outputs. -/
structure DnsNewChecks (L S A C Q : Usize) {P X : Usize} (cfg : Config P X) : Prop where
  work_limit_pos : 0 < cfg.work_limit.val
  retained_pos : 0 < cfg.max_retained.val
  udp_receive : 512 ≤ cfg.udp_receive.val
  lookups_pos : 0 < cfg.max_lookups.val
  lookups_fit : cfg.max_lookups.val ≤ L.val
  retained_connections : cfg.max_retained.val ≤ C.val
  retained_queue : cfg.max_retained.val ≤ Q.val
  servers : S.val ≤ 64
  work_fit : cfg.work_limit.val ≤ A.val
  udp_minimum_lo : 2000 ≤ cfg.udp_minimum.val
  udp_minimum_hi : cfg.udp_minimum.val ≤ 5000
  no_history_lo : 5000 ≤ cfg.no_history.val
  no_history_hi : cfg.no_history.val ≤ 10000
  retry_pos : 0 < cfg.retry_limit.val
  tcp_wait_pos : 0 < cfg.tcp_wait.val
  tcp_wait_lt : cfg.tcp_wait.val < CLOCK_LIMIT.val
  sources : cfg.source_count.val ≤ P.val
  excluded : cfg.excluded_count.val ≤ X.val
  rows_ports : L.val < HIGH_PORTS.val
  excluded_ports : cfg.excluded_count.val < HIGH_PORTS.val
  in_flight : cfg.max_lookups.val * cfg.work_limit.val + cfg.excluded_count.val < HIGH_PORTS.val
  unicast : cfg.unicast_count.val ≤ P.val

/-- The fields of the resolver `new` builds from `cfg`, with output queue
`q`, lookup slots `sl` and RTT slots `sr`. -/
structure DnsNewFields (cfg : Config P X) (q : fictionet_core.queue.Queue Queued Q)
    (sl : slots.Slots (Pending S A) L) (sr : slots.Slots Rtt 1024#usize)
    (s : Dns L S A C Q P X) : Prop where
  now : s.now = 0#u64
  connection_count : s.connection_count = 0#usize
  opening_count : s.opening_count = 0#usize
  client_credits : s.client_credits = 0#u64
  draw : s.draw = none
  server_idle : s.server_idle = none
  output : s.output = q
  config : s.config = cfg
  lookups : s.lookups = sl
  rtts : s.rtts = sr
  connections : s.connections = Array.repeat C Connection.ZERO
  opening : s.opening = Array.repeat C Open.ZERO

/-- What a run of `new` on configuration `cfg` answered. -/
inductive DnsNewRun (L S A C Q : Usize) {P X : Usize} (cfg : Config P X) :
    Option (Dns L S A C Q P X) → Prop
  /-- The configuration fails a check. -/
  | refused (bad : ¬ DnsNewChecks L S A C Q cfg) : DnsNewRun L S A C Q cfg none
  /-- The configured tables are not valid. -/
  | invalid (checks : DnsNewChecks L S A C Q cfg) (tables : Config.tables_valid cfg = ok false) :
      DnsNewRun L S A C Q cfg none
  /-- The resolver is built. -/
  | built {q : fictionet_core.queue.Queue Queued Q} {p : Pending S A}
      {sl : slots.Slots (Pending S A) L} {sr : slots.Slots Rtt 1024#usize}
      {s : Dns L S A C Q P X}
      (checks : DnsNewChecks L S A C Q cfg)
      (tables : Config.tables_valid cfg = ok true)
      (queue : fictionet_core.queue.Queue.new Queued Q = ok q)
      (empty : lookup.empty S A = ok p)
      (rows : slots.Slots.new L (Pending.Insts.CoreMarkerCopy S A) p = ok sl)
      (rtts : slots.Slots.new 1024#usize Rtt.Insts.CoreMarkerCopy Rtt.ZERO = ok sr)
      (fields : DnsNewFields cfg q sl sr s) :
      DnsNewRun L S A C Q cfg (some s)

/-- A `usize` cast to `u64` keeps its value. -/
private theorem dns_new_cast (x : Usize) : (UScalar.cast .U64 x).val = x.val := by
  apply UScalar.cast_val_mod_pow_of_inBounds_eq
  show x.val < 2 ^ 64
  have hb := x.hBounds
  simp only [UScalarTy.Usize_numBits_eq] at hb
  exact Nat.lt_of_lt_of_le hb
    (Nat.pow_le_pow_right (by decide) (by rcases System.Platform.numBits_eq with h | h <;> omega))

private theorem dns_new_high_ports : HIGH_PORTS.val = 64512 := by
  unfold HIGH_PORTS; rfl

/-- The lookups in flight `new` counts never overflow. -/
private theorem dns_new_mul (cfg : Config P X) :
    ∃ m, UScalar.cast .U64 cfg.max_lookups * UScalar.cast .U64 cfg.work_limit = ok m ∧
      m.val = cfg.max_lookups.val * cfg.work_limit.val := by
  have hx : (UScalar.cast .U64 cfg.max_lookups).val = cfg.max_lookups.val := by scalar_tac
  have hy : (UScalar.cast .U64 cfg.work_limit).val = cfg.work_limit.val := by scalar_tac
  have hx' : cfg.max_lookups.val ≤ 4294967295 := by scalar_tac
  have hy' : cfg.work_limit.val ≤ 4294967295 := by scalar_tac
  have hxy := Nat.mul_le_mul hx' hy'
  obtain ⟨m, hm, hmv⟩ := ok_of_spec (UScalar.mul_spec
    (x := UScalar.cast .U64 cfg.max_lookups) (y := UScalar.cast .U64 cfg.work_limit)
    (by rw [hx, hy]; scalar_tac))
  exact ⟨m, hm, by rw [hmv, hx, hy]⟩

private theorem dns_new_add (cfg : Config P X) {m : U64}
    (hmv : m.val = cfg.max_lookups.val * cfg.work_limit.val)
    (hx : cfg.excluded_count.val < HIGH_PORTS.val) :
    ∃ t, m + UScalar.cast .U64 cfg.excluded_count = ok t ∧
      t.val = cfg.max_lookups.val * cfg.work_limit.val + cfg.excluded_count.val := by
  have he : (UScalar.cast .U64 cfg.excluded_count).val = cfg.excluded_count.val := by scalar_tac
  have hx' : cfg.max_lookups.val ≤ 4294967295 := by scalar_tac
  have hy' : cfg.work_limit.val ≤ 4294967295 := by scalar_tac
  have hxy := Nat.mul_le_mul hx' hy'
  rw [dns_new_high_ports] at hx
  obtain ⟨t, ht, htv⟩ := ok_of_spec (UScalar.add_spec
    (x := m) (y := UScalar.cast .U64 cfg.excluded_count) (by rw [he, hmv]; scalar_tac))
  exact ⟨t, ht, by rw [htv, he, hmv]⟩

/-- A configuration that fails a check answers `None`. -/
private theorem dns_new_refused {cfg : Config P X} (bad : ¬ DnsNewChecks L S A C Q cfg) :
    (Dns.new L S A C Q cfg : Result (Option (Dns L S A C Q P X))) = ok none := by
  obtain ⟨m, hm, hmv⟩ := dns_new_mul cfg
  have hhp := dns_new_high_ports
  have cL := dns_new_cast L
  have cA := dns_new_cast A
  have cC := dns_new_cast C
  have cQ := dns_new_cast Q
  have cE := dns_new_cast cfg.excluded_count
  have cM : (UScalar.cast .U64 cfg.max_lookups).val = cfg.max_lookups.val := by scalar_tac
  have cW : (UScalar.cast .U64 cfg.work_limit).val = cfg.work_limit.val := by scalar_tac
  unfold Dns.new
  simp only [lift, bind_ok, bind_tc_ok, hm, Bool.or_eq_true, decide_eq_true_eq]
  by_cases g1 : (cfg.work_limit = 0#u32 ∨ cfg.max_retained = 0#u64) ∨ cfg.udp_receive < 512#u16
  · simp only [g1, ↓reduceIte]
  simp only [g1, ↓reduceIte]
  by_cases g2 : cfg.max_lookups = 0#u32 ∨
      UScalar.cast .U64 cfg.max_lookups > UScalar.cast .U64 L
  · simp only [g2, ↓reduceIte]
  simp only [g2, ↓reduceIte]
  by_cases g3 : cfg.max_retained > UScalar.cast .U64 C ∨ cfg.max_retained > UScalar.cast .U64 Q
  · simp only [g3, ↓reduceIte]
  simp only [g3, ↓reduceIte]
  by_cases g4 : S > 64#usize ∨ UScalar.cast .U64 cfg.work_limit > UScalar.cast .U64 A
  · simp only [g4, ↓reduceIte]
  simp only [g4, ↓reduceIte]
  by_cases g5 : cfg.udp_minimum < 2000#u32 ∨ cfg.udp_minimum > 5000#u32
  · simp only [g5, ↓reduceIte]
  simp only [g5, ↓reduceIte]
  by_cases g6 : cfg.no_history < 5000#u32 ∨ cfg.no_history > 10000#u32
  · simp only [g6, ↓reduceIte]
  simp only [g6, ↓reduceIte]
  by_cases g7 : (cfg.retry_limit = 0#u32 ∨ cfg.tcp_wait = 0#u64) ∨ cfg.tcp_wait ≥ CLOCK_LIMIT
  · simp only [g7, ↓reduceIte]
  simp only [g7, ↓reduceIte]
  by_cases g8 : cfg.source_count > P ∨ cfg.excluded_count > X
  · simp only [g8, ↓reduceIte]
  simp only [g8, ↓reduceIte]
  by_cases g9 : UScalar.cast .U64 L ≥ HIGH_PORTS ∨
      UScalar.cast .U64 cfg.excluded_count ≥ HIGH_PORTS
  · simp only [g9, ↓reduceIte]
  simp only [g9, ↓reduceIte]
  simp only [not_or] at g1 g2 g3 g4 g5 g6 g7 g8 g9
  obtain ⟨t, ht, htv⟩ := dns_new_add cfg hmv (by scalar_tac)
  rw [ht, bind_ok]
  by_cases g10 : t ≥ HIGH_PORTS
  · simp only [g10, ↓reduceIte]
  simp only [g10, ↓reduceIte]
  by_cases g11 : cfg.unicast_count > P
  · simp only [g11, ↓reduceIte]
  exfalso
  apply bad
  constructor <;> scalar_tac

/-- Under the checks, a run of `new` reads the configured tables and builds. -/
private theorem dns_new_checked {cfg : Config P X} (checks : DnsNewChecks L S A C Q cfg)
    (r : Option (Dns L S A C Q P X)) :
    Dns.new L S A C Q cfg = ok r ↔ DnsNewRun L S A C Q cfg r := by
  obtain ⟨m, hm, hmv⟩ := dns_new_mul cfg
  obtain ⟨t, ht, htv⟩ := dns_new_add cfg hmv checks.excluded_ports
  have hhp := dns_new_high_ports
  have cL := dns_new_cast L
  have cA := dns_new_cast A
  have cC := dns_new_cast C
  have cQ := dns_new_cast Q
  have cE := dns_new_cast cfg.excluded_count
  have cM : (UScalar.cast .U64 cfg.max_lookups).val = cfg.max_lookups.val := by scalar_tac
  have cW : (UScalar.cast .U64 cfg.work_limit).val = cfg.work_limit.val := by scalar_tac
  have facts := checks
  cases facts
  have a1 : ¬ cfg.work_limit = 0#u32 := by scalar_tac
  have a2 : ¬ cfg.max_retained = 0#u64 := by scalar_tac
  have a3 : ¬ cfg.udp_receive < 512#u16 := by scalar_tac
  have a4 : ¬ cfg.max_lookups = 0#u32 := by scalar_tac
  have a5 : ¬ UScalar.cast .U64 cfg.max_lookups > UScalar.cast .U64 L := by scalar_tac
  have a6 : ¬ cfg.max_retained > UScalar.cast .U64 C := by scalar_tac
  have a7 : ¬ cfg.max_retained > UScalar.cast .U64 Q := by scalar_tac
  have a8 : ¬ S > 64#usize := by scalar_tac
  have a9 : ¬ UScalar.cast .U64 cfg.work_limit > UScalar.cast .U64 A := by scalar_tac
  have a10 : ¬ cfg.udp_minimum < 2000#u32 := by scalar_tac
  have a11 : ¬ cfg.udp_minimum > 5000#u32 := by scalar_tac
  have a12 : ¬ cfg.no_history < 5000#u32 := by scalar_tac
  have a13 : ¬ cfg.no_history > 10000#u32 := by scalar_tac
  have a14 : ¬ cfg.retry_limit = 0#u32 := by scalar_tac
  have a15 : ¬ cfg.tcp_wait = 0#u64 := by scalar_tac
  have a16 : ¬ cfg.tcp_wait ≥ CLOCK_LIMIT := by scalar_tac
  have a17 : ¬ cfg.source_count > P := by scalar_tac
  have a18 : ¬ cfg.excluded_count > X := by scalar_tac
  have a19 : ¬ UScalar.cast .U64 L ≥ HIGH_PORTS := by scalar_tac
  have a20 : ¬ UScalar.cast .U64 cfg.excluded_count ≥ HIGH_PORTS := by scalar_tac
  have a21 : ¬ t ≥ HIGH_PORTS := by scalar_tac
  have a22 : ¬ cfg.unicast_count > P := by scalar_tac
  unfold Dns.new
  simp only [lift, bind_ok, bind_tc_ok, hm, ht, Bool.or_eq_true, decide_eq_true_eq, a1, a2, a3,
    a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22,
    or_self, ↓reduceIte]
  constructor
  · intro h
    obtain ⟨b, tables, h⟩ := bind_ok_inv h
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      rw [← ok_inj h]
      exact .invalid checks tables
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨q, queue, h⟩ := bind_ok_inv h
      obtain ⟨p, empty, h⟩ := bind_ok_inv h
      obtain ⟨sl, rows, h⟩ := bind_ok_inv h
      obtain ⟨sr, rtts, h⟩ := bind_ok_inv h
      rw [← ok_inj h]
      exact .built checks tables queue empty rows rtts (by constructor <;> rfl)
  · intro run
    cases run with
    | refused bad => exact absurd checks bad
    | invalid _ tables => simp only [tables, bind_ok, bind_tc_ok, Bool.false_eq_true, ↓reduceIte]
    | @built q p sl sr s _ tables queue empty rows rtts fields =>
      simp only [tables, bind_ok, bind_tc_ok, ↓reduceIte, queue, empty, rows, rtts]
      cases s
      cases fields
      simp only at *
      subst_vars
      rfl

/-- The effect lemma of `Dns::new`. -/
theorem dns_new_effect (cfg : Config P X) (r : Option (Dns L S A C Q P X)) :
    Dns.new L S A C Q cfg = ok r ↔ DnsNewRun L S A C Q cfg r := by
  by_cases checks : DnsNewChecks L S A C Q cfg
  · exact dns_new_checked checks r
  · rw [dns_new_refused checks]
    constructor
    · intro h
      rw [← ok_inj h]
      exact .refused checks
    · intro run
      cases run with
      | refused => rfl
      | invalid c => exact absurd c checks
      | built c => exact absurd c checks

end DnsEffect.Lib
