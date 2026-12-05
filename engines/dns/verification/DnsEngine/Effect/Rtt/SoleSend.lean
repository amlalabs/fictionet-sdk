import FictionetEngineDns
import DnsEngine.Effect.Lib.Bind

/-! # `rtt::sole_send`, the one place proofs read it

`sole_send` scans a lookup's transmissions in order, `tally`ing each against
the route, and gives the send time of the transmission on the route when
exactly one is (RFC 1035 section 7.3: an ambiguous reply gives no sample).
The scan is `SoleSendScan`, one step per transmission; `sole_send_effect`
states a run as `SoleSendRun`. This file is the only one that unfolds
`rtt.sole_send` or names its loop. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Rtt

variable {S A : Usize}

/-- `sole_send`'s scan from transmission `at_` with count `found` and send
time `sent` so far, answering the final `(count, send time)`: past the last
transmission it stops; otherwise it reads transmission `at_`, `tally`s it
and goes on from the next. -/
inductive SoleSendScan (p : Pending S A) (route : Route) :
    Usize → U64 → Usize → Usize × U64 → Prop
  | done {found : Usize} {sent : U64} {at_ : Usize}
      (stop : ¬ at_ < p.attempt_count) :
      SoleSendScan p route found sent at_ (found, sent)
  | next {found : Usize} {sent : U64} {at_ at1 c : Usize} {a : Attempt} {l : U64}
      {r : Usize × U64}
      (more : at_ < p.attempt_count)
      (read : Array.index_usize p.attempts at_ = ok a)
      (tally : rtt.tally found sent a route = ok (c, l))
      (inc : at_ + 1#usize = ok at1)
      (rest : SoleSendScan p route c l at1 r) :
      SoleSendScan p route found sent at_ r

private theorem loop_of_scan {p : Pending S A} {route : Route} {found : Usize} {sent : U64}
    {at_ : Usize} {r : Usize × U64} (scan : SoleSendScan p route found sent at_ r) :
    rtt.sole_send_loop p route found sent at_ = ok r := by
  induction scan with
  | done stop =>
    unfold rtt.sole_send_loop
    simp only [stop, ↓reduceIte]
  | next more read tally inc _ ih =>
    unfold rtt.sole_send_loop
    simp only [more, ↓reduceIte, read, bind_ok, bind_tc_ok, tally, uncurry_apply_pair, inc, ih]

private theorem scan_of_loop_fuel (p : Pending S A) (route : Route) :
    ∀ (n : Nat) (found : Usize) (sent : U64) (at_ : Usize) (r : Usize × U64),
      p.attempt_count.val - at_.val ≤ n →
      rtt.sole_send_loop p route found sent at_ = ok r →
      SoleSendScan p route found sent at_ r := by
  intro n
  induction n with
  | zero =>
    intro found sent at_ r hn h
    have stop : ¬ at_ < p.attempt_count := by scalar_tac
    unfold rtt.sole_send_loop at h
    simp only [stop, ↓reduceIte] at h
    rw [← ok_inj h]
    exact .done stop
  | succ n ih =>
    intro found sent at_ r hn h
    unfold rtt.sole_send_loop at h
    by_cases more : at_ < p.attempt_count
    · simp only [more, ↓reduceIte] at h
      obtain ⟨a, read, h⟩ := bind_ok_inv h
      obtain ⟨⟨c, l⟩, tally, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      obtain ⟨at1, inc, h⟩ := bind_ok_inv h
      obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.add_spec (x := at_) (y := 1#usize)
        (by scalar_tac))
      have hat1 : at1 = z := ok_inj (inc.symm.trans hz)
      have hv : at1.val = at_.val + 1 := by rw [hat1]; simpa using hzv
      exact .next more read tally inc (ih c l at1 r (by omega) h)
    · simp only [more, ↓reduceIte] at h
      rw [← ok_inj h]
      exact .done more

/-- `sole_send`'s loop answers `r` exactly when the scan does. -/
private theorem sole_send_loop_iff (p : Pending S A) (route : Route) (found : Usize)
    (sent : U64) (at_ : Usize) (r : Usize × U64) :
    rtt.sole_send_loop p route found sent at_ = ok r ↔ SoleSendScan p route found sent at_ r :=
  ⟨scan_of_loop_fuel p route _ found sent at_ r (Nat.le_refl _), loop_of_scan⟩

/-- What a run of `sole_send` answered: the scan from the first
transmission with nothing counted, then the send time when exactly one
transmission is on the route, and nothing otherwise. -/
inductive SoleSendRun (p : Pending S A) (route : Route) : Option U64 → Prop
  | sole {sent : U64}
      (scan : SoleSendScan p route 0#usize 0#u64 0#usize (1#usize, sent)) :
      SoleSendRun p route (some sent)
  | notSole {found : Usize} {sent : U64}
      (scan : SoleSendScan p route 0#usize 0#u64 0#usize (found, sent))
      (count : found ≠ 1#usize) :
      SoleSendRun p route none

private theorem sole_send_of_run {p : Pending S A} {route : Route} {o : Option U64}
    (run : SoleSendRun p route o) : rtt.sole_send p route = ok o := by
  cases run with
  | sole scan =>
    unfold rtt.sole_send
    simp only [(sole_send_loop_iff p route _ _ _ _).mpr scan, bind_ok, bind_tc_ok,
      uncurry_apply_pair, ↓reduceIte]
  | notSole scan count =>
    unfold rtt.sole_send
    simp only [(sole_send_loop_iff p route _ _ _ _).mpr scan, bind_ok, bind_tc_ok,
      uncurry_apply_pair, count, ↓reduceIte]

private theorem run_of_sole_send {p : Pending S A} {route : Route} {o : Option U64}
    (h : rtt.sole_send p route = ok o) : SoleSendRun p route o := by
  unfold rtt.sole_send at h
  obtain ⟨⟨found, sent⟩, loop, h⟩ := bind_ok_inv h
  have scan := (sole_send_loop_iff p route _ _ _ _).mp loop
  simp only [uncurry_apply_pair] at h
  by_cases one : found = 1#usize
  · simp only [one, ↓reduceIte] at h
    rw [← ok_inj h]
    rw [one] at scan
    exact .sole scan
  · simp only [one, ↓reduceIte] at h
    rw [← ok_inj h]
    exact .notSole scan one

/-- The effect lemma of `rtt::sole_send`. -/
theorem sole_send_effect (p : Pending S A) (route : Route) (o : Option U64) :
    rtt.sole_send p route = ok o ↔ SoleSendRun p route o :=
  ⟨run_of_sole_send, sole_send_of_run⟩

end DnsEffect.Rtt
