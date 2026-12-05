import FictionetEngineDns
import DnsEngine.Effect.Lib.Bind

/-! # `rtt::tally`, the one place proofs read it

`tally` counts one transmission toward `sole_send`'s scan: a transmission on
the route (`Route::same`) adds one to the count and gives its send time; any
other leaves the count and time as they were. `tally_effect` states a run as
`TallyRun`; it is the only proof that unfolds `rtt.tally`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Rtt

/-- What a run of `tally` answered, as `(count, send time)`. -/
inductive TallyRun (found : Usize) (sent : U64) (row : Attempt) (route : Route) :
    Usize × U64 → Prop
  | counted {n : Usize}
      (same : Route.same row.route route = ok true)
      (inc : found + 1#usize = ok n) :
      TallyRun found sent row route (n, row.sent)
  | skipped
      (same : Route.same row.route route = ok false) :
      TallyRun found sent row route (found, sent)

private theorem tally_of_run {found : Usize} {sent : U64} {row : Attempt} {route : Route}
    {r : Usize × U64} (run : TallyRun found sent row route r) :
    rtt.tally found sent row route = ok r := by
  cases run with
  | counted same inc =>
    unfold rtt.tally
    simp only [same, bind_ok, bind_tc_ok, ↓reduceIte, inc]
  | skipped same =>
    unfold rtt.tally
    simp only [same, bind_ok, bind_tc_ok, Bool.false_eq_true, ↓reduceIte]

private theorem run_of_tally {found : Usize} {sent : U64} {row : Attempt} {route : Route}
    {r : Usize × U64} (h : rtt.tally found sent row route = ok r) :
    TallyRun found sent row route r := by
  unfold rtt.tally at h
  obtain ⟨b, same, h⟩ := bind_ok_inv h
  cases b with
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨n, inc, h⟩ := bind_ok_inv h
    rw [← ok_inj h]
    exact .counted same inc
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [← ok_inj h]
    exact .skipped same

/-- The effect lemma of `rtt::tally`. -/
theorem tally_effect (found : Usize) (sent : U64) (row : Attempt) (route : Route)
    (r : Usize × U64) :
    rtt.tally found sent row route = ok r ↔ TallyRun found sent row route r :=
  ⟨run_of_tally, tally_of_run⟩

end DnsEffect.Rtt
