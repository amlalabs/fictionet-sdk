import Http1Engine.Record.Rules
import Http1Engine.Lemmas.Rules.Client

/-! # Frame lemmas for `connection.Rules` invariants over `RulesSameExcept`

Preserves `ClientLive` and `ClientInv` across any `RulesSameExcept` update
whose changed set stays outside the fields read by those invariants. -/

open Aeneas.Std fictionet_engine_http1 Http1Spec Http1Engine.Record

namespace Http1EngineRules

set_option autoImplicit false

variable {P : Usize}

/-- `ClientLive` is preserved across `RulesSameExcept` when the ring fields
(`rows`, `start`, `pending`, `first`, `next_number`, `unrepeatable`) are unchanged. -/
theorem ClientLive.frame_except {changed : List RulesPart} {r r' : connection.Rules P}
    {log : List ClientEvent} (h : ClientLive r log) (hs : RulesSameExcept changed r r')
    (hrows : .rows ∉ changed) (hstart : .start ∉ changed) (hpend : .pending ∉ changed)
    (hfirst : .first ∉ changed) (hnext : .next_number ∉ changed)
    (hunrep : .unrepeatable ∉ changed) : ClientLive r' log :=
  h.of_rows (hs .pending hpend) (hs .first hfirst) (hs .next_number hnext)
    (hs .unrepeatable hunrep) (fun k => by
      unfold crowAt
      rw [hs .rows hrows, hs .start hstart])

/-- `ClientInv` is preserved across `RulesSameExcept` when only server-only fields
(`errors`, `process_limit`, `stop_processing`) change. -/
theorem ClientInv.frame_except {changed : List RulesPart} {retry : Bool} {ch : Choices}
    {r r' : connection.Rules P} {log : List ClientEvent}
    (hI : ClientInv retry ch r log) (hs : RulesSameExcept changed r r')
    (hrows : .rows ∉ changed) (hstart : .start ∉ changed) (hpend : .pending ∉ changed)
    (hfirst : .first ∉ changed) (hnext : .next_number ∉ changed)
    (hunrep : .unrepeatable ∉ changed) (hstop : .stop_requests ∉ changed)
    (hgate : .recovery_gate ∉ changed) : ClientInv retry ch r' log where
  pos := hI.pos
  start := by rw [hs .start hstart]; exact hI.start
  pend := by rw [hs .pending hpend]; exact hI.pend
  live hc hsw := (hI.live hc hsw).frame_except hs hrows hstart hpend hfirst hnext hunrep
  open_ h := hI.open_ (by rw [← hs .stop_requests hstop]; exact h)
  gate hg hst := hI.gate (by rw [← hs .recovery_gate hgate]; exact hg)
    (by rw [← hs .stop_requests hstop]; exact hst)
  gateOpen hg := hI.gateOpen (by rw [← hs .recovery_gate hgate]; exact hg)

end Http1EngineRules
