import StackProofs.Top.Accept.StandsSameState

/-! # The state stands again after a call that only reads

Every public call the text shows as a `.reads` leaves the state as it was, takes no frame, and is
neither a poll nor a setting; so the state stands again after it, with nothing more on record, at the
ledger `Program.after` gives from the ledger before.

Nothing here is a clause of the whole-stack statement: it is the last part of `CallReplays` for these calls. What the
read
answered (`ReadsTrue`) is not here. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile}

theorem StandsAt.reads {o : Offsets} {s : Settings} {n : Nat} {before after : p.State} {g : Program} {r : Records}
    (stands : StandsAt o s n before g r) (call : PublicCall p before after) {step : Step}
    (shown : StepOf call step) {what : Reading} (reads : shownBy call = .reads what) :
    StandsAt o s n after (g.after o s step (r.and {}) {} g.tcpNow) (r.and {}) := by
  obtain ⟨clock, ran, at_, device⟩ := shown.device
  have said := shown.said
  have addressing := shown.addressing
  cases call <;> first
    | exact stands.same_state ⟨clock, ran, at_⟩ addressing (by simp [Step.noPoll, said, shownBy]) device.1
        (by simp [said, shownBy]) (by simp [said, shownBy]) (by simp [Step.givesNothing, said, shownBy])
    | cases reads

end StackAccept
