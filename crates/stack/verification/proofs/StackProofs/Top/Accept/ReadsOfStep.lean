import StackProofs.Acceptance.WholeStack

/-! # The whole-stack statement, `CallShows.reads`: the two reads that the step itself answers

`CallShows.reads` asks `ReadsTrue` of every call the text shows as a read. Two of its arms are answered
by the step alone, with no fact of the records or the ledger: the clock (`readNow`) and the addressing
(`readAddressing`). The step reads both by the same native calls after the call (`StepOf`), and the
call leaves the state as it was.

These are two arms of the clause, not the clause: the other arms of `ReadsTrue` are NOT PROVED here. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State}

/-- `now` answers the time the step has. -/
theorem readsTrue_clock (o : Offsets) (s : Settings) (r : Records) (g : Program) {step : Step}
    {answer : fictionet_core.Time} {ran : iface.InterfaceOf.impl.now p.link.mem p.ip.mem before.ifaceState = ok answer}
    (shown : StepOf (PublicCall.readNow (p := p) (before := before) answer ran) step) :
    ReadsTrue o s r g step (.clock answer) := by
  obtain ⟨clock, now, at_, -⟩ := shown.device
  cases Library.ok_inj (ran.symm.trans now)
  exact at_.symm

/-- `addressing` answers the addressing the step has. -/
theorem readsTrue_addressing (o : Offsets) (s : Settings) (r : Records) (g : Program) {step : Step}
    {answer : iface.Addressing} {ran : iface.InterfaceOf.addressing p.link.mem p.ip.mem before.ifaceState = ok answer}
    (shown : StepOf (PublicCall.readAddressing (p := p) (before := before) answer ran) step) :
    ReadsTrue o s r g step (.addressing answer) :=
  Library.ok_inj (ran.symm.trans shown.addressing)

#print axioms readsTrue_clock
#print axioms readsTrue_addressing

end StackAccept
