import StackProofs.Acceptance.ProgramCall
import StackProofs.Effect.Iface.AddressingRead

/-! # The addressing a step shows -/

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile}

/-- What a step shows of the addresses is what the interface holds after the call. -/
theorem StepOf.addressing_eq {before after : p.State} {call : PublicCall p before after} {step : Step}
    (shown : StepOf call step) : step.addressing = after.ifaceState.cx.asked :=
  Library.ok_inj (shown.addressing.symm.trans (StackEffect.addressing_eq _))

end StackAccept
