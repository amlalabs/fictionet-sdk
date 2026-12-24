import StackProofs.Top.Accept.Clocked
import StackProofs.Top.Accept.StandsAt

/-! # `Clocked` at a state that stands at a program (part 2's map) -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAcceptJoin

open StackGlue.Poll StackAccept

/-- **`Clocked`**, for every public call from a state that stands at the program `g` and the
records `r`, and every step the call shows. -/
theorem clocked_of_stands {p : PublicProfile} {o : Offsets} {s : Settings} {n : Nat} {before after : p.State}
    {g : Program} {r : Records} (stands : StandsAt o s n before g r) (call : PublicCall p before after) {step : Step}
    (shown : StepOf call step) : Clocked g step := by
  obtain ⟨m, reached, -, program, -⟩ := stands
  obtain ⟨clock, read, knew⟩ := program.now
  obtain rfl := Library.ok_inj ((StackEffect.impl_now_eq _).symm.trans read)
  exact clocked reached call shown knew

end StackAcceptJoin
