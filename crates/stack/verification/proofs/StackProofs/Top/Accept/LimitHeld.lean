import StackProofs.Acceptance.WholeStack
import StackProofs.Top.Glue.PollNetTrace

/-! # The receive limit the program knows is the one the stack holds

`LimitHeld state g` says that the receive limit in the ledger `g` is the one Link holds in the native
state. `LimitHeld.start` is the start: a network made as asked, at the ledger a replay starts with.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- The receive limit the program knows is the one the stack holds. -/
def LimitHeld {p : PublicProfile} (state : p.State) (g : Program) : Prop :=
  g.limit = state.ifaceState.stack.link.receive_limit

/-- **At the start.** -/
theorem LimitHeld.start {p : PublicProfile} {initial : p.State} {o : Offsets} {start : PublicNetStart p initial}
    {s : Settings} {m : PublicModel p} (made : MadeAsAsked o start s) (model : p.InitialModel start m) :
    LimitHeld initial { limit := s.receiveLimit, now := s.started } :=
  made.receiveLimit.trans model.receiveLimit.symm

#print axioms LimitHeld.start

end StackAccept
