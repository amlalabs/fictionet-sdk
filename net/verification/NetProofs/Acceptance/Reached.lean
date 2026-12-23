import NetProofs.Lemmas.Calls.Base
import StackProofs.Top.Glue.PollNetTraceStart

/-! # A network a program has -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetCalls

set_option autoImplicit false

namespace NetAccept

/-- A program has this network: the constructors made one, and public calls led here. That `Builder::build` makes
such a start is not said here. -/
def Reached {p : PublicProfile} (n : NetOf p) : Prop :=
  ∃ (dev : p.D) (initial : p.State), Nonempty (PublicNetStart p initial) ∧
    Nonempty (PublicTrace p initial (stateOf n dev))

end NetAccept
