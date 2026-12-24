import StackProofs.Acceptance.Refused

/-! # A send refused too early

A stack that answers "invalid state" to a send, on a connection that takes data and has positions left, has no reason that
`SendRefused` allows. It is said of the call alone: no theorem carries it to a whole run of the stack. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

theorem early_refusal_refuted (o : Offsets) (s : Settings) (r : Records) (g : Program) (h : sockets.TcpHandle)
    (count : Option Usize) (takes : ¬ TakesNoData o s r g h) (left : ¬ PositionsUsed o s r g h) :
    ¬ SendRefused o s r g h count .InvalidState := by
  rintro (_ | no | no)
  · exact takes no
  · exact left no

end StackAccept
