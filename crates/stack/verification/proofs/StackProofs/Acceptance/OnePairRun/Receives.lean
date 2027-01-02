import StackProofs.Acceptance.OnePairRun.Dials

/-! # A window that was never offered, and a read refused with an octet waiting

Both are the log of the dial with one entry changed. `wide` takes "b" with a window of 65535 octets, where the host offered 2048.
`waiting` tells the program that a RECEIVE has no room to wait in, when "b" is there to be read. -/

open TcpProtoSpec TcpProtoSpec.Satisfiable TcpProtoSpec.EndpointSatisfiable

set_option autoImplicit false

namespace StackAccept.OnePair

/-- The clause on RCV.WND for the host's log before "b" comes. -/
def Takes (wnd : Nat) : Prop := RcvWndOffered 2048 agreed ((proj dials).take 4) 1048348383 wnd ∨
  RcvWndUnscaled 2048 agreed ((proj dials).take 4) wnd

/-- It is the 2048 octets the host offered with "a", and no more. -/
theorem wide_refused : Takes 2048 ∧ ¬ Takes 65535 := by
  unfold Takes; decide +kernel

def waiting : List (Entry Unit) := dials.take 12 ++ [.refused 1000 (.receive []) .insufficientResources]

/-- **The rule for refused calls refuses it**: "b" came and the program has not read it. -/
theorem waiting_refused : ¬ RefusedOk exNet agreed waiting := fun ok => by
  have given := (ok (dials.take 12, .refused 1000 (.receive []) .insufficientResources) (by
    simp [waiting, dials, prefixes, prefixesAux])).2.2
  exact absurd given (by decide +kernel)

end StackAccept.OnePair

#print axioms StackAccept.OnePair.wide_refused
#print axioms StackAccept.OnePair.waiting_refused
