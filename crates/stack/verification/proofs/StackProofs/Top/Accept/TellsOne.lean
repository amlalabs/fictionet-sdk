import StackProofs.Acceptance.Tells

/-! # What a call on one socket told

A call on a listener is made of calls on its sockets, so the law of a call is proved for a call on one socket at most, and
`TellsOne` is what such a one told.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

def onListener : ProgramCall → Bool
  | .tcpAccept .. | .listenerOpen .. | .listenerClose .. | .listenerOptions .. => true
  | _ => false

/-- What a call told that is on one socket at most. As one of those, a call on a listener does nothing. -/
def TellsOne (o : Offsets) (s : Settings) (r more : Records) (g g' : Program) (step : Step) : Prop :=
  TellsTcp o s (r.and more) step (userCalls more.tcpEvents) g g' step.call ∧
  TellsUdp s (r.and more) step.addressing (msOf step.now) step.denied (acceptedIn more.udpLog) (udpCalls (ordinaryIn more.udpLog)) g g' step.call ∧
  ((onInterface step.call || onListener step.call) = true → g' = g)

variable {o : Offsets} {s : Settings} {r more : Records} {g g' : Program} {step : Step}

theorem TellsOne.sockets (tells : TellsOne o s r more g g' step) (one : onListener step.call = false) :
    TellsSockets o s r more g g' step := by
  refine ⟨?_, tells.2.1, fun on => tells.2.2 (by rw [on]; rfl)⟩
  have tcp := tells.1
  generalize step.call = call at one tcp ⊢
  cases call <;> first | exact tcp | cases one

/-- A call that is not on a listener told what one on a socket at most does. -/
theorem TellsSockets.one (tells : TellsSockets o s r more g g' step) (one : onListener step.call = false) :
    TellsOne o s r more g g' step := by
  refine ⟨?_, tells.2.1, fun on => tells.2.2 (by simpa [one] using on)⟩
  have tcp := tells.1
  generalize step.call = call at one tcp ⊢
  cases call <;> first | exact tcp | cases one

end StackAccept
