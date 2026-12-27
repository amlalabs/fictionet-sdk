import StackProofs.Top.Accept.HeardInFrames
import StackProofs.Top.Accept.NoneLearned
import StackProofs.Top.Glue.PollNetTraceStepsMade

/-! # Where Link reads no frame, it takes in no Neighbor Discovery message -/

open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {state state' : p.State} {m next : PublicModel p} {seen : List (PublicObservation p)}

/-- **No message was taken in** in a part of a run in which Link read no frame. -/
theorem no_message (before : PublicReached p state m) (after : PublicReached p state' next) (follows : m.Follows seen next)
    (unread : PublicObservation.Unread seen) {own : _root_.Link.Calls.Ev}
    (member : .normal own ∈ PublicObservation.linkSteps seen) : NoMessage own := by
  have read := frames_le_read before after follows
  rw [show Machines.Calls.arrivals _ = [] from unread, List.length_nil, Nat.le_zero, List.countP_eq_zero] at read
  cases own with
  | nd => exact absurd rfl (read (.frame _) (List.mem_flatMap.mpr ⟨_, member, List.mem_singleton_self _⟩))
  | _ => trivial

#print axioms no_message

end StackAccept
