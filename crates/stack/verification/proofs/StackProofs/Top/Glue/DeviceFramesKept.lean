import StackProofs.Top.Glue.PollNetTraceReplay

/-! # The frames that Link counts are those of the device within the receive limit -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- What Link counts of a device event at the receive limit `limit`. -/
def keptAt {D : Type} (limit : Nat) : PublicDeviceEvent D → Option LinkDeviceFrame
  | .received frame => if frame.val.length ≤ limit then some (.received frame.val) else none
  | .transmitted write => some (.transmitted write.operation.emitted.val)

open PublicObservation in
/-- The frames Link counts are the device events but for the frames past the limit. -/
theorem deviceLinkFrames_keptAt {p : PublicProfile} {limit : Nat} : ∀ (seen : List (PublicObservation p)),
    (∀ frame ∈ framesRead seen, frame.length ≤ limit) →
    (∀ frame ∈ framesOverLimit seen, limit < frame.length) →
    deviceLinkFrames seen = (device seen).filterMap (keptAt limit)
  | [], _, _ => rfl
  | o :: rest, read, over => by
    have ih := deviceLinkFrames_keptAt (limit := limit) rest
      (fun frame h => read frame (by
        unfold framesRead at h ⊢; rw [List.filterMap_cons]; split <;> simp [h]))
      (fun frame h => over frame (by
        unfold framesOverLimit at h ⊢; rw [List.filterMap_cons]; split <;> simp [h]))
    cases o with
    | received f =>
      have short : f.val.length ≤ limit := read f (by simp [framesRead])
      simp [deviceLinkFrames, device, keptAt, short] at ih ⊢; exact ih
    | overLimit f =>
      have long : ¬ f.val.length ≤ limit := Nat.not_le.mpr (over f (by simp [framesOverLimit]))
      simp [deviceLinkFrames, device, keptAt, long] at ih ⊢; exact ih
    | transmitted w => simp [deviceLinkFrames, device, keptAt] at ih ⊢; exact ih
    | _ => simp [deviceLinkFrames, device] at ih ⊢; exact ih

end StackGlue.Poll
