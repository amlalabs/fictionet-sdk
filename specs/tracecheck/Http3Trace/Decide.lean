import Http3Writing

namespace Http3Trace
open Http3Spec

private theorem encodable_iff (f : Frame) :
    (∃ bytes, EncodesFrame f bytes) ↔ (Writing.writeFrame f).isSome = true := by
  constructor
  · rintro ⟨bytes, h⟩
    obtain ⟨_, written⟩ := Writing.writeFrame_complete h
    simp [written]
  · cases written : Writing.writeFrame f with
    | none => simp
    | some bytes => exact fun _ => ⟨bytes, Writing.writeFrame_sound written⟩

instance (f : Frame) : Decidable (∃ bytes, EncodesFrame f bytes) :=
  decidable_of_iff _ (encodable_iff f).symm

instance (f : Frame) : Decidable (SendableFrame f) := by
  cases f <;> unfold SendableFrame <;> infer_instance

end Http3Trace
