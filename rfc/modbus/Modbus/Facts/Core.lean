import Modbus.Facts.ProtoSpec
import Modbus.Spec.Core

section

namespace Modbus.Work
theorem frame_work_bound (bs : Bytes) : frameWork bs ≤ 770 := by
  unfold frameWork
  split
  · rename_i t1 t0 p1 p0 l1 l0 u tail
    dsimp only
    split
    · omega
    · split
      · omega
      · have := scanPrefix_work (be16 l1 l0 - 1) tail
        simp only [maxPduLength] at *
        omega
  · omega

theorem stream_work_bound (bs : Bytes) : streamWork bs ≤ 770 * (bs.length + 1) := by
  induction bs using (measure List.length).wf.induction with
  | h bs ih =>
    rw [streamWork.eq_def]
    split
    · rename_i a rest decoded
      have shorter := decodeFrame_adu_shorter decoded
      have bound := ih rest shorter
      have frame := frame_work_bound bs
      omega
    · have := frame_work_bound bs; omega

/-- This counts the ADUs the stream reader returns,
rather than an unrelated output counter. -/
theorem stream_adu_bound (bs : Bytes) : (readStream bs).1.length ≤ bs.length := by
  induction bs using (measure List.length).wf.induction with
  | h bs ih =>
    match decoded : decodeFrame bs with
    | .adu a rest =>
      rw [readStream_of_adu decoded]
      have shorter := decodeFrame_adu_shorter decoded
      have bound := ih rest shorter
      simp only [List.length_cons]
      omega
    | .needMore => rw [readStream_of_needMore decoded]; simp
    | .error e =>
      obtain ⟨_, _, _, _, _, _, _, _, _, same⟩ := readStream_of_error decoded
      rw [same]; simp

end Modbus.Work

end
