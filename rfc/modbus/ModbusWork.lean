import ModbusProtoSpec

/-! Work of the executable TCP framing specification. A unit is a list
cell inspection or a scalar/header test. Scalar arithmetic
uses the usual word-operation model. This is not a CPU-time theorem.

The availability scan is the second projection of the very `scanPrefix`
called by `decodeFrame`. The two other prefix traversals are `take` and
`drop`. Neither visits bytes beyond the declared PDU. No suffix-length
traversal is hidden in the charge for a frame.
-/

namespace Modbus.Work


/- Modbus text (verbatim):
  None: this definition states no rule of the documents (work bound of the frame reader, cost measure).
-/
def frameWork : Bytes → Nat
  | _ :: _ :: _ :: _ :: l1 :: l0 :: _ :: tail =>
      let len := be16 l1 l0
      if len < 2 then 10
      else if len > maxPduLength + 1 then 10
      else 10 + (scanPrefix (len - 1) tail).2 + 2 * (len - 1)
  | _ => 10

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

/- Modbus text (verbatim):
  None: this definition states no rule of the documents (work bound of the stream reader, cost measure).
-/
/-- The cost follows exactly the recursive calls of `readStream`, including
the last incomplete or malformed frame. -/
def streamWork (bs : Bytes) : Nat :=
  match _h : decodeFrame bs with
  | .adu _ rest => frameWork bs + streamWork rest
  | _ => frameWork bs
termination_by bs.length
decreasing_by exact decodeFrame_adu_shorter _h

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

#print axioms frame_work_bound
#print axioms stream_work_bound
#print axioms stream_adu_bound

end Modbus.Work
