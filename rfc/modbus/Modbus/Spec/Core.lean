import Modbus.Spec.ProtoSpec

section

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

end Modbus.Work

end
