import FictionetLayerTcp
import Pool
import TcpLayer.Lemmas.Data.Arrive.Text.ArriveResetSyncRttSpec

/-! # TcpLayerTopDataRunsMem: the octet count `hold_early` stores

`arrive.Conn.hold_early` stores `count = min text (limit - offset)` octets at
`offset = position - RCV.NXT`, where `limit` is the least of the receive window,
the ring's room and the room before a kept FIN. `arrive_hold_early_bytes_spec_Count`
names what the rest of the proof reads from that count. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopDataRunsMem

/-- What `arrive_hold_early_bytes_spec` reads of the count `cnt` that
`hold_early` stores at `offset`, for ring capacity `cap` and length `len`. -/
structure arrive_hold_early_bytes_spec_Count {B E : Type}
    (c : conn.Conn B E) (cap : Nat) (at_ text : Usize) (bytes : Slice U8)
    (position offset cnt : U64) : Prop where
  offset_val : offset.val = position.val - c.recv.next.val
  window : cnt.val ≤ min text.val (c.recv.edge.val - position.val)
  fin : c.recv.next.val ≤ c.recv_cold.early_fin.val →
    position.val + cnt.val ≤ c.recv_cold.early_fin.val
  room : offset.val + cnt.val ≤ cap - c.recv_buffer.len.val
  edge : position.val + cnt.val ≤ c.recv.edge.val
  end_u64 : position.val + cnt.val ≤ U64.max
  bytes_fit : at_.val + cnt.val ≤ bytes.length
  at_usize : at_.val + cnt.val ≤ Usize.max
  count_usize : (UScalar.cast .Usize cnt).val = cnt.val
  offset_usize : (UScalar.cast .Usize offset).val = offset.val

/-- The count facts from the limits `hold_early` computes: `limit` is at most the
window, the room and (with a kept FIN at or past RCV.NXT) the room before the FIN,
the offset is below it, and the count is `min text (limit - offset)`. -/
theorem arrive_hold_early_bytes_spec_count {B E : Type}
    (c : conn.Conn B E) (cap : Nat) (at_ text : Usize) (bytes : Slice U8)
    (position offset limit cnt : U64)
    (offsetVal : offset.val = position.val - c.recv.next.val)
    (below : offset.val < limit.val)
    (limitWindow : limit.val ≤ c.recv.edge.val - c.recv.next.val)
    (limitRoom : limit.val ≤ cap - c.recv_buffer.len.val)
    (limitFin : c.recv.next.val ≤ c.recv_cold.early_fin.val →
      limit.val ≤ c.recv_cold.early_fin.val - c.recv.next.val)
    (countVal : cnt.val = min text.val (limit.val - offset.val))
    (segment : at_.val + text.val ≤ bytes.length)
    (ahead : c.recv.next.val ≤ position.val)
    (edgeMax : c.recv.edge.val ≤ U64.max)
    (capMax : cap ≤ Usize.max / 2) :
    arrive_hold_early_bytes_spec_Count c cap at_ text bytes position offset cnt := by
  have countText : cnt.val ≤ text.val := countVal ▸ Nat.min_le_left _ _
  have countLimit : cnt.val ≤ limit.val - offset.val := countVal ▸ Nat.min_le_right _ _
  have edge : position.val + cnt.val ≤ c.recv.edge.val := by omega
  have bytesMax : bytes.length ≤ Usize.max := by
    have := (Slice.len bytes).hBounds
    rw [Slice.len_val] at this
    rw [Usize.max_def]
    simp only [Usize.numBits, UScalarTy.numBits] at this ⊢
    omega
  have textMax : text.val ≤ Usize.max := by
    have := text.hBounds
    rw [Usize.max_def]
    simp only [Usize.numBits, UScalarTy.numBits] at this ⊢
    omega
  exact {
    offset_val := offsetVal
    window := Nat.le_min.mpr ⟨countText, by omega⟩
    fin := fun kept => by have := limitFin kept; omega
    room := by omega
    edge := edge
    end_u64 := Nat.le_trans edge edgeMax
    bytes_fit := by omega
    at_usize := by omega
    count_usize := TcpLayerTopDataArriveText.cast_u64_usize cnt (by omega)
    offset_usize := TcpLayerTopDataArriveText.cast_u64_usize offset (by omega) }

/-- The octets `hold_early` slices out of the segment: `cnt` of them, read from
`at_` on. -/
theorem arrive_hold_early_bytes_spec_slice (bytes s : Slice U8) (at_ stop : Usize) (cnt : Nat)
    (stopVal : stop.val = at_.val + cnt) (fits : at_.val + cnt ≤ bytes.length)
    (sliceVal : s.val = List.slice at_.val stop.val bytes.val)
    (sliceLen : s.length = stop.val - at_.val) :
    s.length = cnt ∧ ∀ j, j < cnt → s.val.getD j 0#u8 = bytes.val.getD (at_.val + j) 0#u8 := by
  have length : s.length = cnt := by omega
  refine ⟨length, fun j below => ?_⟩
  have inSlice : j < s.val.length := by change j < s.length; omega
  have inBytes : at_.val + j < bytes.val.length := by change at_.val + j < bytes.length; omega
  rw [List.getD_eq_getElem _ _ inSlice, List.getD_eq_getElem _ _ inBytes]
  have read : s.val[j]? = bytes.val[at_.val + j]? := by
    rw [sliceVal]
    simp only [List.slice, List.getElem?_take_of_lt (by omega : j < stop.val - at_.val),
      List.getElem?_drop]
  rw [List.getElem?_eq_getElem inSlice, List.getElem?_eq_getElem inBytes] at read
  exact Option.some.inj read

end TcpLayerTopDataRunsMem
