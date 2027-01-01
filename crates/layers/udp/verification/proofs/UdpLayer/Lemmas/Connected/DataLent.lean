import DatagramsInterface.Lemmas.Read
import ProtoUdp.Effect.DatagramRead

/-! # Where the data of a UDP datagram stands in the octets it was read from -/

open Aeneas Aeneas.Std Result
open DatagramsEffect (withinSlice)
open fictionet_proto_udp

set_option autoImplicit false

namespace UdpLayerRfc

/-- They begin right behind the eight octets of the header. -/
private theorem data_lent {octets : Slice U8} {read : datagram.Datagram} (parsed : datagram.read octets = ok (.Ok read)) :
    8 + read.data.length ≤ octets.length ∧ read.data.val = (octets.val.drop 8).take read.data.length := by
  cases ProtoUdpEffect.datagram_read_to_run parsed with
  | ok _ _ slices =>
    cases slices with
    | mk _ _ lent =>
      have eight : udp.HEADER_LEN.val = 8 := by simp [udp.HEADER_LEN]
      unfold core.slice.index.Slice.index core.slice.index.SliceIndexRangeUsizeSlice at lent
      simp only [core.slice.index.SliceIndexRangeUsizeSlice.index] at lent
      split at lent
      · next inside =>
        have least : udp.HEADER_LEN.val ≤ _ := inside.1
        rw [← (Result.ok.injEq ..).mp lent]
        simp only [Slice.length, Slice.from_val, List.slice, List.length_take, List.length_drop, eight] at inside least ⊢
        constructor
        · omega
        · rw [Nat.min_eq_left (by omega)]
      · simp at lent

/-- So they do in the packet that lends the octets from `start` to `end_`. -/
theorem data_placed {packet : Slice U8} {start end_ : U32} {read : datagram.Datagram}
    (parsed : datagram.read (withinSlice packet (UScalar.cast .Usize start) (UScalar.cast .Usize end_)) =
      ok (.Ok read)) :
    start.val + 8 + read.data.length ≤ end_.val ∧ end_.val ≤ packet.length ∧
      read.data.val = (packet.val.drop (start.val + 8)).take read.data.length := by
  obtain ⟨inside, is⟩ := data_lent parsed
  rw [Slice.length, Slice.length, DatagramsInterface.withinSlice_val] at inside
  rw [DatagramsInterface.withinSlice_val] at is
  split at inside
  · next placed =>
    rw [ite_eq_left placed] at is
    simp only [U32.cast_Usize_val_eq, List.slice, List.length_take, List.length_drop] at inside is placed
    refine ⟨by simp only [Slice.length]; omega, placed.2, ?_⟩
    rw [is, List.drop_take, List.drop_drop, List.take_take]
    simp only [Slice.length]
    congr 1
    omega
  · simp at inside

end UdpLayerRfc
