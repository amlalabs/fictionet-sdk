import StackProofs.Top.Glue.PollNativeIpAdmissionMade
import IpLayer.Lemmas.SpecFields.WireSpec
import Ipv6Write
import Ipv4Write
import Ip.Facts.EncodeUnique
import IpLayer.Lemmas.WireMut

/-! The header native writes is one the host's own check reads back: sound, with no
options, and with the source, destination, Type of Service and protocol given. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

/-- An encoding is sound, and its octets name what it carries. -/
theorem encoded4_reads {datagram : Ipv4Datagram} {bytes : List UInt8}
    (written : Ipv4Encodes datagram bytes) :
    WellFormed4 bytes ∧
      wireSource4 bytes = ⟨datagram.header.src⟩ ∧ wireDestination4 bytes = ⟨datagram.header.dst⟩ ∧
      wireTos4 bytes = ⟨datagram.header.tos⟩ ∧ v4Protocol bytes = datagram.header.protocol.toNat := by
  have fields := written.fields
  obtain ⟨long, version, ihl, header, checksum⟩ := FictionetSpec.Ip.Witness.valid_trusted fields.valid
  obtain ⟨_, _, _, _, _, options, _, rfl⟩ := FictionetSpec.Ip.Witness.meaning_parts fields.meaning
  have total := fields.length_eq
  refine ⟨⟨long, version, ihl, ?_, Nat.le_of_eq total.symm, checksum⟩, rfl, rfl, rfl, ?_⟩
  · unfold v4HeaderLen at header; omega
  · change _ = (BitVec.ofNat 8 (v4Protocol bytes)).toNat
    rw [BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt (FictionetSpec.Ip.Witness.byteAt_lt bytes 9)).symm

/-- An encoding with a header of twenty octets has no option to refuse. -/
theorem encoded4_clean {datagram : Ipv4Datagram} {bytes : List UInt8}
    (written : Ipv4Encodes datagram bytes) (plain : datagram.header.ihl.toNat = 5) : Clean4 bytes := by
  obtain ⟨_, _, _, _, _, _, _, rfl⟩ := FictionetSpec.Ip.Witness.meaning_parts written.fields.meaning
  have five : v4Ihl bytes = 5 := by
    have small : v4Ihl bytes < 2 ^ 4 := by unfold v4Ihl; omega
    rw [← Nat.mod_eq_of_lt small, ← BitVec.toNat_ofNat]
    exact plain
  have size : (header4 bytes).length ≤ 20 := by
    rw [header4, List.length_take, five]; omega
  have nothing : (header4 bytes).drop 20 = [] := List.drop_eq_nil_of_le size
  constructor
  · rw [optionsFault4, nothing]
    simp [optionFault, frameIpv4Options, interpretAll]
  · rw [routeOpen4, nothing]
    simp [frameIpv4Options, interpretAll]

/-- A slice as long as before, after a window of it was written back. -/
theorem back_to_length {whole part other : Slice U8} {back : Slice U8 → Slice U8}
    {range : core.ops.range.RangeTo Usize}
    (run : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      whole range = ok (part, back)) (fits : range.end.val ≤ whole.length) :
    (back other).length = whole.length ∧ part.length = range.end.val ∧
      (other.length = range.end.val → (back other).val.take range.end.val = other.val) := by
  obtain ⟨_, _, ran, window⟩ := slice_to_mut_ok whole range fits
  obtain ⟨samePart, sameBack⟩ := Library.ok_pair_inj (run.symm.trans ran)
  subst samePart sameBack
  have same : (back other).length = whole.length := by
    simp [Slice.length, window.back_eq, List.length_setSlice!]
  refine ⟨same, window.length_eq, fun size => ?_⟩
  have size' : other.val.length = range.end.val := size
  have fits' : range.end.val ≤ whole.val.length := fits
  rw [window.back_eq]
  unfold List.setSlice!
  simp only [Nat.zero_add, Nat.sub_zero, List.take_zero, List.nil_append, size',
    Nat.min_eq_left fits']
  rw [List.take_append_of_le_length (by simp [size']), List.take_take, Nat.min_self,
    List.take_of_length_le (by rw [size'])]

theorem back_from_length {whole part other : Slice U8} {back : Slice U8 → Slice U8}
    {range : core.ops.range.RangeFrom Usize}
    (run : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
      whole range = ok (part, back)) (fits : range.start.val ≤ whole.length) :
    (back other).length = whole.length := by
  obtain ⟨_, _, ran, window⟩ := slice_from_mut_ok whole range fits
  obtain ⟨samePart, sameBack⟩ := Library.ok_pair_inj (run.symm.trans ran)
  subst samePart sameBack
  simp [Slice.length, window.back_eq, List.length_setSlice!]

theorem back_range_length {whole part other : Slice U8} {back : Slice U8 → Slice U8}
    {range : core.ops.range.Range Usize}
    (run : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8)
      whole range = ok (part, back)) (ordered : range.start.val ≤ range.end.val)
    (fits : range.end.val ≤ whole.length) : (back other).length = whole.length := by
  obtain ⟨_, _, ran, window⟩ := slice_range_mut_ok whole range ordered fits
  obtain ⟨samePart, sameBack⟩ := Library.ok_pair_inj (run.symm.trans ran)
  subst samePart sameBack
  simp [Slice.length, window.back_eq, List.length_setSlice!]

end StackGlue.Poll
