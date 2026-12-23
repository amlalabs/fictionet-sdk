import IpLayer.Lemmas.V6.Reasm.V6RejoinStatic
import IpLayer.Lemmas.SpecFields.WireFacts

/-! The destination read from a completed native IPv6 reassembly slot. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip fictionet_proto_ip IpLayerWire IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

/-- A successful rejoin leaves the IPv6 destination octets intact when the
next-header field is either in the fixed header or in an extension header. -/
theorem native_ipv6_rejoin_destination {unit joined : Slice U8} {field : Usize}
    {next ecn : U8} (fieldPos : field.val = 6 ∨ 40 ≤ field.val)
    (join : ipv6.rejoin unit field next ecn = ok (true, joined)) :
    joined.length = unit.length ∧ 40 ≤ unit.length ∧
      destination6 (wire joined.val) = destination6 (wire unit.val) := by
  obtain ⟨_, ran, bounds, _, changeBytes⟩ := ok_of_spec (Ipv6Write.ipv6_rejoin unit field next ecn)
  cases Library.ok_inj (ran.symm.trans join)
  have ⟨minimum, _, inUnit⟩ := bounds.mp rfl
  have lengthWire : (wire unit.val).length = unit.length := wire_length _
  have changed := changeBytes rfl
  change wire joined.val =
    (let base := overwrite (overwrite (wire unit.val) field.val [UInt8.ofNat next.val]) 4
      (natBytes 2 (unit.length - 40))
     overwrite base 1
      [UInt8.ofNat (byteAt base 1 / 64 * 64 + (ecn.val % 4) * 16 + byteAt base 1 % 16)])
    at changed
  dsimp only at changed
  have fieldInWire : field.val < (wire unit.val).length := by omega
  rw [overwrite_singleton_eq_set _ _ _ fieldInWire,
    overwrite_nat2_eq_set45 _ _ (by simp only [List.length_set]; omega),
    overwrite_singleton_eq_set _ _ _ (by simp only [List.length_set]; omega)] at changed
  refine ⟨?_, minimum, ?_⟩
  · have lengths := congrArg List.length changed
    simpa only [wire_length, List.length_set] using lengths
  · rw [changed]
    unfold destination6 slice
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop, List.length_set]
    · intro i _ right
      have i16 : i < 16 := by simp only [List.length_take, List.length_drop] at right; omega
      have otherField : field.val ≠ 24 + i := by rcases fieldPos with h | h <;> omega
      simp only [List.getElem_take, List.getElem_drop,
        List.getElem_set_ne (show (1 : Nat) ≠ 24 + i by omega),
        List.getElem_set_ne (show (5 : Nat) ≠ 24 + i by omega),
        List.getElem_set_ne (show (4 : Nat) ≠ 24 + i by omega), List.getElem_set_ne otherField]

/-- Decode the precise unit read back from the native writeback, with the
destination established by the stored bytes of that unit before rejoining. -/
theorem native_ipv6_reassembly_readback_destination
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {idx : Usize}
    {bs unit joined whole : Slice U8} {old : reasm.Slot} {len : Nat}
    {back : Slice U8 → reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {ecn : U8} {destination : U128} {header : ipv6.Packet}
    (slot : UnitMutPost mem r idx bs unit back old len)
    (fieldPos : old.field.val = 6 ∨ 40 ≤ old.field.val)
    (stored : destination6 (wire unit.val) = natBytes 16 destination.val)
    (join : ipv6.rejoin unit old.field old.next ecn = ok (true, joined))
    (read : reasm.Reassembly.unit mem (back joined) idx = ok whole)
    (decode : ipv6.decode ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes whole =
      ok (.Ok header)) : header.destination = destination := by
  obtain ⟨size, minimum, bytes⟩ := native_ipv6_rejoin_destination fieldPos join
  have same := Library.ok_inj (read.symm.trans (slot.write_back joined size).unit_eq)
  subst whole
  obtain ⟨result, ran, readDestination⟩ := ok_of_spec (Ipv6Walk.ipv6_packet_decode joined)
  cases Library.ok_inj (ran.symm.trans decode)
  obtain ⟨_, _, _, _, _, readDestination, _⟩ := readDestination
  have long : 40 ≤ (wire joined.val).length := by
    rw [wire_length]
    change 40 ≤ joined.length
    rwa [size]
  have sameBytes := (IpLayerWireFacts.destination6_natBytes _ long _ readDestination).trans (bytes.trans stored)
  apply UScalar.eq_of_val_eq
  exact natBytes16_inj _ _ (u128_lt _) (u128_lt _) sameBytes

#print axioms native_ipv6_rejoin_destination
#print axioms native_ipv6_reassembly_readback_destination

end StackGlue.Poll
