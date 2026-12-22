import StackProofs.Top.Glue.PollNativeIpAdmissionWire
import IpLayer.Lemmas.Queue.SlotPush
import IpLayer.Top.Join.RefusedOwedOnly

/-! `v6::send` from an address the host sends from makes at most one message, which
the host's own check keeps. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue
open FictionetSpec.Ip FictionetSpec.Ip.Host
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

private theorem sum_val {x y z : Usize} (run : x + y = ok z) : z.val = x.val + y.val := by
  have sum := UScalar.add_equiv x y
  rw [run] at sum
  exact sum.2.1

private theorem word6_of {word : U128} {value : Nat} (same : value = word.val) :
    (⟨BitVec.ofNat 128 value⟩ : U128) = word := by
  subst same
  apply UScalar.eq_of_val_eq
  change (BitVec.ofNat _ word.bv.toNat).toNat = word.bv.toNat
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt word.bv.isLt

/-- The check keeps an IPv6 packet of forty octets or more that names an address the host
sends from, to the next hop its routes give. -/
theorem recheck_written6 {view : IpAdmissionView} {clock : U64} {bytes : List UInt8}
    {source destination hop : U128} (long : 40 ≤ bytes.length) (version : v6Version bytes = 6)
    (src : v6Src bytes = source.val) (dst : v6Dst bytes = destination.val)
    (next : v6NextHeader bytes = 58) (sends : view.sends6 source = true)
    (routed : hop6Of ((selectRoute6 view.routes6 destination clock).getD view.config.gateway6)
      view.addresses6 destination = some hop) :
    view.recheckBoth clock ⟨natBytes 16 hop.val, bytes, 0⟩ =
      some ⟨natBytes 16 hop.val, bytes, 0⟩ ∧
    Control6Of source destination ⟨natBytes 16 hop.val, bytes, 0⟩ := by
  have src' : wireSource6 bytes = source := word6_of src
  have dst' : wireDestination6 bytes = destination := word6_of dst
  have second : view.recheckBoth clock ⟨natBytes 16 hop.val, bytes, 0⟩ =
      view.recheck6 clock ⟨natBytes 16 hop.val, bytes, 0⟩ :=
    ite_eq_right (by rw [length_natBytes]; decide)
  have kept : view.recheck6 clock ⟨natBytes 16 hop.val, bytes, 0⟩ =
      (view.hop6 clock bytes).map fun next => ⟨natBytes 16 next.val, bytes, 0⟩ :=
    ite_eq_left ⟨long, version, .inr (by rw [src']; exact sends)⟩
  refine ⟨?_, next, src', dst'⟩
  rw [second, kept, IpAdmissionView.hop6, dst', routed]
  rfl

/-- `v6::send` from an address the host sends from. -/
theorem made_v6_send {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {host after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {view : IpAdmissionView}
    (laws : MemLaws mem) (reads : IpAdmissionReads mem host view)
    {ends : U128 × U128} {message : fictionet_proto_ip.icmp.Message} {data : Array (Slice U8) 3#usize}
    {room : Usize} (source : view.sends6 ends.2 = true)
    (run : v6.send mem host ends message data room = ok after) :
    IpAdmissionMade mem view (Control6Of ends.2 ends.1) host after := by
  have frameOnly : after = IpLayerTop.withOwed host (IpLayerTop.hostOwed after) := by
    have frame := IpLayerTop.v6_send_owed mem host ends message data room
    rw [run, bind_ok] at frame
    exact Library.ok_inj frame
  refine ⟨?_, by rw [frameOnly], fun countBound frames owed => ?_⟩
  · rw [frameOnly]
    exact ⟨reads.config, reads.stored, reads.redirect4, reads.addresses4, reads.addresses6,
      reads.routes4, reads.routes6⟩
  obtain ⟨dst, src⟩ := ends
  have header40 : v6.HEADER.val = 40 := by
    unfold v6.HEADER fictionet_proto_ip.ipv6.HEADER; rfl
  unfold v6.send at run
  obtain ⟨d0, _, run⟩ := Library.bind_ok_inv run
  dsimp only at run
  split at run
  · obtain rfl := Library.ok_inj run; exact ⟨rfl, .inl owed⟩
  obtain ⟨d1, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · obtain rfl := Library.ok_inj run; exact ⟨rfl, .inl owed⟩
  obtain ⟨d2, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · obtain rfl := Library.ok_inj run; exact ⟨rfl, .inl owed⟩
  obtain ⟨start, started, run⟩ := Library.bind_ok_inv run
  obtain ⟨l0, sum0, run⟩ := Library.bind_ok_inv run
  obtain ⟨l1, sum1, run⟩ := Library.bind_ok_inv run
  obtain ⟨length, sum2, run⟩ := Library.bind_ok_inv run
  have start48 : start.val = 48 := by rw [sum_val started, header40]; rfl
  have v0 := sum_val sum0
  have v1 := sum_val sum1
  have v2 := sum_val sum2
  obtain ⟨hop, hopped, run⟩ := Library.bind_ok_inv run
  unfold Host.next_hop6 at hopped
  rw [reads.next_hop6_run] at hopped
  split at run
  · obtain rfl := Library.ok_inj run; exact ⟨rfl, .inl owed⟩
  rename_i address
  obtain ⟨next, routed, rfl⟩ := Option.map_eq_some_iff.mp (Library.ok_inj hopped)
  by_cases free : host.icmp.len.val < host.icmp.count.val
  swap
  · have full : host.icmp.len.val = host.icmp.count.val :=
      Nat.le_antisymm owed.len_le (Nat.le_of_not_lt free)
    obtain ⟨back, slotted, same⟩ := slot_full mem host.icmp frames owed countBound full
    rw [slotted, bind_ok] at run
    simp only [Std.uncurry_apply_pair] at run
    obtain rfl := Library.ok_inj run
    exact ⟨by rw [same], .inl (by rw [same]; exact owed)⟩
  obtain ⟨place, back, slot⟩ := slot_push mem laws host.icmp frames owed countBound free
  rw [slot.run, bind_ok] at run
  simp only [Std.uncurry_apply_pair] at run
  have nothing {filled : Slice U8} (size : filled.length = place.length) :
      (back (some filled)).count = host.icmp.count ∧
        (Owes mem (back (some filled)) frames ∨
          ∃ frame, Owes mem (back (some filled)) (frames ++ [frame]) ∧
            view.recheckBoth host.now frame = some frame ∧ Control6Of src dst frame) := by
    have written := slot.write_back filled (size.trans slot.slot_length)
    exact ⟨written.count_eq, .inl written.owes⟩
  split at run
  · obtain rfl := Library.ok_inj run; exact nothing rfl
  rename_i fits
  have fits' : length.val ≤ place.length := by
    have := Nat.le_of_not_lt fits
    simpa [Slice.len_val] using this
  obtain ⟨⟨out, back0⟩, window0, run⟩ := Library.bind_ok_inv run
  have size0 (other : Slice U8) := back_to_length (other := other) window0 fits'
  have outSize : out.length = length.val := (size0 out).2.1
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨end0, e0, run⟩ := Library.bind_ok_inv run
  have ve0 := sum_val e0
  obtain ⟨⟨_, back1⟩, window1, run⟩ := Library.bind_ok_inv run
  have size1 (other : Slice U8) : (back1 other).length = length.val :=
    (back_range_length window1 (by change start.val ≤ end0.val; omega)
      (by change end0.val ≤ _; omega)).trans outSize
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨at0, a0, run⟩ := Library.bind_ok_inv run
  have va0 := sum_val a0
  obtain ⟨end1, e1, run⟩ := Library.bind_ok_inv run
  have ve1 := sum_val e1
  obtain ⟨⟨_, back2⟩, window2, run⟩ := Library.bind_ok_inv run
  have size2 (other : Slice U8) : (back2 other).length = length.val :=
    (back_range_length window2 (by change at0.val ≤ end1.val; omega)
      (by change end1.val ≤ _; rw [size1]; omega)).trans (size1 _)
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨at1, a1, run⟩ := Library.bind_ok_inv run
  have va1 := sum_val a1
  obtain ⟨⟨_, back3⟩, window3, run⟩ := Library.bind_ok_inv run
  have size3 (other : Slice U8) : (back3 other).length = length.val :=
    (back_from_length window3 (by change at1.val ≤ _; rw [size2]; omega)).trans (size2 _)
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, back4⟩, window4, run⟩ := Library.bind_ok_inv run
  have size4 (other : Slice U8) : (back4 other).length = length.val :=
    (back_from_length window4 (by change v6.HEADER.val ≤ _; rw [size3]; omega)).trans (size3 _)
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨⟨answer, _⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  split at run
  swap
  · obtain rfl := Library.ok_inj run; exact nothing (size0 _).1
  split at run
  swap
  · obtain rfl := Library.ok_inj run; exact nothing (size0 _).1
  obtain ⟨⟨_, back5⟩, window5, run⟩ := Library.bind_ok_inv run
  have size5 (other : Slice U8) : (back5 other).length = length.val :=
    (back_from_length window5 (by change v6.HEADER.val ≤ _; rw [size4]; omega)).trans (size4 _)
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨⟨wrote, octets⟩, writes, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  split at run
  swap
  · obtain rfl := Library.ok_inj run; exact nothing (size0 _).1
  rename_i yes
  obtain ⟨_, written, post⟩ := ok_of_spec
    (Ipv6Write.ipv6_header_write ⟨fun _ => false, fun _ => false, fun _ => 0⟩ (back5 _) _)
  rw [Library.ok_inj (written.symm.trans writes), yes] at post
  obtain ⟨long, _, _, kept, _, version, _, _, _, nextEq, _, srcEq, dstEq, _⟩ := post
  have octetsSize : octets.length = length.val := kept.trans (size5 _)
  obtain ⟨pushed, push⟩ := (slot.write_back (back0 octets) ((size0 _).1.trans slot.slot_length)).push
    length (.V6 (core.num.U128.to_be_bytes next)) (fits'.trans (Nat.le_of_eq slot.slot_length))
  obtain ⟨_, ran, run⟩ := Library.bind_ok_inv run
  obtain rfl := Library.ok_inj (push.run.symm.trans ran)
  obtain rfl := Library.ok_inj run
  refine ⟨push.count_eq, .inr ⟨_, push.owes, ?_⟩⟩
  rw [(addrOf_v6 next).2, (size0 octets).2.2 octetsSize]
  exact recheck_written6 (by rw [wire_length]; exact (show 40 ≤ length.val by omega).trans (Nat.le_of_eq octetsSize.symm)) version srcEq dstEq
    (nextEq.trans (by unfold v6.ICMP6 fictionet_proto_ip.ipv6.ICMPV6; rfl)) source routed

#print axioms made_v6_send

end StackGlue.Poll
