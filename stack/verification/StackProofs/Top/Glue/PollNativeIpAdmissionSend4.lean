import StackProofs.Top.Glue.PollNativeIpAdmissionWire
import IpLayer.Lemmas.SpecFields.Write4
import IpLayer.Lemmas.Queue.SlotPush
import IpLayer.Top.Join.RefusedOwedOnly

/-! `v4::send` from an address the host sends from makes at most one message, which
the host's own check keeps. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

local notation "HostState" => Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6
local notation "Mem" => memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6

/-- The check keeps an IPv4 message written by the host from an address it sends from to
the next hop its routes give. -/
theorem recheck_written4 {view : IpAdmissionView} {clock : U64} {out written : Slice U8}
    {outgoing : fictionet_proto_ip.ipv4.Outgoing} {datagram : Ipv4Datagram} {hop : U32}
    (header : Ipv4Write.HeaderWritten out outgoing written datagram)
    (source : view.sends4 outgoing.source = true)
    (routed : hop4WithStatic view.config view.addresses4 view.redirect4
      (selectRoute4 view.routes4 outgoing.destination clock) outgoing.source outgoing.destination
      outgoing.tos = some hop) :
    view.recheckBoth clock ⟨natBytes 4 hop.val, wire written.val, 0⟩ =
      some ⟨natBytes 4 hop.val, wire written.val, 0⟩ ∧
    Datagram4Of outgoing.protocol.val outgoing.source outgoing.destination
      ⟨natBytes 4 hop.val, wire written.val, 0⟩ := by
  obtain ⟨sound, clean, src, dst, tos, protocol⟩ := encoded4_reads header.encodes header.ihl_eq
  have src' : wireSource4 (wire written.val) = outgoing.source :=
    src.trans (UScalar.eq_of_val_eq header.src_eq)
  have dst' : wireDestination4 (wire written.val) = outgoing.destination :=
    dst.trans (UScalar.eq_of_val_eq header.dst_eq)
  have tos' : wireTos4 (wire written.val) = outgoing.tos :=
    tos.trans (UScalar.eq_of_val_eq header.tos_eq)
  have first : view.recheckBoth clock ⟨natBytes 4 hop.val, wire written.val, 0⟩ =
      view.recheck4 clock ⟨natBytes 4 hop.val, wire written.val, 0⟩ :=
    ite_eq_left (length_natBytes 4 hop.val)
  have kept : view.recheck4 clock ⟨natBytes 4 hop.val, wire written.val, 0⟩ =
      (view.hop4 clock (wire written.val)).map fun next =>
        ⟨natBytes 4 next.val, wire written.val, 0⟩ :=
    ite_eq_left ⟨sound, clean, .inr (by rw [src']; exact source)⟩
  refine ⟨?_, protocol.trans header.protocol_eq, src', dst'⟩
  rw [first, kept, IpAdmissionView.hop4, src', dst', tos', routed]
  rfl

private theorem sizes4 {start length size : Usize} (started : v4.HEADER + 8#usize = ok start)
    (sized : start + size = ok length) :
    v4.HEADER.val = 20 ∧ start.val = 28 ∧ 28 ≤ length.val := by
  have header20 : v4.HEADER.val = 20 := by
    unfold v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl
  have first := UScalar.add_equiv v4.HEADER 8#usize
  have second := UScalar.add_equiv start size
  rw [started] at first
  rw [sized] at second
  have eight : (8#usize : Usize).val = 8 := rfl
  have start28 : start.val = 28 := by have := first.2.1; omega
  exact ⟨header20, start28, by have := second.2.1; omega⟩

/-- `v4::send` from an address the host sends from. -/
theorem made_v4_send {mem : Mem} {host after : HostState} {view : IpAdmissionView}
    (laws : MemLaws mem) (reads : IpAdmissionReads mem host view)
    {ends : U32 × U32} {message : fictionet_proto_ip.icmp.Message} {data : Slice U8}
    (source : view.sends4 ends.1 = true) (run : v4.send mem host ends message data = ok after) :
    IpAdmissionMade mem view (Datagram4Of 1 ends.1 ends.2) host after := by
  have frameOnly : after = IpLayerTop.withOwed host (IpLayerTop.hostOwed after) := by
    have frame := IpLayerTop.v4_send_owed mem host ends message data
    rw [run, bind_ok] at frame
    exact Library.ok_inj frame
  refine ⟨?_, by rw [frameOnly], fun countBound frames owed => ?_⟩
  · rw [frameOnly]
    exact ⟨reads.config, reads.stored, reads.redirect4, reads.addresses4, reads.addresses6,
      reads.routes4, reads.routes6⟩
  obtain ⟨src, dst⟩ := ends
  unfold v4.send at run
  obtain ⟨start, started, run⟩ := Library.bind_ok_inv run
  obtain ⟨length, sized, run⟩ := Library.bind_ok_inv run
  obtain ⟨header20, start28, length28⟩ := sizes4 started sized
  split at run
  · obtain rfl := Library.ok_inj run
    exact ⟨rfl, .inl owed⟩
  obtain ⟨hop, hopped, run⟩ := Library.bind_ok_inv run
  unfold Host.next_hop4_for at hopped
  rw [reads.next_hop4_run, bind_ok] at hopped
  split at run
  · obtain rfl := Library.ok_inj run
    exact ⟨rfl, .inl owed⟩
  rename_i address
  split at hopped
  · cases Library.ok_inj hopped
  rename_i next routed
  obtain ⟨_, made, hopped⟩ := Library.bind_ok_inv hopped
  obtain rfl := Library.ok_inj (made.symm.trans (addrOf_v4 next).1)
  obtain rfl := Option.some.inj (Library.ok_inj hopped)
  by_cases room : host.icmp.len.val < host.icmp.count.val
  swap
  · have full : host.icmp.len.val = host.icmp.count.val :=
      Nat.le_antisymm owed.len_le (Nat.le_of_not_lt room)
    obtain ⟨back, slotted, same⟩ := slot_full mem host.icmp frames owed countBound full
    rw [slotted, bind_ok] at run
    simp only [Std.uncurry_apply_pair] at run
    obtain rfl := Library.ok_inj run
    exact ⟨by rw [same], .inl (by rw [same]; exact owed)⟩
  obtain ⟨place, back, slot⟩ := slot_push mem laws host.icmp frames owed countBound room
  rw [slot.run, bind_ok] at run
  simp only [Std.uncurry_apply_pair] at run
  have nothing {filled : Slice U8} (size : filled.length = place.length) :
      (back (some filled)).count = host.icmp.count ∧
        (Owes mem (back (some filled)) frames ∨
          ∃ frame, Owes mem (back (some filled)) (frames ++ [frame]) ∧
            view.recheckBoth host.now frame = some frame ∧ Datagram4Of 1 src dst frame) := by
    have written := slot.write_back filled (size.trans slot.slot_length)
    exact ⟨written.count_eq, .inl written.owes⟩
  split at run
  · obtain rfl := Library.ok_inj run
    exact nothing rfl
  rename_i fits
  have fits' : length.val ≤ place.length := by
    have := Nat.le_of_not_lt fits
    simpa [Slice.len_val] using this
  obtain ⟨⟨out, back0⟩, window0, run⟩ := Library.bind_ok_inv run
  have size0 (other : Slice U8) := back_to_length (other := other) window0 fits'
  have outSize : out.length = length.val := (size0 out).2.1
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨⟨body, back1⟩, window1, run⟩ := Library.bind_ok_inv run
  have size1 (other : Slice U8) : (back1 other).length = length.val :=
    (back_from_length window1 (by change start.val ≤ _; omega)).trans outSize
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨copied, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨message2, back2⟩, window2, run⟩ := Library.bind_ok_inv run
  have size2 (other : Slice U8) : (back2 other).length = length.val :=
    (back_from_length window2 (by change v4.HEADER.val ≤ _; rw [size1]; omega)).trans (size1 _)
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨⟨goes, sealed⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  split at run
  swap
  · obtain rfl := Library.ok_inj run
    exact nothing (size0 _).1
  obtain ⟨⟨message3, back3⟩, window3, run⟩ := Library.bind_ok_inv run
  have size3 (other : Slice U8) : (back3 other).length = length.val :=
    (back_from_length window3 (by change v4.HEADER.val ≤ _; rw [size2]; omega)).trans (size2 _)
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨⟨wrote, octets⟩, writes, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  split at run
  swap
  · obtain rfl := Library.ok_inj run
    exact nothing (size0 _).1
  rename_i yes
  obtain rfl : wrote = true := yes
  obtain ⟨_, written, post⟩ := ok_of_spec (Ipv4Write.ipv4_header_write (back3 _) _)
  rw [Library.ok_inj (written.symm.trans writes)] at post
  obtain ⟨datagram, header⟩ := Ipv4Write.HeaderWritten.of post
  have octetsSize : octets.length = length.val := header.length_eq.trans (size3 _)
  obtain ⟨pushed, push⟩ := (slot.write_back (back0 octets) ((size0 _).1.trans slot.slot_length)).push
    length (.V4 (core.num.U32.to_be_bytes next)) (fits'.trans (Nat.le_of_eq slot.slot_length))
  obtain ⟨_, ran, run⟩ := Library.bind_ok_inv run
  obtain rfl := Library.ok_inj (push.run.symm.trans ran)
  obtain rfl := Library.ok_inj run
  refine ⟨push.count_eq, .inr ⟨_, push.owes, ?_⟩⟩
  rw [(addrOf_v4 next).2, (size0 octets).2.2 octetsSize]
  have made := recheck_written4 header source routed
  have icmp : v4.ICMP.val = 1 := by unfold v4.ICMP; rfl
  exact ⟨made.1, by rw [← icmp]; exact made.2⟩

#print axioms made_v4_send

end StackGlue.Poll
