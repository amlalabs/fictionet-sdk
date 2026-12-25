import IpWork.ArenaOwnershipWork
import IpWork.ArenaPlacementFrame
import IpWork.Loops.Shift
import IpWork.ProtocolHelpers
import FictionetLayerIpCounted.reasm_Reassembly_bring
import FictionetLayerIpCounted.reasm_Reassembly_position

/-! # Work of joining an IPv6 fragment to its datagram -/

open Aeneas Aeneas.Std Result Counted

counted_work fictionet_proto_ip.Counted.ipv6.ecn
counted_work fictionet_layer_ip.Counted.reasm.Reassembly.position

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type _} (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
  (self : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) («at» : Usize)

theorem reasm.Reassembly.bring.work (start from_ len : Usize) (N : Nat)
    (hRef : ∀ a bytes, mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref a = ok bytes → bytes.length ≤ N)
    (hMut : ∀ a bytes back, mem.coreconvertAsMutSelf_ReassemblySliceU8Inst.as_mut a = ok (bytes, back) →
      bytes.length ≤ N) :
    Bounded (reasm.Reassembly.bring mem self «at» start from_ len) (200 + 20 * N + len.val) := by
  have touches := fun r start_ end_ => reasm.Reassembly.touches.work mem r «at» start_ end_ N hRef
  have marks := fun r start_ end_ => reasm.Reassembly.mark.work mem r «at» start_ end_ N hMut
  have shifts := reasm.shift.work
  unfold reasm.Reassembly.bring
  bound_done_split

theorem reasm.Reassembly.bring_count (start from_ len : Usize) (out) (c : Nat)
    (h : (reasm.Reassembly.bring mem self «at» start from_ len).run = ok (out, c)) :
    out.2.count = self.count := by
  unfold reasm.Reassembly.bring at h
  run_walk h
  · rw [(Counted.run_pure_value_ok h).1]
  · rw [(Counted.run_pure_value_ok h).1]
    have marked := reasm.Reassembly.mark_count mem _ _ _ _ _ _ (by assumption)
    exact marked

theorem v6.join_count (placed : reasm.Placed) (f : fictionet_proto_ip.ipv6.Fragment)
    (hd : fictionet_proto_ip.ipv6.Packet) (cast : fictionet_interface_packets.LinkCast) (head : Slice U8) (out) (c : Nat)
    (h : (v6.join mem self «at» placed f hd cast head).run = ok (out, c)) : out.2.count = self.count := by
  unfold v6.join at h
  run_walk h
  all_goals
    rw [(Counted.run_pure_value_ok h).1]
    dsimp only
    repeat first
      | rfl
      | refine (reasm.Reassembly.abandon_count mem _ _ _ _ (by assumption)).trans ?_
      | refine (reasm.Reassembly.free_count mem _ _ (by assumption)).trans ?_
      | refine (reasm.Reassembly.keep_headers_count mem _ _ _ _ _ (by assumption)).trans ?_
      | refine (reasm.Reassembly.mark_ecn_count mem _ _ _ _ _ (by assumption)).trans ?_
      | refine (reasm.Reassembly.ends_count mem _ _ _ _ _ _ (by assumption)).trans ?_

theorem v6.join.work (placed : reasm.Placed) (f : fictionet_proto_ip.ipv6.Fragment)
    (hd : fictionet_proto_ip.ipv6.Packet) (cast : fictionet_interface_packets.LinkCast) (head : Slice U8) (N : Nat)
    (hRef : ∀ a bytes, mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref a = ok bytes → bytes.length ≤ N)
    (hMut : ∀ a bytes back, mem.coreconvertAsMutSelf_ReassemblySliceU8Inst.as_mut a = ok (bytes, back) →
      bytes.length ≤ N) :
    Bounded (v6.join mem self «at» placed f hd cast head) (2000 + 100 * N + 10 * self.count.val) := by
  have hComplete := fun r => reasm.Reassembly.complete.work mem r «at» N hRef
  have hKeep := fun r headers => reasm.Reassembly.keep_headers.work mem r «at» headers N hMut
  have hFree := fun r => reasm.Reassembly.free.work mem r «at» (hMut r.memory)
  have hEnds := reasm.Reassembly.ends_count mem
  have hEcn := reasm.Reassembly.mark_ecn_count mem
  have hKept := reasm.Reassembly.keep_headers_count mem
  have hQuote : ∀ (a : Array U8 8#usize) (s : Slice U8) back,
      (lift (Array.to_slice_mut a) : Result (Slice U8 × (Slice U8 → Array U8 8#usize))) = ok (s, back) → s.length = 8 :=
    fun a s back h => by cases Library.ok_inj h; simp
  unfold v6.join
  bound_done_split

end fictionet_layer_ip.Counted
