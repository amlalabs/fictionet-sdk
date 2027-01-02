import IpWork.MutableUnitFrame
import IpWork.ArenaOwnershipWork
import IpWork.RejoinWork
import IpWork.ReadV4
import IpWork.QueueRerouteCalls
import IpWork.V4DeliveryCapacity
import FictionetLayerIpCounted.v4_on_arrival_net_loop
import FictionetLayerIp.Groups.v4_reassembled
import FictionetLayerIpCounted.v4_reassembled

/-! # Work from the actual arena and host dimensions -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)

noncomputable def v4.reassembledBound (n count len v r g : Nat) : Nat :=
  100000 + 5000 * n + 200 * v + 200 * r + 10 * count +
    v * (20 + 4 * v + 4 * r) +
    3 * (v * (40 + 4 * r + 2 * g + 2 * v) +
      (40 + 4 * r + 2 * g + 2 * v)) +
    2 * len * (3 + icmp.Icmp.place.cost + icmp.Icmp.on_path4.cost) +
    roomForAnswerBound len

theorem v4.reassembledBound_mono {n c l l' v r g : Nat} (more : l ≤ l') :
    v4.reassembledBound n c l v r g ≤ v4.reassembledBound n c l' v r g :=
  Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 more)) _) (roomForAnswerBound_mono more)

seal v4.echo v4.handle_redirect in
theorem v4.reassembled_capacity_work
  (ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : Std.U64) («at» : Std.Usize) (N : Nat)
    (hRead : ∀ a bytes, mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref a =
      ok bytes → bytes.length ≤ N)
    (hMut : ∀ a bytes back, mem.coreconvertAsMutSelf_ReassemblySliceU8Inst.as_mut a =
      ok (bytes, back) → bytes.length ≤ N)
    (waits : icmp.Icmp.Waits mem ip.host.icmp) :
    Bounded (v4.reassembled mem ip now «at»)
      (v4.reassembledBound N ip.reasm.count.val ip.host.icmp.len.val
        ip.host.v4_len.val ip.host.routes4_len.val ip.host.groups4_len.val) := by
  have hMutView := reasm.Reassembly.unit_mut_capacity mem ip.reasm «at» N
    (hMut ip.reasm.memory)
  have hReadView := fun r j => reasm.Reassembly.unit_capacity mem r j N
    (hRead r.memory)
  have hHold := fun r j => reasm.Reassembly.hold_capacity_work mem r j N hMut
  have hFree := fun r j => reasm.Reassembly.free.work mem r j (hMut r.memory)
  have hEcho := fun after kept => v4.echo_work (after := after) waits kept
  have hRedirect := v4.handle_redirect_work (mem := mem) (HostKept.refl (host := ip.host))
  have both := roomForAnswerBound_slot ip.host.icmp.len.val
  have hSum : ∀ (whole : Slice U8) range message,
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) whole range = ok message →
        Bounded (fictionet_codec.Counted.checksum.internet message) (200 + 20 * whole.length) := by
    intro whole range message read
    have short := Counted.len_le_index_range read
    refine (fictionet_codec.Counted.checksum.internet.work message).mono ?_
    cost_norm
    omega
  unfold v4.reassembled v4.reassembledBound
  bound_walk
  bound_prep
  all_goals first
  | exact Host.room_for_answer_kept (by assumption)
  | try
      have hf := reasm.Reassembly.unit_mut_back_count mem ip.reasm «at» _ _ _ (by assumption)
      simp only [hf]
    simp only [Nat.mul_add]
    try simp only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero,
      Nat.zero_max, Nat.max_zero] at *
    scalar_tac

end fictionet_layer_ip.Counted
