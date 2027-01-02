import IpWork.V6GatherActual
import IpWork.V6DeliveryCapacity
import IpWork.VersionOtherReads
import IpWork.NestedAddressCalls
import FictionetLayerIpCounted.v6_solicited_node
import FictionetLayerIpCounted.v6_arrive

/-! # Arrival composition from actual size-dependent call bounds -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

noncomputable def v6.arriveBound (n bytes count len v4 r4 g4 v6 r6 g6 slots : Nat) : Nat :=
  200000 + 10000 * bytes + 3 * fictionet_proto_ip.Counted.decodeInputBound bytes +
    2 * roomForAnswerBound len +
    v6 * (40 + 2 * g6 + 4 * r6 + 2 * v6) + (40 + 2 * g6 + 4 * r6 + 2 * v6) +
    fictionet_layer_ip.Counted.v6.reportBound v6 r6 +
    fictionet_layer_ip.Counted.v6.gatherBound n bytes count v4 r4 g4 v6 r6 slots

theorem v6.arrive_actual_work
  {M : Type} {A4 : Type} {A6 : Type}
  {R4 : Type} {R6 : Type} {Sl :
  Type} {Re : Type} {Ms : Type}
  {Mb : Type} {P4 : Type} {P6
  : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (laws : IpLayerWire.MemLaws mem)
  (ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : Std.U64)
  (link : fictionet_interface_packets.LinkCast) (p : Slice Std.U8) (N : Nat)
    (hRead : ∀ a bytes, mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref a =
      ok bytes → bytes.length ≤ N)
    (hMut : ∀ a bytes back, mem.coreconvertAsMutSelf_ReassemblySliceU8Inst.as_mut a =
      ok (bytes, back) → bytes.length ≤ N)
    (waits : icmp.Icmp.Waits mem ip.host.icmp) :
    Bounded (v6.arrive mem ip now link p)
      (v6.arriveBound N p.length ip.reasm.count.val ip.host.icmp.len.val
        ip.host.v4_len.val ip.host.routes4_len.val ip.host.groups4_len.val ip.host.v6_len.val
        ip.host.routes6_len.val ip.host.groups6_len.val ip.host.icmp.count.val) := by
  have hDecode := fictionet_proto_ip.Counted.ipv6.decode.work p
  have hGather := fun t cast bytes h atF => v6.gather_capacity_work laws ip t cast bytes h atF N hRead hMut waits
  have hDeliver := v6.deliver_work waits
  have hParameter := fun after kept => v6.parameter_after (after := after) waits kept
  have hMonoRange : ∀ r q, core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeUsizeSlice U8) p r = ok q →
      fictionet_proto_ip.Counted.decodeInputBound q.length ≤ fictionet_proto_ip.Counted.decodeInputBound p.length :=
    fun _ _ hr => fictionet_proto_ip.Counted.decodeInputBound_mono (Counted.len_le_index_range hr)
  have hMonoFrom : ∀ r q, core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice U8) p r = ok q →
      fictionet_proto_ip.Counted.decodeInputBound q.length ≤ fictionet_proto_ip.Counted.decodeInputBound p.length :=
    fun _ _ hr => fictionet_proto_ip.Counted.decodeInputBound_mono (Counted.len_le_index_range_from hr)
  unfold v6.arrive
  bound_walk_split
  bound_prep
  all_goals first
    | exact (Host.place_for_answer_kept (by assumption)).trans (Host.tick_clocked (by assumption)).toHostKept
    | try simp only [v6.arriveBound, v6.reportBound, roomForAnswerBound, Nat.mul_add] at *
      try simp only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero, Nat.zero_max, Nat.max_zero] at *
      scalar_tac

end fictionet_layer_ip.Counted
