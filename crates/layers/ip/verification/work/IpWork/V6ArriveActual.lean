import IpWork.V6GatherActual
import IpWork.V6DeliveryCapacity
import IpWork.VersionV6ArriveWork
import IpWork.ClockCapacityFrame
import IpWork.SettlementCapacityFrame

/-! # Arrival composition from actual size-dependent call bounds -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

noncomputable def v6.arriveBound (n bytes count size len v4 r4 g4 v6 r6 g6 slots : Nat) : Nat :=
  200000 + 10000 * bytes + 3 * fictionet_proto_ip.Counted.decodeInputBound bytes +
    3 * len * icmp.Icmp.dropRound +
    v6 * (40 + 2 * g6 + 4 * r6 + 2 * v6) + (40 + 2 * g6 + 4 * r6 + 2 * v6) +
    3 * fictionet_layer_ip.Counted.v6.reportBound size v6 r6 + roomForAnswerBound slots +
    fictionet_layer_ip.Counted.v6.gatherBound n bytes count size len v4 r4 g4 v6 r6 slots

theorem v6.arrive_actual_work
  {M : Type} {Clause0_Addresses4 : Type} {Clause0_Addresses6 : Type}
  {Clause0_Routes4 : Type} {Clause0_Routes6 : Type} {Clause0_Slots :
  Type} {Clause0_Reassembly : Type} {Clause0_Messages : Type}
  {Clause0_MessageBytes : Type} {Clause0_PathMtu4 : Type} {Clause0_PathMtu6
  : Type} {memoryMemoryInst : memory.Memory M Clause0_Addresses4
  Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots
  Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4
  Clause0_PathMtu6} (laws : IpLayerWire.MemLaws memoryMemoryInst)
  (ip : Ip M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4
  Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages
  Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6) (now : Std.U64)
  (link : fictionet_interface_packets.LinkCast) (p : Slice Std.U8) (N : Nat)
    (hRead : ∀ a bytes, memoryMemoryInst.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref a =
      ok bytes → bytes.length ≤ N)
    (hMut : ∀ a bytes back, memoryMemoryInst.coreconvertAsMutSelf_ReassemblySliceU8Inst.as_mut a =
      ok (bytes, back) → bytes.length ≤ N)
    (fits : ip.host.icmp.len.val ≤ ip.host.icmp.count.val) :
    Bounded (v6.arrive memoryMemoryInst ip now link p)
      (v6.arriveBound N p.length ip.reasm.count.val ip.host.icmp.size.val ip.host.icmp.len.val
        ip.host.v4_len.val ip.host.routes4_len.val ip.host.groups4_len.val ip.host.v6_len.val
        ip.host.routes6_len.val ip.host.groups6_len.val ip.host.icmp.count.val) := by
  have hDecode := fictionet_proto_ip.Counted.ipv6.decode.work p
  have hGather := fun t cast bytes h atF => v6.gather_capacity_work laws ip t cast bytes h atF N hRead hMut fits
  have hDeliver := v6.deliver_capacity_work memoryMemoryInst
  have hParameter := v6.parameter_capacity_work memoryMemoryInst
  have hRoom := Host.room_for_answer_sizes memoryMemoryInst
  have hRoomLen := fun host now room settled cost => Host.room_for_answer_queue_len_le (mem := memoryMemoryInst)
    (host := host) (now := now) (room := room) (settled := settled) (cost := cost)
  have hTick := Host.tick_capacity_sizes memoryMemoryInst
  have hTickLen := Host.tick_queue_len memoryMemoryInst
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
  all_goals
    try simp only [v6.arriveBound, v6.reportBound, roomForAnswerBound, icmp.Icmp.dropRound, Nat.mul_add]
    try cost_norm
    try simp only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero, Nat.zero_max, Nat.max_zero] at *
    try simp only [Nat.sub_sub]
    try refine Nat.le_sub_of_add_le ?_
    scalar_tac

end fictionet_layer_ip.Counted
