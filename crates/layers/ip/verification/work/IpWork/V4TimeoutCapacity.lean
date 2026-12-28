import IpWork.ReportRoomWork
import IpWork.V4Send
import IpWork.CutToFitCapacity
import IpWork.ArrayViewFrame
import IpWork.NestedAddressCalls
import FictionetLayerIpCounted.v4_broadcast_of
import IpWork.ArenaReadWork
import IpWork.ProtocolHelpers
import IpWork.ReadV6Helpers
import FictionetLayerIp.Groups.v4_timed_out
import FictionetLayerIpCounted.v4_Cast4
import FictionetLayerIpCounted.v4_is_icmp_error
import FictionetLayerIpCounted.v4_timed_out

/-! # Work of expiry reads from their fixed costs

The report call still has an independent cost. -/

open Aeneas Aeneas.Std Result Counted

counted_work fictionet_layer_ip.Counted.v4.may_report4
counted_work fictionet_layer_ip.Counted.v4.is_icmp_error

namespace fictionet_layer_ip.Counted

theorem v4.timed_out_capacity_work
  {M : Type _} {Clause0_Addresses4 : Type _} {Clause0_Addresses6 : Type _}
  {Clause0_Routes4 : Type _} {Clause0_Routes6 : Type _} {Clause0_Slots :
  Type _} {Clause0_Reassembly : Type _} {Clause0_Messages : Type _}
  {Clause0_MessageBytes : Type _} {Clause0_PathMtu4 : Type _} {Clause0_PathMtu6
  : Type _} (memoryMemoryInst : memory.Memory M Clause0_Addresses4
  Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots
  Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4
  Clause0_PathMtu6)
  (host : Host M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4
  Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages
  Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6)
  (gathered : reasm.Reassembly M Clause0_Addresses4 Clause0_Addresses6
  Clause0_Routes4 Clause0_Routes6 Clause0_Slots Clause0_Reassembly
  Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6)
  («at» : Std.Usize) (now : Std.U64) (N : Nat)
  (hSize : ∀ bytes, memoryMemoryInst.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref gathered.memory = ok bytes → bytes.length ≤ N) :
    Bounded (v4.timed_out memoryMemoryInst host gathered «at» now)
      (100000 + 2000 * N + 1000 * host.icmp.size.val + 200 * host.v4_len.val + 100 * host.routes4_len.val +
        host.v4_len.val * (44 + 16 * host.v4_len.val + 9 * host.routes4_len.val) +
        host.v4_len.val * (40 + 4 * host.routes4_len.val + 2 * host.groups4_len.val + 2 * host.v4_len.val) +
        (40 + 4 * host.routes4_len.val + 2 * host.groups4_len.val + 2 * host.v4_len.val) +
        roomForErrorBound host.icmp.len.val) := by
  have hUnit := reasm.Reassembly.unit_capacity memoryMemoryInst gathered «at» N hSize
  have hArr : ∀ n (a : Array U8 n) r v,
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U8)) a r = ok v → v.length ≤ n.val :=
      fun _ a r v h => Counted.array_range_to_length a r v h
  have hArrMut : ∀ n (a : Array U8 n) r v back,
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U8)) a r = ok (v, back) → v.length ≤ n.val :=
      fun _ a r v back h => Counted.array_mut_range_to_length a r v back h
  have hCut := v4.cut_to_fit_capacity memoryMemoryInst
  have hRoom := Host.room_for_error.work memoryMemoryInst host now
  have hSizes := Host.room_for_error_sizes memoryMemoryInst host now
  unfold v4.timed_out
  generalize Host.room_for_error memoryMemoryInst host now = check at hRoom hSizes ⊢
  generalize roomForErrorBound host.icmp.len.val = roomWork at hRoom ⊢
  bound_walk_split
  all_goals
    bound_prep
    try simp_all only
    try simp only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero, Nat.zero_max, Nat.max_zero] at *
    clear hArr hArrMut hCut hUnit hSize hRoom hSizes
    simp only [Nat.mul_add, Nat.sub_sub] at *
    try refine Nat.le_sub_of_add_le ?_
    omega

end fictionet_layer_ip.Counted
