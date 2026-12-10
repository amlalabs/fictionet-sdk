import IpWork.NestedAddressCalls
import FictionetLayerIpCounted.v4_broadcast_of
import IpWork.ArenaReadWork
import IpWork.ProtocolHelpers
import IpWork.ReadV6Helpers

/-! # Work of expiry reads from their fixed costs

The report call still has an independent cost. -/

open Aeneas Aeneas.Std Result Counted

counted_work fictionet_layer_ip.Counted.v4.may_report4
counted_work fictionet_layer_ip.Counted.v4.is_icmp_error

namespace fictionet_layer_ip.Counted

theorem v6.timed_out.work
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
  («at» : Std.Usize) (now : Std.U64) (N W : Nat)
  (hSize : ∀ bytes, memoryMemoryInst.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref gathered.memory = ok bytes → bytes.length ≤ N)
  (hReport : ∀ host t cast invoking report,
    Bounded (v6.report memoryMemoryInst host t cast invoking report) W) :
    Bounded (v6.timed_out memoryMemoryInst host gathered «at» now) (20000 + 20 * N + W) := by
  have hUnit := reasm.Reassembly.unit_capacity memoryMemoryInst gathered «at» N hSize
  unfold v6.timed_out
  bound_done_split

theorem v4.timed_out.work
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
  («at» : Std.Usize) (_now : Std.U64) (N W : Nat)
  (hSize : ∀ bytes, memoryMemoryInst.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref gathered.memory = ok bytes → bytes.length ≤ N)
  (hSend : ∀ state ends message data, Bounded (v4.send memoryMemoryInst state ends message data) W) :
    Bounded (v4.timed_out memoryMemoryInst host gathered «at» now)
      (20000 + 20 * N + 100 * host.v4_len.val + 100 * host.routes4_len.val +
        host.v4_len.val * (20 + 4 * host.v4_len.val + 4 * host.routes4_len.val) +
        host.v4_len.val * (40 + 4 * host.routes4_len.val + 2 * host.groups4_len.val + 2 * host.v4_len.val) +
        (40 + 4 * host.routes4_len.val + 2 * host.groups4_len.val + 2 * host.v4_len.val) + W) := by
  have hUnit := reasm.Reassembly.unit_capacity memoryMemoryInst gathered «at» N hSize
  unfold v4.timed_out
  bound_walk_split
  all_goals
    bound_prep
    try simp only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero, Nat.zero_max, Nat.max_zero] at *
    simp only [Nat.mul_add] at *
    scalar_tac

end fictionet_layer_ip.Counted
