import IpWork.V6ReportCapacity
import IpWork.ArenaReadWork
import IpWork.ProtocolHelpers
import FictionetLayerIpCounted.v6_Problem
import FictionetLayerIp.Groups.v6_timed_out
import FictionetLayerIpCounted.v6_timed_out

/-! # Work composition from actual reporting and storage bounds -/

open Aeneas Aeneas.Std Result Counted

namespace fictionet_layer_ip.Counted

theorem v6.parameter_capacity_work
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
  Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6) (now : Std.U64)
  (cast : fictionet_interface_packets.LinkCast) (p : Slice Std.U8)
  (problem : v6.Problem) :
    Bounded (v6.parameter memoryMemoryInst host now cast p problem)
      (20000 + 1000 * p.length + v6.reportBound host.icmp.size.val host.v6_len.val host.routes6_len.val +
        roomForAnswerBound host.icmp.len.val) := by
  have hReport := v6.report_capacity_work memoryMemoryInst host
  unfold v6.parameter
  bound_done_split

theorem v6.timed_out_capacity_work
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
    Bounded (v6.timed_out memoryMemoryInst host gathered «at» now)
      (20000 + 20 * N + v6.reportBound host.icmp.size.val host.v6_len.val host.routes6_len.val +
        roomForAnswerBound host.icmp.len.val) := by
  have hUnit := reasm.Reassembly.unit_capacity memoryMemoryInst gathered «at» N hSize
  have hReport := v6.report_capacity_work memoryMemoryInst host
  unfold v6.timed_out
  bound_done_split

end fictionet_layer_ip.Counted
