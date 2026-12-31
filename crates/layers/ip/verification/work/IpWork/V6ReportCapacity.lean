import IpWork.ReportRoomWork
import IpWork.StoredWriteV6
import IpWork.NestedAddressCalls
import IpWork.ReadV6Helpers
import IpWork.RefusedDecode
import FictionetLayerIpCounted.v6_multicast
import FictionetLayerIpCounted.v6_Report6

/-! # Report work from the checked storage work -/

open Aeneas Aeneas.Std Result Counted

namespace fictionet_layer_ip.Counted

def v6.reportBound (n v r : Nat) : Nat := 30000 + 1000 * n + 500 * v + 500 * r

theorem v6.report_capacity_work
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
  (cast : fictionet_interface_packets.LinkCast)
  (invoking : Array (Slice Std.U8) 3#usize) (report : v6.Report6) :
    Bounded (v6.report memoryMemoryInst host now cast invoking report)
      (v6.reportBound host.icmp.size.val host.v6_len.val host.routes6_len.val +
        roomForAnswerBound host.icmp.len.val) := by
  have hRoom := Host.room_for_answer.work memoryMemoryInst host now
  have hSizes := Host.room_for_answer_sizes memoryMemoryInst host now
  unfold v6.report v6.reportBound
  generalize Host.room_for_answer memoryMemoryInst host now = check at hRoom hSizes ⊢
  generalize roomForAnswerBound host.icmp.len.val = roomWork at hRoom ⊢
  bound_walk_split
  bound_prep
  all_goals
    try simp only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero, Nat.zero_max] at *
    try simp_all only
    scalar_tac

theorem v6.refused_capacity_work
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
  (why : Refused) :
    Bounded (v6.refused memoryMemoryInst host now cast p why)
      (20 + fictionet_proto_ip.Counted.decodeInputBound p.length +
        v6.reportBound host.icmp.size.val host.v6_len.val host.routes6_len.val +
        roomForAnswerBound host.icmp.len.val) := by
  have hDecode := fictionet_proto_ip.Counted.ipv6.decode.work p
  have hReport := v6.report_capacity_work memoryMemoryInst host
  unfold v6.refused
  bound_done_split

end fictionet_layer_ip.Counted
