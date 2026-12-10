import IpWork.StoredWrites
import IpWork.NestedAddressCalls
import IpWork.ReadV6Helpers
import FictionetLayerIpCounted.v4_report
import FictionetLayerIpCounted.v6_multicast

/-! # Work of composed storage writes and lookups -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

theorem v4.report.work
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
  (h : fictionet_proto_ip.ipv4.Header) (d : Slice Std.U8)
  (error : fictionet_proto_ip.icmp.Message) :
    Bounded (v4.report memoryMemoryInst host now cast h d error)
      (12000 + 1200 * (host.icmp.size.val + d.length) +
        100 * (host.v4_len.val + host.routes4_len.val) + host.v4_len.val * (40 + 4 * host.routes4_len.val + 2 * host.groups4_len.val + 2 * host.v4_len.val) + (40 + 4 * host.routes4_len.val + 2 * host.groups4_len.val + 2 * host.v4_len.val)) := by
  unfold v4.report
  bound_walk_split
  bound_prep
  all_goals
    try simp only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero, Nat.zero_max, Nat.max_zero] at *
    scalar_tac

theorem v6.report.work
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
      (12000 + 1200 * (host.icmp.size.val + invoking.length) +
        100 * (host.v6_len.val + host.routes6_len.val)) := by
  unfold v6.report
  bound_walk_split
  bound_prep
  all_goals
    try simp only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero, Nat.zero_max, Nat.max_zero] at *
    scalar_tac

end fictionet_layer_ip.Counted
