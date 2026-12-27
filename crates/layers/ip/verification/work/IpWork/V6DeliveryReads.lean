import IpWork.V6ReportCallers
import IpWork.ChecksumV6
import IpWork.AddressCalls
import IpWork.Loops.SourceSelect
import IpWork.SettlementCapacityFrame
import FictionetLayerIpCounted.v6_echo
import FictionetLayerIpCounted.v6_icmp
import FictionetLayerIpCounted.v6_echo_whole

/-! # Work of version-specific calls from actual reader and storage bounds -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

theorem v6.echo_capacity_work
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
  (h : fictionet_proto_ip.ipv6.Packet) («at» : Std.Usize)
  (request : fictionet_proto_ip.icmp.Echo) (p : Slice Std.U8) :
    Bounded (v6.echo memoryMemoryInst host h «at» request p)
      (10000 + 100 * p.length + v6.reportBound host.icmp.size.val host.v6_len.val host.routes6_len.val) := by
  have hSource : ∀ own dst, Bounded (Host.source_for6 memoryMemoryInst own dst) (12 + 272 * own.v6_len.val) := by
    intro own dst
    refine (Host.source_for6_work memoryMemoryInst own dst Usize.max (fun s _ => by scalar_tac)).mono ?_
    have fewer : Nat.min own.v6_len.val Usize.max * 272 ≤ own.v6_len.val * 272 :=
      Nat.mul_le_mul_right _ (Nat.min_le_left _ _)
    omega
  unfold v6.echo
  bound_walk_split
  bound_prep
  all_goals
    try simp only [v6.reportBound] at *
    scalar_tac

theorem v6.echo_whole_capacity_work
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
  (now : Std.U64) (h : fictionet_proto_ip.ipv6.Packet) («at» : Std.Usize) (d : Slice Std.U8) :
    Bounded (v6.echo_whole memoryMemoryInst host now h «at» d)
      (30000 + 1000 * d.length + v6.reportBound host.icmp.size.val host.v6_len.val host.routes6_len.val +
        host.icmp.len.val * (1 + icmp.Icmp.first_bytes.cost + 100 + path_payload6.cost +
          icmp.Icmp.front.cost + icmp.Icmp.pop.cost)) := by
  have hEcho := v6.echo_capacity_work memoryMemoryInst
  have hSettle := Host.settle_owed_capacity_sizes memoryMemoryInst
  unfold v6.echo_whole
  bound_walk_split
  bound_prep
  all_goals
    try simp only [v6.reportBound] at *
    scalar_tac

theorem v6.icmp_capacity_work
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
  (fragments : Bool) (d : Slice Std.U8) :
    Bounded (v6.icmp memoryMemoryInst host now fragments d)
      (40000 + 2000 * d.length + fictionet_proto_ip.Counted.decodeInputBound d.length + v6.reportBound host.icmp.size.val host.v6_len.val host.routes6_len.val) := by
  have hEcho := v6.echo_capacity_work memoryMemoryInst
  have hDecode := fictionet_proto_ip.Counted.ipv6.decode.work d
  unfold v6.icmp
  bound_walk_split
  bound_prep
  all_goals
    try simp only [v6.reportBound] at *
    scalar_tac

end fictionet_layer_ip.Counted
