import IpWork.V6DeliveryReads
import IpWork.SettlementCapacityFrame
import IpWork.QueueFrontCalls
import FictionetLayerIp.Groups.v6_deliver
import FictionetLayerIpCounted.v6_deliver

/-! # Work of delivery composed from actual reader, queue and table bounds -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

theorem v6.deliver_capacity_work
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
  (h : fictionet_proto_ip.ipv6.Packet)
  (link : fictionet_interface_packets.LinkCast) (fragments : Bool)
  (d : Slice Std.U8) :
    Bounded (v6.deliver memoryMemoryInst host now h link fragments d)
      (50000 + 3000 * d.length + fictionet_proto_ip.Counted.decodeInputBound d.length +
        v6.reportBound host.icmp.size.val host.v6_len.val host.routes6_len.val +
        host.icmp.len.val * (1 + icmp.Icmp.first_bytes.cost + 100 + path_payload6.cost +
          icmp.Icmp.front.cost + icmp.Icmp.pop.cost)) := by
  have hIcmp := v6.icmp_capacity_work memoryMemoryInst
  have hTick := Host.tick_capacity_sizes memoryMemoryInst
  have hSettle := Host.settle_owed_capacity_sizes memoryMemoryInst
  unfold v6.deliver
  bound_walk_split
  bound_prep
  all_goals
    simp only [v6.reportBound] at *
    scalar_tac

end fictionet_layer_ip.Counted
