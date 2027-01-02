import IpWork.V6DeliveryReads
import FictionetLayerIp.Groups.v6_deliver
import FictionetLayerIpCounted.v6_deliver

/-! # Work of an IPv6 packet for the host -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

seal v6.icmp in
theorem v6.deliver_work (waits : icmp.Icmp.Waits mem host.icmp) (now : U64) (h : fictionet_proto_ip.ipv6.Packet)
    (link : fictionet_interface_packets.LinkCast) (fragments : Bool) (d : Slice U8) :
    Bounded (v6.deliver mem host now h link fragments d)
      (60000 + 4000 * d.length + fictionet_proto_ip.Counted.decodeInputBound d.length +
        500 * (host.v6_len.val + host.routes6_len.val) + roomForAnswerBound host.icmp.len.val) := by
  have icmp := fun after kept => v6.icmp_work (after := after) waits kept
  have both := roomForAnswerBound_slot host.icmp.len.val
  unfold v6.deliver
  bound_walk_split
  bound_prep
  all_goals first
    | scalar_tac
    | exact (Host.tick_clocked (by assumption)).toHostKept
    | exact (Host.room_for_answer_kept (by assumption)).trans (Host.tick_clocked (by assumption)).toHostKept

end fictionet_layer_ip.Counted
