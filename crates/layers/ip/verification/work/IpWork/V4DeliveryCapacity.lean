import IpWork.V4Send
import IpWork.AddressCalls
import IpWork.SendsFrom4
import IpWork.VersionReadWork
import IpWork.QueueRerouteCalls
import IpWork.RoomKept
import CodecWork.Blocks
import FictionetLayerIpCounted.v4_icmp
import FictionetLayerIpCounted.v4_reply_target_forbidden_loop
import FictionetLayerIpCounted.v4_deliver
import FictionetLayerIpCounted.v4_echo

/-! # Work of an IPv4 datagram for the host -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

counted_work fictionet_layer_ip.Counted.v4.quoted
counted_work fictionet_layer_ip.Counted.v4.datagram

namespace fictionet_layer_ip.Counted

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {host after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

/-- A host that owes no more messages answers an echo with the same work. -/
theorem v4.echo_work (waits : icmp.Icmp.Waits mem host.icmp) (kept : HostKept mem 0 host after) (h : fictionet_proto_ip.ipv4.Header)
    (request : fictionet_proto_ip.icmp.Echo) (p : Slice U8) :
    Bounded (v4.echo mem after h request p)
      (30000 + 1000 * p.length + icmp.Icmp.slotBound host.icmp.len.val + 100 * (host.v4_len.val + host.routes4_len.val)) := by
  have own : Bounded (v4.echo mem after h request p)
      (30000 + 1000 * p.length + icmp.Icmp.slotBound after.icmp.len.val + 100 * (after.v4_len.val + after.routes4_len.val)) := by
    have send := v4.send_work (kept.waits waits)
    unfold v4.echo
    bound_done_split
  rw [kept.v4, kept.routes4] at own
  exact own.mono (by have := icmp.Icmp.slotBound_mono (m := host.icmp.len.val) kept.owed; omega)

seal v4.echo v4.handle_redirect in
theorem v4.icmp_work (waits : icmp.Icmp.Waits mem host.icmp) (now : U64) (arrived : v4.Arrived) (d : Slice U8) :
    Bounded (v4.icmp mem host now arrived d)
      (100000 + 5000 * d.length + 1000 * (host.v4_len.val + host.routes4_len.val) + roomForAnswerBound host.icmp.len.val +
        2 * host.icmp.len.val * (3 + icmp.Icmp.place.cost + icmp.Icmp.on_path4.cost)) := by
  have echo := fun after kept => v4.echo_work (after := after) waits kept
  have redirect := fun after kept => v4.handle_redirect_work (host := host) (mem := mem) (after := after) kept
  have both := roomForAnswerBound_slot host.icmp.len.val
  unfold v4.icmp
  bound_walk_split
  bound_prep
  all_goals first
    | scalar_tac
    | exact (Host.tick_clocked (by assumption)).toHostKept
    | exact ((Host.tick_clocked (by assumption)).trans (Host.set_now_clocked (by assumption))).toHostKept
    | exact (Host.room_for_answer_kept (by assumption)).trans (Host.tick_clocked (by assumption)).toHostKept
    | exact (Host.room_for_answer_kept (by assumption)).trans
        ((Host.tick_clocked (by assumption)).trans (Host.set_now_clocked (by assumption))).toHostKept

theorem v4.deliver_work (waits : icmp.Icmp.Waits mem host.icmp) (now : U64) (h : fictionet_proto_ip.ipv4.Header)
    (arrived : v4.Arrived) (d : Slice U8) :
    Bounded (v4.deliver mem host now h arrived d)
      (100100 + 5000 * d.length + 1000 * (host.v4_len.val + host.routes4_len.val) + roomForAnswerBound host.icmp.len.val +
        2 * host.icmp.len.val * (3 + icmp.Icmp.place.cost + icmp.Icmp.on_path4.cost)) := by
  have icmp := v4.icmp_work waits
  unfold v4.deliver
  bound_done_split

end fictionet_layer_ip.Counted
