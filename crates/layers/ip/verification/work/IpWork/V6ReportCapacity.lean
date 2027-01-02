import FictionetLayerIpCounted.v6_Report6
import FictionetLayerIpCounted.v6_cut
import FictionetLayerIpCounted.v6_multicast
import IpWork.NestedAddressCalls
import IpWork.ReadV6Helpers
import IpWork.RefusedDecode
import IpWork.RoomKept
import IpWork.StoredWriteV6

/-! # Work of an IPv6 error message about a packet -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

/-- An error message is as long as the smallest MTU at most (RFC 4443 2.4 (c)), so the packet's length does not count. -/
def v6.reportBound (v r : Nat) : Nat := 1300000 + 500 * v + 500 * r

private theorem v6.cut_short (run : Slice U8) (room : Usize) (out : Slice U8) (cost : Nat)
    (cut : (v6.cut run room).run = ok (out, cost)) : out.length ≤ room.val := by
  unfold v6.cut at cut
  run_walk cut
  · rw [(Counted.run_pure_value_ok cut).1]; scalar_tac
  · exact (Counted.len_index_range_to (Counted.run_lift_ok cut)).1.le

/-- A host of the same tables that owes no more messages sends with the same work. -/
private theorem v6.sends_after (waits : icmp.Icmp.Waits mem host.icmp) {after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (kept : HostKept mem 0 host after) (ends : U128 × U128) (message : fictionet_proto_ip.icmp.Message) (first second third : Slice U8) :
    Bounded (v6.send mem after ends message (Array.make 3#usize [first, second, third]))
      (30000 + 1000 * (first.length + second.length + third.length) + icmp.Icmp.slotBound host.icmp.len.val +
        40 * (host.v6_len.val + host.routes6_len.val)) := by
  have sum : ((Array.make 3#usize [first, second, third]).val.map (·.length)).sum ≤ first.length + second.length + third.length :=
    (Nat.add_assoc _ _ _).ge
  have sends := v6.send_work (kept.waits waits) ends message _ sum
  rw [kept.v6, kept.routes6] at sends
  exact sends.mono (by have := icmp.Icmp.slotBound_mono (m := host.icmp.len.val) kept.owed; omega)

seal v6.send in
theorem v6.report_capacity_work (waits : icmp.Icmp.Waits mem host.icmp) (now : U64) (cast : fictionet_interface_packets.LinkCast)
    (invoking : Array (Slice U8) 3#usize) (report : v6.Report6) :
    Bounded (v6.report mem host now cast invoking report)
      (v6.reportBound host.v6_len.val host.routes6_len.val + roomForAnswerBound host.icmp.len.val) := by
  have cut := v6.cut_short
  have timeout := fun kept len room ring cost (run : (icmp.Icmp.make_room mem host.icmp kept len).run = ok ((room, ring), cost)) limit =>
    have ⟨kept, len⟩ := icmp.Icmp.make_room_keeps run
    v6.sends_after (after := { host with limit := limit, icmp := ring }) waits (by same_sizes HostKept.of_queue (n := 0) kept (congrArg (·.val) len).le)
  have answers := fun len room after cost (run : (Host.room_for_answer mem host now len).run = ok ((room, after), cost)) limit =>
    v6.sends_after (after := { after with limit := limit }) waits (by same_sizes Host.room_for_answer_kept run)
  have both := roomForAnswerBound_slot host.icmp.len.val
  generalize icmp.Icmp.slotBound host.icmp.len.val = slotWork at timeout answers both
  generalize roomForAnswerBound host.icmp.len.val = roomWork at both ⊢
  have most : v6.MTU_MIN.val = 1280 := by simp [v6.MTU_MIN]
  have head : v6.HEADER.val = 40 := by simp [v6.HEADER, fictionet_proto_ip.ipv6.HEADER]
  unfold v6.report v6.reportBound
  bound_walk_split
  bound_prep
  all_goals scalar_tac

theorem v6.refused_capacity_work (waits : icmp.Icmp.Waits mem host.icmp) (now : U64) (cast : fictionet_interface_packets.LinkCast)
    (p : Slice U8) (why : Refused) :
    Bounded (v6.refused mem host now cast p why)
      (20 + fictionet_proto_ip.Counted.decodeInputBound p.length + v6.reportBound host.v6_len.val host.routes6_len.val +
        roomForAnswerBound host.icmp.len.val) := by
  have decode := fictionet_proto_ip.Counted.ipv6.decode.work p
  have report := v6.report_capacity_work waits
  unfold v6.refused
  bound_done_split

/-- A host of the same tables that owes no more messages refuses with the same work. -/
theorem v6.refused_after (waits : icmp.Icmp.Waits mem host.icmp) {after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (kept : HostKept mem 0 host after) (now : U64) (cast : fictionet_interface_packets.LinkCast) (p : Slice U8) (why : Refused) :
    Bounded (v6.refused mem after now cast p why)
      (20 + fictionet_proto_ip.Counted.decodeInputBound p.length + v6.reportBound host.v6_len.val host.routes6_len.val +
        roomForAnswerBound host.icmp.len.val) := by
  have work := v6.refused_capacity_work (kept.waits waits) now cast p why
  rw [kept.v6, kept.routes6] at work
  exact work.mono (Nat.add_le_add_left (roomForAnswerBound_mono kept.owed) _)

end fictionet_layer_ip.Counted
