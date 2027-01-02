import FictionetCoreCounted.addresses_Address_v4
import FictionetLayerIpCounted.v4_refused
import FictionetLayerIpCounted.v4_report
import FictionetLayerIpCounted.v4_taken
import IpWork.CutToFitCapacity
import IpWork.ReadV4
import IpWork.V4TimeoutCapacity

/-! # Work of an IPv4 error message about a datagram -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

def v4.reportBound (n v r g : Nat) : Nat :=
  100000 + 3000 * n + 100 * v + 100 * r + v * (20 + 4 * v + 4 * r) + v * (40 + 4 * r + 2 * g + 2 * v) + (40 + 4 * r + 2 * g + 2 * v)

/-- A host that owes no more messages answers with the same work. -/
private theorem v4.answers_after (waits : icmp.Icmp.Waits mem host.icmp) {after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (kept : HostKept mem 0 host after) (ends : U32 × U32) (hop : fictionet_core.addresses.Address)
    (message : fictionet_proto_ip.icmp.Message) (data : Slice U8) :
    Bounded (v4.reply_to mem after ends hop message data) (20000 + 1000 * data.length + icmp.Icmp.slotBound host.icmp.len.val) :=
  (v4.reply_to_work (kept.waits waits) ends hop message data).mono (Nat.add_le_add_left (icmp.Icmp.slotBound_mono kept.owed) _)

seal v4.reply_to in
theorem v4.report_capacity_work (waits : icmp.Icmp.Waits mem host.icmp) (now : U64) (cast : fictionet_interface_packets.LinkCast × Bool)
    (h : fictionet_proto_ip.ipv4.Header) (d : Slice U8) (error : fictionet_proto_ip.icmp.Message) :
    Bounded (v4.report mem host now cast h d error)
      (v4.reportBound d.length host.v4_len.val host.routes4_len.val host.groups4_len.val +
        roomForAnswerBound host.icmp.len.val) := by
  have hCut := v4.cut_to_fit_capacity mem
  have limited := fun len room after cost (run : (Host.room_for_answer mem host now len).run = ok ((room, after), cost)) limit4 =>
    v4.answers_after (after := { after with limit4 := limit4 }) waits (by same_sizes Host.room_for_answer_kept run)
  have both := roomForAnswerBound_slot host.icmp.len.val
  generalize icmp.Icmp.slotBound host.icmp.len.val = slotWork at limited both
  generalize roomForAnswerBound host.icmp.len.val = roomWork at both ⊢
  unfold v4.report v4.reportBound fictionet_core.Counted.addresses.Address.v4
  obtain ⟨cast, _ | _⟩ := cast
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte, Counted.c_pure_bind_value, Counted.c_bind_assoc]
    bound_walk_split
  all_goals
    bound_prep
    try simp_all only
    try simp only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero, Nat.zero_max, Nat.max_zero] at *
    try simp only [Nat.mul_add] at *
    omega

theorem v4.refused_capacity_work (waits : icmp.Icmp.Waits mem host.icmp) (now : U64)
    (cast : fictionet_interface_packets.LinkCast) (own : Bool) (p : Slice U8) (why : Refused) :
    Bounded (v4.refused mem host now cast own p why)
      (5000 + 100 * p.length + v4.reportBound p.length host.v4_len.val host.routes4_len.val host.groups4_len.val +
        roomForAnswerBound host.icmp.len.val) := by
  have hReport := v4.report_capacity_work waits
  unfold v4.refused
  bound_walk_split
  bound_prep
  all_goals
    simp only [v4.reportBound, Nat.mul_add]
    scalar_tac

/-- A host of the same tables that owes no more messages refuses with the same work. -/
theorem v4.refused_after (waits : icmp.Icmp.Waits mem host.icmp) {after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (kept : HostKept mem 0 host after) (now : U64) (cast : fictionet_interface_packets.LinkCast) (own : Bool) (p : Slice U8)
    (why : Refused) :
    Bounded (v4.refused mem after now cast own p why)
      (5000 + 100 * p.length + v4.reportBound p.length host.v4_len.val host.routes4_len.val host.groups4_len.val +
        roomForAnswerBound host.icmp.len.val) := by
  have work := v4.refused_capacity_work (kept.waits waits) now cast own p why
  rw [kept.v4, kept.routes4, kept.groups4] at work
  exact work.mono (Nat.add_le_add_left (roomForAnswerBound_mono kept.owed) _)

end fictionet_layer_ip.Counted
