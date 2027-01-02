import FictionetLayerIpCounted.v4_report
import FictionetLayerIpCounted.v4_timed_out
import FictionetLayerIpCounted.v6_Report6
import FictionetLayerIpCounted.v6_timed_out
import IpWork.RoomKept
import IpWork.SendKept

/-! # What an error message leaves of the host

A report settles a full ring first and adds one message at most. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {host after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} {cost : Nat}

/-- A message that is sent once the ring is settled. -/
private theorem reported {sent : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (settled : HostKept mem 0 host sent)
    (last : HostKept mem 1 sent after) : HostKept mem 1 host after := settled.trans last

/-- Nothing is added. -/
private theorem unsent (settled : HostKept mem 0 host after) : HostKept mem 1 host after := settled.mono (Nat.zero_le 1)

seal v4.reply_to in
theorem v4.report_kept {cast h d error} (run : (v4.report mem host now cast h d error).run = ok (after, cost)) :
    HostKept mem 1 host after := by
  obtain ⟨cast, _ | _⟩ := cast
  all_goals
    unfold v4.report at run
    simp only [Bool.false_eq_true, ↓reduceIte, Counted.c_pure_bind_value, Counted.c_bind_assoc] at run
  all_goals run_walk run
  all_goals
    first
    | rw [(Counted.run_pure_value_ok run).1]; exact unsent .refl
    | have settled := Host.room_for_answer_kept (by assumption)
      first
      | rw [(Counted.run_pure_value_ok run).1]
        exact unsent (by same_sizes settled)
      | exact reported (by same_sizes settled) (v4.reply_to_kept run)

seal v6.send in
theorem v6.report_kept {cast invoking report} (run : (v6.report mem host now cast invoking report).run = ok (after, cost)) :
    HostKept mem 1 host after := by
  unfold v6.report at run
  run_walk run
  all_goals
    first
    | rw [(Counted.run_pure_value_ok run).1]; exact unsent .refl
    | rcases run_ite_result run with run | run
  all_goals run_walk run
  all_goals
    first
    | rw [(Counted.run_pure_value_ok run).1]; exact unsent .refl
    | have settled := Host.room_for_answer_kept (by assumption)
      first
      | rw [(Counted.run_pure_value_ok run).1]
        exact unsent (by same_sizes settled)
      | exact reported (by same_sizes settled) (v6.send_kept run)
    | obtain ⟨grown, len⟩ := icmp.Icmp.make_room_keeps (by assumption)
      have settled := HostKept.of_queue (n := 0) grown (congrArg (·.val) len).le
      first
      | rw [(Counted.run_pure_value_ok run).1]
        exact unsent (by same_sizes settled)
      | exact reported (by same_sizes settled) (v6.send_kept run)

seal v4.send in
theorem v4.timed_out_kept {gathered at_} (run : (v4.timed_out mem host gathered at_).run = ok (after, cost)) :
    HostKept mem 1 host after := by
  unfold v4.timed_out at run
  run_walk run
  all_goals
    first
    | rw [(Counted.run_pure_value_ok run).1]; exact unsent .refl
    | obtain ⟨grown, len⟩ := icmp.Icmp.make_room_keeps (by assumption)
      have settled := HostKept.of_queue (n := 0) grown (congrArg (·.val) len).le
      first
      | rw [(Counted.run_pure_value_ok run).1]
        exact unsent (by same_sizes settled)
      | exact reported (by same_sizes settled) (v4.send_kept run)

seal v6.report in
theorem v6.timed_out_kept {gathered at_} (run : (v6.timed_out mem host gathered at_ now).run = ok (after, cost)) :
    HostKept mem 1 host after := by
  unfold v6.timed_out at run
  run_walk run
  all_goals
    first
    | exact v6.report_kept run
    | rw [(Counted.run_pure_value_ok run).1]; exact unsent .refl

end fictionet_layer_ip.Counted
