import IpWork.QueueCapacityKept
import IpWork.ReportQueueFrame
import IpWork.ReportRan

/-! # Queue capacity through timeout reports -/

open Aeneas Aeneas.Std Result Counted
set_option autoImplicit false

namespace fictionet_layer_ip.Counted

variable {M : Type _} {A4 : Type _} {A6 : Type _} {R4 : Type _} {R6 : Type _}
  {Sl : Type _} {Re : Type _} {Ms : Type _} {Mb : Type _} {P4 : Type _} {P6 : Type _}
  {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

theorem v4.report_keeps_capacity
    {host out : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now cast header p error cost}
    (fits : host.icmp.len.val ≤ host.icmp.count.val)
    (run : (v4.report mem host now cast header p error).run = ok (out, cost)) :
    out.icmp.count = host.icmp.count ∧ out.icmp.len.val ≤ host.icmp.count.val := by
  rcases v4.report_ran _ _ _ _ _ _ _ _ _ run with rfl | ⟨_, _, _, checked, answer⟩
  · exact ⟨rfl, fits⟩
  have settled := Host.room_for_error_keeps_capacity fits checked
  rcases answer with rfl | ⟨_, rfl | ⟨_, _, _, sent⟩⟩
  · exact settled
  · exact settled
  · have kept := v4.reply_to_keeps_capacity (by dsimp only; rw [settled.1]; exact settled.2) sent
    exact ⟨kept.1.trans settled.1, kept.2.trans_eq (congrArg (·.val) settled.1)⟩

theorem v6.report_keeps_capacity
    {host out : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now cast invoking report cost}
    (fits : host.icmp.len.val ≤ host.icmp.count.val)
    (run : (v6.report mem host now cast invoking report).run = ok (out, cost)) :
    out.icmp.count = host.icmp.count ∧ out.icmp.len.val ≤ host.icmp.count.val := by
  unfold v6.report at run
  run_walk run
  all_goals
    first
    | rw [(Counted.run_pure_ok run).1]
      exact ⟨rfl, fits⟩
    | rcases run_ite_result run with run | run
  all_goals run_walk run
  all_goals
    first
    | rw [(Counted.run_pure_ok run).1]
      exact ⟨rfl, fits⟩
    | have checked := Host.room_for_error_keeps_capacity
        (mem := mem) (now := now) fits (by assumption)
      first
      | rw [(Counted.run_pure_ok run).1]
        exact checked
      | have sent := v6.send_keeps_capacity (mem := mem)
          (by rw [checked.1]; exact checked.2) run
        exact ⟨sent.1.trans checked.1, by simpa only [checked.1] using sent.2⟩

theorem v4.timed_out_keeps_capacity
    {host out : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {gathered at_ now cost}
    (fits : host.icmp.len.val ≤ host.icmp.count.val)
    (run : (v4.timed_out mem host gathered at_ now).run = ok (out, cost)) :
    out.icmp.count = host.icmp.count ∧ out.icmp.len.val ≤ host.icmp.count.val := by
  unfold v4.timed_out at run
  run_walk run
  all_goals
    first
    | rw [(Counted.run_pure_ok run).1]
      exact ⟨rfl, fits⟩
    | have checked := Host.room_for_error_keeps_capacity
        (mem := mem) (now := now) fits (by assumption)
      first
      | rw [(Counted.run_pure_ok run).1]
        exact checked
      | have sent := v4.send_keeps_capacity (mem := mem)
          (by rw [checked.1]; exact checked.2) run
        exact ⟨sent.1.trans checked.1, by simpa only [checked.1] using sent.2⟩

theorem v6.timed_out_keeps_capacity
    {host out : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {gathered at_ now cost}
    (fits : host.icmp.len.val ≤ host.icmp.count.val)
    (run : (v6.timed_out mem host gathered at_ now).run = ok (out, cost)) :
    out.icmp.count = host.icmp.count ∧ out.icmp.len.val ≤ host.icmp.count.val := by
  unfold v6.timed_out at run
  run_walk run
  all_goals
    first
    | exact v6.report_keeps_capacity fits run
    | rw [(Counted.run_pure_ok run).1]
      exact ⟨rfl, fits⟩

end fictionet_layer_ip.Counted
