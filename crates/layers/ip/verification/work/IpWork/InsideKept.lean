import FictionetLayerIpCounted.Host_arrive_local
import FictionetLayerIpCounted.Host_path_too_big_local
import FictionetLayerIpCounted.Host_refused_local
import IpWork.Loops.TakeInto
import IpWork.QueueRerouteFrame
import IpWork.ReportKept

/-! # What the calls for a packet that stays inside leave of the host's sizes

No such call writes a table, and each makes the host owe one more message at most. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {host after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} {cost : Nat}

/-- A call that adds nothing, before one that adds one message at most. -/
private theorem then_one {mid : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (first : HostKept mem 0 host mid)
    (next : HostKept mem 1 mid after) : HostKept mem 1 host after := first.trans next

private theorem none_more (kept : HostKept mem 0 host after) : HostKept mem 1 host after := kept.mono (Nat.zero_le 1)

private theorem ticked {at_ : U64} (run : (Host.tick mem host now).run = ok ((at_, after), cost)) : HostKept mem 0 host after :=
  (Host.tick_clocked run).toHostKept

/-- `Host::set_now` where the host has routes, as the calls that take a packet begin. -/
private theorem clocked {routes : Bool} (run : (if routes then Host.set_now mem host now else C.pure host).run = ok (after, cost)) :
    HostKept mem 0 host after := by
  rcases run_ite_result run with run | run
  · exact (Host.set_now_clocked run).toHostKept
  · rw [(Counted.run_pure_value_ok run).1]; exact .refl

private theorem v4.echo_kept {header request p} (run : (v4.echo mem host header request p).run = ok (after, cost)) :
    HostKept mem 1 host after := by
  unfold v4.echo at run
  run_walk run
  all_goals first
    | rw [(Counted.run_pure_value_ok run).1]; exact none_more .refl
    | exact v4.send_kept run

private theorem v4.handle_redirect_kept {sender message}
    (run : (v4.handle_redirect mem host sender message).run = ok (after, cost)) : HostKept mem 0 host after := by
  unfold v4.handle_redirect at run
  run_walk run
  iterate 5
    all_goals first
      | (rw [(Counted.run_pure_value_ok run).1]; exact .refl)
      | (rcases run_ite_result run with run | run <;> run_walk run)
  all_goals
    rw [(Counted.run_pure_value_ok run).1]
    first
    | exact .refl
    | obtain ⟨again, len⟩ := icmp.Icmp.reroute4_keeps (by assumption)
      have before := run_ite_result (no := C.pure host.icmp) (by assumption)
      rcases before with before | before <;> run_walk before
      all_goals first
        | have ⟨first_, len'⟩ := icmp.Icmp.reroute4_keeps before
          exact ⟨first_.trans again, by rw [len, len']; exact Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl⟩
        | rw [(Counted.run_pure_value_ok before).1] at again len
          exact ⟨again, by rw [len]; exact Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem v4.icmp_kept {arrived p answer} (run : (v4.icmp mem host now arrived p).run = ok ((answer, after), cost)) :
    HostKept mem 1 host after := by
  unfold v4.icmp at run
  run_walk run
  all_goals
    cases (Counted.run_pure_value_ok run).1
    first
    | exact none_more .refl
    | exact none_more (Host.room_for_answer_kept (by assumption))
    | exact then_one (Host.room_for_answer_kept (by assumption))
        (then_one (ticked (by assumption)) (then_one (clocked (by assumption)) (v4.echo_kept (by assumption))))
    | exact then_one (ticked (by assumption))
        (then_one (clocked (by assumption)) (none_more (v4.handle_redirect_kept (by assumption))))
    | exact then_one (ticked (by assumption)) (none_more (Host.set_now_clocked (by assumption)).toHostKept)
    | exact then_one (ticked (by assumption)) (none_more (clocked (by assumption)))
    | exact none_more (ticked (by assumption))

private theorem v4.deliver_kept {header arrived p answer}
    (run : (v4.deliver mem host now header arrived p).run = ok ((answer, after), cost)) : HostKept mem 1 host after := by
  unfold v4.deliver at run
  run_walk run
  · exact v4.icmp_kept run
  · cases (Counted.run_pure_value_ok run).1; exact none_more .refl

private theorem v4.arrive_local_kept {p answer} (run : (v4.arrive_local mem host now p).run = ok ((answer, after), cost)) :
    HostKept mem 1 host after := by
  unfold v4.arrive_local at run
  run_walk run
  all_goals first
    | exact v4.deliver_kept run
    | cases (Counted.run_pure_value_ok run).1; exact none_more .refl

private theorem v6.echo_kept {header at_ request p}
    (run : (v6.echo mem host header at_ request p).run = ok (after, cost)) : HostKept mem 1 host after := by
  unfold v6.echo at run
  run_walk run
  all_goals first
    | rw [(Counted.run_pure_value_ok run).1]; exact none_more .refl
    | exact v6.send_kept run

private theorem too_big6_kept {destination mtu} (run : (Host.too_big6 mem host now destination mtu).run = ok (after, cost)) :
    HostKept mem 0 host after := by
  unfold Host.too_big6 at run
  run_walk run
  all_goals
    rw [(Counted.run_pure_value_ok run).1]
    exact ⟨.refl, le_rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem v6.echo_path_kept {header at_ p mtu} (run : (v6.echo_path mem host now header at_ p mtu).run = ok (after, cost)) :
    HostKept mem 0 host after := by
  unfold v6.echo_path at run
  run_walk run
  all_goals first
    | rw [(Counted.run_pure_value_ok run).1]; exact .refl
    | exact too_big6_kept run

private theorem v6.icmp_kept {fragments p answer} (run : (v6.icmp mem host now fragments p).run = ok ((answer, after), cost)) :
    HostKept mem 1 host after := by
  unfold v6.icmp at run
  run_walk run
  all_goals
    cases (Counted.run_pure_value_ok run).1
    first
    | exact none_more .refl
    | exact v6.echo_kept (by assumption)
    | exact none_more (v6.echo_path_kept (by assumption))

private theorem v6.deliver_kept {header link fragments p answer}
    (run : (v6.deliver mem host now header link fragments p).run = ok ((answer, after), cost)) : HostKept mem 1 host after := by
  unfold v6.deliver at run
  run_walk run
  all_goals first
    | cases (Counted.run_pure_value_ok run).1; exact none_more .refl
    | cases (Counted.run_pure_value_ok run).1; exact none_more (Host.room_for_answer_kept (by assumption))
    | exact then_one (ticked (by assumption)) (v6.icmp_kept run)
    | exact then_one (Host.room_for_answer_kept (by assumption)) (then_one (ticked (by assumption)) (v6.icmp_kept run))

private theorem v6.arrive_local_kept {p answer} (run : (v6.arrive_local mem host now p).run = ok ((answer, after), cost)) :
    HostKept mem 1 host after := by
  unfold v6.arrive_local at run
  run_walk run
  all_goals first
    | exact v6.deliver_kept run
    | cases (Counted.run_pure_value_ok run).1; exact none_more .refl

theorem Host.arrive_local_kept {p answer} (run : (Host.arrive_local mem host now p).run = ok ((answer, after), cost)) :
    HostKept mem 1 host after := by
  unfold Host.arrive_local at run
  run_walk run
  all_goals first
    | cases (Counted.run_pure_value_ok run).1; exact none_more .refl
    | exact then_one (clocked (by assumption)) (v4.arrive_local_kept run)
    | exact then_one (clocked (by assumption)) (v6.arrive_local_kept run)

theorem Host.refused_local_kept {why} (run : (Host.refused_local mem host now why).run = ok (after, cost)) :
    HostKept mem 1 host after := by
  unfold Host.refused_local v4.refused v6.refused at run
  run_walk run
  all_goals first
    | rw [(Counted.run_pure_value_ok run).1]; exact none_more .refl
    | rw [(Counted.run_pure_value_ok run).1]; exact none_more (ticked (by assumption))
    | exact then_one (ticked (by assumption)) (v4.report_kept run)
    | exact then_one (ticked (by assumption)) (v6.report_kept run)

/-- A message that leaves makes the host owe no other. -/
theorem Host.emit_icmp_at_kept {i : Usize} {bytes packet : Slice U8}
    (run : (Host.emit_icmp_at mem host now i bytes).run = ok ((after, packet), cost)) : HostKept mem 0 host after := by
  unfold Host.emit_icmp_at at run
  run_walk run
  cases (Counted.run_pure_value_ok run).1
  obtain ⟨kept, fewer⟩ := icmp.Icmp.take_into_keeps (by assumption)
  same_sizes (ticked (by assumption)).trans (.of_queue (n := 0) kept fewer)

private theorem lower_pmtu4_kept {destination mtu} (run : (Host.lower_pmtu4 mem host destination mtu).run = ok (after, cost)) :
    HostKept mem 0 host after := by
  unfold Host.lower_pmtu4 at run
  run_walk run
  all_goals
    rw [(Counted.run_pure_value_ok run).1]
    exact ⟨.refl, le_rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem v4.lower_path_loop_kept {destination corrected plateaus} (index : Usize)
    (run : (v4.lower_path_loop mem host destination corrected plateaus index).run = ok (after, cost)) : HostKept mem 0 host after := by
  generalize hk : 9 - index.val = k
  induction k using Nat.strong_induction_on generalizing index cost with
  | _ k ih =>
    subst hk
    rw [v4.lower_path_loop] at run
    run_walk run
    · exact lower_pmtu4_kept run
    · exact lower_pmtu4_kept run
    · have on := Counted.uscalar_add_ok (by assumption : index + 1#usize = ok _)
      have read := Result.ok_injective (by assumption : ok plateaus.to_slice = ok _)
      have places := congrArg Slice.length read
      exact ih _ (by scalar_tac) _ run rfl

/-- A smaller path writes the table of path MTUs and nothing the bounds read. -/
theorem Host.path_too_big_local_kept {told} (run : (Host.path_too_big_local mem host now told).run = ok (after, cost)) :
    HostKept mem 0 host after := by
  unfold Host.path_too_big_local v4.lower_path at run
  run_walk run
  all_goals first
    | exact (ticked (by assumption)).trans (lower_pmtu4_kept run)
    | exact (ticked (by assumption)).trans (v4.lower_path_loop_kept _ run)
    | exact (ticked (by assumption)).trans (too_big6_kept run)
    | rw [(Counted.run_pure_value_ok run).1]; exact ticked (by assumption)

end fictionet_layer_ip.Counted
