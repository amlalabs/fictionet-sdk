import FictionetLayerIpCounted.Host_arrive_local
import FictionetLayerIpCounted.Host_path_too_big_local
import FictionetLayerIpCounted.Host_refused_local
import IpWork.ClockCapacityFrame
import IpWork.HostQueueSizeFrame
import IpWork.HostTableFrame
import IpWork.Loops.TakeInto
import IpWork.QueueRerouteFrame
import IpWork.ReportQueueFrame
import IpWork.ReportRan
import IpWork.ReportTableFrame
import IpWork.SettlementCapacityFrame
import IpWork.TimeoutQueueBound

/-! # What the calls for a packet that stays inside leave of the host's sizes

The bounds on their work read the lengths of the host's tables and the places of its queue. These calls keep the lengths, and a queue
that owes no more messages than it has places stays such a queue. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type _}

/-- `after` has the tables of `host` and the places of its queue, of the same size; and it owes no more messages than there are
places, if `host` did not. -/
structure HostSizes (host after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  owed : host.icmp.len.val ≤ host.icmp.count.val →
    after.icmp.count = host.icmp.count ∧ after.icmp.len.val ≤ host.icmp.count.val
  size : after.icmp.size = host.icmp.size
  v4 : after.v4_len = host.v4_len
  routes4 : after.routes4_len = host.routes4_len
  groups4 : after.groups4_len = host.groups4_len
  v6 : after.v6_len = host.v6_len
  routes6 : after.routes6_len = host.routes6_len
  groups6 : after.groups6_len = host.groups6_len

namespace HostSizes

variable {a b c : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

theorem refl : HostSizes a a := ⟨fun fits => ⟨rfl, fits⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem trans (first : HostSizes a b) (next : HostSizes b c) : HostSizes a c :=
  ⟨fun fits => by
      have ⟨places, owed⟩ := first.owed fits
      have ⟨places', owed'⟩ := next.owed (by rw [places]; exact owed)
      exact ⟨places'.trans places, by rw [← places]; exact owed'⟩,
    next.size.trans first.size, next.v4.trans first.v4, next.routes4.trans first.routes4, next.groups4.trans first.groups4,
    next.v6.trans first.v6, next.routes6.trans first.routes6, next.groups6.trans first.groups6⟩

theorem fits (sizes : HostSizes a b) (fits : a.icmp.len.val ≤ a.icmp.count.val) : b.icmp.len.val ≤ b.icmp.count.val := by
  have ⟨places, owed⟩ := sizes.owed fits
  rw [places]
  exact owed

end HostSizes

section
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {host after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {now : U64} {cost : Nat}

theorem HostSizes.set_now (h : (Host.set_now mem host now).run = ok (after, cost)) : HostSizes host after :=
  have ⟨len, size, v4, r4, g4, v6, r6, g6⟩ := Host.set_now_capacity_sizes mem host now h
  ⟨fun fits => ⟨Host.set_now_queue_count h, by rw [len]; exact fits⟩, size, v4, r4, g4, v6, r6, g6⟩

theorem HostSizes.tick {at_ : U64} (h : (Host.tick mem host now).run = ok ((at_, after), cost)) : HostSizes host after :=
  have ⟨size, v4, r4, g4, v6, r6, g6⟩ := Host.tick_capacity_sizes mem host now h
  ⟨fun fits => ⟨Host.tick_queue_count h, by rw [Host.tick_queue_len mem host now h]; exact fits⟩, size, v4, r4, g4, v6, r6, g6⟩

theorem HostSizes.settle_owed (h : (Host.settle_owed mem host now).run = ok (after, cost)) : HostSizes host after :=
  have ⟨size, v4, r4, g4, v6, r6, g6⟩ := Host.settle_owed_capacity_sizes mem host now h
  ⟨fun fits => Host.settle_owed_keeps_capacity fits h, size, v4, r4, g4, v6, r6, g6⟩

theorem HostSizes.room_for_answer {out} (h : (Host.room_for_answer mem host now).run = ok (out, cost)) :
    HostSizes host out.2 := by
  obtain same | ⟨_, ran⟩ := Host.room_for_answer_ran (room := out.1) (settled := out.2) h
  · rw [same]; exact .refl
  · exact .settle_owed ran

/-- `Host::set_now` where the host has routes, as the calls that take a packet begin. -/
theorem HostSizes.clocked {routes : Bool}
    (h : (if routes then Host.set_now mem host now else Counted.C.pure host).run = ok (after, cost)) : HostSizes host after := by
  split at h
  · exact .set_now h
  · rw [(Counted.run_pure_value_ok h).1]; exact .refl

private theorem v4.echo_sizes {header request p} (h : (v4.echo mem host header request p).run = ok (after, cost)) :
    HostSizes host after := by
  unfold v4.echo at h
  run_walk h
  all_goals first
    | rw [(Counted.run_pure_value_ok h).1]; exact .refl
    | have ⟨own4, own6, r4, r6, g4, g6⟩ := v4.send_table_sizes _ _ _ _ _ _ _ h
      exact ⟨fun fits => v4.send_keeps_capacity fits h, v4.send_queue_size _ _ _ _ _ _ _ h, own4, r4, g4, own6, r6, g6⟩

private theorem v4.handle_redirect_sizes {sender message}
    (h : (v4.handle_redirect mem host sender message).run = ok (after, cost)) : HostSizes host after := by
  unfold v4.handle_redirect at h
  run_walk h
  iterate 5
    all_goals first
      | (rw [(Counted.run_pure_value_ok h).1]; exact .refl)
      | (rcases run_ite_result h with h | h <;> run_walk h)
  all_goals
    rw [(Counted.run_pure_value_ok h).1]
    first
    | exact .refl
    | have again := icmp.Icmp.reroute4_frame _ _ _ _ _ _ _ _ (by assumption)
      have before := run_ite_result (no := C.pure host.icmp) (by assumption)
      rcases before with before | before <;> run_walk before
      all_goals
        first
        | rw [icmp.Icmp.reroute4_frame _ _ _ _ _ _ _ _ before] at again
        | rw [(Counted.run_pure_value_ok before).1] at again
        exact ⟨fun fits => ⟨congrArg (·.count) again, (congrArg (·.len.val) again).trans_le fits⟩, congrArg (·.size) again, rfl,
            rfl, rfl, rfl, rfl, rfl⟩

private theorem v4.icmp_sizes {arrived p answer}
    (h : (v4.icmp mem host now arrived p).run = ok ((answer, after), cost)) : HostSizes host after := by
  unfold v4.icmp at h
  run_walk h
  all_goals
    cases (Counted.run_pure_value_ok h).1
    first
    | exact .refl
    | exact (HostSizes.tick (by assumption)).trans .refl
    | exact (HostSizes.room_for_answer (by assumption)).trans .refl
    | exact (HostSizes.tick (by assumption)).trans ((HostSizes.set_now (by assumption)).trans .refl)
    | exact (HostSizes.tick (by assumption)).trans ((HostSizes.clocked (by assumption)).trans .refl)
    | exact (HostSizes.tick (by assumption)).trans
        ((HostSizes.clocked (by assumption)).trans ((v4.handle_redirect_sizes (by assumption)).trans .refl))
    | exact (HostSizes.room_for_answer (by assumption)).trans
        ((HostSizes.tick (by assumption)).trans ((HostSizes.clocked (by assumption)).trans (v4.echo_sizes (by assumption))))

private theorem v4.deliver_sizes {header arrived p answer}
    (h : (v4.deliver mem host now header arrived p).run = ok ((answer, after), cost)) : HostSizes host after := by
  unfold v4.deliver at h
  run_walk h
  · exact v4.icmp_sizes h
  · cases (Counted.run_pure_value_ok h).1; exact .refl

private theorem v4.arrive_local_sizes {p answer}
    (h : (v4.arrive_local mem host now p).run = ok ((answer, after), cost)) : HostSizes host after := by
  unfold v4.arrive_local at h
  run_walk h
  all_goals first
    | exact v4.deliver_sizes h
    | cases (Counted.run_pure_value_ok h).1; exact .refl

private theorem v6.echo_sizes {header at_ request p}
    (h : (v6.echo mem host header at_ request p).run = ok (after, cost)) : HostSizes host after := by
  unfold v6.echo at h
  run_walk h
  all_goals first
    | rw [(Counted.run_pure_value_ok h).1]; exact .refl
    | have ⟨own4, own6, r4, r6, g4, g6⟩ := v6.send_table_sizes _ _ _ _ _ _ _ h
      exact ⟨fun fits => v6.send_keeps_capacity fits h, v6.send_queue_size _ _ _ _ _ _ _ h, own4, r4, g4, own6, r6, g6⟩

private theorem v6.echo_path_sizes {header at_ p mtu}
    (h : (v6.echo_path mem host now header at_ p mtu).run = ok (after, cost)) : HostSizes host after := by
  unfold v6.echo_path Host.too_big6 at h
  run_walk h
  all_goals rw [(Counted.run_pure_value_ok h).1]
  all_goals exact ⟨fun fits => ⟨rfl, fits⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem v6.icmp_sizes {fragments p answer}
    (h : (v6.icmp mem host now fragments p).run = ok ((answer, after), cost)) : HostSizes host after := by
  unfold v6.icmp at h
  run_walk h
  all_goals
    cases (Counted.run_pure_value_ok h).1
    first
    | exact .refl
    | exact v6.echo_sizes (by assumption)
    | exact v6.echo_path_sizes (by assumption)

private theorem v6.deliver_sizes {header link fragments p answer}
    (h : (v6.deliver mem host now header link fragments p).run = ok ((answer, after), cost)) : HostSizes host after := by
  unfold v6.deliver at h
  run_walk h
  all_goals first
    | cases (Counted.run_pure_value_ok h).1; exact .refl
    | cases (Counted.run_pure_value_ok h).1; exact (HostSizes.room_for_answer (by assumption)).trans .refl
    | exact (HostSizes.tick (by assumption)).trans (v6.icmp_sizes h)
    | exact (HostSizes.room_for_answer (by assumption)).trans ((HostSizes.tick (by assumption)).trans (v6.icmp_sizes h))

private theorem v6.arrive_local_sizes {p answer}
    (h : (v6.arrive_local mem host now p).run = ok ((answer, after), cost)) : HostSizes host after := by
  unfold v6.arrive_local at h
  run_walk h
  all_goals first
    | exact v6.deliver_sizes h
    | cases (Counted.run_pure_value_ok h).1; exact .refl

/-- What the host owes for a packet that arrives has a place. -/
theorem HostSizes.arrive_local {p answer}
    (h : (Host.arrive_local mem host now p).run = ok ((answer, after), cost)) : HostSizes host after := by
  unfold Host.arrive_local at h
  run_walk h
  all_goals first
    | cases (Counted.run_pure_value_ok h).1; exact .refl
    | exact (HostSizes.clocked (by assumption)).trans (v4.arrive_local_sizes h)
    | exact (HostSizes.clocked (by assumption)).trans (v6.arrive_local_sizes h)

private theorem v4.report_sizes {cast header p error}
    (h : (v4.report mem host now cast header p error).run = ok (after, cost)) : HostSizes host after :=
  have ⟨own4, own6, r4, r6, g4, g6⟩ := v4.report_table_sizes _ _ _ _ _ _ _ _ _ h
  ⟨fun fits => v4.report_keeps_capacity fits h, v4.report_queue_size _ _ _ _ _ _ _ _ _ h, own4, r4, g4, own6, r6, g6⟩

private theorem v6.report_sizes {cast invoking report}
    (h : (v6.report mem host now cast invoking report).run = ok (after, cost)) : HostSizes host after :=
  have ⟨own4, own6, r4, r6, g4, g6⟩ := v6.report_table_sizes _ _ _ _ _ _ _ _ h
  ⟨fun fits => v6.report_keeps_capacity fits h, v6.report_queue_size _ _ _ _ _ _ _ _ h, own4, r4, g4, own6, r6, g6⟩

/-- What the host owes for a refusal has a place. -/
theorem HostSizes.refused_local {why} (h : (Host.refused_local mem host now why).run = ok (after, cost)) :
    HostSizes host after := by
  unfold Host.refused_local v4.refused v6.refused at h
  run_walk h
  all_goals first
    | rw [(Counted.run_pure_value_ok h).1]; exact .refl
    | rw [(Counted.run_pure_value_ok h).1]; exact (HostSizes.tick (by assumption)).trans .refl
    | exact (HostSizes.tick (by assumption)).trans (v4.report_sizes h)
    | exact (HostSizes.tick (by assumption)).trans (v6.report_sizes h)

/-- An owed message that leaves makes the host owe no other. -/
theorem HostSizes.emit_icmp_at {i : Usize} {bytes packet : Slice U8}
    (h : (Host.emit_icmp_at mem host now i bytes).run = ok ((after, packet), cost)) : HostSizes host after := by
  unfold Host.emit_icmp_at at h
  run_walk h
  cases (Counted.run_pure_value_ok h).1
  have took := icmp.Icmp.take_into_sizes mem _ _ _ _ _ (by assumption)
  exact (HostSizes.tick (by assumption)).trans ⟨fun fits => ⟨took.2.2, took.1.trans fits⟩, took.2.1, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem lower_pmtu4_sizes {destination mtu} (h : (Host.lower_pmtu4 mem host destination mtu).run = ok (after, cost)) :
    HostSizes host after := by
  unfold Host.lower_pmtu4 at h
  run_walk h
  all_goals
    rw [(Counted.run_pure_value_ok h).1]
    exact ⟨fun fits => ⟨rfl, fits⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem v4.lower_path_loop_sizes {destination corrected plateaus} (index : Usize)
    (h : (v4.lower_path_loop mem host destination corrected plateaus index).run = ok (after, cost)) : HostSizes host after := by
  generalize hk : 9 - index.val = k
  induction k using Nat.strong_induction_on generalizing index cost with
  | _ k ih =>
    subst hk
    rw [v4.lower_path_loop] at h
    run_walk h
    · exact lower_pmtu4_sizes h
    · exact lower_pmtu4_sizes h
    · have on := Counted.uscalar_add_ok (by assumption : index + 1#usize = ok _)
      have read := Result.ok_injective (by assumption : ok plateaus.to_slice = ok _)
      have places := congrArg Slice.length read
      exact ih _ (by scalar_tac) _ h rfl

/-- A smaller path writes the table of path MTUs and nothing the bounds read. -/
theorem HostSizes.path_too_big_local {told} (h : (Host.path_too_big_local mem host now told).run = ok (after, cost)) :
    HostSizes host after := by
  unfold Host.path_too_big_local v4.lower_path Host.too_big6 at h
  run_walk h
  all_goals first
    | exact (HostSizes.tick (by assumption)).trans (lower_pmtu4_sizes h)
    | exact (HostSizes.tick (by assumption)).trans (v4.lower_path_loop_sizes _ h)
    | rw [(Counted.run_pure_value_ok h).1]
      refine (HostSizes.tick (by assumption)).trans ?_
      exact ⟨fun fits => ⟨rfl, fits⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end

end fictionet_layer_ip.Counted
