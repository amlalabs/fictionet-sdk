import IpWork.HostQueueLengthFrame
import IpWork.ReportRoomWork

/-! # Slot capacity through counted sends and room checks -/

open Aeneas Aeneas.Std Result Counted
set_option autoImplicit false

namespace fictionet_layer_ip.Counted

variable {M : Type _} {A4 : Type _} {A6 : Type _} {R4 : Type _} {R6 : Type _}
  {Sl : Type _} {Re : Type _} {Ms : Type _} {Mb : Type _} {P4 : Type _} {P6 : Type _}
  {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

private theorem icmp.Icmp.slot_back_count
    {q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {s back cost}
    (run : (icmp.Icmp.slot mem q).run = ok ((s, back), cost)) :
    ∀ y, (back y).count = q.count := by
  unfold icmp.Icmp.slot at run
  run_walk run
  all_goals
    have eq := (Counted.run_pure_value_ok run).1
    simp only [Prod.mk.injEq] at eq
    rw [eq.2]
    intro y
    cases y <;> rfl

private theorem icmp.Icmp.push_fragmented_keeps_capacity
    {q out : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {len hop piece id cost}
    (fits : q.len.val ≤ q.count.val)
    (run : (icmp.Icmp.push_fragmented mem q len hop piece id).run = ok (out, cost)) :
    out.count = q.count ∧ out.len.val ≤ q.count.val := by
  unfold icmp.Icmp.push_fragmented at run
  run_walk run
  all_goals
    rw [(Counted.run_pure_value_ok run).1]
    first
    | exact ⟨rfl, fits⟩
    | refine ⟨rfl, ?_⟩
      have add := Counted.uscalar_add_ok (by assumption : q.len + 1#usize = ok _)
      have notFull : ¬ q.len ≥ q.count := by
        intro full
        have next := (by assumption : (icmp.Icmp.next mem q).run = ok (_, _))
        have read := (icmp.Icmp.next.erase mem q _).2 ⟨_, next⟩
        unfold fictionet_layer_ip.icmp.Icmp.next at read
        rw [ite_eq_left full] at read
        exact (by assumption : _ ≠ q.count) (Library.ok_inj read).symm
      dsimp only
      scalar_tac

private theorem icmp.Icmp.slot_back_keeps_capacity
    {q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {s back cost}
    (fits : q.len.val ≤ q.count.val)
    (slot : (icmp.Icmp.slot mem q).run = ok ((s, back), cost)) (y : Option (Slice U8)) :
    (back y).count = q.count ∧ (back y).len.val ≤ q.count.val := by
  exact ⟨icmp.Icmp.slot_back_count slot y,
    by rw [icmp.Icmp.slot_back_len mem q s back cost slot y]; exact fits⟩

private theorem icmp.Icmp.push_fragmented_after_slot_keeps_capacity
    {q out : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {s back cost y len hop piece id pushCost}
    (fits : q.len.val ≤ q.count.val)
    (slot : (icmp.Icmp.slot mem q).run = ok ((s, back), cost))
    (pushed : (icmp.Icmp.push_fragmented mem (back y) len hop piece id).run = ok (out, pushCost)) :
    out.count = q.count ∧ out.len.val ≤ q.count.val := by
  obtain ⟨count, bounded⟩ := icmp.Icmp.slot_back_keeps_capacity fits slot y
  have kept := icmp.Icmp.push_fragmented_keeps_capacity (by rw [count]; exact bounded) pushed
  exact ⟨kept.1.trans count, by simpa only [count] using kept.2⟩

private theorem icmp.Icmp.push_after_slot_keeps_capacity
    {q out : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {s back cost y len hop pushCost}
    (fits : q.len.val ≤ q.count.val)
    (slot : (icmp.Icmp.slot mem q).run = ok ((s, back), cost))
    (pushed : (icmp.Icmp.push mem (back y) len hop).run = ok (out, pushCost)) :
    out.count = q.count ∧ out.len.val ≤ q.count.val := by
  unfold icmp.Icmp.push at pushed
  run_walk pushed
  exact icmp.Icmp.push_fragmented_after_slot_keeps_capacity fits slot pushed

private theorem icmp.Icmp.drop_unfitting_count
    {q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {pmtu6 link clock out cost}
    (run : (icmp.Icmp.drop_unfitting mem q pmtu6 link clock).run = ok (out, cost)) :
    out.2.count = q.count :=
  (icmp.Icmp.drop_unfitting_dimensions mem q pmtu6 link clock out cost run).2.2

theorem Host.tick_queue_count
    {host out : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now t cost}
    (run : (Host.tick mem host now).run = ok ((t, out), cost)) :
    out.icmp.count = host.icmp.count := by
  unfold Host.tick at run
  run_walk run
  all_goals cases (Counted.run_pure_ok run).1; rfl

theorem Host.settle_owed_keeps_capacity
    {host after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now cost}
    (fits : host.icmp.len.val ≤ host.icmp.count.val)
    (run : (Host.settle_owed mem host now).run = ok (after, cost)) :
    after.icmp.count = host.icmp.count ∧ after.icmp.len.val ≤ host.icmp.count.val := by
  refine ⟨?_, (Host.settle_owed_queue_len_le mem host now run).trans fits⟩
  unfold Host.settle_owed at run
  run_walk run
  all_goals
    rw [(Counted.run_pure_ok run).1]
    first
    | exact icmp.Icmp.drop_unfitting_count (mem := mem) (by assumption)
    | have kept := Host.tick_queue_count (mem := mem) (by assumption)
      exact kept.trans (icmp.Icmp.drop_unfitting_count (mem := mem) (by assumption))

theorem Host.room_for_answer_keeps_capacity
    {host after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now room cost}
    (fits : host.icmp.len.val ≤ host.icmp.count.val)
    (run : (Host.room_for_answer mem host now).run = ok ((room, after), cost)) :
    after.icmp.count = host.icmp.count ∧ after.icmp.len.val ≤ host.icmp.count.val := by
  rcases Host.room_for_answer_ran run with rfl | ⟨_, settled⟩
  · exact ⟨rfl, fits⟩
  · exact Host.settle_owed_keeps_capacity fits settled

theorem v4.reply_to_keeps_capacity
    {host out : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {ends hop message data cost}
    (fits : host.icmp.len.val ≤ host.icmp.count.val)
    (run : (v4.reply_to mem host ends hop message data).run = ok (out, cost)) :
    out.icmp.count = host.icmp.count ∧ out.icmp.len.val ≤ host.icmp.count.val := by
  unfold v4.reply_to at run
  run_walk run
  all_goals rw [(Counted.run_pure_ok run).1]
  all_goals
    first
    | exact icmp.Icmp.slot_back_keeps_capacity (mem := mem) fits (by assumption) _
    | have pushed := (by assumption : (icmp.Icmp.push_fragmented mem _ _ _ _ _).run = ok (_, _))
      exact icmp.Icmp.push_fragmented_after_slot_keeps_capacity fits (by assumption) pushed

theorem v4.send_keeps_capacity
    {host out : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {ends message data cost}
    (fits : host.icmp.len.val ≤ host.icmp.count.val)
    (run : (v4.send mem host ends message data).run = ok (out, cost)) :
    out.icmp.count = host.icmp.count ∧ out.icmp.len.val ≤ host.icmp.count.val := by
  unfold v4.send at run
  run_walk run
  · rw [(Counted.run_pure_ok run).1]; exact ⟨rfl, fits⟩
  · exact v4.reply_to_keeps_capacity fits run

theorem v6.send_keeps_capacity
    {host out : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {ends message data cost}
    (fits : host.icmp.len.val ≤ host.icmp.count.val)
    (run : (v6.send mem host ends message data).run = ok (out, cost)) :
    out.icmp.count = host.icmp.count ∧ out.icmp.len.val ≤ host.icmp.count.val := by
  unfold v6.send at run
  run_walk run
  all_goals rw [(Counted.run_pure_ok run).1]
  all_goals
    first
    | exact ⟨rfl, fits⟩
    | exact icmp.Icmp.slot_back_keeps_capacity (mem := mem) fits (by assumption) _
    | have pushed := (by assumption : (icmp.Icmp.push mem _ _ _).run = ok (_, _))
      exact icmp.Icmp.push_after_slot_keeps_capacity fits (by assumption) pushed
    | have pushed := (by assumption : (icmp.Icmp.push_fragmented mem _ _ _ _ _).run = ok (_, _))
      exact icmp.Icmp.push_fragmented_after_slot_keeps_capacity fits (by assumption) pushed

end fictionet_layer_ip.Counted
