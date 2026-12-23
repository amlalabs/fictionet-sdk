import IpLayer.Effect.Ip.Unblocked
import StackProofs.Top.Glue.Maintenance
import StackProofs.Top.Glue.PollPublicMaintenanceReceipt
import StackProofs.Top.Glue.PollEntryMedium
import StackProofs.Top.Glue.PollReceivePrep

/-! # The interface a public `poll_maintenance` call returns -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

private theorem copied_generation {before out : Stack R MB} {conf : fictionet_layer_ip.Configured6}
    (read : fictionet_layer_ip.Host.configured6 (StackEffect.Tx.ipMem R MB) before.ip.host = ok conf)
    (copy : Stack.copied before = ok out) : out.generation = conf.changes := by
  unfold Stack.copied at copy
  obtain ⟨found, again, copy⟩ := Library.bind_ok_inv copy
  obtain rfl := Library.ok_inj (again.symm.trans read)
  iterate 7 obtain ⟨_, _, copy⟩ := Library.bind_ok_inv copy
  cases Library.ok_inj copy
  rfl

/-- `sync6` at the returned stack: the configuration generation is IP's
change count, and the copy ran exactly when the two differed. -/
theorem maintenance_sync_generation {lower out : Stack R MB} {changed : Bool}
    (run : Stack.sync6 lower = ok (changed, out)) :
    ∃ conf, fictionet_layer_ip.Host.configured6 (StackEffect.Tx.ipMem R MB) lower.ip.host = ok conf ∧
      out.generation = conf.changes ∧ (changed = true ↔ conf.changes ≠ lower.generation) ∧
      (changed = false → out = lower) ∧
      (changed = true → Stack.copied lower = ok out) := by
  rw [sync6_readback_eq] at run
  obtain ⟨conf, read, run⟩ := Library.bind_ok_inv run
  by_cases same : conf.changes = lower.generation
  · rw [ite_eq_left same] at run
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact ⟨conf, read, same.symm, by simp [same], fun _ => rfl, by simp⟩
  · rw [ite_eq_right same] at run
    obtain ⟨_, copy, run⟩ := Library.bind_ok_inv run
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact ⟨conf, read, copied_generation read copy, by simp [same], by simp, fun _ => copy⟩

theorem MaintenanceDrain.medium {now : U64} {link last : DrainLink} {ip final : DrainIp R MB}
    {records : List MaintenanceRecord} (run : MaintenanceDrain now link ip records last final) :
    last.medium = link.medium := by
  induction run with
  | stop pull => exact link_pull_keeps_medium pull
  | record pull _ _ _ ih => exact ih.trans (link_pull_keeps_medium pull)

/-- Fields of the returned interface that do not depend on a reached history. -/
theorem PublicMaintenanceRun.fields {before timed configured after : iface.InterfaceOf R MB}
    {timestamp : time.Instant} {records : List MaintenanceRecord} {lower : Stack R MB} {changed : Bool}
    (run : PublicMaintenanceRun before timestamp timed configured records lower changed after) :
    after.now = timed.now ∧ after.cx = before.cx ∧ after.changed = false ∧
      after.stack.last_now = timed.stack.last_now ∧ after.stack.turn = before.stack.turn ∧
      after.stack.link.medium = configured.stack.link.medium ∧
      after.stack.link = lower.link ∧ after.stack.ip = lower.ip ∧ after.stack.link_due = lower.link_due ∧
      (changed = false → after.stack = lower) ∧
      (changed = true → facade.has_aux_flag after.stack.config_gen = ok false) := by
  obtain ⟨_, _, _, _, kept, copied⟩ := maintenance_sync_generation run.sync
  have cached : after.stack.link = lower.link ∧ after.stack.ip = lower.ip ∧ after.stack.turn = lower.turn ∧
      after.stack.last_now = lower.last_now ∧ after.stack.link_due = lower.link_due ∧
      (changed = true → facade.has_aux_flag after.stack.config_gen = ok false) := by
    cases changed with
    | false => rw [kept rfl]; exact ⟨rfl, rfl, rfl, rfl, rfl, by simp⟩
    | true =>
      obtain ⟨link, ip, turn, clock, due, aux⟩ := copied_preserves_layers (copied rfl)
      exact ⟨link, ip, turn, clock, due, fun _ => aux⟩
  obtain ⟨link, ip, turn, clock, due, aux⟩ := cached
  have pulled : lower.turn = configured.stack.turn ∧ lower.last_now = configured.stack.last_now ∧
      lower.link.medium = configured.stack.link.medium := by
    cases run.pull with
    | idle => exact ⟨rfl, rfl, rfl⟩
    | drained _ drain => exact ⟨rfl, rfl, drain.medium⟩
  have routed : configured.now = timed.now ∧ configured.cx = timed.cx ∧ configured.changed = false ∧
      configured.stack.last_now = timed.stack.last_now ∧ configured.stack.turn = timed.stack.turn := by
    cases run.routes with
    | none unchanged => exact ⟨rfl, rfl, unchanged, rfl, rfl⟩
    | @configured applied _ _ configure =>
      have fields := stack_configure_return_fields configure
      cases applied with
      | false => rw [fields.1 rfl]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      | true => exact ⟨rfl, rfl, rfl, (fields.2 rfl).2.1, (fields.2 rfl).1⟩
  have stamped : timed.cx = before.cx ∧ timed.stack.turn = before.stack.turn := by
    cases run.clock <;> exact ⟨rfl, rfl⟩
  have result := run.returned
  refine ⟨by rw [result]; exact routed.1, by rw [result]; exact routed.2.1.trans stamped.1,
    by rw [result]; exact routed.2.2.1, clock.trans (pulled.2.1.trans routed.2.2.2.1),
    turn.trans (pulled.1.trans (routed.2.2.2.2.trans stamped.2)), ?_, link, ip, due, kept, aux⟩
  rw [link]
  exact pulled.2.2

/-- The clock part at a reached clock. -/
theorem MaintenanceClock.times {before timed : iface.InterfaceOf R MB} {timestamp : time.Instant}
    (run : MaintenanceClock before timestamp timed)
    (maxTime : before.stack.last_now ≤ facade.MAX_INSTANT_MS)
    (timeRead : fictionet_core.clock.micros_to_ms before.now.micros = ok before.stack.last_now) :
    timed.stack.last_now.val = max before.stack.last_now.val (microsToMsVal timestamp.micros) ∧
      before.now.micros.val ≤ timed.now.micros.val ∧ timed.stack.last_now ≤ facade.MAX_INSTANT_MS ∧
      fictionet_core.clock.micros_to_ms timed.now.micros = ok timed.stack.last_now := by
  cases run with
  | same eq =>
    obtain ⟨ms, read, value, _⟩ := micros_to_ms_spec before.now.micros
    obtain rfl := Library.ok_inj (read.symm.trans timeRead)
    exact ⟨by rw [eq, ← value, max_self], le_refl _, maxTime, timeRead⟩
  | clamped _ clamp =>
    obtain ⟨found, ran, value, _, _, reached⟩ :=
      clamp_micros_spec before.now.micros before.stack.last_now timestamp.micros
    obtain rfl := Library.ok_inj (ran.symm.trans clamp)
    exact ⟨value, reached maxTime timeRead⟩

/-- The returned clock. It never goes back, and at a reached clock it is the
later of the stack's clock and the timestamp, in milliseconds. -/
theorem PublicMaintenanceRun.times {before timed configured after : iface.InterfaceOf R MB}
    {timestamp : time.Instant} {records : List MaintenanceRecord} {lower : Stack R MB} {changed : Bool}
    (run : PublicMaintenanceRun before timestamp timed configured records lower changed after)
    (maxTime : before.stack.last_now ≤ facade.MAX_INSTANT_MS)
    (timeRead : fictionet_core.clock.micros_to_ms before.now.micros = ok before.stack.last_now) :
    after.stack.last_now.val = max before.stack.last_now.val (microsToMsVal timestamp.micros) ∧
      before.now.micros.val ≤ after.now.micros.val ∧ after.stack.last_now ≤ facade.MAX_INSTANT_MS ∧
      fictionet_core.clock.micros_to_ms after.now.micros = ok after.stack.last_now := by
  obtain ⟨now, _, _, clock, _⟩ := run.fields
  rw [now, clock]
  exact run.clock.times maxTime timeRead

private theorem read_clears {before after : DrainIp R MB} {token : Option U64}
    (read : takeResolutionFailure before = ok (token, after)) : after.failed_v6 = 0#u64 := by
  cases (Library.ok_pair_inj ((IpEffect.ip_take_failed_v6_effect _ before).symm.trans read)).2
  rfl

private theorem MaintenanceDrain.keeps_cleared {now : U64} {link last : DrainLink} {ip final : DrainIp R MB}
    {records : List MaintenanceRecord} (run : MaintenanceDrain now link ip records last final)
    (clear : ip.failed_v6 = 0#u64) : final.failed_v6 = 0#u64 := by
  induction run with
  | stop => exact clear
  | record _ _ failed _ ih => exact ih (read_clears failed)

/-- After a drain that took a record, IP holds no failed lookup: each token it
gave out is only in `records`. -/
theorem MaintenanceDrain.failed_cleared {now : U64} {link last : DrainLink} {ip final : DrainIp R MB}
    {records : List MaintenanceRecord} (run : MaintenanceDrain now link ip records last final)
    (some_ : records ≠ []) : final.failed_v6 = 0#u64 := by
  cases run with
  | stop => exact absurd rfl some_
  | record _ _ failed next => exact next.keeps_cleared (read_clears failed)

#print axioms maintenance_sync_generation
#print axioms PublicMaintenanceRun.fields
#print axioms PublicMaintenanceRun.times
#print axioms MaintenanceDrain.failed_cleared

end StackGlue.Poll
