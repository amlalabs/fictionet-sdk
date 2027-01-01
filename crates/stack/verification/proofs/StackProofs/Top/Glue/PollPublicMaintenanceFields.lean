import IpLayer.Effect.Ip.Unblocked
import StackProofs.Top.Glue.Maintenance
import StackProofs.Top.Glue.PollPublicMaintenanceReceipt
import StackProofs.Top.Glue.PollEntryMedium
import StackProofs.Top.Glue.PollReceivePrep

/-! # The generation that `sync6` leaves, and the clock that the clock step leaves -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open StackEffect

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}

private theorem copied_generation {before out : stackOn! lm im} {conf : fictionet_layer_ip.Configured6}
    (read : fictionet_layer_ip.Host.configured6 (StackEffect.Tx.ipMem im) before.ip.host = ok conf)
    (copy : Stack.copied lm.mem im.mem before = ok out) : out.generation = conf.changes := by
  unfold Stack.copied at copy
  obtain ⟨found, again, copy⟩ := Library.bind_ok_inv copy
  obtain rfl := Library.ok_inj (again.symm.trans read)
  iterate 7 obtain ⟨_, _, copy⟩ := Library.bind_ok_inv copy
  cases Library.ok_inj copy
  rfl

/-- `sync6` at the returned stack: the configuration generation is IP's
change count, and the copy ran exactly when the two differed. -/
theorem maintenance_sync_generation {lower out : stackOn! lm im} {changed : Bool}
    (run : Stack.sync6 lm.mem im.mem lower = ok (changed, out)) :
    ∃ conf, fictionet_layer_ip.Host.configured6 (StackEffect.Tx.ipMem im) lower.ip.host = ok conf ∧
      out.generation = conf.changes ∧ (changed = true ↔ conf.changes ≠ lower.generation) ∧
      (changed = false → out = lower) ∧
      (changed = true → Stack.copied lm.mem im.mem lower = ok out) := by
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

/-- The clock part at a reached clock. -/
theorem MaintenanceClock.times {before timed : ifaceOn! lm im} {timestamp : fictionet_core.Time}
    (run : MaintenanceClock before timestamp timed)
    (maxTime : before.stack.last_now.val ≤ U64.max / 1000)
    (timeRead : fictionet_core.Time.as_millis before.now = ok before.stack.last_now) :
    timed.stack.last_now.val = max before.stack.last_now.val (timestamp.micros.val / 1000) ∧
      before.now.micros.val ≤ timed.now.micros.val ∧ timed.stack.last_now.val ≤ U64.max / 1000 ∧
      fictionet_core.Time.as_millis timed.now = ok timed.stack.last_now := by
  cases run with
  | same eq =>
    obtain ⟨ms, read, value⟩ := Machines.as_millis_spec before.now
    obtain rfl := Library.ok_inj (read.symm.trans timeRead)
    exact ⟨by rw [eq, ← value, max_self], le_refl _, maxTime, timeRead⟩
  | clamped _ clamp =>
    obtain ⟨found, ran, value, _⟩ :=
      clamp_spec before.now before.stack.last_now timestamp
    obtain rfl := Library.ok_inj (ran.symm.trans clamp)
    obtain ⟨later, whole⟩ := clamp_in_step clamp timeRead
    obtain ⟨_, read, now⟩ := Machines.as_millis_spec found.at
    cases Library.ok_inj (read.symm.trans whole)
    exact ⟨value, later ▸ le_max_left .., now ▸ Nat.div_le_div_right (by scalar_tac), whole⟩

#print axioms maintenance_sync_generation
#print axioms MaintenanceClock.times

end StackGlue.Poll
