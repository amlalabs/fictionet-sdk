import StackProofs.Top.Glue.PollEgressState
import StackProofs.Effect.Facade.Clock
import StackProofs.Effect.Stack.ClampedNow
import StackProofs.Effect.Stack.LastNow
import StackProofs.Effect.Time.FromMicros
import StackProofs.Effect.Time.TotalMicros
import StackProofs.Effect.Iface.Asked
import StackProofs.Effect.Iface.RoutesDue

/-! # The two steps that begin every poll

The clock step, and the configuration an interface owes. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open StackEffect

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}

/-- The clock part: nothing for the timestamp the interface already has, else
the native clamp, whose milliseconds become the stack's clock. -/
inductive MaintenanceClock (before : ifaceOn! lm im) (timestamp : time.Instant) :
    ifaceOn! lm im → Prop
  | same (eq : timestamp.micros = before.now.micros) : MaintenanceClock before timestamp before
  | clamped {clamped : facade.ClampedTime} (moved : timestamp.micros ≠ before.now.micros)
      (clamp : facade.clamp_micros before.now.micros before.stack.last_now timestamp.micros = ok clamped) :
      MaintenanceClock before timestamp
        { before with now := ⟨clamped.micros⟩, stack := { before.stack with last_now := clamped.ms } }

/-- The pending address change: none, or the literal `Stack.configure` call.
The mark is cleared when `configure` refuses too. -/
inductive MaintenanceRoutes (timed : ifaceOn! lm im) : ifaceOn! lm im → Prop
  | none (unchanged : timed.changed = false) : MaintenanceRoutes timed timed
  | configured {applied : Bool} {out : stackOn! lm im} (pending : timed.changed = true)
      (configure : Stack.configure lm.mem im.mem timed.stack timed.cx.asked.v4 timed.cx.asked.n4
        timed.cx.asked.v6 timed.cx.asked.n6 timed.cx.asked.routing = ok (applied, out)) :
      MaintenanceRoutes timed { timed with changed := false, stack := out }

/-- The clamped milliseconds are the stack's clock also when they did not advance. -/
private theorem clamped_stack {stack : stackOn! lm im} {prev raw : I64} {clamped : facade.ClampedTime}
    (clamp : facade.clamp_micros prev stack.last_now raw = ok clamped) :
    (if clamped.ms_advanced then do
        let (_, next) ← Stack.advance_clock lm.mem im.mem stack clamped.ms
        ok next
      else ok stack) = ok { stack with last_now := clamped.ms } := by
  obtain ⟨found, ran, value, advanced, _⟩ := clamp_micros_spec prev stack.last_now raw
  obtain rfl := Library.ok_inj (ran.symm.trans clamp)
  cases moved : found.ms_advanced with
  | false =>
    have late := of_decide_eq_false (advanced.symm.trans moved)
    have kept : found.ms = stack.last_now := UScalar.eq_of_val_eq (by omega)
    simp only [Bool.false_eq_true, ↓reduceIte, kept]
  | true =>
    have later : ¬ found.ms < stack.last_now := by
      change ¬ found.ms.val < stack.last_now.val
      omega
    simp only [↓reduceIte, StackEffect.advance_clock_eq, StackEffect.clampedNow, later, Std.bind_ok, Std.uncurry_apply_pair]

theorem maintenanceClock_iff {before timed : ifaceOn! lm im} {timestamp : time.Instant} :
    (∃ eff, iface.InterfaceOf.advance_time lm.mem im.mem before timestamp = ok (eff, timed)) ↔
      MaintenanceClock before timestamp timed := by
  constructor
  · rintro ⟨eff, run⟩
    unfold iface.InterfaceOf.advance_time at run
    simp only [StackTime.total_micros_eq, StackEffect.last_now_eq, StackTime.from_micros_eq] at run
    simp only [Std.bind_ok] at run
    by_cases eq : timestamp.micros = before.now.micros
    · rw [ite_eq_left eq] at run
      cases (Library.ok_pair_inj run).2
      exact .same eq
    · rw [ite_eq_right eq] at run
      obtain ⟨clamped, clamp, run⟩ := Library.bind_ok_inv run
      rw [clamped_stack clamp, Std.bind_ok] at run
      cases (Library.ok_pair_inj run).2
      exact .clamped eq clamp
  · intro run
    unfold iface.InterfaceOf.advance_time
    simp only [StackTime.total_micros_eq, StackEffect.last_now_eq, StackTime.from_micros_eq]
    simp only [Std.bind_ok]
    cases run with
    | same eq => exact ⟨timestamp, by rw [ite_eq_left eq]⟩
    | @clamped clamped moved clamp =>
      exact ⟨⟨clamped.micros⟩, by rw [ite_eq_right moved, clamp, Std.bind_ok, clamped_stack clamp, Std.bind_ok]⟩

theorem maintenanceRoutes_iff {timed configured : ifaceOn! lm im} :
    (if timed.changed then iface.InterfaceOf.routes_due lm.mem im.mem timed else ok timed) = ok configured ↔
      MaintenanceRoutes timed configured := by
  constructor
  · intro run
    split at run
    · rename_i pending
      rw [StackEffect.routes_due_eq] at run
      obtain ⟨⟨_, _⟩, configure, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      exact .configured pending configure
    · rename_i unchanged
      cases Library.ok_inj run
      exact .none (by simpa using unchanged)
  · intro run
    cases run with
    | none unchanged => simp only [unchanged, Bool.false_eq_true, ↓reduceIte]
    | configured pending configure =>
      simp only [pending, ↓reduceIte, StackEffect.routes_due_eq, configure, Std.bind_ok, Std.uncurry_apply_pair]

end StackGlue.Poll
