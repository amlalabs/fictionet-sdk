import StackProofs.Top.Glue.PollEgressState
import StackProofs.Effect.Iface.ClampedStack
import StackProofs.Effect.Stack.LastNow
import Millis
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
inductive MaintenanceClock (before : ifaceOn! lm im) (timestamp : fictionet_core.Time) :
    ifaceOn! lm im → Prop
  | same (eq : timestamp.micros = before.now.micros) : MaintenanceClock before timestamp before
  | clamped {clamped : facade.ClampedTime} (moved : timestamp.micros ≠ before.now.micros)
      (clamp : facade.clamp before.now before.stack.last_now timestamp = ok clamped) :
      MaintenanceClock before timestamp
        { before with now := clamped.at, stack := { before.stack with last_now := clamped.ms } }

/-- The pending address change: none, or the literal `Stack.configure` call.
The mark is cleared when `configure` refuses too. -/
inductive MaintenanceRoutes (timed : ifaceOn! lm im) : ifaceOn! lm im → Prop
  | none (unchanged : timed.changed = false) : MaintenanceRoutes timed timed
  | configured {applied : Bool} {out : stackOn! lm im} (pending : timed.changed = true)
      (configure : Stack.configure lm.mem im.mem timed.stack timed.cx.asked.v4 timed.cx.asked.n4
        timed.cx.asked.v6 timed.cx.asked.n6 timed.cx.asked.routing = ok (applied, out)) :
      MaintenanceRoutes timed { timed with changed := false, stack := out }

theorem maintenanceClock_iff {before timed : ifaceOn! lm im} {timestamp : fictionet_core.Time} :
    (∃ eff, iface.InterfaceOf.advance_time lm.mem im.mem before timestamp = ok (eff, timed)) ↔
      MaintenanceClock before timestamp timed := by
  constructor
  · rintro ⟨eff, run⟩
    unfold iface.InterfaceOf.advance_time at run
    simp only [Machines.as_micros_eq, StackEffect.last_now_eq] at run
    simp only [Std.bind_ok] at run
    by_cases eq : timestamp.micros = before.now.micros
    · rw [ite_eq_left eq] at run
      cases (Library.ok_pair_inj run).2
      exact .same eq
    · rw [ite_eq_right eq] at run
      obtain ⟨clamped, clamp, run⟩ := Library.bind_ok_inv run
      rw [clamped_stack clamp] at run
      cases (Library.ok_pair_inj run).2
      exact .clamped eq clamp
  · intro run
    unfold iface.InterfaceOf.advance_time
    simp only [Machines.as_micros_eq, StackEffect.last_now_eq]
    simp only [Std.bind_ok]
    cases run with
    | same eq => exact ⟨timestamp, by rw [ite_eq_left eq]⟩
    | @clamped clamped moved clamp =>
      exact ⟨clamped.at, by rw [ite_eq_right moved, clamp, Std.bind_ok, clamped_stack clamp]⟩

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
