import StackProofs.Acceptance.OnMemory
import StackProofs.Effect.Facade.Clock
import StackProofs.Effect.Stack.ClampedNow
import StackProofs.Effect.Stack.LastNow
import FictionetStack.Groups.iface_InterfaceOf_advance_time
import Millis

/-! # The clock step of a poll on the interface and its stack -/

open Aeneas Aeneas.Std Result fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

namespace StackEffect

open StackGlue.Poll (clamp_spec)

variable {lm : _root_.Link.Calls.LinkMemory} {im : IpMemory}

/-- The clamped milliseconds are the stack's clock also when they did not advance. -/
theorem clamped_stack {before : ifaceOn! lm im} {raw : fictionet_core.Time} {clamped : facade.ClampedTime}
    (clamp : facade.clamp before.now before.stack.last_now raw = ok clamped) :
    (if clamped.ms_advanced then do
        let (_, next) ← Stack.advance_clock lm.mem im.mem before.stack clamped.ms
        ok (clamped.at, { before with now := clamped.at, stack := next })
      else ok (clamped.at, { before with now := clamped.at })) =
      ok (clamped.at, { before with now := clamped.at, stack := { before.stack with last_now := clamped.ms } }) := by
  obtain ⟨found, ran, value, advanced, _⟩ := clamp_spec before.now before.stack.last_now raw
  obtain rfl := Library.ok_inj (ran.symm.trans clamp)
  cases moved : found.ms_advanced with
  | false =>
    have late := of_decide_eq_false (advanced.symm.trans moved)
    have kept : found.ms = before.stack.last_now := UScalar.eq_of_val_eq (by omega)
    simp only [Bool.false_eq_true, ↓reduceIte, kept]
  | true =>
    have later : ¬ found.ms < before.stack.last_now := by
      change ¬ found.ms.val < before.stack.last_now.val
      omega
    simp only [↓reduceIte, StackEffect.advance_clock_eq, StackEffect.clampedNow, later, Std.bind_ok, Std.uncurry_apply_pair]

/-- `advance_time` changes the interface's clock and the stack's, and answers the interface's. -/
theorem advance_time_ran {before after : ifaceOn! lm im} {raw now : fictionet_core.Time}
    (ran : iface.InterfaceOf.advance_time lm.mem im.mem before raw = ok (now, after)) :
    after = { before with now, stack := { before.stack with last_now := after.stack.last_now } } := by
  unfold iface.InterfaceOf.advance_time at ran
  simp only [Machines.as_micros_eq, last_now_eq, Std.bind_ok] at ran
  split at ran
  · rename_i same
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
    rw [show raw = before.now from congrArg fictionet_core.Time.mk same]
  · obtain ⟨_, clamp, ran⟩ := Library.bind_ok_inv ran
    rw [clamped_stack clamp] at ran
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
    rfl

end StackEffect
