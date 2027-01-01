import StackProofs.Top.Glue.PollPublicClockContextObservationsTime
import StackProofs.Acceptance.WholeStack

/-! # The time `poll_at` and `poll_delay` count from (`countsFrom` of the whole-stack statement)

The text counts from `countsFrom now asked`, with `now` the interface's clock in microseconds. The
native calls count from `readMicros last asked`, with `last` the stack's clock in milliseconds.
They are the same time when the two clocks are in step, as they are at every reached state. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAcceptJoin

open StackGlue.Poll StackAccept

theorem countsFrom_eq_readMicros {now : fictionet_core.Time} {last : U64} (asked : fictionet_core.Time)
    (timeRead : fictionet_core.Time.as_millis now = ok last) :
    countsFrom now.micros.val asked.micros.val = readMicros last asked := by
  obtain ⟨ms, run, value⟩ := Machines.as_millis_spec now
  obtain rfl := Library.ok_inj (run.symm.trans timeRead)
  have most := now.micros.hmax
  unfold countsFrom readMicros instantMicros
  rw [U64.max_eq]
  split <;> split <;> scalar_tac

/-- The stack's clock in milliseconds is the text's `msOf` of the interface's clock. -/
theorem last_now_eq_msOf {now : fictionet_core.Time} {last : U64}
    (timeRead : fictionet_core.Time.as_millis now = ok last) : last.val = msOf now.micros.val := by
  obtain ⟨ms, run, value⟩ := Machines.as_millis_spec now
  obtain rfl := Library.ok_inj (run.symm.trans timeRead)
  unfold msOf
  scalar_tac

/-- Convert the SYN timer's elapsed bound to the microsecond clock used by the ledger. -/
theorem syn_elapsed_micros {clock last dial : Int} (lastFits : last ≤ 18446744073709551615)
    (early : msOf clock + msOf dial < 2 * msOf last + 1000) :
    clock < max last 0 + (max last 0 - max dial 0) + 1000 * (1000 + 1) := by
  have clamp : U64.max - 1 = 18446744073709551614 := by scalar_tac
  unfold msOf at early
  rw [clamp] at early
  have lastSmall : last.toNat / 1000 ≤ 18446744073709551 := by omega
  rw [Nat.min_eq_left (show last.toNat / 1000 ≤ 18446744073709551614 by omega)] at early
  have clockSmall : clock.toNat / 1000 ≤ 18446744073709551614 := by omega
  have dialSmall : dial.toNat / 1000 ≤ 18446744073709551614 := by omega
  rw [Nat.min_eq_left clockSmall, Nat.min_eq_left dialSmall] at early
  rw [Int.max_def, Int.max_def]
  split <;> split <;> omega

end StackAcceptJoin
