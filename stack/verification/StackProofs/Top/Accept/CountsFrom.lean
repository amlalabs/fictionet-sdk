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

theorem countsFrom_eq_readMicros {now : I64} {last : U64} (asked : time.Instant)
    (most : last ≤ facade.MAX_INSTANT_MS)
    (timeRead : fictionet_core.clock.micros_to_ms now = ok last) :
    countsFrom now.val asked.micros.val = readMicros last asked := by
  obtain ⟨ms, run, value, -⟩ := micros_to_ms_spec now
  obtain rfl := Library.ok_inj (run.symm.trans timeRead)
  have mostVal : ms.val ≤ 9223372036854775 := by
    have : ms.val ≤ facade.MAX_INSTANT_MS.val := most
    rwa [max_instant_ms_val] at this
  unfold microsToMsVal at value
  unfold countsFrom readMicros instantMicros
  rw [max_instant_micros_val]
  split at value <;> (repeat' split) <;> omega

/-- The stack's clock in milliseconds is the text's `msOf` of the interface's clock. -/
theorem last_now_eq_msOf {now : I64} {last : U64} (most : last ≤ facade.MAX_INSTANT_MS)
    (timeRead : fictionet_core.clock.micros_to_ms now = ok last) : last.val = msOf now.val := by
  obtain ⟨ms, run, value, -⟩ := micros_to_ms_spec now
  obtain rfl := Library.ok_inj (run.symm.trans timeRead)
  have mostVal : ms.val ≤ 9223372036854775 := by
    have : ms.val ≤ facade.MAX_INSTANT_MS.val := most
    rwa [max_instant_ms_val] at this
  have big : (9223372036854775 : Nat) ≤ U64.max - 1 := by scalar_tac
  unfold microsToMsVal at value
  unfold msOf
  split at value <;> omega

/-- Convert the SYN timer's elapsed bound to the microsecond clock used by the ledger. -/
theorem syn_elapsed_micros {clock last dial : Int} (lastFits : last ≤ 9223372036854775807)
    (early : msOf clock + msOf dial < 2 * msOf last + 1000) :
    clock < max last 0 + (max last 0 - max dial 0) + 1000 * (1000 + 1) := by
  have clamp : U64.max - 1 = 18446744073709551614 := by scalar_tac
  unfold msOf at early
  rw [clamp] at early
  have lastSmall : last.toNat / 1000 ≤ 9223372036854775 := by omega
  rw [Nat.min_eq_left (show last.toNat / 1000 ≤ 18446744073709551614 by omega)] at early
  have clockSmall : clock.toNat / 1000 ≤ 18446744073709551614 := by omega
  have dialSmall : dial.toNat / 1000 ≤ 18446744073709551614 := by omega
  rw [Nat.min_eq_left clockSmall, Nat.min_eq_left dialSmall] at early
  rw [Int.max_def, Int.max_def]
  split <;> split <;> omega


end StackAcceptJoin
