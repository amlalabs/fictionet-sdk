module
public import ClockEnd
import Library
import Millis
import all FictionetCore.Groups.Time_micros_of
import all FictionetCore.Groups.Time_from_micros
import all FictionetCore.Groups.Time_Insts_CoreOpsArithAddDurationTime_add
@[expose] public section

/-! # The calls end at the clock's last moment, and calls that wrap do not -/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace ClockEnd

/-- `Time::micros_of` is the span in microseconds, up to the most a `u64` counts. -/
theorem micros_of_spec (span : core.time.Duration) :
    ∃ n, Time.micros_of span = ok n ∧ n.val = min (micros span) U64.max := by
  have most : core.num.U64.MAX.val = U64.max := by simp [U64.rMax, U64.max, U64.numBits]
  obtain ⟨part, run, value⟩ := Library.ok_of_spec
    (core.num.U64.div_ceil.spec_bounds (UScalar.cast .U64 span.nanos) 1000#u64 (by simp))
  have nanos : (UScalar.cast .U64 span.nanos).val = span.nanos.val := by simp
  rw [nanos] at value
  have times := U64.checked_mul_bv_spec span.secs 1000000#u64
  simp only [Time.micros_of, core.time.Duration.as_secs, core.time.Duration.subsec_nanos, lift,
    bind_ok, run]
  cases whole : U64.checked_mul span.secs 1000000#u64 with
  | none =>
    rw [whole] at times
    exact ⟨_, rfl, by rw [most, micros]; scalar_tac⟩
  | some n =>
    rw [whole] at times
    exact ⟨_, rfl, by rw [Library.u64_saturating_add_val, micros]; scalar_tac⟩

/-- `Duration::from_micros` is a span of exactly that many microseconds. -/
theorem from_micros_spec (n : U64) :
    ∃ span, core.time.Duration.from_micros n = ok span ∧ micros span = n.val :=
  ⟨_, rfl, by simp [micros]; omega⟩

/-- `Duration::from_millis` is a span of exactly that many milliseconds. -/
theorem duration_from_millis_spec (ms : U64) :
    ∃ span, core.time.Duration.from_millis ms = ok span ∧ micros span = ms.val * 1000 ∧
      span.secs.val * 1000000000 + span.nanos.val = ms.val * 1000000 :=
  ⟨_, rfl, by simp [micros]; omega, by simp; omega⟩

theorem ends_there : EndsThere native := by
  refine ⟨fun now span => ?_, Machines.from_millis_spec⟩
  obtain ⟨n, run, value⟩ := micros_of_spec span
  exact ⟨⟨core.num.U64.saturating_add now.micros n⟩,
    by simp [native, Time.Insts.CoreOpsArithAddDurationTime.add, run, lift, Time.from_micros],
    by rw [Library.u64_saturating_add_val, value]; omega⟩

/-- An addition that starts again from zero past the end. -/
def addWraps : Calls := { native with
  add := fun now span => ok ⟨⟨BitVec.ofNat _ (now.micros.val + micros span)⟩⟩ }

/-- A count of milliseconds that starts again from zero past the end. -/
def millisWrap : Calls := { native with
  from_millis := fun millis => ok ⟨⟨BitVec.ofNat _ (millis.val * 1000)⟩⟩ }

theorem refutes_add : ¬ EndsThere addWraps := fun claim => by
  obtain ⟨time, run, value⟩ := claim.1 ⟨core.num.U64.MAX⟩ ⟨0#u64, 1000#u32, by decide⟩
  cases Library.ok_inj run
  simp [micros, UScalar.val, U64.rMax, U64.max, U64.numBits] at value

theorem refutes_millis : ¬ EndsThere millisWrap := fun claim => by
  obtain ⟨time, run, value⟩ := claim.2 core.num.U64.MAX
  cases Library.ok_inj run
  simp [UScalar.val, U64.rMax, U64.max, U64.numBits] at value

end ClockEnd
