import FictionetLayerTcp
import RfcRefines

/-! # `Tcp::step_clock`, the one place proofs read it

`step_clock` answers the clock a call at `now` runs at (`effNow`) and the
host with that clock (`stepped`). Proofs read the step through these and the
lemmas below, never by unfolding `Tcp.step_clock`, so a change to how the
step reads `now` (the clock guard, `seq::clock_at`) changes this file.

The step first reads `now` through `seq::clock_at` (`clockAt`): `now`, or
`FAR - 1` for a `now` of `FAR` (`u64::MAX`), so the host clock never equals
`FAR`.

`step_clock_ite` is the step as the translation states it, for the proofs
that still split on the comparison; `step_clock_eq` and `step_clock_spec`
are the forms to use.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines

set_option autoImplicit false

namespace TcpLayerStepClock

/-- The time `seq::clock_at` answers for a call at `now`. -/
def clockAt (now : U64) : U64 :=
  if now.val < U64.max then now else 18446744073709551614#u64

theorem clock_at_eq (now : U64) : seq.clock_at now = ok (clockAt now) := by
  unfold seq.clock_at clockAt
  have hmax : U64.max = 18446744073709551615 := U64.max_eq
  have hfar : seq.FAR.val = 18446744073709551615 := by
    unfold seq.FAR; rfl
  by_cases h : now.val < U64.max
  · have h' : now < seq.FAR := by
      show now.val < seq.FAR.val; rw [hfar]; rw [hmax] at h; exact h
    simp only [h', h, ↓reduceIte]
  · have h' : ¬ now < seq.FAR := by
      show ¬ now.val < seq.FAR.val; rw [hfar]; rw [hmax] at h; exact h
    simp only [h', h, ↓reduceIte]
    have hs : seq.FAR = 18446744073709551615#u64 := by unfold seq.FAR; rfl
    rw [hs]; rfl

theorem clockAt_val (now : U64) : (clockAt now).val = callTime now := by
  unfold callTime
  have hmax : U64.max = 18446744073709551615 := U64.max_eq
  have hn := now.hBounds
  unfold clockAt
  split
  · rename_i h; rw [hmax] at h ⊢; omega
  · rename_i h; rw [hmax] at h ⊢
    have : (18446744073709551614#u64 : U64).val = 18446744073709551614 := rfl
    rw [this]; simp only [UScalarTy.numBits] at hn; omega

theorem clockAt_of_lt (now : U64) (h : now.val < U64.max) : clockAt now = now := by
  unfold clockAt; simp only [h, ↓reduceIte]

theorem clockAt_clockAt (now : U64) : clockAt (clockAt now) = clockAt now := by
  apply clockAt_of_lt
  have hmax : U64.max = 18446744073709551615 := U64.max_eq
  rw [clockAt_val]; unfold callTime; rw [hmax]; omega

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- The step as the translation states it, `seq::clock_at` read. -/
theorem step_clock_ite (s : Tcp M Bf Rn Rw Ow) (now : U64) :
    Tcp.step_clock mem s now =
      (if clockAt now > s.clock then ok (clockAt now, { s with clock := clockAt now })
        else ok (s.clock, s)) := by
  unfold Tcp.step_clock; rw [clock_at_eq, bind_ok]

/-- The host after `step_clock` at `now`. -/
def stepped (s : Tcp M Bf Rn Rw Ow) (now : U64) : Tcp M Bf Rn Rw Ow :=
  if clockAt now > s.clock then { s with clock := clockAt now } else s

/-- The clock `step_clock` answers at `now`. -/
def effNow (s : Tcp M Bf Rn Rw Ow) (now : U64) : U64 :=
  if clockAt now > s.clock then clockAt now else s.clock

theorem step_clock_eq (s : Tcp M Bf Rn Rw Ow) (now : U64) :
    Tcp.step_clock mem s now = ok (effNow s now, stepped s now) := by
  unfold effNow stepped; rw [step_clock_ite]
  split <;> rfl

theorem effNow_val (s : Tcp M Bf Rn Rw Ow) (now : U64) :
    (effNow s now).val = max (callTime now) s.clock.val := by
  unfold effNow
  rw [← clockAt_val]
  split
  · rename_i h; have : s.clock.val < (clockAt now).val := h; omega
  · rename_i h; have : ¬ s.clock.val < (clockAt now).val := h; omega

/-- For a `now` below `FAR`, the clock `step_clock` answers is `max now s.clock`. -/
theorem effNow_val_of_lt (s : Tcp M Bf Rn Rw Ow) (now : U64) (h : now.val < U64.max) :
    (effNow s now).val = max now.val s.clock.val := by
  rw [effNow_val]
  have hmax : U64.max = 18446744073709551615 := U64.max_eq
  unfold callTime; rw [hmax] at h ⊢; omega

theorem stepped_clock (s : Tcp M Bf Rn Rw Ow) (now : U64) :
    (stepped s now).clock = effNow s now := by
  unfold stepped effNow; split <;> rfl

/-- Stepping the clock keeps the host's generation. -/
theorem stepped_generation (s : Tcp M Bf Rn Rw Ow) (now : U64) :
    (stepped s now).generation = s.generation := by
  unfold stepped; split <;> rfl

theorem stepped_eq (s : Tcp M Bf Rn Rw Ow) (now : U64) :
    stepped s now = { s with clock := effNow s now } := by
  unfold stepped effNow; split <;> rfl

/-- `step_clock` advances the host clock to `max s.clock (callTime now)` and
changes nothing else. -/
theorem step_clock_spec (s : Tcp M Bf Rn Rw Ow) (now : U64) :
    ∃ eff : U64, Tcp.step_clock mem s now = ok (eff, { s with clock := eff }) ∧
      eff.val = max s.clock.val (callTime now) ∧
      s.clock.val ≤ eff.val ∧ callTime now ≤ eff.val := by
  refine ⟨effNow s now, by rw [step_clock_eq, stepped_eq], ?_, ?_, ?_⟩ <;>
    have := effNow_val s now <;> omega

/-- What a run of `step_clock` answered: the clock `effNow` and the host with it. -/
theorem step_clock_ok {s s1 : Tcp M Bf Rn Rw Ow} {now e : U64}
    (h : Tcp.step_clock mem s now = ok (e, s1)) :
    e = effNow s now ∧ s1 = { s with clock := effNow s now } := by
  rw [step_clock_eq, stepped_eq] at h
  have pair : (effNow s now, { s with clock := effNow s now }) = (e, s1) := by
    have := congrArg Result.match h
    simpa using this
  rw [Prod.mk.injEq] at pair
  exact ⟨pair.1.symm, pair.2.symm⟩

/-- A call at a time the clock has reached leaves the host as it is. -/
theorem effNow_of_le (s : Tcp M Bf Rn Rw Ow) (now : U64) (h : callTime now ≤ s.clock.val) :
    effNow s now = s.clock := by
  have reached : ¬ clockAt now > s.clock := by
    show ¬ s.clock.val < (clockAt now).val
    rw [clockAt_val]; exact Nat.not_lt_of_ge h
  unfold effNow; simp only [reached, ↓reduceIte]

theorem stepped_of_le (s : Tcp M Bf Rn Rw Ow) (now : U64) (h : callTime now ≤ s.clock.val) :
    stepped s now = s := by
  have reached : ¬ clockAt now > s.clock := by
    show ¬ s.clock.val < (clockAt now).val
    rw [clockAt_val]; exact Nat.not_lt_of_ge h
  unfold stepped; simp only [reached, ↓reduceIte]

theorem step_clock_of_le (s : Tcp M Bf Rn Rw Ow) (now : U64) (h : callTime now ≤ s.clock.val) :
    Tcp.step_clock mem s now = ok (s.clock, s) := by
  rw [step_clock_eq, effNow_of_le s now h, stepped_of_le s now h]

/-- `callTime` reads no further than `now`. -/
theorem callTime_le (now : U64) : callTime now ≤ now.val := Nat.min_le_left _ _

/-- A call runs below `FAR`. -/
theorem callTime_lt_far (now : U64) : callTime now < seq.FAR.val := by
  have hmax : U64.max = 18446744073709551615 := U64.max_eq
  have hfar : seq.FAR.val = 18446744073709551615 := by unfold seq.FAR; rfl
  unfold callTime; rw [hmax, hfar]; omega

/-- A call at a clock already below `FAR` reads that clock. -/
theorem max_callTime_self (t : U64) : max (callTime t) t.val = t.val := max_eq_right (callTime_le t)

theorem max_self_callTime (t : U64) : max t.val (callTime t) = t.val := max_eq_left (callTime_le t)

/-- Rewrites the `max` of a clock with itself, or with the call time read at that clock. -/
syntax "clock_max" (" at " ident)? : tactic

macro_rules
  | `(tactic| clock_max) => `(tactic| first
      | rw [Nat.max_self]
      | rw [TcpLayerStepClock.max_callTime_self]
      | rw [TcpLayerStepClock.max_self_callTime])
  | `(tactic| clock_max at $h:ident) => `(tactic| first
      | rw [Nat.max_self] at $h:ident
      | rw [TcpLayerStepClock.max_callTime_self] at $h:ident
      | rw [TcpLayerStepClock.max_self_callTime] at $h:ident)

/-- `clock_at` reads a call's time as the call does. -/
theorem callTime_clockAt (now : U64) : callTime (clockAt now) = callTime now := by
  rw [← clockAt_val (clockAt now), clockAt_clockAt, clockAt_val]

/-- A time below `FAR` is read as itself. -/
theorem callTime_of_lt {t : U64} (h : t.val < seq.FAR.val) : callTime t = t.val := by
  have hmax : U64.max = 18446744073709551615 := U64.max_eq
  have hfar : seq.FAR.val = 18446744073709551615 := by unfold seq.FAR; rfl
  unfold callTime; rw [hmax]; rw [hfar] at h; omega

/-- The clock a call answers stays below `FAR` when the host's clock does. -/
theorem effNow_lt_far (s : Tcp M Bf Rn Rw Ow) (now : U64) (h : s.clock.val < seq.FAR.val) :
    (effNow s now).val < seq.FAR.val := by
  rw [effNow_val]; exact Nat.max_lt.mpr ⟨callTime_lt_far now, h⟩

/-- A call at the host's own clock changes nothing. -/
theorem step_clock_at_clock {s : Tcp M Bf Rn Rw Ow} {t : U64} (h : s.clock = t) :
    Tcp.step_clock mem s t = ok (t, s) := by
  rw [step_clock_of_le mem s t (by rw [h]; exact callTime_le t), h]

/-- A second step at the same call, or at the clock the first one answered, changes nothing. -/
theorem step_clock_stepped (s : Tcp M Bf Rn Rw Ow) (now : U64) :
    Tcp.step_clock mem (stepped s now) now = ok (effNow s now, stepped s now) := by
  rw [step_clock_of_le mem _ _ (by rw [stepped_clock, effNow_val]; exact Nat.le_max_left _ _),
    stepped_clock]

theorem step_clock_stepped_eff (s : Tcp M Bf Rn Rw Ow) (now : U64) :
    Tcp.step_clock mem (stepped s now) (effNow s now) = ok (effNow s now, stepped s now) := by
  rw [step_clock_of_le mem _ _ (by rw [stepped_clock]; exact callTime_le _), stepped_clock]

/-- `step_clock` reads `now` through `clock_at`, so a `now` already read through it is the same call. -/
theorem effNow_clockAt (s : Tcp M Bf Rn Rw Ow) (now : U64) : effNow s (clockAt now) = effNow s now := by
  unfold effNow; rw [clockAt_clockAt]

theorem stepped_clockAt (s : Tcp M Bf Rn Rw Ow) (now : U64) : stepped s (clockAt now) = stepped s now := by
  unfold stepped; rw [clockAt_clockAt]

/-- A walk that runs at `clock_at now` (`choose_len` hands it on) steps the clock as the call at
`now` does. -/
theorem step_clock_clockAt (s : Tcp M Bf Rn Rw Ow) (now : U64) :
    Tcp.step_clock mem s (clockAt now) = ok (effNow s now, stepped s now) := by
  rw [step_clock_eq, effNow_clockAt, stepped_clockAt]

/-- `take_general` reads `now` only through its first `step_clock`: a call at `now` is the call
at the clock that step answers, on the host that step leaves. -/
theorem take_general_step (s : Tcp M Bf Rn Rw Ow) (network : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (syns : Syns) (ce : Bool) (now : U64) :
    Tcp.take_general mem s network bytes syns ce now =
      Tcp.take_general mem { s with clock := effNow s now } network bytes syns ce (effNow s now) := by
  rw [← stepped_eq]
  unfold Tcp.take_general
  rw [step_clock_eq, step_clock_stepped_eff]

end TcpLayerStepClock
