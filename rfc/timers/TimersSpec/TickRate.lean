module

@[expose] public section

/-!
# TickRate units

Every duration in these specifications is a whole number of world clock
ticks. A `TickRate` says how many ticks make a millisecond. Each RFC constant
used here is a whole number of milliseconds, so every clock states it
exactly. Arithmetic on durations rounds down to the tick; finer ticks give
values nearer the RFC's real-number formulas.
-/

namespace TimersSpec

/-- How many world clock ticks make one millisecond. -/
structure TickRate where
  ticksPerMs : Nat
  positive : 0 < ticksPerMs

/-- `n` milliseconds in ticks. -/
def TickRate.ms (c : TickRate) (n : Nat) : Nat := n * c.ticksPerMs

/-- `n` seconds in ticks. -/
def TickRate.s (c : TickRate) (n : Nat) : Nat := n * 1000 * c.ticksPerMs

/-- A tick of one millisecond. -/
def TickRate.millisecond : TickRate := ⟨1, by decide⟩

end TimersSpec
