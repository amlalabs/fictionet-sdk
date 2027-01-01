import Millis
import Http1Engine.TimeoutSpec

open Aeneas Aeneas.Std Result fictionet_engine_http1
open fictionet_core (Time)

set_option autoImplicit false

namespace Http1Timeout

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

/-- A natural sum beyond the last tick has no witness of type U64.
Neither saturation nor wraparound gives it one. -/
def Scheduled (cfg : Config) (m : Times) (due : U64) : Prop :=
  Http1Spec.IdleAt (cfg.idle_timeout.map (·.val)) m.last.val due.val ∨
    ∃ n sent, m.head = some (n, sent) ∧ Http1Spec.ContinueAt cfg.continue_wait.val sent.val due.val

/-- No transport input or buffered bytes, and no automatic server duty. -/
def TimersOnly (s : Engine) : Prop :=
  s.below = .Open ∧ s.segment = none ∧ s.carry = none ∧ IdleTurn s

variable (calls : Calls (Http1 B H K C HEAD LINES PENDING USER WIRE) B H K C)

/-- Nonzero wakes always have a source in the history. Even a zero
wake needs a due alarm if there is no other work. When neither interval
has a representable end, time alone never changes anything but the clock. -/
def ClockLimit : Prop :=
  ∀ cfg opened turns s, Run calls cfg opened turns s →
    ∃ m wake, History calls.storage cfg opened turns s m ∧ calls.wake s = ok wake ∧
      (∀ t, wake = some t → t.micros ≠ 0#u64 → Scheduled cfg m t.micros) ∧
      (s.connection.live = true → TimersOnly s →
        (wake = some (Machines.moment 0#u64) → ∃ due, Scheduled cfg m due ∧ due ≤ m.now) ∧
        ((∀ due, ¬ Scheduled cfg m due) → wake = none ∧
          ∀ now, calls.step s now = ok (false, { s with now := max m.now now.micros })))

end Http1Timeout
