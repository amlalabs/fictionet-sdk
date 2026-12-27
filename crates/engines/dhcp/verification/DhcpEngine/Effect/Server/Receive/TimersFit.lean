import DhcpEngine.Effect.Server.Receive.Carried
import DhcpEngine.Effect.Server.Receive.TimesOk
import DhcpEngine.Effect.Server.Receive.FallbackT1
import DhcpEngine.Effect.Server.Receive.FallbackT2
import DhcpEngine.Effect.Client.Reached

/-! # `receive::timers_fit`, the one place proofs read it

`timers_fit lease a b c1 c2`: the timers a reply carries when it carries
timer `a` (when `c1`) and timer `b` (when `c2`): none when a carried timer
has no value; the candidates (`carried`) when they meet `times_ok`; else
the candidates with each timer the server picks (`free`) replaced by its
fallback (`fallback_t1`, `fallback_t2`), when those meet `times_ok`; else
none.

Form: straight-line. `timers_fit_eq` is its equation lemma, with the answer
`timersFitOf lease a b c1 c2`. It is the only proof that unfolds
`receive::timers_fit`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerRecv

/-- The timers a reply carries, T1 and T2. -/
def carry (t1 t2 : Option Duration) : server.receive.Timers := { t1 := t1, t2 := t2 }

/-- The T1 of the fallback choice. -/
def fitU1 (lease : Duration) (a b : server.select.Timer) (c1 c2 : Bool) : Option Duration :=
  if (c1 && freeB a) = true then some (fallbackT1Of lease c2 b) else pickT c1 a.value

/-- The T2 of the fallback choice. -/
def fitU2 (lease : Duration) (a b : server.select.Timer) (c1 c2 : Bool) : Option Duration :=
  if (c2 && freeB b) = true then some (fallbackT2Of lease (fitU1 lease a b c1 c2))
  else pickT c2 b.value

/-- What `timers_fit` answers. -/
def timersFitOf (lease : Duration) (a b : server.select.Timer) (c1 c2 : Bool) :
    Option server.receive.Timers :=
  if (c1 && a.value.isNone) = true then none
  else if (c2 && b.value.isNone) = true then none
  else if timesB lease (pickT c1 a.value) (pickT c2 b.value) = true then
    some (carry (pickT c1 a.value) (pickT c2 b.value))
  else if timesB lease (fitU1 lease a b c1 c2) (fitU2 lease a b c1 c2) = true then
    some (carry (fitU1 lease a b c1 c2) (fitU2 lease a b c1 c2))
  else none

/-- The effect lemma of `receive::timers_fit`. -/
theorem timers_fit_eq (lease : Duration) (a b : server.select.Timer) (c1 c2 : Bool) :
    server.receive.timers_fit lease a b c1 c2 = ok (timersFitOf lease a b c1 c2) := by
  unfold server.receive.timers_fit timersFitOf
  rw [bind_pair _ a.value a.value.isNone _ (by
    rcases a with ⟨v, s, q⟩
    cases v <;> rfl)]
  by_cases h1 : (c1 && a.value.isNone) = true
  · simp only [h1, ↓reduceIte]
  simp only [h1, Bool.false_eq_true, ↓reduceIte]
  rw [bind_pair _ b.value b.value.isNone _ (by
    rcases b with ⟨v, s, q⟩
    cases v <;> rfl)]
  by_cases h2 : (c2 && b.value.isNone) = true
  · simp only [h2, ↓reduceIte]
  simp only [h2, Bool.false_eq_true, ↓reduceIte]
  have ea : ({ a with value := a.value } : server.select.Timer) = a := rfl
  have eb : ({ b with value := b.value } : server.select.Timer) = b := rfl
  rw [ea, eb, carried_eq, bind_ok, carried_eq, bind_ok, times_ok_eq, bind_ok]
  by_cases ht : timesB lease (pickT c1 a.value) (pickT c2 b.value) = true
  · simp only [ht, ↓reduceIte, carry]
  simp only [ht, Bool.false_eq_true, ↓reduceIte]
  simp only [free_eq, fallback_t1_eq, fallback_t2_eq, times_ok_eq, bind_ok, DhcpClientTimers.ite_ok]
  all_goals rfl

end DhcpServerRecv
