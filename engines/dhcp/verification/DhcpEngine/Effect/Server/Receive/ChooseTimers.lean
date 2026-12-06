import DhcpEngine.Effect.Server.Receive.TimersFit
import DhcpEngine.Effect.Server.Receive.Rank

/-! # `receive::choose_timers`, the one place proofs read it

`choose_timers lease a b`: the timers a reply carries. Of the three ways to
carry them (T2 alone, T1 alone, both), each that fits (`timers_fit`) is
ranked (`rank`), and the first of the highest rank wins; when none fits, or
none ranks above zero, the reply carries neither.

Form: straight-line. `choose_timers_eq` is its equation lemma, with the
answer `chooseOf lease a b`. It is the only proof that unfolds
`receive::choose_timers`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerRecv

/-- No timers. -/
def noTimers : server.receive.Timers := carry none none

/-- The best choice so far and its rank, after T2 alone. -/
def choiceT2 (lease : Duration) (a b : server.select.Timer) : server.receive.Timers × U32 :=
  match timersFitOf lease a b false true with
  | none => (noTimers, 0#u32)
  | some t => if rankWord a b false true > 0#u32 then (t, rankWord a b false true)
    else (noTimers, 0#u32)

/-- The best choice so far and its rank, after T1 alone. -/
def choiceT1 (lease : Duration) (a b : server.select.Timer) : server.receive.Timers × U32 :=
  match timersFitOf lease a b true false with
  | none => choiceT2 lease a b
  | some t => if rankWord a b true false > (choiceT2 lease a b).2 then (t, rankWord a b true false)
    else choiceT2 lease a b

/-- What `choose_timers` answers. -/
def chooseOf (lease : Duration) (a b : server.select.Timer) : server.receive.Timers :=
  match timersFitOf lease a b true true with
  | none => (choiceT1 lease a b).1
  | some t => if rankWord a b true true > (choiceT1 lease a b).2 then t
    else (choiceT1 lease a b).1

/-- The effect lemma of `receive::choose_timers`. -/
theorem choose_timers_eq (lease : Duration) (a b : server.select.Timer) :
    server.receive.choose_timers lease a b = ok (chooseOf lease a b) := by
  unfold server.receive.choose_timers
  rw [timers_fit_eq, bind_ok]
  rw [bind_pair _ (choiceT2 lease a b).1 (choiceT2 lease a b).2 _ (by
    unfold choiceT2 noTimers carry
    cases timersFitOf lease a b false true with
    | none => rfl
    | some t =>
      by_cases hc : rankWord a b false true > 0#u32 <;>
        simp only [rank_eq, bind_ok, hc, ↓reduceIte])]
  simp only [timers_fit_eq, bind_ok]
  rw [bind_pair _ (choiceT1 lease a b).1 (choiceT1 lease a b).2 _ (by
    unfold choiceT1
    cases timersFitOf lease a b true false with
    | none => rfl
    | some t =>
      by_cases hc : rankWord a b true false > (choiceT2 lease a b).2 <;>
        simp only [rank_eq, bind_ok, hc, ↓reduceIte])]
  unfold chooseOf
  cases timersFitOf lease a b true true with
  | none => rfl
  | some t =>
    by_cases hc : rankWord a b true true > (choiceT1 lease a b).2 <;>
      simp only [rank_eq, bind_ok, hc, ↓reduceIte]

end DhcpServerRecv
