import FictionetEngineDns
import DnsEngine.Effect.Lib.Bind

/-! # `Dns::tick`, the one place proofs read it

`tick` (`Transition.tick`) moves the clock on by `elapsed` and finishes
expired work (`advance`), services every due lookup once (`service`), and
closes idle connections (`close_idle`). `tick_effect` states a run as
`TickRun`; it is the only proof that unfolds `tick.Dns.tick`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Tick

variable {L S A C Q P X : Usize}

/-- What a run of `tick` did: `advance`, then `service`, then
`close_idle`. -/
inductive TickRun (s : Dns L S A C Q P X) (elapsed : U64) : Dns L S A C Q P X → Prop
  | run {s1 s2 s' : Dns L S A C Q P X}
      (advance : tick.Dns.advance s elapsed = ok s1)
      (service : tick.Dns.service s1 = ok s2)
      (closeIdle : tick.Dns.close_idle s2 = ok s') :
      TickRun s elapsed s'

private theorem tick_of_run {s s' : Dns L S A C Q P X} {elapsed : U64}
    (run : TickRun s elapsed s') : tick.Dns.tick s elapsed = ok s' := by
  cases run with
  | run advance service closeIdle =>
    unfold tick.Dns.tick
    simp only [advance, service, closeIdle, bind_ok, bind_tc_ok]

private theorem run_of_tick {s s' : Dns L S A C Q P X} {elapsed : U64}
    (h : tick.Dns.tick s elapsed = ok s') : TickRun s elapsed s' := by
  unfold tick.Dns.tick at h
  obtain ⟨s1, advance, h⟩ := bind_ok_inv h
  obtain ⟨s2, service, h⟩ := bind_ok_inv h
  exact .run advance service h

/-- The effect lemma of `Dns::tick`. -/
theorem tick_effect (s s' : Dns L S A C Q P X) (elapsed : U64) :
    tick.Dns.tick s elapsed = ok s' ↔ TickRun s elapsed s' :=
  ⟨run_of_tick, tick_of_run⟩

end DnsEffect.Tick
