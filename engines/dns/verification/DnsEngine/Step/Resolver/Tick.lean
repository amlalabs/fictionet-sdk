import DnsEngine.Lemmas.Resolver.TickInv
import DnsEngine.Effect.Wake.Outstanding
import DnsEngine.Effect.Tick.CloseIfIdle
import DnsEngine.Effect.Tick.CloseIdle
import DnsEngine.Effect.Tick.Tick

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResolverInv

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {L S A C Q P X : Usize}

/-! ## Closing idle connections -/

theorem outstanding_inv {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (key : U64) (h : Inv cfg d s) :
    Ok (wake.Dns.outstanding s key) (fun r => Inv cfg d r.2) := by
  intro r h'
  cases (DnsEffect.Wake.outstanding_effect s key r).mp h' with
  | lookup => exact h
  | queued _ scan => exact h.output rfl (queue_any_good _ _ _ h.queue _ scan) rfl rfl

theorem close_if_idle_inv {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (at_ : Usize) (h : Inv cfg d s) :
    Ok (tick.Dns.close_if_idle s at_) (fun r => Inv cfg d r.2) := by
  rintro ⟨b, s'⟩ h'
  match (DnsEffect.Tick.close_if_idle_effect s s' at_ b).mp h' with
  | .outside .. => exact h
  | .early .. => exact h
  | .active .. => exact h
  | .busy (outstanding := outstanding) .. => exact outstanding_inv s _ h (true, _) outstanding
  | .full (outstanding := outstanding) .. => exact outstanding_inv s _ h (false, _) outstanding
  | .closed (s1 := s1) (count := count) (conns := conns) (outstanding := outstanding)
      (enqueue := enqueue) .. =>
    have hi1 : Inv cfg d s1 := outstanding_inv s _ h (false, s1) outstanding
    exact enqueue_inv { s1 with connection_count := count, connections := conns } (Queued.Close _)
      (hi1.same rfl rfl rfl rfl) trivial _ enqueue

private theorem close_idle_steps_inv {cfg : Config P X} {d : List (U16 × U16)}
    {s s' : Dns L S A C Q P X} {at_ : Usize} (steps : DnsEffect.Tick.CloseIdleSteps s at_ s')
    (h : Inv cfg d s) : Inv cfg d s' := by
  induction steps with
  | done => exact h
  | closed _ close _ ih => exact ih (close_if_idle_inv _ _ h (true, _) close)
  | kept _ close _ _ ih => exact ih (close_if_idle_inv _ _ h (false, _) close)

theorem close_idle_inv {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (h : Inv cfg d s) :
    Ok (tick.Dns.close_idle s) (Inv cfg d) := fun s' h' =>
  close_idle_steps_inv ((DnsEffect.Tick.close_idle_effect s s').mp h') h

/-- `Transition.tick` keeps the invariant. -/
theorem tick_inv {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (elapsed : U64) (h : Inv cfg d s) :
    Ok (tick.Dns.tick s elapsed) (Inv cfg d) := by
  intro s' h'
  cases (DnsEffect.Tick.tick_effect s s' elapsed).mp h' with
  | run advance service closeIdle =>
    exact close_idle_inv _ (service_inv _ (advance_inv _ _ h _ advance) _ service) _ closeIdle

end DnsResolverInv
