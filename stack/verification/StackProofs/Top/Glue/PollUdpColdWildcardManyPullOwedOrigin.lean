import StackProofs.Top.Glue.PollUdpColdWildcardManyPullOwedOutcome

/-! # Where an owed SEND error comes from

An owed error of the ordinary run was raised by one of its events, IP's refusal
of a send or the refill after a failed lookup, and stayed owed since. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

/-- What a step does to the owed errors. -/
private theorem udp_errors_step {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {q q' : RunWithConfig}
    {e : RetainedUdpEvent} {reason : StackBoundary.SendRefusal}
    (step : RetainedUdpEvent.step facts₀ c₀ q e q') (owes : reason ∈ q'.res.udp.errors) :
    reason ∈ q.res.udp.errors ∨ ColdWildcardErrorRaised q q' reason e := by
  cases e with
  | refresh live => obtain rfl := step; exact .inl owes
  | retainedSend _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, eqs⟩ := step
    rw [eqs] at owes; exact .inl owes
  | retainedRefuse _ _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, eqs⟩ := step
    rw [eqs] at owes; exact .inl owes
  | configured e =>
    cases e with
    | configure live => obtain rfl := step; exact .inl owes
    | pull e =>
      cases e with
      | reportPull _ => obtain rfl := step; exact .inl owes
      | base e =>
        obtain ⟨_, _, _, step⟩ := step
        cases e with
        | notice _ => rw [step.1] at owes; exact .inl owes
        | refill =>
          dsimp only at step
          generalize hp : q.res.pending = p at step
          generalize hu : q'.res.udp = w at step
          generalize hp' : q'.res.pending = p' at step
          cases step with
          | queue packet before after token failure room pending =>
            rw [hu] at owes
            obtain rfl := List.mem_singleton.mp owes
            exact .inr (.lookupFailed before after packet token hp failure hp' rfl room (by rw [hu]))
        | ordinary e =>
          obtain ⟨_, step, _⟩ := step
          cases e with
          | step _ _ => rw [(Udp.Host.runStep_step_iff.mp step).errors] at owes; exact .inl owes
          | take _ _ _ => rw [(Udp.Host.runStep_take_iff.mp step).errors] at owes; exact .inl owes
          | send _ _ _ _ => rw [(Udp.Host.runStep_send_iff.mp step).errors] at owes; exact .inl owes
          | failSend _ _ _ _ => rw [(Udp.Host.runStep_failSend_iff.mp step).errors] at owes; exact .inl owes
          | failEnded _ _ _ _ => rw [(Udp.Host.runStep_failEnded_iff.mp step).errors] at owes; exact .inl owes
          | takeError other =>
            have raised := (Udp.Host.runStep_takeError_iff.mp step).errors
            rw [raised] at owes
            rcases List.mem_append.mp owes with old | new
            · exact .inl old
            · obtain rfl := List.mem_singleton.mp new
              exact .inr (.refusedByIp raised)
          | deliverError _ =>
            obtain ⟨before, after, was, now⟩ := (Udp.Host.runStep_deliverError_iff.mp step).held
            rw [now] at owes
            rw [was]
            exact .inl (by
              rcases List.mem_append.mp owes with h | h
              · exact List.mem_append_left _ h
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ h))
          | upperRefusal =>
            have eqs : q'.res.udp = q.res.udp := step
            rw [eqs] at owes; exact .inl owes

/-- Every error a run of the ordinary reading owes has its origin in that run. -/
theorem coldWildcardOwedOrigin_of_run {c₀ : Cfg} {facts₀ : Udp.Host.Facts}
    {l : List RetainedUdpEvent} {q : RunWithConfig} {reason : StackBoundary.SendRefusal}
    (run : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) l q)
    (owes : reason ∈ q.res.udp.errors) : ColdWildcardOwedOrigin c₀ facts₀ l q reason := by
  induction run with
  | nil start => rw [start.2] at owes; cases owes
  | @snoc l q q' e ran step ih =>
    rcases udp_errors_step step owes with old | raised
    · obtain ⟨before, ev, after, q₁, q₂, rfl, ran₁, step₁, raised, since⟩ := ih old
      exact ⟨before, ev, after ++ [e], q₁, q₂, by simp, ran₁, step₁, raised, .snoc since ⟨step, owes⟩⟩
    · exact ⟨l, e, [], q, q', rfl, ran, step, raised, .nil rfl⟩

#print axioms coldWildcardOwedOrigin_of_run

end StackGlue.Poll
