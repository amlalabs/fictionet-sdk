import SshRefines.Run
import SshRefines.Tick

/-! # A concrete tick

The hypotheses of `tick_refines` can be met: from the state the translated
constructor builds, a tick of one second returns an observation and its
views form a spec transition. Nothing here is assumed; the world, the model,
the configuration and the settings are `SshRefines.Run`'s. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines.Run

open RingProofs View
open SshSpec.Satisfiable (config config_valid)

theorem tick_returns (s : engine.Ssh Bt Unit Unit Int SshSpec.Material) (e : Std.U64) :
    ∀ o s', step.Ssh.step bytesInst worldInst accountsInst s (.Tick e) = ok (o, s') →
      s.closed = false → o.isSome := by
  intro o s' h live
  cases ht : engine.Ssh.tick bytesInst worldInst accountsInst s e
  all_goals simp [step.Ssh.step, step.Ssh.on_tick, live, ht] at h
  rw [← h.1]; rfl

/-- RFC 4252 section 4 (authentication timeout): from the state the
constructor builds, a tick of the whole timeout (600000 ms, no service
started) takes the timeout branch of `tick_refines`: the translated state's
view is closed, and its last notice is `.disconnected 14`
(SSH_DISCONNECT_NO_MORE_AUTH_METHODS_AVAILABLE). -/
theorem tick_example :
    ∃ (s₀ s₁ : engine.Ssh Bt Unit Unit Int SshSpec.Material)
      (o : step.Observation Bt Int SshSpec.Material),
      engine.Ssh.new bytesInst worldInst accountsInst settings () () = ok (some s₀) ∧
      step.Ssh.step bytesInst worldInst accountsInst s₀ (.Tick 600000#u64) = ok (some o, s₁) ∧
      view model config s₀ = SshSpec.initial config ∧
      SshSpec.Transition config (view model config s₀) (.tick 600000)
        (SshRefines.observation model config o) (view model config s₁) ∧
      (view model config s₁).closed = true ∧
      (view model config s₁).notices.getLast? = some (.disconnected 14) := by
  obtain ⟨s₀, hnew, r₀, _⟩ := new_builds bytesInst worldInst accountsInst model config config_valid
    settings () () laws agrees rfl
  have init := r₀.view
  have live : s₀.closed = false := by
    have := congrArg SshSpec.State.closed init; simpa [view, SshSpec.initial] using this
  have draw : DrawFits (SshSpec.initial config) := by unfold DrawFits; decide
  have time : TickFits (SshSpec.initial config) (600000#u64).val := by
    unfold TickFits; decide
  obtain ⟨o, s₁, h, tr, _⟩ := advance
    (tick_refines bytesInst worldInst accountsInst model config config_valid s₀ _ r₀ laws draw
      600000#u64 time)
    (fun o s' h => tick_returns s₀ _ o s' h live)
  have after : view model config s₁ = SshSpec.tick config (SshSpec.initial config) 600000 := by
    have tr' := tr
    generalize view model config s₁ = v at tr' ⊢
    generalize SshRefines.observation model config o = ob at tr'
    cases tr' with
    | step _ _ _ st => cases st; rfl
    | refused _ _ application _ => simp [SshSpec.applicationCommand] at application
    | silentFailure _ _ _ _ _ _ _ _ input => simp at input
  have timedOut : SshSpec.tick config (SshSpec.initial config) 600000 =
      SshSpec.disconnect { SshSpec.initial config with now := 600000 } 14 := by
    unfold SshSpec.tick
    simp [SshSpec.activeService, SshSpec.initial, config, SshSpec.Satisfiable.config]
  refine ⟨s₀, s₁, o, hnew, h, init, by rw [init]; exact tr, ?_, ?_⟩
  · rw [after, timedOut]; exact SshSpec.Memory.disconnect_closed _ _
  · rw [after, timedOut]
    simp [SshSpec.disconnect, SshSpec.stop, SshSpec.initial]

#print axioms tick_example

end SshRefines.Run
