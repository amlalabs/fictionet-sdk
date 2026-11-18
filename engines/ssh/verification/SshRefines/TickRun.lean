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

theorem tick_example :
    ∃ (s₀ s₁ : engine.Ssh Bt Unit Unit Int SshSpec.Material)
      (o : step.Observation Bt Int SshSpec.Material),
      engine.Ssh.new bytesInst worldInst accountsInst settings () () = ok (some s₀) ∧
      step.Ssh.step bytesInst worldInst accountsInst s₀ (.Tick 1000#u64) = ok (some o, s₁) ∧
      view model config s₀ = SshSpec.initial config ∧
      SshSpec.Transition config (view model config s₀) (.tick 1000)
        (SshRefines.observation model config o) (view model config s₁) := by
  obtain ⟨s₀, hnew, r₀, _⟩ := new_builds bytesInst worldInst accountsInst model config config_valid
    settings () () laws agrees rfl
  have init := r₀.view
  have live : s₀.closed = false := by
    have := congrArg SshSpec.State.closed init; simpa [view, SshSpec.initial] using this
  have fits : Fits (SshSpec.initial config) := ⟨fits_empty, fits_empty⟩
  have kf : KexFits (SshSpec.initial config) :=
    ⟨by simp only [SshSpec.initial, List.length_nil]; scalar_tac, by decide⟩
  have names : NamesFit (SshSpec.initial config) :=
    ⟨fun x hx => by simp [SshSpec.initial] at hx, by
      simp only [SshSpec.initial, List.length_nil]; scalar_tac⟩
  have time : TickFits (SshSpec.initial config) (1000#u64).val := by
    unfold TickFits; decide
  obtain ⟨o, s₁, h, tr, _⟩ := advance
    (tick_refines bytesInst worldInst accountsInst model config config_valid s₀ _ r₀ laws fits kf
      names 1000#u64 time)
    (fun o s' h => tick_returns s₀ _ o s' h live)
  exact ⟨s₀, s₁, o, hnew, h, init, by rw [init]; exact tr⟩

#print axioms tick_example

end SshRefines.Run
