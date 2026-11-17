import SshSatisfiable.Runs
import SshCapacity

namespace SshSpec.Satisfiable

open Ssh SshSpec SshSpec.Interface

/-- Close explicitly, deliver the close notification, then allow empty drains.
The successful key exchange is demonstrated separately by `Runs.handshake_run`. -/
noncomputable def closingStates : Nat → State
  | 0 => initial config
  | 1 => disconnect (initial config) 11
  | _ + 2 => { disconnect (initial config) 11 with output := [] }

def closingInputs : Nat → Input
  | 0 => .disconnect 11
  | _ + 1 => .drainTransport

noncomputable def closingObservations (n : Nat) : Observation :=
  observe (closingStates n) (closingInputs n)

theorem closing_run : ConformingRun config closingStates closingInputs closingObservations := by
  refine ⟨⟨rfl, ?_⟩, ?_⟩
  · intro n
    rcases n with _ | n
    · exact Transition.step _ _ _ config_valid (EngineStep.disconnect _ _ rfl (fun _ => rfl))
    rcases n with _ | n
    · exact Transition.step _ _ _ config_valid (EngineStep.drainTransport _ .close [] rfl)
    · exact Transition.emptyTransport _ config_valid rfl
  · intro w start recurring
    obtain ⟨n, _, later, enabled⟩ := recurring 2
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le later
    rw [Nat.add_comm 2 k] at enabled
    simp only [closingStates] at enabled
    rcases enabled with ⟨_, i, t, work, step⟩
    cases step <;> simp_all [initial, disconnect, stop, channel, workOf]

/-- The fair closing run is taken by this same engine, including the
observable close and its removal from the output queue. -/
theorem closing_engine_run (n : Nat) :
    impl.step (config, closingStates n) (closingInputs n) =
      some (closingObservations n, (config, closingStates (n + 1))) := by
  have hr := closing_run.1.2 n
  have unique : ∀ o t, Transition config (closingStates n) (closingInputs n) o t →
      o = closingObservations n ∧ t = closingStates (n + 1) := by
    intro o t ht
    rcases n with _ | n
    · cases ht with
      | step _ _ _ hs => cases hs; exact ⟨rfl, rfl⟩
      | refused _ _ _ disabled => exact False.elim (disabled ⟨_, .disconnect _ _ rfl (fun _ => rfl)⟩)
      | silentFailure _ _ _ _ _ _ _ _ input _ _ _ _ => simp [closingInputs] at input
    · rcases n with _ | n
      · cases ht with
        | step _ _ _ hs =>
          cases hs
          simp_all [closingStates, disconnect, initial, stop, closingObservations, closingInputs, observe]
        | emptyTransport _ empty => simp [closingStates, disconnect, initial, stop] at empty
        | refused _ _ application _ => simp [closingInputs, applicationCommand] at application
        | silentFailure _ _ _ _ _ _ _ _ input _ _ _ _ => simp [closingInputs] at input
      · cases ht with
        | step _ _ _ hs => cases hs; simp_all [closingStates]
        | emptyTransport => exact ⟨rfl, rfl⟩
        | refused _ _ application _ => simp [closingInputs, applicationCommand] at application
        | silentFailure _ _ _ _ _ _ _ _ input _ _ _ _ => simp [closingInputs] at input
  show stepOf (config, closingStates n) (closingInputs n) = _
  unfold stepOf
  have hex : ∃ o t, Transition config (closingStates n) (closingInputs n) o t := ⟨_, _, hr⟩
  rw [dite_eq_left hex]
  obtain ⟨ho, ht⟩ := unique _ _ (Classical.choose_spec (Classical.choose_spec hex))
  exact congrArg some (Prod.ext ho (Prod.ext rfl ht))

theorem close_delivered : closingObservations 1 = .transport (some .close) ∧
    (closingStates 2).output = [] ∧ (closingStates 2).closed = true := by
  exact ⟨rfl, rfl, rfl⟩

/-- At capacity the engine leaves the packet with the provider. -/
theorem full_inbox_refused (s : State) (p : Received)
    (full : config.inboxLimit ≤ s.inbox.length) :
    impl.step (config, s) (.receive p) = none := by
  have h := Capacity.full_not_enabled config s full p
  simp only [impl, stepOf]
  exact dite_eq_right h

/-- All interface fields, capacity admission and a fair closing run hold
for the same configuration, primitives and engine. -/
theorem satisfiable_with_closing :
    config.Valid ∧ Obligations toyPrims identMode ownLimits defaultPeerLimits config impl ∧
    Ssh.Interface.CodecObligations toyPrims codecImpl ∧
    (∀ s p, config.inboxLimit ≤ s.inbox.length → impl.step (config, s) (.receive p) = none) ∧
    ConformingRun config closingStates closingInputs closingObservations ∧
    (∀ n, impl.step (config, closingStates n) (closingInputs n) =
      some (closingObservations n, (config, closingStates (n + 1)))) :=
  ⟨config_valid, obligations, codecObligations, full_inbox_refused, closing_run, closing_engine_run⟩

#print axioms closing_run
#print axioms closing_engine_run
#print axioms close_delivered
#print axioms full_inbox_refused
#print axioms satisfiable_with_closing

end SshSpec.Satisfiable
