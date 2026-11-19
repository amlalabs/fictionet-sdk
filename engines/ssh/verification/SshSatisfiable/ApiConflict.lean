import SshEngineSpec

namespace SshSpec.Satisfiable.ApiConflict

open Ssh SshSpec SshSpec.Interface

/-- The retained API fragment permits the former unguarded farewells. -/
inductive LegacyStep (c : Config) : State → Input → State → Prop where
  | current {s i t} : EngineStep c s i t → LegacyStep c s i t
  | disconnect (s reason) (live : s.closed = false) :
      LegacyStep c s (.disconnect reason) (SshSpec.disconnect s reason)
  | transportError (s reason) (live : s.closed = false) :
      LegacyStep c s (.transportError reason) (SshSpec.disconnect s reason)

inductive LegacyTransition (c : Config) : State → Input → Observation → State → Prop where
  | step {s i t} : c.Valid → LegacyStep c s i t → LegacyTransition c s i (observe s i) t
  | refused {s i} : c.Valid → applicationCommand i = true →
      (¬∃ t, LegacyStep c s i t) → LegacyTransition c s i .refused s
  | emptyTransport {s} : c.Valid → s.output = [] →
      LegacyTransition c s .drainTransport (.transport none) s
  | emptyNotice {s} : c.Valid → s.notices = [] →
      LegacyTransition c s .drainNotice (.notice none) s
  | silentFailure {s i t packet reason desc lang} :
      c.Valid → LegacyStep c s i t →
      ((∃ p, i = .receive p) ∨ i = .process ∨ (∃ r, i = .transportError r) ∨ i = .invalidIdentification) →
      t.closed = true → t.output = s.output ++ [.packet packet, .close] →
      packet.message = .disconnect reason desc lang → reason ≠ 7 →
      LegacyTransition c s i (observe s i)
        { t with output := s.output ++ [.close], sendSequence := s.sendSequence }

/-- Necessary start, step and accepts requirements of the former interface
at identification and local disconnect. Other API policies do not affect
the counterexample's two calls. -/
structure LegacyObligations {σ : Type} (c : Config) (impl : Engine σ) : Prop where
  start : c.Valid → impl.view (impl.start c) = initial c
  step : c.Valid → ∀ st i o st', Engine.Reachable impl c st →
    (i = .identify ∨ ∃ reason, i = .disconnect reason) → impl.step st i = some (o, st') →
    LegacyTransition c (impl.view st) i o (impl.view st')
  accepts : c.Valid → ∀ st i o t, Engine.Reachable impl c st →
    (i = .identify ∨ ∃ reason, i = .disconnect reason) →
    LegacyTransition c (impl.view st) i o t → (impl.step st i).isSome = true

def PacketSafety (s : State) : Prop :=
  ∀ p, TransportOutput.packet p ∈ s.output → MaySend .server p.message

def greeted (c : Config) : State :=
  { initial c with identificationSent := true, output := [.identification c.identification] }

theorem force {σ : Type} {c : Config} {impl : Engine σ}
    (valid : c.Valid) (h : LegacyObligations c impl) (st : σ)
    (reachable : Engine.Reachable impl c st) (i : Input) (o : Observation) (t : State)
    (transition : LegacyTransition c (impl.view st) i o t)
    (unique : ∀ o' t', LegacyTransition c (impl.view st) i o' t' → o' = o ∧ t' = t)
    (api : i = .identify ∨ ∃ reason, i = .disconnect reason) :
    ∃ st', impl.step st i = some (o, st') ∧ impl.view st' = t := by
  have accepted := h.accepts valid st i o t reachable api transition
  cases result : impl.step st i with
  | none => simp [result] at accepted
  | some resultValue =>
    obtain ⟨o', st'⟩ := resultValue
    obtain ⟨same, view⟩ := unique _ _ (h.step valid st i o' st' reachable api result)
    subst o'
    exact ⟨st', rfl, view⟩

/-- RFC 4253 section 11.1: code zero is neither a table value nor private
use. Every implementation of the former interface is forced to commit it
after identification, contradicting protocol sender safety. -/
theorem legacy_protocol_conflict {σ : Type} (c : Config) (impl : Engine σ)
    (valid : c.Valid) (h : LegacyObligations c impl) :
    ¬ (∀ st, Engine.Reachable impl c st → PacketSafety (impl.view st)) := by
  intro safe
  have initialView := h.start valid
  have identify : LegacyTransition c (initial c) .identify .none (greeted c) :=
    .step valid (.current (.identify _ rfl rfl (initial_output_room c valid)))
  obtain ⟨st, first, view⟩ := force valid h (impl.start c) .start .identify .none (greeted c)
    (by rw [initialView]; exact identify) (by
      intro o t transition
      rw [initialView] at transition
      cases transition with
      | step _ step => cases step with | current step => cases step; exact ⟨rfl, rfl⟩
      | refused _ _ disabled => exact False.elim (disabled ⟨_, .current (.identify _ rfl rfl (initial_output_room c valid))⟩)
      | silentFailure _ _ input => simp at input) (Or.inl rfl)
  have reachable := Engine.Reachable.step (Engine.Reachable.start (impl := impl) (c := c)) first
  have farewell : LegacyTransition c (greeted c) (.disconnect 0) .none (disconnect (greeted c) 0) :=
    .step valid (.disconnect _ _ rfl)
  obtain ⟨last, second, finalView⟩ := force valid h st reachable (.disconnect 0) .none
    (disconnect (greeted c) 0) (by rw [view]; exact farewell) (by
      intro o t transition
      rw [view] at transition
      cases transition with
      | step _ step =>
        cases step with
        | current step => cases step; exact ⟨rfl, rfl⟩
        | disconnect => exact ⟨rfl, rfl⟩
      | refused _ _ disabled => exact False.elim (disabled ⟨_, .disconnect _ _ rfl⟩)
      | silentFailure _ _ input => simp at input) (Or.inr ⟨0, rfl⟩)
  have committed := safe last (.step reachable second) ⟨.disconnect 0 [] [], 0, 0, none⟩
  rw [finalView] at committed
  have invalid := committed (by simp [disconnect, greeted, emit, stop, initial, packetLimit])
  have forbidden : ¬MaySend .server (.disconnect 0 [] []) := by
    simp [MaySend, Msg.SendValid, disconnectReasonSendable]
  exact forbidden invalid

theorem fixed_refuses_reserved_disconnect (c : Config) (valid : c.Valid) (s : State)
    (identified : s.identificationSent = true) :
    Transition c s (.disconnect 0) .refused s := by
  apply Transition.refused s _ valid rfl
  rintro ⟨t, step⟩
  cases step with
  | disconnect _ _ reasonValid =>
    exact (by decide : ¬disconnectReasonSendable 0 = true) (reasonValid identified)

theorem fixed_reserved_disconnect_only_refused (c : Config) (s : State)
    (identified : s.identificationSent = true)
    (o : Observation) (t : State) (transition : Transition c s (.disconnect 0) o t) :
    o = .refused := by
  cases transition with
  | step _ _ _ step =>
    cases step with
    | disconnect _ _ reasonValid =>
      exact False.elim ((by decide : ¬disconnectReasonSendable 0 = true) (reasonValid identified))
  | refused => rfl
  | silentFailure _ _ _ _ _ _ _ _ input => simp at input

theorem fixed_rejects_reserved_disconnect (c : Config) :
    ¬Transition c (greeted c) (.disconnect 0) .none (disconnect (greeted c) 0) := by
  intro transition
  have impossible := fixed_reserved_disconnect_only_refused c _ rfl _ _ transition
  cases impossible

theorem fixed_rejects_reserved_transport_error (c : Config) (s : State)
    (identified : s.identificationSent = true) :
    ¬∃ o t, Transition c s (.transportError 0) o t := by
  rintro ⟨o, t, transition⟩
  cases transition with
  | step _ _ _ step =>
    cases step with
    | transportError _ _ reasonValid =>
      exact (by decide : ¬disconnectReasonSendable 0 = true) (reasonValid identified)
  | refused _ _ application => simp [applicationCommand] at application
  | silentFailure _ _ _ _ _ _ _ step =>
    cases step with
    | transportError _ _ reasonValid =>
      exact (by decide : ¬disconnectReasonSendable 0 = true) (reasonValid identified)

theorem preidentification_closes (c : Config) (s : State) (reason : UInt32)
    (live : s.closed = false) (before : s.identificationSent = false) :
    EngineStep c s (.disconnect reason) (stop s reason) ∧
    EngineStep c s (.transportError reason) (stop s reason) := by
  have noPacket : s.identificationSent = true → disconnectReasonSendable reason = true := by
    intro identified
    rw [before] at identified
    cases identified
  constructor
  · simpa [disconnect, before] using EngineStep.disconnect (c := c) s reason live noPacket
  · simpa [disconnect, before] using EngineStep.transportError (c := c) s reason live noPacket

#print axioms legacy_protocol_conflict
#print axioms fixed_refuses_reserved_disconnect
#print axioms fixed_rejects_reserved_disconnect
#print axioms fixed_rejects_reserved_transport_error
#print axioms preidentification_closes

end SshSpec.Satisfiable.ApiConflict
