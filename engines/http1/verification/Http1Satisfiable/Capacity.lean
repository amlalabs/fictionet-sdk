import Http1CapacityExamples
import Http1Satisfiable.Engine

/-! RFC 9112 9.3.2 permits a peer pipeline of arbitrary length. Section 9.5
places temporary overload at transport flow control. Requiring the HTTP
consumer to accept every head before draining any output is incompatible
with finite retained pending storage, for every engine implementation. -/

namespace HttpSpec.Interface

set_option autoImplicit false

/-- Actual calls accepted by an engine, starting from its constructor. -/
inductive Calls {σ ε : Type} (impl : Engine σ ε) : σ → Prop where
  | start (server : Bool) (recovery : Option Recovery) :
      Calls impl (impl.start server recovery)
  | step {st st' : σ} {i : Input} {o : Observation} :
      Calls impl st → impl.step st i = some (st', o) → Calls impl st'

private theorem pipeline_transport (n : Nat) : (CapacityExamples.pipeline n).transport = [] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa only [CapacityExamples.pipeline, receiveRequest, active, emit,
      emptyBody, Bool.true_and, List.append_nil] using ih

private theorem pipeline_next {cfg : Config} {facts : ApplicationFacts} {n : Nat}
    {o : Observation} {t : State}
    (h : Transition cfg facts (CapacityExamples.pipeline n)
      (.requestHead Http1Spec.exRequest .none) o t) :
    t = CapacityExamples.pipeline (n + 1) := by
  cases h with
  | move _ _ _ hm =>
    cases hm
    rename_i persist _ _ _ _ _ hp _ _ _
    have hc : option Http1Spec.exRequest.headers "close" = false := by decide
    have hv : Http1Spec.exRequest.version.atLeast11 = true := by decide
    simp only [Persists, hc, Bool.false_eq_true, ite_false, hv, ite_true] at hp
    subst persist
    rfl

private theorem pipeline_encodes {cfg : Config} {facts : ApplicationFacts} {sf : SendFacts}
    {ε : Type} {enc : Http1Spec.Interface.Encoder ε} {w : Option ε} {n : Nat}
    {outs : List TransportOut}
    (h : NewWrites (CapacityExamples.pipeline n) (CapacityExamples.pipeline (n + 1)) outs) :
    Encodes cfg facts sf enc (CapacityExamples.pipeline n) false w outs w := by
  obtain ⟨kept, heq, _, _⟩ := h
  rw [pipeline_transport] at heq
  have ho := (List.append_eq_nil_iff.mp heq.symm).2
  subst outs
  exact .nil w

/-- The old acceptance rule forces every legal peer head into retained state,
even without user drains. No implementation can satisfy it together with a
finite bound on its actual pending queue. This quantifies over all state
types, encoders, decoders and engines, rather than one reference run. -/
theorem unconditional_acceptance_no_capacity
    {σ ε : Type} (cfg : Config) (facts : ApplicationFacts) (sf : SendFacts)
    (dcfg : Http1Spec.Interface.DecoderConfig) (dec : Http1Spec.Interface.Decoder)
    (enc : Http1Spec.Interface.Encoder ε) (impl : Engine σ ε) (bound : Nat) :
    ¬ (Obligations cfg facts sf dcfg dec enc impl ∧
      ∀ st, Calls impl st → (impl.view st).pending.length ≤ bound) := by
  rintro ⟨h, hbound⟩
  have reaches : ∀ n, ∃ st, Calls impl st ∧ impl.view st = CapacityExamples.pipeline n := by
    intro n
    induction n with
    | zero => exact ⟨impl.start true none, .start true none, (h.start true none).1⟩
    | succ n ih =>
      obtain ⟨st, hs, hv⟩ := ih
      have ht := CapacityExamples.pipeline_step cfg facts n
      have he : ∀ outs, NewWrites (impl.view st) (CapacityExamples.pipeline (n + 1)) outs →
          ∃ w, Encodes cfg facts sf enc (impl.view st)
            (commandWait (.requestHead Http1Spec.exRequest .none)) (impl.writing st) outs w := by
        intro outs hn
        rw [hv] at hn ⊢
        exact ⟨_, pipeline_encodes hn⟩
      have ha := h.accepts st _ _ _ (hv ▸ CapacityExamples.pipeline_reachable cfg facts n)
        (hv ▸ ht) he
      obtain ⟨⟨st', o⟩, hh⟩ := Option.isSome_iff_exists.mp ha
      refine ⟨st', .step hs hh, ?_⟩
      exact pipeline_next (hv ▸ h.step st _ st' o hh)
  obtain ⟨st, hs, hv⟩ := reaches (bound + 1)
  have hb := hbound st hs
  rw [hv, (CapacityExamples.pipeline_shape _).2.2.2.2.1] at hb
  omega

#print axioms unconditional_acceptance_no_capacity

end HttpSpec.Interface
