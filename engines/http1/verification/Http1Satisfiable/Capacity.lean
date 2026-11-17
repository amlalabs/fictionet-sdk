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
      Calls impl st → impl.take st i = some (st', o) → Calls impl st'

/-- The former acceptance field, preserved for the rejected counterexample.
It had no storage-admission premise. -/
def UnconditionalAcceptance {σ ε : Type} (cfg : Config) (facts : ApplicationFacts)
    (sf : SendFacts) (enc : Http1Spec.Interface.Encoder ε) (impl : Engine σ ε) : Prop :=
  ∀ st i o t, Reachable cfg facts (impl.view st) →
    Transition cfg facts (impl.view st) i o t →
    (∀ outs, NewWrites (impl.view st) t outs →
      ∃ w, Encodes cfg facts sf enc (impl.view st) (commandWait i) (impl.writing st) outs w) →
    (impl.take st i).isSome = true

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
      UnconditionalAcceptance cfg facts sf enc impl ∧
      ∀ st, Calls impl st → (impl.view st).pending.length ≤ bound) := by
  rintro ⟨h, haccepts, hbound⟩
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
      have ha := haccepts st _ _ _ (hv ▸ CapacityExamples.pipeline_reachable cfg facts n)
        (hv ▸ ht) he
      obtain ⟨⟨st', o⟩, hh⟩ := Option.isSome_iff_exists.mp ha
      refine ⟨st', .step hs hh, ?_⟩
      have ht' := h.step st (.requestHead Http1Spec.exRequest .none)
      rw [Engine.take_some.mp hh] at ht'
      exact pipeline_next (hv ▸ ht'.1)
  obtain ⟨st, hs, hv⟩ := reaches (bound + 1)
  have hb := hbound st hs
  rw [hv, (CapacityExamples.pipeline_shape _).2.2.2.2.1] at hb
  omega

/-- Descriptor bounds hold along actual accepted engine calls, rather than
only along a separately assumed admitted reference run. -/
theorem obligations_calls_fits
    {σ ε : Type} {cfg : Config} {facts : ApplicationFacts} {sf : SendFacts}
    {dcfg : Http1Spec.Interface.DecoderConfig} {dec : Http1Spec.Interface.Decoder}
    {enc : Http1Spec.Interface.Encoder ε} {impl : Engine σ ε}
    (h : Obligations cfg facts sf dcfg dec enc impl) {st : σ} (hc : Calls impl st) :
    QueueFits cfg (impl.view st) := by
  induction hc with
  | start server recovery => exact (h.start server recovery).2.2
  | @step st st' i o _ hh _ =>
    have hs := h.step st i
    rw [Engine.take_some.mp hh] at hs
    exact hs.2

/-- The model's descriptor bound needs no assumption about a decoder. -/
theorem satEngine_calls_fits {ε : Type} (cfg : Config) (facts : ApplicationFacts)
    (sf : SendFacts) (enc : Http1Spec.Interface.Encoder ε) {st : State × Option ε}
    (hc : Calls (satEngine cfg facts sf enc) st) : QueueFits cfg st.1 := by
  induction hc with
  | start server recovery => exact (satEngine_start cfg facts sf enc server recovery).2.2
  | @step st st' i o _ hh _ =>
    have hs := satEngine_steps cfg facts sf enc st i
    rw [Engine.take_some.mp hh] at hs
    exact hs.2

/-- The repaired spec rejects the old unconditional pipeline consumer. -/
theorem rejects_unconditional_acceptance
    {σ ε : Type} {cfg : Config} {facts : ApplicationFacts} {sf : SendFacts}
    {dcfg : Http1Spec.Interface.DecoderConfig} {dec : Http1Spec.Interface.Decoder}
    {enc : Http1Spec.Interface.Encoder ε} {impl : Engine σ ε}
    (h : Obligations cfg facts sf dcfg dec enc impl) :
    ¬ UnconditionalAcceptance cfg facts sf enc impl := by
  intro ha
  exact unconditional_acceptance_no_capacity cfg facts sf dcfg dec enc impl cfg.queues.pending
    ⟨h, ha, fun _ hc => (obligations_calls_fits h hc).1⟩

/-- The witness accepts a real first request for every nonempty descriptor
configuration, even when no encoder head call is available. Incoming heads
produce application events and require no outgoing message. -/
theorem satEngine_first_head {ε : Type} (cfg : Config) (facts : ApplicationFacts)
    (sf : SendFacts) (enc : Http1Spec.Interface.Encoder ε) :
    ((satEngine cfg facts sf enc).step (CapacityExamples.pipeline 0, none)
      (.requestHead Http1Spec.exRequest .none)).isAccepted = true := by
  have hp : 0 + 1 ≤ cfg.queues.pending := cfg.queues.pendingRoom
  have hu : 2 * (0 + 1) ≤ cfg.queues.user := by
    have := cfg.queues.userRoom
    omega
  have ha := CapacityExamples.pipeline_admitted cfg facts 0 hp hu
  have he : ∀ outs, NewWrites (CapacityExamples.pipeline 0) (CapacityExamples.pipeline 1) outs →
      ∃ w, Encodes cfg facts sf enc (CapacityExamples.pipeline 0) false none outs w := by
    intro outs hn
    exact ⟨none, pipeline_encodes hn⟩
  obtain ⟨w, hw⟩ := stepOk_of_encodes (st := (CapacityExamples.pipeline 0, none))
    (i := .requestHead Http1Spec.exRequest .none) ha.1 he
  simpa only [Engine.take_isSome] using satEngine_isSome hw ha.2

/-- At the pending limit the same valid peer input remains below HTTP. The
witness returns blocked and cannot retain another pipeline entry. -/
theorem satEngine_pipeline_full {ε : Type} (cfg : Config) (facts : ApplicationFacts)
    (sf : SendFacts) (enc : Http1Spec.Interface.Encoder ε) (w : Option ε) (n : Nat)
    (hn : cfg.queues.pending ≤ n) :
    (satEngine cfg facts sf enc).step (CapacityExamples.pipeline n, w)
      (.requestHead Http1Spec.exRequest .none) =
        .blocked (.requestHead Http1Spec.exRequest .none) := by
  classical
  have hfull := CapacityExamples.pipeline_full cfg facts n hn
  have hnstep : ¬ ∃ p : Observation × State × Option ε,
      StepOk cfg facts sf enc (CapacityExamples.pipeline n, w)
        (.requestHead Http1Spec.exRequest .none) p.1 p.2.1 p.2.2 ∧ QueueFits cfg p.2.1 := by
    rintro ⟨⟨o, t, w'⟩, ⟨ht, _⟩, hf⟩
    exact hfull ⟨o, t, ht, hf⟩
  have hv : Viable cfg facts sf enc w (CapacityExamples.pipeline n)
      (.requestHead Http1Spec.exRequest .none) := by
    refine ⟨.silent, CapacityExamples.pipeline (n + 1),
      CapacityExamples.pipeline_step cfg facts n, ?_⟩
    intro outs ho
    exact ⟨w, pipeline_encodes ho⟩
  unfold satEngine
  dsimp only
  rw [dite_eq_right hnstep, ite_eq_left hv]
  rfl

#print axioms unconditional_acceptance_no_capacity
#print axioms obligations_calls_fits
#print axioms satEngine_calls_fits
#print axioms rejects_unconditional_acceptance
#print axioms satEngine_first_head
#print axioms satEngine_pipeline_full

end HttpSpec.Interface
