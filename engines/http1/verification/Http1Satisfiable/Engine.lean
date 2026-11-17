import Http1EngineSpec
import Http1CapacityExamples

/-!
# A satisfying engine: the step relation

The engine below takes an input exactly when the spec's `Transition` allows a
step whose transport writes the encoder takes, and then makes such a step. It is
a plain Lean model over the spec's own `State`; it imports no translation. This
file proves the four obligations that follow from that construction (`start`,
`step`, `writes`, `accepts`). `consumes`, the obligation that every input the
lower layer offers is taken, is proved in `Http1Satisfiable.Consumes`.
-/

namespace HttpSpec.Interface

set_option autoImplicit false

/-- Project accepted submissions for the finite-run proofs. A successful
projection is exactly an accepted call, with the same state and observation. -/
def Engine.take {σ ε : Type} (impl : Engine σ ε) (st : σ) (i : Input) :
    Option (σ × Observation) :=
  match impl.step st i with
  | .accepted st' o => some (st', o)
  | _ => none

theorem Engine.take_some {σ ε : Type} {impl : Engine σ ε} {st st' : σ} {i : Input}
    {o : Observation} : impl.take st i = some (st', o) ↔ impl.step st i = .accepted st' o := by
  unfold Engine.take
  cases impl.step st i <;> simp

@[simp] theorem Engine.take_isSome {σ ε : Type} (impl : Engine σ ε) (st : σ) (i : Input) :
    (impl.take st i).isSome = (impl.step st i).isAccepted := by
  unfold Engine.take
  cases impl.step st i <;> rfl

/-! ## The new writes of a step -/

/-- The largest `k ≤ n` with `P k`, or `0`. -/
def greatest (P : Nat → Prop) [DecidablePred P] : Nat → Nat
  | 0 => 0
  | n + 1 => if P (n + 1) then n + 1 else greatest P n

theorem greatest_le (P : Nat → Prop) [DecidablePred P] : ∀ n, greatest P n ≤ n
  | 0 => Nat.le_refl 0
  | n + 1 => by
    unfold greatest
    split
    · exact Nat.le_refl _
    · exact Nat.le_succ_of_le (greatest_le P n)

theorem greatest_spec (P : Nat → Prop) [DecidablePred P] (h0 : P 0) : ∀ n, P (greatest P n)
  | 0 => h0
  | n + 1 => by
    unfold greatest
    split
    · assumption
    · exact greatest_spec P h0 n

theorem le_greatest (P : Nat → Prop) [DecidablePred P] :
    ∀ n m, m ≤ n → P m → m ≤ greatest P n
  | 0, m, hm, _ => hm
  | n + 1, m, hm, hp => by
    unfold greatest
    split
    · exact hm
    · rename_i hn
      rcases Nat.lt_or_eq_of_le hm with hlt | heq
      · exact le_greatest P n m (Nat.le_of_lt_succ hlt) hp
      · exact absurd (heq ▸ hp) hn

/-- A step always has new writes: keep the longest prefix of the new FIFO that
the old FIFO contains. -/
theorem newWrites_exists (s t : State) : ∃ outs, NewWrites s t outs := by
  classical
  let P : Nat → Prop := fun k => (t.transport.take k).Sublist s.transport
  let K := greatest P t.transport.length
  have hK : K ≤ t.transport.length := greatest_le _ _
  refine ⟨t.transport.drop K, t.transport.take K, (List.take_append_drop _ _).symm, ?_, ?_⟩
  · exact greatest_spec P (by simp [P]) _
  · intro kept' outs' h hs
    have hk : t.transport.take kept'.length = kept' := by rw [h]; simp
    have hle : kept'.length ≤ t.transport.length := by rw [h]; simp
    have hP : P kept'.length := by simp only [P]; rw [hk]; exact hs
    have := le_greatest P _ _ hle hP
    simp only [List.length_take]
    omega

/-- The new writes of a step are unique. -/
theorem newWrites_unique {s t : State} {a b : List TransportOut}
    (ha : NewWrites s t a) (hb : NewWrites s t b) : a = b := by
  obtain ⟨ka, ea, sa, ma⟩ := ha
  obtain ⟨kb, eb, sb, mb⟩ := hb
  have hlen : ka.length = kb.length := Nat.le_antisymm (mb ka a ea sa) (ma kb b eb sb)
  exact (List.append_inj (ea.symm.trans eb) hlen).2

/-! ## The engine -/

/-- A step the engine may make from engine state `st` on input `i`: a transition
of the spec, with the encoder taking every transport output it queues. -/
def StepOk (cfg : Config) (facts : ApplicationFacts) (sf : SendFacts) {ε : Type}
    (enc : Http1Spec.Interface.Encoder ε) (st : State × Option ε) (i : Input)
    (o : Observation) (t : State) (w' : Option ε) : Prop :=
  Transition cfg facts st.1 i o t ∧
    ∀ outs, NewWrites st.1 t outs → Encodes cfg facts sf enc st.1 (commandWait i) st.2 outs w'

/-- The engine: the spec's `State` with the encoder state of the message being
written. It accepts an input when some step is allowed and encodable, and then
takes one such step. -/
noncomputable def satEngine (cfg : Config) (facts : ApplicationFacts) (sf : SendFacts)
    {ε : Type} (enc : Http1Spec.Interface.Encoder ε) : Engine (State × Option ε) ε where
  start server recovery := (initial server recovery, none)
  step st i :=
    open Classical in
    if h : ∃ p : Observation × State × Option ε,
        StepOk cfg facts sf enc st i p.1 p.2.1 p.2.2 ∧ QueueFits cfg p.2.1 then
      .accepted (h.choose.2.1, h.choose.2.2) h.choose.1
    else if Viable cfg facts sf enc st.2 st.1 i then
      if applicationInput i then .busy i else .blocked i
    else .invalid i
  view := Prod.fst
  writing := Prod.snd

theorem satEngine_step_spec {cfg : Config} {facts : ApplicationFacts} {sf : SendFacts}
    {ε : Type} {enc : Http1Spec.Interface.Encoder ε} {st st' : State × Option ε} {i : Input}
    {o : Observation} (h : (satEngine cfg facts sf enc).take st i = some (st', o)) :
    StepOk cfg facts sf enc st i o st'.1 st'.2 := by
  have h := Engine.take_some.mp h
  unfold satEngine at h
  simp only at h
  split at h
  · rename_i hex
    cases h
    exact hex.choose_spec.1
  · split at h
    · split at h <;> cases h
    · cases h

/-- The engine takes an input whenever an allowed and encodable step exists. -/
theorem satEngine_isSome {cfg : Config} {facts : ApplicationFacts} {sf : SendFacts}
    {ε : Type} {enc : Http1Spec.Interface.Encoder ε} {st : State × Option ε} {i : Input}
    {o : Observation} {t : State} {w' : Option ε} (h : StepOk cfg facts sf enc st i o t w')
    (hf : QueueFits cfg t) :
    ((satEngine cfg facts sf enc).take st i).isSome = true := by
  rw [Engine.take_isSome]
  unfold satEngine
  simp only
  split
  · rfl
  · rename_i hn
    exact absurd ⟨(o, t, w'), h, hf⟩ hn

/-- A transition whose single set of new writes is encodable gives a step. -/
theorem stepOk_of_encodes {cfg : Config} {facts : ApplicationFacts} {sf : SendFacts}
    {ε : Type} {enc : Http1Spec.Interface.Encoder ε} {st : State × Option ε} {i : Input}
    {o : Observation} {t : State} (ht : Transition cfg facts st.1 i o t)
    (he : ∀ outs, NewWrites st.1 t outs →
      ∃ w', Encodes cfg facts sf enc st.1 (commandWait i) st.2 outs w') :
    ∃ w', StepOk cfg facts sf enc st i o t w' := by
  obtain ⟨outs, hn⟩ := newWrites_exists st.1 t
  obtain ⟨w', hw⟩ := he outs hn
  exact ⟨w', ht, fun outs' hn' => by rw [newWrites_unique hn' hn]; exact hw⟩

theorem satEngine_start (cfg : Config) (facts : ApplicationFacts) (sf : SendFacts)
    {ε : Type} (enc : Http1Spec.Interface.Encoder ε) (server : Bool)
    (recovery : Option Recovery) :
    (satEngine cfg facts sf enc).view ((satEngine cfg facts sf enc).start server recovery) =
        initial server recovery ∧
      (satEngine cfg facts sf enc).writing ((satEngine cfg facts sf enc).start server recovery) =
        none ∧ QueueFits cfg (initial server recovery) :=
  ⟨rfl, rfl, CapacityExamples.initial_fits cfg server recovery⟩

theorem satEngine_steps (cfg : Config) (facts : ApplicationFacts) (sf : SendFacts)
    {ε : Type} (enc : Http1Spec.Interface.Encoder ε) :
    ∀ st i, match (satEngine cfg facts sf enc).step st i with
      | .accepted st' o => Admitted cfg facts ((satEngine cfg facts sf enc).view st) i o
          ((satEngine cfg facts sf enc).view st')
      | refused => RefusalOk cfg facts sf enc ((satEngine cfg facts sf enc).writing st)
          ((satEngine cfg facts sf enc).view st) i refused := by
  classical
  intro st i
  unfold satEngine
  dsimp only
  by_cases h : ∃ p : Observation × State × Option ε,
      StepOk cfg facts sf enc st i p.1 p.2.1 p.2.2 ∧ QueueFits cfg p.2.1
  · rw [dite_eq_left h]
    exact ⟨h.choose_spec.1.1, h.choose_spec.2⟩
  · rw [dite_eq_right h]
    have hroom : ¬ WritableAdmission cfg facts sf enc st.2 st.1 i := by
      rintro ⟨o, t, ⟨ht, hf⟩, he⟩
      obtain ⟨w', hw⟩ := stepOk_of_encodes (st := st) ht he
      exact h ⟨(o, t, w'), hw, hf⟩
    by_cases hv : Viable cfg facts sf enc st.2 st.1 i
    · rw [ite_eq_left hv]
      obtain ⟨o, t, ht, he⟩ := hv
      by_cases ha : applicationInput i = true
      · rw [ite_eq_left ha]
        exact ⟨rfl, ha, ⟨o, t, ht⟩, .inr ⟨⟨o, t, ht, he⟩, hroom⟩⟩
      · rw [ite_eq_right ha]
        have hb : applicationInput i = false := Bool.eq_false_iff.mpr ha
        exact ⟨rfl, hb, ⟨o, t, ht⟩, .inr ⟨⟨o, t, ht, he⟩, hroom⟩⟩
    · rw [ite_eq_right hv]
      exact ⟨rfl, hv⟩

theorem satEngine_writes (cfg : Config) (facts : ApplicationFacts) (sf : SendFacts)
    {ε : Type} (enc : Http1Spec.Interface.Encoder ε) :
    ∀ st i st' o outs, Reachable cfg facts ((satEngine cfg facts sf enc).view st) →
      (satEngine cfg facts sf enc).step st i = .accepted st' o →
      NewWrites ((satEngine cfg facts sf enc).view st) ((satEngine cfg facts sf enc).view st') outs →
      Encodes cfg facts sf enc ((satEngine cfg facts sf enc).view st) (commandWait i)
        ((satEngine cfg facts sf enc).writing st) outs ((satEngine cfg facts sf enc).writing st') :=
  fun _ _ _ _ outs _ h hn => (satEngine_step_spec (Engine.take_some.mpr h)).2 outs hn

theorem satEngine_accepts (cfg : Config) (facts : ApplicationFacts) (sf : SendFacts)
    {ε : Type} (enc : Http1Spec.Interface.Encoder ε) :
    ∀ st i o t, Reachable cfg facts ((satEngine cfg facts sf enc).view st) →
      Transition cfg facts ((satEngine cfg facts sf enc).view st) i o t →
      QueueFits cfg t →
      (∀ outs, NewWrites ((satEngine cfg facts sf enc).view st) t outs →
        ∃ w, Encodes cfg facts sf enc ((satEngine cfg facts sf enc).view st) (commandWait i)
          ((satEngine cfg facts sf enc).writing st) outs w) →
      ((satEngine cfg facts sf enc).step st i).isAccepted = true := by
  intro st i o t _ ht hf he
  obtain ⟨w', hw⟩ := stepOk_of_encodes (st := st) ht he
  simpa only [Engine.take_isSome] using satEngine_isSome hw hf

/-! ## Writes that only close -/

/-- A transport output that ends the connection's writing. -/
def Closing : TransportOut → Prop
  | .halfClose | .close => True
  | _ => False

/-- `t`'s FIFO keeps part of `s`'s, in order, and adds only closing outputs. -/
def CloseWrites (s t : State) : Prop :=
  ∃ k a, t.transport = k ++ a ∧ k.Sublist s.transport ∧ ∀ x ∈ a, Closing x

theorem CloseWrites.of_eq {s t : State} (h : t.transport = s.transport) : CloseWrites s t :=
  ⟨s.transport, [], by simp [h], List.Sublist.refl _, by simp⟩

theorem CloseWrites.refl (s : State) : CloseWrites s s := CloseWrites.of_eq rfl

theorem CloseWrites.trans {a b c : State} (h1 : CloseWrites a b) (h2 : CloseWrites b c) :
    CloseWrites a c := by
  obtain ⟨k1, a1, e1, s1, c1⟩ := h1
  obtain ⟨k2, a2, e2, s2, c2⟩ := h2
  rw [e1] at s2
  obtain ⟨l1, l2, rfl, hl1, hl2⟩ := List.sublist_append_iff.mp s2
  refine ⟨l1, l2 ++ a2, by rw [e2, List.append_assoc], hl1.trans s1, ?_⟩
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact c1 x (hl2.subset hx)
  · exact c2 x hx

theorem CloseWrites.append {s t : State} (ws : List TransportOut) (hw : ∀ x ∈ ws, Closing x)
    (h : t.transport = s.transport ++ ws) : CloseWrites s t :=
  ⟨s.transport, ws, h, List.Sublist.refl _, hw⟩

/-- The new writes of a closing step only close. -/
theorem closing_of_newWrites {s t : State} {outs : List TransportOut}
    (hn : NewWrites s t outs) (hc : CloseWrites s t) : ∀ x ∈ outs, Closing x := by
  obtain ⟨kept, e, hs, hmax⟩ := hn
  obtain ⟨k, a, e', hk, ha⟩ := hc
  have hle := hmax k a e' hk
  have : outs = a.drop (kept.length - k.length) := by
    have h1 : outs = t.transport.drop kept.length := by rw [e]; simp
    have h2 : a = t.transport.drop k.length := by rw [e']; simp
    rw [h1, h2, List.drop_drop]
    congr 1
    omega
  intro x hx
  rw [this] at hx
  exact ha x (List.mem_of_mem_drop hx)

/-- Closing outputs encode from any encoder state. -/
theorem encodes_closing {cfg : Config} {facts : ApplicationFacts} {sf : SendFacts}
    {ε : Type} {enc : Http1Spec.Interface.Encoder ε} {s : State} {wait : Bool} :
    ∀ (outs : List TransportOut) (w : Option ε), (∀ x ∈ outs, Closing x) →
      ∃ w', Encodes cfg facts sf enc s wait w outs w'
  | [], w, _ => ⟨w, .nil w⟩
  | x :: outs, w, h => by
    obtain ⟨w', hw⟩ := encodes_closing outs none (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx := h x List.mem_cons_self
    cases x with
    | halfClose => exact ⟨w', .halfClose hw⟩
    | close => exact ⟨w', .close hw⟩
    | _ => exact absurd hx (by simp [Closing])

/-- A transition that only adds closing writes gives an engine step. -/
theorem stepOk_of_closeWrites {cfg : Config} {facts : ApplicationFacts} {sf : SendFacts}
    {ε : Type} {enc : Http1Spec.Interface.Encoder ε} {st : State × Option ε} {i : Input}
    {o : Observation} {t : State} (ht : Transition cfg facts st.1 i o t)
    (hc : CloseWrites st.1 t) : ∃ w', StepOk cfg facts sf enc st i o t w' :=
  stepOk_of_encodes ht fun outs hn => encodes_closing outs st.2 (closing_of_newWrites hn hc)

end HttpSpec.Interface
