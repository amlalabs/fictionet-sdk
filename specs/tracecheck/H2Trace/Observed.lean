import H2Trace.Run

/-!
# What deployed HTTP/2 clients do beyond RFC 9113

`ClientConforms` is the RFC relation: every observation is a `Conn.Step` of
the engine spec's endpoint. Some deployed clients break one of its send rules
in a way receivers already tolerate. Each such departure is a named
`Relaxation`, recorded with its implementation, version, RFC sentence and
captures in `OBSERVED.md` next to this file. `ObservedConforms allowed` is the
RFC relation with exactly the send rules of the relaxations in `allowed`
weakened, and nothing else. With no relaxations it is the RFC relation
(`observedConforms_nil`).

The engine spec (`Http2EngineSpec/Framing.lean`, `stateAllowsSend` and
`sendViolations`) and the engine never import this file: our endpoint is held
to the RFC.
-/

namespace H2Trace
open Http2

/-- A named departure from RFC 9113 seen in a deployed implementation. -/
inductive Relaxation where
  /-- RFC 9113 §5.1, closed state: "An endpoint MUST NOT send frames other
  than PRIORITY on a closed stream." curl 8.22.0 with nghttp2 1.70.0 sends
  RST_STREAM on a stream that is already closed (`OBSERVED.md`). Receivers
  must ignore it, which is why servers do not notice. -/
  | resetAfterClose
deriving DecidableEq, Repr

/-- `f` is RST_STREAM on a stream that is closed in state `c`. -/
def resetOnClosed (c : Conn) (f : Frame) : Bool :=
  match f with
  | .rstStream s _ =>
    match c.streamState s with
    | .closed .. => true
    | _ => false
  | _ => false

/-- The send rules a relaxation weakens: under `resetAfterClose`, an
RST_STREAM on a closed stream whose only broken rule is the §5.1 state table
(`SendRule.stateForbids`). Every other rule still holds for it. -/
def RelaxedSend (allowed : List Relaxation) (c : Conn) (f : Frame) : Prop :=
  Relaxation.resetAfterClose ∈ allowed ∧ resetOnClosed c f = true ∧
    sendViolations c f ≠ [] ∧ ∀ v ∈ sendViolations c f, v = SendRule.stateForbids

instance (allowed : List Relaxation) (c : Conn) (f : Frame) :
    Decidable (RelaxedSend allowed c f) := by
  unfold RelaxedSend
  infer_instance

/-- One step: a step of the spec's endpoint, or a frame sent under a
relaxation, with HPACK validity still required and the same successor state
the spec gives a sent frame. -/
def ObservedStep (allowed : List Relaxation) (env : Env) (c : Conn) (e : Event) (c' : Conn) :
    Prop :=
  Conn.Step rfcHpackDecoder env c e c' ∨
    ∃ f, e = .send f ∧ c' = c.afterSend f ∧ RelaxedSend allowed c f ∧ SendCompressionValid c f

/-- `Conforms` with `ObservedStep` for `Conn.Step`. -/
def ObservedConformsFrom (allowed : List Relaxation) : Conn → List Obs → Prop
  | _, [] => True
  | c, o :: rest => ∃ e c' env, eventOf c o = some e ∧
      ObservedStep allowed env c e c' ∧ ObservedConformsFrom allowed c' rest

/-- A whole connection from the client's side, with the relaxations `allowed`. -/
def ObservedConforms (allowed : List Relaxation) (obs : List Obs) : Prop :=
  ObservedConformsFrom allowed (Conn.init .client) obs

theorem observedStep_nil (env : Env) (c : Conn) (e : Event) (c' : Conn) :
    ObservedStep [] env c e c' ↔ Conn.Step rfcHpackDecoder env c e c' := by
  unfold ObservedStep RelaxedSend
  simp

theorem observedConformsFrom_nil (c : Conn) (obs : List Obs) :
    ObservedConformsFrom [] c obs ↔ Conforms c obs := by
  induction obs generalizing c with
  | nil => simp [ObservedConformsFrom, Conforms]
  | cons o rest ih => simp only [ObservedConformsFrom, Conforms, observedStep_nil, ih]

/-- With no relaxations the Observed relation is the RFC relation. -/
theorem observedConforms_nil (obs : List Obs) : ObservedConforms [] obs ↔ ClientConforms obs :=
  observedConformsFrom_nil _ obs

/-- Every step the RFC relation takes is an Observed step, under any list. -/
theorem ObservedConformsFrom.of_conforms (allowed : List Relaxation) (c : Conn) (obs : List Obs)
    (h : Conforms c obs) : ObservedConformsFrom allowed c obs := by
  induction obs generalizing c with
  | nil => simp [ObservedConformsFrom]
  | cons o rest ih =>
    simp only [Conforms] at h
    obtain ⟨e, c', env, he, hs, hr⟩ := h
    simp only [ObservedConformsFrom]
    exact ⟨e, c', env, he, .inl hs, ih c' hr⟩

/-- `check` with the relaxed send rule. -/
def checkObserved (allowed : List Relaxation) : Conn → List Obs → Bool
  | _, [] => true
  | c, .sent bs :: rest =>
    match frameOf bs with
    | some f =>
      decide (encode f = bs) &&
        (decide (sendViolations c f = []) || decide (RelaxedSend allowed c f)) &&
        compressionOk c f (laterFragments f.streamId rest) &&
        checkObserved allowed (c.afterSend f) rest
    | none => false
  | c, .received bs :: rest =>
    match parseHeader bs, frameOf bs with
    | some (h, p), some f =>
      let r := acceptance c h f
      recvOk c bs h p r &&
        checkObserved allowed
          (((c.observeSettings fastHpackDecoder env₀ h p r).afterRecv h p r).sendAll []) rest
    | _, _ => false

/-- Soundness: if `checkObserved` accepts, the observations are an Observed
run with the relaxations `allowed`. The received steps are `check_sound`'s. -/
theorem checkObserved_sound (allowed : List Relaxation) :
    ∀ (c : Conn) (obs : List Obs), checkObserved allowed c obs = true →
      ObservedConformsFrom allowed c obs
  | _, [], _ => trivial
  | c, .sent bs :: rest, h => by
    unfold checkObserved at h
    split at h
    · rename_i f hf
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨he, hv⟩, hc⟩, hrest⟩ := h
      refine ⟨.send f, c.afterSend f, env₀, ?_, ?_, checkObserved_sound allowed _ rest hrest⟩
      · simp [eventOf, hf, he]
      · rcases hv with hv | hv
        · exact .inl (Conn.Step.send ⟨hv, compressionOk_sound hc⟩)
        · exact .inr ⟨f, rfl, rfl, hv, compressionOk_sound hc⟩
    · simp at h
  | c, .received bs :: rest, h => by
    unfold checkObserved at h
    split at h
    · rename_i hd p f hph hf
      simp only [Bool.and_eq_true, fastHpackDecoder_eq] at h
      obtain ⟨hr, hrest⟩ := h
      refine ⟨.recv bs (acceptance c hd f) [], _, env₀, ?_, .inl ?_,
        checkObserved_sound allowed _ rest hrest⟩
      · simp [eventOf, hph, hf]
      · unfold recvOk at hr
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.any_eq_true]
          at hr
        obtain ⟨⟨⟨⟨hcl, hmg⟩, hparse⟩, hlen⟩, view, hview, hallow⟩ := hr
        have hk : acceptance c hd f = .discard ∨ acceptance c hd f = .accept f := by
          unfold acceptance; split <;> simp
        have hra : ReceiveAllowed rfcHpackDecoder env₀ c hd p (acceptance c hd f) := by
          refine ⟨rfl, ?_⟩
          rcases hk with hk | hk <;> rw [hk] at hallow ⊢ <;>
            exact ⟨view, hview, allowedAt_sound hallow⟩
        have hrf : ResponseFrames (c.responseBase hd p (acceptance c hd f))
            (receiveViolations rfcHpackDecoder env₀ c hd p) (acceptance c hd f) [] := by
          rcases hk with hk | hk <;> rw [hk] <;> rfl
        exact Conn.Step.recv hcl hmg hparse hlen hra hrf
    · simp at h

end H2Trace
