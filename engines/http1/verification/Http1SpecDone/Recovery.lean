import Http1EngineSpec

/-! RFC 9112 9.3.1-9.3.2: recovery history is trusted construction input.
Retry removes entries; a peer cannot enlarge this retained history. -/

namespace HttpSpec.SpecDone

set_option autoImplicit false

/-- An owner's recovery record with some unanswered exchanges retired and
the connection facts preserved. -/
def RecoveryShrinks (old new : Option Recovery) : Prop :=
  match old, new with
  | none, none => True
  | some a, some b => b.unanswered.Sublist a.unanswered ∧
      b.wasPipelined = a.wasPipelined ∧ b.failedPipeline = a.failedPipeline ∧
      b.explicitlyClosed = a.explicitlyClosed
  | _, _ => False

/-- Keeping a record does not grow it. -/
theorem recovery_refl (r : Option Recovery) : RecoveryShrinks r r := by
  cases r <;> simp [RecoveryShrinks]

/-- Successive retirements preserve the relation to the construction record. -/
theorem recovery_trans {a b c : Option Recovery}
    (hab : RecoveryShrinks a b) (hbc : RecoveryShrinks b c) : RecoveryShrinks a c := by
  cases a with
  | none =>
    cases b with
    | none => cases c <;> exact hbc
    | some _ => cases hab
  | some a =>
    cases b with
    | none => cases hab
    | some b =>
      cases c with
      | none => cases hbc
      | some c =>
        exact ⟨hbc.1.trans hab.1, hbc.2.1.trans hab.2.1,
          hbc.2.2.1.trans hab.2.2.1, hbc.2.2.2.trans hab.2.2.2⟩

private theorem source_active (s : State) : (active s).sourceRecovery = s.sourceRecovery := rfl
private theorem source_emit (s : State) (a : List TransportOut) (b : List UserOut) :
    (emit s a b).sourceRecovery = s.sourceRecovery := rfl
private theorem source_update (s : State) (n : Nat) (f : Exchange → Exchange) :
    (update s n f).sourceRecovery = s.sourceRecovery := rfl
private theorem source_cancel (s : State) : (cancelRequests s).sourceRecovery = s.sourceRecovery := rfl

attribute [local simp] source_active source_emit source_update source_cancel

private theorem source_close (s : State) : (close s).sourceRecovery = s.sourceRecovery := by
  unfold close
  dsimp only
  split <;> rfl

private theorem source_halfClose (s : State) : (halfClose s).sourceRecovery = s.sourceRecovery := rfl

attribute [local simp] source_close source_halfClose

private theorem source_finishClosure (s : State) :
    (finishClosure s).sourceRecovery = s.sourceRecovery := by
  unfold finishClosure
  split
  · exact source_close s
  · rfl

private theorem source_receiveRequest (s : State) (r : Request) (k : BodyKind) (p : Bool) :
    (receiveRequest s r k p).sourceRecovery = s.sourceRecovery := rfl

private theorem source_handOver (s : State) (h : Handoff) :
    (handOver s h).sourceRecovery = s.sourceRecovery := rfl

attribute [local simp] source_finishClosure source_receiveRequest source_handOver

private theorem source_acceptUpgrade (s : State) (h : Handoff) :
    (acceptUpgrade s h).sourceRecovery = s.sourceRecovery := by
  unfold acceptUpgrade
  dsimp only
  split <;> rfl

private theorem source_resume (s : State) (e : Exchange) :
    (resumeAfterConnect s e).sourceRecovery = s.sourceRecovery := by
  unfold resumeAfterConnect
  split <;> rfl

private theorem source_startResponse (s : State) (e : Exchange) (rest : List Exchange)
    (r : Response) (k : BodyKind) :
    (startResponse s e rest r k).sourceRecovery = s.sourceRecovery := by
  simp only [startResponse, apply_ite, source_finishClosure, source_halfClose,
    source_emit, source_active, ite_self]

private theorem source_finishReceive (s : State) (rd : Receiving) (tr : List Field) :
    (finishReceive s rd tr).sourceRecovery = s.sourceRecovery := by
  unfold finishReceive
  dsimp only
  split
  · rw [source_close]
    rfl
  · rfl

private theorem source_failBody (s : State) (rd : Receiving) (x : Error) (st : Nat) :
    (failBody s rd x st).sourceRecovery = s.sourceRecovery := by
  simp only [failBody, apply_ite, source_close, source_emit, source_update, ite_self]

private theorem source_stopBody (s : State) :
    (stopBody s).sourceRecovery = s.sourceRecovery := by
  unfold stopBody
  dsimp only
  split <;> rfl

private theorem source_abandon (s : State) :
    (abandonResponse s).sourceRecovery = s.sourceRecovery := by
  unfold abandonResponse
  split
  · split
    · split <;> rfl
    · rfl
  · rfl

attribute [local simp] source_acceptUpgrade source_resume source_startResponse
  source_finishReceive source_failBody source_stopBody source_abandon

private theorem source_receiveResponse (cfg : Config) (s : State) (e : Exchange)
    (rest : List Exchange) (r : Response) (k : BodyKind) (p : Bool) :
    (receiveResponse cfg s e rest r k p).sourceRecovery = s.sourceRecovery := by
  unfold receiveResponse
  dsimp only
  split <;> simp only [source_finishReceive, source_emit]
  all_goals simp only [apply_ite, source_stopBody, source_active, ite_self]

private theorem source_receiveInterim (cfg : Config) (s : State) (e : Exchange)
    (r : Response) (display : Bool) :
    (receiveInterim cfg s e r display).sourceRecovery = s.sourceRecovery := by
  unfold receiveInterim
  dsimp only
  split
  · split
    · split <;> rfl
    · rfl
  · rfl

private theorem source_beginRequest (cfg : Config) (s : State) (r : Request) (k : BodyKind)
    (wait automatic : Bool) :
    (beginRequest cfg s r k wait automatic).sourceRecovery = s.sourceRecovery := rfl

private theorem source_finishSending (s : State) (w : Sending) (tr : List Field) :
    (finishSending s w tr).sourceRecovery = s.sourceRecovery := by
  unfold finishSending
  dsimp only
  split
  · simp only [source_finishClosure, source_halfClose, source_emit, source_active,
      apply_ite, source_update, ite_self]
  · split <;> simp only [source_handOver, source_emit, source_active,
      apply_ite, source_update, ite_self]

attribute [local simp] source_receiveResponse source_receiveInterim source_beginRequest
  source_finishSending

private theorem source_sendContent (s : State) (w : Sending) (d : Bytes) :
    (sendContent s w d).sourceRecovery = s.sourceRecovery := by
  unfold sendContent
  dsimp only
  split
  · split <;> simp only [source_finishSending, source_emit, source_active]
  · rfl

private theorem source_tick (s : State) (elapsed : Nat) :
    (tick s elapsed).sourceRecovery = s.sourceRecovery := by
  unfold tick
  dsimp only
  split
  · split
    · split <;> rfl
    · rfl
  · rfl

private theorem source_continue (s : State) (e : Exchange) :
    (sendContinue s e).sourceRecovery = s.sourceRecovery := rfl

attribute [local simp] source_sendContent source_tick source_continue

/-- Every HTTP transition either preserves the owner's record or retires
exchanges from it. This covers application, peer and driver steps. -/
theorem transition_recovery {cfg : Config} {facts : ApplicationFacts}
    {s t : State} {i : Input} {o : Observation} (h : Transition cfg facts s i o t) :
    RecoveryShrinks s.sourceRecovery t.sourceRecovery := by
  cases h with
  | drainTransport => exact recovery_refl _
  | drainUser => exact recovery_refl _
  | move _ _ _ hm =>
    cases hm <;> try dsimp only
    all_goals try simp only [source_active, source_emit, source_update, source_close,
        source_halfClose, source_finishClosure, source_receiveRequest, source_handOver,
        source_acceptUpgrade, source_resume, source_startResponse, source_finishReceive,
        source_failBody, source_abandon, source_receiveResponse,
        source_receiveInterim, source_beginRequest, source_finishSending, source_sendContent,
        source_tick, source_continue, apply_ite, ite_self]
    all_goals first
      | exact recovery_refl _
      | simp_all only [RecoveryShrinks, List.filter_sublist, and_self]

/-- Along every admitted run from construction, the stored recovery is a
retirement of the owner's original record. No input sequence can grow it. -/
theorem sourceRecovery_shrinks {cfg : Config} {facts : ApplicationFacts}
    {server : Bool} {recovery : Option Recovery} {xs : List (Input × Observation)} {s : State}
    (h : AdmittedRun cfg facts (initial server recovery) xs s) :
    RecoveryShrinks recovery s.sourceRecovery := by
  have step {a b : State} {ys : List (Input × Observation)}
      (hr : AdmittedRun cfg facts a ys b) : RecoveryShrinks a.sourceRecovery b.sourceRecovery := by
    induction hr with
    | nil => exact recovery_refl _
    | cons ht _ ih => exact recovery_trans (transition_recovery ht.1) ih
  exact step h

#print axioms sourceRecovery_shrinks

end HttpSpec.SpecDone
