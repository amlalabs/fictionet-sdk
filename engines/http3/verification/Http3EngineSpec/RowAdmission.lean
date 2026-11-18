import Http3EngineSpec

/-!
Stream row admission and retirement accounting. Peer rows spend provider
credit. Trusted local rows spend an API budget with three critical slots
reserved before their open callbacks. These are admission lemmas; the full
run invariant must also show that updates of existing rows preserve accounting.
-/

namespace Http3Engine

theorem putStream_count_le (s : Connection) (id : Nat) (row : Stream) (p : Nat → Bool) :
    (putStream s id row).streamIds.countP p ≤ s.streamIds.countP p + 1 := by
  by_cases member : id ∈ s.streamIds
  · simp [putStream, member]
  · simp only [putStream, member, ite_false, List.countP_append, List.countP_cons, List.countP_nil]
    split <;> omega

theorem putStream_existing_ids (s : Connection) (id : Nat) (row : Stream)
    (member : id ∈ s.streamIds) : (putStream s id row).streamIds = s.streamIds := by
  simp [putStream, member]

private theorem abandon_ids (c : Config) (s : Connection) (id : Nat)
    (member : id ∈ s.streamIds) : (abandon c s id).streamIds = s.streamIds := by
  unfold abandon
  split
  · rfl
  · rename_i row found
    split
    · rfl
    · exact putStream_existing_ids s id { row with decodingAbandoned := true } member

theorem cancelStream_existing_ids (c : Config) (s : Connection) (id : Nat) (error : Error)
    (retry : Bool) (member : id ∈ s.streamIds) :
    (cancelStream c s id error retry).streamIds = s.streamIds := by
  classical
  unfold cancelStream
  split
  · rfl
  · rename_i row found
    have inserted (r : Stream) : id ∈ (putStream s id r).streamIds := by
      rw [putStream_existing_ids _ _ _ member]
      exact member
    have same (r : Stream) : (abandon c (putStream s id r) id).streamIds = s.streamIds := by
      rw [abandon_ids _ _ _ (inserted r), putStream_existing_ids _ _ _ member]
    change (match row.kind with
      | .push push => match (abandon c (putStream s id _) id).pushes push with
        | none => abandon c (putStream s id _) id
        | some p => putPush (abandon c (putStream s id _) id) push { p with cancelled := true }
      | _ => abandon c (putStream s id _) id).streamIds = _
    split
    · split <;> exact same _
    all_goals exact same _

/-- The callback can add at most the one row for which the provider reserved
credit, even when GOAWAY immediately cancels that newly opened request. -/
theorem peerOpen_credited_count (c : Config) (s : Connection) (id : Nat)
    (credit : PeerOpenCredit c s id) :
    peerRowCount c (peerOpen c s id) (decide (id % 4 < 2)) ≤
      if id % 4 < 2 then c.maxBidirectional else c.maxUnidirectional := by
  classical
  let p := fun sid => !localStreamId c sid && (decide (sid % 4 < 2) == decide (id % 4 < 2))
  have grow (r : Stream) : (putStream s id r).streamIds.countP p ≤ s.streamIds.countP p + 1 :=
    putStream_count_le s id r p
  have admitted : s.streamIds.countP p + 1 ≤
      if id % 4 < 2 then c.maxBidirectional else c.maxUnidirectional := credit
  unfold peerOpen
  generalize (if c.role = .client then 0 else 1) = owner
  split
  · exact Nat.le_of_lt credit
  · split
    · exact Nat.le_of_lt credit
    · split
      · split
        · unfold peerRowCount
          rw [cancelStream_existing_ids]
          · exact (grow _).trans admitted
          · by_cases member : id ∈ s.streamIds <;> simp [putStream, member]
        · exact (grow _).trans admitted
      · exact (grow _).trans admitted

private theorem count_filter_le (ids : List Nat) (p q : Nat → Bool) :
    (ids.filter q).countP p ≤ ids.countP p := by
  induction ids with
  | nil => simp
  | cons id rest ih =>
    cases hp : p id <;> cases hq : q id <;> simp [hp, hq] <;> omega

/-- Closing alone does not release a peer slot. Only row retirement removes
the identity from the credit accounting. -/
theorem retireStream_peer_count (c : Config) (s : Connection) (id : Nat) (bidi : Bool) :
    peerRowCount c (retireStream s id) bidi ≤ peerRowCount c s bidi :=
  Admission.countP_eraseKey_le _ _ _ _

theorem retireStream_local_slots (c : Config) (s : Connection) (id : Nat) :
    localRowSlots c (retireStream s id) ≤ localRowSlots c s := by
  unfold localRowSlots retireStream
  exact Nat.add_le_add_right (Admission.countP_eraseKey_le _ _ _ _) _

theorem initial_local_slots (c : Config) (n : Negotiated) :
    localRowSlots c (initial c n) = 3 := by
  simp [localRowSlots, initial]

/-- A critical callback consumes its reserved slot; it cannot increase the
number of local slots charged to the connection. -/
theorem startup_local_slots (c : Config) (s : Connection) (kind : Critical) (id : Nat)
    (needed : missingCritical s kind = true) :
    localRowSlots c (startup c s kind id) ≤ localRowSlots c s := by
  cases kind <;> by_cases member : id ∈ s.streamIds <;>
    simp_all [localRowSlots, startup, emit, putStream, missingCritical, List.countP_cons] <;>
    split_ifs <;> omega

theorem putStream_local_slots_le (c : Config) (s : Connection) (id : Nat) (row : Stream) :
    localRowSlots c (putStream s id row) ≤ localRowSlots c s + 1 := by
  have count := putStream_count_le s id row (localStreamId c)
  unfold localRowSlots
  change (putStream s id row).streamIds.countP (localStreamId c) +
    [s.localControl, s.localEncoder, s.localDecoder].countP Option.isNone ≤ _
  omega

private theorem afterSendSection_slots (c : Config) (s : Connection) (id : Nat) (sec : Section) :
    localRowSlots c (afterSendSection c s id sec) = localRowSlots c s := by
  unfold afterSendSection
  split
  · rfl
  · split <;> rfl

/-- Local request admission checks its row budget independently of peer
field-section limits and output queue admission. -/
theorem sendRequest_local_slots {c : Config} {s : Connection} (id : Nat) (target : Target)
    (fields : List FieldLine) (sec : Section) (room : LocalRowRoom c s) :
    localRowSlots c (sendRequest c s id target fields sec) ≤ c.maximumLocalStreams + 3 := by
  have count := putStream_local_slots_le c { s with availableBidi := none } id
    { kind := .request, isLocal := true, sending := { phase := .body },
      sender := (requestSender c target fields).2, requestFields := fields, requestTarget := some target }
  have same : localRowSlots c (sendRequest c s id target fields sec) =
      localRowSlots c (putStream { s with availableBidi := none } id
        { kind := .request, isLocal := true, sending := { phase := .body },
          sender := (requestSender c target fields).2, requestFields := fields, requestTarget := some target }) := by
    change localRowSlots c (afterSendSection c _ id sec) = _
    exact afterSendSection_slots _ _ _ _
  rw [same]
  change _ ≤ localRowSlots c s + 1 at count
  unfold LocalRowRoom at room
  omega

theorem openPush_local_slots {c : Config} {s : Connection} (id push : Nat)
    (room : LocalRowRoom c s) :
    localRowSlots c (openPush s id push) ≤ c.maximumLocalStreams + 3 := by
  let p := (s.pushes push).getD {}
  let next := { putPush s push { p with stream := some id } with availableUni := none }
  have count := putStream_local_slots_le c next id
    { kind := .push push, isLocal := true, receivingOpen := false, requestFields := p.fields.getD [] }
  change localRowSlots c (openPush s id push) ≤ localRowSlots c s + 1 at count
  unfold LocalRowRoom at room
  omega

theorem openUnknown_local_slots {c : Config} {s : Connection} (id kind : Nat) (bytes : Bytes)
    (error : Option Error) (room : LocalRowRoom c s) :
    localRowSlots c (openUnknown s id kind bytes error) ≤ c.maximumLocalStreams + 3 := by
  have count := putStream_local_slots_le c { s with availableUni := none } id
    { kind := .ignored, isLocal := true, receivingOpen := false, sendingOpen := false }
  change localRowSlots c (openUnknown s id kind bytes error) ≤ localRowSlots c s + 1 at count
  unfold LocalRowRoom at room
  omega

theorem step_peerOpen_credit {c : Config} {s next : Connection} {id : Nat}
    (step : Step c s (.peerOpen id) next) : PeerOpenCredit c s id := by
  rcases step with ⟨_, _, _, _, result, _, _⟩ | ⟨_, _, drain, _⟩
  · cases result with
    | core _ core => cases core; assumption
    | escalate _ _ _ core => cases core; assumption
    | errorResponse _ _ _ _ _ _ _ core => cases core; assumption
    | finalInsteadOfContinue _ _ _ _ _ _ _ core => cases core; assumption
    | otherOversizedStatus _ _ _ _ _ _ _ core => cases core; assumption
    | cancelAfterReset _ _ _ input => cases input
  · cases drain

theorem step_request_room {c : Config} {s next : Connection} {id : Nat} {target : Target}
    {fields : List FieldLine} {sec : Section} {overrideLimit : Bool}
    (step : Step c s (.request id target fields sec overrideLimit) next) : LocalRowRoom c s := by
  rcases step with ⟨_, _, _, _, result, _, _⟩ | ⟨_, _, drain, _⟩
  · cases result with
    | core _ core => cases core; assumption
    | escalate _ _ _ core => cases core; assumption
    | errorResponse _ _ _ _ _ _ _ core => cases core; assumption
    | finalInsteadOfContinue _ _ _ _ _ _ _ core => cases core; assumption
    | otherOversizedStatus _ _ _ _ _ _ _ core => cases core; assumption
    | cancelAfterReset _ _ _ input => cases input
  · cases drain

namespace Interface

theorem Obligations.request_busy {σ : Type} {trust : SetupTrust} {impl : Engine σ}
    (ob : Obligations trust impl) {c : Config} {st : σ} (valid : ConfigValid c)
    (reachable : impl.Reachable trust c st) {id : Nat} {target : Target}
    {fields : List FieldLine} {sec : Section} {overrideLimit : Bool}
    (full : ¬ LocalRowRoom c (impl.view st)) :
    impl.step st (.request id target fields sec overrideLimit) = none := by
  cases taken : impl.step st (.request id target fields sec overrideLimit) with
  | none => rfl
  | some next => exact False.elim (full (step_request_room (ob.stepSound c _ _ _ valid reachable taken)))

end Interface

#print axioms startup_local_slots
#print axioms peerOpen_credited_count
#print axioms sendRequest_local_slots
#print axioms openPush_local_slots
#print axioms openUnknown_local_slots
#print axioms step_peerOpen_credit
#print axioms Interface.Obligations.request_busy

end Http3Engine
