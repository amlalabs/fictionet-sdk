import Http3EngineSpec.RowBudget

set_option autoImplicit false

/-!
Every reachable state keeps its stream rows within configuration
(RFC 9000 section 4.6; RFC 9114 section 6): at most `rowLimit c` rows.
Only the admitting transitions add a row, each charged to its own budget:
a peer open to the provider's credit for its direction, a trusted local open
to the local API budget, a critical stream to its reserved slot.
-/

namespace Http3Engine.RowCount

variable {c : Config}

/-- At most one new row, at `fresh`. -/
def Inserts (b t : Connection) (fresh : Nat) : Prop :=
  ∀ x, t.streams x ≠ none → b.streams x ≠ none ∨ x = fresh

theorem Inserts.then {s t u : Connection} {fresh : Nat} (first : Inserts s t fresh)
    (second : Rows t u) : Inserts s u fresh :=
  fun x present => first x (second.1 x present)

theorem Inserts.putStream {s t : Connection} (rows : Rows s t) (id : Nat) (row : Stream) :
    Inserts s (Http3Engine.putStream t id row) id := by
  intro x present
  rcases putStream_insert id row x present with old | same
  · exact Or.inl (rows.1 x old)
  · exact Or.inr same

/-- A new local row leaves both peer counts where they were. -/
theorem Inserts.peer_local {s t : Connection} {fresh : Nat} (before : EncodingState s)
    (after : EncodingState t) (rows : Inserts s t fresh) (budget : RowBudget c s)
    (local' : localStreamId c fresh = true) : peerRowCount c t true ≤ c.maxBidirectional ∧
      peerRowCount c t false ≤ c.maxUnidirectional := by
  have bidi := countP_insert before after fresh rows
    (fun id => !localStreamId c id && (decide (id % 4 < 2) == true))
  have uni := countP_insert before after fresh rows
    (fun id => !localStreamId c id && (decide (id % 4 < 2) == false))
  simp only [local', Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false,
    Nat.add_zero] at bidi uni
  exact ⟨bidi.trans budget.1, uni.trans budget.2.1⟩

theorem flushFeedback_slots (t : Connection) :
    localRowSlots c (Http3Engine.flushFeedback t) = localRowSlots c t := by
  unfold Http3Engine.flushFeedback
  split
  · rfl
  · split
    · dsimp only
      split <;> rfl
    · rfl

theorem peerOpen_rows (s : Connection) (id : Nat) :
    Inserts s (Http3Engine.peerOpen c s id) id ∧
      (Http3Engine.peerOpen c s id).localControl = s.localControl ∧
      (Http3Engine.peerOpen c s id).localEncoder = s.localEncoder ∧
      (Http3Engine.peerOpen c s id).localDecoder = s.localDecoder := by
  classical
  have cancelled : ∀ r : Stream,
      Inserts s (Http3Engine.cancelStream c (Http3Engine.putStream s id r) id .requestRejected true) id :=
    fun r => (Inserts.putStream (Rows.refl s) id r).then ((Rows.refl _).cancelStream id .requestRejected true)
  have plain : ∀ r : Stream, Inserts s (Http3Engine.putStream s id r) id :=
    fun r => Inserts.putStream (Rows.refl s) id r
  have same : ∀ r : Stream, ∀ t : Connection, t = Http3Engine.cancelStream c (Http3Engine.putStream s id r) id .requestRejected true →
      t.localControl = s.localControl ∧ t.localEncoder = s.localEncoder ∧ t.localDecoder = s.localDecoder := by
    intro r t equal
    subst equal
    unfold Http3Engine.cancelStream
    split
    · exact ⟨rfl, rfl, rfl⟩
    · dsimp only
      have abandoned : ∀ (u : Connection) (row : Stream), (Http3Engine.abandon c (Http3Engine.putStream u id row) id).localControl = u.localControl ∧
          (Http3Engine.abandon c (Http3Engine.putStream u id row) id).localEncoder = u.localEncoder ∧
          (Http3Engine.abandon c (Http3Engine.putStream u id row) id).localDecoder = u.localDecoder := by
        intro u row
        unfold Http3Engine.abandon
        split
        · exact ⟨rfl, rfl, rfl⟩
        · split <;> exact ⟨rfl, rfl, rfl⟩
      split
      · split
        · exact abandoned _ _
        · exact abandoned _ _
      · exact abandoned _ _
  unfold Http3Engine.peerOpen
  generalize (if c.role = .client then 0 else 1) = initiator
  split
  · exact ⟨fun x h => Or.inl h, rfl, rfl, rfl⟩
  · split
    · exact ⟨fun x h => Or.inl h, rfl, rfl, rfl⟩
    · split
      · split
        · exact ⟨cancelled _, same _ _ rfl⟩
        · exact ⟨plain _, rfl, rfl, rfl⟩
      · exact ⟨plain _, rfl, rfl, rfl⟩

theorem startup_inserts (s : Connection) (kind : Critical) (id : Nat) :
    Inserts s (Http3Engine.flushFeedback (Http3Engine.startup c s kind id)) id := by
  have started : Inserts s (Http3Engine.startup c s kind id) id := by
    cases kind
    all_goals
      intro x present
      simp only [Http3Engine.startup, Http3Engine.emit, Http3Engine.putStream] at present
      split at present
      · exact Or.inr (by assumption)
      · exact Or.inl present
  exact started.then (Rows.refl _).flushFeedback

theorem RowBudget.initial (c : Config) (n : Negotiated) : RowBudget c (Http3Engine.initial c n) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [peerRowCount, Http3Engine.initial]
  · simp [peerRowCount, Http3Engine.initial]
  · rw [initial_local_slots]
    omega

theorem RowBudget.local_insert {s t : Connection} {fresh : Nat} (before : EncodingState s)
    (after : EncodingState t) (rows : Inserts s t fresh) (budget : RowBudget c s)
    (local' : localStreamId c fresh = true) (slots : localRowSlots c t ≤ c.maximumLocalStreams + 3) :
    RowBudget c t :=
  ⟨(rows.peer_local before after budget local').1, (rows.peer_local before after budget local').2, slots⟩

theorem RowBudget.core (configuration : ConfigValid c) {s n : Connection} {event : Event}
    (encoding : EncodingState s) (budget : RowBudget c s) (step : CoreStep c s event n) :
    RowBudget c n := by
  classical
  have after := encoding.core configuration step
  have keep : ∀ {t : Connection}, EncodingState t → Rows s t → RowBudget c t :=
    fun next rows => budget.transfer encoding next rows
  cases step with
  | startup => exact keep after (Rows.refl _).requestStartup.flushFeedback
  | openQpack kind _ => exact keep after ((Rows.refl _).requestCritical kind)
  | allocate direction _ => exact keep after ((Rows.refl _).allocate direction)
  | abandonAllocation direction id _ => exact keep after ((Rows.refl _).abandonAllocation direction id)
  | retireStream id _ =>
      exact ⟨(retireStream_peer_count c s id true).trans budget.1,
        (retireStream_peer_count c s id false).trans budget.2.1,
        (retireStream_local_slots c s id).trans budget.2.2⟩
  | retirePush push _ => exact keep after (Rows.refl s)
  | allocated request id _ _ _ _ _ _ => exact keep after ((Rows.refl _).allocationComplete request id)
  | allocationFailed request reason _ _ _ _ =>
      exact keep after ((Rows.refl _).allocationFailed request reason)
  | opened request kind id _ _ _ needed fresh =>
      have local' : localStreamId c id = true := by
        have shape := fresh.2.2.2
        unfold localStreamId
        split at shape <;> simp_all <;> omega
      have slots := startup_local_slots c s kind id needed
      rw [← flushFeedback_slots] at slots
      exact RowBudget.local_insert encoding after (startup_inserts s kind id) budget local'
        (slots.trans budget.2.2)
  | openFailed request reason _ _ _ => exact keep after ((Rows.refl _).startupFailed reason)
  | peerOpen id provider fresh credit =>
      obtain ⟨rows, control, encoder, decoder⟩ := peerOpen_rows (c := c) s id
      have notLocal : localStreamId c id = false := by
        have shape := provider.2
        unfold localStreamId
        split at shape <;> simp_all
      have counted := countP_insert encoding after id rows
      refine ⟨?_, ?_, ?_⟩
      · have grown := counted (fun x => !localStreamId c x && (decide (x % 4 < 2) == true))
        unfold PeerOpenCredit peerRowCount at credit
        unfold peerRowCount
        by_cases bidi : id % 4 < 2
        · simp only [notLocal, bidi, Bool.not_false, Bool.true_and, decide_true, beq_self_eq_true,
            ite_true] at grown credit
          omega
        · simp only [notLocal, bidi, Bool.not_false, Bool.true_and, decide_false] at grown credit
          simp at grown
          exact grown.trans budget.1
      · have grown := counted (fun x => !localStreamId c x && (decide (x % 4 < 2) == false))
        unfold PeerOpenCredit peerRowCount at credit
        unfold peerRowCount
        by_cases bidi : id % 4 < 2
        · simp only [notLocal, bidi, Bool.not_false, Bool.true_and, decide_true] at grown credit
          simp at grown
          exact grown.trans budget.2.1
        · simp only [notLocal, bidi, Bool.not_false, Bool.true_and, decide_false, beq_self_eq_true,
            ite_true, ite_false] at grown credit
          omega
      · have grown := counted (localStreamId c)
        simp only [notLocal, Bool.false_eq_true, ite_false, Nat.add_zero] at grown
        have missing := missing_le (b := s) (t := Http3Engine.peerOpen c s id)
          (fun h => control ▸ h) (fun h => encoder ▸ h) (fun h => decoder ▸ h)
        have slots := budget.2.2
        unfold localRowSlots at slots ⊢
        omega
  | «prefix» id kind stop _ _ => exact keep after ((Rows.refl _).peerPrefix id kind stop)
  | pushId id push _ _ => exact keep after ((Rows.refl _).peerPushId id push)
  | frame id raw limits row duplicates excess repair _ _ _ _ _ _ =>
      exact keep after ((Rows.refl _).receiveFrame id _ duplicates excess repair)
  | sectionPrefix id push pfx _ _ => exact keep after ((Rows.refl _).receiveSectionPrefix id push pfx)
  | sectionRequired id push encoded _ _ _ =>
      exact keep after ((Rows.refl _).receiveSectionRequired id push encoded)
  | sectionComplete id head limits bytes duplicates excess repair _ _ _ =>
      exact keep after ((Rows.refl _).receiveSectionComplete id _ duplicates excess repair)
  | sectionTooLarge id _ _ _ _ _ _ => exact keep after ((Rows.refl _).receiveSectionTooLarge id)
  | dataChunk id bytes _ _ _ => exact keep after ((Rows.refl _).receiveFrame id _ false false false)
  | encoder id instruction _ => exact keep after ((Rows.refl _).receiveEncoder id instruction)
  | decoder id instruction _ => exact keep after ((Rows.refl _).receiveDecoder id instruction)
  | malformed id fault _ escalate => exact keep after ((Rows.refl _).faultResult id fault escalate)
  | finish id _ => exact keep after ((Rows.refl _).receiveFinish id)
  | reset id error _ _ => exact keep after ((Rows.refl _).receiveReset id error)
  | stop id error _ _ => exact keep after ((Rows.refl _).receiveStop id error)
  | ignored => exact keep after ((Rows.refl _).receiveUnknown _)
  | resume id duplicates excess repair => exact keep after ((Rows.refl _).resume id duplicates excess repair)
  | request id target fields sec _ valid room =>
      have local' : localStreamId c id = true := by
        obtain ⟨client, _, _, _, _, shape, _⟩ := valid
        simp [localStreamId, client]
        omega
      have rows : Inserts s (Http3Engine.sendRequest c s id target fields sec) id := (Inserts.putStream (show Rows s { s with availableBidi := none } from Rows.refl s) id _).then
        (((Rows.refl _).afterSendSection id sec).emit _ _)
      exact RowBudget.local_insert encoding after rows budget local'
        (sendRequest_local_slots id target fields sec room)
  | headers _ _ _ _ _ allowed => exact keep after ((Rows.refl _).sendHeaders allowed)
  | data _ _ _ allowed => exact keep after ((Rows.refl _).sendData allowed)
  | finishSending _ _ _ allowed => exact keep after ((Rows.refl _).finishSending allowed)
  | promise parent push fields sec _ _ => exact keep after ((Rows.refl _).sendPromise parent push fields sec)
  | openPush id push valid room =>
      have local' : localStreamId c id = true := by
        obtain ⟨server, _, _, shape, _⟩ := valid
        simp [localStreamId, server]
        omega
      have rows : Inserts s (Http3Engine.openPush s id push) id := (Inserts.putStream (show Rows s { Http3Engine.putPush s push
          { (s.pushes push).getD {} with stream := some id } with availableUni := none } from Rows.refl s) id _).then
        ((Rows.refl _).emit _ _)
      exact RowBudget.local_insert encoding after rows budget local' (openPush_local_slots id push room)
  | increasePush push _ => exact keep after ((Rows.refl _).increasePush push)
  | cancelPush push _ => exact keep after ((Rows.refl _).cancelPush push)
  | cancelReceivedPush push _ => exact keep after ((Rows.refl _).rejectPush push)
  | cancelRequest id error _ => exact keep after ((Rows.refl _).cancelStream id error _)
  | stopReading _ _ allowed => exact keep after ((Rows.refl _).stopReading allowed)
  | goaway bound _ => exact keep after ((Rows.refl _).sendGoaway bound)
  | encode instruction _ table _ => exact keep after ((Rows.refl _).encodeInstruction instruction table)
  | feedbackOne _ _ allowed => exact keep after ((Rows.refl _).feedbackOne _ allowed)
  | unknownFrame => exact keep after ((Rows.refl _).emit _ _)
  | unknownStream id kind bytes error valid room =>
      have local' : localStreamId c id = true := by
        obtain ⟨_, _, _, shape, _⟩ := valid
        unfold localStreamId
        split at shape <;> simp_all <;> omega
      have rows : Inserts s (Http3Engine.openUnknown s id kind bytes error) id := (Inserts.putStream (show Rows s { s with availableUni := none } from Rows.refl s) id _).then
        ((Rows.refl _).emit _ _)
      exact RowBudget.local_insert encoding after rows budget local'
        (openUnknown_local_slots id kind bytes error room)
  | tick => exact keep after (Rows.refl s)
  | activity => exact keep after (Rows.refl s)
  | earlyOutcome _ accepted _ _ => exact keep after ((Rows.refl _).earlyOutcome accepted)
  | earlyRestarted _ epoch _ _ _ _ =>
      refine ⟨?_, ?_, ?_⟩
      · simp [peerRowCount, Http3Engine.earlyRestarted, Http3Engine.initial]
      · simp [peerRowCount, Http3Engine.earlyRestarted, Http3Engine.initial]
      · simp [localRowSlots, Http3Engine.earlyRestarted, Http3Engine.initial]
  | expirePush push row _ _ _ _ =>
      apply keep after
      split
      · exact Rows.refl s
      · exact ((Rows.refl s).putPush push _).cancelStream _ .requestCancelled
  | excessive => exact keep after ((Rows.refl _).connectionError _)
  | keepalive => exact keep after ((Rows.refl _).emit _ _)
  | idleClose => exact keep after (show Rows s { s with closed := true } from Rows.refl s).emit
  | gracefulClose | abortConnection => exact keep after ((Rows.refl _).connectionError _)
  | transportClosed cause _ => exact keep after ((Rows.refl _).providerClosed cause)
  | tunnelFailure id _ => exact keep after ((Rows.refl _).cancelStream id .connect)
  | originInvalid =>
      apply keep after
      apply Rows.emit
      apply Rows.fold (show Rows s { s with originUsable := false } from Rows.refl s)
      intro next push holds
      exact holds.rejectPush push
  | fallback => exact keep after ((Rows.refl _).emit _ _)
  | drain lower upper _ _ _ => exact keep after (Rows.refl s)

theorem RowBudget.result (configuration : ConfigValid c) {s n : Connection} {event : Event}
    (encoding : EncodingState s) (budget : RowBudget c s) (result : Result c s event n) :
    RowBudget c n := by
  classical
  have after := encoding.result configuration result
  cases result with
  | core _ step => exact budget.core configuration encoding step
  | escalate next _ _ step _ _ _ =>
      exact budget.transfer encoding after ((Rows.refl s).connectionError _)
  | errorResponse next id row status fields sec clean step _ _ _ _ _ _ _ _ _ _ _ =>
      have nextEncoding := encoding.core configuration step
      have nextBudget := budget.core configuration encoding step
      exact nextBudget.transfer nextEncoding after
        (((show Rows next { next with lower := s.lower } from Rows.refl next).afterSendSection id sec).emit _ _)
  | finalInsteadOfContinue next base response id fields sec body step continued baseState accepted =>
      have nextEncoding := encoding.core configuration step
      have nextBudget := budget.core configuration encoding step
      subst base
      exact nextBudget.transfer nextEncoding after
        ((show Rows next { next with lower := s.lower } from Rows.refl next).completeResponse accepted)
  | otherOversizedStatus next id row status fields sec added step _ _ _ _ _ _ _ _ =>
      have nextEncoding := encoding.core configuration step
      have nextBudget := budget.core configuration encoding step
      exact nextBudget.transfer nextEncoding after
        ((show Rows next { next with lower := s.lower ++ added.map (fun out =>
          if out = .frame id (.headers (literalSection (statusFields 431))) then
            .frame id (.headers sec) else out) } from Rows.refl next).afterSendSection id sec)
  | cancelAfterReset id row error _ _ _ _ _ _ _ =>
      exact budget.transfer encoding after (((Rows.refl s).receiveReset id error).cancelStream id _ _)

theorem RowBudget.step (configuration : ConfigValid c) {s t : Connection} {event : Event}
    (encoding : EncodingState s) (budget : RowBudget c s) (step : Step c s event t) :
    RowBudget c t := by
  have after := encoding.step configuration step
  rcases step with ⟨_, _, intermediate, chosen, result, choices, rfl⟩ |
    ⟨lower, upper, _, _, _, _, rfl⟩
  · have middle := encoding.result configuration result
    have middleBudget := budget.result configuration encoding result
    exact middleBudget.transfer middle after (((Rows.refl _).wireChoices choices).closeNotifications s)
  · exact budget.transfer encoding after (Rows.refl s)

theorem RowBudget.run (configuration : ConfigValid c) {s t : Connection} {events : List Event}
    (encoding : EncodingState s) (budget : RowBudget c s) (run : Run c s events t) :
    RowBudget c t := by
  induction run with
  | nil => exact budget
  | cons before next final event rest step tail ih =>
    exact ih (encoding.step configuration step) (budget.step configuration encoding step)

/-- Every reachable state's retained stream rows, and so its live stream
index, are bounded by configuration: the peer's two MAX_STREAMS credits and
the local API budget with its three critical slots. -/
theorem run_rows_bound (configuration : ConfigValid c) {n : Negotiated} {events : List Event}
    {s : Connection} (run : Run c (Http3Engine.initial c n) events s) :
    s.streamIds.length ≤ rowLimit c :=
  rows_le_limit ((RowBudget.initial c n).run configuration (initial_encoding_state c n) run)

end Http3Engine.RowCount

#print axioms Http3Engine.RowCount.RowBudget.core
#print axioms Http3Engine.RowCount.RowBudget.run
#print axioms Http3Engine.RowCount.run_rows_bound
