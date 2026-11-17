import Http3EngineSpec.PeerPushRefinement

namespace Http3Engine.Refinement

/-- A client can associate a stream only with a granted push identity.
The grant may subsequently grow, and retirement retains identity in the
permission complement. This fact is about actual retained state. -/
def PushBound (c : Config) (state : Connection) : Prop :=
  c.role = .client → ∀ push previous, state.pushes push = some previous →
    previous.stream ≠ none → push < grantedPushes state

theorem initial_push_bound (c : Config) (n : Negotiated) : PushBound c (initial c n) := by
  simp [PushBound, initial]

theorem PushBound.default {c : Config} {state : Connection} (valid : PushBound c state)
    (push : Nat) : c.role = .client →
    ((state.pushes push).getD { firstSeen := state.now }).stream ≠ none →
      push < grantedPushes state := by
  intro client stream
  cases found : state.pushes push with
  | none => simp [found] at stream
  | some previous => exact valid client push previous found (by simpa [found] using stream)

theorem PushBound.putStream {c : Config} {state : Connection} (valid : PushBound c state)
    (id : Nat) (row : Stream) : PushBound c (Http3Engine.putStream state id row) := valid

theorem PushBound.emit {c : Config} {state : Connection} (valid : PushBound c state)
    (lower : List Lower := []) (upper : List Upper := []) :
    PushBound c (Http3Engine.emit state lower upper) := valid

theorem PushBound.putPush {c : Config} {state : Connection} (valid : PushBound c state)
    (id : Nat) (push : Push)
    (bounded : c.role = .client → push.stream ≠ none → id < grantedPushes state) :
    PushBound c (Http3Engine.putPush state id push) := by
  intro client other previous found stream
  simp only [Http3Engine.putPush] at found
  split at found
  · rename_i same
    cases found
    change other < grantedPushes state
    simpa only [same] using bounded client stream
  · exact valid client other previous found stream

theorem PushBound.putPushSame {c : Config} {state : Connection} (valid : PushBound c state)
    (id : Nat) (push : Push)
    (same : push.stream = ((state.pushes id).getD { firstSeen := state.now }).stream) :
    PushBound c (Http3Engine.putPush state id push) :=
  valid.putPush id push (by intro client live; exact valid.default id client (by rwa [← same]))

theorem PushBound.connectionError {c : Config} {state : Connection} (valid : PushBound c state)
    (error : Error) : PushBound c (Http3Engine.connectionError state error) := valid

theorem PushBound.emitControl {c : Config} {state : Connection} (valid : PushBound c state)
    (frame : Frame) : PushBound c (Http3Engine.emitControl state frame) := by
  unfold Http3Engine.emitControl
  split <;> exact valid

theorem PushBound.abandon {c : Config} {state : Connection} (valid : PushBound c state)
    (id : Nat) : PushBound c (Http3Engine.abandon c state id) := by
  unfold Http3Engine.abandon
  repeat' split
  all_goals exact valid

theorem PushBound.cancelStream {c : Config} {state : Connection} (valid : PushBound c state)
    (id : Nat) (error : Error) (known : Bool := false) :
    PushBound c (Http3Engine.cancelStream c state id error known) := by
  classical
  unfold Http3Engine.cancelStream
  split
  · exact valid
  · rename_i row _
    have changed := (valid.putStream id
      { row with
        receivingOpen := false
        sendingOpen := false
        pending := []
        cancellationNotified := true
        peerAskedRejected := row.peerAskedRejected || (c.role == .server &&
          (if c.role = .client ∧ error = .requestRejected ∧ row.peerAskedRejected = false
           then Error.requestCancelled else error) == .requestRejected) }).abandon id
    dsimp only
    apply PushBound.emit
    cases kind : row.kind <;> simp only [kind] at changed ⊢ <;> try exact changed
    split
    · exact changed
    · rename_i previous found
      apply changed.putPushSame
      simp [found]

theorem PushBound.faultResult {c : Config} {state : Connection} (valid : PushBound c state)
    (id : Nat) (fault : Fault) (escalate : Bool) :
    PushBound c (Http3Engine.faultResult c state id fault escalate) := by
  unfold Http3Engine.faultResult
  split
  · exact valid
  · exact valid.cancelStream id _

theorem PushBound.oversizedHeaders {c : Config} {state : Connection} (valid : PushBound c state)
    (id : Nat) (row : Stream) : PushBound c (Http3Engine.oversizedHeaders c state id row) := by
  unfold Http3Engine.oversizedHeaders
  split
  · apply PushBound.emit
    apply PushBound.abandon
    exact valid
  · exact valid.cancelStream id .message

theorem PushBound.messageData {c : Config} {state : Connection} (valid : PushBound c state)
    (id : Nat) (row : Stream) (bytes : Bytes) :
    PushBound c (Http3Engine.messageData c state id row bytes) := by
  unfold Http3Engine.messageData
  split
  · exact valid
  · split
    · exact valid
    · dsimp only
      split
      · exact valid.cancelStream id .message
      · exact valid

theorem PushBound.messageHeaders {c : Config} {state : Connection} (valid : PushBound c state)
    (id : Nat) (row : Stream) (fields : List FieldLine) (repair : Bool) :
    PushBound c (Http3Engine.messageHeaders c state id row fields repair) := by
  classical
  unfold Http3Engine.messageHeaders
  dsimp only
  generalize (if repair then repairFields (normalize fields) else normalize fields) = normalized
  split
  · exact valid.oversizedHeaders id row
  · split
    · exact valid
    · split
      · split
        · split
          · exact valid.cancelStream id .message
          · split
            · exact valid.cancelStream id .message
            · split <;> exact valid
        · split
          · exact valid
          · exact valid.cancelStream id .message
      · split
        · exact valid
        · exact valid.cancelStream id .message
      · exact valid

theorem PushBound.attachPushFields {c : Config} {state : Connection} (valid : PushBound c state)
    (push : Push) (fields : List FieldLine) :
    PushBound c (match push.stream with
      | none => state
      | some id => match state.streams id with
        | none => state
        | some row => Http3Engine.putStream state id { row with requestFields := fields }) := by
  repeat' split
  all_goals exact valid

theorem PushBound.promiseFields {c : Config} {state : Connection} (valid : PushBound c state)
    (parent push : Nat) (raw : List FieldLine) (repair : Bool) :
    PushBound c (Http3Engine.promiseFields c state parent push raw repair) := by
  classical
  unfold Http3Engine.promiseFields
  dsimp only
  generalize (if repair then repairFields (normalize raw) else normalize raw) = fields
  generalize previousEq : (state.pushes push).getD { firstSeen := state.now } = previous
  split
  · exact valid
  · split
    · exact valid
    · split
      · exact valid.cancelStream parent .message
      · split
        · exact valid.cancelStream parent .message
        · generalize decide (PushRequest c fields ∧
            (∀ maximum, (settingsValues c.localSettings).fields = some maximum → fieldSize raw ≤ maximum) ∧
            ∀ bound, state.sentGoaway = some bound → push < bound) = usable
          let row : Push := { previous with fields := some raw, repaired := repair, usable := usable, cancelled := previous.cancelled || !usable }
          let counted := { Http3Engine.putPush state push row with
            pushCount := state.pushCount + if previous.fields = none ∧ previous.stream = none then 1 else 0 }
          have numbered : PushBound c counted := by
            apply valid.putPushSame push row
            simp [row, ← previousEq]
          have attached := numbered.attachPushFields row fields
          split
          · exact attached
          · cases hasStream : previous.stream with
            | none =>
              simpa only [row, counted, hasStream] using attached.emitControl (.cancelPush push)
            | some sid =>
              have cancelled := attached.cancelStream sid .requestCancelled
              cases foundRow : state.streams sid <;>
                simpa only [row, counted, hasStream, Http3Engine.putPush, foundRow] using cancelled

theorem PushBound.decodeFrameSection {c : Config} {state : Connection} (valid : PushBound c state)
    (id : Nat) (row : Stream) (frame : Frame) (sec : Section) (excess repair : Bool) :
    PushBound c (Http3Engine.decodeFrameSection c state id row frame sec excess repair) := by
  classical
  unfold Http3Engine.decodeFrameSection
  split
  · exact valid
  · exact valid.oversizedHeaders id row
  · split
    · exact valid
    · dsimp only
      split
      · apply PushBound.messageHeaders
        split <;> exact valid
      · apply PushBound.promiseFields
        split <;> exact valid
      · exact valid

theorem PushBound.fold {c : Config} {state : Connection} (valid : PushBound c state)
    (step : Connection → Nat → Connection) (ids : List Nat)
    (preserved : ∀ next id, PushBound c next → PushBound c (step next id)) : PushBound c (ids.foldl step state) := by
  induction ids generalizing state with
  | nil => exact valid
  | cons id rest ih => exact ih (preserved state id valid)

theorem PushBound.goawayStream {c : Config} {state : Connection} (valid : PushBound c state)
    (bound id : Nat) : PushBound c (Http3Engine.goawayStream c state bound id) := by
  unfold Http3Engine.goawayStream
  split
  · exact valid
  · split
    · split
      · exact valid.cancelStream id .requestCancelled true
      · exact valid
    · split
      · exact valid.cancelStream id .requestCancelled
      · exact valid
    · exact valid

theorem PushBound.rejectPush {c : Config} {state : Connection} (valid : PushBound c state)
    (push : Nat) : PushBound c (Http3Engine.rejectPush c state push) := by
  unfold Http3Engine.rejectPush
  split
  · exact valid
  · rename_i row found
    split
    · exact valid
    · have named := valid.putPushSame push { row with cancelled := true } (by simp [found])
      have sent : PushBound c (if c.role = .server ∨ row.stream = none then
          Http3Engine.emitControl (Http3Engine.putPush state push { row with cancelled := true }) (.cancelPush push)
          else Http3Engine.putPush state push { row with cancelled := true }) := by
        split
        · exact named.emitControl _
        · exact named
      dsimp only
      split
      · exact sent
      · exact sent.cancelStream _ .requestCancelled


theorem PushBound.used {c : Config} {state : Connection} (valid : PushBound c state)
    (client : c.role = .client) (push : Nat) (used : PushStreamUsed state push) :
    push < grantedPushes state := by
  rcases used with discarded | retained
  · exact discarded.1
  · exact valid.default push client retained

noncomputable def pushHistoryList (state : Connection) : List Nat := by
  classical
  exact (List.range (grantedPushes state)).filter fun push => decide (PushStreamUsed state push)

theorem PushBound.history {c : Config} {state : Connection} (valid : PushBound c state)
    (client : c.role = .client) :
    ∀ push, push ∈ pushHistoryList state ↔ PushStreamUsed state push := by
  intro push
  simp only [pushHistoryList, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨And.right, fun used => ⟨valid.used client push used, used⟩⟩

#print axioms initial_push_bound
#print axioms PushBound.default
#print axioms PushBound.cancelStream
#print axioms PushBound.history

end Http3Engine.Refinement
