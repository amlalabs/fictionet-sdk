import Http3EngineSpec

namespace Http3Engine.Refinement

/-- Push identities this endpoint may name in CANCEL_PUSH (RFC 9114 7.2.3):
a server's pushes are all its own promises, within the client's MAX_PUSH_ID;
a client's uncancelled push without a stream is a received promise, and every
received promise is within the MAX_PUSH_ID it sent. -/
def PromiseGrant (c : Config) (state : Connection) : Prop :=
  ∀ push p, state.pushes push = some p →
    (c.role = .server → p.fields ≠ none ∧ ∃ n, state.peerMaximumPush = some n ∧ push ≤ n) ∧
    (c.role = .client → (p.stream = none → p.cancelled = false → p.fields ≠ none) ∧
      (p.fields ≠ none → ∃ n, state.sentMaximumPush = some n ∧ push ≤ n))

theorem initial_promise_grant (c : Config) (n : Negotiated) : PromiseGrant c (initial c n) := by
  simp [PromiseGrant, initial]

/-- A client's row, retained or about to be created from `d`, names a granted
identity whenever it carries a promise. -/
theorem PromiseGrant.default {c : Config} {state : Connection} (valid : PromiseGrant c state)
    (push : Nat) (d : Push) (fresh : d.fields = none) : c.role = .client →
    ((state.pushes push).getD d).fields ≠ none →
      ∃ n, state.sentMaximumPush = some n ∧ push ≤ n := by
  intro client named
  cases found : state.pushes push with
  | none => simp [found, fresh] at named
  | some p => exact ((valid push p found).2 client).2 (by simpa [found] using named)

theorem PromiseGrant.putStream {c : Config} {state : Connection} (valid : PromiseGrant c state)
    (id : Nat) (row : Stream) : PromiseGrant c (Http3Engine.putStream state id row) := valid

theorem PromiseGrant.emit {c : Config} {state : Connection} (valid : PromiseGrant c state)
    (lower : List Lower := []) (upper : List Upper := []) :
    PromiseGrant c (Http3Engine.emit state lower upper) := valid

theorem PromiseGrant.putPush {c : Config} {state : Connection} (valid : PromiseGrant c state)
    (id : Nat) (push : Push)
    (server : c.role = .server →
      push.fields ≠ none ∧ ∃ n, state.peerMaximumPush = some n ∧ id ≤ n)
    (client : c.role = .client →
      (push.stream = none → push.cancelled = false → push.fields ≠ none) ∧
      (push.fields ≠ none → ∃ n, state.sentMaximumPush = some n ∧ id ≤ n)) :
    PromiseGrant c (Http3Engine.putPush state id push) := by
  intro other previous found
  simp only [Http3Engine.putPush] at found
  split at found
  · rename_i same
    cases found
    subst same
    exact ⟨server, client⟩
  · exact valid other previous found

/-- Updating a retained row without changing its promise or stream, and
without clearing its cancellation, keeps the grant. -/
theorem PromiseGrant.putPushSame {c : Config} {state : Connection} (valid : PromiseGrant c state)
    (id : Nat) (push old : Push) (found : state.pushes id = some old)
    (fields : push.fields = old.fields) (stream : push.stream = old.stream)
    (cancelled : push.cancelled = true ∨ push.cancelled = old.cancelled) :
    PromiseGrant c (Http3Engine.putPush state id push) := by
  obtain ⟨server, client⟩ := valid id old found
  apply valid.putPush id push
  · intro role
    rw [fields]
    exact server role
  · intro role
    obtain ⟨unopened, granted⟩ := client role
    refine ⟨fun none live => ?_, fun named => granted (by rwa [← fields])⟩
    rw [fields]
    apply unopened (by rwa [← stream])
    rcases cancelled with marked | same
    · rw [marked] at live
      cases live
    · rwa [← same]

/-- Marking a row cancelled keeps the grant. A client may create the row:
a cancelled row without a promise names no identity of its own. -/
theorem PromiseGrant.cancelEntry {c : Config} {state : Connection} (valid : PromiseGrant c state)
    (push : Nat) (d : Push) (fresh : d.fields = none)
    (known : c.role = .server → state.pushes push ≠ none) :
    PromiseGrant c (Http3Engine.putPush state push { (state.pushes push).getD d with cancelled := true }) := by
  cases found : state.pushes push with
  | some old => exact valid.putPushSame push _ old found rfl rfl (Or.inl rfl)
  | none =>
    apply valid.putPush push
    · intro server
      exact absurd found (known server)
    · intro _
      exact ⟨fun _ live => by simp at live, fun named => absurd fresh named⟩

/-- MAX_PUSH_ID received by a server never decreases. -/
theorem PromiseGrant.raisePeer {c : Config} {state : Connection} (valid : PromiseGrant c state)
    (push : Nat) (monotone : ∀ old, state.peerMaximumPush = some old → old ≤ push) :
    PromiseGrant c { state with peerMaximumPush := some push } := by
  intro other p found
  obtain ⟨server, client⟩ := valid other p found
  refine ⟨fun role => ?_, client⟩
  obtain ⟨named, n, maximum, below⟩ := server role
  exact ⟨named, push, rfl, Nat.le_trans below (monotone n maximum)⟩

theorem PromiseGrant.connectionError {c : Config} {state : Connection} (valid : PromiseGrant c state)
    (error : Error) : PromiseGrant c (Http3Engine.connectionError state error) := valid

theorem PromiseGrant.emitControl {c : Config} {state : Connection} (valid : PromiseGrant c state)
    (frame : Frame) : PromiseGrant c (Http3Engine.emitControl state frame) := by
  unfold Http3Engine.emitControl
  split <;> exact valid

theorem PromiseGrant.abandon {c : Config} {state : Connection} (valid : PromiseGrant c state)
    (id : Nat) : PromiseGrant c (Http3Engine.abandon c state id) := by
  unfold Http3Engine.abandon
  repeat' split
  all_goals exact valid

theorem PromiseGrant.cancelStream {c : Config} {state : Connection} (valid : PromiseGrant c state)
    (id : Nat) (error : Error) (known : Bool := false) :
    PromiseGrant c (Http3Engine.cancelStream c state id error known) := by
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
    apply PromiseGrant.emit
    cases kind : row.kind <;> simp only [kind] at changed ⊢ <;> try exact changed
    split
    · exact changed
    · rename_i previous found
      exact changed.putPushSame _ _ previous found rfl rfl (Or.inl rfl)

theorem PromiseGrant.faultResult {c : Config} {state : Connection} (valid : PromiseGrant c state)
    (id : Nat) (fault : Fault) (escalate : Bool) :
    PromiseGrant c (Http3Engine.faultResult c state id fault escalate) := by
  unfold Http3Engine.faultResult
  split
  · exact valid
  · exact valid.cancelStream id _

theorem PromiseGrant.oversizedHeaders {c : Config} {state : Connection} (valid : PromiseGrant c state)
    (id : Nat) (row : Stream) : PromiseGrant c (Http3Engine.oversizedHeaders c state id row) := by
  unfold Http3Engine.oversizedHeaders
  split
  · apply PromiseGrant.emit
    apply PromiseGrant.abandon
    exact valid
  · exact valid.cancelStream id .message

theorem PromiseGrant.messageData {c : Config} {state : Connection} (valid : PromiseGrant c state)
    (id : Nat) (row : Stream) (bytes : Bytes) :
    PromiseGrant c (Http3Engine.messageData c state id row bytes) := by
  unfold Http3Engine.messageData
  split
  · exact valid
  · split
    · exact valid
    · dsimp only
      split
      · exact valid.cancelStream id .message
      · exact valid

theorem PromiseGrant.messageHeaders {c : Config} {state : Connection} (valid : PromiseGrant c state)
    (id : Nat) (row : Stream) (fields : List FieldLine) (repair : Bool) :
    PromiseGrant c (Http3Engine.messageHeaders c state id row fields repair) := by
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

theorem PromiseGrant.attachPushFields {c : Config} {state : Connection} (valid : PromiseGrant c state)
    (push : Push) (fields : List FieldLine) :
    PromiseGrant c (match push.stream with
      | none => state
      | some id => match state.streams id with
        | none => state
        | some row => Http3Engine.putStream state id { row with requestFields := fields }) := by
  repeat' split
  all_goals exact valid

/-- A client records a promise only for an identity within its sent
MAX_PUSH_ID; `processFrame` checks that bound before decoding the section. -/
theorem PromiseGrant.promiseFields {c : Config} {state : Connection} (valid : PromiseGrant c state)
    (parent push : Nat) (raw : List FieldLine) (repair : Bool)
    (granted : c.role = .client ∧ ∃ n, state.sentMaximumPush = some n ∧ push ≤ n) :
    PromiseGrant c (Http3Engine.promiseFields c state parent push raw repair) := by
  classical
  unfold Http3Engine.promiseFields
  dsimp only
  generalize (if repair then repairFields (normalize raw) else normalize raw) = fields
  generalize (state.pushes push).getD { firstSeen := state.now } = previous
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
          have numbered : PromiseGrant c counted := by
            apply valid.putPush push row
            · intro server
              simp [granted.1] at server
            · intro _
              exact ⟨fun _ _ => Option.some_ne_none raw, fun _ => granted.2⟩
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

theorem PromiseGrant.decodeFrameSection {c : Config} {state : Connection} (valid : PromiseGrant c state)
    (id : Nat) (row : Stream) (frame : Frame) (sec : Section) (excess repair : Bool)
    (granted : ∀ push promised, frame = .pushPromise push promised →
      c.role = .client ∧ ∃ n, state.sentMaximumPush = some n ∧ push ≤ n) :
    PromiseGrant c (Http3Engine.decodeFrameSection c state id row frame sec excess repair) := by
  classical
  unfold Http3Engine.decodeFrameSection
  split
  · exact valid
  · exact valid.oversizedHeaders id row
  · split
    · exact valid
    · dsimp only
      split
      · apply PromiseGrant.messageHeaders
        split <;> exact valid
      · rename_i _ push promised
        apply PromiseGrant.promiseFields
        · split <;> exact valid
        · split <;> exact granted push promised rfl
      · exact valid

theorem PromiseGrant.fold {c : Config} {state : Connection} (valid : PromiseGrant c state)
    (step : Connection → Nat → Connection) (ids : List Nat)
    (preserved : ∀ next id, PromiseGrant c next → PromiseGrant c (step next id)) :
    PromiseGrant c (ids.foldl step state) := by
  induction ids generalizing state with
  | nil => exact valid
  | cons id rest ih => exact ih (preserved state id valid)

theorem PromiseGrant.goawayStream {c : Config} {state : Connection} (valid : PromiseGrant c state)
    (bound id : Nat) : PromiseGrant c (Http3Engine.goawayStream c state bound id) := by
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

theorem PromiseGrant.rejectPush {c : Config} {state : Connection} (valid : PromiseGrant c state)
    (push : Nat) : PromiseGrant c (Http3Engine.rejectPush c state push) := by
  unfold Http3Engine.rejectPush
  split
  · exact valid
  · rename_i row found
    split
    · exact valid
    · have named := valid.putPushSame push { row with cancelled := true } row found rfl rfl (Or.inl rfl)
      have sent : PromiseGrant c (if c.role = .server ∨ row.stream = none then
          Http3Engine.emitControl (Http3Engine.putPush state push { row with cancelled := true }) (.cancelPush push)
          else Http3Engine.putPush state push { row with cancelled := true }) := by
        split
        · exact named.emitControl _
        · exact named
      dsimp only
      split
      · exact sent
      · exact sent.cancelStream _ .requestCancelled

#print axioms initial_promise_grant
#print axioms PromiseGrant.default
#print axioms PromiseGrant.putPush
#print axioms PromiseGrant.putPushSame
#print axioms PromiseGrant.cancelEntry
#print axioms PromiseGrant.emit
#print axioms PromiseGrant.emitControl
#print axioms PromiseGrant.cancelStream
#print axioms PromiseGrant.promiseFields
#print axioms PromiseGrant.decodeFrameSection
#print axioms PromiseGrant.fold
#print axioms PromiseGrant.rejectPush

end Http3Engine.Refinement
