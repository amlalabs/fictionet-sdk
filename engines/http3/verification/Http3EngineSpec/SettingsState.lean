import Http3EngineSpec.ControlSettings

namespace Http3Engine.Refinement

/-- Before the first SETTINGS, a client uses exactly the remembered early
settings (or protocol defaults). Handshake notifications cannot invent an
early-data attempt, and a remembered nonzero table maximum remains fixed
through every accepted SETTINGS (RFC 9204 section 3.2.3). -/
def SettingsState (c : Config) (state : Connection) : Prop :=
  (state.settingsReceived = false → c.role = .client →
    state.peerSettings = if state.negotiated.earlyAttempted then state.negotiated.remembered.getD {} else {}) ∧
  (state.negotiated.earlyAccepted = true → state.negotiated.earlyAttempted = true) ∧
  (state.earlyPending = true → state.negotiated.earlyAttempted = true) ∧
  (c.role = .client → state.negotiated.earlyAttempted = true →
    (state.negotiated.remembered.getD {}).table ≠ 0 →
    state.peerSettings.table = (state.negotiated.remembered.getD {}).table)

theorem SettingsState.beforeSettings {c : Config} {state : Connection} (valid : SettingsState c state) :
    state.settingsReceived = false → c.role = .client →
    state.peerSettings = if state.negotiated.earlyAttempted then state.negotiated.remembered.getD {} else {} := valid.1

theorem SettingsState.accepted {c : Config} {state : Connection} (valid : SettingsState c state) :
    state.negotiated.earlyAccepted = true → state.negotiated.earlyAttempted = true := valid.2.1

theorem SettingsState.pending {c : Config} {state : Connection} (valid : SettingsState c state) :
    state.earlyPending = true → state.negotiated.earlyAttempted = true := valid.2.2.1

theorem SettingsState.rememberedTable {c : Config} {state : Connection} (valid : SettingsState c state) :
    c.role = .client → state.negotiated.earlyAttempted = true →
    (state.negotiated.remembered.getD {}).table ≠ 0 →
    state.peerSettings.table = (state.negotiated.remembered.getD {}).table := valid.2.2.2

theorem initial_settings_state (c : Config) (n : Negotiated) (valid : NegotiatedValid c n) :
    SettingsState c (initial c n) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ role
    simp [initial, role]
  · exact valid.2.2.2.1
  · simp only [initial, Bool.and_eq_true]
    intro pending
    exact pending.1.2
  · intro role attempted _
    change n.earlyAttempted = true at attempted
    simp [initial, role, attempted]

theorem SettingsState.putStream {c : Config} {state : Connection} (valid : SettingsState c state)
    (id : Nat) (row : Stream) : SettingsState c (Http3Engine.putStream state id row) := valid

theorem SettingsState.emit {c : Config} {state : Connection} (valid : SettingsState c state)
    (lower : List Lower := []) (upper : List Upper := []) :
    SettingsState c (Http3Engine.emit state lower upper) := valid

theorem SettingsState.putPush {c : Config} {state : Connection} (valid : SettingsState c state)
    (id : Nat) (push : Push) : SettingsState c (Http3Engine.putPush state id push) := valid

theorem SettingsState.connectionError {c : Config} {state : Connection} (valid : SettingsState c state)
    (error : Error) : SettingsState c (Http3Engine.connectionError state error) := valid

theorem SettingsState.emitControl {c : Config} {state : Connection} (valid : SettingsState c state)
    (frame : Frame) : SettingsState c (Http3Engine.emitControl state frame) := by
  unfold Http3Engine.emitControl
  split <;> exact valid

theorem SettingsState.abandon {c : Config} {state : Connection} (valid : SettingsState c state)
    (id : Nat) : SettingsState c (Http3Engine.abandon c state id) := by
  unfold Http3Engine.abandon
  repeat' split
  all_goals exact valid

theorem SettingsState.cancelStream {c : Config} {state : Connection} (valid : SettingsState c state)
    (id : Nat) (error : Error) (known : Bool := false) :
    SettingsState c (Http3Engine.cancelStream c state id error known) := by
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
    apply SettingsState.emit
    cases kind : row.kind <;> simp only [kind] at changed ⊢ <;> try exact changed
    split <;> exact changed

theorem SettingsState.faultResult {c : Config} {state : Connection} (valid : SettingsState c state)
    (id : Nat) (fault : Fault) (escalate : Bool) :
    SettingsState c (Http3Engine.faultResult c state id fault escalate) := by
  unfold Http3Engine.faultResult
  split
  · exact valid
  · exact valid.cancelStream id _

theorem SettingsState.oversizedHeaders {c : Config} {state : Connection} (valid : SettingsState c state)
    (id : Nat) (row : Stream) : SettingsState c (Http3Engine.oversizedHeaders c state id row) := by
  unfold Http3Engine.oversizedHeaders
  split
  · apply SettingsState.emit
    apply SettingsState.abandon
    exact valid
  · exact valid.cancelStream id .message

theorem SettingsState.messageData {c : Config} {state : Connection} (valid : SettingsState c state)
    (id : Nat) (row : Stream) (bytes : Bytes) :
    SettingsState c (Http3Engine.messageData c state id row bytes) := by
  unfold Http3Engine.messageData
  split
  · exact valid
  · split
    · exact valid
    · dsimp only
      split
      · exact valid.cancelStream id .message
      · exact valid

theorem SettingsState.messageHeaders {c : Config} {state : Connection} (valid : SettingsState c state)
    (id : Nat) (row : Stream) (fields : List FieldLine) (repair : Bool) :
    SettingsState c (Http3Engine.messageHeaders c state id row fields repair) := by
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

theorem SettingsState.attachPushFields {c : Config} {state : Connection} (valid : SettingsState c state)
    (push : Push) (fields : List FieldLine) :
    SettingsState c (match push.stream with
      | none => state
      | some id => match state.streams id with
        | none => state
        | some row => Http3Engine.putStream state id { row with requestFields := fields }) := by
  repeat' split
  all_goals exact valid

theorem SettingsState.promiseFields {c : Config} {state : Connection} (valid : SettingsState c state)
    (parent push : Nat) (raw : List FieldLine) (repair : Bool) :
    SettingsState c (Http3Engine.promiseFields c state parent push raw repair) := by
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
          have numbered : SettingsState c counted := valid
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

theorem SettingsState.decodeFrameSection {c : Config} {state : Connection} (valid : SettingsState c state)
    (id : Nat) (row : Stream) (frame : Frame) (sec : Section) (excess repair : Bool) :
    SettingsState c (Http3Engine.decodeFrameSection c state id row frame sec excess repair) := by
  classical
  unfold Http3Engine.decodeFrameSection
  split
  · exact valid
  · exact valid.oversizedHeaders id row
  · split
    · exact valid
    · dsimp only
      split
      · apply SettingsState.messageHeaders
        split <;> exact valid
      · apply SettingsState.promiseFields
        split <;> exact valid
      · exact valid

theorem SettingsState.fold {c : Config} {state : Connection} (valid : SettingsState c state)
    (step : Connection → Nat → Connection) (ids : List Nat)
    (preserved : ∀ next id, SettingsState c next → SettingsState c (step next id)) : SettingsState c (ids.foldl step state) := by
  induction ids generalizing state with
  | nil => exact valid
  | cons id rest ih => exact ih (preserved state id valid)

theorem SettingsState.goawayStream {c : Config} {state : Connection} (valid : SettingsState c state)
    (bound id : Nat) : SettingsState c (Http3Engine.goawayStream c state bound id) := by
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

theorem SettingsState.rejectPush {c : Config} {state : Connection} (valid : SettingsState c state)
    (push : Nat) : SettingsState c (Http3Engine.rejectPush c state push) := by
  unfold Http3Engine.rejectPush
  split
  · exact valid
  · rename_i row found
    split
    · exact valid
    · have named := valid.putPush push { row with cancelled := true }
      have sent : SettingsState c (if c.role = .server ∨ row.stream = none then
          Http3Engine.emitControl (Http3Engine.putPush state push { row with cancelled := true }) (.cancelPush push)
          else Http3Engine.putPush state push { row with cancelled := true }) := by
        split
        · exact named.emitControl _
        · exact named
      dsimp only
      split
      · exact sent
      · exact sent.cancelStream _ .requestCancelled

#print axioms initial_settings_state
#print axioms SettingsState.messageHeaders
#print axioms SettingsState.promiseFields
#print axioms SettingsState.decodeFrameSection

end Http3Engine.Refinement
