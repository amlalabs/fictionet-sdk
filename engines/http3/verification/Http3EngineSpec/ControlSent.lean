import Http3EngineSpec

namespace Http3Engine.Refinement

/-- A control row we can still send on already queued our SETTINGS, and a
stream whose type has not arrived has no local sending direction. Local
control rows are created by `startup`, which queues SETTINGS as their first
frame (RFC 9114 sections 6.2.1 and 7.2.4). -/
def ControlRow (row : Stream) : Prop :=
  (row.kind = .control → row.sendingOpen = true → row.settingsSeen = true) ∧
  (row.kind = .prefix → row.sendingOpen = false)

/-- What this endpoint has sent on its control stream is consistent. Every
row satisfies `ControlRow`; the local control stream keeps its row, which
records that SETTINGS was queued on it; and a server that accepted 0-RTT
advertises SETTINGS compatible with the settings the client remembered
(RFC 9114 section 7.2.4.2). The last fact holds from `NegotiatedValid` and
survives because only early-data events change `negotiated`. -/
def ControlSent (c : Config) (state : Connection) : Prop :=
  (∀ id row, state.streams id = some row → ControlRow row) ∧
  (∀ id, state.localControl = some id →
    ∃ row, state.streams id = some row ∧ row.kind = .control ∧ row.settingsSeen = true) ∧
  (c.role = .server → state.negotiated.earlyAccepted = true →
    ∃ old, state.negotiated.remembered = some old ∧ EarlyCompatible old (settingsValues c.localSettings))

/-- An update of a row that keeps its kind, never forgets SETTINGS and never
reopens its sending direction. -/
def SameControl (row next : Stream) : Prop :=
  next.kind = row.kind ∧ (row.settingsSeen = true → next.settingsSeen = true) ∧
    (next.sendingOpen = true → row.sendingOpen = true)

theorem initial_control_sent (c : Config) (negotiated : Negotiated) (valid : NegotiatedValid c negotiated) :
    ControlSent c (initial c negotiated) :=
  ⟨by simp [initial], by simp [initial], fun server accepted => valid.2.2.2.2 server accepted⟩

theorem ControlSent.early {c : Config} {state : Connection} (valid : ControlSent c state)
    (server : c.role = .server) (accepted : state.negotiated.earlyAccepted = true) :
    ∃ old, state.negotiated.remembered = some old ∧ EarlyCompatible old (settingsValues c.localSettings) :=
  valid.2.2 server accepted

theorem ControlSent.row {c : Config} {state : Connection} (valid : ControlSent c state) {id : Nat} {row : Stream}
    (found : state.streams id = some row) : ControlRow row := valid.1 id row found

theorem ControlSent.local {c : Config} {state : Connection} (valid : ControlSent c state) {id : Nat}
    (opened : state.localControl = some id) :
    ∃ row, state.streams id = some row ∧ row.kind = .control ∧ row.settingsSeen = true :=
  valid.2.1 id opened

theorem put_found (state : Connection) (id : Nat) (row : Stream) :
    (Http3Engine.putStream state id row).streams id = some row := by
  simp [Http3Engine.putStream]

theorem ControlSent.update {c : Config} {state : Connection} (valid : ControlSent c state) {id : Nat} {row : Stream}
    (found : state.streams id = some row) (next : Stream) (same : SameControl row next) :
    ControlSent c (Http3Engine.putStream state id next) := by
  obtain ⟨kind, seen, sending⟩ := same
  have old := valid.row found
  refine ⟨?_, ?_, valid.2.2⟩
  · intro other present located
    simp only [Http3Engine.putStream] at located
    split at located
    · cases located
      constructor
      · intro control opened
        exact seen (old.1 (kind ▸ control) (sending opened))
      · intro pre
        cases opened : next.sendingOpen
        · rfl
        · have := old.2 (kind ▸ pre)
          rw [sending opened] at this
          cases this
    · exact valid.row located
  · intro other opened
    obtain ⟨current, located, control, settings⟩ := valid.local opened
    by_cases same : other = id
    · subst other
      rw [found] at located
      cases located
      exact ⟨next, put_found _ _ _, kind.trans control, seen settings⟩
    · exact ⟨current, by simp [Http3Engine.putStream, same, located], control, settings⟩

/-- A new row at an absent identity cannot be the local control stream. -/
theorem ControlSent.fresh {c : Config} {state : Connection} (valid : ControlSent c state) {id : Nat}
    (absent : state.streams id = none) (next : Stream) (row : ControlRow next) :
    ControlSent c (Http3Engine.putStream state id next) := by
  refine ⟨?_, ?_, valid.2.2⟩
  · intro other present located
    simp only [Http3Engine.putStream] at located
    split at located
    · cases located
      exact row
    · exact valid.row located
  · intro other opened
    obtain ⟨current, located, control, settings⟩ := valid.local opened
    by_cases same : other = id
    · subst other
      rw [absent] at located
      cases located
    · exact ⟨current, by simp [Http3Engine.putStream, same, located], control, settings⟩

/-- A row that is not a control row may be replaced by any row that cannot
send on a control stream before SETTINGS. -/
theorem ControlSent.replace {c : Config} {state : Connection} (valid : ControlSent c state) {id : Nat} {row : Stream}
    (found : state.streams id = some row) (other : row.kind ≠ .control) (next : Stream)
    (fits : ControlRow next) : ControlSent c (Http3Engine.putStream state id next) := by
  refine ⟨?_, ?_, valid.2.2⟩
  · intro other present located
    simp only [Http3Engine.putStream] at located
    split at located
    · cases located
      exact fits
    · exact valid.row located
  · intro chosen opened
    obtain ⟨current, located, control, settings⟩ := valid.local opened
    by_cases same : chosen = id
    · subst chosen
      rw [found] at located
      cases located
      exact absurd control other
    · exact ⟨current, by simp [Http3Engine.putStream, same, located], control, settings⟩

theorem ControlSent.emit {c : Config} {state : Connection} (valid : ControlSent c state)
    (lower : List Lower := []) (upper : List Upper := []) :
    ControlSent c (Http3Engine.emit state lower upper) := valid

theorem ControlSent.putPush {c : Config} {state : Connection} (valid : ControlSent c state)
    (id : Nat) (push : Push) : ControlSent c (Http3Engine.putPush state id push) := valid

theorem ControlSent.connectionError {c : Config} {state : Connection} (valid : ControlSent c state)
    (error : Error) : ControlSent c (Http3Engine.connectionError state error) := valid

theorem ControlSent.emitControl {c : Config} {state : Connection} (valid : ControlSent c state)
    (frame : Frame) : ControlSent c (Http3Engine.emitControl state frame) := by
  unfold Http3Engine.emitControl
  split <;> exact valid

theorem ControlSent.abandon (c : Config) {state : Connection} (valid : ControlSent c state)
    (id : Nat) : ControlSent c (Http3Engine.abandon c state id) := by
  unfold Http3Engine.abandon
  split
  · exact valid
  · rename_i row found
    split
    · exact valid
    · exact valid.update found _ (by simp [SameControl])

theorem ControlSent.cancelStream (c : Config) {state : Connection} (valid : ControlSent c state)
    (id : Nat) (error : Error) (known : Bool := false) :
    ControlSent c (Http3Engine.cancelStream c state id error known) := by
  classical
  unfold Http3Engine.cancelStream
  split
  · exact valid
  · rename_i row found
    dsimp only
    apply ControlSent.emit
    have changed := (valid.update found
      { row with
        receivingOpen := false, sendingOpen := false, pending := []
        cancellationNotified := true
        peerAskedRejected := row.peerAskedRejected || (c.role == .server &&
          (if c.role = .client ∧ error = .requestRejected ∧ row.peerAskedRejected = false
           then Error.requestCancelled else error) == .requestRejected) }
      (by simp [SameControl])).abandon c id
    cases kind : row.kind <;> simp only [kind] at changed ⊢ <;> try exact changed
    split <;> exact changed

theorem ControlSent.faultResult (c : Config) {state : Connection} (valid : ControlSent c state)
    (id : Nat) (fault : Fault) (escalate : Bool) :
    ControlSent c (Http3Engine.faultResult c state id fault escalate) := by
  unfold Http3Engine.faultResult
  split
  · exact valid
  · exact valid.cancelStream c id _

theorem ControlSent.oversizedHeaders (c : Config) {state : Connection} (valid : ControlSent c state)
    (id : Nat) (row : Stream) (found : state.streams id = some row) :
    ControlSent c (Http3Engine.oversizedHeaders c state id row) := by
  unfold Http3Engine.oversizedHeaders
  split
  · apply ControlSent.emit
    apply ControlSent.abandon
    exact valid.update found _ (by simp [SameControl])
  · exact valid.cancelStream c id .message

theorem ControlSent.messageData (c : Config) {state : Connection} (valid : ControlSent c state)
    (id : Nat) (row : Stream) (bytes : Bytes) (found : state.streams id = some row) :
    ControlSent c (Http3Engine.messageData c state id row bytes) := by
  unfold Http3Engine.messageData
  split
  · exact valid
  · split
    · exact valid
    · dsimp only
      split
      · exact valid.cancelStream c id .message
      · exact valid.update found _ (by simp [SameControl])

theorem ControlSent.messageHeaders (c : Config) {state : Connection} (valid : ControlSent c state)
    (id : Nat) (row : Stream) (raw : List FieldLine) (repair : Bool)
    (found : state.streams id = some row) :
    ControlSent c (Http3Engine.messageHeaders c state id row raw repair) := by
  classical
  unfold Http3Engine.messageHeaders
  dsimp only
  generalize (if repair then repairFields (normalize raw) else normalize raw) = fields
  split
  · exact valid.oversizedHeaders c id row found
  · split
    · exact valid
    · split
      · split
        · split
          · exact valid.cancelStream c id .message
          · split
            · exact valid.cancelStream c id .message
            · split
              · exact valid
              · exact valid.update found _ (by simp [SameControl])
        · split
          · exact valid.update found _ (by simp [SameControl])
          · exact valid.cancelStream c id .message
      · split
        · exact valid.update found _ (by simp [SameControl])
        · exact valid.cancelStream c id .message
      · exact valid

theorem ControlSent.fold {c : Config} {state : Connection} (valid : ControlSent c state)
    (step : Connection → Nat → Connection) (ids : List Nat)
    (preserved : ∀ next id, ControlSent c next → ControlSent c (step next id)) :
    ControlSent c (ids.foldl step state) := by
  induction ids generalizing state with
  | nil => exact valid
  | cons id ids ih => exact ih (preserved state id valid)

#print axioms initial_control_sent
#print axioms ControlSent.cancelStream
#print axioms ControlSent.messageHeaders

end Http3Engine.Refinement
