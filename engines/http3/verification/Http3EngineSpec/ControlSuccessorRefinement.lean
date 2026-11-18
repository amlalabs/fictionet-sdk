import Http3EngineSpec.FrameProtocolRules

namespace Http3Engine.Refinement

open Classical

/-- Registers observed by control-frame rules. Stream cancellation can
change rows and output queues while preserving these connection registers. -/
def controlRegisters (state : Connection) :=
  (state.peerGoaway, state.peerMaximumPush, state.sentMaximumPush,
    state.peerSettings, state.settingsReceived, state.pushCount)

theorem control_registers_emit (state : Connection) (lower : List Lower) (upper : List Upper) :
    controlRegisters (emit state lower upper) = controlRegisters state := rfl

theorem control_registers_stream (state : Connection) (id : Nat) (row : Stream) :
    controlRegisters (putStream state id row) = controlRegisters state := rfl

theorem control_registers_push (state : Connection) (id : Nat) (row : Push) :
    controlRegisters (putPush state id row) = controlRegisters state := rfl

theorem abandon_control_registers (c : Config) (state : Connection) (id : Nat) :
    controlRegisters (abandon c state id) = controlRegisters state := by
  unfold abandon
  split
  · rfl
  · split <;> rfl

theorem cancel_control_registers (c : Config) (state : Connection) (id : Nat) (error : Error) (known : Bool) :
    controlRegisters (cancelStream c state id error known) = controlRegisters state := by
  unfold cancelStream
  split
  · rfl
  · simp only [control_registers_emit]
    split
    · split <;> simp only [control_registers_push, abandon_control_registers, control_registers_stream]
    · simp only [abandon_control_registers, control_registers_stream]

theorem emit_control_registers (state : Connection) (frame : Frame) :
    controlRegisters (emitControl state frame) = controlRegisters state := by
  unfold emitControl
  split <;> rfl

theorem reject_control_registers (c : Config) (state : Connection) (push : Nat) :
    controlRegisters (rejectPush c state push) = controlRegisters state := by
  unfold rejectPush
  split
  · rfl
  · split
    · rfl
    · split
      all_goals split <;> simp only [cancel_control_registers, emit_control_registers, control_registers_push]

theorem goaway_control_registers (c : Config) (state : Connection) (bound id : Nat) :
    controlRegisters (goawayStream c state bound id) = controlRegisters state := by
  unfold goawayStream
  split
  · rfl
  · split <;> try rfl
    all_goals split <;> simp [cancel_control_registers]

theorem fold_control_registers (step : Connection → Nat → Connection)
    (preserved : ∀ state id, controlRegisters (step state id) = controlRegisters state)
    (ids : List Nat) (state : Connection) :
    controlRegisters (ids.foldl step state) = controlRegisters state := by
  induction ids generalizing state with
  | nil => rfl
  | cons id rest ih => rw [List.foldl_cons, ih, preserved]

def expectedControlRegisters (state : Connection) (frame : Frame) :=
  match frame with
  | .settings settings => controlRegisters { state with peerSettings := settingsValues settings, settingsReceived := true }
  | .goaway bound => controlRegisters { state with peerGoaway := some bound }
  | .maxPushId push => controlRegisters { state with peerMaximumPush := some push }
  | _ => controlRegisters state

/-- Every nonclosing control transition updates exactly the registers
specified by its frame. In particular, GOAWAY's row/push cancellation folds
cannot change a negotiated setting or push limit. -/
theorem control_success_registers (c : Config) (state : Connection) (id : Nat) (row : Stream)
    (frame : Frame) (duplicates : Bool)
    (alive : (controlFrame c state id row frame duplicates).closed = false) :
    controlRegisters (controlFrame c state id row frame duplicates) = expectedControlRegisters state frame := by
  cases frame <;> unfold controlFrame at alive ⊢ <;> simp only at alive ⊢
  all_goals try simp only [receiveUnknown] at alive ⊢
  all_goals split_ifs at alive ⊢
  all_goals try simp only [connectionError, emit, Bool.true_eq_false] at alive
  all_goals try rfl
  all_goals try simp only [control_registers_emit]
  all_goals first
    | (rw [fold_control_registers (fun next push => if _ ≤ push then rejectPush c next push else next)
          (by intro next push; split <;> simp [reject_control_registers])]
       exact fold_control_registers _ (goaway_control_registers c · _ ·) _ _)
    | exact fold_control_registers _ (goaway_control_registers c · _ ·) _ _
    | (split <;> simp only [cancel_control_registers, control_registers_push, expectedControlRegisters])

/-- A normalized relation avoids pretending that the engine retains
unknown SETTINGS entries or their duplicate ordering. On an accepted SETTINGS
frame the protocol keeps the original list, while the engine keeps its values. -/
def ControlSuccessor (c : Config) (before after : Connection) (frame : Frame)
    (connection : Http3Spec.ConnState) : Prop :=
  connection.role = c.role ∧ connection.lastGoaway = after.peerGoaway ∧
  connection.maxPushId = (if c.role = .server then after.peerMaximumPush else after.sentMaximumPush) ∧
  connection.promised = (settingsMeaning c before).promised ∧ after.pushCount = before.pushCount ∧
  match frame with
  | .settings settings => connection.peerSettings = some settings ∧
      after.peerSettings = settingsValues settings ∧ after.settingsReceived = true
  | _ => connection.peerSettings = (settingsMeaning c before).peerSettings ∧
      after.peerSettings = before.peerSettings ∧ after.settingsReceived = before.settingsReceived

theorem control_successor_projection (c : Config) (state : Connection) (id : Nat) (row : Stream)
    (frame : Frame) (duplicates : Bool) (raw : Http3Spec.RawFrame) (limits : Qpack.Limits)
    (parsed : decodePeerFrame limits c state row raw = .ok frame)
    (alive : (controlFrame c state id row frame duplicates).closed = false) :
    ControlSuccessor c state (controlFrame c state id row frame duplicates) frame
      (Http3Spec.controlFrame (settingsMeaning c state) row.settingsSeen raw).next.1 := by
  have registers := control_success_registers c state id row frame duplicates alive
  have payload := decoded_frame_payload limits c state row raw frame parsed
  cases frame with
  | data bytes | headers sec | pushPromise push sec =>
    simp only [controlFrame] at alive
    split_ifs at alive <;> simp [connectionError, emit] at alive
  | settings settings =>
    have seen : row.settingsSeen = false := by
      cases value : row.settingsSeen
      · rfl
      · simp [controlFrame, value, connectionError, emit] at alive
    simp only [expectedControlRegisters, controlRegisters, Prod.mk.injEq] at registers
    rcases registers with ⟨goaway, maximum, sent, values, received, count⟩
    change (Http3Spec.checkPayload raw).frame = some (.settings settings) at payload
    simp [ControlSuccessor, Http3Spec.controlFrame, payload, seen, settingsMeaning, controlMeaning,
      goaway, maximum, sent, values, received, count]
  | goaway bound =>
    simp only [expectedControlRegisters, controlRegisters, Prod.mk.injEq] at registers
    rcases registers with ⟨goaway, maximum, sent, values, received, count⟩
    change (Http3Spec.checkPayload raw).frame = some (.goaway bound) at payload
    simp [ControlSuccessor, Http3Spec.controlFrame, payload, settingsMeaning, controlMeaning,
      goaway, maximum, sent, values, received, count]
  | maxPushId push =>
    have server : c.role = .server := by
      cases role : c.role
      · simp [controlFrame, role, connectionError, emit] at alive
        split_ifs at alive
      · rfl
    simp only [expectedControlRegisters, controlRegisters, Prod.mk.injEq] at registers
    rcases registers with ⟨goaway, maximum, sent, values, received, count⟩
    change (Http3Spec.checkPayload raw).frame = some (.maxPushId push) at payload
    simp [ControlSuccessor, Http3Spec.controlFrame, payload, settingsMeaning, controlMeaning,
      server, goaway, maximum, values, received, count]
  | cancelPush push =>
    simp only [expectedControlRegisters, controlRegisters, Prod.mk.injEq] at registers
    rcases registers with ⟨goaway, maximum, sent, values, received, count⟩
    change (Http3Spec.checkPayload raw).frame = some (.cancelPush push) at payload
    simp [ControlSuccessor, Http3Spec.controlFrame, payload, settingsMeaning, controlMeaning,
      goaway, maximum, sent, values, received, count]
  | unknown kind bytes =>
    have seen : row.settingsSeen = true := by
      cases value : row.settingsSeen
      · simp [controlFrame, value, connectionError, emit] at alive
      · rfl
    have unknown : UnknownFrame kind := by
      by_contra invalid
      simp [controlFrame, seen, invalid, connectionError, emit] at alive
    have wire : raw = ⟨kind, bytes⟩ := by cases raw; simp_all [PayloadMatches]
    rw [wire, seen, (unknown_control_allowed (settingsMeaning c state) kind bytes unknown).2]
    simp only [expectedControlRegisters, controlRegisters, Prod.mk.injEq] at registers
    rcases registers with ⟨goaway, maximum, sent, values, received, count⟩
    simp [ControlSuccessor, settingsMeaning, controlMeaning, goaway, maximum, sent, values, received, count]

/-- The accepted control branch carries its normalized connection-state
successor in addition to full protocol permission. Error branches retain the
concrete terminal effect from ControlProtocolRefines. -/
def ControlStateProtocolRefines (c : Config) (before after : Connection) (row : Stream)
    (frame : Frame) (raw : Http3Spec.RawFrame) : Prop :=
  ControlProtocolRefines c before after row raw ∧
    (after.closed = false → ControlSuccessor c before after frame
      (Http3Spec.step (settingsMeaning c before) (.control row.settingsSeen) (.frame raw [])).next.1)

theorem control_full_connection (connection : Http3Spec.ConnState) (seen : Bool) (raw : Http3Spec.RawFrame) :
    (Http3Spec.step connection (.control seen) (.frame raw [])).next.1 =
      (Http3Spec.controlFrame connection seen raw).next.1 := by
  rw [Http3Spec.step_checked_stream _ _ (.frame raw []) trivial]
  rfl

theorem run_control_state_protocol_refines {c : Config} {negotiated : Negotiated}
    (negotiation : NegotiatedValid c negotiated) {events : List Event} {state : Connection}
    (execution : Run c (initial c negotiated) events state)
    (id : Nat) (row : Stream) (raw : Http3Spec.RawFrame) (limits : Qpack.Limits) (frame : Frame)
    (duplicates excess recover : Bool) (found : state.streams id = some row)
    (reading : row.receivingOpen = true) (control : row.kind = .control) (bounded : VarInt raw.type)
    (parsed : decodePeerFrame limits c state row raw = .ok frame) :
    ControlStateProtocolRefines c state (receiveFrame c state id frame duplicates excess recover) row frame raw := by
  refine ⟨control_protocol_refines (run_control_frame_refines negotiation execution id row raw limits frame
    duplicates excess recover found reading control bounded parsed), ?_⟩
  rw [receive_control_dispatch c state id row frame duplicates excess recover found reading control]
  intro alive
  rw [control_full_connection]
  exact control_successor_projection c state id row frame duplicates raw limits parsed alive

#print axioms control_success_registers
#print axioms control_successor_projection
#print axioms run_control_state_protocol_refines

end Http3Engine.Refinement
