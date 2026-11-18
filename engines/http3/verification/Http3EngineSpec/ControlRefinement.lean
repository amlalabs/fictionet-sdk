import Http3EngineSpec.InputRefinement

/-! Control-frame choices are checked against the protocol's stateful
verdict, including missing SETTINGS and monotone GOAWAY/push limits.
RFC 9114 sections 5.2, 6.2.1 and 7.2.3–7.2.7. -/

namespace Http3Engine.Refinement

/-- The connection fields read by the scalar control rules. The server's
sequential push counter records promised IDs even after live rows retire;
these rules inspect IDs only, not the promised request fields. -/
def controlMeaning (c : Config) (state : Connection) : Http3Spec.ConnState :=
  { role := c.role, lastGoaway := state.peerGoaway
    maxPushId := if c.role = .server then state.peerMaximumPush else state.sentMaximumPush
    promised := (List.range state.pushCount).map (fun id => (id, [])) }

/-- A control frame either continues without closing the connection, or
emits the same connection error that the protocol verdict permits. -/
def ControlRefines (before after : Connection) (verdict : Http3Spec.Verdict) : Prop :=
  (Http3Spec.Allowed verdict .ok ∧ after.closed = before.closed) ∨
  (∃ error protocolError, Http3Spec.Allowed verdict (.connError protocolError) ∧
    error.code = protocolError.code ∧ after = connectionError before error) ∨
  (Http3Spec.ResourceLimitClose verdict .excessiveLoad ∧
    after = connectionError before .excessiveLoad)

theorem abandon_closed (c : Config) (state : Connection) (id : Nat) :
    (abandon c state id).closed = state.closed := by
  unfold abandon
  split
  · rfl
  · split <;> rfl

theorem cancel_closed (c : Config) (state : Connection) (id : Nat) (error : Error) (known : Bool) :
    (cancelStream c state id error known).closed = state.closed := by
  classical
  unfold cancelStream
  split
  · rfl
  · simp only [emit]
    split
    · split <;> simp [putPush, abandon_closed, putStream]
    all_goals simp [abandon_closed, putStream]

theorem emit_control_closed (state : Connection) (frame : Frame) :
    (emitControl state frame).closed = state.closed := by
  unfold emitControl
  split <;> rfl

theorem reject_push_closed (c : Config) (state : Connection) (push : Nat) :
    (rejectPush c state push).closed = state.closed := by
  unfold rejectPush
  split
  · rfl
  · split
    · rfl
    · split
      all_goals split <;> simp [cancel_closed, emit_control_closed, putPush]

theorem goaway_stream_closed (c : Config) (state : Connection) (bound id : Nat) :
    (goawayStream c state bound id).closed = state.closed := by
  unfold goawayStream
  split
  · rfl
  · split <;> try rfl
    all_goals split <;> simp [cancel_closed]

theorem fold_closed (step : Connection → Nat → Connection)
    (preserved : ∀ state id, (step state id).closed = state.closed)
    (ids : List Nat) (state : Connection) : (ids.foldl step state).closed = state.closed := by
  induction ids generalizing state with
  | nil => rfl
  | cons id rest ih => rw [List.foldl_cons, ih, preserved]

theorem promised_count (count value : Nat) :
    ((List.range count).map (fun id => (id, ([] : Http3Spec.FieldList)))).any
      (fun promise => promise.1 == value) = decide (value < count) := by
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_true]

theorem maximum_push_allows (maximum : Option Nat) (value : Nat) :
    (∃ bound, maximum = some bound ∧ value ≤ bound) ↔
      Http3Spec.beyondMaxPushId maximum value = false := by
  cases maximum <;> simp [Http3Spec.beyondMaxPushId]

theorem goaway_protocol (c : Config) (state : Connection) (id : Nat) (row : Stream)
    (value : Nat) (duplicates : Bool) (raw : Http3Spec.RawFrame)
    (wire : VarInt value) (type : raw.type = Http3Spec.FrameType.goaway)
    (payload : Http3Spec.checkPayload raw = { frame := some (.goaway value) }) :
    ControlRefines state (controlFrame c state id row (.goaway value) duplicates)
      (Http3Spec.controlFrame (controlMeaning c state) row.settingsSeen raw) := by
  classical
  cases seen : row.settingsSeen with
  | false =>
    refine Or.inr (Or.inl ?_)
    refine ⟨.missingSettings, .missingSettings, ?_, rfl, ?_⟩
    · simp [Http3Spec.Allowed, Http3Spec.controlFrame, payload, type,
        controlMeaning, Http3Spec.FrameType.goaway, Http3Spec.FrameType.settings,
        Http3Spec.FrameType.data, Http3Spec.FrameType.headers, Http3Spec.FrameType.pushPromise,
        Http3Spec.FrameType.maxPushId, Http3Spec.errIf]
    · simp [controlFrame, seen]
  | true =>
    by_cases invalid : (c.role = .client ∧ value % 4 ≠ 0) ∨
        ∃ old, state.peerGoaway = some old ∧ old < value
    · refine Or.inr (Or.inl ?_)
      refine ⟨.id, .idError, ?_, rfl, ?_⟩
      · cases role : c.role <;> cases old : state.peerGoaway <;>
          simp_all [Http3Spec.Allowed, Http3Spec.controlFrame, 
            controlMeaning, Http3Spec.FrameType.goaway, Http3Spec.FrameType.settings,
            Http3Spec.FrameType.data, Http3Spec.FrameType.headers, Http3Spec.FrameType.pushPromise,
            Http3Spec.FrameType.maxPushId, Http3Spec.errIf, Http3Spec.isClientBidi]
      · simp [controlFrame, seen, wire, invalid]
    · apply Or.inl
      constructor
      · cases role : c.role <;> cases old : state.peerGoaway <;>
          simp_all [Http3Spec.Allowed, Http3Spec.controlFrame, 
            controlMeaning, Http3Spec.FrameType.goaway, Http3Spec.FrameType.settings,
            Http3Spec.FrameType.data, Http3Spec.FrameType.headers, Http3Spec.FrameType.pushPromise,
            Http3Spec.FrameType.maxPushId, Http3Spec.errIf, Http3Spec.isClientBidi]
      · simp only [controlFrame, seen, Bool.true_eq_false, false_and, ite_false, wire,
          not_true_eq_false, false_or, invalid, emit]
        split
        · rw [fold_closed (fun next push => if value ≤ push then rejectPush c next push else next)
            (by intro next push; split <;> simp [reject_push_closed])]
          exact fold_closed _ (goaway_stream_closed c · value ·) _ _
        · exact fold_closed _ (goaway_stream_closed c · value ·) _ _

theorem max_push_protocol (c : Config) (state : Connection) (id : Nat) (row : Stream)
    (value : Nat) (duplicates : Bool) (raw : Http3Spec.RawFrame)
    (wire : VarInt value) (type : raw.type = Http3Spec.FrameType.maxPushId)
    (payload : Http3Spec.checkPayload raw = { frame := some (.maxPushId value) }) :
    ControlRefines state (controlFrame c state id row (.maxPushId value) duplicates)
      (Http3Spec.controlFrame (controlMeaning c state) row.settingsSeen raw) := by
  classical
  cases seen : row.settingsSeen with
  | false =>
    refine Or.inr (Or.inl ?_)
    refine ⟨.missingSettings, .missingSettings, ?_, rfl, ?_⟩
    · simp [Http3Spec.Allowed, Http3Spec.controlFrame, payload, type,
        controlMeaning, Http3Spec.FrameType.settings,
        Http3Spec.FrameType.data, Http3Spec.FrameType.headers, Http3Spec.FrameType.pushPromise,
        Http3Spec.FrameType.maxPushId, Http3Spec.errIf]
    · simp [controlFrame, seen]
  | true =>
    cases role : c.role with
    | client =>
      refine Or.inr (Or.inl ?_)
      refine ⟨.frameUnexpected, .frameUnexpected, ?_, rfl, ?_⟩
      · simp [Http3Spec.Allowed, Http3Spec.controlFrame, payload, type,
          controlMeaning, role, Http3Spec.FrameType.settings,
          Http3Spec.FrameType.data, Http3Spec.FrameType.headers, Http3Spec.FrameType.pushPromise,
          Http3Spec.FrameType.maxPushId, Http3Spec.errIf]
      · simp [controlFrame, seen, role]
    | server =>
      by_cases invalid : ∃ old, state.peerMaximumPush = some old ∧ value < old
      · refine Or.inr (Or.inl ?_)
        refine ⟨.id, .idError, ?_, rfl, ?_⟩
        · cases maximum : state.peerMaximumPush <;>
            simp_all [Http3Spec.Allowed, Http3Spec.controlFrame, 
              controlMeaning, Http3Spec.FrameType.settings,
              Http3Spec.FrameType.data, Http3Spec.FrameType.headers, Http3Spec.FrameType.pushPromise,
              Http3Spec.FrameType.maxPushId, Http3Spec.errIf]
        · simp [controlFrame, seen, role, wire, invalid]
      · apply Or.inl
        constructor
        · cases maximum : state.peerMaximumPush <;>
            simp_all [Http3Spec.Allowed, Http3Spec.controlFrame, 
              controlMeaning, Http3Spec.FrameType.settings,
              Http3Spec.FrameType.data, Http3Spec.FrameType.headers, Http3Spec.FrameType.pushPromise,
              Http3Spec.FrameType.maxPushId, Http3Spec.errIf]
        · simp [controlFrame, seen, role, wire, invalid]

theorem cancel_push_protocol (c : Config) (state : Connection) (id : Nat) (row : Stream)
    (value : Nat) (duplicates : Bool) (raw : Http3Spec.RawFrame)
    (wire : VarInt value) (type : raw.type = Http3Spec.FrameType.cancelPush)
    (payload : Http3Spec.checkPayload raw = { frame := some (.cancelPush value) }) :
    ControlRefines state (controlFrame c state id row (.cancelPush value) duplicates)
      (Http3Spec.controlFrame (controlMeaning c state) row.settingsSeen raw) := by
  classical
  cases seen : row.settingsSeen with
  | false =>
    refine Or.inr (Or.inl ?_)
    refine ⟨.missingSettings, .missingSettings, ?_, rfl, ?_⟩
    · simp [Http3Spec.Allowed, Http3Spec.controlFrame, payload, type,
        controlMeaning, Http3Spec.FrameType.cancelPush, Http3Spec.FrameType.settings,
        Http3Spec.FrameType.data, Http3Spec.FrameType.headers, Http3Spec.FrameType.pushPromise,
        Http3Spec.FrameType.maxPushId, Http3Spec.errIf]
    · simp [controlFrame, seen]
  | true =>
    let maximum := if c.role = .server then state.peerMaximumPush else state.sentMaximumPush
    by_cases permitted : ∃ bound, maximum = some bound ∧ value ≤ bound
    · have beyond := (maximum_push_allows maximum value).mp permitted
      dsimp [maximum] at permitted beyond
      by_cases unpromised : c.role = .server ∧ state.pushCount ≤ value
      · refine Or.inr (Or.inl ?_)
        refine ⟨.id, .idError, ?_, rfl, ?_⟩
        · simp [Http3Spec.Allowed, Http3Spec.controlFrame, payload, type,
            controlMeaning, unpromised.1, unpromised.2,
            Http3Spec.FrameType.cancelPush, Http3Spec.FrameType.settings,
            Http3Spec.FrameType.data, Http3Spec.FrameType.headers, Http3Spec.FrameType.pushPromise,
            Http3Spec.FrameType.maxPushId, Http3Spec.errIf]
          right
          intro x hx
          omega
        · simp [controlFrame, seen, wire, unpromised]
      · apply Or.inl
        constructor
        · cases role : c.role <;>
            simp_all [Http3Spec.Allowed, Http3Spec.controlFrame, 
              controlMeaning, 
              Http3Spec.FrameType.cancelPush, Http3Spec.FrameType.settings,
              Http3Spec.FrameType.data, Http3Spec.FrameType.headers, Http3Spec.FrameType.pushPromise,
              Http3Spec.FrameType.maxPushId, Http3Spec.errIf]
        · simp only [controlFrame, seen, Bool.true_eq_false, false_and, ite_false,
            wire, not_true_eq_false, false_or, permitted, unpromised]
          split
          · rfl
          · split <;> simp [putPush, cancel_closed]
    · have beyond : Http3Spec.beyondMaxPushId maximum value = true := by
        have notFalse : Http3Spec.beyondMaxPushId maximum value ≠ false :=
          fun no => permitted ((maximum_push_allows maximum value).mpr no)
        exact Bool.eq_true_of_not_eq_false notFalse
      dsimp [maximum] at permitted
      refine Or.inr (Or.inl ?_)
      refine ⟨.id, .idError, ?_, rfl, ?_⟩
      · simp [Http3Spec.Allowed, Http3Spec.controlFrame, payload, type,
          controlMeaning, show Http3Spec.beyondMaxPushId
            (if c.role = .server then state.peerMaximumPush else state.sentMaximumPush) value = true from beyond,
          Http3Spec.FrameType.cancelPush, Http3Spec.FrameType.settings,
          Http3Spec.FrameType.data, Http3Spec.FrameType.headers, Http3Spec.FrameType.pushPromise,
          Http3Spec.FrameType.maxPushId, Http3Spec.errIf]
      · simp only [controlFrame, seen, Bool.true_eq_false, false_and, ite_false, wire,
          not_true_eq_false, false_or, permitted, not_false_eq_true, ite_true]

#print axioms goaway_protocol
#print axioms max_push_protocol
#print axioms cancel_push_protocol

end Http3Engine.Refinement
