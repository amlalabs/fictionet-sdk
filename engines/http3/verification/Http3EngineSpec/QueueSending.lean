import Http3EngineSpec.QueueState

/-! Local admission preserves queued protocol encodings, including the
first peer SETTINGS transition from zero dynamic-table capacity. -/

namespace Http3Engine

theorem encodesFields_fits_at {c : Config} {state : Connection} {id maximum : Nat}
    {fields : List FieldLine} {sec : Section} (encoded : EncodesFields c state id fields sec)
    (compatible : state.peerSettings.table = maximum ∨ state.peerSettings.table = 0) :
    SectionFits maximum sec 0 := by
  rcases compatible with rfl | zero
  · exact encoded.2.1
  · exact sectionFits_zero_capacity (encodesFields_zero_required zero encoded) encoded.2.1

theorem afterSendSection_settings (c : Config) (state : Connection) (id : Nat) (sec : Section) :
    (afterSendSection c state id sec).peerSettings = state.peerSettings := by
  unfold afterSendSection
  split
  · rfl
  · split <;> rfl

theorem EncodingState.controlDefault {state : Connection} (valid : EncodingState state) :
    VarInt (state.localControl.getD 0) := by
  cases found : state.localControl with
  | none => unfold VarInt; decide
  | some id => exact valid.control id found

theorem EncodingState.encoderDefault {state : Connection} (valid : EncodingState state) :
    VarInt (state.localEncoder.getD 0) := by
  cases found : state.localEncoder with
  | none => unfold VarInt; decide
  | some id => exact valid.encoder id found

theorem EncodingState.sendRequest {state : Connection} (valid : EncodingState state)
    {c : Config} {id : Nat} {target : Target} {fields : List FieldLine} {sec : Section}
    {overrideLimit : Bool} (admitted : CanRequest c state id target fields sec overrideLimit) :
    EncodingState (sendRequest c state id target fields sec) := by
  have stream := admitted.2.2.2.2.1
  have encoded := admitted.2.2.2.2.2.2.2.2.2.2.2.2.1
  have base : EncodingState { state with availableBidi := none } :=
    { valid with bidi := by simp }
  unfold Http3Engine.sendRequest
  apply EncodingState.emit ((base.putStream id _ stream).afterSendSection c id sec)
  intro maximum compatible out member
  simp only [List.mem_singleton] at member
  subst out
  exact encodable_headers (encodesFields_fits_at encoded (by
    simpa only [afterSendSection_settings, Http3Engine.putStream] using compatible)) stream

theorem EncodingState.headersOutput {state : Connection} (valid : EncodingState state)
    {c : Config} {id : Nat} {fields : List FieldLine} {sec : Section}
    (encoded : EncodesFields c state id fields sec) (stream : VarInt id)
    (row : Stream) (upper : List Upper) :
    EncodingState (Http3Engine.emit (Http3Engine.afterSendSection c (Http3Engine.putStream state id row) id sec)
      [.frame id (.headers sec)] upper) := by
  apply EncodingState.emit ((valid.putStream id row stream).afterSendSection c id sec)
  intro maximum compatible out member
  simp only [List.mem_singleton] at member
  subst out
  exact encodable_headers (encodesFields_fits_at encoded (by
    simpa only [afterSendSection_settings, Http3Engine.putStream] using compatible)) stream

theorem EncodingState.sendHeaders {state next : Connection} (valid : EncodingState state)
    {c : Config} {id : Nat} {fields : List FieldLine} {sec : Section} {overrideLimit : Bool}
    (admitted : sendHeaders c state id fields sec overrideLimit = some next) : EncodingState next := by
  classical
  cases found : state.streams id with
  | none => simp [Http3Engine.sendHeaders, found] at admitted
  | some row =>
    have stream := valid.streams id row found
    have encoded : EncodesFields c state id fields sec := by
      by_contra missing
      simp [Http3Engine.sendHeaders, found, missing] at admitted
    simp only [Http3Engine.sendHeaders, found, Option.bind_eq_bind, Option.bind_some] at admitted
    split at admitted
    · cases admitted
    · cases phase : row.sending.phase with
      | initial =>
        simp only [phase] at admitted
        split at admitted
        · cases admitted
        · cases parsed : (values fields ":status").head?.bind decimal with
          | none => simp [parsed] at admitted
          | some status =>
            simp only [parsed, Option.bind_some] at admitted
            split at admitted
            · cases admitted
            · split at admitted
              · cases admitted
              · cases admitted
                exact valid.headersOutput encoded stream _ _
      | body =>
        simp only [phase] at admitted
        split at admitted
        · cases admitted
        · split at admitted
          · cases admitted
          · cases admitted
            exact valid.headersOutput encoded stream _ _
      | trailers | finished | abandoned => simp [phase] at admitted

theorem EncodingState.sendData {state next : Connection} (valid : EncodingState state)
    {c : Config} {id : Nat} {bytes : Bytes}
    (admitted : sendData c state id bytes = some next) : EncodingState next := by
  classical
  have encoded := admitted
  unfold Http3Engine.sendData at admitted
  split at admitted
  · cases admitted
  · cases found : state.streams id with
    | none => simp [found] at admitted
    | some row =>
      have stream := valid.streams id row found
      simp only [found, Option.bind_eq_bind, Option.bind_some] at admitted
      split at admitted
      · cases admitted
      · split at admitted
        · cases admitted
        · cases admitted
          apply EncodingState.emit (valid.putStream id _ stream)
          intro maximum _ out member
          simp only [List.mem_singleton] at member
          subst out
          exact encodable_data encoded maximum stream

theorem EncodingState.finishSending {state next : Connection} (valid : EncodingState state)
    {c : Config} {id : Nat} {expected : Bool}
    (admitted : finishSending c state id expected = some next) : EncodingState next := by
  classical
  cases found : state.streams id with
  | none => simp [Http3Engine.finishSending, found] at admitted
  | some row =>
    have stream := valid.streams id row found
    simp only [Http3Engine.finishSending, found, Option.bind_eq_bind, Option.bind_some] at admitted
    split at admitted
    · cases admitted
    · cases admitted
      apply EncodingState.emit
      · split
        · split
          · exact valid.putStream id _ stream
          · rename_i pushRow pushFound
            apply EncodingState.putPush (valid.putStream id _ stream)
            · exact (valid.pushes _ pushRow pushFound).1
            · exact (valid.pushes _ pushRow pushFound).2
        · exact valid.putStream id _ stream
      · intro maximum _ out member
        simp only [List.mem_singleton] at member
        subst out
        exact encodable_finish maximum id stream

theorem EncodingState.openPush {state : Connection} (valid : EncodingState state)
    {c : Config} {id push : Nat} (admitted : CanOpenPush c state id push) :
    EncodingState (openPush state id push) := by
  obtain ⟨_, _, stream, _, _, row, found, _⟩ := admitted
  have pid := (valid.pushes push row found).1
  have updated := valid.putPush push { row with stream := some id } pid
    (by intro other equal; cases equal; exact stream)
  have base : EncodingState { Http3Engine.putPush state push { row with stream := some id } with
      availableUni := none } := { updated with uni := by simp }
  simp only [Http3Engine.openPush, found, Option.getD_some]
  apply EncodingState.emit (base.putStream id _ stream)
  intro maximum _ out member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact encodable_prefix maximum id 1 stream (by unfold VarInt; decide)
  · exact encodable_push_header maximum id push stream pid

theorem encodable_promise_at {c : Config} {state : Connection} {parent push maximum : Nat}
    {fields : List FieldLine} {sec : Section} {overrideLimit : Bool}
    (admitted : CanPromise c state parent push fields sec overrideLimit) (stream : VarInt parent)
    (compatible : state.peerSettings.table = maximum ∨ state.peerSettings.table = 0) :
    LowerEncodable maximum (.frame parent (.pushPromise push sec)) := by
  have old := encodable_promise admitted stream
  rcases compatible with rfl | empty
  · exact old
  · have zero := encodesFields_zero_required empty admitted.2.2.2.2.2.2.2.2.2.1
    obtain ⟨operands, value, wireFrame, wire, ⟨fieldsBytes, octets, rfl⟩, framing, output⟩ := old
    refine ⟨operands, value, .pushPromise push fieldsBytes, wire, ⟨fieldsBytes, ?_, rfl⟩,
      framing, output⟩
    obtain ⟨header, body, encoded, represented, joined⟩ := octets
    exact ⟨header, body, by
      simpa [Qpack.PrefixOctets, zero, Qpack.encodeRequiredInsertCount] using encoded,
      represented, joined⟩

theorem EncodingState.sendPromise {state : Connection} (valid : EncodingState state)
    {c : Config} {parent push : Nat} {fields : List FieldLine} {sec : Section} {overrideLimit : Bool}
    (admitted : CanPromise c state parent push fields sec overrideLimit) :
    EncodingState (sendPromise c state parent push fields sec) := by
  obtain ⟨row, found, _⟩ := admitted.2.2.2.2.1
  have stream := valid.streams parent row found
  have pid := admitted.2.2.2.2.2.1
  have oldStreams := valid.pushDefault push { firstSeen := state.now } rfl
  have updated := valid.putPush push
    { (state.pushes push).getD { firstSeen := state.now } with fields := some fields, usable := true }
    pid oldStreams
  unfold Http3Engine.sendPromise
  apply EncodingState.emit (EncodingState.afterSendSection (by exact { updated with }) c parent sec)
  intro maximum compatible out member
  simp only [List.mem_singleton] at member
  subst out
  exact encodable_promise_at admitted stream (by
    simpa only [afterSendSection_settings, Http3Engine.putPush] using compatible)

theorem EncodingState.increasePush {state : Connection} (valid : EncodingState state)
    {c : Config} {push : Nat} (admitted : CanIncreasePush c state push) :
    EncodingState (increasePush state push) := by
  unfold Http3Engine.increasePush
  apply EncodingState.emit (by exact { valid with })
  intro maximum _ out member
  simp only [List.mem_singleton] at member
  subst out
  exact encodable_max_push maximum _ push valid.controlDefault admitted.2.2.1

theorem EncodingState.cancelPush {state : Connection} (valid : EncodingState state)
    {c : Config} {push : Nat} (admitted : CanCancelPush c state push) :
    EncodingState (cancelPush c state push) := by
  obtain ⟨_, row, found, _⟩ := admitted
  have ids := valid.pushes push row found
  have updated := valid.putPush push { row with cancelled := true } ids.1 ids.2
  have announced : EncodingState (Http3Engine.emit (Http3Engine.putPush state push { row with cancelled := true })
      [.frame (state.localControl.getD 0) (.cancelPush push)] []) := by
    apply updated.emit
    intro maximum _ out member
    simp only [List.mem_singleton] at member
    subst out
    exact encodable_cancel_push maximum _ push valid.controlDefault ids.1
  simp only [Http3Engine.cancelPush, found, Option.getD_some]
  split
  · exact announced
  · exact announced.cancelStream c _ .requestCancelled false (by
      unfold VarInt Error.code Http3Spec.H3Error.code; decide)

theorem EncodingState.sendGoaway {state : Connection} (valid : EncodingState state)
    {c : Config} {bound : Nat} (admitted : CanGoaway c state bound) :
    EncodingState (sendGoaway c state bound) := by
  classical
  have announced : EncodingState (Http3Engine.emitControl { state with sentGoaway := some bound } (.goaway bound)) :=
    EncodingState.emitControl (by exact { valid with }) _
      (fun maximum id stream => encodable_goaway maximum id bound stream admitted.2.1)
  unfold Http3Engine.sendGoaway
  split
  · apply announced.fold
    intro next push holds
    split
    · exact holds.rejectPush c push
    · exact holds
  · apply announced.fold
    intro next id holds
    split
    · split
      · exact holds.cancelStream c id .requestRejected true (by
          unfold VarInt Error.code Http3Spec.H3Error.code; decide)
      · exact holds
    · exact holds

theorem EncodingState.stopReading {state next : Connection} (valid : EncodingState state)
    {c : Config} {id : Nat} (admitted : stopReading c state id = some next) : EncodingState next := by
  cases found : state.streams id with
  | none => simp [Http3Engine.stopReading, found] at admitted
  | some row =>
    have stream := valid.streams id row found
    simp only [Http3Engine.stopReading, found, Option.bind_eq_bind, Option.bind_some] at admitted
    split at admitted
    · cases admitted
    · cases admitted
      apply EncodingState.emit ((valid.putStream id _ stream).abandon c id)
      intro maximum _ out member
      simp only [List.mem_singleton] at member
      subst out
      exact encodable_stop maximum id .noError stream (by
        unfold VarInt Error.code Http3Spec.H3Error.code; decide)

theorem EncodingState.encodeInstruction {state : Connection} (valid : EncodingState state)
    (instruction : EncoderInstr) (table : Table) :
    EncodingState (encodeInstruction state instruction table) := by
  unfold Http3Engine.encodeInstruction
  apply EncodingState.emit (by exact { valid with })
  intro maximum _ out member
  simp only [List.mem_singleton] at member
  subst out
  exact encodable_encoder maximum _ instruction valid.encoderDefault

theorem EncodingState.sendUnknown {state : Connection} (valid : EncodingState state)
    {id kind : Nat} {bytes : Bytes} (admitted : CanSendUnknown state id kind bytes) :
    EncodingState (Http3Engine.emit state [.frame id (.unknown kind bytes)] []) := by
  obtain ⟨row, found, _⟩ := admitted.2.2
  have stream := valid.streams id row found
  apply valid.emit
  intro maximum _ out member
  simp only [List.mem_singleton] at member
  subst out
  exact encodable_unknown admitted maximum stream

theorem EncodingState.openUnknown {state : Connection} (valid : EncodingState state)
    {c : Config} {id kind : Nat} {bytes : Bytes} {error : Option Error}
    (admitted : CanOpenUnknown c state id kind error) :
    EncodingState (openUnknown state id kind bytes error) := by
  obtain ⟨_, _, stream, _, type, _, errors⟩ := admitted
  have base : EncodingState { state with availableUni := none } := { valid with uni := by simp }
  unfold Http3Engine.openUnknown
  apply EncodingState.emit (base.putStream id _ stream)
  intro maximum _ out member
  rcases List.mem_append.mp member with first | ending
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at first
    rcases first with rfl | rfl
    · exact encodable_prefix maximum id kind stream type
    · exact ⟨stream, some (id, bytes), rfl⟩
  · cases present : error with
    | none =>
      simp only [present, List.mem_singleton] at ending
      subst out
      exact encodable_finish maximum id stream
    | some code =>
      simp only [present, List.mem_singleton] at ending
      subst out
      apply encodable_reset maximum id code stream
      rcases errors code present with rfl | ⟨number, rfl, bound, _⟩
      · unfold VarInt Error.code Http3Spec.H3Error.code; decide
      · exact bound

#print axioms EncodingState.sendRequest
#print axioms EncodingState.sendHeaders
#print axioms EncodingState.sendData
#print axioms EncodingState.finishSending
#print axioms EncodingState.openPush
#print axioms EncodingState.sendPromise
#print axioms EncodingState.increasePush
#print axioms EncodingState.cancelPush
#print axioms EncodingState.sendGoaway
#print axioms EncodingState.stopReading
#print axioms EncodingState.encodeInstruction
#print axioms EncodingState.openUnknown

end Http3Engine
