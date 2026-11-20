import Http3EngineSpec.ControlSentRun
import Http3EngineSpec.AbortSending
import Http3EngineSpec.ControlSettings
import Http3EngineSpec.PlacementRefinement
import Http3EngineSpec.WireParsing
import Http3EngineSpec.PushDirectionRun
import Http3EngineSpec.GrantControl
import Http3EngineSpec.PromiseSnapshot

/-! Frames and stream types this endpoint sends are accepted by the peer's
receiving rules (`Http3Spec.controlFrame`, `Http3Spec.step`) and meet the
protocol's own sending rules where those apply. RFC 9114 sections 5.2, 6.2,
6.2.1, 7.2.4, 7.2.6 to 7.2.8 and 9. -/

namespace Http3Engine.Refinement

def peerRole : Role → Role
  | .client => .server
  | .server => .client

/-- The peer's receiving connection state for what we send, built from our
own sent state: its last received GOAWAY is the one we sent, a server peer's
maximum push ID is the MAX_PUSH_ID we sent, a client peer's maximum is at
least the one we received from it, a server peer promised at least the
pushes we hold promises for, and a client peer whose 0-RTT we accepted
complied with the settings we remember for it (RFC 9114 sections 5.2,
7.2.3, 7.2.4.2 and 7.2.7). -/
noncomputable def peerControlView (c : Config) (state : Connection) : Http3Spec.ConnState :=
  { role := peerRole c.role
    lastGoaway := state.sentGoaway
    maxPushId := if c.role = .client then state.sentMaximumPush else state.peerMaximumPush
    promised := if c.role = .client then livePromises state else []
    zeroRttAccepted := if c.role = .server ∧ state.negotiated.earlyAccepted = true then
      some (settingsParameters (state.negotiated.remembered.getD {})) else none }

/-- Every wire encoding of the frame is accepted on the peer's control stream. -/
def PeerControlAccepts (view : Http3Spec.ConnState) (seen : Bool) (frame : Http3Spec.Frame) : Prop :=
  ∀ payload, Http3Spec.PayloadEncoding frame payload →
    Http3Spec.Allowed (Http3Spec.controlFrame view seen ⟨frame.type, payload⟩) .ok

/-- The message kind our sending direction carries on a request or push row. -/
def unknownMessageKind (c : Config) (row : Stream) : Http3Spec.MsgKind :=
  match row.kind with
  | .push _ => .push
  | _ => if c.role = .client then .request else .response

/-- Locally sent control frames, unknown frames and unknown stream types.

* `.opened` that opens the control stream: the stream starts with its type and
  SETTINGS, preceded only by epoch barriers, and the peer accepts SETTINGS as
  the first frame (sections 6.2.1, 7.2.4, 7.2.4.2).
* `.increasePush`: MAX_PUSH_ID on our control stream after SETTINGS, accepted
  by the peer, whose maximum push ID becomes our sent maximum (section 7.2.7).
* `.sendGoaway`: GOAWAY on our control stream after SETTINGS, accepted by the
  peer, whose last GOAWAY becomes our sent one (sections 5.2, 7.2.6).
* `.sendUnknown`: the frame type is a reserved one, so no extension is used
  without negotiation (`Http3Spec.CanSendExtensionFrame`); on our control
  stream after SETTINGS the peer ignores it; on a message stream the
  protocol's sending rule permits it, including inside a CONNECT tunnel, and
  every receiver message state ignores it (4.4, 7.2.8, 9).
* `.openUnknown`: the stream type is a reserved one, which the protocol lets
  us open with no peer support known, and the peer discards the stream
  without error (sections 6.2, 6.2.3, 9). -/
def LocalFrameRefines (c : Config) (before : Connection) (event : Event) (after : Connection) : Prop :=
  match event with
  | .opened _ id =>
      before.localControl = none → after.localControl = some id →
        (∃ barriers rest, after.lower = barriers ++ .prefix id 0 :: .frame id (.settings c.localSettings) :: rest ∧
          ∀ out ∈ barriers, out.epochBarrier = true) ∧
        ∀ payload, Http3Spec.SettingsEncoding c.localSettings payload →
          Http3Spec.Allowed (Http3Spec.controlFrame (peerControlView c before) false
            ⟨Http3Spec.FrameType.settings, payload⟩) .ok
  | .increasePush push =>
      ∃ id row, before.localControl = some id ∧ before.streams id = some row ∧ row.settingsSeen = true ∧
        after.lower = before.lower ++ [.frame id (.maxPushId push)] ∧
        PeerControlAccepts (peerControlView c before) row.settingsSeen (.maxPushId push) ∧
        ∀ payload, Http3Spec.PayloadEncoding (.maxPushId push) payload →
          (Http3Spec.controlFrame (peerControlView c before) row.settingsSeen
            ⟨Http3Spec.FrameType.maxPushId, payload⟩).next.1.maxPushId = (peerControlView c after).maxPushId
  | .sendGoaway bound =>
      ∃ id row added, before.localControl = some id ∧ before.streams id = some row ∧ row.settingsSeen = true ∧
        after.lower = before.lower ++ .frame id (.goaway bound) :: added ∧
        PeerControlAccepts (peerControlView c before) row.settingsSeen (.goaway bound) ∧
        ∀ payload, Http3Spec.PayloadEncoding (.goaway bound) payload →
          (Http3Spec.controlFrame (peerControlView c before) row.settingsSeen
            ⟨Http3Spec.FrameType.goaway, payload⟩).next.1.lastGoaway = (peerControlView c after).lastGoaway
  | .sendUnknown id kind bytes =>
      ∃ row, before.streams id = some row ∧ after.lower = before.lower ++ [.frame id (.unknown kind bytes)] ∧
        Http3Spec.isGrease kind = true ∧ Http3Spec.CanSendExtensionFrame kind false false ∧
        (row.kind = .control → row.settingsSeen = true ∧
          Http3Spec.Allowed (Http3Spec.controlFrame (peerControlView c before) row.settingsSeen ⟨kind, bytes⟩) .ok ∧
          (Http3Spec.controlFrame (peerControlView c before) row.settingsSeen ⟨kind, bytes⟩).next =
            (peerControlView c before, .control true)) ∧
        (row.kind ≠ .control →
          (∀ message : Http3Spec.MsgState, message.tunnel = row.tunnel →
            Http3Spec.CanSendMessageFrame { role := c.role } (unknownMessageKind c row) message
              (.unknown kind bytes) []) ∧
          ∀ connection messageKind message make,
            Http3Spec.Allowed (Http3Spec.decodedMessageFrame connection messageKind message false make
              ⟨kind, bytes⟩ [] false) .ok ∧
            (Http3Spec.decodedMessageFrame connection messageKind message false make
              ⟨kind, bytes⟩ [] false).next = (connection, make message))
  | .openUnknown id kind _ _ =>
      (∃ rest, after.lower = before.lower ++ .prefix id kind :: rest) ∧
      Http3Spec.isGrease kind = true ∧
      Http3Spec.CanOpenUnknownStream kind false false ∧
      ∀ connection, Http3Spec.Allowed (Http3Spec.step connection .awaitingType (.streamType kind)) .ok ∧
        (Http3Spec.step connection .awaitingType (.streamType kind)).next.2 = .discarded
  | _ => True

private theorem scalar_payload {value : Nat} {payload : Bytes}
    (encoded : Http3Spec.VarintEncoding value payload) :
    Http3Spec.exactlyOneVarint payload = some value := by
  have parsed := Http3Spec.varint_encoding_reads encoded []
  simp only [List.append_nil] at parsed
  simp [Http3Spec.exactlyOneVarint, parsed]

theorem max_push_accepted {c : Config} {state : Connection} {push : Nat}
    (admitted : CanIncreasePush c state push) :
    PeerControlAccepts (peerControlView c state) true (.maxPushId push) ∧
    ∀ payload, Http3Spec.PayloadEncoding (.maxPushId push) payload →
      (Http3Spec.controlFrame (peerControlView c state) true
        ⟨Http3Spec.FrameType.maxPushId, payload⟩).next.1.maxPushId = some push := by
  obtain ⟨client, _, _, _, monotone⟩ := admitted
  constructor
  · intro payload encoded
    have value := scalar_payload encoded
    cases old : state.sentMaximumPush with
    | none =>
      simp [Http3Spec.Allowed, Http3Spec.controlFrame, Http3Spec.checkPayload, value, Http3Spec.Frame.type,
        peerControlView, peerRole, client, old, Http3Spec.errIf, Http3Spec.isReservedH2FrameType,
        Http3Spec.FrameType.maxPushId, Http3Spec.FrameType.settings, Http3Spec.FrameType.data,
        Http3Spec.FrameType.headers, Http3Spec.FrameType.pushPromise, Http3Spec.FrameType.cancelPush,
        Http3Spec.FrameType.goaway]
    | some previous =>
      have bound := monotone previous old
      simp [Http3Spec.Allowed, Http3Spec.controlFrame, Http3Spec.checkPayload, value, Http3Spec.Frame.type,
        peerControlView, peerRole, client, old, Http3Spec.errIf, Http3Spec.isReservedH2FrameType,
        Http3Spec.FrameType.maxPushId, Http3Spec.FrameType.settings, Http3Spec.FrameType.data,
        Http3Spec.FrameType.headers, Http3Spec.FrameType.pushPromise, Http3Spec.FrameType.cancelPush,
        Http3Spec.FrameType.goaway, Nat.not_lt.mpr bound]
  · intro payload encoded
    have value := scalar_payload encoded
    simp [Http3Spec.controlFrame, Http3Spec.checkPayload, value, peerControlView, peerRole, client,
      Http3Spec.isReservedH2FrameType, Http3Spec.FrameType.maxPushId, Http3Spec.FrameType.settings,
      Http3Spec.FrameType.data, Http3Spec.FrameType.headers, Http3Spec.FrameType.pushPromise,
      Http3Spec.FrameType.cancelPush, Http3Spec.FrameType.goaway]

theorem goaway_accepted {c : Config} {state : Connection} {bound : Nat}
    (admitted : CanGoaway c state bound) :
    PeerControlAccepts (peerControlView c state) true (.goaway bound) ∧
    ∀ payload, Http3Spec.PayloadEncoding (.goaway bound) payload →
      (Http3Spec.controlFrame (peerControlView c state) true
        ⟨Http3Spec.FrameType.goaway, payload⟩).next.1.lastGoaway = some bound := by
  obtain ⟨_, _, aligned, decreasing, _, _⟩ := admitted
  constructor
  · intro payload encoded
    have value := scalar_payload encoded
    have noLarger : ¬ ∃ old, state.sentGoaway = some old ∧ old < bound := by
      rintro ⟨old, sent, smaller⟩
      have := decreasing old sent
      omega
    cases role : c.role <;> cases old : state.sentGoaway <;>
      simp_all [Http3Spec.Allowed, Http3Spec.controlFrame, Http3Spec.checkPayload, Http3Spec.Frame.type,
        peerControlView, peerRole, Http3Spec.errIf, Http3Spec.isReservedH2FrameType, Http3Spec.isClientBidi,
        Http3Spec.FrameType.maxPushId, Http3Spec.FrameType.settings, Http3Spec.FrameType.data,
        Http3Spec.FrameType.headers, Http3Spec.FrameType.pushPromise, Http3Spec.FrameType.cancelPush,
        Http3Spec.FrameType.goaway]
  · intro payload encoded
    have value := scalar_payload encoded
    simp [Http3Spec.controlFrame, Http3Spec.checkPayload, value, Http3Spec.isReservedH2FrameType,
      Http3Spec.FrameType.maxPushId, Http3Spec.FrameType.settings,
      Http3Spec.FrameType.data, Http3Spec.FrameType.headers, Http3Spec.FrameType.pushPromise,
      Http3Spec.FrameType.cancelPush, Http3Spec.FrameType.goaway]

/-- The peer accepts our SETTINGS as the first frame of our control stream:
it carries no reserved HTTP/2 setting, and a server that accepted 0-RTT
reduces no limit the client complied with (RFC 9114 sections 7.2.4.1 and
7.2.4.2). -/
theorem settings_accepted {c : Config} (configuration : ConfigValid c) {state : Connection}
    (sent : ControlSent c state) {payload : Bytes}
    (encoded : Http3Spec.SettingsEncoding c.localSettings payload) :
    Http3Spec.Allowed (Http3Spec.controlFrame (peerControlView c state) false
      ⟨Http3Spec.FrameType.settings, payload⟩) .ok := by
  apply settings_control_ok _ ⟨Http3Spec.FrameType.settings, payload⟩ c.localSettings rfl
    (Http3Spec.settings_encoding_reads encoded)
  · rw [List.any_eq_false]
    intro setting member reserved
    have clean := (configuration.1.1 setting member).2.2
    rw [clean] at reserved
    cases reserved
  · intro client previous accepted
    have server : c.role = .server := by
      cases role : c.role
      · simp [peerControlView, peerRole, role] at client
      · rfl
    by_cases early : state.negotiated.earlyAccepted = true
    · simp only [peerControlView, server, early, and_self, ite_true, Option.some.injEq] at accepted
      subst previous
      obtain ⟨old, remembered, compatible⟩ := sent.early server early
      rw [remembered, Option.getD_some]
      have same := early_settings_protocol (settingsParameters old) c.localSettings
      rw [settings_parameters_values] at same
      exact (same.mp compatible).1
    · simp [peerControlView, early] at accepted

/-- RFC 9114 sections 4.4, 7.2.8 and 9: an unknown frame on a request or push
stream meets the sending rule for every sender message state with the same
tunnel state. -/
theorem unknown_message_sendable {c : Config} {row : Stream} {kind : Nat} {bytes : Bytes}
    (length : VarInt bytes.length) (unknown : UnknownFrame kind)
    (direction : ClientPushRow c row) (opened : row.sendingOpen = true)
    (message : row.kind = .request ∨ ∃ push, row.kind = .push push)
    (tunnel : row.tunnel = true → Http3Spec.isGrease kind = true)
    (state : Http3Spec.MsgState) (same : state.tunnel = row.tunnel) :
    Http3Spec.CanSendMessageFrame { role := c.role } (unknownMessageKind c row) state
      (.unknown kind bytes) [] := by
  obtain ⟨typeBound, undefined, unreserved⟩ := unknown
  have types := undefined
  simp only [Http3Spec.isDefinedFrameType, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at types
  have lengthFits : bytes.length < 2 ^ 62 := by
    unfold VarInt Http3Spec.varintMax Wire.Varint.max at length
    omega
  have typeFits : kind < 2 ^ 62 := by
    unfold VarInt Http3Spec.varintMax Wire.Varint.max at typeBound
    omega
  have encodes : ∃ wire, Http3Spec.EncodesFrame (.unknown kind bytes) wire :=
    ⟨_, Http3Spec.Writing.integer kind, Http3Spec.Writing.integer bytes.length, bytes,
      Http3Spec.Writing.integer_encoding kind typeFits, ⟨undefined, unreserved, rfl⟩,
      Http3Spec.Writing.integer_encoding bytes.length lengthFits, rfl⟩
  have role : (match unknownMessageKind c row with
      | .request => c.role = .client
      | .response | .push => c.role = .server) := by
    rcases message with request | ⟨push, pushed⟩
    · cases client : c.role <;> simp [unknownMessageKind, request, client]
    · cases client : c.role
      · have closed := direction client (Or.inr (Or.inr ⟨push, pushed⟩))
        rw [opened] at closed
        cases closed
      · simp [unknownMessageKind, pushed]
  refine ⟨role, ⟨encodes, unreserved, undefined⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  all_goals cases inTunnel : state.tunnel <;>
    simp_all [Http3Spec.msgFrame, Http3Spec.Frame.type,
      Http3Spec.isDefinedFrameType]

/-- RFC 9114 sections 7.2.8 and 9: the engine's undefined frame types are
reserved ones, which no extension defines, so the protocol's negotiation rule
holds with nothing negotiated. -/
theorem unknown_frame_extension {state : Connection} {id kind : Nat} {bytes : Bytes}
    (admitted : CanSendUnknown state id kind bytes) :
    Http3Spec.isGrease kind = true ∧ Http3Spec.CanSendExtensionFrame kind false false := by
  obtain ⟨_, ⟨_, undefined, unreserved⟩, _, _, _, _, reserved⟩ := admitted
  exact ⟨reserved, undefined, unreserved, by simp, by simp⟩

/-- RFC 9114 sections 6.2, 6.2.3 and 9: the stream type is a reserved one,
which has no semantics, so the protocol lets it be sent with no peer support
known; the peer discards an unknown stream type. -/
theorem unknown_stream_accepted {c : Config} {state : Connection} {id kind : Nat}
    {error : Option Error} (admitted : CanOpenUnknown c state id kind error) :
    Http3Spec.isGrease kind = true ∧
    Http3Spec.CanOpenUnknownStream kind false false ∧
    ∀ connection, Http3Spec.Allowed (Http3Spec.step connection .awaitingType (.streamType kind)) .ok ∧
      (Http3Spec.step connection .awaitingType (.streamType kind)).next.2 = .discarded := by
  obtain ⟨_, _, _, _, typeBound, reserved, _⟩ := admitted
  have large : 0x21 ≤ kind := by
    simp only [Http3Spec.isGrease, Bool.and_eq_true, decide_eq_true_eq] at reserved
    exact reserved.1
  have zero : kind ≠ 0 := by omega
  have one : kind ≠ 1 := by omega
  have two : kind ≠ 2 := by omega
  have three : kind ≠ 3 := by omega
  refine ⟨reserved, ⟨typeBound, zero, one, two, three, by simp, by simp⟩, fun connection => ?_⟩
  simp [Http3Spec.step, Http3Spec.streamStep, Http3Spec.Allowed, Http3Spec.StreamType.control,
    Http3Spec.StreamType.push, Http3Spec.StreamType.qpackEncoder, Http3Spec.StreamType.qpackDecoder,
    zero, one, two, three]

private theorem flush_lower (state : Connection) :
    ∃ extra, (Http3Engine.flushFeedback state).lower = state.lower ++ extra ∧
      (Http3Engine.flushFeedback state).localControl = state.localControl := by
  unfold Http3Engine.flushFeedback
  split
  · exact ⟨[], by simp, rfl⟩
  · split
    · dsimp only
      split
      · exact ⟨[], by simp, rfl⟩
      · exact ⟨_, rfl, rfl⟩
    · exact ⟨_, rfl, rfl⟩

theorem core_local_frame_refines {c : Config} (configuration : ConfigValid c)
    {negotiated : Negotiated} (negotiation : NegotiatedValid c negotiated)
    {events : List Event} {before after : Connection} {event : Event}
    (execution : Run c (initial c negotiated) events before)
    (step : CoreStep c before event after) : LocalFrameRefines c before event after := by
  have sent := run_control_sent negotiation execution
  have direction := run_push_direction execution
  cases step <;> try trivial
  case allocated request id _ _ _ _ _ _ =>
    intro absent opened
    have same : (allocationComplete before request id).localControl = before.localControl := by
      unfold allocationComplete
      cases request.direction <;> rfl
    rw [same, absent] at opened
    cases opened
  case opened request kind id _ _ _ needed fresh =>
    intro absent opened
    obtain ⟨extra, lower, control⟩ := flush_lower (startup c before kind id)
    cases kind with
    | encoder =>
      rw [control] at opened
      simp [startup, absent, emit, putStream] at opened
    | decoder =>
      rw [control] at opened
      simp [startup, absent, emit, putStream] at opened
    | control =>
      refine ⟨⟨before.lower.filter Lower.epochBarrier,
        before.lower.filter (fun out => !out.epochBarrier) ++
          before.deferredControl.map (fun f => .frame id f) ++ extra, ?_, ?_⟩, ?_⟩
      · rw [lower]
        simp [startup, putStream]
      · intro out member
        exact (List.mem_filter.mp member).2
      · intro payload encoded
        exact settings_accepted configuration sent encoded
  case increasePush push admitted =>
    obtain ⟨id, opened⟩ := Option.ne_none_iff_exists'.mp admitted.2.1
    obtain ⟨row, found, _, seen⟩ := sent.local opened
    obtain ⟨accepted, maximum⟩ := max_push_accepted admitted
    refine ⟨id, row, opened, found, seen, by simp [increasePush, emit, opened], ?_, ?_⟩
    · rw [seen]; exact accepted
    · intro payload encoded
      rw [seen, maximum payload encoded]
      simp [peerControlView, increasePush, emit, admitted.1]
  case goaway bound admitted =>
    obtain ⟨id, opened⟩ := Option.ne_none_iff_exists'.mp admitted.1
    obtain ⟨row, found, _, seen⟩ := sent.local opened
    obtain ⟨accepted, recorded⟩ := goaway_accepted admitted
    let queued := Http3Engine.emitControl { before with sentGoaway := some bound } (.goaway bound)
    have queuedLower : queued.lower = before.lower ++ [.frame id (.goaway bound)] := by
      simp [queued, Http3Engine.emitControl, opened, emit]
    have folded : ∃ added, (sendGoaway c before bound).lower = queued.lower ++ added := by
      unfold sendGoaway
      split
      · obtain ⟨⟨added, lower, _⟩, _⟩ := AbortStep.fold (c := c)
          (fun next push => if bound ≤ push then rejectPush c next push else next)
          (fun next push => by
            split
            · exact AbortStep.rejectPush c next push
            · exact AbortStep.refl c next) before.pushIds queued
        exact ⟨added, lower⟩
      · obtain ⟨⟨added, lower, _⟩, _⟩ := AbortStep.fold (c := c)
          (fun next id => match next.streams id with
            | some r => if r.kind = .request ∧ bound ≤ id ∧ r.processed = false then
                cancelStream c next id .requestRejected true else next
            | none => next)
          (fun next id => by
            split
            · rename_i row found
              split
              · rename_i unprocessed
                refine AbortStep.cancelStream c next id .requestRejected true (fun _ => rfl) ?_
                intro same present _
                rw [found] at present
                cases present
                exact ⟨fun _ => unprocessed.2.2, fun _ => unprocessed.1⟩
              · exact AbortStep.refl c next
            · exact AbortStep.refl c next) before.streamIds queued
        exact ⟨added, lower⟩
    obtain ⟨added, lower⟩ := folded
    refine ⟨id, row, added, opened, found, seen, ?_, ?_, ?_⟩
    · rw [lower, queuedLower]
      simp
    · rw [seen]; exact accepted
    · intro payload encoded
      rw [seen, recorded payload encoded]
      have same := sent_goaway_local_state (grants_send_goaway c before bound)
      simp [peerControlView, same]
  case unknownFrame id kind bytes admitted =>
    have extension := unknown_frame_extension admitted
    obtain ⟨length, unknown, row, found, opened, kinds, tunnel⟩ := admitted
    refine ⟨row, found, rfl, extension.1, extension.2, fun control => ?_, fun other => ?_⟩
    · have seen := (sent.row found).1 control opened
      rw [seen]
      exact ⟨rfl, unknown_control_allowed _ kind bytes unknown⟩
    · have message : row.kind = .request ∨ ∃ push, row.kind = .push push := by
        rcases kinds with request | control | pushed
        · exact Or.inl request
        · exact absurd control other
        · exact Or.inr pushed
      exact ⟨unknown_message_sendable length unknown (direction id row found) opened message
          (fun _ => tunnel),
        fun connection messageKind message make =>
          unknown_message_allowed connection kind bytes messageKind message make unknown⟩
  case unknownStream id kind bytes error admitted _ =>
    cases error with
    | none =>
      exact ⟨⟨[.raw id bytes, .finish id], by simp [openUnknown, emit, putStream]⟩,
        unknown_stream_accepted admitted⟩
    | some chosen =>
      exact ⟨⟨[.raw id bytes, .reset id chosen], by simp [openUnknown, emit, putStream]⟩,
        unknown_stream_accepted admitted⟩

#print axioms settings_accepted
#print axioms unknown_message_sendable
#print axioms unknown_frame_extension
#print axioms unknown_stream_accepted
#print axioms core_local_frame_refines

end Http3Engine.Refinement
