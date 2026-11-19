import QuicStreamsProgress
import QuicConnEngineSpec

/-!
# QUIC streams and the QUIC connection: interface agreement (spec done check 3)

The connection engine (`QuicConnSpec.Step` in engines/quic-conn) and the streams
engine (`QuicStreamSpec.MachineStep`) meet at five points. Each is checked
here in both directions, over the two specifications' own types.

| Connection side | Streams side | Theorem |
| --- | --- | --- |
| `Effect.stream frame` (a received stream frame) | `Action.receive` | `connection_frame_accepted` |
| `Event.streamReady frames` (frames to send) | `Effect.wire` | `wire_ready_accepted`, `wire_sendable` |
| `Event.streamProcessed … (.error e)` | `Effect.fail` | `failure_accepted` |
| `Effect.streamParameters`, `Effect.tlsParameters` | `init` | `parameters_start_streams` |
| `Effect.streamClosed` | `Action.closed` | `close_accepted` |

The stream frame constructors of the two `Frame` types correspond one to one
(`toConnection`, `ofConnection`), and the connection's `StreamFrame` is
exactly the image of the streams engine's frames (`streamFrame_iff`).
-/

namespace QuicStreamConn

open QuicStreamSpec

/-- The connection's constructor for each stream frame: same name, same
fields, same order. -/
def toConnection : QuicStreamSpec.Frame → QuicConnSpec.Frame
  | .stream id offset data fin => .stream id offset data fin
  | .resetStream id error size => .resetStream id error size
  | .stopSending id error => .stopSending id error
  | .maxData maximum => .maxData maximum
  | .maxStreamData id maximum => .maxStreamData id maximum
  | .maxStreams dir maximum => .maxStreams dir maximum
  | .dataBlocked maximum => .dataBlocked maximum
  | .streamDataBlocked id maximum => .streamDataBlocked id maximum
  | .streamsBlocked dir maximum => .streamsBlocked dir maximum

/-- The streams engine's frame for a connection frame, when it is one of the
nine kinds the streams engine owns. -/
def ofConnection : QuicConnSpec.Frame → Option QuicStreamSpec.Frame
  | .stream id offset data fin => some (.stream id offset data fin)
  | .resetStream id error size => some (.resetStream id error size)
  | .stopSending id error => some (.stopSending id error)
  | .maxData maximum => some (.maxData maximum)
  | .maxStreamData id maximum => some (.maxStreamData id maximum)
  | .maxStreams dir maximum => some (.maxStreams dir maximum)
  | .dataBlocked maximum => some (.dataBlocked maximum)
  | .streamDataBlocked id maximum => some (.streamDataBlocked id maximum)
  | .streamsBlocked dir maximum => some (.streamsBlocked dir maximum)
  | _ => none

theorem ofConnection_toConnection (f : QuicStreamSpec.Frame) :
    ofConnection (toConnection f) = some f := by
  cases f <;> rfl

theorem toConnection_ofConnection {g : QuicConnSpec.Frame} {f : QuicStreamSpec.Frame}
    (h : ofConnection g = some f) : toConnection f = g := by
  cases g <;> simp [ofConnection] at h <;> subst h <;> rfl

/-- The frames the connection routes to the streams engine are exactly the
frames the streams engine takes. -/
theorem streamFrame_iff (g : QuicConnSpec.Frame) :
    QuicConnSpec.StreamFrame g ↔ ∃ f, ofConnection g = some f := by
  cases g <;> simp [QuicConnSpec.StreamFrame, ofConnection]

theorem streamFrame_toConnection (f : QuicStreamSpec.Frame) :
    QuicConnSpec.StreamFrame (toConnection f) := by
  cases f <;> exact trivial

/-! ## Connection to streams: received frames -/

theorem frame_stream_effect {s t : QuicConnSpec.Machine} {p : QuicConnSpec.Packet} {f : QuicConnSpec.Frame}
    {out : List QuicConnSpec.Effect} (h : QuicConnSpec.FrameStep s p f out t) (g : QuicConnSpec.Frame)
    (member : QuicConnSpec.Effect.stream g ∈ out) : QuicConnSpec.StreamFrame g := by
  cases h <;> simp at member
  obtain rfl := member
  assumption

theorem frames_stream_effect {s t : QuicConnSpec.Machine} {p : QuicConnSpec.Packet}
    {fs : List QuicConnSpec.Frame} {out : List QuicConnSpec.Effect}
    (h : QuicConnSpec.Frames s p fs (.ok out t)) (g : QuicConnSpec.Frame)
    (member : QuicConnSpec.Effect.stream g ∈ out) : QuicConnSpec.StreamFrame g := by
  generalize result : QuicConnSpec.Outcome.ok out t = outcome at h
  induction h generalizing out t with
  | nil => cases result; simp at member
  | stop => cases result; simp at member
  | cons _ frame _ ih =>
      cases result
      rcases List.mem_append.mp member with first | later
      · exact frame_stream_effect frame g first
      · exact ih later rfl
  | later => cases result
  | fail => cases result

theorem frames_no_parameters {s t : QuicConnSpec.Machine} {p : QuicConnSpec.Packet}
    {fs : List QuicConnSpec.Frame} {out : List QuicConnSpec.Effect}
    (h : QuicConnSpec.Frames s p fs (.ok out t)) (q : QuicConnSpec.Parameters)
    (member : QuicConnSpec.Effect.streamParameters q ∈ out) : False := by
  generalize result : QuicConnSpec.Outcome.ok out t = outcome at h
  induction h generalizing out t with
  | nil => cases result; simp at member
  | stop => cases result; simp at member
  | cons _ frame _ ih =>
      cases result
      rcases List.mem_append.mp member with first | later
      · cases frame <;> simp at first
      · exact ih later rfl
  | later => cases result
  | fail => cases result

theorem frames_no_tls_parameters {s t : QuicConnSpec.Machine} {p : QuicConnSpec.Packet}
    {fs : List QuicConnSpec.Frame} {out : List QuicConnSpec.Effect}
    (h : QuicConnSpec.Frames s p fs (.ok out t)) (q : QuicConnSpec.Parameters)
    (member : QuicConnSpec.Effect.tlsParameters q ∈ out) : False := by
  generalize result : QuicConnSpec.Outcome.ok out t = outcome at h
  induction h generalizing out t with
  | nil => cases result; simp at member
  | stop => cases result; simp at member
  | cons _ frame _ ih =>
      cases result
      rcases List.mem_append.mp member with first | later
      · cases frame <;> simp at first
      · exact ih later rfl
  | later => cases result
  | fail => cases result

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- Whatever the connection does, a frame it hands to the streams engine is a
stream frame. -/
theorem step_stream_effect {s t : QuicConnSpec.Machine} {ev : QuicConnSpec.Event}
    {out : List QuicConnSpec.Effect} (h : QuicConnSpec.Step s ev out t) (g : QuicConnSpec.Frame)
    (member : QuicConnSpec.Effect.stream g ∈ out) : QuicConnSpec.StreamFrame g := by
  cases h
  case receive frames _ _ =>
    simp only [List.mem_append, QuicConnSpec.authenticationEffect] at member
    rcases member with ((auth | body) | reset) | discard
    · split at auth <;> simp at auth
    · exact frames_stream_effect frames g body
    · split at reset <;> simp at reset
    · split at discard <;> simp at discard
  all_goals
    first
      | (simp at member; done)
      | (split at member <;> simp at member; done)
      | (simp only [List.mem_append, QuicConnSpec.authenticationEffect] at member
         rcases member with member | member <;>
           (first | (simp at member; done) | (split at member <;> simp at member; done)))

/-- Spec done check 3, connection to streams: every frame the connection
hands up is a frame of the streams engine's own type, and the streams engine
takes it in every state, with every valid receiver choice. -/
theorem connection_frame_accepted {s t : QuicConnSpec.Machine} {ev : QuicConnSpec.Event}
    {out : List QuicConnSpec.Effect} (h : QuicConnSpec.Step s ev out t) (g : QuicConnSpec.Frame)
    (member : QuicConnSpec.Effect.stream g ∈ out) :
    ∃ f, ofConnection g = some f ∧ toConnection f = g ∧
      ∀ (m : Machine) (c : Choice), c.Valid → ∃ e m', MachineStep m (.receive f) e m' := by
  obtain ⟨f, hf⟩ := (streamFrame_iff g).mp (step_stream_effect h g member)
  exact ⟨f, hf, toConnection_ofConnection hf,
    fun m c valid => ⟨(input c m f).2, (input c m f).1, .receive valid⟩⟩

/-! ## Streams to connection: frames to send -/

/-- Spec done check 3, streams to connection: while the connection is live it
takes every batch of frames the streams engine emits. -/
theorem wire_ready_accepted (s : QuicConnSpec.Machine) (live : QuicConnSpec.Live s.phase)
    (frames : List QuicStreamSpec.Frame) :
    QuicConnSpec.Step s (.streamReady (frames.map toConnection)) []
      { s with streamQueue := s.streamQueue ++ frames.map toConnection } := by
  refine .streamReady live ?_
  intro g member
  obtain ⟨f, -, rfl⟩ := List.mem_map.mp member
  exact streamFrame_toConnection f

/-- A queued frame of the streams engine meets every condition the connection
puts on a frame of a 1-RTT packet: it is well formed, permitted in the
application space for either role, and `SendFrame` holds. -/
theorem wire_sendable (s : QuicConnSpec.Machine) (f : QuicStreamSpec.Frame) (address : QuicConnSpec.Address)
    (live : QuicConnSpec.Live s.phase) (ready : s.phase ≠ .handshaking ∨ s.role = .server)
    (queued : toConnection f ∈ s.streamQueue)
    (fields : QuicConnSpec.WellFormedFrame (toConnection f)) :
    QuicConnSpec.WellFormedFrame (toConnection f) ∧
      QuicConnSpec.SendFrame s .application address (toConnection f) := by
  have notRetiring : ¬ QuicConnSpec.Retiring s.phase := fun r => QuicConnSpec.retiring_not_live r live
  refine ⟨fields, ?_⟩
  cases f <;> exact ⟨rfl, fun r => absurd r notRetiring, live, ready, queued⟩

/-! ## Streams to connection: connection errors -/

/-- RFC 9000 section 20.1: the connection's name for each transport error the
streams engine reports. -/
def toConnectionError : QuicStreamSpec.Error → QuicConnSpec.Error
  | .encoding => .frameEncoding
  | .flowControl => .flowControl
  | .streamLimit => .streamLimit
  | .streamState => .streamState
  | .finalSize => .finalSize
  | .protocolViolation => .protocolViolation
  | .internal => .internal

/-- Both specifications give each error the same wire code. -/
theorem error_code_agrees (e : QuicStreamSpec.Error) :
    (toConnectionError e).code = errorCode e := by
  cases e <;> rfl

/-- Spec done check 3, streams to connection: a failure the streams engine
reports for a packet the connection is holding closes the connection with the
same transport error. -/
theorem failure_accepted (s : QuicConnSpec.Machine) (live : QuicConnSpec.Live s.phase)
    {space : QuicConnSpec.Space} {number : Nat} (pending : (space, number) ∈ s.pendingStreamPackets)
    (e : QuicStreamSpec.Error) :
    QuicConnSpec.Step s (.streamProcessed space number (.error (toConnectionError e)))
      [.closed (toConnectionError e), .streamClosed]
      (QuicConnSpec.closing s (toConnectionError e) [] (3 * s.pto)) :=
  .streamError live pending (by cases e <;> exact trivial) (Nat.le_refl _)

/-- A packet the streams engine finished without error is released. -/
theorem success_accepted (s : QuicConnSpec.Machine) (live : QuicConnSpec.Live s.phase)
    {space : QuicConnSpec.Space} {number : Nat} (pending : (space, number) ∈ s.pendingStreamPackets) :
    QuicConnSpec.Step s (.streamProcessed space number (.ok ())) []
      { s with pendingStreamPackets := s.pendingStreamPackets.erase (space, number) } :=
  .streamProcessed live pending

/-! ## Connection to streams: transport parameters and close -/

/-- RFC 9000 section 18.2: the six stream limits among the transport parameters. -/
def streamParameters (p : QuicConnSpec.Parameters) : QuicStreamSpec.Parameters :=
  { maxData := p.initialMaxData, bidiLocal := p.initialMaxStreamDataBidiLocal,
    bidiRemote := p.initialMaxStreamDataBidiRemote, uni := p.initialMaxStreamDataUni,
    streamsBidi := p.bidiStreams, streamsUni := p.uniStreams }

/-- Parameters the connection has validated are valid for the streams engine. -/
theorem parameterValues_valid {receiver : QuicSpec.Role} {p : QuicConnSpec.Parameters}
    (h : QuicConnSpec.ParameterValues receiver p) : (streamParameters p).Valid := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, bidi, uni, -, -, -, -, maxData, bidiLocal, bidiRemote, uniData⟩ := h
  refine ⟨maxData, bidiLocal, bidiRemote, uniData, bidi, uni, ?_⟩
  intro k _
  change (if k < 2 then p.bidiStreams else p.uniStreams) ≤ streamBound
  split
  · exact bidi
  · exact uni

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- The peer's parameters reach the streams engine only after validation. -/
theorem peer_parameters_valid {s t : QuicConnSpec.Machine} {ev : QuicConnSpec.Event}
    {out : List QuicConnSpec.Effect} (h : QuicConnSpec.Step s ev out t) (p : QuicConnSpec.Parameters)
    (member : QuicConnSpec.Effect.streamParameters p ∈ out) : (streamParameters p).Valid := by
  cases h
  case parameters values _ _ =>
    simp only [List.mem_append, List.mem_singleton, QuicConnSpec.Effect.streamParameters.injEq] at member
    rcases member with rfl | request
    · exact parameterValues_valid values
    · split at request <;> simp at request
  case receive frames _ _ =>
    exfalso
    simp only [List.mem_append, QuicConnSpec.authenticationEffect] at member
    rcases member with ((auth | body) | reset) | discard
    · split at auth <;> simp at auth
    · exact frames_no_parameters frames p body
    · split at reset <;> simp at reset
    · split at discard <;> simp at discard
  all_goals
    first
      | (simp at member; done)
      | (split at member <;> simp at member; done)
      | (simp only [List.mem_append, QuicConnSpec.authenticationEffect] at member
         rcases member with member | member <;>
           (first | (simp at member; done) | (split at member <;> simp at member; done)))

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- This endpoint's parameters reach TLS, and so the peer, only after validation. -/
theorem local_parameters_valid {s t : QuicConnSpec.Machine} {ev : QuicConnSpec.Event}
    {out : List QuicConnSpec.Effect} (h : QuicConnSpec.Step s ev out t) (p : QuicConnSpec.Parameters)
    (member : QuicConnSpec.Effect.tlsParameters p ∈ out) : (streamParameters p).Valid := by
  cases h
  case configure =>
    simp only [List.mem_singleton, QuicConnSpec.Effect.tlsParameters.injEq] at member
    subst member
    exact parameterValues_valid (receiver := s.role.peer) (by assumption)
  case receive frames _ _ =>
    exfalso
    simp only [List.mem_append, QuicConnSpec.authenticationEffect] at member
    rcases member with ((auth | body) | reset) | discard
    · split at auth <;> simp at auth
    · exact frames_no_tls_parameters frames p body
    · split at reset <;> simp at reset
    · split at discard <;> simp at discard
  all_goals
    first
      | (simp at member; done)
      | (split at member <;> simp at member; done)
      | (simp only [List.mem_append, QuicConnSpec.authenticationEffect] at member
         rcases member with member | member <;>
           (first | (simp at member; done) | (split at member <;> simp at member; done)))

/-- Spec done check 3, connection to streams: the two parameter sets the
connection emits start a streams machine (`Initial`), which is then bounded
and never refuses an input (`reachable_bounded`, `reachable_progress`), with a
configuration they fit (`Configured`: the local limits within the receive
windows, valid send limits). -/
theorem parameters_start_streams {s t s' t' : QuicConnSpec.Machine} {ev ev' : QuicConnSpec.Event}
    {out out' : List QuicConnSpec.Effect} (peerStep : QuicConnSpec.Step s ev out t)
    (localStep : QuicConnSpec.Step s' ev' out' t') (pp lp : QuicConnSpec.Parameters)
    (peer : QuicConnSpec.Effect.streamParameters pp ∈ out)
    (own : QuicConnSpec.Effect.tlsParameters lp ∈ out') (server : Bool)
    (window connectionWindow : UInt64) (sendLimits : Limits)
    (configured : Configured (streamParameters lp) window connectionWindow sendLimits) :
    Reachable (init server (streamParameters lp) (streamParameters pp) 1000 window connectionWindow
      sendLimits) :=
  .start ⟨server, streamParameters lp, streamParameters pp, 1000, window, connectionWindow,
    sendLimits, local_parameters_valid localStep lp own, peer_parameters_valid peerStep pp peer,
    by decide, configured, rfl⟩

/-- The connection's close report (`Effect.streamClosed`) is an input the
streams engine takes in every state; afterwards the streams machine is closed
and every later frame leaves it unchanged. -/
theorem close_accepted (m : Machine) :
    ∃ e, MachineStep m .closed e { m with closed := true } ∧
      ∀ (c : Choice) (f : QuicStreamSpec.Frame),
        input c { m with closed := true } f = ({ m with closed := true }, []) :=
  ⟨_, .closed, fun c f => by simp [input]⟩

theorem frame_no_feedback {s t : QuicConnSpec.Machine} {p : QuicConnSpec.Packet}
    {f : QuicConnSpec.Frame} {out : List QuicConnSpec.Effect}
    (step : QuicConnSpec.FrameStep s p f out t) (space : QuicConnSpec.Space)
    (number : Nat) (acknowledged : Bool) :
    QuicConnSpec.Effect.feedback space number acknowledged ∉ out := by
  cases step <;> simp

theorem frames_no_feedback {s t : QuicConnSpec.Machine} {p : QuicConnSpec.Packet}
    {frames : List QuicConnSpec.Frame} {out : List QuicConnSpec.Effect}
    (step : QuicConnSpec.Frames s p frames (.ok out t)) (space : QuicConnSpec.Space)
    (number : Nat) (acknowledged : Bool) :
    QuicConnSpec.Effect.feedback space number acknowledged ∉ out := by
  intro member
  generalize result : QuicConnSpec.Outcome.ok out t = outcome at step
  induction step generalizing out t with
  | nil => cases result; simp at member
  | stop => cases result; simp at member
  | cons _ frame _ ih =>
    cases result
    rcases List.mem_append.mp member with first | later
    · exact frame_no_feedback frame space number acknowledged first
    · exact ih later rfl
  | later => cases result
  | fail => cases result

/-- A feedback callback identifies an actual sent packet and the connection
checks the packet's path epoch before exposing the callback. Its frames can
therefore be recovered from the pre-step sent record without guessing a
frame from the packet number. -/
theorem feedback_sent_record {s t : QuicConnSpec.Machine} {event : QuicConnSpec.Event}
    {out : List QuicConnSpec.Effect} (step : QuicConnSpec.Step s event out t)
    (space : QuicConnSpec.Space) (number : Nat) (acknowledged : Bool)
    (member : QuicConnSpec.Effect.feedback space number acknowledged ∈ out) :
    ∃ record, s.sent space number = some record ∧ record.epoch = s.pathEpoch := by
  cases step
  case acked sent =>
    split at member
    · simp only [List.mem_singleton, QuicConnSpec.Effect.feedback.injEq] at member
      obtain ⟨rfl, rfl, rfl⟩ := member
      exact ⟨_, by assumption, by assumption⟩
    · simp at member
  case lost sent =>
    split at member
    · simp only [List.mem_singleton, QuicConnSpec.Effect.feedback.injEq] at member
      obtain ⟨rfl, rfl, rfl⟩ := member
      exact ⟨_, by assumption, by assumption⟩
    · simp at member
  case receive frames _ _ =>
    exfalso
    simp only [List.mem_append, QuicConnSpec.authenticationEffect] at member
    rcases member with ((auth | body) | reset) | discard
    · split at auth <;> simp at auth
    · exact frames_no_feedback frames space number acknowledged body
    · split at reset <;> simp at reset
    · split at discard <;> simp at discard
  all_goals
    first
      | (simp at member; done)
      | (split at member <;> simp at member)
      | (simp only [List.mem_append, QuicConnSpec.authenticationEffect] at member
         rcases member with member | member <;>
           simp at member)

/-- Both acknowledgement and loss callbacks become streams inputs with the
same frame fields. These inputs remain handled after stream or connection
closure, so late recovery callbacks cannot strand the sender. -/
theorem feedback_accepted (m : Machine) (sentAt : Nat) (acknowledged : Bool)
    {f : QuicConnSpec.Frame} {g : QuicStreamSpec.Frame}
    (mapped : ofConnection f = some g) :
    toConnection g = f ∧ ∃ out n, MachineStep m
      (if acknowledged then .acknowledge sentAt g else .lost sentAt g) out n := by
  refine ⟨toConnection_ofConnection mapped, ?_⟩
  cases acknowledged
  · exact ⟨_, _, .lost⟩
  · exact ⟨_, _, .acknowledge⟩

#print axioms connection_frame_accepted
#print axioms wire_ready_accepted
#print axioms wire_sendable
#print axioms failure_accepted
#print axioms parameters_start_streams
#print axioms close_accepted
#print axioms feedback_sent_record
#print axioms feedback_accepted

end QuicStreamConn
