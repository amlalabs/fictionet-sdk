import QuicMachines
import QuicWire

/-!
# The QUIC rules can be met, and not by doing nothing

One connection that does real work, checked against the rules of `rfc/quic`
at once (`satisfiable`):

* a client sends a 1-RTT packet with a request on stream 0 ("GET", with the
  FIN) and the PATH_RESPONSE that answers the server's PATH_CHALLENGE; its
  payload meets every sender rule (`PayloadSendOk`), and the server accepts
  it with no MUST rule broken (`PayloadAcceptAllowed`);
* the client's PATH_RESPONSE is the response RFC 9000 19.17 requires
  (`FrameResponsesOk`);
* the server sends HANDSHAKE_DONE in its first 1-RTT packet
  (`Connection.HandshakeDoneSent`) and the client acknowledges in time
  (`Connection.AckSentInTime`, `Connection.AckResponseOk`);
* the stream's sending part goes from "Ready" to "Data Recvd" and its
  receiving part from "Recv" to "Data Read", and the bytes are delivered in
  order (`Streams.OrderedDelivery`, `Streams.DeliveryAvailable`,
  `Streams.OutOfOrderBuffered`);
* the server validates the client's new path with an expanded challenge
  (`PathMtuRevalidated`);
* the client's congestion controller grows on the acknowledgment and takes
  an RTT sample (`Recovery.ControllerStep`, `Recovery.RttSampleOk`);
* after a PTO the sender probes (`Recovery.ProbeOk`);
* the client closes: it enters the closing state, sends only
  CONNECTION_CLOSE, and its state is discarded (`Connection.CloseStep`,
  `Connection.ClosingSendOk`).

Where the RFC says an endpoint MUST act, doing nothing breaks the rule
(`do_nothing_fails`): not answering a PATH_CHALLENGE, never sending
HANDSHAKE_DONE, never acknowledging, never delivering received stream bytes,
not sending the second, expanded path validation, and not probing when the
PTO expires.
-/

namespace QuicSpec.Satisfiable

open QuicSpec QuicSpec.WireProofs

/-! ## The client's 1-RTT packet -/

/-- The PATH_CHALLENGE data the server sent on the client's path. -/
def challenge : Bytes := [7, 1, 2, 3, 4, 5, 6, 0]

/-- "GET". -/
def request : Bytes := [0x47, 0x45, 0x54]

/-- The client's frames: the request on stream 0 with the FIN, and the
response to the server's challenge. -/
def clientFrames : List Frame := [.stream 0 0 request true, .pathResponse challenge]

/-- The payload bytes the client writes for them. -/
def clientPayload : Bytes := clientFrames.flatMap frameBytes

/-- What the client knows when it writes the packet: a confirmed 1-RTT
connection whose peer allows 100 streams and 1000 bytes of credit. -/
def clientCtx : SendCtx where
  role := .client
  pt := .oneRtt
  handshakeComplete := True
  requiresZeroLenDcid := False
  peerCidZeroLen := False
  packetDcidSeq := some 0
  peerStreamLimit := fun _ => 100
  peerMaxData := 1000
  peerMaxStreamData := fun _ => 1000
  peerStreamOpened := fun _ => False
  peerActiveCidLimit := 2
  received := fun _ _ => False
  ecnReceived := fun _ => ⟨0, 0, 0⟩
  ecnAccessible := false
  measuredAckDelay := fun _ _ => 0
  ackDelayExponent := 3
  maxAckDelayMicros := 25000
  recvPhase := fun _ => .recv
  dataBlockedAt := none
  streamBlockedAt := fun _ => none
  closeFrameType := none
  largestPeerCidSeq := 0
  path := 0
  challengeSource := fun _ => [9, 9, 9, 9, 9, 9, 9, 9]
  confirmed := True
  appClose := False
  cryptoStream := fun _ => []
  cidSource := fun _ => [1, 2, 3, 4]
  resetTokenSource := fun _ _ => List.replicate 16 5

/-- The client's sending state: nothing sent on any stream yet, and the
server's PATH_CHALLENGE, received on path 0, waiting for its response. -/
def clientSend : SendState where
  streamPhase := fun _ => .ready
  sentHighest := fun _ => 0
  streamSent := fun _ _ => none
  connSent := 0
  finalSent := fun _ => none
  resetSent := fun _ => none
  cidsIssued := []
  lastCidSeq := 0
  ownActiveSeqs := []
  rptSent := 0
  challengesSent := 0
  challengesToAnswer := [(0, challenge)]

theorem sum_zero (n : Nat) : ((List.range n).map fun (_ : Nat) => (0 : Nat)).sum = 0 := by
  simp

theorem client_fields : ∀ f ∈ clientFrames, FieldsOk f := by
  intro f mem
  simp only [clientFrames, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · simp [FieldsOk, request, varintMax, Wire.Varint.max]
  · simp [FieldsOk, challenge]

/-- RFC 9000 2.2, 3.1, 4.1, 4.5, 8.2.2, 12.4, 19.8 and 19.18: the client's
payload meets every rule on sending it. -/
theorem client_sends : PayloadSendOk clientCtx clientSend clientFrames clientPayload := by
  refine ⟨?_, ?_, by simp [clientFrames], ?_, frames_enc_exists client_fields⟩
  · refine ⟨by simp [clientCtx, varintMax, Wire.Varint.max], fun _ => by
      simp [clientCtx, varintMax, Wire.Varint.max], fun _ => by simp [clientCtx], by simp [clientCtx]⟩
  · refine ⟨?_, fun _ => by simp [clientSend], fun _ _ => rfl, by simp [clientSend]⟩
    simp only [clientSend]
    exact (sum_zero _).symm
  · refine .cons ?_ (.cons ?_ .nil)
    · refine ⟨by simp [Frame.PermittedIn, Frame.pkts, clientCtx], ?_, ?_⟩
      · intro s hs
        simp only [Frame.streamId?, Option.some.injEq] at hs
        subst hs
        refine ⟨fun _ => by decide, fun h => by simp [clientCtx, streamInitiator] at h,
          fun _ => ⟨by simp [RecvOnly, streamDir], by simp [clientSend], by simp [clientSend]⟩,
          fun h => h.elim⟩
      · simp only
        refine ⟨by simp [clientSend], by simp [clientSend], by
          simp [request, varintMax, Wire.Varint.max], by simp [clientCtx, request], ?_,
          by simp [clientSend], fun _ => by simp [clientSend]⟩
        simp [SendState.advance, clientSend, clientCtx, request]
    · refine ⟨by simp [Frame.PermittedIn, Frame.pkts, clientCtx], fun s hs => by simp [Frame.streamId?] at hs, ?_⟩
      simp [SendState.advance, clientSend, clientCtx]

/-! ## The server accepts it -/

/-- The packet the payload arrives in: 1-RTT, sent to the connection ID with
sequence number 0, first key generation. -/
def serverPacket : PacketCtx := ⟨.oneRtt, some 0, 0⟩

/-- The server's receive state: it offered 100 streams and 1000 bytes of
credit, has received nothing on any stream, and sent `challenge`. -/
def serverRecv : RecvState where
  role := .server
  localCreated := fun _ => False
  peerCreated := fun _ => False
  peerStreamLimit := fun _ => 100
  maxDataSent := 1000
  maxStreamDataSent := fun _ => 1000
  highestRecv := fun _ => 0
  streamRecv := fun _ _ => none
  connRecv := 0
  finalSize := fun _ => none
  sendsZeroLenDcid := False
  ownCidZeroLen := False
  largestCidSeqSent := 0
  peerCids := []
  largestRetirePriorTo := 0
  activePeerSeqs := [0]
  retiredPeerSeqs := []
  activeCidLimit := 2
  pendingRetire := 0
  retireTrackLimit := 4
  challengesSent := [challenge]
  sentPns := fun _ _ => False
  sentGen := fun _ => none
  cryptoRecv := fun _ _ => none
  ackedPns := fun _ _ => False
  newTokens := []
  maxDataRecv := 1000
  maxStreamDataRecv := fun _ => 1000
  maxStreamsRecv := fun _ => 100
  sendPhase := fun _ => .ready
  sentHighest := fun _ => 0
  handshakeConfirmed := true
  connectionClosed := false
  zeroRttLimits := none

theorem server_recv_ok : RecvStateOk serverRecv := by
  refine ⟨by simp [serverRecv, varintMax, Wire.Varint.max], fun _ => by
    simp [serverRecv, varintMax, Wire.Varint.max], fun _ => by simp [serverRecv], ?_,
    fun _ => by simp [serverRecv], fun _ _ => rfl, fun _ _ _ => rfl, by simp [serverRecv],
    by simp [serverRecv], by simp [serverRecv]⟩
  simp only [serverRecv]
  exact (sum_zero _).symm

theorem no_stream_violation {e : TransportError} :
    ¬ FrameViolation serverPacket serverRecv (.stream 0 0 request true) e .must := by
  intro h
  cases h <;> simp_all [serverPacket, serverRecv, request, Frame.PermittedIn, Frame.pkts,
    LocalUncreated, SendOnly, streamInitiator, streamDir, OverLimit, streamIndex, Frame.streamId?,
    varintMax, Wire.Varint.max]

theorem no_response_violation {st : RecvState} {e : TransportError} :
    ¬ FrameViolation serverPacket st (.pathResponse challenge) e .must := by
  intro h
  cases h
  all_goals simp_all [serverPacket, Frame.PermittedIn, Frame.pkts, Frame.streamId?]

/-- RFC 9000 12.4 and 19: the server reads the client's payload as the
client's frames, and no MUST rule of a receiver is broken by them. -/
theorem server_accepts : PayloadAcceptAllowed serverPacket serverRecv clientPayload clientFrames := by
  have enc := frames_enc_exists client_fields
  refine ⟨server_recv_ok, ?_, _, frames_parse enc, by simp [clientFrames], ?_⟩
  · intro h
    have := (frames_empty enc).mpr h
    simp [clientFrames] at this
  · intro e h
    simp only [clientFrames, List.map_cons, List.map_nil] at h
    cases h with
    | head v => exact no_stream_violation v
    | tail rest =>
      cases rest with
      | head v => exact no_response_violation v
      | tail rest => cases rest

/-! ## The client answers the server's PATH_CHALLENGE -/

/-- The client's receive state when the server's PATH_CHALLENGE arrives. -/
def clientRecv : RecvState := { serverRecv with role := .client, challengesSent := [] }

/-- RFC 9000 19.17: "The recipient of this frame MUST generate a
PATH_RESPONSE frame ... containing the same Data value": the client's
packet carries it. -/
theorem client_responds :
    FrameResponsesOk clientRecv (.pathChallenge challenge) clientFrames := by
  refine ⟨fun f due => ?_, fun s r h => by cases h⟩
  cases due
  simp [clientFrames]

/-! ## HANDSHAKE_DONE and acknowledgments -/

/-- The server's first 1-RTT packet after its handshake completes: it
carries HANDSHAKE_DONE, and the client acknowledges it. -/
def serverOneRtt : List Connection.OneRttSent := [⟨[.handshakeDone, .ping], true, false⟩]

/-- RFC 9001 4.1.2, RFC 9000 13.3: the server sends HANDSHAKE_DONE as soon
as its handshake is complete; it is acknowledged, so nothing is resent. -/
theorem server_handshake_done : Connection.HandshakeDoneSent .server true serverOneRtt := by
  intro _
  refine ⟨⟨_, _, rfl, by simp⟩, fun i p hp _ lost _ => ?_⟩
  match i, hp with
  | 0, hp =>
    simp only [serverOneRtt, List.getElem?_cons_zero, Option.some.injEq] at hp
    subst hp
    simp at lost

/-- RFC 9000 13.2.1: the client acknowledges the server's ack-eliciting
1-RTT packet, processed at 10 ms, at 20 ms, within its max_ack_delay of
25 ms, in a single ACK-only packet. -/
theorem client_acks :
    Connection.AckSentInTime .oneRtt 25 10 (some 20) ∧
      Connection.AckResponseOk true [[.ack 0 0 0 [] none]] := by
  refine ⟨⟨20, rfl, by simp [Connection.ackDeadline]; norm_num⟩, fun _ => by simp, fun h => by cases h⟩

/-! ## Delivery on stream 0 -/

/-- The bytes of stream 0 the server received, by offset. -/
def streamBytes (i : Nat) : Option UInt8 := request[i]?

/-- RFC 9000 2.2: the server delivers "GET" in order, can deliver every
byte it has without a gap, and kept the bytes it has not delivered. -/
theorem server_delivers :
    Streams.OrderedDelivery streamBytes request ∧
      Streams.DeliveryAvailable streamBytes (fun n => n ≤ request.length) ∧
      Streams.OutOfOrderBuffered 1000 streamBytes streamBytes 0 := by
  refine ⟨fun i h => by simp [streamBytes], fun n gapless => ?_, fun _ _ h _ _ => h⟩
  by_contra big
  have := gapless 3 (by simp [request] at big; omega)
  simp [streamBytes, request] at this

/-! ## Path validation on the client's new address -/

/-- The server's history on the client's new path: 400 bytes arrive, it
sends a PATH_CHALLENGE in a 1200-byte datagram (which the anti-amplification
limit allows), and the PATH_RESPONSE arrives. -/
def newPath : List PathValidationEvent :=
  [.received 400 [], .sent ⟨true, [challenge], 1200, True⟩, .received 60 [challenge]]

/-- RFC 9000 8.2.1, 8.2.3: the server meets the path validation rules on the
new path, and the path and its MTU are validated. -/
theorem server_validates :
    PathMtuRevalidated false newPath ∧
      (pathValidationState false newPath).addressValidated = true ∧
      (pathValidationState false newPath).mtuValidated = true := by
  refine ⟨⟨fun i d hd => ?_, fun i hi need _ => ?_⟩, by decide, by decide⟩
  · match i, hd with
    | 1, hd =>
      simp only [newPath, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, PathValidationEvent.sent.injEq] at hd
      subst hd
      refine ⟨by simp [challenge], by simp [challenge], ?_⟩
      unfold PathValidationState.CanExpand
      simp only [true_iff]
      decide
    | 0, hd => simp [newPath] at hd
    | 2, hd => simp [newPath] at hd
    | n + 3, hd => simp [newPath] at hd
  · exfalso
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp [newPath] at hi; omega
    rcases this with rfl | rfl | rfl | rfl <;> revert need <;> decide

/-! ## Recovery -/

/-- RFC 9002 5.1 and 7.3.1: the client's acknowledgment of a 1200-byte
packet newly acknowledges an ack-eliciting packet, so it takes an RTT
sample, and the window, in slow start, grows by the bytes acknowledged. -/
theorem client_recovery :
    Recovery.RttSampleOk true true ∧
      Recovery.ControllerStep 1200 2400 30 (Recovery.Controller.initial 12000) (.acked 1 1200 false)
        { congestionWindow := 13200, ssthresh := none, recoveryStart := none } := by
  refine ⟨fun _ => rfl, ?_⟩
  exact .ackSlowStart (by simp [Recovery.Controller.InRecovery, Recovery.Controller.initial])
    (by simp [Recovery.Controller.EndsRecovery, Recovery.Controller.initial])
    (by simp [Recovery.Controller.SlowStart, Recovery.Controller.initial])

/-- RFC 9002 6.2.4: when the PTO for the application data space expires, the
sender sends an ack-eliciting probe in that space. -/
theorem client_probes : Recovery.ProbeOk .appData [⟨.appData, true, false⟩] false :=
  ⟨by simp, .inl ⟨⟨.appData, true, false⟩, by simp, rfl⟩⟩

/-! ## The close -/

/-- RFC 9000 10.2, 10.2.1: the client sends CONNECTION_CLOSE and enters the
closing state, sends nothing but CONNECTION_CLOSE there, and its state is
then discarded. -/
theorem client_closes :
    Connection.CloseStep .open (.sent [.connectionCloseApp 0 []]) .closing ∧
      Connection.ClosingSendOk .closing [.connectionCloseApp 0 []] false 0 0 ∧
      Connection.CloseStep .closing .periodEnds .discarded :=
  ⟨.sendClose ⟨.connectionCloseApp 0 [], by simp, trivial⟩, ⟨by simp, by simp⟩, .endClosing⟩

/-! ## All at once -/

/-- The rules of `rfc/quic`, met at once by one connection that sends,
accepts, answers, acknowledges, delivers, validates, recovers and closes. -/
theorem satisfiable :
    PayloadSendOk clientCtx clientSend clientFrames clientPayload ∧
    PayloadAcceptAllowed serverPacket serverRecv clientPayload clientFrames ∧
    FrameResponsesOk clientRecv (.pathChallenge challenge) clientFrames ∧
    Connection.HandshakeDoneSent .server true serverOneRtt ∧
    Connection.AckSentInTime .oneRtt 25 10 (some 20) ∧
    Connection.AckResponseOk true [[.ack 0 0 0 [] none]] ∧
    Machines.Run Streams.SendStep Machines.SendPart.exampleStates Machines.SendPart.exampleEvents ∧
    Machines.Run Streams.RecvStep Machines.RecvPart.exampleStates Machines.RecvPart.exampleEvents ∧
    Streams.OrderedDelivery streamBytes request ∧
    Streams.DeliveryAvailable streamBytes (fun n => n ≤ request.length) ∧
    Streams.OutOfOrderBuffered 1000 streamBytes streamBytes 0 ∧
    PathMtuRevalidated false newPath ∧
    Recovery.RttSampleOk true true ∧
    Recovery.ControllerStep 1200 2400 30 (Recovery.Controller.initial 12000) (.acked 1 1200 false)
      { congestionWindow := 13200, ssthresh := none, recoveryStart := none } ∧
    Recovery.ProbeOk .appData [⟨.appData, true, false⟩] false ∧
    Connection.CloseStep .open (.sent [.connectionCloseApp 0 []]) .closing ∧
    Connection.ClosingSendOk .closing [.connectionCloseApp 0 []] false 0 0 ∧
    Connection.CloseStep .closing .periodEnds .discarded :=
  ⟨client_sends, server_accepts, client_responds, server_handshake_done, client_acks.1,
    client_acks.2, Machines.SendPart.example_run, Machines.RecvPart.example_run,
    server_delivers.1, server_delivers.2.1, server_delivers.2.2, server_validates.1,
    client_recovery.1, client_recovery.2, client_probes, client_closes.1, client_closes.2.1,
    client_closes.2.2⟩

/-! ## Doing nothing breaks the MUST-act rules -/

/-- A small challenge whose response validated the address, after which the
endpoint sends nothing more on the path. -/
def smallOnly : List PathValidationEvent :=
  [.received 40 [], .sent ⟨true, [challenge], 100, False⟩, .received 100 [challenge]]

/-- Where the RFC requires an endpoint to act, the endpoint that does
nothing breaks the rule:
* RFC 9000 19.17: no PATH_RESPONSE to a PATH_CHALLENGE;
* RFC 9001 4.1.2: no HANDSHAKE_DONE from a server whose handshake is
  complete;
* RFC 9000 13.2.1: no acknowledgment of an ack-eliciting packet;
* RFC 9000 2.2: received bytes that can never be delivered;
* RFC 9000 8.2.1, 8.2.3: no second, expanded path validation after a small
  one validated the address;
* RFC 9002 6.2.4: no probe when the PTO expires (and nothing declared
  lost). -/
theorem do_nothing_fails :
    ¬ FrameResponsesOk clientRecv (.pathChallenge challenge) [] ∧
    ¬ Connection.HandshakeDoneSent .server true [] ∧
    ¬ Connection.AckSentInTime .oneRtt 25 10 none ∧
    ¬ Streams.DeliveryAvailable streamBytes (fun n => n = 0) ∧
    ¬ PathMtuRevalidated false smallOnly ∧
    ¬ Recovery.ProbeOk .appData [] false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have := h.1 _ .pathResponse
    simp at this
  · intro h
    obtain ⟨p, rest, e, -⟩ := (h ⟨rfl, rfl⟩).1
    cases e
  · intro h
    obtain ⟨t, e, -⟩ := h
    cases e
  · intro h
    have := h 3 (fun i lt => by
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> simp [streamBytes, request])
    simp at this
  · intro h
    rcases h.2 3 (by simp [smallOnly]) (by decide) (by
      unfold PathValidationState.CanExpand
      decide) with ⟨j, d, le, hj, _, big⟩ | ⟨j, le, hj, mtu⟩
    · have : j = 3 ∨ 3 < j := by omega
      rcases this with rfl | lt
      · simp [smallOnly] at hj
      · obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hj
        have h3 : j < 3 := by simpa [smallOnly] using hlt
        omega
    · have : j = 3 := by simp [smallOnly] at hj; omega
      subst this
      revert mtu
      decide
  · intro h
    simp [Recovery.ProbeOk] at h

/-! ## Transport parameters, keys, idleness and recovery of the same connection -/

/-- The client's first Source Connection ID. -/
def clientScid : Bytes := [0xc1, 0x1e, 0x47, 0x01]

/-- The client's transport parameters: initial_source_connection_id and
initial_max_data of 1000 (the varint 0x43e8). -/
def clientParams : Connection.ParameterList :=
  [(Connection.initialSourceConnectionId, clientScid), (Connection.initialMaxData, [0x43, 0xe8])]

/-- What the server saw in the handshake: the client's first Source
Connection ID, and no Retry. -/
def serverIds : Connection.HandshakeIds := ⟨clientScid, [8, 3, 9, 4, 0xc8, 0xf0, 0x3e, 0x51], none⟩

theorem client_params_valid : ∀ p ∈ clientParams, ¬ Connection.InvalidValue p.1 p.2 := by
  intro p mem
  simp only [clientParams, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · simp [Connection.InvalidValue, Connection.IntegerParameterId, clientScid,
      Connection.initialSourceConnectionId, Connection.maxIdleTimeout, Connection.maxUdpPayloadSize,
      Connection.initialMaxData, Connection.initialMaxStreamDataBidiLocal,
      Connection.initialMaxStreamDataBidiRemote, Connection.initialMaxStreamDataUni,
      Connection.initialMaxStreamsBidi, Connection.initialMaxStreamsUni, Connection.ackDelayExponent,
      Connection.maxAckDelay, Connection.activeConnectionIdLimit, Connection.statelessResetToken,
      Connection.disableActiveMigration, Connection.preferredAddress,
      Connection.originalDestinationConnectionId, Connection.retrySourceConnectionId]
  · have v : IntegerValue 1000 [0x43, 0xe8] := ⟨1, by decide⟩
    simp only [Connection.InvalidValue, Connection.IntegerParameterId, not_or, not_and, not_exists]
    refine ⟨fun _ h => h 1000 v, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Connection.statelessResetToken, Connection.initialMaxData, Connection.maxUdpPayloadSize,
        Connection.ackDelayExponent, Connection.maxAckDelay, Connection.disableActiveMigration,
        Connection.activeConnectionIdLimit, Connection.initialMaxStreamsBidi,
        Connection.initialMaxStreamsUni, Connection.preferredAddress,
        Connection.originalDestinationConnectionId, Connection.initialSourceConnectionId,
        Connection.retrySourceConnectionId]

/-- RFC 9000 7.3, 7.4, 18.2: the client's parameters meet the sender rules,
and the server, finding no error, does not close. -/
theorem params_exchanged :
    Connection.ParametersSendOk .client false clientScid clientParams ∧
      Connection.ParametersOutcomeOk .server serverIds clientParams none := by
  constructor
  · refine ⟨by decide, client_params_valid, ?_, ?_, rfl⟩
    · intro _ p mem
      simp only [clientParams, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl <;>
        simp [Connection.ServerOnly, Connection.initialSourceConnectionId, Connection.initialMaxData,
          Connection.originalDestinationConnectionId, Connection.preferredAddress,
          Connection.retrySourceConnectionId, Connection.statelessResetToken]
    · intro h
      exact absurd h (by decide)
  · intro codes h
    cases h with
    | invalid mem inv => exact client_params_valid _ mem inv
    | serverOnly _ mem so =>
      simp only [clientParams, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl <;>
        simp [Connection.ServerOnly, Connection.initialSourceConnectionId, Connection.initialMaxData,
          Connection.originalDestinationConnectionId, Connection.preferredAddress,
          Connection.retrySourceConnectionId, Connection.statelessResetToken] at so
    | noInitialScid h => cases h
    | noOriginalDcid r => cases r
    | noRetryScid r => cases r
    | unexpectedRetryScid r => cases r
    | initialScidMismatch h ne =>
      simp only [clientParams, parameterValue, serverIds] at h ne
      cases h
      exact ne rfl
    | originalDcidMismatch r => cases r
    | retryScidMismatch r => cases r

/-- RFC 9002 5.3: the client's first RTT sample is 30 ms; its second, 40 ms
with an acknowledgment delay of 5 ms, after confirmation. -/
def firstEstimate : Recovery.RttEstimator := ⟨30, 30, 15⟩
def secondEstimate : Recovery.RttEstimator := ⟨30, 245 / 8, 395 / 32⟩

/-- The recovery rules of RFC 9002 on the client's samples, loss detection,
congestion window, timers and key discard, met by real values: the first
sample sets the estimator; the second is smoothed with the acknowledgment
delay subtracted (adjusted 35 ms); a packet three below the largest
acknowledged is declared lost; the PTO period is above the timer
granularity; a 1200-byte packet fits the window; discarding the Initial keys
removes their bytes in flight. -/
theorem client_recovery_more :
    Recovery.RttUpdateOk true true (Recovery.initialEstimator 333) 30 0 firstEstimate ∧
    Recovery.RttUpdateOk false true firstEstimate 40 5 secondEstimate ∧
    Recovery.AckDelayUsedOk true false 5 25 5 ∧
    Recovery.TimeThresholdOk 1 (9 / 8 * 30) ∧
    Recovery.LossDeclarationOk 3 (9 / 8 * 30) 100 4 false false ⟨1, 10, true, true, 1200⟩ true ∧
    Recovery.PtoPeriodOk 1 (Recovery.ptoPeriod 1 25 secondEstimate .appData 0) ∧
    Recovery.CongestionSendOk 1200 13200 1200 .window ∧
    Recovery.KeyDiscardOk 2400 1200 [⟨0, 0, true, true, 1200⟩] [] ∧
    Recovery.ProbeDatagramsOk 1 := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ⟨rfl, by simp⟩, ?_⟩
  · simp [Recovery.MinRttAfterSample, firstEstimate]
  · intro _
    norm_num [firstEstimate]
  · intro h
    exact absurd h (by decide)
  · norm_num [Recovery.MinRttAfterSample, firstEstimate, secondEstimate]
  · intro h
    exact absurd h (by decide)
  · intro _
    left
    refine ⟨?_, .inl ?_⟩ <;> norm_num [Recovery.adjustedRtt, firstEstimate, secondEstimate]
  · intro _
    left
    norm_num
  · intro h
    exact absurd h (by decide)
  · norm_num [Recovery.TimeThresholdOk]
  · intro _
    left
    exact ⟨rfl, rfl, by decide, .inl (by decide)⟩
  · norm_num [Recovery.PtoPeriodOk, Recovery.ptoPeriod, secondEstimate]
  · simp [Recovery.CongestionSendOk]
  · simp [Recovery.ProbeDatagramsOk]

/-- RFC 9000 7.5, 10.1, 10.2.2; RFC 9001 4.9: the connection's CRYPTO buffer,
idle timeout, key discard and close response. -/
theorem client_connection :
    Connection.CryptoBufferOk 4096 ∧
    Connection.IdlePeriodOk (Connection.effectiveIdleTimeout 30000 10000) 100 (some 10000) ∧
    Connection.KeysDiscardedOk .client true false true false false ∧
    Connection.CloseResponseOk [[.connectionCloseQuic 0 0 []]] := by
  refine ⟨by simp [Connection.CryptoBufferOk], ?_, ⟨fun _ _ => rfl, fun h => absurd h (by decide),
    fun _ => rfl⟩, ⟨by simp, ?_⟩⟩
  · simp only [Connection.IdlePeriodOk, Connection.effectiveIdleTimeout]
    norm_num
  · intro fs mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    subst mem
    exact ⟨_, List.mem_singleton_self _, trivial⟩

/-- The rules of `rfc/quic` met at once by the connection of this file:
`satisfiable` and the transport parameters, recovery and connection rules
above. -/
theorem satisfiable_all :
    (PayloadSendOk clientCtx clientSend clientFrames clientPayload ∧
      PayloadAcceptAllowed serverPacket serverRecv clientPayload clientFrames ∧
      FrameResponsesOk clientRecv (.pathChallenge challenge) clientFrames ∧
      Connection.HandshakeDoneSent .server true serverOneRtt) ∧
    (Connection.ParametersSendOk .client false clientScid clientParams ∧
      Connection.ParametersOutcomeOk .server serverIds clientParams none) ∧
    (Recovery.RttUpdateOk true true (Recovery.initialEstimator 333) 30 0 firstEstimate ∧
      Recovery.RttUpdateOk false true firstEstimate 40 5 secondEstimate ∧
      Recovery.LossDeclarationOk 3 (9 / 8 * 30) 100 4 false false ⟨1, 10, true, true, 1200⟩ true) ∧
    (Connection.CryptoBufferOk 4096 ∧
      Connection.IdlePeriodOk (Connection.effectiveIdleTimeout 30000 10000) 100 (some 10000) ∧
      Connection.KeysDiscardedOk .client true false true false false) :=
  ⟨⟨satisfiable.1, satisfiable.2.1, satisfiable.2.2.1, satisfiable.2.2.2.1⟩, params_exchanged,
    ⟨client_recovery_more.1, client_recovery_more.2.1, client_recovery_more.2.2.2.2.1⟩,
    ⟨client_connection.1, client_connection.2.1, client_connection.2.2.1⟩⟩

/-- RFC 9000 7.3: "An endpoint MUST treat the absence of the
initial_source_connection_id transport parameter from either endpoint ...
as a connection error of type TRANSPORT_PARAMETER_ERROR": a client that sends
no parameters, and a server that does not close on that, each break the
rules. -/
theorem do_nothing_fails_params :
    ¬ Connection.ParametersSendOk .client false clientScid [] ∧
    ¬ Connection.ParametersOutcomeOk .server serverIds [] none := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h.2.2.2.2
    simp [parameterValue] at this
  · simp only [Connection.ParametersOutcomeOk] at h
    exact h _ (.noInitialScid rfl)

end QuicSpec.Satisfiable
