import QuicTlsQuiet

/-!
# The client handshake run on TLS's full client walk (RFC 9001 sections 4.1.3, 4.1.4, 8.1, 8.2)

`handshakeService` (TlsQuicServiceExample) is TLS's client walk through both
Finished messages. This file runs a QUIC client connection over it, with the
TLS bytes the walk produces and takes:

* `flightTrace`: the client writes and sends its ClientHello, lets the clock
  move (walk position 1), receives the server's Initial with the ServerHello,
  delivers it, installs both Handshake secrets, lets the clock move (position
  4), then receives the server's Handshake packet with EncryptedExtensions,
  Certificate, CertificateVerify and Finished and delivers them.
  `flight_tls_quiet`: it meets `TlsQuiet`, and both of its waits are applied
  (`flight_advances`).
* `heldFinishedTrace`: the same, then the clock moves before the client takes
  its Finished from TLS. `held_finished_not_quiet`: it breaks `TlsQuiet` (by
  cases on TLS's six quiet positions: 1, 4, 5, 6, 7 fail `taken`, 11 fails
  `written`).

The walk cannot complete a QUIC handshake. Under the fit, a completion carries
the application protocol TLS selected (`CompletesFrom`, RFC 9001 section 8.1),
and this walk selected none (`handshake_alpn_none`), so the only completion
step closes the connection (`complete_none_ends`). The server's
quic_transport_parameters carry neither original_destination_connection_id nor
initial_source_connection_id (RFC 9000 section 7.3), so no parameter record
the fit allows passes a client's checks (`handshake_parameters_refused`).
-/

namespace QuicConnSpec.TlsFit

open QuicSpec
open TlsEngine (Codec QuicTlsService)
open TlsEngine.QuicExample (handshakeService)

/-! ## Why the walk cannot complete a QUIC handshake -/

section Blockers

open TlsEngine.QuicExample
open TlsEngine.HandshakeExample (quicEE serverParams)

section Alpn

open TlsEngine TlsEngine.HandshakeExample

theorem clientState1_alpn : clientState1.selectedAlpn = none := by
  simp [clientState1, clientState0, shared, start, commitMessage, applyMessage, installEarly,
    quicHello_noPsk, append]

theorem clientState2_alpn : clientState2.selectedAlpn = none := by
  simp [clientState2, clientState1, clientState0, shared, start, commitMessage, applyMessage,
    installEarly, quicHello_noPsk, serverHello_notRetry, serverHello_suite, installHandshake, append,
    serverHello_selected]

/-- RFC 9001 section 8.1: the walk's EncryptedExtensions has no
application_layer_protocol_negotiation extension (16), so the client selected
no application protocol. -/
theorem clientState3_alpn : clientState3.selectedAlpn = none := by
  simp +decide [clientState3, commitMessage, applyMessage, append, clientState2_is.1, quicEE, findExt]

theorem clientState4_alpn : clientState4.selectedAlpn = none := by
  have own : ¬ (Side.server = certQuicConfig.side) := by simp [certQuicConfig, quicConfig, config]
  simp [clientState4, commitMessage, applyMessage, append, clientState3_is.1, own, clientState3_alpn]

theorem clientState5_alpn : clientState5.selectedAlpn = none := by
  simp [clientState5, commitMessage, applyMessage, append, clientState4_is.1, clientState4_alpn]

theorem clientState6_alpn : clientState6.selectedAlpn = none := by
  simp only [clientState6, commitMessage, applyMessage, append, clientState5_is.1, installApplication,
    setTraffic]
  repeat' split
  all_goals simp [clientState5_alpn]

theorem clientState7_alpn : clientState7.selectedAlpn = none := by
  simp only [clientState7, commitMessage, applyMessage, append, clientState6_is.1, setTraffic]
  repeat' split
  all_goals exact clientState6_alpn

end Alpn

/-- No state of the walk has selected an application protocol. -/
theorem handshake_alpn_none : ∀ c ∈ handshakeService.states, c.selectedAlpn = none := by
  intro c mem
  simp only [handshakeService, handshakeStates, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | exact clientState1_alpn | exact clientState2_alpn | exact clientState3_alpn |
      exact clientState4_alpn | exact clientState5_alpn | exact clientState6_alpn |
      exact clientState7_alpn


/-- RFC 9001 section 8.1: under the fit, every completion of a run over this
walk carries no application protocol. -/
theorem handshake_completion_none {run : Run} (completes : CompletesFrom handshakeService run)
    (event : run.event n = .complete true true protocol) : protocol = none := by
  obtain ⟨c, mem, _, _, alpn⟩ := completes n protocol event
  rw [← alpn, handshake_alpn_none c mem]

/-- RFC 9001 section 8.1: "endpoints MUST immediately close a connection ...
if an application protocol is not negotiated". A completion with no protocol
leaves the connection closing. -/
theorem complete_none_ends (step : Step s (.complete true true none) out t) : ¬ Live t.phase := by
  cases step with
  | completeClient _ _ _ _ alpn => obtain ⟨_, h, _⟩ := alpn; cases h
  | completeServer _ _ _ _ alpn => obtain ⟨_, h, _⟩ := alpn; cases h
  | missingParameters => simp [closing, Live]
  | noProtocol => simp [closing, Live]

/-- The server's quic_transport_parameters as a sequence: initial_max_data
(0x04) of 65536, and nothing else. -/
def serverSeq : List (Nat × List UInt8) := [(0x04, [0x80, 0x01, 0x00, 0x00])]

theorem server_params_encoded : TransportParametersEnc serverSeq serverParams := by
  have split : serverParams = ([0x04, 0x04] ++ [0x80, 0x01, 0x00, 0x00]) ++ [] := rfl
  rw [split]
  exact .cons ⟨[0x04, 0x04], .cons (b := [0x04]) ⟨0, by decide⟩
    (.cons (b := [0x04]) ⟨0, by decide⟩ .nil), rfl⟩ .nil

/-- RFC 9000 section 7.3: a client MUST treat "the absence of the
initial_source_connection_id transport parameter from either endpoint or the
absence of the original_destination_connection_id transport parameter from the
server" as a connection error. The server's extension data read as a record
has no initial_source_connection_id, so it fails a client's checks. -/
theorem server_parameters_refused (enc : TransportParametersEnc ps serverParams)
    (decode : ParametersDecode .server ps p) : ¬ ParameterValues .client p := by
  obtain rfl := transport_parameters_unique enc server_params_encoded
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, source, -⟩ := decode
  have none_ : p.sourceId = none := by rw [source]; rfl
  intro values
  unfold ParameterValues at values
  have := values.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [none_] at this
  cases this

/-- RFC 9001 section 8.2 and RFC 9000 section 7.3: under the parameters fit, a
client over this walk is handed only records that fail its checks, so
`Step.parameters` never applies and the record can only close the connection
(`Step.badParameters`). -/
theorem handshake_parameters_refused {run : Run} (fits : ParametersFrom handshakeService run)
    (client : (run.state n).role = .client) (event : run.event n = .parameters p) :
    ¬ ParameterValues .client p := by
  obtain ⟨level, m, exts, body, ps, took, peer, found, enc, decode⟩ := fits n p event
  rw [client] at peer decode
  cases m <;> simp [PeerExtensions] at peer
  rename_i ee
  subst peer
  have eeIs : ee = quicEE := by
    simp [handshakeService, handshakeEvents] at took
    exact took.2
  subst eeIs
  have body_ : body = serverParams := by
    simp [quicEE, Tls.findExt, TlsEngine.transportParametersType] at found
    exact found.symm
  subst body_
  exact server_parameters_refused enc decode

end Blockers

/-! ## The client run up to the server's Finished -/

section Run

open QuicConnSpec.TrackedWitness (pad pad_eq mem_pad pad_any pad_all pad_bytes flushed sendOut atMost_empty clocked initial_smoothed received)

/-- The server's Source Connection ID. -/
def srvId : List UInt8 := List.replicate 8 9

/-- The ServerHello TLS takes at Initial (walk event 1). -/
def shBytes : List UInt8 :=
  exampleCodec.encode (.serverHello TlsEngine.HandshakeExample.serverHello)

def eeBytes : List UInt8 := exampleCodec.encode (.encryptedExtensions TlsEngine.HandshakeExample.quicEE)
def certBytes : List UInt8 := exampleCodec.encode (.certificate TlsEngine.QuicExample.quicCertificate)
def cvBytes : List UInt8 := exampleCodec.encode (.certificateVerify TlsEngine.HandshakeExample.certVerify)
def finBytes : List UInt8 := exampleCodec.encode (.finished TlsEngine.QuicExample.serverFin)

/-- The server's Handshake flight TLS takes (walk events 4 to 7), in one
CRYPTO frame. -/
def flightBytes : List UInt8 := eeBytes ++ certBytes ++ cvBytes ++ finBytes

theorem shBytes_length : shBytes.length = 90 := by decide +kernel
theorem flightBytes_length : flightBytes.length = 223 := by decide +kernel
theorem shBytes_len : shBytes.length < 1000 := by rw [shBytes_length]; decide
theorem flightBytes_len : flightBytes.length < 1000 := by rw [flightBytes_length]; decide

theorem shBytes_ne : shBytes ≠ [] := by
  intro e; have := congrArg List.length e
  simp [shBytes, TlsEngine.Codec.encode, Tls.handshakeG, Tls.u8] at this

/-- The frames of a server packet carrying `data` at offset 0. RFC 9000
section 14.1: a server's ack-eliciting Initial packets reach 1200 bytes, here
with PADDING frames (1164 bytes of frames with this header, `serverSize`);
a Handshake packet is not padded. -/
def srvFrames (space : Space) (data : List UInt8) : List Frame :=
  if space = .initial then [.crypto 0 data] ++ pad (1164 - FrameBytes (.crypto 0 data))
  else [.crypto 0 data]

/-- RFC 9000 sections 17.2.2 and 17.2.4: the encoded size of a server packet
to the client's ID [1] from the server's ID, with no token and a one-byte
packet number (`PacketBytes`). -/
def serverSize (space : Space) (data : List UInt8) : Nat :=
  PacketBytes space [1] srvId [] 1 (FramesBytes (srvFrames space data))

/-- A server packet to the client's ID [1] from the server's ID, carrying one
CRYPTO frame with `data` at offset 0, alone in its datagram, of its encoded
size. -/
def srvPacket (space : Space) (data : List UInt8) : Packet :=
  { source := exampleAddress, space := space, number := 0, bits := 8, truncated := 0,
    bytes := serverSize space data, datagramBytes := serverSize space data, version := 1,
    destinationId := [1], leadId := [1],
    sourceId := some srvId, token := [], generation := 0, fixedBit := true,
    reservedZero := true, authenticated := true, frames := srvFrames space data }

/-- RFC 9000 sections 7 and 17.2.2: the server's Initial with the ServerHello. -/
def siPacket : Packet := srvPacket .initial shBytes

/-- RFC 9000 section 17.2.4: the server's Handshake packet with its flight. -/
def hsPacket : Packet := srvPacket .handshake flightBytes

/-- RFC 9000 section 19.1: PADDING frames change nothing when received. -/
theorem frames_pad {s : Machine} {p : Packet} (live : Live s.phase) (k : Nat) :
    Frames s p (pad k) (.ok [] s) := by
  rw [pad_eq]
  induction k with
  | zero => exact .nil
  | succ k ih => simpa [List.replicate_succ] using Frames.cons live FrameStep.padding ih

@[simp] theorem pad_cost (k : Nat) : ((pad k).map FrameCost).sum = k := by
  rw [pad_eq]; simp [FrameCost]

set_option linter.unusedSimpArgs false in
/-- RFC 9000 section 14.1: the server's Initial is 1200 bytes: a 94-byte
CRYPTO frame with the ServerHello and 1070 PADDING frames (review 1907 item 3). -/
theorem si_size : serverSize .initial shBytes = 1200 := by
  simp [-List.reduceReplicate, serverSize, srvFrames, srvId, PacketBytes, FrameBytes, VarintBytes,
    TagBytes, frames_bytes_append, shBytes_length]

set_option linter.unusedSimpArgs false in
/-- The server's Handshake packet carries its own length: 262 bytes for the
223 bytes of its flight. -/
theorem hs_size : serverSize .handshake flightBytes = 262 := by
  simp [-List.reduceReplicate, serverSize, srvFrames, srvId, PacketBytes, FrameBytes, VarintBytes,
    TagBytes, FramesBytes, flightBytes_length]

/-- The state after a CRYPTO frame of `data` at offset 0 at `space`. -/
def cryptoIn (s : Machine) (space : Space) (data : List UInt8) : Machine :=
  { s with crypto := setAt s.crypto space (rxCrypto data 0),
           receiveHigh := setAt s.receiveHigh space (max (s.receiveHigh space) (0 + data.length)) }

/-- The state after TLS grants `more` bytes of read credit at `space`. -/
def credited (s : Machine) (space : Space) (more : Nat) : Machine :=
  { s with readCredit := setAt s.readCredit space (s.readCredit space + more) }

/-- The state after the connection delivers all of `data` at `space`. -/
def delivered (s : Machine) (space : Space) (data : List UInt8) : Machine :=
  { s with crypto := setAt s.crypto space (rxCrypto data data.length),
           readCredit := setAt s.readCredit space (s.readCredit space - data.length) }

/-- The output of `Step.receive` with no migration and no validation. -/
def recvOut (s : Machine) (p : Packet) (out : List Effect) (target : Machine) : List Effect :=
  authenticationEffect s ++ out ++
    (if false && target.validated p.source && decide (p.source.host ≠ target.lastValidated.host)
      then [.recoveryReset] else []) ++
    (if s.role = .server ∧ p.space = .handshake ∧ s.discarded .initial = false
      then [.recoveryDiscard .initial] else [])

noncomputable def h5 : Machine := received h4 siPacket (cryptoIn h4 .initial shBytes)
noncomputable def h6 : Machine := credited h5 .initial shBytes.length
noncomputable def h7 : Machine := delivered h6 .initial shBytes
noncomputable def h8 : Machine :=
  { h7 with readKeys := setAt h7.readKeys .handshake true, tlsReadLevel := .handshake }
noncomputable def h9 : Machine :=
  { h8 with writeKeys := setAt h8.writeKeys .handshake true, tlsWriteLevel := .handshake }
noncomputable def h10 : Machine := clocked h9 2
noncomputable def h11 : Machine := received h10 hsPacket (cryptoIn h10 .handshake flightBytes)
noncomputable def h12 : Machine := credited h11 .handshake flightBytes.length
noncomputable def h13 : Machine := delivered h12 .handshake flightBytes
noncomputable def h14 : Machine := clocked h13 3

set_option linter.unusedSimpArgs false in
/-- Evaluates the premises of a step on this section's concrete states. -/
macro "rsimp" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp [-List.reduceReplicate, Frame.isAck, List.filter_cons,
  h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, cryptoIn, credited, delivered,
  srvPacket, srvFrames, si_size, hs_size, pad_cost, siPacket, hsPacket, srvId, rxCrypto, received, clocked, BurstLimit, initial_smoothed,
  peerMaxAckDelay, exampleWritten, exampleStart, exampleConfig, exampleAddress, helloHdr,
  helloFrames, exampleBytes_len, exampleBytes_ne, shBytes_ne, shBytes_length, flightBytes_length, initial,
  List.foldl_append, frames_bytes_append, FrameBytes,
  PacketBytes, TagBytes, SampleRoom, VarintBytes,
  recordSend, flushed, expirePaths, CurrentBytes, OutstandingBytes,
  FlightBytes, SpaceFlight, Live, Retiring, KeysSpent, Unusable, SendFrame, FrameAllowed,
  WellFormedFrame, OldLevelFrame, UsableDestination, ActivePeer, PeerCid, NumberEncoding,
  IdOnPath, Probing, ProbingFrame, SendPermit, InFlight, CountsInFlight,
  Eliciting, CloseFrame, ExceedsConfidentiality, SpaceAead, InitialWindow, Error.code,
  Error.Transport, SentHeld, setAt, usableCid, IdleDue, EffectiveIdle, sendFrameState, Tracked,
  creditNew, creditBytes, Known, observePath, recordReceive, applyGeneration, discard,
  ImmediateAck, Expected, WindowFloor, ackDue, countEcn, Routable, PacketVersionAllowed,
  AcceptsDestination, DecodeNumber, SerialArithmetic.Quic.appendixCandidate,
  SerialArithmetic.Quic.window, SerialArithmetic.Quic.quicLimit, FrameCost, Fresh, ClientToken,
  SmallInitial, OldKeysAfterNew, MigrationAllowed, ReceiveFull, EcnFull, WindowBlocked,
  CarriesStreamFrame, ChallengeFrames, ChosenId, authenticationEffect,
  Space.rank, List.range_succ, List.range_zero] $[$loc]?)

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

theorem h4_crypto (sp : Space) : h4.crypto sp = ⟨fun _ => none, 0⟩ ∧ h4.receiveHigh sp = 0 := by
  cases sp <;> rsimp

/-- The CRYPTO frame of a server packet into an empty buffer. -/
theorem crypto_frames (s : Machine) (space : Space) (data : List UInt8) (short : data.length < 1000)
    (live : Live s.phase) (gen : applyGeneration s (srvPacket space data) = s)
    (empty : s.crypto space = ⟨fun _ => none, 0⟩) (keep : s.cryptoDiscarding = false)
    (buffer : s.config.cryptoBuffer = 65536)
    (old : space.rank < s.tlsReadLevel.rank → data.length ≤ s.receiveHigh space) :
    Frames (applyGeneration s (srvPacket space data)) (srvPacket space data)
      (srvPacket space data).frames (.ok [] (cryptoIn s space data)) := by
  rw [gen]
  have insert : Insert (s.crypto (srvPacket space data).space) 0 data (rxCrypto data 0) := by
    refine ⟨by omega, ?_, fun i => ?_⟩
    · simp [srvPacket, empty, rxCrypto]
    · simp [srvPacket, empty, rxCrypto]
  have room : CryptoRoom s.config.cryptoBuffer (rxCrypto data 0) := by
    refine ⟨AtMost.le (Nat.zero_le _) (AtMost.none fun i ⟨_, present, notFront⟩ => notFront
        ⟨Nat.zero_le _, fun j _ hj => ?_⟩), fun items d m => Nat.le_trans
        (rx_held data items d fun i mem => ⟨(m i mem).1, (m i mem).2.2 i (m i mem).1 (by omega)⟩)
        (by rw [buffer]; omega)⟩
    have : i < data.length := by
      apply Classical.byContradiction
      intro ge
      exact present (by simp [rxCrypto]; omega)
    simp [rxCrypto]; omega
  have frame : FrameStep s (srvPacket space data) (.crypto 0 data) [] (cryptoIn s space data) :=
    .crypto keep insert room (by simpa [srvPacket] using old)
  have live' : Live (cryptoIn s space data).phase := live
  show Frames s (srvPacket space data) (srvFrames space data) (.ok [] (cryptoIn s space data))
  unfold srvFrames
  split
  · have h := Frames.cons live frame (frames_pad live' (p := srvPacket space data)
      (1164 - FrameBytes (.crypto 0 data)))
    simpa using h
  · exact .cons live frame .nil

/-- A receive step whose frames emit nothing gives TLS no bytes. -/
@[simp] theorem recv_delivers (sp : Space) (s : Machine) (p : Packet) (t : Machine) :
    DeliveredData sp (recvOut s p [] t) = [] := by
  unfold recvOut authenticationEffect
  by_cases h1 : s.authenticated = true <;>
    by_cases h2 : (s.role = .server ∧ p.space = .handshake ∧ s.discarded .initial = false) <;>
    simp [h1, h2, DeliveredData]

/-! ### The steps -/

theorem siRecv : Step h4 (.packet siPacket) (recvOut h4 siPacket [] (cryptoIn h4 .initial shBytes)) h5 := by
  have frames := crypto_frames h4 .initial shBytes shBytes_len (by rsimp) (by rsimp)
    (h4_crypto .initial).1 (by rsimp) (by rsimp) (by rsimp)
  exact .receive (validates := false) (migrate := false) (by rsimp)
    (by rsimp; exact ⟨0, by simp [ActiveLocal, LocalCid, setAt]; rfl⟩) rfl (by rsimp)
    rfl (by rsimp) (by rsimp) (by rsimp)
    (by rsimp) (by rsimp)
    (by rsimp) rfl (by intro full; rsimp at full) frames (fun h => by cases h)
    (by rsimp)

theorem siRead : Step h5 (.read .initial shBytes.length) [] h6 := .read (by rsimp)

theorem siDeliver : Step h6 (.deliver .initial shBytes)
    [.crypto .initial (h6.crypto .initial).delivered shBytes] h7 := by
  refine .deliver (by rsimp) (by rsimp) (by rsimp) ⟨?_, ?_, ?_⟩
  · rsimp
  · rsimp
  · intro i b at_
    rsimp
    simpa [rxCrypto] using at_

theorem hsReadSecret : Step h7 (.readSecret .handshake) [] h8 :=
  .readSecret (by rsimp) (by decide) (by rsimp) (by rsimp)
    (fun older lt => by cases older <;> rsimp at lt ⊢)

theorem hsWriteSecret : Step h8 (.writeSecret .handshake)
    (if Space.handshake = .handshake then [.recoveryHandshakeKeys] else []) h9 :=
  .writeSecret (by rsimp) (by decide) (by rsimp) (by rsimp) (by rsimp)
    (fun older lt => by cases older <;> rsimp at lt ⊢)

theorem wait2 : Step h9 (.clock 2) [] h10 :=
  .clock (by rsimp) (by rsimp) (by simp only [IdleDue, EffectiveIdle]; rsimp <;> omega)

theorem h10_crypto : h10.crypto .handshake = ⟨fun _ => none, 0⟩ ∧ h10.receiveHigh .handshake = 0 := by
  rsimp

theorem hsRecv : Step h10 (.packet hsPacket)
    (recvOut h10 hsPacket [] (cryptoIn h10 .handshake flightBytes)) h11 := by
  have frames := crypto_frames h10 .handshake flightBytes flightBytes_len (by rsimp) (by rsimp)
    h10_crypto.1 (by rsimp) (by rsimp) (by rsimp)
  exact .receive (validates := false) (migrate := false) (by rsimp)
    (by rsimp; exact ⟨0, by simp [ActiveLocal, LocalCid, setAt]; rfl⟩) rfl (by rsimp)
    rfl (by rsimp) (by rsimp) (by rsimp)
    (by rsimp) (by rsimp)
    (by rsimp) rfl (by intro full; rsimp at full) frames (fun h => by cases h)
    (by rsimp)

theorem hsRead : Step h11 (.read .handshake flightBytes.length) [] h12 := .read (by rsimp)

theorem hsDeliver : Step h12 (.deliver .handshake flightBytes)
    [.crypto .handshake (h12.crypto .handshake).delivered flightBytes] h13 := by
  refine .deliver (by rsimp) (by rsimp) (by rsimp) ⟨?_, ?_, ?_⟩
  · rsimp
  · rsimp
  · intro i b at_
    rsimp
    simpa [rxCrypto] using at_

theorem held : Step h13 (.clock 3) [] h14 :=
  .clock (by rsimp) (by rsimp) (by simp only [IdleDue, EffectiveIdle]; rsimp; omega)

theorem h7_role : h7.role = .client := by rsimp
theorem h8_role : h8.role = .client := by rsimp
theorem h13_live : Live h13.phase := by rsimp
theorem h9_live : Live h9.phase := by rsimp

/-! ### The traces -/

noncomputable def runState : Nat → Machine
  | 0 => exampleStart | 1 => h1 | 2 => h2 | 3 => h3 | 4 => h4 | 5 => h5 | 6 => h6 | 7 => h7
  | 8 => h8 | 9 => h9 | 10 => h10 | 11 => h11 | 12 => h12 | 13 => h13 | _ => h14

def runEvent : Nat → Event
  | 0 => .write .initial exampleBytes
  | 1 => .send .initial 0 1200 helloHdr helloFrames
  | 2 => .flush 1200
  | 3 => .clock 1
  | 4 => .packet siPacket
  | 5 => .read .initial shBytes.length
  | 6 => .deliver .initial shBytes
  | 7 => .readSecret .handshake
  | 8 => .writeSecret .handshake
  | 9 => .clock 2
  | 10 => .packet hsPacket
  | 11 => .read .handshake flightBytes.length
  | 12 => .deliver .handshake flightBytes
  | _ => .clock 3

noncomputable def runOutput : Nat → List Effect
  | 1 => sendOut h1 .initial 0 1200 helloHdr helloFrames
  | 2 => [.datagram 1200 exampleAddress]
  | 4 => recvOut h4 siPacket [] (cryptoIn h4 .initial shBytes)
  | 6 => [.crypto .initial (h6.crypto .initial).delivered shBytes]
  | 8 => if Space.handshake = .handshake then [.recoveryHandshakeKeys] else []
  | 10 => recvOut h10 hsPacket [] (cryptoIn h10 .handshake flightBytes)
  | 12 => [.crypto .handshake (h12.crypto .handshake).delivered flightBytes]
  | _ => []

theorem run_valid (n : Nat) (lt : n < 14) :
    Step (runState n) (runEvent n) (runOutput n) (runState (n + 1)) := by
  match n, lt with
  | 0, _ => exact helloWrite
  | 1, _ => exact helloSend
  | 2, _ => exact helloFlush
  | 3, _ => exact helloClock
  | 4, _ => exact siRecv
  | 5, _ => exact siRead
  | 6, _ => exact siDeliver
  | 7, _ => exact hsReadSecret
  | 8, _ => exact hsWriteSecret
  | 9, _ => exact wait2
  | 10, _ => exact hsRecv
  | 11, _ => exact hsRead
  | 12, _ => exact hsDeliver
  | 13, _ => exact held

/-- The client through the server's Finished: it sends its ClientHello, waits,
takes the ServerHello and both Handshake secrets, waits, and takes the server's
Handshake flight. -/
noncomputable def flightTrace : Trace where
  steps := 13
  state := runState
  event := runEvent
  output := runOutput
  start := example_start_ok
  valid n lt := run_valid n (by omega)

/-- The same client, which lets the clock move after the server's Finished is
delivered and before it takes its own Finished from TLS. -/
noncomputable def heldFinishedTrace : Trace where
  steps := 14
  state := runState
  event := runEvent
  output := runOutput
  start := example_start_ok
  valid n lt := run_valid n lt

/-! ### `TlsQuiet` met by `flightTrace` -/

theorem flight_advances : Advances flightTrace 3 ∧ Advances flightTrace 9 :=
  ⟨⟨by decide, 1, rfl, by show h3.now < 1; rsimp⟩, ⟨by decide, 2, rfl, by show h9.now < 2; rsimp⟩⟩

theorem flight_only_advance (adv : Advances flightTrace k) : k = 3 ∨ k = 9 := by
  obtain ⟨lt, now, event, _⟩ := adv
  match k, lt with
  | 0, _ | 1, _ | 2, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 10, _ | 11, _ | 12, _ =>
    simp [flightTrace, runEvent] at event
  | 3, _ => exact .inl rfl
  | 9, _ => exact .inr rfl

/-- A handshake message of the example codec, and its grammar. -/
theorem message_of (b : TlsEngine.Body) (short : (exampleCodec.encode b).length < 2 ^ 24) :
    Tls.handshakeG.syn ⟨b.msgType, b.enc⟩ ∧
      exampleCodec.encode b = Tls.handshakeG.enc ⟨b.msgType, b.enc⟩ := by
  refine ⟨?_, rfl⟩
  simp [TlsEngine.Codec.encode, Tls.handshakeG, Tls.u8, Tls.length_be] at short ⊢
  omega

theorem encode_ne (b : TlsEngine.Body) : exampleCodec.encode b ≠ [] := by
  intro e; have := congrArg List.length e
  simp [TlsEngine.Codec.encode, Tls.handshakeG, Tls.u8] at this

/-- The client that waits after its ClientHello and after both Handshake
secrets stands at walk position 4 at its second wait. -/
theorem flight_stage4 : StageAt handshakeService flightTrace 9 4 := by
  refine ⟨by simp [handshakeService, TlsEngine.QuicExample.handshakeEvents], ?_, ?_, ?_⟩
  · intro space
    cases space <;>
      simp [TlsSent, Trace.run, flightTrace, runEvent, handshakeService,
        TlsEngine.QuicExample.handshakeEvents, TlsEngine.eventsSent, LevelBytes, levelOf,
        exampleBytes, exampleCodec]
  · intro space
    refine ⟨[], ?_, no_message_in_empty⟩
    cases space <;>
      simp [TlsReceived, Trace.run, flightTrace, runOutput, sendOut, DeliveredData,
        authenticationEffect, handshakeService, TlsEngine.QuicExample.handshakeEvents,
        TlsEngine.eventsReceived, LevelBytes, levelOf, shBytes, exampleCodec]
  · simp [Secrets, secretOf, flightTrace, runEvent, runState, h7_role, h8_role, handshakeService,
      TlsEngine.QuicExample.handshakeEvents, TlsEngine.eventsSecrets, levelOf]

theorem flight_stage1 : StageAt handshakeService flightTrace 3 1 := by
  refine ⟨by simp [handshakeService, TlsEngine.QuicExample.handshakeEvents], ?_, ?_, ?_⟩
  · intro space
    rw [handshake_events_one]
    cases space <;>
      simp [TlsSent, Trace.run, flightTrace, runEvent, TlsEngine.eventsSent, LevelBytes, levelOf,
        exampleBytes, exampleCodec]
  · intro space
    refine ⟨[], ?_, no_message_in_empty⟩
    rw [handshake_events_one]
    simp [TlsReceived, Trace.run, flightTrace, runOutput, sendOut, DeliveredData,
      TlsEngine.eventsReceived, LevelBytes]
  · rw [handshake_events_one]
    simp [Secrets, secretOf, flightTrace, runEvent, TlsEngine.eventsSecrets]

/-- RFC 9001 sections 4.1.3 and 4.1.4: the client that hands TLS's output over
before each wait meets `TlsQuiet` on TLS's full walk, at positions 1 and 4
(`flight_advances`: both waits are clock steps that move time). -/
theorem flight_tls_quiet : TlsQuiet handshakeService flightTrace := by
  intro k adv _
  rcases flight_only_advance adv with rfl | rfl
  · refine ⟨1, flight_stage1, TlsEngine.QuicExample.handshakeService_quiet_one, ?_⟩
    rintro ⟨c, at1, server, _⟩
    simp [handshakeService, TlsEngine.QuicExample.handshakeStates] at at1
    subst at1
    rw [clientState1_unfinished] at server
    cases server
  · refine ⟨4, flight_stage4, (TlsEngine.QuicExample.handshakeService_quiet 4).mpr (by decide), ?_⟩
    rintro ⟨c, at4, server, _⟩
    simp [handshakeService, TlsEngine.QuicExample.handshakeStates] at at4
    subst at4
    rw [TlsEngine.QuicExample.clientState2_is.2.2.2.2.2.2.1] at server
    cases server

/-! ### `TlsQuiet` broken by `heldFinishedTrace` -/

/-- The Handshake bytes delivered before the held wait: the server's flight. -/
theorem held_received : TlsReceived heldFinishedTrace.run .handshake 13 = flightBytes := by
  simp [TlsReceived, Trace.run, heldFinishedTrace, runOutput, sendOut, DeliveredData,
    recv_delivers]

theorem held_sent : TlsSent heldFinishedTrace.run .handshake 13 = [] := by
  simp [TlsSent, Trace.run, heldFinishedTrace, runEvent]

theorem held_received_initial : TlsReceived heldFinishedTrace.run .initial 13 = shBytes := by
  simp [TlsReceived, Trace.run, heldFinishedTrace, runOutput, sendOut, DeliveredData,
    recv_delivers]

theorem eeBytes_len : (exampleCodec.encode (.encryptedExtensions TlsEngine.HandshakeExample.quicEE)).length < 1000 := by
  have := flightBytes_len; simp only [flightBytes, List.length_append] at this; exact (by unfold eeBytes at this; omega)
theorem certBytes_len : (exampleCodec.encode (.certificate TlsEngine.QuicExample.quicCertificate)).length < 1000 := by
  have := flightBytes_len; simp only [flightBytes, List.length_append] at this; exact (by unfold certBytes at this; omega)
theorem cvBytes_len : (exampleCodec.encode (.certificateVerify TlsEngine.HandshakeExample.certVerify)).length < 1000 := by
  have := flightBytes_len; simp only [flightBytes, List.length_append] at this; exact (by unfold cvBytes at this; omega)
theorem finBytes_len : (exampleCodec.encode (.finished TlsEngine.QuicExample.serverFin)).length < 1000 := by
  have := flightBytes_len; simp only [flightBytes, List.length_append] at this; exact (by unfold finBytes at this; omega)

/-- The Handshake bytes the first `p` walk events took, for `p` from 4 to 7. -/
theorem received_four : LevelBytes (levelOf .handshake)
    (TlsEngine.eventsReceived TlsEngine.HandshakeExample.retryCodec (handshakeService.events.take 4)) = [] := by
  simp [handshakeService, TlsEngine.QuicExample.handshakeEvents, TlsEngine.eventsReceived, LevelBytes,
    levelOf]

theorem received_five : LevelBytes (levelOf .handshake)
    (TlsEngine.eventsReceived TlsEngine.HandshakeExample.retryCodec (handshakeService.events.take 5)) =
      eeBytes := by
  simp [handshakeService, TlsEngine.QuicExample.handshakeEvents, TlsEngine.eventsReceived, LevelBytes,
    levelOf, eeBytes]

theorem received_six : LevelBytes (levelOf .handshake)
    (TlsEngine.eventsReceived TlsEngine.HandshakeExample.retryCodec (handshakeService.events.take 6)) =
      eeBytes ++ certBytes := by
  simp [handshakeService, TlsEngine.QuicExample.handshakeEvents, TlsEngine.eventsReceived, LevelBytes,
    levelOf, eeBytes, certBytes]

theorem received_seven : LevelBytes (levelOf .handshake)
    (TlsEngine.eventsReceived TlsEngine.HandshakeExample.retryCodec (handshakeService.events.take 7)) =
      eeBytes ++ (certBytes ++ cvBytes) := by
  simp [handshakeService, TlsEngine.QuicExample.handshakeEvents, TlsEngine.eventsReceived, LevelBytes,
    levelOf, eeBytes, certBytes, cvBytes]

/-- The Handshake bytes the first eleven walk events sent: the client's Finished. -/
theorem sent_eleven : LevelBytes (levelOf .handshake)
    (TlsEngine.eventsSent TlsEngine.HandshakeExample.retryCodec (handshakeService.events.take 11)) =
      exampleCodec.encode (.finished TlsEngine.QuicExample.clientFin) := by
  simp [handshakeService, TlsEngine.QuicExample.handshakeEvents, TlsEngine.eventsSent, LevelBytes,
    levelOf]

/-- A pending remainder that starts with a whole message breaks `taken`. -/
theorem pending_message {pending rest : List UInt8} (b : TlsEngine.Body)
    (short : (exampleCodec.encode b).length < 2 ^ 24) (is : pending = exampleCodec.encode b ++ rest) :
    ∃ m rest, Tls.handshakeG.syn m ∧ pending = Tls.handshakeG.enc m ++ rest :=
  ⟨_, rest, (message_of b short).1, by rw [is, (message_of b short).2]⟩

/-- RFC 9001 section 4.1.3: a client that lets the clock move after the
server's Finished is delivered, before it takes its own Finished from TLS,
breaks `TlsQuiet`. At the held wait every quiet position of the walk fails:
1, 4, 5, 6 and 7 leave a whole delivered message untaken, and 11 has handed
over a client Finished the connection was never given. -/
theorem held_finished_not_quiet : ¬ TlsQuiet handshakeService heldFinishedTrace := by
  intro quiet
  have adv : Advances heldFinishedTrace 13 := ⟨by decide, 3, rfl, by show h13.now < 3; rsimp⟩
  obtain ⟨p, stage, q, _⟩ := quiet 13 adv h13_live
  have mem := (TlsEngine.QuicExample.handshakeService_quiet p).mp q
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  have short : ∀ b, (exampleCodec.encode b).length < 1000 → (exampleCodec.encode b).length < 2 ^ 24 :=
    fun _ h => by omega
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨pending, is, none_⟩ := stage.taken .initial
    rw [held_received_initial] at is
    simp [handshake_events_one, TlsEngine.eventsReceived, LevelBytes, levelOf] at is
    exact none_ (pending_message _ (short _ shBytes_len) (by rw [← is]; rfl))
  all_goals first
    | (obtain ⟨pending, is, none_⟩ := stage.taken .handshake
       rw [held_received] at is
       first
         | (rw [received_four] at is
            exact none_ (pending_message _ (short _ eeBytes_len)
              (by simp only [flightBytes, List.append_assoc, List.nil_append] at is; exact is.symm)))
         | (rw [received_five] at is
            exact none_ (pending_message _ (short _ certBytes_len)
              (by simp only [flightBytes, List.append_assoc, List.append_cancel_left_eq] at is
                  exact is.symm)))
         | (rw [received_six] at is
            exact none_ (pending_message _ (short _ cvBytes_len)
              (by simp only [flightBytes, List.append_assoc, List.append_cancel_left_eq] at is
                  exact is.symm)))
         | (rw [received_seven] at is
            exact none_ (pending_message (rest := []) _ (short _ finBytes_len)
              (by rw [List.append_nil]
                  simp only [flightBytes, List.append_assoc, List.append_cancel_left_eq] at is
                  exact is.symm))))
    | (have written := stage.written .handshake
       rw [held_sent, sent_eleven] at written
       exact encode_ne _ written.symm)

#print axioms handshake_alpn_none
#print axioms handshake_completion_none
#print axioms complete_none_ends
#print axioms server_parameters_refused
#print axioms handshake_parameters_refused
#print axioms run_valid
#print axioms flight_advances
#print axioms flight_tls_quiet
#print axioms held_finished_not_quiet

end Run

end QuicConnSpec.TlsFit
