import QuicTlsFit
import QuicConnBound

/-!
# Runs that receive and deliver a CRYPTO message (RFC 9001 section 4.1.3)

A server connection fresh from `initial` receives a client Initial packet
whose CRYPTO frame carries one whole handshake message, TLS grants read
credit, and the connection delivers the message to TLS at the Initial level.

* `helloRun`: the message is a ClientHello, which belongs at the Initial
  level, and nothing more happens. It meets `ReceiveLevelOk` with TLS's
  server walk `plainService`, which took that ClientHello, and the
  delivery is real (`hello_delivered`).
* `finishedRun`: the message is a Finished, which no handshake state allows
  at the Initial level. TLS rejects it (`rxService`, a `QuicTlsService` that
  meets every field) and the stack hands the connection the alert at the same
  clock value. The run meets `ReadsInto` and `AlertsOn`, so `ReceiveLevelOk`
  follows from TLS's `receiveLevel` (`service_receive_level`), and
  `wrong_level_ends` applies to the delivered Finished
  (`finished_ends`).
-/

namespace QuicConnSpec.TlsFit

open QuicSpec
open TlsEngine (Codec QuicTlsService messageLevel)

section Receive

def rxConfig : Local :=
  { maxIdleTimeout := 10000, maxAckDelay := 25, activeIdLimit := 2,
    protocols := [[104, 51]], largeConfidentiality := false, smallPackets := false,
    cryptoBuffer := 4096 }

def rxAddress : Address := ⟨[192, 0, 2, 1], 443⟩

def rxServer : Machine :=
  initial .server .aes128Gcm rxConfig [1] (List.replicate 8 0) [] [] rxAddress false

/-- A client Initial packet of 1200 bytes whose one CRYPTO frame carries
`bytes` at offset 0. -/
def rxPacket (bytes : List UInt8) : Packet :=
  { source := rxAddress, space := .initial, number := 0, bits := 8,
    truncated := 0, bytes := 1200, datagramBytes := 1200, version := 1,
    destinationId := List.replicate 8 0, leadId := List.replicate 8 0,
    sourceId := some [], token := [], generation := 0, fixedBit := true,
    reservedZero := true, authenticated := true, frames := [.crypto 0 bytes] }

/-- The CRYPTO buffer holding `bytes` from offset 0, with `delivered` of them
handed to TLS. -/
def rxCrypto (bytes : List UInt8) (delivered : Nat) : Crypto := ⟨fun i => bytes[i]?, delivered⟩

/-- The state after the CRYPTO frame (`FrameStep.crypto`). -/
def rxFramed (bytes : List UInt8) : Machine :=
  { applyGeneration rxServer (rxPacket bytes) with
    crypto := setAt (applyGeneration rxServer (rxPacket bytes)).crypto (rxPacket bytes).space
      (rxCrypto bytes 0),
    receiveHigh := setAt (applyGeneration rxServer (rxPacket bytes)).receiveHigh (rxPacket bytes).space
      (max ((applyGeneration rxServer (rxPacket bytes)).receiveHigh (rxPacket bytes).space)
        (0 + bytes.length)) }

/-- The output of the receive step. -/
def rxOut0 (bytes : List UInt8) : List Effect :=
  authenticationEffect rxServer ++ [] ++
    (if false && (rxFramed bytes).validated (rxPacket bytes).source &&
        decide ((rxPacket bytes).source.host ≠ (rxFramed bytes).lastValidated.host)
      then [.recoveryReset] else []) ++
    (if rxServer.role = .server ∧ (rxPacket bytes).space = .handshake ∧
        rxServer.discarded .initial = false
      then [.recoveryDiscard .initial] else [])

/-- The state after the receive step. -/
noncomputable def rxReceived (bytes : List UInt8) : Machine :=
  creditNew rxServer (rxPacket bytes) (observePath
    (if rxServer.role = .server ∧ (rxPacket bytes).space = .handshake
     then discard (recordReceive (rxFramed bytes) (rxPacket bytes) false) .initial
     else recordReceive (rxFramed bytes) (rxPacket bytes) false) (rxPacket bytes) false)

/-- The state after TLS grants read credit for the message. -/
noncomputable def rxCredited (bytes : List UInt8) : Machine :=
  { rxReceived bytes with
    readCredit := setAt (rxReceived bytes).readCredit .initial
      ((rxReceived bytes).readCredit .initial + bytes.length) }

/-- The state after the delivery to TLS. -/
noncomputable def rxDelivered (bytes : List UInt8) : Machine :=
  { rxCredited bytes with
    crypto := setAt (rxCredited bytes).crypto .initial (rxCrypto bytes bytes.length),
    readCredit := setAt (rxCredited bytes).readCredit .initial
      ((rxCredited bytes).readCredit .initial - bytes.length) }

/-- The state after TLS's alert `a`. -/
noncomputable def rxAlerted (bytes : List UInt8) (a : UInt8) : Machine :=
  closing (rxDelivered bytes) (.crypto a.toNat) [] (3 * (rxDelivered bytes).pto)

theorem rxConfig_valid : LocalValid rxConfig := by
  simp [LocalValid, KnownVersion, rxConfig]

theorem rx_generation (bytes : List UInt8) : applyGeneration rxServer (rxPacket bytes) = rxServer := by
  simp [applyGeneration, rxPacket]

theorem rx_routable (bytes : List UInt8) (short : bytes.length ≤ 1197) :
    Routable rxServer (rxPacket bytes) := by
  simp [Routable, rxServer, rxPacket, initial, PacketVersionAllowed, rxConfig,
    AcceptsDestination, DecodeNumber, Expected, SerialArithmetic.Quic.appendixCandidate,
    SerialArithmetic.Quic.window, SerialArithmetic.Quic.quicLimit, FrameCost]
  omega

theorem rx_room (bytes : List UInt8) : ¬ ReceiveFull rxServer (rxPacket bytes) := by
  intro full
  rcases full with ecn | ⟨n, _, owed⟩ | ⟨_, _, flight⟩ | ⟨carries, _⟩ | responses | ⟨unknown, _⟩
  · simp [EcnFull, rxPacket] at ecn
  · exact owed (by simp [rxServer, initial])
  · simp [rxServer, initial, rxConfig] at flight
  · simp [CarriesStreamFrame, rxPacket] at carries
  · simp [rxServer, initial, rxConfig, ChallengeFrames, rxPacket] at responses
  · exact unknown (.inl (by simp [rxServer, initial, rxPacket]))

/-- RFC 9000 section 7.5: a buffer holding the bytes below `bytes.length` holds
at most that many. -/
theorem rx_held (bytes : List UInt8) : AtMost (CryptoHeld (rxCrypto bytes 0)) bytes.length := by
  intro items distinct members
  have sub : items ⊆ List.range bytes.length := by
    intro i mem
    obtain ⟨_, some_⟩ := members i mem
    have : i < bytes.length := by
      apply Classical.byContradiction
      intro ge
      exact some_ (by simp [rxCrypto]; omega)
    simpa using this
  simpa using (distinct.subperm sub).length_le

theorem rx_frames (bytes : List UInt8) (short : bytes.length ≤ 1197) :
    Frames (applyGeneration rxServer (rxPacket bytes)) (rxPacket bytes) (rxPacket bytes).frames
      (.ok [] (rxFramed bytes)) := by
  have live : Live (applyGeneration rxServer (rxPacket bytes)).phase := by
    rw [rx_generation]; simp [Live, rxServer, initial]
  have keep : (applyGeneration rxServer (rxPacket bytes)).cryptoDiscarding = false := by
    rw [rx_generation]; rfl
  have insert : Insert ((applyGeneration rxServer (rxPacket bytes)).crypto (rxPacket bytes).space)
      0 bytes (rxCrypto bytes 0) := by
    rw [rx_generation]
    refine ⟨by omega, rfl, fun i => ?_⟩
    simp [rxServer, initial, rxCrypto]
  have room : CryptoRoom (applyGeneration rxServer (rxPacket bytes)).config.cryptoBuffer
      (rxCrypto bytes 0) := by
    rw [rx_generation]
    refine ⟨AtMost.le (Nat.zero_le _) (AtMost.none fun i ⟨_, present, notFront⟩ => notFront
        ⟨Nat.zero_le _, fun j _ hj => ?_⟩), fun items d m => Nat.le_trans
        (rx_held bytes items d fun i mem => ⟨(m i mem).1, (m i mem).2.2 i (m i mem).1 (by omega)⟩)
        (by simp [rxServer, initial, rxConfig]; omega)⟩
    have : i < bytes.length := by
      apply Classical.byContradiction
      intro ge
      exact present (by simp [rxCrypto]; omega)
    simp [rxCrypto]; omega
  have oldLevel : (rxPacket bytes).space.rank <
      (applyGeneration rxServer (rxPacket bytes)).tlsReadLevel.rank →
      0 + bytes.length ≤ (applyGeneration rxServer (rxPacket bytes)).receiveHigh (rxPacket bytes).space := by
    rw [rx_generation]; simp [rxServer, initial, rxPacket, Space.rank]
  exact .cons live (.crypto keep insert room oldLevel) .nil

theorem rx_receive (bytes : List UInt8) (short : bytes.length ≤ 1197) :
    Step rxServer (.packet (rxPacket bytes)) (rxOut0 bytes) (rxReceived bytes) :=
  .receive (validates := false) (migrate := false)
    (by simp [Live, rxServer, initial]) (rx_routable bytes short) rfl
    (by simp [Fresh, rxServer, rxPacket, initial]) rfl (by simp [rxPacket])
    (by simp [rxPacket, FrameAllowed]) (by simp [rxPacket, WellFormedFrame]; omega)
    (by simp [ClientToken, rxServer, initial])
    (by simp [SmallInitial, rxPacket])
    (by simp [OldKeysAfterNew, rxPacket]) rfl (rx_room bytes) (rx_frames bytes short)
    (fun h => by cases h)
    (by simp [MigrationAllowed, rxServer, initial])

/-- The fields of the received state the later steps read. -/
theorem rxReceived_fields (bytes : List UInt8) :
    (rxReceived bytes).phase = .handshaking ∧ (rxReceived bytes).readCredit .initial = 0 ∧
      (rxReceived bytes).tlsReadLevel = .initial ∧
      (rxReceived bytes).crypto .initial = rxCrypto bytes 0 := by
  simp only [rxReceived, creditNew, observePath, recordReceive, rxFramed, rx_generation]
  simp [rxServer, initial, rxPacket, setAt]

theorem rx_read (bytes : List UInt8) :
    Step (rxReceived bytes) (.read .initial bytes.length) [] (rxCredited bytes) :=
  .read (by simp [Live, (rxReceived_fields bytes).1])

theorem rx_deliver (bytes : List UInt8) :
    Step (rxCredited bytes) (.deliver .initial bytes)
      [.crypto .initial ((rxCredited bytes).crypto .initial).delivered bytes] (rxDelivered bytes) := by
  obtain ⟨phase, credit, level, crypto⟩ := rxReceived_fields bytes
  refine .deliver (by simp [Live, rxCredited, phase]) (by simp [rxCredited, setAt, credit])
    (by simp [rxCredited, level]) ⟨?_, ?_, ?_⟩
  · simp [rxCredited, crypto, rxCrypto]
  · simp [rxCredited, crypto, rxCrypto]
  · intro i b at_
    simp [rxCredited, crypto, rxCrypto, at_]

theorem rxDelivered_phase (bytes : List UInt8) : (rxDelivered bytes).phase = .handshaking := by
  simp [rxDelivered, rxCredited, (rxReceived_fields bytes).1]

/-- The run: receive, credit, deliver, then either TLS's alert (`some a`) or
nothing, and nothing more. -/
noncomputable def rxRun (bytes : List UInt8) (alert : Option UInt8) (short : bytes.length ≤ 1197) :
    Run where
  state
    | 0 => rxServer
    | 1 => rxReceived bytes
    | 2 => rxCredited bytes
    | 3 => rxDelivered bytes
    | _ => match alert with | some a => rxAlerted bytes a | none => rxDelivered bytes
  event
    | 0 => .packet (rxPacket bytes)
    | 1 => .read .initial bytes.length
    | 2 => .deliver .initial bytes
    | 3 => match alert with | some a => .alert a.toNat | none => .buffer
    | _ => .buffer
  output
    | 0 => rxOut0 bytes
    | 1 => []
    | 2 => [.crypto .initial ((rxCredited bytes).crypto .initial).delivered bytes]
    | 3 => match alert with | some a => [.closed (.crypto a.toNat), .streamClosed] | none => []
    | _ => []
  start := ⟨.server, .aes128Gcm, rxConfig, [1], List.replicate 8 0, [], [], rxAddress, false,
    ⟨by simp [InitialChoice], rxConfig_valid, fun h => by cases h⟩, rfl⟩
  valid
    | 0 => .inl (rx_receive bytes short)
    | 1 => .inl (rx_read bytes)
    | 2 => .inl (rx_deliver bytes)
    | 3 => by
        left
        cases alert with
        | some a =>
            exact .alert (by simp [Live, rxDelivered_phase]) (UInt8.toNat_lt a) (.inl rfl)
              (Nat.le_refl _)
        | none => exact .buffer (by simp [rxDelivered_phase])
    | _ + 4 => by
        left
        cases alert with
        | some a => exact .buffer (by simp [rxAlerted, closing])
        | none => exact .buffer (by simp [rxDelivered_phase])

/-- The bytes the run delivers to TLS: the message, at the Initial level,
from step 3 on. -/
theorem rx_tlsReceived (bytes : List UInt8) (alert : Option UInt8) (short : bytes.length ≤ 1197)
    (space : Space) :
    ∀ j, TlsReceived (rxRun bytes alert short) space j =
      if 3 ≤ j ∧ space = .initial then bytes else [] := by
  intro j
  induction j with
  | zero => simp [TlsReceived]
  | succ j ih =>
      rw [TlsReceived, ih]
      match j with
      | 0 =>
          simp [rxRun, rxOut0, authenticationEffect, rxServer, initial, rxPacket, DeliveredData]
      | 1 => simp [rxRun, DeliveredData]
      | 2 => by_cases h : space = .initial <;> simp [rxRun, DeliveredData, h, eq_comm]
      | 3 => cases alert <;> simp [rxRun, DeliveredData]
      | j + 4 =>
          have : 3 ≤ j + 4 := by omega
          have : 3 ≤ j + 4 + 1 := by omega
          simp [rxRun, DeliveredData, *]

theorem no_message_empty : ¬ TlsMessageAt [] k m := by
  rintro ⟨msgs, pending, ⟨_, stream, _⟩, at_⟩
  cases msgs with
  | nil => simp at at_
  | cons x xs => simp [Tls.handshakeG, Tls.u8] at stream

/-- The only delivery of the run completes `msg`, the one message of the
CRYPTO frame, at the Initial level, at step 2. -/
theorem rx_delivered_only (msg : Tls.Handshake) (syn : Tls.handshakeG.syn msg) (alert : Option UInt8)
    (short : (Tls.handshakeG.enc msg).length ≤ 1197)
    (delivered : TlsDelivered (rxRun (Tls.handshakeG.enc msg) alert short) space n k m) :
    space = .initial ∧ n = 2 ∧ k = 0 ∧ m = msg := by
  obtain ⟨now, before⟩ := delivered
  rw [rx_tlsReceived] at now before
  by_cases late : 3 ≤ n + 1 ∧ space = .initial
  · rw [ite_eq_left late] at now
    by_cases later : 3 ≤ n
    · rw [ite_eq_left ⟨later, late.2⟩] at before
      exact absurd now (before m)
    · obtain ⟨msgs, pending, splits, at_⟩ := now
      have whole := splits_whole (xs := [msg]) (fun x hx => by simp at hx; subst hx; exact syn)
        (by simpa using splits)
      rw [whole.1] at at_
      cases k with
      | zero => simp at at_; exact ⟨late.2, by omega, rfl, at_.symm⟩
      | succ k => simp at at_
  · rw [ite_eq_right late] at now
    exact absurd now no_message_empty

/-! ### The ClientHello run -/

/-- The PSK-only QUIC ClientHello that TLS's server walk takes at Initial
(`TlsEngine.QuicExample.pskQuicHello`, taken by `plainService`). -/
abbrev helloHello : Tls.ClientHello := TlsEngine.QuicExample.pskQuicHello

open TlsEngine.HandshakeExample TlsEngine.QuicExample in
theorem helloHello_syn : Tls.clientHelloG.syn helloHello := by
  simp [Tls.clientHelloG, pskQuicHello, Tls.Bound.Holds, Tls.extsG, Tls.listVec,
    Tls.extensionG, Tls.vec, Tls.u16, Tls.be, Tls.lenWidth, quicParams, offeredBytes]

open TlsEngine.HandshakeExample TlsEngine.QuicExample in
theorem helloHello_length : (Tls.clientHelloG.enc helloHello).length ≤ 1193 := by
  simp [Tls.clientHelloG, pskQuicHello, Tls.u16, Tls.vec, Tls.be, Tls.lenWidth,
    Tls.extsG, Tls.listVec, Tls.extensionG, quicParams, offeredBytes]

theorem helloHello_short : (Tls.clientHelloG.enc helloHello).length < 2 ^ 24 := by
  have := helloHello_length
  omega

/-- That ClientHello as a handshake message. -/
def helloMsg : Tls.Handshake := ⟨Tls.HsType.clientHello, Tls.clientHelloG.enc helloHello⟩

theorem helloMsg_short : (Tls.handshakeG.enc helloMsg).length ≤ 1197 := by
  have := helloHello_length
  simp [helloMsg, Tls.handshakeG, Tls.u8, Tls.length_be]
  omega

/-- A server receives a client Initial carrying a ClientHello, and delivers
it to TLS. -/
noncomputable def helloRun : Run := rxRun (Tls.handshakeG.enc helloMsg) none helloMsg_short

/-- The run delivers the ClientHello to TLS: it is the first message
completed at the Initial level, by the delivery of step 2. -/
theorem hello_delivered : TlsDelivered helloRun .initial 2 0 helloMsg := by
  refine ⟨?_, fun m' => ?_⟩
  · rw [helloRun, rx_tlsReceived, ite_eq_left ⟨by omega, rfl⟩]
    refine ⟨[helloMsg], [], ⟨?_, by simp, ?_⟩, rfl⟩
    · intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      exact helloHello_short
    · rintro ⟨m, rest, _, bad⟩
      simp [Tls.handshakeG, Tls.u8] at bad
  · rw [helloRun, rx_tlsReceived, ite_eq_right (by omega)]
    exact no_message_empty

/-- RFC 9001 section 4.1.3: the ClientHello run meets `ReceiveLevelOk` with
TLS's server walk `plainService`: the one message it delivers is the
ClientHello that walk took at the Initial level. -/
theorem hello_receive_level : ReceiveLevelOk TlsEngine.QuicExample.plainService helloRun := by
  intro space n k b syn delivered notTaken
  obtain ⟨rfl, -, -, same⟩ := rx_delivered_only helloMsg helloHello_short none helloMsg_short
    delivered
  have type : b.msgType = Tls.HsType.clientHello := congrArg Tls.Handshake.msgType same
  exfalso
  cases b with
  | clientHello ch =>
      apply notTaken
      obtain ⟨_, chSyn⟩ := syn
      have body : Tls.clientHelloG.enc ch = Tls.clientHelloG.enc helloHello :=
        congrArg Tls.Handshake.body same
      have chSyn' : Tls.clientHelloG.syn ch := by simpa [Tls.Body.syn] using chSyn
      rw [Tls.clientHelloG_inj chSyn' helloHello_syn body]
      simp [TlsEngine.QuicExample.plainService, TlsEngine.QuicExample.ticketService,
        TlsEngine.QuicExample.serverEvents, levelOf]
  | _ =>
      simp [Tls.Body.msgType, Tls.HsType.clientHello, Tls.HsType.serverHello,
        Tls.HsType.endOfEarlyData, Tls.HsType.encryptedExtensions, Tls.HsType.certificateRequest,
        Tls.HsType.certificate, Tls.HsType.certificateVerify, Tls.HsType.finished,
        Tls.HsType.newSessionTicket, Tls.HsType.keyUpdate] at type

/-! ### The Finished run: a message at the wrong level -/

/-- A Finished body (32 bytes of verify_data, the SHA-256 length). -/
def finishedBody : TlsEngine.Body := .finished (List.replicate 32 0)

def finishedMsg : Tls.Handshake := ⟨finishedBody.msgType, finishedBody.enc⟩

def finishedBytes : List UInt8 := exampleCodec.encode finishedBody

theorem finishedBytes_eq : finishedBytes = Tls.handshakeG.enc finishedMsg := rfl

theorem finishedMsg_syn : Tls.handshakeG.syn finishedMsg := by
  simp [finishedMsg, finishedBody, Tls.handshakeG, Tls.Body.enc]

theorem finishedMsg_short : (Tls.handshakeG.enc finishedMsg).length ≤ 1197 := by
  simp [finishedMsg, finishedBody, Tls.handshakeG, Tls.Body.enc, Tls.u8, Tls.length_be]

/-- RFC 9001 section 4.1.3: no handshake state allows a Finished at the
Initial level. -/
theorem finished_wrong_level : ∀ connected, messageLevel connected finishedBody ≠ some .initial := by
  intro connected
  cases connected <;> simp [messageLevel, finishedBody]

/-- The first byte of a handshake encoding is its type. -/
theorem encode_head (b : TlsEngine.Body) :
    (exampleCodec.encode b).head? = some b.msgType := by
  simp [TlsEngine.Codec.encode, Tls.handshakeG, Tls.u8]

theorem finished_ne_clientHello (ch : Tls.ClientHello) :
    exampleCodec.encode (.clientHello ch) ≠ finishedBytes := by
  intro same
  have := congrArg List.head? same
  rw [finishedBytes, encode_head, encode_head] at this
  simp [Tls.Body.msgType, finishedBody, Tls.HsType.clientHello, Tls.HsType.finished] at this

theorem finished_ne_encryptedExtensions (ee : List Tls.Extension) :
    exampleCodec.encode (.encryptedExtensions ee) ≠ finishedBytes := by
  intro same
  have := congrArg List.head? same
  rw [finishedBytes, encode_head, encode_head] at this
  simp [Tls.Body.msgType, finishedBody, Tls.HsType.encryptedExtensions, Tls.HsType.finished]
    at this

/-- A fresh TLS state: no message yet and no secret. -/
def freshTls : TlsEngine.State := {}

/-- A server's QUIC-mode TLS whose walk is one refusal: QUIC delivered `bytes`
at `level`, and the engine, in its fresh state, refused them with `alert`
(`TlsEngine.RefusedWith`: the bytes do not parse, belong at another level, or
fail a check, and `alert` is that check's) and erased its state. When the
bytes are an EncryptedExtensions without quic_transport_parameters, the alert
must be missing_extension (109). It meets every field of `QuicTlsService`. -/
noncomputable def refusalService (level : TlsEngine.Level) (bytes : List UInt8) (alert : UInt8)
    (refused : TlsEngine.RefusedWith exampleCodec TlsEngine.HandshakeExample.crypto
      TlsEngine.HandshakeExample.quicServerConfig freshTls level bytes alert)
    (ee : ∀ es, exampleCodec.encode (.encryptedExtensions es) = bytes →
      TlsEngine.Has es TlsEngine.transportParametersType ∨ alert = 109) :
    QuicTlsService exampleCodec where
  k := TlsEngine.HandshakeExample.crypto
  cfg := TlsEngine.HandshakeExample.quicServerConfig
  states := [freshTls, TlsEngine.erase freshTls]
  events := [.refused level bytes alert]
  walk := ⟨rfl, fun i e h => by
    match i, h with
    | 0, h =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact ⟨_, _, rfl, rfl, .refused rfl refused⟩
    | _ + 1, h => simp at h⟩
  fresh := ⟨freshTls, rfl, _, _, _, by decide, rfl⟩
  completed := false
  keysFirst := by
    intro i l m _
    constructor <;> intro h <;>
      match i, h with
      | 0, h => simp at h
      | _ + 1, h => simp at h
  handshakeFirst := by
    intro j _ _ h
    match j, h with
    | 0, h => simp at h
    | _ + 1, h => simp at h
  secretOnce := by
    intro i _ _ _ _ _ h
    match i, h with
    | 0, h => simp at h
    | _ + 1, h => simp at h
  zeroRtt := false
  ticketEarlyData := by
    intro _ _ _ mem
    simp [TlsEngine.eventsSent] at mem
  noEarlyKeys := by
    intro _ c mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> simp [freshTls, TlsEngine.erase]
  noCompatibility := by
    intro _ _ _ mem
    simp [TlsEngine.eventsSent] at mem
  noPostHandshakeAuth := by
    intro _ _ _ mem
    simp [TlsEngine.eventsSent] at mem
  transportParameters := by
    refine ⟨fun _ _ _ mem => by simp [TlsEngine.eventsSent] at mem,
      fun _ _ _ mem => by simp [TlsEngine.eventsSent] at mem, ?_, ?_⟩
    · intro l ch mem _ _
      simp only [TlsEngine.eventsReceived, List.filterMap_cons, List.filterMap_nil,
        List.mem_singleton, Prod.mk.injEq] at mem
      obtain ⟨rfl, same⟩ := mem
      exact ⟨alert, by simp [TlsEngine.eventsRejects, same]⟩
    · intro l es mem _ missing
      simp only [TlsEngine.eventsReceived, List.filterMap_cons, List.filterMap_nil,
        List.mem_singleton, Prod.mk.injEq] at mem
      obtain ⟨rfl, same⟩ := mem
      rcases ee es same with has | is
      · exact absurd has missing
      · simp [TlsEngine.eventsRejects, same, is]
  complete := by simp [freshTls, TlsEngine.erase]

/-- What a one-refusal service took, rejected and was handed. -/
theorem refusal_fields (level : TlsEngine.Level) (bytes : List UInt8) (alert : UInt8) hello ee :
    (refusalService level bytes alert hello ee).received = [(level, bytes)] ∧
      ∀ l b, (refusalService level bytes alert hello ee).rejects l b =
        if l = level ∧ b = bytes then some alert else none := by
  refine ⟨by simp [refusalService, QuicTlsService.received, TlsEngine.eventsReceived], fun l b => ?_⟩
  simp only [refusalService, QuicTlsService.rejects, TlsEngine.eventsRejects, List.findSome?_cons,
    List.findSome?_nil]
  by_cases c : l = level ∧ b = bytes
  · obtain ⟨rfl, rfl⟩ := c
    simp
  · have c' : ¬ (level = l ∧ bytes = b) := fun hc => c ⟨hc.1.symm, hc.2.symm⟩
    simp [c, c']

/-- A server's QUIC-mode TLS that was handed a Finished at the Initial level
and rejected it with unexpected_message (10). -/
noncomputable def rxService : QuicTlsService exampleCodec :=
  refusalService .initial finishedBytes 10
    (.inr ⟨finishedBody, rfl, .inl ⟨by simp only [TlsEngine.stateLevel]; exact finished_wrong_level _, rfl⟩⟩)
    (fun es same => absurd same (finished_ne_encryptedExtensions es))

theorem rx_fields :
    rxService.received = [(.initial, finishedBytes)] ∧
      ∀ l b, rxService.rejects l b = if l = .initial ∧ b = finishedBytes then some 10 else none :=
  refusal_fields _ _ _ _ _

/-- A server receives a client Initial carrying a Finished, delivers it to
TLS, and TLS's alert follows at the same clock value. -/
noncomputable def finishedRun : Run := rxRun (Tls.handshakeG.enc finishedMsg) (some 10) finishedMsg_short

theorem finished_delivered : TlsDelivered finishedRun .initial 2 0 finishedMsg := by
  refine ⟨?_, fun m' => ?_⟩
  · rw [finishedRun, rx_tlsReceived, ite_eq_left ⟨by omega, rfl⟩]
    refine ⟨[finishedMsg], [], ⟨?_, by simp, ?_⟩, rfl⟩
    · intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      exact finishedMsg_syn
    · rintro ⟨m, rest, _, bad⟩
      simp [Tls.handshakeG, Tls.u8] at bad
  · rw [finishedRun, rx_tlsReceived, ite_eq_right (by omega)]
    exact no_message_empty

/-- The receive half of the fit: the run's deliveries reach `rxService`. -/
theorem finished_reads : ReadsInto rxService finishedRun := by
  intro space n k b delivered
  obtain ⟨rfl, -, -, same⟩ := rx_delivered_only finishedMsg finishedMsg_syn (some 10) finishedMsg_short
    delivered
  have encoded : exampleCodec.encode b = finishedBytes := by
    rw [finishedBytes_eq, ← same]
  rw [rx_fields.1]
  simp [levelOf, encoded]

/-- The stack's wiring: TLS's rejection reaches the connection as an alert
at the next step, at the same clock value. -/
theorem finished_alerts : AlertsOn rxService finishedRun := by
  intro space n k b a delivered rejected
  obtain ⟨rfl, rfl, -, -⟩ := rx_delivered_only finishedMsg finishedMsg_syn (some 10) finishedMsg_short
    delivered
  have ten : a = 10 := by
    rw [rx_fields.2] at rejected
    split at rejected
    · exact (Option.some.inj rejected).symm
    · cases rejected
  subst ten
  exact ⟨3, Nat.le_refl _, rfl, .inl rfl, fun j lo hi => absurd hi (by omega)⟩

/-- RFC 9001 section 4.1.3: the Finished run meets `ReceiveLevelOk`, derived
from TLS's `receiveLevel`. -/
theorem finished_receive_level : ReceiveLevelOk rxService finishedRun :=
  service_receive_level rxService finishedRun finished_reads finished_alerts

theorem finishedBody_syn : ∃ h, Tls.Body.syn h finishedBody :=
  ⟨.sha256, by simp [Tls.Body.syn, finishedBody, Tls.finishedG, Tls.HashAlg.length]⟩

/-- `wrong_level_ends` at a real wrong-level delivery: the Finished delivered
at the Initial level ends the connection at the clock value of its delivery. -/
theorem finished_ends : ∃ j, 2 < j ∧ (finishedRun.state j).now = (finishedRun.state 3).now ∧
    ¬ Live (finishedRun.state j).phase :=
  wrong_level_ends rxService finishedRun finished_receive_level (b := finishedBody) finishedBody_syn
    finished_delivered finished_wrong_level

/-- RFC 9000 section 7.5 on a reachable state: a server with the minimum
4096-byte buffer has received 100 in-order Initial CRYPTO bytes TLS has not
read (no read credit yet). A further CRYPTO frame of 4096 bytes after a gap
is accepted, during the handshake, and it is no CRYPTO_BUFFER_EXCEEDED
error. -/
theorem crypto_counterexample_reached (p : Packet) (space : p.space = .initial)
    (data : List UInt8) (size : data.length = 4096) :
    (∃ out t, FrameStep (rxReceived (List.replicate 100 0)) p (.crypto 200 data) out t) ∧
    ¬ FrameFail (rxReceived (List.replicate 100 0)) p (.crypto 200 data) .cryptoBuffer := by
  have r0 : Reachable rxServer := .start rxConfig_valid (by simp [InitialChoice]) (fun h => by cases h)
  have reached := Reachable.step r0 (rx_receive (List.replicate 100 0) (by simp))
  obtain ⟨-, -, level, crypto⟩ := rxReceived_fields (List.replicate 100 0)
  refine crypto_counterexample (sp := .initial) reached ?_ ?_ space ?_ ?_ ?_ data size
  · simp only [rxReceived, creditNew, observePath, recordReceive, rxFramed, rx_generation]
    simp [rxServer, initial, rxPacket]
  · simp only [rxReceived, creditNew, observePath, recordReceive, rxFramed, rx_generation]
    simp [rxServer, initial, rxPacket, rxConfig]
  · rw [crypto]; rfl
  · intro i
    rw [crypto]
    simp only [rxCrypto, List.getElem?_replicate]
  · rw [level]; simp

#print axioms crypto_counterexample_reached

set_option linter.unusedSimpArgs false
/-! ### The missing transport parameters run (RFC 9001 section 8.2) -/

/-- TLS's ClientHello missing only quic_transport_parameters
(`TlsEngine.QuicExample.bareHello`: supported_versions, psk_key_exchange_modes
and pre_shared_key, as the QUIC PSK server expects). -/
def bareHello : Tls.ClientHello := TlsEngine.QuicExample.bareHello

theorem bareHello_syn : Tls.clientHelloG.syn bareHello := by
  simp +decide [bareHello, TlsEngine.QuicExample.bareHello, Tls.clientHelloG, Tls.Bound.Holds,
    Tls.extsG, Tls.listVec, Tls.extensionG, Tls.vec, Tls.be, Tls.lenWidth,
    TlsEngine.HandshakeExample.offeredBytes,
    Tls.u16, Tls.length_be]

theorem bareHello_missing : ¬ TlsEngine.Has bareHello.exts TlsEngine.transportParametersType := by
  simp +decide [TlsEngine.Has, Tls.ClientHello.exts, bareHello, TlsEngine.QuicExample.bareHello,
    TlsEngine.findExt]

def bareMsg : Tls.Handshake :=
  ⟨(Tls.Body.clientHello bareHello).msgType, (Tls.Body.clientHello bareHello).enc⟩

def bareBytes : List UInt8 := TlsEngine.HandshakeExample.ticketCodec.encode (.clientHello bareHello)

theorem bareBytes_eq : bareBytes = Tls.handshakeG.enc bareMsg := rfl

theorem bareMsg_syn : Tls.handshakeG.syn bareMsg := by
  simp +decide [bareMsg, Tls.handshakeG, Tls.Body.enc, Tls.clientHelloG, bareHello,
    TlsEngine.QuicExample.bareHello, Tls.extsG, Tls.listVec, Tls.extensionG, Tls.vec, Tls.be,
    Tls.lenWidth, Tls.u8, Tls.u16, TlsEngine.HandshakeExample.offeredBytes]

theorem bareMsg_short : (Tls.handshakeG.enc bareMsg).length ≤ 1197 := by
  simp +decide [bareMsg, Tls.handshakeG, Tls.Body.enc, Tls.clientHelloG, bareHello,
    TlsEngine.QuicExample.bareHello, Tls.extsG, Tls.listVec, Tls.extensionG, Tls.vec, Tls.be,
    Tls.lenWidth, Tls.u8, Tls.u16, TlsEngine.HandshakeExample.offeredBytes]

/-- TLS's server walk refusing that hello, from its fresh state, with
missing_extension (109): `TlsEngine.QuicExample.bareService`, built on
`missingTransport_fault`. It meets every field of `QuicTlsService`. -/
noncomputable def bareService : QuicTlsService TlsEngine.HandshakeExample.ticketCodec :=
  TlsEngine.QuicExample.bareService

theorem bare_fields :
    bareService.received = [(.initial, bareBytes)] ∧
      ∀ l b, bareService.rejects l b = if l = .initial ∧ b = bareBytes then some 109 else none := by
  refine ⟨by simp [bareService, TlsEngine.QuicExample.bareService,
    TlsEngine.QuicExample.refusalService, QuicTlsService.received, TlsEngine.eventsReceived,
    bareBytes, bareHello], fun l b => ?_⟩
  simp only [bareService, TlsEngine.QuicExample.bareService, TlsEngine.QuicExample.refusalService,
    QuicTlsService.rejects, TlsEngine.eventsRejects, List.findSome?_cons, List.findSome?_nil]
  by_cases c : l = .initial ∧ b = bareBytes
  · obtain ⟨rfl, rfl⟩ := c
    simp [bareBytes, bareHello]
  · have c' : ¬ (TlsEngine.Level.initial = l ∧
        TlsEngine.HandshakeExample.ticketCodec.encode (.clientHello TlsEngine.QuicExample.bareHello) = b) :=
      fun hc => c ⟨hc.1.symm, hc.2.symm⟩
    simp [c, c']

/-- A server receives a client Initial carrying a ClientHello without
quic_transport_parameters, delivers it, and TLS's missing_extension alert
follows at the same clock value. -/
noncomputable def bareRun : Run := rxRun (Tls.handshakeG.enc bareMsg) (some 109) bareMsg_short

theorem bare_delivered : TlsDelivered bareRun .initial 2 0 bareMsg := by
  refine ⟨?_, fun m' => ?_⟩
  · rw [bareRun, rx_tlsReceived, ite_eq_left ⟨by omega, rfl⟩]
    refine ⟨[bareMsg], [], ⟨?_, by simp, ?_⟩, rfl⟩
    · intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      exact bareMsg_syn
    · rintro ⟨m, rest, _, bad⟩
      simp [Tls.handshakeG, Tls.u8] at bad
  · rw [bareRun, rx_tlsReceived, ite_eq_right (by omega)]
    exact no_message_empty

theorem bare_reads : ReadsInto bareService bareRun := by
  intro space n k b delivered
  obtain ⟨rfl, -, -, same⟩ := rx_delivered_only bareMsg bareMsg_syn (some 109) bareMsg_short delivered
  have encoded : TlsEngine.HandshakeExample.ticketCodec.encode b = bareBytes := by
    rw [bareBytes_eq, ← same]
  rw [bare_fields.1]
  simp [levelOf, encoded]

theorem bare_alerts : AlertsOn bareService bareRun := by
  intro space n k b a delivered rejected
  obtain ⟨rfl, rfl, -, -⟩ := rx_delivered_only bareMsg bareMsg_syn (some 109) bareMsg_short delivered
  have value : a = 109 := by
    rw [bare_fields.2] at rejected
    split at rejected
    · exact (Option.some.inj rejected).symm
    · cases rejected
  subst value
  exact ⟨3, Nat.le_refl _, rfl, .inl rfl, fun j lo hi => absurd hi (by omega)⟩

/-- RFC 9001 section 8.2 at a real delivery: the ClientHello missing only
quic_transport_parameters ends the connection by alert 109 at the clock value
of its delivery. `service_missing_parameters` gives an alert for any hello
without the extension; this one is 109 because the extension is its only
fault (TLS's `missingTransport_fault`). -/
theorem bare_ends : EndsNow bareRun 3 (fun e => e = .alert 109) := by
  have refused : bareService.rejects (levelOf .initial)
      (TlsEngine.HandshakeExample.ticketCodec.encode (.clientHello bareHello)) = some 109 := by
    rw [bare_fields.2]; simp [levelOf, bareBytes]
  exact bare_alerts .initial 2 0 (.clientHello bareHello) 109 bare_delivered refused

/-- The general theorem applies too. -/
theorem bare_ends_some : ∃ a, EndsNow bareRun 3 (fun e => e = .alert a) :=
  service_missing_parameters bareService bareRun bare_reads bare_alerts bare_delivered
    bareHello_syn bareHello_missing

/-! ### Alert substitution (RFC 9001 sections 4.8 and 8.2) -/

/-- The bare run's alert step: TLS's missing_extension closes with
CRYPTO_ERROR 109 (`missing_extension_close`). -/
theorem bare_alert_step : Step (rxDelivered (Tls.handshakeG.enc bareMsg)) (.alert 109)
    [.closed (.crypto 109), .streamClosed] (rxAlerted (Tls.handshakeG.enc bareMsg) 109) :=
  .alert (by simp [Live, rxDelivered_phase]) (by decide) (.inl rfl) (Nat.le_refl _)

theorem bare_alert_close :
    (rxAlerted (Tls.handshakeG.enc bareMsg) 109).closeError = .crypto 109 :=
  (missing_extension_close bare_alert_step).2

/-- The close that follows carries 0x016d: a CONNECTION_CLOSE with that code
is a close frame for it, and every close frame for it has that code. -/
theorem bare_close_frame :
    CloseFrame .initial (rxAlerted (Tls.handshakeG.enc bareMsg) 109).closeError
      (rxAlerted (Tls.handshakeG.enc bareMsg) 109).closeReason (.connectionCloseQuic 0x016d 0 []) ∧
    ∀ space frame, CloseFrame space (rxAlerted (Tls.handshakeG.enc bareMsg) 109).closeError
      (rxAlerted (Tls.handshakeG.enc bareMsg) 109).closeReason frame →
      ∃ ft phrase, frame = .connectionCloseQuic 0x016d ft phrase := by
  refine ⟨?_, fun space frame f => missing_extension_frame (bare_alert_close ▸ f)⟩
  rw [bare_alert_close]
  refine .inl ⟨trivial, .inl rfl, [], ?_⟩
  simp [rxAlerted, closing]

/-- Failure cases: no other code replaces missing_extension, in particular
neither unknown_ca (48) nor handshake_failure (40). -/
theorem bare_no_substitute (other : Nat) (ne : other ≠ 109) :
    ¬ ∃ t, Step (rxDelivered (Tls.handshakeG.enc bareMsg)) (.alert 109)
      [.closed (.crypto other), .streamClosed] t := by
  rintro ⟨t, h⟩
  have := (missing_extension_close h).1
  simp at this
  exact ne this

/-- A positive substitution: on the Finished run's state, TLS's unknown_ca
(48) may go out as handshake_failure (40). -/
theorem finished_substitute :
    Step (rxDelivered (Tls.handshakeG.enc finishedMsg)) (.alert 48)
      [.closed (.crypto 40), .streamClosed]
      (closing (rxDelivered (Tls.handshakeG.enc finishedMsg)) (.crypto 40) []
        (3 * (rxDelivered (Tls.handshakeG.enc finishedMsg)).pto)) :=
  .alert (by simp [Live, rxDelivered_phase]) (by decide) (.inr ⟨rfl, by decide, by decide⟩)
    (Nat.le_refl _)

#print axioms bareService
#print axioms bare_ends
#print axioms bare_alert_close
#print axioms bare_close_frame
#print axioms bare_no_substitute
#print axioms finished_substitute

end Receive

/-! ## Delivered CRYPTO bytes stay within the received ones

`read_secret_taken` needs that, at each level, the delivery cursor is not
past the end of the received CRYPTO data. It holds in every reachable state:
every held byte lies below `receiveHigh` (only a CRYPTO frame adds bytes, and
it raises `receiveHigh` past them), and `Step.deliver` hands TLS only held
bytes. -/

section Sane

/-- RFC 9001 section 4.1.3: at each level, every held CRYPTO byte lies below
the end of the received CRYPTO data, and so does the delivery cursor. -/
def CryptoSane (s : Machine) : Prop :=
  ∀ sp, (s.crypto sp).delivered ≤ s.receiveHigh sp ∧
    ∀ i, (s.crypto sp).bytes i ≠ none → i < s.receiveHigh sp

theorem frame_sane (h : FrameStep s p f out t) (sane : CryptoSane s) : CryptoSane t := by
  have key : (t.crypto = s.crypto ∧ t.receiveHigh = s.receiveHigh) ∨
      ∃ offset data target, Insert (s.crypto p.space) offset data target ∧
        t.crypto = setAt s.crypto p.space target ∧
        t.receiveHigh = setAt s.receiveHigh p.space
          (max (s.receiveHigh p.space) (offset + data.length)) := by
    cases h with
    | crypto _ insert => exact .inr ⟨_, _, _, insert, rfl, rfl⟩
    | _ => exact .inl ⟨rfl, rfl⟩
  rcases key with ⟨crypto, high⟩ | ⟨offset, data, target, ⟨_, delivered, bytes⟩, crypto, high⟩
  · intro sp; rw [crypto, high]; exact sane sp
  · intro sp
    rw [crypto, high]
    by_cases same : sp = p.space
    · subst same
      rw [setAt_same, setAt_same]
      obtain ⟨cursor, below⟩ := sane p.space
      refine ⟨by rw [delivered]; omega, fun i held => ?_⟩
      rw [bytes i] at held
      cases old : (s.crypto p.space).bytes i with
      | some b =>
          have := below i (by rw [old]; simp)
          omega
      | none =>
          rw [old] at held
          simp only at held
          split at held
          · have : i - offset < data.length := by
              apply Classical.byContradiction
              intro ge
              exact held (List.getElem?_eq_none (by omega))
            omega
          · exact absurd rfl held
    · rw [setAt_other _ _ _ _ same, setAt_other _ _ _ _ same]
      exact sane sp

theorem frames_sane (h : Frames s p fs (.ok out t)) (sane : CryptoSane s) : CryptoSane t := by
  generalize result : Outcome.ok out t = outcome at h
  induction h generalizing out t with
  | nil => cases result; exact sane
  | stop => cases result; exact sane
  | cons _ frame _ ih => cases result; exact ih (frame_sane frame sane) rfl
  | later => cases result
  | fail => cases result

theorem acknowledge_receiveHigh (s : Machine) (space : Space) (frames : List Frame) :
    (acknowledge s space frames).receiveHigh = s.receiveHigh := by
  induction frames generalizing s with
  | nil => rfl
  | cons frame frames ih =>
      have h := ih (acknowledgeFrame s space frame)
      cases frame <;> simpa [acknowledge, List.foldl_cons, acknowledgeFrame] using h

theorem lose_receiveHigh (s : Machine) (record : Sent) : (lose s record).receiveHigh = s.receiveHigh := by
  unfold lose
  generalize record.frames = frames
  induction frames generalizing s with
  | nil => rfl
  | cons frame frames ih =>
      have h := ih (loseFrame s frame)
      cases frame <;> simpa [List.foldl_cons, loseFrame] using h

theorem send_frames_receiveHigh (address : Address) (s : Machine) (frames : List Frame) :
    (frames.foldl (sendFrameState address) s).receiveHigh = s.receiveHigh := by
  induction frames generalizing s with
  | nil => rfl
  | cons frame frames ih =>
      have h := ih (sendFrameState address s frame)
      cases frame <;> simpa [List.foldl_cons, sendFrameState] using h

theorem record_send_receiveHigh :
    (recordSend s space number bytes header frames).receiveHigh = s.receiveHigh := by
  have base := send_frames_receiveHigh header.address s frames
  simp only [recordSend]
  split <;> exact base

theorem CryptoSane.same {s t : Machine} (sane : CryptoSane s) (crypto : t.crypto = s.crypto)
    (high : t.receiveHigh = s.receiveHigh) : CryptoSane t := by
  rw [CryptoSane, crypto, high]; exact sane

theorem step_sane (h : Step s event out t) (sane : CryptoSane s) : CryptoSane t := by
  cases h with
  | receive _ _ _ _ _ _ _ _ _ _ _ _ _ frames =>
      have framed := frames_sane frames
        (sane.same (apply_generation_crypto _ _) (by unfold applyGeneration; split <;> (try split) <;> rfl))
      simp only [creditNew, observePath]
      split <;> exact framed.same rfl rfl
  | send => exact sane.same record_send_crypto record_send_receiveHigh
  | acked => exact sane.same (acknowledge_crypto _ _ _) (acknowledge_receiveHigh _ _ _)
  | lost => exact sane.same (lose_crypto _ _) (lose_receiveHigh _ _)
  | deliver live credit level delivery =>
      obtain ⟨bytes, delivered, held⟩ := delivery
      rename_i space data target
      intro sp
      by_cases same : space = sp
      · subst same
        simp only [setAt_same]
        obtain ⟨cursor, below⟩ := sane space
        refine ⟨?_, fun i h => by rw [bytes] at h; exact below i h⟩
        rw [delivered]
        cases data.length.eq_zero_or_pos with
        | inl zero => omega
        | inr pos =>
            obtain ⟨b, at_⟩ : ∃ b, data[data.length - 1]? = some b :=
              ⟨_, List.getElem?_eq_getElem (by omega)⟩
            have := below _ (by rw [held _ _ at_]; simp)
            omega
      · simp only [setAt_other _ _ _ _ (Ne.symm same)]
        exact sane sp
  | _ => exact sane.same rfl rfl

/-- In every reachable state, at every level, the delivery cursor is not
past the end of the received CRYPTO data, and every held byte lies below it. -/
theorem reachable_crypto_sane (reach : Reachable s) : CryptoSane s := by
  induction reach with
  | start => intro sp; simp [initial]
  | step _ h ih => exact step_sane h ih

/-- Check 3, secrets: `read_secret_taken` for every reachable state, with its
"delivered ≤ received" hypothesis discharged by `reachable_crypto_sane` and its
version hypothesis by `server_configured_negotiated` (RFC 9369 section 4.1), from
the local parameters TLS holds before any secret (`BoundaryContract.configuredSecrets`). -/
theorem reachable_read_secret_taken (reach : Reachable s) (live : Live s.phase)
    (later : space ≠ .initial) (fresh : s.discarded space = false ∧ s.readKeys space = false)
    (configured : s.localParameters.isSome = true) :
    ∃ out t, Step s (.readSecret space) out t :=
  read_secret_taken live later (fun server => server_configured_negotiated reach server configured)
    fresh (fun older => (reachable_crypto_sane reach older).1)

/-- Check 3, secrets: while live, the connection takes every Handshake or
1-RTT write secret TLS reports for a level above its current sending level
that it has not yet installed or discarded: it installs the keys, or closes
with PROTOCOL_VIOLATION if an older level still has unread data (RFC 9001
section 4.1.3). -/
theorem write_secret_taken (live : Live s.phase) (later : space ≠ .initial)
    (negotiated : s.role = .server → s.versionKnown = true)
    (fresh : s.discarded space = false ∧ s.writeKeys space = false)
    (increasing : s.tlsWriteLevel.rank < space.rank)
    (sane : ∀ older, (s.crypto older).delivered ≤ s.receiveHigh older) :
    ∃ out t, Step s (.writeSecret space) out t := by
  classical
  by_cases consumed : ∀ older : Space, older.rank < space.rank →
      (s.crypto older).delivered = s.receiveHigh older
  · exact ⟨_, _, .writeSecret live later negotiated fresh increasing consumed⟩
  · have unread : ∃ older : Space, older.rank < space.rank ∧
        (s.crypto older).delivered < s.receiveHigh older := by
      apply Classical.byContradiction
      intro none_
      apply consumed
      intro older old
      apply Classical.byContradiction
      intro differ
      exact none_ ⟨older, old, Nat.lt_of_le_of_ne (sane older) differ⟩
    obtain ⟨older, old, lt⟩ := unread
    exact ⟨_, _, .unreadWrite live old lt (Nat.le_refl (3 * s.pto))⟩

/-- `write_secret_taken` for every reachable state. -/
theorem reachable_write_secret_taken (reach : Reachable s) (live : Live s.phase)
    (later : space ≠ .initial) (fresh : s.discarded space = false ∧ s.writeKeys space = false)
    (increasing : s.tlsWriteLevel.rank < space.rank) (configured : s.localParameters.isSome = true) :
    ∃ out t, Step s (.writeSecret space) out t :=
  write_secret_taken live later (fun server => server_configured_negotiated reach server configured)
    fresh increasing (fun older => (reachable_crypto_sane reach older).1)

/-- The order half of the secrets fit: the write secrets the connection
installs are entries of `QuicTlsService.secrets` in this endpoint's
direction, taken in list order (`index`, increasing along the run). -/
def WriteSecretsIndexed {w : Codec} (svc : QuicTlsService w) (run : Run) (index : Nat → Nat) : Prop :=
  (∀ n space, run.event n = .writeSecret space →
    ∃ secret, svc.secrets[index n]? = some (levelOf space, decide ((run.state n).role = .client), secret)) ∧
  ∀ n m a b, n < m → run.event n = .writeSecret a → run.event m = .writeSecret b → index n < index m

/-- The role is the same in every state of a run. -/
theorem run_role (run : Run) : ∀ n, (run.state n).role = (run.state 0).role := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      rcases run.valid n with step | ⟨_, same, _⟩
      · exact (step_role step).trans ih
      · rw [same]; exact ih

/-- RFC 9001 section 4.1.4, by TLS's `QuicTlsService.secretsOrdered`: under
the ordered fit, the connection is never handed a Handshake write secret
after the 1-RTT one. -/
theorem service_write_order {w : Codec} (svc : QuicTlsService w) (run : Run) (index : Nat → Nat)
    (fit : WriteSecretsIndexed svc run index) (order : n < m)
    (first : run.event n = .writeSecret .application) (second : run.event m = .writeSecret .handshake) :
    False := by
  obtain ⟨ap, hap⟩ := fit.1 n _ first
  obtain ⟨hs, hhs⟩ := fit.1 m _ second
  rw [run_role run n] at hap
  rw [run_role run m] at hhs
  have before := svc.secretsOrdered (index m) (index n) _ hs ap hhs hap
  have after := fit.2 n m _ _ order first second
  omega

#print axioms write_secret_taken
#print axioms reachable_write_secret_taken
#print axioms service_write_order

/-- The invariant is not vacuous: the ClientHello run's state after the
delivery is reachable and has delivered every received byte. -/
theorem hello_delivered_all :
    Reachable (rxDelivered (Tls.handshakeG.enc helloMsg)) ∧
      ((rxDelivered (Tls.handshakeG.enc helloMsg)).crypto .initial).delivered =
        (rxDelivered (Tls.handshakeG.enc helloMsg)).receiveHigh .initial ∧
      0 < (rxDelivered (Tls.handshakeG.enc helloMsg)).receiveHigh .initial := by
  have r0 : Reachable rxServer := .start rxConfig_valid (by simp [InitialChoice]) (fun h => by cases h)
  have r1 := Reachable.step r0 (rx_receive _ helloMsg_short)
  have r2 := Reachable.step r1 (rx_read (Tls.handshakeG.enc helloMsg))
  refine ⟨.step r2 (rx_deliver _), ?_, ?_⟩
  · simp only [rxDelivered, rxCredited, setAt_same, rxCrypto]
    simp only [rxReceived, creditNew, observePath, recordReceive, rxFramed, rx_generation]
    simp [rxServer, initial, rxPacket, setAt]
  · simp only [rxDelivered, rxCredited]
    simp only [rxReceived, creditNew, observePath, recordReceive, rxFramed, rx_generation]
    simp [rxServer, initial, rxPacket, setAt, Tls.handshakeG, Tls.u8]

end Sane

#print axioms reachable_crypto_sane
#print axioms reachable_read_secret_taken
#print axioms hello_delivered_all
#print axioms rx_receive
#print axioms rx_delivered_only
#print axioms hello_delivered
#print axioms hello_receive_level
#print axioms rxService
#print axioms finished_delivered
#print axioms finished_reads
#print axioms finished_alerts
#print axioms finished_receive_level
#print axioms finished_ends

end QuicConnSpec.TlsFit
