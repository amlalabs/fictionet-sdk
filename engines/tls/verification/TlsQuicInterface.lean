import TlsInvariant

/-! # What TLS provides to QUIC (RFC 9001)

QUIC does not use the TLS record layer. It carries the handshake bytes
itself, in CRYPTO frames at four encryption levels, and protects packets
with keys derived from secrets TLS hands it per level and direction
(RFC 9001 sections 4 and 5). This file states that interface over this
engine's state and messages, for the QUIC engine to import. It does not
build a QUIC mode of the engine; the obligations a QUIC mode must meet are
the fields of `QuicTlsService`.

| RFC 9001 | Requirement | Definition |
| --- | --- | --- |
| 4.1.3 | Handshake bytes are sent and received per encryption level, in order; a message at the wrong level is an error. | `messageLevel`, `QuicTlsService.sendLevel`, `QuicTlsService.receiveLevel` |
| 4.1.4 | Keys become available per level and direction as the handshake advances. | `levelSecret`, `QuicTlsService.secretsAgree` |
| 5.2 | Initial keys come from the client's Destination Connection ID, not from TLS. | `levelSecret` (initial is none) |
| 4.6.1, 8.3 | 0-RTT uses the early traffic secret; clients MUST NOT send EndOfEarlyData. | `messageLevel` (none), `levelSecret` |
| 6 | QUIC does its own key update; endpoints MUST NOT send a TLS KeyUpdate. | `messageLevel` (none) |
| 8.4 | Middlebox compatibility mode (CCS, nonempty legacy_session_id) MUST NOT be used. | `QuicTlsService.noCompatibility` |
| 8.2 | quic_transport_parameters (0x39) is carried in ClientHello and EncryptedExtensions. | `QuicTlsService.transportParameters` |
| 4.1.1, 4.1.2 | Handshake complete and handshake confirmed are reported to QUIC. | `QuicTlsService.complete` |
-/

namespace TlsEngine

/-- RFC 9001 section 4: the four encryption levels. -/
inductive Level where
  | initial | zeroRtt | handshake | oneRtt
  deriving DecidableEq, Repr

/-- RFC 9001 section 4.1.3: the level each handshake message is carried at.
Post-handshake authentication and tickets use 1-RTT. EndOfEarlyData and
KeyUpdate are never sent over QUIC (sections 8.3 and 6). -/
def messageLevel (connected : Bool) : Body → Option Level
  | .clientHello _ | .serverHello _ => some .initial
  | .encryptedExtensions _ => some .handshake
  | .certificateRequest _ | .certificate _ | .certificateVerify _ | .finished _ =>
      some (if connected then .oneRtt else .handshake)
  | .newSessionTicket _ => some .oneRtt
  | .endOfEarlyData | .keyUpdate _ => none

/-- The stream engine's record epochs, read as QUIC levels: the same keys
protect the same messages. -/
def epochLevel : Epoch → Level
  | .plaintext => .initial
  | .early => .zeroRtt
  | .handshake => .handshake
  | .application _ => .oneRtt

/-- RFC 9001 section 4.1.4: the secret TLS provides for a level and
direction. Initial secrets come from QUIC itself (section 5.2). The 0-RTT
secret exists only from client to server. -/
def levelSecret (c : State) (level : Level) (fromClient : Bool) : Option Bytes :=
  match level with
  | .initial => none
  | .zeroRtt => if fromClient then (c.earlyWrite.or c.earlyRead).map Traffic.secret else none
  | .handshake =>
      let s := if fromClient then c.clientHandshakeSecret else c.serverHandshakeSecret
      if s = [] then none else some s
  | .oneRtt =>
      let s := if fromClient then c.clientApplicationSecret else c.serverApplicationSecret
      if s = [] then none else some s

/-- RFC 9001: what a QUIC mode of this engine must provide. `send` and
`receive` replace the record layer with ordered handshake bytes per level;
`secrets` reports the secrets of `levelSecret` as they become available. -/
structure QuicTlsService (w : Codec) where
  /-- The handshake bytes handed to QUIC, with their level. -/
  sent : List (Level × Bytes)
  /-- Handshake bytes QUIC delivered, with the level of the packet. -/
  received : List (Level × Bytes)
  /-- Section 4.1.3: every message sent is the exact encoding, at its level. -/
  sendLevel : ∀ level bytes, (level, bytes) ∈ sent →
    ∃ connected m, bytes = w.encode m ∧ messageLevel connected m = some level
  /-- Section 4.1.3: a message received at another level is a fatal error. -/
  receiveLevel : Prop
  /-- Section 4.1.4: the secrets reported agree with the engine's key schedule. -/
  secretsAgree : State → Prop
  /-- Section 8.4: no compatibility CCS and an empty legacy_session_id. -/
  noCompatibility : Prop
  /-- Section 8.2: quic_transport_parameters in ClientHello and
  EncryptedExtensions, missing ones fatal with missing_extension. -/
  transportParameters : Prop
  /-- Sections 4.1.1 and 4.1.2: handshake complete and confirmed. -/
  complete : Prop

theorem messageLevel_endOfEarlyData (connected : Bool) :
    messageLevel connected .endOfEarlyData = none := rfl

theorem messageLevel_keyUpdate (connected : Bool) (r : UInt8) :
    messageLevel connected (.keyUpdate r) = none := rfl

/-- Every message QUIC carries has a level, and only EndOfEarlyData and
KeyUpdate lack one. -/
theorem messageLevel_isSome (connected : Bool) (m : Body) :
    (messageLevel connected m).isSome ↔ (m ≠ .endOfEarlyData ∧ ∀ r, m ≠ .keyUpdate r) := by
  cases m <;> simp [messageLevel]

/-- RFC 9001 section 4.1.4 for this engine: once a ServerHello has been
committed, both handshake secrets are the RFC 8446 section 7.1 derivations
from the transcript through ServerHello. -/
theorem installHandshake_secrets (w : Codec) (k : Crypto) (cfg : Config) (c : State)
    (sh : ServerHello) (info : SuiteInfo) (suite : k.suite sh.cipherSuite = some info) :
    let d := installHandshake w k cfg c sh
    let h := info.hash
    let psk := selectedPsk w cfg (helloOf c) sh
    let early := extract k h (zeros h) ((psk.map Psk.secret).getD (zeros h))
    let shared := (agreement w k cfg c sh).getD (zeros h)
    let hs := extract k h (derive w k h early "derived" []) shared
    let transcript := c.transcript ++ w.encode (.serverHello sh)
    d.clientHandshakeSecret = derive w k h hs "c hs traffic" transcript ∧
    d.serverHandshakeSecret = derive w k h hs "s hs traffic" transcript := by
  simp [installHandshake, suite]

end TlsEngine
