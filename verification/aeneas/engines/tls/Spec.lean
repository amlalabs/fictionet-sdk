import Std

/-
RFC 8446 specification of the certificate authenticated server implemented by
the handshake and record machines. Appendix A.2's parameter selection is
atomic with ClientHello acceptance. Its server flight is expanded into the
states named by the Rust; WAIT_FLIGHT2 without client authentication is
WaitFinished. Optional paths that the engine cannot execute are not invented.
Handshake events below are complete decoded messages, after record protection
and reassembly. Record events below are individual wire records. Their caller
must connect the two interfaces in order, without dropping or inventing bytes.
Neither interface specifies QUIC transport or the caller's cryptographic code.
TLS has no byte acknowledgments, retransmission windows or reset exchange.
RFC 8446 section 6.1 assumes reliable ordered transport and delivery of pending
writes before transport closure; those are environmental obligations.
-/
namespace Rfc8446

/-- The record interface applies Close when taken. Retained application
records are delivered first; Closed reports that close_notify left the
network output. SendClose below is the obligation to send that alert. -/
def CloseApplied (closed closing unapplied : Bool) : Prop :=
  closed = true ∧ closing = true ∧ unapplied = false

def ClosedReport (application : Option Nat) (closing : Bool) : Prop :=
  application = none ∧ closing = false

/-- RFC 8446 section 3.1: an octet string. -/
abbrev Bytes := List UInt8

/-- RFC 8446 Appendix A.2: the implemented server path, with outgoing flight
states expanded and closure and fatal failure made explicit. -/
inductive State where
  | Start | Negotiated | ServerHello | EncryptedExtensions | Certificate
  | CertificateVerify | WaitFinished | Connected | Closed | Failed
  deriving DecidableEq, Repr

/-- RFC 8446 sections 4, 4.6.3, 5 and 6: semantic events at the handshake
interface. Finished is distinguished by direction in its source state. -/
inductive Event where
  | ClientHello | ServerHello | EncryptedExtensions | Certificate
  | CertificateVerify | Finished | KeyUpdate | Application
  | ChangeCipherSpec | Close | PeerClose | UserCanceled | Fatal | Invalid | Idle
  deriving DecidableEq, Repr

/-- RFC 8446 sections 6 and 6.2: alerts relevant to this server path.
Unknown received alert descriptions are fatal as well. -/
inductive Alert where
  | unexpectedMessage | badRecordMac | recordOverflow | handshakeFailure
  | illegalParameter | decodeError | decryptError | protocolVersion
  | internalError | missingExtension | unsupportedExtension
  deriving DecidableEq, Repr

/-- RFC 8446 sections 4.4.4 and 6: send and receive are independent. -/
inductive Direction where
  | read | write
  deriving DecidableEq, Repr

/-- RFC 8446 sections 4.4.4, 4.6.3 and 7: traffic key epochs. -/
inductive Epoch where
  | initial | handshake | application (generation : Nat)
  deriving DecidableEq, Repr

/-- RFC 8446 sections 3.3 and 3.4: fixed width network byte order. -/
def networkBytes : Nat → Nat → Bytes
  | 0, _ => []
  | n + 1, value => networkBytes n (value / 256) ++ [UInt8.ofNat value]

/-- RFC 8446 section 3.4: a length prefixed vector. -/
def vector (width : Nat) (body : Bytes) : Bytes :=
  networkBytes width body.length ++ body

/-- RFC 8446 section 4: the handshake header participates in the transcript. -/
def handshakeBytes (kind : UInt8) (body : Bytes) : Bytes :=
  kind :: vector 3 body

/-- RFC 8446 section 4.2: unknown extensions remain opaque to this engine. -/
structure Extension where
  kind : Nat
  data : Bytes
  deriving DecidableEq, Repr

/-- RFC 8446 section 4.2: extension type and length are unsigned sixteen bits. -/
def extensionBytes (e : Extension) : Bytes := networkBytes 2 e.kind ++ vector 2 e.data

/-- RFC 8446 sections 4.1.2 and 4.2: extension vector syntax and uniqueness. -/
def ExtensionsWellFormed (es : List Extension) : Prop :=
  (es.map Extension.kind).Nodup ∧
  (es.flatMap extensionBytes).length ≤ 65535 ∧
  ∀ e ∈ es, e.kind ≤ 65535 ∧ e.data.length ≤ 65535

/-- RFC 8446 sections 4.2.1, 4.2.3 and 4.2.7: vectors of sixteen bit IDs. -/
def identifiers (xs : List Nat) : Bytes := xs.flatMap (networkBytes 2)

/-- RFC 8446 section 4.2.8: one offered key share. -/
structure Share where
  group : Nat
  exchange : Bytes
  deriving DecidableEq, Repr

/-- RFC 8446 section 4.2.8: key share wire structure. -/
def shareBytes (s : Share) : Bytes := networkBytes 2 s.group ++ vector 2 s.exchange

/-- RFC 8446 section 4.1.2: parsed ClientHello, with recognized extension
contents supplied as witnesses by ClientHelloRules, not unchecked flags. -/
structure ClientHello where
  legacyVersion : Nat
  random : Bytes
  session : Bytes
  suites : List Nat
  compression : Bytes
  extensions : List Extension
  deriving DecidableEq, Repr

/-- RFC 8446 section 4.1.2: exact ClientHello body encoding. -/
def clientHelloBody (h : ClientHello) : Bytes :=
  networkBytes 2 h.legacyVersion ++ h.random ++ vector 1 h.session ++
  vector 2 (identifiers h.suites) ++ vector 1 h.compression ++
  vector 2 (h.extensions.flatMap extensionBytes)

/-- RFC 8446 sections 4.2 and 4.2.11: extension membership and PSK placement.
Offering PSK does not oblige this certificate server to select a PSK. -/
def Offers (h : ClientHello) (kind : Nat) (data : Bytes) : Prop :=
  ⟨kind, data⟩ ∈ h.extensions

/-- RFC 8446 sections 3, 4.1.2 and 4.2: ClientHello syntax, separately
from its semantic negotiation and extension uniqueness requirements. -/
def HelloSyntax (h : ClientHello) : Prop :=
  h.legacyVersion ≤ 65535 ∧ h.random.length = 32 ∧ h.session.length ≤ 32 ∧
  1 ≤ h.suites.length ∧ h.suites.length ≤ 32767 ∧
  (∀ suite ∈ h.suites, suite ≤ 65535) ∧
  1 ≤ h.compression.length ∧ h.compression.length ≤ 255 ∧
  8 ≤ (h.extensions.flatMap extensionBytes).length ∧
  (h.extensions.flatMap extensionBytes).length ≤ 65535 ∧
  ∀ e ∈ h.extensions, e.kind ≤ 65535 ∧ e.data.length ≤ 65535

/-- RFC 8446 section 4.2.11: offered PSK identities and binders must be
nonempty, fit their vectors and correspond one to one, even when not selected.
Each identity carries an unsigned thirty two bit obfuscated ticket age. -/
def PskSyntax (data : Bytes) : Prop :=
  ∃ (identities : List (Bytes × Nat)) (binders : List Bytes),
    0 < identities.length ∧ identities.length = binders.length ∧
    (∀ identity ∈ identities,
      1 ≤ identity.1.length ∧ identity.1.length ≤ 65535 ∧ identity.2 < 2 ^ 32) ∧
    (∀ binder ∈ binders, 32 ≤ binder.length ∧ binder.length ≤ 255) ∧
    (identities.flatMap (fun identity =>
      vector 2 identity.1 ++ networkBytes 4 identity.2)).length ≤ 65535 ∧
    (binders.flatMap (vector 1)).length ≤ 65535 ∧
    data = vector 2 (identities.flatMap (fun identity =>
      vector 2 identity.1 ++ networkBytes 4 identity.2)) ++
      vector 2 (binders.flatMap (vector 1))

/-- RFC 8446 sections 4.1.2, 4.2, 4.2.1, 4.2.3, 4.2.7, 4.2.8,
4.2.9 and 4.2.11: negotiation for AES GCM with SHA256, X25519 and ECDSA
P256 SHA256. Other offered suites, groups and unknown extensions are ignored.
The subsequence clause states share order, not just group membership.
The server does not select PSK and consequently does not verify a binder. -/
def ClientHelloRules (h : ClientHello) (versions groups signatures : List Nat)
    (shares : List Share) : Prop :=
  HelloSyntax h ∧ h.legacyVersion = 0x0303 ∧ h.compression = [0] ∧
  ExtensionsWellFormed h.extensions ∧
  8 ≤ (h.extensions.flatMap extensionBytes).length ∧
  Offers h 43 (vector 1 (identifiers versions)) ∧
  1 ≤ versions.length ∧ versions.length ≤ 127 ∧ 0x0304 ∈ versions ∧
  Offers h 10 (vector 2 (identifiers groups)) ∧
  1 ≤ groups.length ∧ groups.length ≤ 32767 ∧ 29 ∈ groups ∧
  Offers h 13 (vector 2 (identifiers signatures)) ∧
  1 ≤ signatures.length ∧ signatures.length ≤ 32767 ∧ 0x0403 ∈ signatures ∧
  (∀ id ∈ versions ++ groups ++ signatures, id ≤ 65535) ∧
  Offers h 51 (vector 2 (shares.flatMap shareBytes)) ∧
  (shares.flatMap shareBytes).length ≤ 65535 ∧
  (shares.map Share.group).Nodup ∧ (shares.map Share.group).Sublist groups ∧
  (∀ s ∈ shares, s.group ≤ 65535 ∧ 1 ≤ s.exchange.length ∧ s.exchange.length ≤ 65535) ∧
  (∃ s ∈ shares, s.group = 29 ∧ s.exchange.length = 32) ∧
  0x1301 ∈ h.suites ∧
  (∀ e ∈ h.extensions, e.kind = 41 →
    PskSyntax e.data ∧ h.extensions.getLast? = some e ∧
      ∃ modes, Offers h 45 (vector 1 modes) ∧
        1 ≤ modes.length ∧ modes.length ≤ 255) ∧
  (∀ e ∈ h.extensions, e.kind = 42 → e.data = [] ∧
    ∃ p ∈ h.extensions, p.kind = 41)

/-- RFC 8446 sections 4.1.3, 4.2.1 and 4.2.8: the server echoes the
session ID and selects only the offered suite, version and share group. -/
def serverHelloBody (h : ClientHello) (random share : Bytes) : Bytes :=
  networkBytes 2 0x0303 ++ random ++ vector 1 h.session ++
  networkBytes 2 0x1301 ++ [0] ++
  vector 2 ([Extension.mk 43 (networkBytes 2 0x0304),
    Extension.mk 51 (shareBytes ⟨29, share⟩)].flatMap extensionBytes)

/-- RFC 8446 sections 4.2 and 4.3.1: this record server sends no optional
EncryptedExtensions. The empty extension vector is still mandatory. -/
def encryptedExtensionsBody : Bytes := vector 2 []

/-- RFC 8446 section 4.4.2: the implemented single certificate chain has
an empty request context and no per certificate extensions. -/
def certificateBody (certificate : Bytes) : Bytes :=
  vector 1 [] ++ vector 3 (vector 3 certificate ++ vector 2 [])

/-- RFC 8446 sections 4.4.1, 4.4.3, 4.4.4, 5.2 and 7:
cryptographic primitives supplied by the caller, universally quantified in
the specification. No soundness or security law is silently assumed. -/
structure Crypto where
  hash : Bytes → Bytes
  hmac : Bytes → Bytes → Bytes
  extract : Bytes → Bytes → Bytes
  expandLabel : Bytes → Bytes → Bytes → Nat → Bytes
  signatureValid : Bytes → Bytes → Bytes → Prop
  exchangeValid : Bytes → Bytes → Bytes → Prop
  encrypt : Bytes → Bytes → Bytes → Bytes → Bytes
  openRecord : Bytes → Bytes → Bytes → Bytes → Option Bytes

/-- RFC 8446 section 7.1: Derive Secret includes the transcript hash. -/
def deriveSecret (crypto : Crypto) (secret label transcript : Bytes) : Bytes :=
  crypto.expandLabel secret label (crypto.hash transcript) 32

/-- RFC 8446 section 7.1: the non PSK handshake secret. -/
def handshakeSecret (crypto : Crypto) (shared : Bytes) : Bytes :=
  crypto.extract
    (deriveSecret crypto (crypto.extract (List.replicate 32 0) (List.replicate 32 0))
      "derived".toUTF8.toList []) shared

/-- RFC 8446 section 7.1: the master secret follows the handshake secret. -/
def masterSecret (crypto : Crypto) (secret : Bytes) : Bytes :=
  crypto.extract (deriveSecret crypto secret "derived".toUTF8.toList [])
    (List.replicate 32 0)

/-- RFC 8446 section 4.4.3: server CertificateVerify domain separation. -/
def signedContent (crypto : Crypto) (transcript : Bytes) : Bytes :=
  List.replicate 64 32 ++ "TLS 1.3, server CertificateVerify".toUTF8.toList ++
  [0] ++ crypto.hash transcript

/-- RFC 8446 section 4.4.4: Finished authenticates the transcript through
the preceding handshake message using the directional handshake secret. -/
def verifyData (crypto : Crypto) (secret transcript : Bytes) : Bytes :=
  crypto.hmac (crypto.expandLabel secret "finished".toUTF8.toList [] 32)
    (crypto.hash transcript)

/-- RFC 8446 section 7.2: next directional application traffic secret. -/
def nextSecret (crypto : Crypto) (secret : Bytes) : Bytes :=
  crypto.expandLabel secret "traffic upd".toUTF8.toList [] 32

/-- RFC 8446 sections 5.3 and 7.3: one directional traffic key. Sequence is
a natural number, with the exhausted value as a sentinel, never modular. -/
structure Traffic where
  epoch : Epoch
  secret : Bytes
  sequence : Nat
  deriving DecidableEq, Repr

/-- RFC 8446 sections 5.3, 5.5 and 7.3: new keys start at sequence zero. -/
def traffic (epoch : Epoch) (secret : Bytes) : Traffic := ⟨epoch, secret, 0⟩

/-- RFC 8446 sections 4.6.3, 5.3 and 7.2: update one direction only. -/
def updatedTraffic (crypto : Crypto) (old : Traffic) : Traffic :=
  match old.epoch with
  | .application n => traffic (.application (n + 1)) (nextSecret crypto old.secret)
  | _ => old

/-- RFC 8446 sections 4.4.4 and 6.1: closure is directional. Closed denotes
both directions closed; receiving close_notify alone need not enter Closed. -/
structure Connection where
  state : State := .Start
  transcript : Bytes := []
  hello : Option ClientHello := none
  certificate : Bytes := []
  serverShare : Bytes := []
  secret : Bytes := []
  clientHandshake : Bytes := []
  serverHandshake : Bytes := []
  read : Option Traffic := none
  write : Option Traffic := none
  readClosed : Bool := false
  writeClosed : Bool := false
  responsePending : Bool := false
  deriving DecidableEq, Repr

/-- RFC 8446 sections 4, 4.4.4, 4.6.3, 5 and 6: observable effects.
Write precedes Install on every key changing outgoing message. -/
inductive Output where
  | Write (epoch : Epoch) (message : Bytes)
  | Install (direction : Direction) (key : Traffic)
  | Complete
  | Application (bytes : Bytes)
  | SendAlert (alert : Alert)
  | SendClose
  | EndOfData
  | Failed
  deriving DecidableEq, Repr

/-- RFC 8446 sections 4 and 5.1: semantic event data after ordered record
reassembly. For writes the fields describe the message being sent. -/
structure Input where
  event : Event
  direction : Direction := .read
  body : Bytes := []
  boundary : Bool := true
  epoch : Epoch := .initial
  hello : Option ClientHello := none
  versions : List Nat := []
  groups : List Nat := []
  signatures : List Nat := []
  shares : List Share := []
  serverRandom : Bytes := []
  serverShare : Bytes := []
  shared : Bytes := []
  certificate : Bytes := []
  signature : Bytes := []
  request : Nat := 0
  alert : Alert := .internalError

/-- RFC 8446 Appendix A.2 and sections 4.1.2, 4.4.4, 4.6.3 and 5:
all ordering edges for the implemented path. None means unexpected_message.
Idle represents the absence of an external event, not a TLS wire message. -/
def nextState (s : State) (e : Event) : Option State :=
  match s, e with
  | .Closed, _ => some .Closed
  | .Failed, _ => some .Failed
  | _, .Idle | _, .UserCanceled | _, .PeerClose | _, .Close => some s
  | _, .Fatal => some .Failed
  | .Start, .ClientHello => some .Negotiated
  | .Negotiated, .ServerHello => some .ServerHello
  | .ServerHello, .EncryptedExtensions => some .EncryptedExtensions
  | .EncryptedExtensions, .Certificate => some .Certificate
  | .Certificate, .CertificateVerify => some .CertificateVerify
  | .CertificateVerify, .Finished => some .WaitFinished
  | .WaitFinished, .Finished => some .Connected
  | .Connected, .KeyUpdate | .Connected, .Application => some .Connected
  | .Negotiated, .ChangeCipherSpec | .ServerHello, .ChangeCipherSpec
  | .EncryptedExtensions, .ChangeCipherSpec | .Certificate, .ChangeCipherSpec
  | .CertificateVerify, .ChangeCipherSpec | .WaitFinished, .ChangeCipherSpec => some s
  | _, _ => none

/-- RFC 8446 sections 4.1.2, 4.4.4, 4.6.3 and 5.1: messages that
immediately precede key changes must end their records. -/
def NeedsBoundary (e : Event) : Prop :=
  e = .ClientHello ∨ e = .ServerHello ∨ e = .Finished ∨ e = .KeyUpdate

/-- RFC 8446 sections 4.1.2 and 4.2: mandatory rejection causes that can
be distinguished before negotiation. Syntax errors arrive as Invalid. -/
noncomputable def HelloError (h : ClientHello) (versions groups signatures : List Nat)
    (shares : List Share) : Alert := by
  classical
  exact
    if ¬HelloSyntax h then .decodeError
    else if h.legacyVersion ≠ 0x0303 then .protocolVersion
    else if h.compression ≠ [0] ∨ ¬(h.extensions.map Extension.kind).Nodup then .illegalParameter
    else if ¬∃ e ∈ h.extensions, e.kind = 43 then .protocolVersion
    else if ¬Offers h 43 (vector 1 (identifiers versions)) then .decodeError
    else if versions.length = 0 ∨ versions.length > 127 ∨
        (∃ id ∈ versions, id > 65535) then .decodeError
    else if 0x0304 ∉ versions then .protocolVersion
    else if (∃ e ∈ h.extensions, e.kind = 41) ∧
        ¬(∃ e ∈ h.extensions, e.kind = 45) then .missingExtension
    else if ∃ e ∈ h.extensions, e.kind = 41 ∧ h.extensions.getLast? ≠ some e then .illegalParameter
    else if (∃ e ∈ h.extensions, e.kind = 42) ∧
        ¬(∃ e ∈ h.extensions, e.kind = 41) then .missingExtension
    else if (¬∃ e ∈ h.extensions, e.kind = 10) ∨
        (¬∃ e ∈ h.extensions, e.kind = 13) ∨
        (¬∃ e ∈ h.extensions, e.kind = 51) then .missingExtension
    else if ¬Offers h 10 (vector 2 (identifiers groups)) ∨
        ¬Offers h 13 (vector 2 (identifiers signatures)) ∨
        ¬Offers h 51 (vector 2 (shares.flatMap shareBytes)) ∨
        (∃ e ∈ h.extensions, e.kind = 41 ∧ ¬PskSyntax e.data) then .decodeError
    else if groups.length = 0 ∨ groups.length > 32767 ∨
        signatures.length = 0 ∨ signatures.length > 32767 ∨
        (∃ id ∈ groups ++ signatures, id > 65535) ∨
        (shares.flatMap shareBytes).length > 65535 ∨
        (∃ s ∈ shares, s.group > 65535 ∨ s.exchange.length = 0 ∨
          s.exchange.length > 65535) then .decodeError
    else if ∃ s ∈ shares, s.group = 29 ∧ s.exchange.length ≠ 32 then .illegalParameter
    else if 0x1301 ∉ h.suites ∨ 29 ∉ groups ∨ 0x0403 ∉ signatures ∨
        ¬(∃ s ∈ shares, s.group = 29 ∧ s.exchange.length = 32) then .handshakeFailure
    else .illegalParameter

/-- RFC 8446 sections 4, 4.4.4 and 5: the expected protection epoch for
complete incoming handshake messages; outgoing effects name their own epoch. -/
def IncomingEpoch (c : Connection) (i : Input) : Prop :=
  match i.event with
  | .ClientHello => i.epoch = .initial
  | .Finished => c.state ≠ .WaitFinished ∨ i.epoch = .handshake
  | .KeyUpdate | .Application =>
      i.epoch = ((if i.direction = .read then c.read else c.write).map Traffic.epoch).getD .initial
  | _ => True

/-- RFC 8446 Appendix A.2 and section 4.4.4: direction is part of message
ordering. An outgoing Finished is not evidence of peer authentication. -/
def DirectionValid (c : Connection) (i : Input) : Prop :=
  match i.event with
  | .ClientHello | .ChangeCipherSpec | .PeerClose | .Fatal | .UserCanceled =>
      i.direction = .read
  | .ServerHello | .EncryptedExtensions | .Certificate | .CertificateVerify | .Close =>
      i.direction = .write ∧ c.writeClosed = false
  | .Finished =>
      if c.state = .WaitFinished then i.direction = .read
      else i.direction = .write ∧ c.writeClosed = false
  | _ => True

/-- RFC 8446 sections 4.1 through 4.4: outgoing messages are tied to the
accepted ClientHello and the transcript, not to a generic checked flag. -/
def MessageValid (crypto : Crypto) (c : Connection) (i : Input) : Prop :=
  i.body.length ≤ 0xffffff ∧ DirectionValid c i ∧
  (NeedsBoundary i.event → i.boundary = true) ∧ IncomingEpoch c i ∧
  match i.event with
  | .ClientHello => ∃ h, i.hello = some h ∧
      ClientHelloRules h i.versions i.groups i.signatures i.shares ∧
      i.body = clientHelloBody h ∧ i.serverShare.length = 32 ∧
      ∃ share ∈ i.shares, share.group = 29 ∧
        crypto.exchangeValid share.exchange i.serverShare i.shared
  | .ServerHello => ∃ h, c.hello = some h ∧ i.serverRandom.length = 32 ∧
      i.serverShare = c.serverShare ∧ i.serverShare.length = 32 ∧
      i.body = serverHelloBody h i.serverRandom i.serverShare
  | .EncryptedExtensions => i.body = encryptedExtensionsBody
  | .Certificate => 0 < i.certificate.length ∧ i.certificate.length ≤ 16300 ∧
      i.body = certificateBody i.certificate
  | .CertificateVerify =>
      crypto.signatureValid c.certificate (signedContent crypto c.transcript) i.signature ∧
      i.signature.length ≤ 65535 ∧
      i.body = networkBytes 2 0x0403 ++ vector 2 i.signature
  | .Finished => i.body.length = 32 ∧
      i.body = verifyData crypto
        (if c.state = .WaitFinished then c.clientHandshake else c.serverHandshake)
        c.transcript
  | .KeyUpdate => i.request ≤ 1 ∧ i.body = [UInt8.ofNat i.request] ∧
      (if i.direction = .read then
        ∃ key n, c.read = some key ∧ key.epoch = .application n
      else c.writeClosed = false ∧ (c.responsePending = true → i.request = 0) ∧
        ∃ key n, c.write = some key ∧ key.epoch = .application n)
  | .Application =>
      i.body.length ≤ 16384 ∧
      if i.direction = .read then c.readClosed = false ∧
        ∃ key n, c.read = some key ∧ key.epoch = .application n
      else c.writeClosed = false ∧ c.responsePending = false ∧
        ∃ key n, c.write = some key ∧ key.epoch = .application n
  | .ChangeCipherSpec => i.body = [1] ∧ i.epoch = .initial
  | .Invalid => False
  | _ => True

/-- RFC 8446 sections 4.4.1 and 4.6.3: post handshake KeyUpdate and
non handshake messages do not enter the initial handshake transcript. -/
def messageKind : Event → Option UInt8
  | .ClientHello => some 1
  | .ServerHello => some 2
  | .EncryptedExtensions => some 8
  | .Certificate => some 11
  | .CertificateVerify => some 15
  | .Finished => some 20
  | _ => none

/-- RFC 8446 sections 4 and 4.6.3: KeyUpdate has a wire header even though
it does not belong to the initial handshake transcript. -/
def wireKind (event : Event) : Option UInt8 :=
  if event = .KeyUpdate then some 24 else messageKind event

/-- RFC 8446 sections 4 and 5.1: bytes emitted or consumed by reassembly. -/
def inputBytes (i : Input) : Bytes :=
  match wireKind i.event with
  | some kind => handshakeBytes kind i.body
  | none => []

/-- RFC 8446 section 5.1: a byte position at an actual record boundary. -/
def RecordBoundary (records : List Bytes) (position : Nat) : Prop :=
  ∃ before after, records = before ++ after ∧
    (before.flatMap id).length = position

/-- RFC 8446 sections 4 and 5.1: ordered fragmentation and coalescing
within a single key epoch conserve all handshake bytes. Complete messages
are bounded by their twenty four bit lengths. Boundary flags are derived
from record positions. A partial message cannot cross to another epoch;
non handshake interleaving is separately forbidden by ContentError. -/
def Reassembly (epoch : Epoch) (records : List Bytes) (messages : List Input) : Prop :=
  (∀ record ∈ records, 0 < record.length ∧ record.length ≤ 16384) ∧
  (∀ i ∈ messages, (wireKind i.event).isSome = true ∧
    i.body.length ≤ 0xffffff ∧ i.epoch = epoch) ∧
  records.flatMap id = messages.flatMap inputBytes ∧
  ∀ before i after, messages = before ++ i :: after →
    (i.boundary = true ↔ RecordBoundary records
      ((before.flatMap inputBytes).length + (inputBytes i).length))

/-- RFC 8446 section 4.4.1: append the complete header and body in order. -/
def appendTranscript (c : Connection) (i : Input) : Connection :=
  match messageKind i.event with
  | some kind => { c with transcript := c.transcript ++ handshakeBytes kind i.body }
  | none => c

/-- RFC 8446 sections 6 and 6.2: a fatal error destroys secrets and stops
both directions; no application delivery survives an abort. -/
def abort (c : Connection) : Connection :=
  { c with
    state := .Failed
    transcript := []
    hello := none
    certificate := []
    serverShare := []
    secret := []
    clientHandshake := []
    serverHandshake := []
    read := none
    write := none
    readClosed := true
    writeClosed := true
    responsePending := false }

/-- RFC 8446 section 6.1: close_notify closes only the indicated direction. -/
def closeDirection (c : Connection) (direction : Direction) : Connection :=
  let d := match direction with
    | .read => { c with readClosed := true }
    | .write => { c with writeClosed := true }
  if d.readClosed && d.writeClosed then { d with state := .Closed } else d

/-- RFC 8446 sections 4.4.4, 4.6.3 and 7.1: successful handshake effects.
Handshake secrets are installed after ServerHello; server application write
keys after its Finished; client application read keys only after its Finished. -/
def accepted (crypto : Crypto) (c : Connection) (i : Input) (s : State) :
    Connection × List Output :=
  let d := { appendTranscript c i with state := s }
  match i.event with
  | .ClientHello =>
      ({ d with
          hello := i.hello
          secret := handshakeSecret crypto i.shared
          serverShare := i.serverShare }, [])
  | .ServerHello =>
      let r := deriveSecret crypto c.secret "c hs traffic".toUTF8.toList d.transcript
      let w := deriveSecret crypto c.secret "s hs traffic".toUTF8.toList d.transcript
      let read := traffic .handshake r
      let write := traffic .handshake w
      ({ d with
          clientHandshake := r
          serverHandshake := w
          read := some read
          write := some write },
        [.Write .initial (handshakeBytes 2 i.body), .Install .read read, .Install .write write])
  | .EncryptedExtensions => (d, [.Write .handshake (handshakeBytes 8 i.body)])
  | .Certificate => ({ d with certificate := i.certificate },
      [.Write .handshake (handshakeBytes 11 i.body)])
  | .CertificateVerify => (d, [.Write .handshake (handshakeBytes 15 i.body)])
  | .Finished =>
      if c.state = .WaitFinished then
        let throughServer := c.transcript
        let read := traffic (.application 0)
          (deriveSecret crypto (masterSecret crypto c.secret)
            "c ap traffic".toUTF8.toList throughServer)
        ({ d with read := some read }, [.Install .read read, .Complete])
      else
        let write := traffic (.application 0)
          (deriveSecret crypto (masterSecret crypto c.secret)
            "s ap traffic".toUTF8.toList d.transcript)
        ({ d with write := some write },
          [.Write .handshake (handshakeBytes 20 i.body), .Install .write write])
  | .KeyUpdate =>
      if i.direction = .read then
        ({ d with
            read := c.read.map (updatedTraffic crypto)
            responsePending := c.responsePending || i.request == 1 },
          (c.read.toList.map fun key => .Install .read (updatedTraffic crypto key)))
      else
        ({ d with write := c.write.map (updatedTraffic crypto), responsePending := false },
          c.write.toList.flatMap fun key =>
            [.Write key.epoch (handshakeBytes 24 i.body), .Install .write (updatedTraffic crypto key)])
  | .Application =>
      if i.direction = .read then (d, [.Application i.body])
      else (d, [.Write i.epoch i.body])
  | .Close => (closeDirection c .write, if c.writeClosed then [] else [.SendClose])
  | .PeerClose => (closeDirection c .read, if c.readClosed then [] else [.EndOfData])
  | _ => (d, [])

/-- RFC 8446 sections 4.4.4, 4.6.3 and 6: invalid Finished authenticators
cause decrypt_error; invalid KeyUpdate enums cause illegal_parameter. -/
noncomputable def messageError (i : Input) : Alert :=
  match i.event with
  | .Finished => if i.body.length = 32 then .decryptError else .decodeError
  | .ClientHello => (i.hello.map fun h =>
      HelloError h i.versions i.groups i.signatures i.shares).getD .decodeError
  | .KeyUpdate => if i.request > 1 then .illegalParameter else .decodeError
  | .Application => if i.body.length > 16384 then .recordOverflow else .illegalParameter
  | .Invalid => .decodeError
  | _ => .illegalParameter

/-- RFC 8446 section 6.1: incoming bytes after close_notify are ignored;
closing our write side does not suppress incoming handshake messages. -/
def Incoming (i : Input) : Bool :=
  match i.event with
  | .ClientHello | .PeerClose | .UserCanceled | .Fatal | .Invalid => true
  | .Finished => i.direction == .read
  | .Application | .KeyUpdate | .ChangeCipherSpec => i.direction == .read
  | _ => false

/-- RFC 8446 Appendix A.2 and sections 4 through 6: total processing of a
semantic event. Closed input is ignored. Fatal errors are distinct from
unknown messages, so a valid event cannot be arbitrarily aborted. -/
noncomputable def step (crypto : Crypto) (c : Connection) (i : Input) :
    Connection × List Output := by
  classical
  exact
    if c.state = .Closed ∨ c.state = .Failed then (c, [])
    else if c.readClosed && Incoming i then (c, [])
    else if i.event = .Fatal then (abort c, [.Failed])
    else if i.event = .Invalid then (abort c, [.SendAlert i.alert, .Failed])
    else match nextState c.state i.event with
    | none => (abort c, [.SendAlert .unexpectedMessage, .Failed])
    | some s =>
      if (NeedsBoundary i.event ∧ i.boundary ≠ true) ∨ ¬IncomingEpoch c i then
        (abort c, [.SendAlert .unexpectedMessage, .Failed])
      else if MessageValid crypto c i then accepted crypto c i s
      else (abort c, [.SendAlert (messageError i), .Failed])

/-- RFC 8446 sections 4 through 6: the handshake relation and its effects. -/
def Step (crypto : Crypto) (c : Connection) (i : Input)
    (outputs : List Output) (d : Connection) : Prop := step crypto c i = (d, outputs)

/-- RFC 8446 sections 4.4.4 and 4.6.3: this engine chooses to wait for the
peer Finished before sending application data. A pending update response
must be sent first. The RFC also permits servers to send in WaitFinished. -/
def CanSendApplication (c : Connection) : Prop :=
  c.state = .Connected ∧ c.writeClosed = false ∧ c.responsePending = false ∧
  ∃ key, c.write = some key ∧ ∃ n, key.epoch = .application n

/-- RFC 8446 sections 5.2 and 7.3: traffic key and IV derivation. -/
def trafficKey (crypto : Crypto) (key : Traffic) : Bytes :=
  crypto.expandLabel key.secret "key".toUTF8.toList [] 16

/-- RFC 8446 sections 5.3 and 7.3: twelve octet IV for AES GCM. -/
def trafficIV (crypto : Crypto) (key : Traffic) : Bytes :=
  crypto.expandLabel key.secret "iv".toUTF8.toList [] 12

/-- RFC 8446 section 5.3: left padded network sequence XOR static IV. -/
def nonce (crypto : Crypto) (key : Traffic) : Bytes :=
  (trafficIV crypto key).zipWith (fun a b => a ^^^ b)
    (List.replicate 4 0 ++ networkBytes 8 key.sequence)

/-- RFC 8446 sections 5.1 and 5.2: a complete wire record. -/
structure Record where
  kind : UInt8
  version : UInt16
  fragment : Bytes
  deriving DecidableEq, Repr

/-- RFC 8446 section 5.2: the complete record header is authenticated. -/
def recordHeader (r : Record) : Bytes :=
  [r.kind] ++ networkBytes 2 r.version.toNat ++ networkBytes 2 r.fragment.length

/-- RFC 8446 section 5.4: scan only authenticated plaintext, from the end.
No nonzero octet means there is no inner content type. -/
def scanPadding : Bytes → Option (UInt8 × Bytes)
  | [] => none
  | b :: bs => if b = 0 then scanPadding bs else some (b, bs.reverse)

/-- RFC 8446 sections 5.3 and 5.5: the engine's conservative AES GCM
record budget is below the RFC's approximate key usage bound. Sequence
numbers also have an independent sixty four bit limit. -/
def KeyUsable (key : Traffic) : Prop :=
  key.sequence < 2 ^ 64 ∧ key.sequence < 2 ^ 24

/-- RFC 8446 sections 5.1, 5.3 and 5.4: one direction's record state.
The caller sets partialHandshake from its actual reassembly state. -/
structure RecordState where
  phase : State
  key : Option Traffic
  partialHandshake : Bool
  closed : Bool
  failed : Bool
  deriving DecidableEq, Repr

/-- RFC 8446 sections 5 and 6: records deliver only authenticated content
when protection is active. A fatal record error has no content output. -/
inductive RecordResult where
  | content (kind : UInt8) (bytes : Bytes) (next : RecordState)
  | discarded (next : RecordState)
  | error (alert : Alert) (next : RecordState)
  deriving DecidableEq, Repr

/-- RFC 8446 sections 6 and 6.2: record failures discard the traffic key. -/
def recordFailure (s : RecordState) (alert : Alert) : RecordResult :=
  .error alert { s with key := none, failed := true, closed := true }

/-- RFC 8446 section 5: compatibility CCS can appear after ClientHello
and before the peer Finished, even while protected records are expected. -/
def CcsWindow (s : State) : Prop :=
  s = .Negotiated ∨ s = .ServerHello ∨ s = .EncryptedExtensions ∨
  s = .Certificate ∨ s = .CertificateVerify ∨ s = .WaitFinished

/-- RFC 8446 sections 5.1 and 5.4: content length, noninterleaving and
alert framing. A zero length application record is legal cover traffic. -/
def ContentError (s : RecordState) (kind : UInt8) (body : Bytes) : Option Alert :=
  if body.length > 16384 then some .recordOverflow
  else if kind != 21 && kind != 22 && kind != 23 then some .unexpectedMessage
  else if s.partialHandshake && kind != 22 then some .unexpectedMessage
  else if (kind == 22 || kind == 21) && body.isEmpty then some .unexpectedMessage
  else if kind == 21 && body.length != 2 then some .decodeError
  else if kind == 23 && s.phase != .Connected then some .unexpectedMessage
  else none

/-- RFC 8446 sections 5.1 through 5.4: authenticated plaintext delivery. -/
def deliverRecord (s : RecordState) (kind : UInt8) (body : Bytes) : RecordResult :=
  match ContentError s kind body with
  | some error => recordFailure s error
  | none => .content kind body s

/-- RFC 8446 sections 5 through 6: total record reception. Legacy record
version is ignored as required by section 5.1. CCS is recognized before
decryption. It neither consumes a sequence number nor changes keys. -/
noncomputable def receiveRecord (crypto : Crypto) (s : RecordState) (r : Record) :
    RecordResult := by
  classical
  exact
    if s.closed || s.failed then .discarded s
    else if r.kind = 20 then
      if CcsWindow s.phase ∧ r.fragment = [1] then .discarded s
      else recordFailure s .unexpectedMessage
    else match s.key with
    | none =>
      if r.fragment.length > 16384 then recordFailure s .recordOverflow
      else if r.kind != 21 && r.kind != 22 then recordFailure s .unexpectedMessage
      else deliverRecord s r.kind r.fragment
    | some key =>
      if r.fragment.length > 16640 then recordFailure s .recordOverflow
      else if r.kind != 23 then recordFailure s .unexpectedMessage
      else if ¬KeyUsable key then recordFailure s .internalError
      else match crypto.openRecord (trafficKey crypto key) (nonce crypto key)
          (recordHeader r) r.fragment with
      | none => recordFailure s .badRecordMac
      | some plain =>
        if plain.length > 16385 then recordFailure s .recordOverflow
        else match scanPadding plain.reverse with
        | none => recordFailure s .unexpectedMessage
        | some (kind, body) =>
          deliverRecord { s with key := some { key with sequence := key.sequence + 1 } }
            kind body

/-- RFC 8446 sections 5.1 through 5.5: record generation, including complete
zero padding, current key authentication, the plaintext and ciphertext
limits, and exactly one sequence increment per protected record. Directional
application and key boundary permission is supplied by the handshake relation.
Error results are fatal alerts and must be passed to abort, not retried under
an exhausted key. Buffer availability is a caller scheduling prerequisite. -/
noncomputable def sendRecord (crypto : Crypto) (s : RecordState)
    (kind : UInt8) (body padding : Bytes) : Except Alert (Record × RecordState) := by
  classical
  exact
    if s.closed || s.failed then .error .unexpectedMessage
    else match ContentError s kind body with
    | some error => .error error
    | none => match s.key with
      | none =>
        if kind = 23 then .error .unexpectedMessage
        else if padding ≠ [] then .error .illegalParameter
        else .ok (⟨kind, 0x0303, body⟩, s)
      | some key =>
        if ¬KeyUsable key then .error .internalError
        else if ∃ b ∈ padding, b ≠ 0 then .error .illegalParameter
        else if body.length + 1 + padding.length > 16385 then .error .recordOverflow
        else
          let plain := body ++ [kind] ++ padding
          let header : Record := ⟨23, 0x0303, List.replicate (plain.length + 16) 0⟩
          let cipher := crypto.encrypt (trafficKey crypto key) (nonce crypto key)
            (recordHeader header) plain
          if cipher.length ≠ plain.length + 16 ∨ cipher.length > 16640 then .error .internalError
          else .ok (⟨23, 0x0303, cipher⟩,
            { s with key := some { key with sequence := key.sequence + 1 } })

/-- RFC 8446 section 6: user_canceled is the sole nonfatal nonclosure
description here. Unknown descriptions are fatal, regardless of alert level. -/
def AlertDisposition (description : UInt8) : Event :=
  if description = 0 then .PeerClose
  else if description = 90 then .UserCanceled
  else .Fatal

/-- RFC 8446 sections 4 through 6: an infinite execution includes Idle
events when the environment provides no input or output capacity. -/
structure Run (crypto : Crypto) where
  connection : Nat → Connection
  input : Nat → Input
  output : Nat → List Output
  follows : ∀ n, Step crypto (connection n) (input n) (output n) (connection (n + 1))

/-- RFC 8446 Appendix A.2: remaining nonoptional messages to Connected. -/
def remaining : State → Nat
  | .Start => 7
  | .Negotiated => 6
  | .ServerHello => 5
  | .EncryptedExtensions => 4
  | .Certificate => 3
  | .CertificateVerify => 2
  | .WaitFinished => 1
  | .Connected | .Closed | .Failed => 0

/-- RFC 8446 sections 4 and 6: completed, gracefully closed or aborted. -/
def Resolved (c : Connection) : Prop := remaining c.state = 0

/-- RFC 8446 sections 4 and 5: actions other than network silence and
compatibility noise demand handshake progress or rejection. -/
def Advances (e : Event) : Prop :=
  e ≠ .Idle ∧ e ≠ .ChangeCipherSpec ∧ e ≠ .Close ∧ e ≠ .PeerClose ∧
  e ≠ .UserCanceled

/-- RFC 8446 Appendix A.2, conditional progress: TLS imposes no peer or
network deadline. Assume the peer eventually supplies a message, the caller
schedules outgoing work with buffers and capacity, and closure is scheduled
when cancellation occurs. State this as an action fairness assumption, not
an unconditional promise that an unresponsive peer completes a handshake. -/
def HandshakeFair (crypto : Crypto) (run : Run crypto) : Prop :=
  ∀ n, ¬Resolved (run.connection n) →
    ∃ m, n ≤ m ∧ (Resolved (run.connection m) ∨
      ((run.connection m).readClosed = false ∧ Advances (run.input m).event))

/-- RFC 8446 section 4.6.3: sending application data is the opportunity
that makes a requested KeyUpdate response obligatory. TLS does not require
a silent endpoint to send a response within any finite time. -/
def UpdateProgress (trace : Nat → Connection) (outputs : Nat → List Output) : Prop :=
  ∀ n, (trace n).responsePending = true →
    (∃ m, n ≤ m ∧ (trace m).state = .Failed) ∨
    (∃ m, n ≤ m ∧ ∃ epoch, .Write epoch (handshakeBytes 24 [0]) ∈ outputs m) ∨
    (∀ m, n ≤ m → (trace m).responsePending = true)

/-- RFC 8446 section 4.6.3, conditional response progress: the caller
eventually schedules a write attempt with a buffer and capacity, or closes
or aborts. Without this assumption a silent endpoint may remain silent.
An invalid write attempt may produce an error rather than a response. -/
def UpdateFair (run : Run crypto) : Prop :=
  ∀ n, (run.connection n).responsePending = true →
    ∃ m, n ≤ m ∧ ((run.connection m).state = .Closed ∨
      (run.connection m).state = .Failed ∨
      ((run.input m).direction = .write ∧
        ((run.input m).event = .KeyUpdate ∨ (run.input m).event = .Application)))

/-- RFC 8446 sections 4 through 6: every event has a specified disposition. -/
theorem step_total (crypto : Crypto) (c : Connection) (i : Input) :
    ∃ outputs d, Step crypto c i outputs d :=
  ⟨(step crypto c i).2, (step crypto c i).1, by simp [Step]⟩

/-- RFC 8446 sections 4 through 6: processing cannot choose conflicting
success and failure outcomes for the same input and connection. -/
theorem step_deterministic (a : Step crypto c i os d) (b : Step crypto c i ps e) :
    d = e ∧ os = ps := by
  have h : (d, os) = (e, ps) := a.symm.trans b
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- RFC 8446 sections 6.1 and 6.2: terminal states absorb all later events. -/
theorem terminal_absorbs (h : c.state = .Closed ∨ c.state = .Failed) :
    step crypto c i = (c, []) := by
  simp [step, h]

/-- RFC 8446 sections 6 and 6.2: abort clears every stored secret and key. -/
theorem abort_erases (c : Connection) :
    (abort c).read = none ∧ (abort c).write = none ∧
    (abort c).secret = [] ∧ (abort c).clientHandshake = [] ∧
    (abort c).serverHandshake = [] ∧ (abort c).responsePending = false := by
  simp [abort]

/-- RFC 8446 section 6.1: closing one direction preserves the other. -/
theorem close_is_directional (c : Connection) :
    (closeDirection c .read).writeClosed = c.writeClosed ∧
    (closeDirection c .write).readClosed = c.readClosed := by
  simp only [closeDirection]
  constructor <;> split <;> rfl

/-- RFC 8446 section 6.1: data after peer closure has no effects. -/
theorem closed_input_ignored (h : c.readClosed = true) (incoming : Incoming i = true) :
    step crypto c i = (c, []) := by
  simp [step, h, incoming]

/-- RFC 8446 section 4.1.2: a second ClientHello cannot renegotiate TLS. -/
theorem no_renegotiation (state : c.state = .Connected)
    (openRead : c.readClosed = false) (hello : i.event = .ClientHello) :
    (step crypto c i).1.state = .Failed := by
  simp [step, state, openRead, hello, nextState, abort]

/-- RFC 8446 sections 4.4.4 and 4.6.3: without early data, peer application
data and KeyUpdate before peer Finished cause unexpected_message. -/
theorem premature_peer_data_aborts (active : c.state ≠ .Closed ∧ c.state ≠ .Failed)
    (unfinished : c.state ≠ .Connected) (openRead : c.readClosed = false)
    (event : i.event = .Application ∨ i.event = .KeyUpdate) :
    step crypto c i = (abort c, [.SendAlert .unexpectedMessage, .Failed]) := by
  rcases event with application | update <;> cases state : c.state <;>
    simp_all [step, nextState]

/-- RFC 8446 section 5.1: every accepted key changing handshake message
ends at a record boundary. -/
theorem key_changes_at_boundaries (valid : MessageValid crypto c i)
    (changes : NeedsBoundary i.event) : i.boundary = true :=
  valid.2.2.1 changes

/-- RFC 8446 section 4.4.4: acceptance of peer Finished requires its exact
transcript authenticator, length, direction and handshake protection epoch. -/
theorem peer_finished_authenticated (state : c.state = .WaitFinished)
    (finished : i.event = .Finished) (valid : MessageValid crypto c i) :
    i.direction = .read ∧ i.epoch = .handshake ∧ i.boundary = true ∧
    i.body.length = 32 ∧ i.body = verifyData crypto c.clientHandshake c.transcript := by
  have direction := valid.2.1
  have epoch := valid.2.2.2.1
  have authenticator := valid.2.2.2.2
  have boundary := key_changes_at_boundaries valid
    (by simp [NeedsBoundary, finished])
  simp [DirectionValid, finished, state] at direction
  simp [IncomingEpoch, finished, state] at epoch
  simp only [finished, state, ite_true] at authenticator
  exact ⟨direction, epoch, boundary, authenticator⟩

/-- RFC 8446 sections 4 through 6: valid expected events take their stated
edge, rather than the rejection edge. -/
theorem valid_step (active : c.state ≠ .Closed ∧ c.state ≠ .Failed)
    (notIgnored : (c.readClosed && Incoming i) = false)
    (notFatal : i.event ≠ .Fatal) (notInvalid : i.event ≠ .Invalid)
    (edge : nextState c.state i.event = some s) (valid : MessageValid crypto c i) :
    step crypto c i = accepted crypto c i s := by
  have framing : ¬((NeedsBoundary i.event ∧ i.boundary ≠ true) ∨ ¬IncomingEpoch c i) := by
    intro h
    cases h with
    | inl h => exact h.2 (key_changes_at_boundaries valid h.1)
    | inr h => exact h valid.2.2.2.1
  simp only [step, active.1, active.2, or_self, notIgnored, Bool.false_eq_true,
    notFatal, notInvalid, edge, framing, valid, ↓reduceIte]

/-- RFC 8446 sections 4 through 6: every nonignored successful event has
passed the message specific rules. This connects validation to the relation. -/
theorem successful_event_valid (active : c.state ≠ .Closed ∧ c.state ≠ .Failed)
    (openRead : c.readClosed = false) (success : (step crypto c i).1.state ≠ .Failed) :
    MessageValid crypto c i := by
  unfold step at success
  simp only [active.1, active.2, or_self, openRead, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte] at success
  split at success
  · exact False.elim (success rfl)
  · split at success
    · exact False.elim (success rfl)
    · split at success
      · exact False.elim (success rfl)
      · split at success
        · exact False.elim (success rfl)
        · split at success
          · assumption
          · exact False.elim (success rfl)

/-- RFC 8446 section 4.4.4: a successful peer Finished event in the
transition relation authenticates the actual accumulated transcript. -/
theorem successful_finished_authenticated (state : c.state = .WaitFinished)
    (openRead : c.readClosed = false) (finished : i.event = .Finished)
    (success : (step crypto c i).1.state ≠ .Failed) :
    i.body = verifyData crypto c.clientHandshake c.transcript := by
  have active : c.state ≠ .Closed ∧ c.state ≠ .Failed := by simp [state]
  exact (peer_finished_authenticated state finished
    (successful_event_valid active openRead success)).2.2.2.2

/-- RFC 8446 section 5.1: key changing messages end at actual record
boundaries, not merely at a caller supplied message boundary. -/
theorem reassembled_key_boundary (assembly : Reassembly epoch records messages)
    (split : messages = before ++ i :: after) (valid : MessageValid crypto c i)
    (changes : NeedsBoundary i.event) :
    RecordBoundary records ((before.flatMap inputBytes).length + (inputBytes i).length) :=
  (assembly.2.2.2 before i after split).mp (key_changes_at_boundaries valid changes)

/-- RFC 8446 sections 4.6.3 and 7.2: reading KeyUpdate advances only the
read secret and latches a requested response. -/
theorem received_update_is_directional (event : i.event = .KeyUpdate)
    (direction : i.direction = .read) (request : i.request = 1) :
    (accepted crypto c i .Connected).1.write = c.write ∧
    (accepted crypto c i .Connected).1.read = c.read.map (updatedTraffic crypto) ∧
    (accepted crypto c i .Connected).1.responsePending = true := by
  simp [accepted, event, direction, request, appendTranscript, messageKind]

/-- RFC 8446 section 4.6.3: a pending response blocks application writes. -/
theorem pending_response_blocks_application (pending : c.responsePending = true) :
    ¬CanSendApplication c := by
  simp [CanSendApplication, pending]

/-- RFC 8446 section 4.6.3: outgoing response data requests no further
response, even when a local request crosses the peer request. -/
theorem response_does_not_request (event : i.event = .KeyUpdate)
    (direction : i.direction = .write) (pending : c.responsePending = true)
    (valid : MessageValid crypto c i) : i.body = [0] := by
  have payload := valid.2.2.2.2
  simp only [event, direction, pending, reduceCtorEq, ite_false, true_implies] at payload
  obtain ⟨_, body, _, response, _⟩ := payload
  simpa [response] using body

/-- RFC 8446 section 4.6.3: a response is protected with the old write key
and only then installs the next generation, leaving the read key unchanged. -/
theorem update_write_order (event : i.event = .KeyUpdate)
    (direction : i.direction = .write) (write : c.write = some key) :
    (accepted crypto c i .Connected).2 =
      [.Write key.epoch (handshakeBytes 24 i.body), .Install .write (updatedTraffic crypto key)] ∧
    (accepted crypto c i .Connected).1.read = c.read ∧
    (accepted crypto c i .Connected).1.write = some (updatedTraffic crypto key) := by
  simp [accepted, event, direction, write, appendTranscript, messageKind]

/-- RFC 8446 section 4.6.3: only a transmitted response can clear a
pending response on a successful transition. -/
theorem accepted_pending (pending : c.responsePending = true)
    (valid : MessageValid crypto c i) :
    (accepted crypto c i s).1.responsePending = true ∨
    ∃ epoch, .Write epoch (handshakeBytes 24 [0]) ∈ (accepted crypto c i s).2 := by
  by_cases update : i.event = .KeyUpdate
  · cases direction : i.direction with
    | read =>
      left
      simp [accepted, update, direction, pending]
    | write =>
      have body := response_does_not_request update direction pending valid
      have payload := valid.2.2.2.2
      simp only [update, direction, reduceCtorEq, ite_false] at payload
      obtain ⟨_, _, _, _, key, _, write, _⟩ := payload
      right
      exact ⟨key.epoch, by simp [accepted, update, direction, write, body]⟩
  · left
    cases event : i.event <;>
      simp_all [accepted, appendTranscript, messageKind, closeDirection]
    all_goals split <;> rfl

/-- RFC 8446 sections 4.6.3 and 6: each step preserves the response
obligation, transmits the response, or aborts. -/
theorem step_pending (pending : c.responsePending = true) :
    (step crypto c i).1.responsePending = true ∨
    (step crypto c i).1.state = .Failed ∨
    ∃ epoch, .Write epoch (handshakeBytes 24 [0]) ∈ (step crypto c i).2 := by
  unfold step
  split
  · exact Or.inl pending
  · split
    · exact Or.inl pending
    · split
      · exact Or.inr (Or.inl rfl)
      · split
        · exact Or.inr (Or.inl rfl)
        · split
          · exact Or.inr (Or.inl rfl)
          · split
            · exact Or.inr (Or.inl rfl)
            · split
              · rename_i valid
                rcases accepted_pending pending valid with remains | response
                · exact Or.inl remains
                · exact Or.inr (Or.inr response)
              · exact Or.inr (Or.inl rfl)

/-- RFC 8446 section 4.6.3: attempting an application write with a pending
response cannot succeed; attempting KeyUpdate clears it or fails. -/
theorem write_attempt_releases (active : c.state ≠ .Closed ∧ c.state ≠ .Failed)
    (pending : c.responsePending = true) (direction : i.direction = .write)
    (attempt : i.event = .KeyUpdate ∨ i.event = .Application) :
    (step crypto c i).1.responsePending = false := by
  rcases attempt with update | application
  · cases state : c.state <;>
      simp_all [step, nextState, Incoming, accepted, abort, appendTranscript, messageKind]
    all_goals repeat' split
    all_goals rfl
  · cases state : c.state <;>
      simp_all [step, nextState, Incoming, MessageValid, abort]
    all_goals split <;> rfl

/-- RFC 8446 section 4.6.3: over arbitrary runs a request is answered,
the connection fails, or the obligation persists and blocks application
writes. No network or scheduling fairness is assumed for this alternative. -/
theorem update_progress (run : Run crypto) : UpdateProgress run.connection run.output := by
  classical
  intro n pending
  by_cases failed : ∃ m, n ≤ m ∧ (run.connection m).state = .Failed
  · exact Or.inl failed
  by_cases response : ∃ m, n ≤ m ∧
      ∃ epoch, .Write epoch (handshakeBytes 24 [0]) ∈ run.output m
  · exact Or.inr (Or.inl response)
  right; right
  intro m order
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le order
  clear order
  induction k with
  | zero => simpa using pending
  | succ k ih =>
    have outcome := step_pending (crypto := crypto) (i := run.input (n + k)) ih
    have follows := run.follows (n + k)
    change step crypto (run.connection (n + k)) (run.input (n + k)) = _ at follows
    rw [follows] at outcome
    rcases outcome with remains | failure | reply
    · exact remains
    · exact False.elim (failed ⟨n + k + 1, by omega, failure⟩)
    · exact False.elim (response ⟨n + k, by omega, reply⟩)

/-- RFC 8446 section 4.6.3: under explicit output scheduling fairness,
a pending request eventually gets a response, closure or an error. -/
theorem fair_update_progress (run : Run crypto) (fair : UpdateFair run)
    (pending : (run.connection n).responsePending = true) :
    ∃ m, n ≤ m ∧ ((run.connection m).state = .Closed ∨
      (run.connection m).state = .Failed ∨
      ∃ epoch, .Write epoch (handshakeBytes 24 [0]) ∈ run.output m) := by
  rcases update_progress run n pending with failure | response | remains
  · obtain ⟨m, order, failed⟩ := failure
    exact ⟨m, order, Or.inr (Or.inl failed)⟩
  · obtain ⟨m, order, reply⟩ := response
    exact ⟨m, order, Or.inr (Or.inr reply)⟩
  · obtain ⟨m, order, closed | failed | ⟨direction, attempt⟩⟩ := fair n pending
    · exact ⟨m, order, Or.inl closed⟩
    · exact ⟨m, order, Or.inr (Or.inl failed)⟩
    · by_cases closed : (run.connection m).state = .Closed
      · exact ⟨m, order, Or.inl closed⟩
      by_cases failed : (run.connection m).state = .Failed
      · exact ⟨m, order, Or.inr (Or.inl failed)⟩
      have released := write_attempt_releases (crypto := crypto)
        ⟨closed, failed⟩ (remains m order) direction attempt
      have follows := run.follows m
      change step crypto (run.connection m) (run.input m) = _ at follows
      rw [follows] at released
      have stillPending := remains (m + 1) (by omega)
      exact False.elim (Bool.noConfusion (released.symm.trans stillPending))

/-- RFC 8446 sections 5.3 and 7.2: a key update advances its generation,
resets its sequence and derives its new secret from the old one. -/
theorem update_resets_sequence (epoch : key.epoch = .application n) :
    (updatedTraffic crypto key).epoch = .application (n + 1) ∧
    (updatedTraffic crypto key).sequence = 0 ∧
    (updatedTraffic crypto key).secret = nextSecret crypto key.secret := by
  simp [updatedTraffic, epoch, traffic]

/-- RFC 8446 section 5.3: the exhaustion sentinel stays in range and a
record sequence is strictly increased, never wrapped to zero. -/
theorem sequence_does_not_wrap (key : Traffic) (usable : KeyUsable key) :
    key.sequence < key.sequence + 1 ∧ key.sequence + 1 ≤ 2 ^ 64 ∧
    key.sequence + 1 ≤ 2 ^ 24 := by
  obtain ⟨width, budget⟩ := usable
  omega

/-- RFC 8446 section 5: a valid compatibility CCS does not consume a
sequence number, alter keys or deliver bytes. -/
theorem ccs_is_inert (openRead : s.closed = false) (healthy : s.failed = false)
    (window : CcsWindow s.phase) (kind : r.kind = 20) (body : r.fragment = [1]) :
    receiveRecord crypto s r = .discarded s := by
  simp [receiveRecord, openRead, healthy, kind, body, window]

/-- RFC 8446 sections 5 and 6.1: records after closure are ignored. -/
theorem record_after_close_ignored (closed : s.closed = true) :
    receiveRecord crypto s r = .discarded s := by
  simp [receiveRecord, closed]

/-- RFC 8446 sections 5.3 and 5.5: an exhausted write key cannot protect
another record. The caller must rekey before this attempt or abort. -/
theorem exhausted_write_rejected (openWrite : s.closed = false) (healthy : s.failed = false)
    (present : s.key = some key) (content : ContentError s kind body = none)
    (exhausted : ¬KeyUsable key) :
    sendRecord crypto s kind body padding = .error .internalError := by
  simp [sendRecord, openWrite, healthy, present, content, exhausted]

/-- RFC 8446 sections 5.2 and 6.2: a deprotection failure returns no content
and discards its key. Header and nonce are part of the primitive call. -/
theorem bad_mac_aborts (openRead : s.closed = false) (healthy : s.failed = false)
    (keyPresent : s.key = some key) (kind : r.kind = 23)
    (length : r.fragment.length ≤ 16640) (usable : KeyUsable key)
    (badMac : crypto.openRecord (trafficKey crypto key) (nonce crypto key)
      (recordHeader r) r.fragment = none) :
    receiveRecord crypto s r =
      .error .badRecordMac { s with key := none, failed := true, closed := true } := by
  simp [receiveRecord, openRead, healthy, keyPresent, kind, Nat.not_lt_of_ge length,
    usable, badMac, recordFailure]

/-- RFC 8446 sections 5.1 and 5.4: plaintext delivery enforces the record
limit, handshake nonemptiness and single alert framing. -/
theorem delivered_content_rules (h : deliverRecord s kind body = .content k bytes t) :
    body.length ≤ 16384 ∧
    (kind = 22 → body ≠ []) ∧ (kind = 21 → body.length = 2) ∧
    (s.partialHandshake = true → kind = 22) := by
  unfold deliverRecord at h
  split at h
  · simp [recordFailure] at h
  · rename_i valid
    unfold ContentError at valid
    repeat' first | split at valid | simp_all

/-- RFC 8446 sections 5.1 and 5.4: successful content validation preserves
the record state supplied by authentication and sequence accounting. -/
theorem delivered_state (h : deliverRecord s kind body = .content k bytes t) : t = s := by
  unfold deliverRecord at h
  split at h
  · simp [recordFailure] at h
  · cases h
    rfl

/-- RFC 8446 section 5.3: every successfully decrypted and delivered
record increments exactly the read sequence under its current key. -/
theorem protected_record_sequence (present : s.key = some key)
    (content : receiveRecord crypto s r = .content kind body t) :
    t.key = some { key with sequence := key.sequence + 1 } := by
  unfold receiveRecord at content
  split at content
  · cases content
  · split at content
    · split at content <;> simp_all [recordFailure]
    · simp only [present] at content
      split at content
      · cases content
      · split at content
        · cases content
        · split at content
          · cases content
          · split at content
            · cases content
            · split at content
              · cases content
              · split at content
                · cases content
                · have same := delivered_state content
                  exact congrArg RecordState.key same

/-- RFC 8446 section 5.4: stripping padding never invents bytes or reads
beyond authenticated plaintext, and always finds a nonzero content type. -/
theorem padding_scan_bounded (h : scanPadding reversed = some (kind, body)) :
    body.length + 1 ≤ reversed.length ∧ kind ≠ 0 := by
  induction reversed with
  | nil => simp [scanPadding] at h
  | cons b bs ih =>
    unfold scanPadding at h
    split at h
    · have previous := ih h
      simp only [List.length_cons]
      exact ⟨by omega, previous.2⟩
    · cases h
      simp_all

/-- RFC 8446 sections 5.1 and 5.4: all zero authenticated plaintext cannot
be interpreted as an application or handshake record. -/
theorem padding_without_type_rejected (n : Nat) :
    scanPadding (List.replicate n 0) = none := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ, scanPadding] using ih

/-- RFC 8446 section 6.1: directional closure cannot restart a handshake. -/
theorem close_remaining (c : Connection) (direction : Direction) :
    remaining (closeDirection c direction).state ≤ remaining c.state := by
  cases direction <;> cases readClosed : c.readClosed <;> cases writeClosed : c.writeClosed <;>
    simp [closeDirection, readClosed, writeClosed, remaining]

/-- RFC 8446 Appendix A.2: ordinary message effects enter the stated phase. -/
theorem accepted_phase (notClose : i.event ≠ .Close) (notPeerClose : i.event ≠ .PeerClose) :
    (accepted crypto c i s).1.state = s := by
  cases event : i.event <;>
    simp_all [accepted, appendTranscript, messageKind]
  all_goals split <;> rfl

/-- RFC 8446 Appendix A.2: every ordinary edge reduces or preserves the
number of handshake messages remaining. Closure may resolve it early. -/
theorem accepted_remaining (edge : nextState c.state i.event = some s) :
    remaining (accepted crypto c i s).1.state ≤ remaining c.state := by
  by_cases close : i.event = .Close
  · simpa [accepted, close] using close_remaining c .write
  by_cases peerClose : i.event = .PeerClose
  · simpa [accepted, peerClose] using close_remaining c .read
  rw [accepted_phase close peerClose]
  cases state : c.state <;> cases event : i.event <;>
    simp only [state, event, nextState] at edge <;> cases edge <;> decide

/-- RFC 8446 Appendix A.2: ordinary handshake actions strictly reduce the
remaining flight, or reject the message and abort. -/
theorem accepted_strict (edge : nextState c.state i.event = some s)
    (positive : 0 < remaining c.state) (advance : Advances i.event) :
    remaining (accepted crypto c i s).1.state < remaining c.state := by
  rw [accepted_phase advance.2.2.1 advance.2.2.2.1]
  cases state : c.state <;> cases event : i.event <;>
    simp only [state, event, nextState] at edge <;> cases edge <;>
    simp_all [Advances, remaining]

/-- RFC 8446 Appendix A.2 and section 6: all event dispositions are
monotone in handshake progress, including errors and cancellation. -/
theorem step_remaining :
    remaining (step crypto c i).1.state ≤ remaining c.state := by
  unfold step
  split
  · exact Nat.le_refl _
  · split
    · exact Nat.le_refl _
    · split
      · simp [abort, remaining]
      · split
        · simp [abort, remaining]
        · split
          · simp [abort, remaining]
          · rename_i s edge
            split
            · simp [abort, remaining]
            · split
              · exact accepted_remaining edge
              · simp [abort, remaining]

/-- RFC 8446 Appendix A.2 and section 6: under an open read direction an
ordinary action makes strict progress whenever the handshake is unfinished. -/
theorem step_strict (positive : 0 < remaining c.state)
    (openRead : c.readClosed = false) (advance : Advances i.event) :
    remaining (step crypto c i).1.state < remaining c.state := by
  have notClosed : c.state ≠ .Closed := by intro h; simp [h, remaining] at positive
  have notFailed : c.state ≠ .Failed := by intro h; simp [h, remaining] at positive
  unfold step
  simp only [notClosed, notFailed, or_self, openRead, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]
  split
  · simpa [abort, remaining] using positive
  · split
    · simpa [abort, remaining] using positive
    · split
      · simpa [abort, remaining] using positive
      · rename_i s edge
        split
        · simpa [abort, remaining] using positive
        · split
          · exact accepted_strict edge positive advance
          · simpa [abort, remaining] using positive

/-- RFC 8446 Appendix A.2: the progress rank cannot increase along a run. -/
theorem run_remaining (run : Run crypto) (a b : Nat) (order : a ≤ b) :
    remaining (run.connection b).state ≤ remaining (run.connection a).state := by
  have single (n : Nat) : remaining (run.connection (n + 1)).state ≤
      remaining (run.connection n).state := by
    have h := step_remaining (crypto := crypto) (c := run.connection n) (i := run.input n)
    have follows := run.follows n
    change step crypto (run.connection n) (run.input n) = _ at follows
    simpa only [follows] using h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le order
  clear order
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.le_trans (single (a + k)) ih

/-- RFC 8446 Appendix A.2: with the explicit peer and scheduling fairness
assumption, the handshake eventually completes, closes or reports an error.
The theorem makes no such claim for a silent or stalled peer. -/
theorem handshake_progress (run : Run crypto) (fair : HandshakeFair crypto run) (n : Nat) :
    ∃ m, n ≤ m ∧ Resolved (run.connection m) := by
  have progress : ∀ r n, remaining (run.connection n).state = r →
      ∃ m, n ≤ m ∧ Resolved (run.connection m) := by
    intro r
    induction r using Nat.strongRecOn with
    | ind r ih =>
      intro n rank
      by_cases resolved : Resolved (run.connection n)
      · exact ⟨n, Nat.le_refl _, resolved⟩
      · obtain ⟨m, order, scheduled⟩ := fair n resolved
        rcases scheduled with done | ⟨readOpen, action⟩
        · exact ⟨m, order, done⟩
        by_cases atM : Resolved (run.connection m)
        · exact ⟨m, order, atM⟩
        · have positive : 0 < remaining (run.connection m).state := by
            unfold Resolved at atM
            omega
          have strict := step_strict (crypto := crypto) positive readOpen action
          have follows := run.follows m
          change step crypto (run.connection m) (run.input m) = _ at follows
          rw [follows] at strict
          change remaining (run.connection (m + 1)).state <
            remaining (run.connection m).state at strict
          have smaller : remaining (run.connection (m + 1)).state < r := by
            have monotone := run_remaining run n m order
            omega
          obtain ⟨k, later, done⟩ := ih _ smaller (m + 1) rfl
          exact ⟨k, Nat.le_trans order (Nat.le_trans (Nat.le_succ m) later), done⟩
  exact progress _ n rfl

#print axioms step_total
#print axioms step_deterministic
#print axioms terminal_absorbs
#print axioms abort_erases
#print axioms close_is_directional
#print axioms closed_input_ignored
#print axioms no_renegotiation
#print axioms premature_peer_data_aborts
#print axioms key_changes_at_boundaries
#print axioms peer_finished_authenticated
#print axioms valid_step
#print axioms successful_event_valid
#print axioms successful_finished_authenticated
#print axioms reassembled_key_boundary
#print axioms received_update_is_directional
#print axioms pending_response_blocks_application
#print axioms response_does_not_request
#print axioms update_write_order
#print axioms accepted_pending
#print axioms step_pending
#print axioms write_attempt_releases
#print axioms update_progress
#print axioms fair_update_progress
#print axioms update_resets_sequence
#print axioms sequence_does_not_wrap
#print axioms ccs_is_inert
#print axioms record_after_close_ignored
#print axioms exhausted_write_rejected
#print axioms bad_mac_aborts
#print axioms delivered_content_rules
#print axioms delivered_state
#print axioms protected_record_sequence
#print axioms padding_scan_bounded
#print axioms padding_without_type_rejected
#print axioms close_remaining
#print axioms accepted_phase
#print axioms accepted_remaining
#print axioms accepted_strict
#print axioms step_remaining
#print axioms step_strict
#print axioms run_remaining
#print axioms handshake_progress

end Rfc8446
