import Std

/-
RFC 8446 specification of a certificate authenticated TLS 1.3 server: what a
correct server implementation must do on the paths a stock TLS 1.3 client
exercises. Appendix A.2's parameter selection is atomic with ClientHello
acceptance. The server flight is expanded into one state per outgoing
message; WAIT_FLIGHT2 without client authentication is WaitFinished.

Handshake events below are complete decoded messages, after record protection
and reassembly. Record events below are individual wire records. Their caller
must connect the two interfaces in order, without dropping or inventing bytes.
TLS has no byte acknowledgments, retransmission windows or reset exchange.
RFC 8446 section 6.1 assumes reliable ordered transport and delivery of pending
writes before transport closure; those are environmental obligations.

Server choices the RFC leaves open are inputs (`Choices` and the selection
fields of `Input`), so the set of permitted behaviors is every output
reachable for some choice: sending or omitting an alert on a fatal error
(section 6.2), checking the client's key share rules and the encoding of
shares it does not select or not (section 4.2.8, "Servers MAY check"; section
4.2.8.2 requires validating only the peer's public value in use),
aborting or not when early_data comes without pre_shared_key (section 4.2.10
lets the server ignore early_data), checking or not that server names have
distinct types (RFC 6066 section 3 binds the client), handshake_failure or
insufficient_security when parameters do not overlap (section 4.1.1),
aborting or continuing with a fallback chain when no certificate chain fits
the client's algorithms (sections 4.1.1 and 4.4.2.2), aborting with
unrecognized_name or continuing for a name the server does not recognize
(RFC 6066 section 3), which mutually supported group to select, with a
HelloRetryRequest exactly when the client sent no share for it (sections
4.1.1 and 4.2.8), which configured certificate chain and CertificateVerify
algorithm to use within the rules of sections 4.4.2.2 and 4.4.3, the
compatibility change_cipher_spec when the client's session ID is empty
(Appendix D.4), which mutually supported application protocol to select or
none (RFC 7301 sections 3.1 and 3.2), terminating or continuing to skip when
rejected early data exceeds the budget (section 4.6.1, "SHOULD terminate"),
and application data or KeyUpdate after the server Finished and before the
client Finished (sections 2 and 4.6.3). The write side key budget is a
parameter (section 5.5 is a SHOULD), and so is the skipped early data budget
(section 4.2.10, "the configured max_early_data_size").

The implemented profile is the section 9.1 and 9.2 mandatory set for a
server: cipher suite TLS_AES_128_GCM_SHA256; key exchange with secp256r1
(MUST) and X25519 (SHOULD); CertificateVerify with ecdsa_secp256r1_sha256 and
rsa_pss_rsae_sha256; certificate chains signed with any algorithm, including
rsa_pkcs1_sha256, chosen by the rules of section 4.4.2.2 against
signature_algorithms_cert or signature_algorithms; and the extensions
supported_versions, signature_algorithms, signature_algorithms_cert,
supported_groups, key_share, server_name (RFC 6066 section 3) and
application_layer_protocol_negotiation (RFC 7301, which carries the "h2"
selection of RFC 9113 section 3.2). The server's
certificate chains for a ClientHello come from a configured policy over the
requested host name, which is how server_name guides certificate selection
(section 4.4.2.2).

Cryptographic primitives are abstract and universally quantified: SHA-256,
HMAC-SHA256 (RFC 2104), X25519 (RFC 7748), P-256 ECDH and point validation
(sections 4.2.8.2 and 7.4.2), the signature algorithms, X.509v3 certificate
syntax and key compatibility (RFC 5280), and AES-128-GCM (RFC 5116). HKDF
(RFC 5869) and HKDF-Expand-Label are defined here over HMAC, as section 7.1
requires.

Left out, with reasons:
- Client mode. The engine is a server.
- Selecting a PSK, resumption, NewSessionTicket and 0-RTT acceptance. Section
  4.1.1 makes selecting an offered PSK optional, section 4.6.1 makes tickets
  optional, and section 4.2.10 permits ignoring early_data, which this server
  does by the first of its three permitted behaviors (the skip rule below).
  Offered PSKs are still checked for syntax and placement (section 4.2.11).
- Client authentication and post-handshake authentication. CertificateRequest
  is sent only if the server chooses to (sections 4.3.2, 4.6.2); this server
  never requests it, so a client Certificate is an unexpected message.
- The HelloRetryRequest cookie. Section 9.2 lists it as mandatory to
  implement, but a server sends it only when it chooses to (section 4.2.2,
  "MAY"), for stateless retry. This server keeps its state and never sends a
  cookie, so the client never echoes one.
- Sending user_canceled. Section 6.1 makes cancellation the sender's choice;
  the server ends a connection by sending close_notify, which section 6.1
  permits at any time.
- Change_cipher_spec records other than the one directly after the
  HelloRetryRequest or the ServerHello. Appendix D.4 lets either side send
  change_cipher_spec "at any time during the handshake"; this server sends it
  only in those two places, so after a HelloRetryRequest it may send one after
  each of the two messages, and must send the first when the client's session
  ID is not empty. It is an unprotected record holding the single byte 0x01
  (section 5), sent through sendRecord without the handshake write key and
  without a sequence number.
- Exporters (section 7.5). They have no wire behavior.
- The SHOULD-level cipher suites TLS_AES_256_GCM_SHA384 and
  TLS_CHACHA20_POLY1305_SHA256 (section 9.1), and groups and CertificateVerify
  algorithms beyond the profile above. A client that offers none of the
  profile's suites or groups gets the no-overlap alert of section 4.1.1.
- The certificate_authorities extension. Section 4.4.2.2 uses it only to
  guide selection, and the selection policy is a server input.
- QUIC (RFC 9001). This engine runs TLS over a byte stream; QUIC carries
  TLS handshake messages in its own frames and is a separate engine.
- Extensions other than those listed above, such as record_size_limit
  (RFC 8449). A server that does not implement an extension ignores it
  (section 4.1.2) and sends no response to it (section 4.2), so the 16384
  octet limit of section 5.1 stays in force.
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
states expanded and closure and fatal failure made explicit. Retry means a
HelloRetryRequest is due; WaitRetryHello waits for the second ClientHello. -/
inductive State where
  | Start | Retry | WaitRetryHello | Negotiated | ServerHello | EncryptedExtensions
  | Certificate | CertificateVerify | WaitFinished | Connected | Closed | Failed
  deriving DecidableEq, Repr

/-- RFC 8446 sections 4, 4.6.3, 5 and 6: semantic events at the handshake
interface. Unexpected is any other handshake message type, known or not
(for example EndOfEarlyData, a client Certificate or NewSessionTicket).
Invalid is a message that cannot be parsed. Close and InternalFailure are
local requests; Idle is the absence of an event. -/
inductive Event where
  | ClientHello | HelloRetryRequest | ServerHello | EncryptedExtensions | Certificate
  | CertificateVerify | Finished | KeyUpdate | Application
  | ChangeCipherSpec | Close | PeerClose | UserCanceled | Fatal | Invalid | Unexpected
  | InternalFailure | Idle
  deriving DecidableEq, Repr

/-- RFC 8446 sections 6 and 6.2, and RFC 7301 section 3.2
(no_application_protocol): alerts this server sends. -/
inductive Alert where
  | unexpectedMessage | badRecordMac | recordOverflow | handshakeFailure
  | illegalParameter | decodeError | decryptError | protocolVersion
  | insufficientSecurity | internalError | missingExtension | unrecognizedName
  | noApplicationProtocol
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

/-- RFC 8446 sections 4.1.2 and 4.2: extension vector syntax and uniqueness
("There MUST NOT be more than one extension of the same type"). -/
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
contents supplied as witnesses by ClientHelloRules, not unchecked flags.
A ClientHello without an extensions field has the empty list here. -/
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

/-- RFC 8446 section 4.2: extension membership with exact contents. -/
def Offers (h : ClientHello) (kind : Nat) (data : Bytes) : Prop :=
  ⟨kind, data⟩ ∈ h.extensions

/-- RFC 8446 section 4.2: an extension of this type is present. -/
def HasExtension (h : ClientHello) (kind : Nat) : Prop :=
  ∃ e ∈ h.extensions, e.kind = kind

/-- RFC 8446 sections 3 and 4.1.2: ClientHello syntax common to every TLS
version, separately from the TLS 1.3 negotiation rules. -/
def HelloSyntax (h : ClientHello) : Prop :=
  h.legacyVersion ≤ 65535 ∧ h.random.length = 32 ∧ h.session.length ≤ 32 ∧
  1 ≤ h.suites.length ∧ h.suites.length ≤ 32767 ∧
  (∀ suite ∈ h.suites, suite ≤ 65535) ∧
  1 ≤ h.compression.length ∧ h.compression.length ≤ 255 ∧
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

/-- RFC 8446 section 4.2.9: PskKeyExchangeModes ke_modes<1..255>. -/
def ModesSyntax (data : Bytes) : Prop :=
  ∃ modes : Bytes, data = vector 1 modes ∧ 1 ≤ modes.length ∧ modes.length ≤ 255

/-- RFC 8446 sections 4.2.7 and 9.1: the named groups this server
implements, secp256r1 (0x0017, "MUST support") and x25519 (0x001D, "SHOULD
support"). -/
def serverGroups : List Nat := [23, 29]

/-- RFC 8446 section 4.2.8.2: the key_exchange encoding of the implemented
groups. A secp256r1 value is an UncompressedPointRepresentation: legacy_form
4 followed by 32 octet X and Y. An X25519 value is 32 octets. Values of other
groups are opaque to this server. -/
def ShareForm (group : Nat) (exchange : Bytes) : Prop :=
  (group = 29 → exchange.length = 32) ∧
  (group = 23 → exchange.length = 65 ∧ exchange.head? = some 4)

/-- RFC 8446 section 4.2.8: a share for one named group. -/
def HasShareFor (group : Nat) (shares : List Share) : Prop :=
  ∃ s ∈ shares, s.group = group

/-- RFC 6066 section 3 (RFC 8446 sections 4.2 and 9.2): one ServerName. Every
name type, known or future, carries a sixteen bit length prefixed body. -/
def nameBytes (name : UInt8 × Bytes) : Bytes := name.1 :: vector 2 name.2

/-- RFC 6066 section 3: ServerNameList server_name_list<1..2^16-1> of
ServerName entries whose names are opaque<1..2^16-1>. -/
def ServerNameList (names : List (UInt8 × Bytes)) (data : Bytes) : Prop :=
  1 ≤ names.length ∧ (names.flatMap nameBytes).length ≤ 65535 ∧
  (∀ name ∈ names, 1 ≤ name.2.length ∧ name.2.length ≤ 65535) ∧
  data = vector 2 (names.flatMap nameBytes)

/-- RFC 6066 section 3: the host_name (name_type 0) entry, if any. -/
def hostName (names : List (UInt8 × Bytes)) : Option Bytes :=
  (names.find? fun name => name.1 == 0).map Prod.snd

/-- RFC 7301 section 3.1: ProtocolNameList protocol_name_list<2..2^16-1> of
ProtocolName opaque<1..2^8-1> ("Empty strings MUST NOT be included"). The
server's response has the same structure with exactly one name. -/
def ProtocolNameList (protocols : List Bytes) (data : Bytes) : Prop :=
  1 ≤ protocols.length ∧ (∀ p ∈ protocols, 1 ≤ p.length ∧ p.length ≤ 255) ∧
  (protocols.flatMap (vector 1)).length ≤ 65535 ∧
  data = vector 2 (protocols.flatMap (vector 1))

/-- RFC 8446 section 4.2.3: SignatureSchemeList
supported_signature_algorithms<2..2^16-2>. -/
def SchemeList (schemes : List Nat) (data : Bytes) : Prop :=
  1 ≤ schemes.length ∧ schemes.length ≤ 32767 ∧ (∀ id ∈ schemes, id ≤ 65535) ∧
  data = vector 2 (identifiers schemes)

/-- RFC 8446 sections 4.1.1, 4.1.4, 4.2.8, 4.2.10, 6.2 and Appendix D.4, and
RFC 6066 section 3: choices the RFC leaves to the server. `alert` false
aborts without an alert (section 6.2: the alert is a SHOULD, and when sent it
MUST be the named one). `checkShares` enables the optional key share checks
(section 4.2.8, "Servers MAY check"), including the encoding of shares the
server does not select; section 4.2.8.2 requires validating only the peer's
public value used in the exchange, which SecretValid always does. `checkEarly` aborts with
missing_extension when early_data comes without pre_shared_key; otherwise the
extension is ignored (section 4.2.10, first behavior). `checkNames` aborts
with illegal_parameter when the ServerNameList repeats a name type (a client
MUST NOT, RFC 6066 section 3). `insufficientSecurity` selects that alert
instead of handshake_failure when parameters do not overlap. `fallback`
continues with a chain of the server's choice when no chain fits the client's
algorithms (section 4.4.2.2, "SHOULD continue"); otherwise the server aborts
for lack of overlap (section 4.1.1). `rejectName` aborts with
unrecognized_name for a requested host name the server does not recognize
(RFC 6066 section 3, "SHOULD take one of two actions"; `Unrecognized` below
says which names those are). `ackName` sends the
empty server_name extension in EncryptedExtensions. `ccs` sends the
compatibility change_cipher_spec after a HelloRetryRequest or ServerHello; it
is required on the first of them when the client's session ID is not empty. -/
structure Choices where
  alert : Bool := true
  checkShares : Bool := false
  checkEarly : Bool := false
  checkNames : Bool := false
  insufficientSecurity : Bool := false
  fallback : Bool := true
  rejectName : Bool := false
  ackName : Bool := false
  ccs : Bool := false
  deriving DecidableEq, Repr

/-- RFC 8446 sections 4.1.2, 4.2, 4.2.1, 4.2.3, 4.2.7, 4.2.8, 4.2.9,
4.2.10, 4.2.11 and 9.2, RFC 6066 section 3 and RFC 7301 section 3.1: the
client's part of a TLS 1.3 ClientHello. Unknown extensions are ignored. legacy_version is not used
for negotiation (section 4.2.1); only 0x0300 and below are refused (Appendix
D.5). The key share list may be empty or lack a share the server can select;
that case is answered with HelloRetryRequest, not rejected. Rules that bind
the client and that the server need not enforce are checked only when the
server chooses to (`Choices`). Whether the offer overlaps the server's own
configuration is `Negotiable`, separately. -/
def ClientHelloRules (choices : Choices) (h : ClientHello)
    (versions groups signatures certSignatures : List Nat)
    (names : List (UInt8 × Bytes)) (shares : List Share) (protocols : List Bytes) : Prop :=
  HelloSyntax h ∧ 0x0300 < h.legacyVersion ∧ h.compression = [0] ∧
  ExtensionsWellFormed h.extensions ∧
  8 ≤ (h.extensions.flatMap extensionBytes).length ∧
  Offers h 43 (vector 1 (identifiers versions)) ∧
  1 ≤ versions.length ∧ versions.length ≤ 127 ∧ 0x0304 ∈ versions ∧
  Offers h 10 (vector 2 (identifiers groups)) ∧
  1 ≤ groups.length ∧ groups.length ≤ 32767 ∧
  (∃ e ∈ h.extensions, e.kind = 13 ∧ SchemeList signatures e.data) ∧
  (∀ id ∈ versions ++ groups, id ≤ 65535) ∧
  (∀ e ∈ h.extensions, e.kind = 50 → SchemeList certSignatures e.data) ∧
  (∀ e ∈ h.extensions, e.kind = 0 → ServerNameList names e.data) ∧
  (choices.checkNames = true → HasExtension h 0 → (names.map Prod.fst).Nodup) ∧
  Offers h 51 (vector 2 (shares.flatMap shareBytes)) ∧
  (shares.flatMap shareBytes).length ≤ 65535 ∧
  (∀ s ∈ shares, s.group ≤ 65535 ∧ 1 ≤ s.exchange.length ∧ s.exchange.length ≤ 65535) ∧
  (choices.checkShares = true →
    (shares.map Share.group).Nodup ∧ (shares.map Share.group).Sublist groups ∧
    ∀ s ∈ shares, ShareForm s.group s.exchange) ∧
  (∀ e ∈ h.extensions, e.kind = 41 →
    PskSyntax e.data ∧ h.extensions.getLast? = some e) ∧
  (HasExtension h 41 → ∃ e ∈ h.extensions, e.kind = 45 ∧ ModesSyntax e.data) ∧
  (∀ e ∈ h.extensions, e.kind = 45 → ModesSyntax e.data) ∧
  (∀ e ∈ h.extensions, e.kind = 42 → e.data = []) ∧
  (choices.checkEarly = true → HasExtension h 42 → HasExtension h 41) ∧
  (∀ e ∈ h.extensions, e.kind = 16 → ProtocolNameList protocols e.data)

/-- RFC 8446 sections 4.1.3 and 4.1.4: the special Random of a
HelloRetryRequest, SHA-256 of "HelloRetryRequest". -/
def retryRandom : Bytes :=
  [0xCF, 0x21, 0xAD, 0x74, 0xE5, 0x9A, 0x61, 0x11, 0xBE, 0x1D, 0x8C, 0x02,
   0x1E, 0x65, 0xB8, 0x91, 0xC2, 0xA2, 0x11, 0x16, 0x7A, 0xBB, 0x8C, 0x5E,
   0x07, 0x9E, 0x09, 0xE2, 0xC8, 0xA8, 0x33, 0x9C]

/-- RFC 8446 sections 4.1.4, 4.2.1 and 4.2.8: HelloRetryRequest has the
ServerHello structure, echoes the session ID, selects the suite and version
it will keep (section 4.1.4), and names the selected group. -/
def helloRetryBody (h : ClientHello) (group : Nat) : Bytes :=
  networkBytes 2 0x0303 ++ retryRandom ++ vector 1 h.session ++
  networkBytes 2 0x1301 ++ [0] ++
  vector 2 ([Extension.mk 43 (networkBytes 2 0x0304),
    Extension.mk 51 (networkBytes 2 group)].flatMap extensionBytes)

/-- RFC 8446 sections 4.1.3, 4.2.1 and 4.2.8: the server echoes the
session ID and selects only the offered suite, version and share group. -/
def serverHelloBody (h : ClientHello) (random : Bytes) (group : Nat) (share : Bytes) :
    Bytes :=
  networkBytes 2 0x0303 ++ random ++ vector 1 h.session ++
  networkBytes 2 0x1301 ++ [0] ++
  vector 2 ([Extension.mk 43 (networkBytes 2 0x0304),
    Extension.mk 51 (shareBytes ⟨group, share⟩)].flatMap extensionBytes)

/-- RFC 8446 sections 4.2 and 4.3.1, RFC 6066 section 3 and RFC 7301
section 3.1: the extensions this server sends in EncryptedExtensions, the
empty server_name acknowledgment and the selected application protocol as a
ProtocolNameList with exactly one name. -/
def encryptedExtensions (ackName : Bool) (protocol : Option Bytes) : List Extension :=
  (if ackName then [⟨0, []⟩] else []) ++
  (match protocol with
    | some p => [⟨16, vector 2 (vector 1 p)⟩]
    | none => [])

/-- RFC 8446 sections 4.2 and 4.3.1: the extension vector is mandatory even
when empty. Section 4.2 fixes the position only of pre_shared_key, so the
extensions may appear in any order. -/
def EncryptedExtensionsBody (ackName : Bool) (protocol : Option Bytes) (body : Bytes) : Prop :=
  ∃ es : List Extension, es.Perm (encryptedExtensions ackName protocol) ∧
    body = vector 2 (es.flatMap extensionBytes)

/-- RFC 8446 section 4.4.2: a server certificate chain, end-entity first,
with an empty request context and no per certificate extensions. -/
def certificateBody (chain : List Bytes) : Bytes :=
  vector 1 [] ++ vector 3 (chain.flatMap fun cert => vector 3 cert ++ vector 2 [])

/-- RFC 8446 sections 4.2.3, 4.2.8.2, 4.4.2.2, 4.4.3, 4.4.4, 5.2, 7.1 and
7.4: cryptographic primitives supplied by the caller, universally quantified
in the specification. `hash` is SHA-256 and `hmac key message` is
HMAC-SHA256 for TLS_AES_128_GCM_SHA256. `signatureValid scheme leaf content
signature` states that `signature` is a signature by the private key behind
the end-entity certificate `leaf` over `content` with algorithm `scheme`.
`exchangeValid group client server shared` states that `shared` is the ECDH
output of `group` (section 7.4.2: the x-coordinate for secp256r1, the raw
X25519 output) for the server's private key behind `server` and the client's
public value `client`. `pointValid` is the secp256r1 public value validation
of section 4.2.8.2. `x509` is X.509v3 certificate syntax (section 4.4.2.2).
`keyCompatible leaf scheme` states that the end-entity public key and its
restrictions, including the digitalSignature key usage bit, allow signing
with `scheme` (sections 4.2.3 and 4.4.2.2). `chainSchemes chain` lists the
signature algorithms of the chain's certificates, leaving out self-signed
certificates and expected trust anchors (section 4.4.2.2). No security law
is assumed. -/
structure Crypto where
  hash : Bytes → Bytes
  hmac : Bytes → Bytes → Bytes
  signatureValid : Nat → Bytes → Bytes → Bytes → Prop
  exchangeValid : Nat → Bytes → Bytes → Bytes → Prop
  pointValid : Bytes → Prop
  x509 : Bytes → Prop
  keyCompatible : Bytes → Nat → Prop
  chainSchemes : List Bytes → List Nat
  encrypt : Bytes → Bytes → Bytes → Bytes → Bytes
  openRecord : Bytes → Bytes → Bytes → Bytes → Option Bytes

/-- RFC 8446 sections 4.4.3 and 9.1: the CertificateVerify algorithms this
server signs with, ecdsa_secp256r1_sha256 and rsa_pss_rsae_sha256. RSA
signatures in CertificateVerify MUST use RSASSA-PSS, and SHA-1 MUST NOT be
used there (section 4.4.3). -/
def serverSchemes : List Nat := [0x0403, 0x0804]

/-- RFC 8446 section 4.2.3: the legacy SHA-1 certificate signature
algorithms rsa_pkcs1_sha1 and ecdsa_sha1. -/
def sha1Schemes : List Nat := [0x0201, 0x0203]

/-- RFC 8446 sections 4.4.2, 4.4.2.2 and 4.4.3: a configured chain, end-entity
first, with which the server can sign CertificateVerify under `scheme`:
nonempty X.509v3 certificates within their 24 bit length, an end-entity key
compatible with `scheme`, and `scheme` one this server signs with. -/
def Authenticates (crypto : Crypto) (chain : List Bytes) (scheme : Nat) : Prop :=
  ∃ leaf rest, chain = leaf :: rest ∧ scheme ∈ serverSchemes ∧
    crypto.keyCompatible leaf scheme ∧
    ∀ cert ∈ chain, crypto.x509 cert ∧ 1 ≤ cert.length ∧ cert.length ≤ 0xffffff

/-- RFC 8446 sections 4.2.3, 4.4.2.2 and 4.4.3: a chain that fits the
client's advertisement. Its end-entity key is compatible with an algorithm
from signature_algorithms, and every certificate that is not self-signed or a
trust anchor is signed by an algorithm from `certSchemes`
(signature_algorithms_cert, or signature_algorithms when that is absent). -/
def Preferred (crypto : Crypto) (signatures certSchemes : List Nat) (chain : List Bytes) :
    Prop :=
  (∃ scheme ∈ signatures, Authenticates crypto chain scheme) ∧
  ∀ a ∈ crypto.chainSchemes chain, a ∈ certSchemes

/-- RFC 8446 section 4.4.2.2: a fallback chain "MUST NOT" use SHA-1 unless
the client's advertisement permits it. -/
def Sha1Permitted (crypto : Crypto) (certSchemes : List Nat) (chain : List Bytes) : Prop :=
  ∀ a ∈ crypto.chainSchemes chain, a ∈ sha1Schemes → a ∈ certSchemes

/-- RFC 8446 sections 4.1.1 and 4.4.2.2: the server can authenticate. With
a chain that fits the client's advertisement it must use one ("MUST be signed
by a signature algorithm advertised by the client if it is able to provide
such a chain"). Without one, the server either aborts for lack of overlap
(section 4.1.1) or, when it chooses `fallback`, continues with a chain of its
choice (section 4.4.2.2, "SHOULD continue"). -/
def CredentialOverlap (crypto : Crypto) (fallback : Bool) (credentials : List (List Bytes))
    (signatures certSchemes : List Nat) : Prop :=
  (∃ chain ∈ credentials, Preferred crypto signatures certSchemes chain) ∨
  (fallback = true ∧ ∃ chain ∈ credentials, Sha1Permitted crypto certSchemes chain ∧
    ∃ scheme, Authenticates crypto chain scheme)

/-- RFC 8446 section 4.4.3: the CertificateVerify algorithm "MUST be one
offered in the client's signature_algorithms extension unless no valid
certificate chain can be produced without unsupported algorithms", and
"MUST be compatible with the key in the sender's end-entity certificate". -/
def SchemeAllowed (crypto : Crypto) (credentials : List (List Bytes))
    (signatures certSchemes : List Nat) (chain : List Bytes) (scheme : Nat) : Prop :=
  Authenticates crypto chain scheme ∧
  (scheme ∈ signatures ∨ ¬∃ ch ∈ credentials, Preferred crypto signatures certSchemes ch)

/-- RFC 8446 section 4.4.2.2: the chain sent is a configured one that can
authenticate with a permitted algorithm, uses SHA-1 only if the client
permits it, and fits the client's advertisement whenever some configured
chain does. -/
def ChainAllowed (crypto : Crypto) (credentials : List (List Bytes))
    (signatures certSchemes : List Nat) (chain : List Bytes) : Prop :=
  chain ∈ credentials ∧
  (∃ scheme, SchemeAllowed crypto credentials signatures certSchemes chain scheme) ∧
  Sha1Permitted crypto certSchemes chain ∧
  ((∃ ch ∈ credentials, Preferred crypto signatures certSchemes ch) →
    Preferred crypto signatures certSchemes chain)

/-- RFC 8446 section 7.1: Hash.length for the SHA-256 suite. -/
def hashLength : Nat := 32

/-- RFC 5869 section 2.2, used by RFC 8446 section 7.1: HKDF-Extract. -/
def hkdfExtract (crypto : Crypto) (salt ikm : Bytes) : Bytes := crypto.hmac salt ikm

/-- RFC 5869 section 2.3: T(n) = HMAC(PRK, T(n - 1) | info | n). -/
def expandBlocks (crypto : Crypto) (prk info : Bytes) : Nat → Bytes → Nat → Bytes
  | 0, _, _ => []
  | n + 1, previous, counter =>
      let block := crypto.hmac prk (previous ++ info ++ [UInt8.ofNat counter])
      block ++ expandBlocks crypto prk info n block (counter + 1)

/-- RFC 5869 section 2.3: HKDF-Expand, the first L octets of
T(1) | ... | T(N) with N = ceil(L / HashLen). -/
def hkdfExpand (crypto : Crypto) (prk info : Bytes) (length : Nat) : Bytes :=
  (expandBlocks crypto prk info ((length + hashLength - 1) / hashLength) [] 1).take length

/-- RFC 8446 section 7.1: the HkdfLabel structure. -/
def hkdfLabel (label context : Bytes) (length : Nat) : Bytes :=
  networkBytes 2 length ++ vector 1 ("tls13 ".toUTF8.toList ++ label) ++ vector 1 context

/-- RFC 8446 section 7.1: HKDF-Expand-Label(Secret, Label, Context, Length). -/
def expandLabel (crypto : Crypto) (secret label context : Bytes) (length : Nat) : Bytes :=
  hkdfExpand crypto secret (hkdfLabel label context length) length

/-- RFC 8446 section 7.1: Derive-Secret includes the transcript hash. -/
def deriveSecret (crypto : Crypto) (secret label transcript : Bytes) : Bytes :=
  expandLabel crypto secret label (crypto.hash transcript) hashLength

/-- RFC 8446 section 7.1: the non PSK handshake secret. The early secret
is HKDF-Extract of zero salt and zero IKM. -/
def handshakeSecret (crypto : Crypto) (shared : Bytes) : Bytes :=
  hkdfExtract crypto
    (deriveSecret crypto (hkdfExtract crypto (List.replicate 32 0) (List.replicate 32 0))
      "derived".toUTF8.toList []) shared

/-- RFC 8446 section 7.1: the master secret follows the handshake secret. -/
def masterSecret (crypto : Crypto) (secret : Bytes) : Bytes :=
  hkdfExtract crypto (deriveSecret crypto secret "derived".toUTF8.toList [])
    (List.replicate 32 0)

/-- RFC 8446 section 4.4.3: server CertificateVerify domain separation. -/
def signedContent (crypto : Crypto) (transcript : Bytes) : Bytes :=
  List.replicate 64 32 ++ "TLS 1.3, server CertificateVerify".toUTF8.toList ++
  [0] ++ crypto.hash transcript

/-- RFC 8446 section 4.4.4: Finished authenticates the transcript through
the preceding handshake message using the directional handshake secret. -/
def verifyData (crypto : Crypto) (secret transcript : Bytes) : Bytes :=
  crypto.hmac (expandLabel crypto secret "finished".toUTF8.toList [] hashLength)
    (crypto.hash transcript)

/-- RFC 8446 section 7.2: next directional application traffic secret. -/
def nextSecret (crypto : Crypto) (secret : Bytes) : Bytes :=
  expandLabel crypto secret "traffic upd".toUTF8.toList [] hashLength

/-- RFC 8446 section 4.4.1: the synthetic message_hash message that
replaces ClientHello1 in the transcript after a HelloRetryRequest. -/
def messageHash (crypto : Crypto) (clientHello : Bytes) : Bytes :=
  handshakeBytes 254 (crypto.hash clientHello)

/-- RFC 8446 sections 5.3 and 7.3: one directional traffic key. Sequence is
a natural number, never modular. -/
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
both directions closed; receiving close_notify alone need not enter Closed.
earlyOffered records an early_data offer in ClientHello1 (section 4.2.10);
retried records that a HelloRetryRequest was sent (Appendix D.4). group,
credentials, signatures, certSchemes, serverName, ackName and protocol (the
selected application protocol, RFC 7301 section 3.2: "definitive for the
connection") are the parameters fixed when the ClientHello is accepted
(Appendix A.2); chain is the certificate chain sent and certificate its
end-entity certificate. -/
structure Connection where
  state : State := .Start
  transcript : Bytes := []
  hello : Option ClientHello := none
  group : Nat := 0
  credentials : List (List Bytes) := []
  signatures : List Nat := []
  certSchemes : List Nat := []
  serverName : Option Bytes := none
  ackName : Bool := false
  protocol : Option Bytes := none
  chain : List Bytes := []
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
  earlyOffered : Bool := false
  retried : Bool := false
  deriving DecidableEq, Repr

/-- RFC 8446 sections 4, 4.4.4, 4.6.3, 5, 6 and Appendix D.4: observable
effects. Write precedes Install on every key changing outgoing message.
WriteData is protected application data. SendCcs is the compatibility
change_cipher_spec: an unprotected record of type change_cipher_spec holding
the single byte 0x01 (section 5), sent with sendRecord even when the
handshake write key is already installed (sendRecord_ccs). EndOfData reports close_notify (section 6.1: it
must be received before end-of-data is indicated). Canceled reports
user_canceled, which closes the read side without end-of-data. Refused is a
local write the RFC forbids; it puts nothing on the wire and changes
nothing. -/
inductive Output where
  | Write (epoch : Epoch) (message : Bytes)
  | WriteData (epoch : Epoch) (bytes : Bytes)
  | SendCcs
  | Install (direction : Direction) (key : Traffic)
  | Complete
  | Application (bytes : Bytes)
  | SendAlert (alert : Alert)
  | SendClose
  | EndOfData
  | Canceled
  | Refused
  | Failed
  deriving DecidableEq, Repr

/-- RFC 8446 sections 4 and 5.1: semantic event data after ordered record
reassembly. For writes the fields describe the message being sent. For a
ClientHello, versions through shares are the decoded extension contents, and
group, policy, serverShare and shared hold the server's selection and key
exchange computation: `policy` maps the requested host name (none when there
is none) to the certificate chains the server holds for it, and `recognizes`
is the set of host names the server is configured to serve (RFC 6066 section
3). `protocols` is the client's decoded ProtocolNameList, `serverProtocols`
the application protocols the server supports (empty when it does not use
ALPN, RFC 7301 section 3.1: the extension MAY be answered) and `protocol`
the server's selection (RFC 7301 section 3.2). -/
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
  certSignatures : List Nat := []
  names : List (UInt8 × Bytes) := []
  shares : List Share := []
  group : Nat := 0
  policy : Option Bytes → List (List Bytes) := fun _ => []
  recognizes : Bytes → Bool := fun _ => false
  protocols : List Bytes := []
  serverProtocols : List Bytes := []
  protocol : Option Bytes := none
  serverRandom : Bytes := []
  serverShare : Bytes := []
  shared : Bytes := []
  chain : List Bytes := []
  scheme : Nat := 0
  signature : Bytes := []
  choices : Choices := {}

/-- RFC 6066 section 3: the host name the ClientHello requests. -/
def requestedName (i : Input) : Option Bytes :=
  i.hello.bind fun h =>
    if h.extensions.any (fun e => e.kind == 0) then hostName i.names else none

/-- RFC 8446 section 4.4.2.2: the chains the server holds for this
ClientHello, selected by the requested host name. -/
def credentialsOf (i : Input) : List (List Bytes) := i.policy (requestedName i)

/-- RFC 8446 section 4.2.3: signature_algorithms_cert governs certificate
signatures; without it, signature_algorithms also applies to them. -/
def certSchemesOf (i : Input) : List Nat :=
  match i.hello with
  | some h => if h.extensions.any (fun e => e.kind == 50) then i.certSignatures else i.signatures
  | none => i.signatures

/-- RFC 6066 section 3: the server used the requested name to guide its
selection of a certificate, so it "SHALL include" server_name in its reply
(EncryptedExtensions in TLS 1.3, RFC 8446 section 4.2). -/
def NameUsed (i : Input) : Prop :=
  requestedName i ≠ none ∧ i.policy (requestedName i) ≠ i.policy none

/-- RFC 6066 section 3: a requested host name the server "does not
recognize". A name the server is configured for, or one it holds its own
certificate chains for, is recognized. -/
def Unrecognized (i : Input) : Prop :=
  ∃ n, requestedName i = some n ∧ i.recognizes n = false ∧ i.policy (some n) = i.policy none

/-- RFC 6066 section 3: the server takes the abort action for an
unrecognized name ("abort the handshake by sending a fatal-level
unrecognized_name(112) alert or continue the handshake"). -/
def RefusesName (i : Input) : Prop := i.choices.rejectName = true ∧ Unrecognized i

/-- RFC 7301 section 3.1: the client's advertised protocols, empty when it
sent no application_layer_protocol_negotiation extension. -/
def requestedProtocols (i : Input) : List Bytes :=
  match i.hello with
  | some h => if h.extensions.any (fun e => e.kind == 16) then i.protocols else []
  | none => []

/-- RFC 7301 section 3.2: "In the event that the server supports no
protocols that the client advertises, then the server SHALL respond with a
fatal no_application_protocol alert." A server without ALPN support ignores
the extension (RFC 8446 section 4.1.2). -/
def ProtocolMismatch (i : Input) : Prop :=
  requestedProtocols i ≠ [] ∧ i.serverProtocols ≠ [] ∧
  ¬∃ p ∈ requestedProtocols i, p ∈ i.serverProtocols

/-- RFC 7301 sections 3.1 and 3.2 and RFC 8446 section 4.2: the selected
protocol is one the client advertised and the server supports (the server
"will only select a protocol if the client supports it"; choosing its most
preferred one is a SHOULD). Responding is optional ("MAY return"), and
without the client's extension the server sends no response. -/
def ProtocolSelected (i : Input) : Prop :=
  ∀ p, i.protocol = some p → p ∈ requestedProtocols i ∧ p ∈ i.serverProtocols

/-- RFC 8446 section 4.2.8: the client's share for the selected group. -/
def chosenShare (i : Input) : Option Share := i.shares.find? fun s => s.group == i.group

/-- RFC 8446 section 4.1.1: the alert for parameters that do not overlap. -/
def noOverlap (choices : Choices) : Alert :=
  if choices.insufficientSecurity then .insufficientSecurity else .handshakeFailure

/-- RFC 8446 Appendix A.2 and sections 4, 4.1.2, 4.4.4, 4.6.3 and 5:
messages the server may receive in each state. None means unexpected_message
(section 4). A change_cipher_spec is dropped from the first ClientHello to
the client Finished (section 5). KeyUpdate and application data are read
only after the client Finished (sections 4.4.4 and 4.6.3). -/
def nextRead (s : State) (e : Event) : Option State :=
  match s, e with
  | .Start, .ClientHello => some .Negotiated
  | .WaitRetryHello, .ClientHello => some .Negotiated
  | .WaitFinished, .Finished => some .Connected
  | .Connected, .KeyUpdate | .Connected, .Application => some .Connected
  | .Retry, .ChangeCipherSpec | .WaitRetryHello, .ChangeCipherSpec
  | .Negotiated, .ChangeCipherSpec | .ServerHello, .ChangeCipherSpec
  | .EncryptedExtensions, .ChangeCipherSpec | .Certificate, .ChangeCipherSpec
  | .CertificateVerify, .ChangeCipherSpec | .WaitFinished, .ChangeCipherSpec => some s
  | _, _ => none

/-- RFC 8446 Appendix A.2 and sections 2, 4.4.4 and 4.6.3: messages the
server may send in each state. After its Finished the server may send
application data (section 2: "Servers MAY send data after sending their
first flight") and KeyUpdate (section 4.6.3: "after it has sent a Finished
message"). -/
def nextWrite (s : State) (e : Event) : Option State :=
  match s, e with
  | .Retry, .HelloRetryRequest => some .WaitRetryHello
  | .Negotiated, .ServerHello => some .ServerHello
  | .ServerHello, .EncryptedExtensions => some .EncryptedExtensions
  | .EncryptedExtensions, .Certificate => some .Certificate
  | .Certificate, .CertificateVerify => some .CertificateVerify
  | .CertificateVerify, .Finished => some .WaitFinished
  | .WaitFinished, .KeyUpdate | .WaitFinished, .Application => some .WaitFinished
  | .Connected, .KeyUpdate | .Connected, .Application => some .Connected
  | _, _ => none

/-- RFC 8446 section 5.1: messages that can immediately precede a key
change must end their records. -/
def NeedsBoundary (e : Event) : Prop :=
  e = .ClientHello ∨ e = .ServerHello ∨ e = .Finished ∨ e = .KeyUpdate

/-- RFC 8446 sections 4, 4.4.4, 5 and 5.1: the protection epoch each
message is carried in. A protected change_cipher_spec is unexpected. -/
def EpochValid (c : Connection) (i : Input) : Prop :=
  match i.event with
  | .ClientHello | .ChangeCipherSpec => i.epoch = .initial
  | .Finished => i.epoch = .handshake
  | .KeyUpdate | .Application =>
      i.epoch = ((if i.direction = .read then c.read else c.write).map Traffic.epoch).getD .initial
  | _ => True

/-- RFC 8446 section 5.1: record alignment and epoch of a message.
Violations by the peer cause unexpected_message. -/
def Framed (c : Connection) (i : Input) : Prop :=
  (NeedsBoundary i.event → i.boundary = true) ∧ EpochValid c i

/-- RFC 8446 sections 4.1.1, 4.1.2, 4.1.4, 4.2, 4.2.1, 4.2.3, 4.2.8,
4.2.9, 4.2.11, 6 and 9.2 and Appendix D: the alert for a ClientHello that
fails ClientHelloRules, in the order the RFC's checks depend on each other.
Version comes first: without supported_versions containing 0x0304 the
ClientHello is not a TLS 1.3 ClientHello, and this server supports no
earlier version (Appendix D.2). A PSK-only offer without supported_groups
has no overlap with a server that does not select PSK (section 4.1.1). A
second ClientHello without a share for the group the HelloRetryRequest
selected (`retryGroup`) violates section 4.2.8. -/
noncomputable def HelloError (choices : Choices) (retryGroup : Option Nat) (h : ClientHello)
    (versions groups signatures certSignatures : List Nat)
    (names : List (UInt8 × Bytes)) (shares : List Share) (protocols : List Bytes) : Alert := by
  classical
  exact
    if ¬HelloSyntax h then .decodeError
    else if h.legacyVersion ≤ 0x0300 then .protocolVersion
    else if ¬HasExtension h 43 then .protocolVersion
    else if ¬Offers h 43 (vector 1 (identifiers versions)) ∨ versions.length = 0 ∨
        versions.length > 127 ∨ (∃ id ∈ versions, id > 65535) then .decodeError
    else if 0x0304 ∉ versions then .protocolVersion
    else if (h.extensions.flatMap extensionBytes).length < 8 then .decodeError
    else if h.compression ≠ [0] then .illegalParameter
    else if ¬(h.extensions.map Extension.kind).Nodup then .illegalParameter
    else if HasExtension h 41 ∧ ¬HasExtension h 45 then .missingExtension
    else if ∃ e ∈ h.extensions, e.kind = 41 ∧ h.extensions.getLast? ≠ some e then
      .illegalParameter
    else if choices.checkEarly = true ∧ HasExtension h 42 ∧ ¬HasExtension h 41 then
      .missingExtension
    else if ¬HasExtension h 41 ∧ (¬HasExtension h 10 ∨ ¬HasExtension h 13) then
      .missingExtension
    else if (HasExtension h 10 ∧ ¬HasExtension h 51) ∨
        (¬HasExtension h 10 ∧ HasExtension h 51) then .missingExtension
    else if ¬HasExtension h 13 then .missingExtension
    else if ¬(∃ e ∈ h.extensions, e.kind = 13 ∧ SchemeList signatures e.data) then .decodeError
    else if (∃ e ∈ h.extensions, e.kind = 41 ∧ ¬PskSyntax e.data) ∨
        (∃ e ∈ h.extensions, e.kind = 45 ∧ ¬ModesSyntax e.data) ∨
        (∃ e ∈ h.extensions, e.kind = 42 ∧ e.data ≠ []) ∨
        (∃ e ∈ h.extensions, e.kind = 50 ∧ ¬SchemeList certSignatures e.data) ∨
        (∃ e ∈ h.extensions, e.kind = 0 ∧ ¬ServerNameList names e.data) ∨
        (∃ e ∈ h.extensions, e.kind = 16 ∧ ¬ProtocolNameList protocols e.data) then
      .decodeError
    else if choices.checkNames = true ∧ HasExtension h 0 ∧ ¬(names.map Prod.fst).Nodup then
      .illegalParameter
    else if ¬HasExtension h 10 then noOverlap choices
    else if ¬Offers h 10 (vector 2 (identifiers groups)) ∨
        ¬Offers h 51 (vector 2 (shares.flatMap shareBytes)) ∨
        groups.length = 0 ∨ groups.length > 32767 ∨ (∃ id ∈ groups, id > 65535) ∨
        (shares.flatMap shareBytes).length > 65535 ∨
        (∃ s ∈ shares, s.group > 65535 ∨ s.exchange.length = 0 ∨
          s.exchange.length > 65535) then .decodeError
    else if choices.checkShares = true ∧ ¬((shares.map Share.group).Nodup ∧
        (shares.map Share.group).Sublist groups ∧
        ∀ s ∈ shares, ShareForm s.group s.exchange) then .illegalParameter
    else if ∃ g, retryGroup = some g ∧ (¬HasShareFor g shares ∨ g ∉ groups) then
      .illegalParameter
    else .illegalParameter

/-- RFC 8446 sections 4.1.2, 4.1.4, 4.2.8, 4.4.4, 4.6.3 and 5: the peer's
part of a received message. A second ClientHello must carry a share for the
group the HelloRetryRequest selected (section 4.2.8) and, being the same
ClientHello apart from key_share (section 4.1.2), still list that group.
The client Finished must match the transcript through the server Finished. -/
def PeerValid (crypto : Crypto) (c : Connection) (i : Input) : Prop :=
  i.body.length ≤ 0xffffff ∧
  match i.event with
  | .ClientHello => ∃ h, i.hello = some h ∧ i.body = clientHelloBody h ∧
      ClientHelloRules i.choices h i.versions i.groups i.signatures i.certSignatures
        i.names i.shares i.protocols ∧
      (c.state = .WaitRetryHello → HasShareFor c.group i.shares ∧ c.group ∈ i.groups)
  | .Finished => i.body.length = 32 ∧
      i.body = verifyData crypto c.clientHandshake c.transcript
  | .KeyUpdate => (i.body = [0] ∨ i.body = [1]) ∧
      ∃ key n, c.read = some key ∧ key.epoch = .application n
  | .Application => i.body.length ≤ 16384 ∧
      ∃ key n, c.read = some key ∧ key.epoch = .application n
  | .ChangeCipherSpec => i.body = [1]
  | _ => False

/-- RFC 8446 sections 4.1.1 and 4.1.4: the server "independently selects"
an (EC)DHE group, and if the client "did not offer a compatible key_share
extension in the initial ClientHello, the server MUST respond with a
HelloRetryRequest". So a ClientHello1 gets HelloRetryRequest exactly when
it has no share for the selected group, whether or not it has shares for
other groups. With a share for that group a HelloRetryRequest would change
nothing, which section 4.1.4 forbids. -/
def Retrying (c : Connection) (i : Input) : Prop :=
  c.state = .Start ∧ chosenShare i = none

/-- RFC 8446 sections 4.1.1, 4.2.7, 4.4.2.2 and 9.1: the offer overlaps the
server's configuration: the implemented cipher suite, a mutually supported
group and a certificate chain the server may send. Otherwise the server MUST
abort with handshake_failure or insufficient_security (section 4.1.1). -/
def Negotiable (crypto : Crypto) (i : Input) : Prop :=
  ∃ h, i.hello = some h ∧ 0x1301 ∈ h.suites ∧ (∃ g ∈ i.groups, g ∈ serverGroups) ∧
    CredentialOverlap crypto i.choices.fallback (credentialsOf i) i.signatures (certSchemesOf i)

/-- RFC 8446 sections 4.1.1, 4.1.4, 4.2.8, 4.2.8.2 and 7.4.2, and RFC 6066
section 3, and RFC 7301 section 3.2: the server's own part of accepting a
ClientHello. It selects any mutually supported group (section 4.1.1), keeps
the HelloRetryRequest's group for the second ClientHello (the client MUST
abort otherwise, section 4.2.8), and, unless it is retrying, uses the
client's share for that group, encodes its own share for the group and
computes the shared secret, 32 octets for both groups (section 7.4.2). It
acknowledges server_name exactly when allowed and required (RFC 6066 section
3; RFC 8446 section 4.2: no response to an extension the client did not
send), and selects an application protocol only as ProtocolSelected allows.
A wrong value is a local fault, not the client's. -/
def ServerComputed (crypto : Crypto) (c : Connection) (i : Input) : Prop :=
  (NameUsed i → i.choices.ackName = true) ∧
  (i.choices.ackName = true → ∃ h, i.hello = some h ∧ HasExtension h 0) ∧
  ProtocolSelected i ∧
  i.group ∈ serverGroups ∧ i.group ∈ i.groups ∧
  (c.state = .WaitRetryHello → i.group = c.group) ∧
  (Retrying c i ∨ ∃ s, chosenShare i = some s ∧ ShareForm i.group i.serverShare ∧
    i.shared.length = 32 ∧ crypto.exchangeValid i.group s.exchange i.serverShare i.shared)

/-- RFC 8446 sections 4.2.8.2 and 7.4.2: the client's selected share is
usable. For X25519, "Implementations MUST check whether the computed
Diffie-Hellman shared secret is the all-zero value and abort if so"; for
secp256r1, "peers MUST validate each other's public value Q", which
includes its UncompressedPointRepresentation encoding. Only the selected
share is checked here; checking the others is the `checkShares` option. A
conformant client's share passes. -/
def SecretValid (crypto : Crypto) (c : Connection) (i : Input) : Prop :=
  ¬Retrying c i → ∀ s, chosenShare i = some s →
    ShareForm i.group s.exchange ∧
    (i.group = 29 → i.shared ≠ List.replicate 32 0) ∧
    (i.group = 23 → crypto.pointValid s.exchange)

/-- RFC 8446 sections 4.1.1, 4.2.8.2, 6.2 and 7.4.2, RFC 6066 section 3 and
RFC 7301 section 3.2: the alert, if any, for a valid ClientHello the server
does not continue with: no overlap, an unrecognized host name it chooses to
refuse, no common application protocol, a local fault in its own
computation (internal_error), or an unusable client share. -/
noncomputable def acceptError (crypto : Crypto) (c : Connection) (i : Input) :
    Option Alert := by
  classical
  exact
    if i.event ≠ .ClientHello then none
    else if ¬Negotiable crypto i then some (noOverlap i.choices)
    else if RefusesName i then some .unrecognizedName
    else if ProtocolMismatch i then some .noApplicationProtocol
    else if ¬ServerComputed crypto c i then some .internalError
    else if ¬SecretValid crypto c i then some .illegalParameter
    else none

/-- RFC 8446 sections 4.1 through 4.4, 4.6.3, 5.1 and Appendix D.4:
outgoing messages are tied to the accepted ClientHello and the transcript.
Nothing is sent after close_notify (section 6.1). A KeyUpdate answering a
request must precede application data (section 4.6.3). The compatibility
change_cipher_spec follows the first server handshake message when the
client's session ID is not empty (Appendix D.4). -/
def WriteValid (crypto : Crypto) (c : Connection) (i : Input) : Prop :=
  c.writeClosed = false ∧ i.body.length ≤ 0xffffff ∧ Framed c i ∧
  match i.event with
  | .HelloRetryRequest => ∃ h, c.hello = some h ∧ i.body = helloRetryBody h c.group ∧
      (h.session ≠ [] → i.choices.ccs = true)
  | .ServerHello => ∃ h, c.hello = some h ∧ i.serverRandom.length = 32 ∧
      i.serverRandom ≠ retryRandom ∧ i.serverShare = c.serverShare ∧
      i.body = serverHelloBody h i.serverRandom c.group i.serverShare ∧
      (c.retried = false → h.session ≠ [] → i.choices.ccs = true)
  | .EncryptedExtensions => EncryptedExtensionsBody c.ackName c.protocol i.body
  | .Certificate =>
      ChainAllowed crypto c.credentials c.signatures c.certSchemes i.chain ∧
      i.body = certificateBody i.chain
  | .CertificateVerify =>
      SchemeAllowed crypto c.credentials c.signatures c.certSchemes c.chain i.scheme ∧
      crypto.signatureValid i.scheme c.certificate (signedContent crypto c.transcript)
        i.signature ∧
      i.signature.length ≤ 65535 ∧
      i.body = networkBytes 2 i.scheme ++ vector 2 i.signature
  | .Finished => i.body.length = 32 ∧
      i.body = verifyData crypto c.serverHandshake c.transcript
  | .KeyUpdate => (i.body = [0] ∨ i.body = [1]) ∧
      ∃ key n, c.write = some key ∧ key.epoch = .application n
  | .Application => i.body.length ≤ 16384 ∧ c.responsePending = false ∧
      ∃ key n, c.write = some key ∧ key.epoch = .application n
  | _ => False

/-- RFC 8446 sections 4.4.1 and 4.6.3: post handshake KeyUpdate and
non handshake messages do not enter the initial handshake transcript.
HelloRetryRequest has msg_type server_hello. -/
def messageKind : Event → Option UInt8
  | .ClientHello => some 1
  | .HelloRetryRequest => some 2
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
    responsePending := false
    earlyOffered := false }

/-- RFC 8446 section 6.2: abort, sending the named alert if any alert is
sent ("MUST send alert X if it sends any alert"). After the server has sent
close_notify it sends nothing more, not even an error alert (section 6.1,
"the sender will not send any more messages on this connection"). -/
def fail (c : Connection) (i : Input) (alert : Alert) : Connection × List Output :=
  (abort c,
    (if i.choices.alert && !c.writeClosed then [Output.SendAlert alert] else []) ++
      [Output.Failed])

/-- RFC 8446 section 6.1: close_notify closes only the indicated direction. -/
def closeDirection (c : Connection) (direction : Direction) : Connection :=
  let d := match direction with
    | .read => { c with readClosed := true }
    | .write => { c with writeClosed := true }
  if d.readClosed && d.writeClosed then { d with state := .Closed } else d

/-- RFC 8446 section 6.2 and Appendix D.4: the optional compatibility
change_cipher_spec, sent immediately after the handshake message. -/
def ccsOutput (i : Input) : List Output := if i.choices.ccs then [.SendCcs] else []

/-- RFC 8446 sections 4.1.4, 4.4.1, 4.4.4, 4.6.3, 4.2.10 and 7.1:
successful message effects. A ClientHello1 answered by HelloRetryRequest is
replaced in the transcript by message_hash. Handshake secrets are installed
after ServerHello; server application write keys after its Finished; client
application read keys only after the client Finished. A KeyUpdate with
update_not_requested discharges a pending response. -/
def accepted (crypto : Crypto) (c : Connection) (i : Input) (s : State) :
    Connection × List Output :=
  let d := { appendTranscript c i with state := s }
  match i.event with
  | .ClientHello =>
      let early := (i.hello.map fun h => h.extensions.any fun e => e.kind == 42).getD false
      if s = .Retry then
        ({ c with
            state := s
            transcript := messageHash crypto (handshakeBytes 1 i.body)
            hello := i.hello
            group := i.group
            credentials := credentialsOf i
            signatures := i.signatures
            certSchemes := certSchemesOf i
            serverName := requestedName i
            ackName := i.choices.ackName
            protocol := i.protocol
            earlyOffered := early }, [])
      else
        ({ d with
            hello := i.hello
            group := i.group
            credentials := credentialsOf i
            signatures := i.signatures
            certSchemes := certSchemesOf i
            serverName := requestedName i
            ackName := i.choices.ackName
            protocol := i.protocol
            secret := handshakeSecret crypto i.shared
            serverShare := i.serverShare
            earlyOffered := if c.state = .Start then early else false }, [])
  | .HelloRetryRequest =>
      ({ d with retried := true }, [.Write .initial (handshakeBytes 2 i.body)] ++ ccsOutput i)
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
        [.Write .initial (handshakeBytes 2 i.body)] ++ ccsOutput i ++
          [.Install .read read, .Install .write write])
  | .EncryptedExtensions => (d, [.Write .handshake (handshakeBytes 8 i.body)])
  | .Certificate => ({ d with chain := i.chain, certificate := i.chain.headD [] },
      [.Write .handshake (handshakeBytes 11 i.body)])
  | .CertificateVerify => (d, [.Write .handshake (handshakeBytes 15 i.body)])
  | .Finished =>
      if i.direction = .read then
        let read := traffic (.application 0)
          (deriveSecret crypto (masterSecret crypto c.secret)
            "c ap traffic".toUTF8.toList c.transcript)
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
            responsePending := c.responsePending || i.body == [1] },
          (c.read.toList.map fun key => .Install .read (updatedTraffic crypto key)))
      else
        ({ d with
            write := c.write.map (updatedTraffic crypto)
            responsePending := if i.body = [0] then false else c.responsePending },
          c.write.toList.flatMap fun key =>
            [.Write key.epoch (handshakeBytes 24 i.body), .Install .write (updatedTraffic crypto key)])
  | .Application =>
      if i.direction = .read then (d, [.Application i.body])
      else (d, [.WriteData i.epoch i.body])
  | _ => (d, [])

/-- RFC 8446 sections 4.1.1 and 4.1.4: an acceptable ClientHello1 without a
share for the group the server selected gets a HelloRetryRequest ("the
server MUST respond with a HelloRetryRequest"). -/
noncomputable def target (c : Connection) (i : Input) (s : State) : State := by
  classical
  exact if i.event = .ClientHello ∧ Retrying c i then .Retry else s

/-- RFC 8446 sections 4.4.4, 4.6.3, 5 and 6: the alert for a received
message that fails PeerValid. -/
noncomputable def readError (c : Connection) (i : Input) : Alert :=
  match i.event with
  | .ClientHello => (i.hello.map fun h =>
      HelloError i.choices (if c.state = .WaitRetryHello then some c.group else none) h
        i.versions i.groups i.signatures i.certSignatures i.names i.shares
        i.protocols).getD .decodeError
  | .Finished => if i.body.length = 32 then .decryptError else .decodeError
  | .KeyUpdate => if i.body.length = 1 then .illegalParameter else .decodeError
  | .Application => if i.body.length > 16384 then .recordOverflow else .unexpectedMessage
  | _ => .unexpectedMessage

/-- RFC 8446 Appendix A.2 and sections 4 through 6: total processing of an
event. Terminal states ignore everything. Local writes the RFC forbids are
refused without wire output (section 6.1: nothing after close_notify;
section 6.2: internal_error is the only alert for a local fault). Both
closure alerts, close_notify and user_canceled, close the read side, and
data received after either is ignored (section 6.1, "Any data received after
a closure alert has been received MUST be ignored"); only close_notify
indicates end-of-data. A received fatal alert aborts without a reply
(section 6). Out of order messages get unexpected_message (section 4).
Unparseable messages get decode_error (section 6). A valid ClientHello the
server does not continue with gets the alert of acceptError. -/
noncomputable def step (crypto : Crypto) (c : Connection) (i : Input) :
    Connection × List Output := by
  classical
  exact
    if c.state = .Closed ∨ c.state = .Failed then (c, [])
    else if i.event = .Idle then (c, [])
    else if i.event = .Close then
      (closeDirection c .write, if c.writeClosed then [] else [.SendClose])
    else if i.event = .InternalFailure then fail c i .internalError
    else if i.direction = .write then
      match nextWrite c.state i.event with
      | none => (c, [.Refused])
      | some s => if WriteValid crypto c i then accepted crypto c i s else (c, [.Refused])
    else if c.readClosed then (c, [])
    else if i.event = .Fatal then (abort c, [.Failed])
    else if i.event = .Invalid then fail c i .decodeError
    else if i.event = .PeerClose then (closeDirection c .read, [.EndOfData])
    else if i.event = .UserCanceled then (closeDirection c .read, [.Canceled])
    else match nextRead c.state i.event with
      | none => fail c i .unexpectedMessage
      | some s =>
        if ¬Framed c i then fail c i .unexpectedMessage
        else if ¬PeerValid crypto c i then fail c i (readError c i)
        else match acceptError crypto c i with
          | some alert => fail c i alert
          | none => accepted crypto c i (target c i s)

/-- RFC 8446 sections 4 through 6: the handshake relation and its effects.
Server choices are part of the input, so the permitted behaviors are the
results over every choice. -/
def Step (crypto : Crypto) (c : Connection) (i : Input)
    (outputs : List Output) (d : Connection) : Prop := step crypto c i = (d, outputs)

/-- RFC 8446 sections 2, 4.4.4 and 4.6.3: when the server may send
application data. A pending update response must be sent first. -/
def CanSendApplication (c : Connection) : Prop :=
  (c.state = .WaitFinished ∨ c.state = .Connected) ∧ c.writeClosed = false ∧
  c.responsePending = false ∧ ∃ key, c.write = some key ∧ ∃ n, key.epoch = .application n

/-- RFC 8446 sections 5.2 and 7.3: traffic key and IV derivation. -/
def trafficKey (crypto : Crypto) (key : Traffic) : Bytes :=
  expandLabel crypto key.secret "key".toUTF8.toList [] 16

/-- RFC 8446 sections 5.3 and 7.3: twelve octet IV for AES GCM. -/
def trafficIV (crypto : Crypto) (key : Traffic) : Bytes :=
  expandLabel crypto key.secret "iv".toUTF8.toList [] 12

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

/-- RFC 8446 section 5.3: a read key can open another record until its
sixty four bit sequence number would wrap. The usage limit of section 5.5
binds the sender, not the receiver. -/
def ReadUsable (key : Traffic) : Prop := key.sequence < 2 ^ 64

/-- RFC 8446 sections 5.3 and 5.5: the server's write key budget. Any
record needs a sequence number below 2^64; application data also stays
below the server's budget, so a KeyUpdate can still be sent. Section 5.5
recommends a budget below 2^24.5 full-size records for AES-GCM. -/
def WriteUsable (budget : Nat) (key : Traffic) (kind : UInt8) : Prop :=
  key.sequence < 2 ^ 64 ∧ (kind = 23 → key.sequence < budget)

/-- RFC 8446 sections 4.2.10, 4.6.1, 5.1, 5.3 and 5.4: one direction's
record state. The caller sets partialHandshake from its actual reassembly
state. skipEarly holds the remaining budget for skipping rejected 0-RTT
records. Once skipped early data exceeds the budget the section 4.2.10
exception ends and the server terminates. terminateEarly is its choice of
alert for a record that fails deprotection there: unexpected_message
(section 4.6.1, "SHOULD terminate the connection with an
unexpected_message alert") or bad_record_mac (section 5.2, "MUST terminate
the connection with a bad_record_mac alert"). -/
structure RecordState where
  phase : State
  key : Option Traffic
  partialHandshake : Bool
  closed : Bool
  failed : Bool
  skipEarly : Option Nat
  terminateEarly : Bool
  deriving DecidableEq, Repr

/-- RFC 8446 sections 4.2.10 and 4.6.1: after accepting a ClientHello1 that
offered early_data, the server's read side skips 0-RTT records up to its
configured max_early_data_size, and `terminate` is its choice of alert for
a deprotection failure beyond it. -/
def startEarlySkip (s : RecordState) (c : Connection) (maxEarlyData : Nat) (terminate : Bool) :
    RecordState :=
  { s with
    skipEarly := if c.earlyOffered then some maxEarlyData else none
    terminateEarly := terminate }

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

/-- RFC 8446 section 5: compatibility CCS can appear after the first
ClientHello and before the peer Finished, even while protected records are
expected. -/
def CcsWindow (s : State) : Prop :=
  s = .Retry ∨ s = .WaitRetryHello ∨ s = .Negotiated ∨ s = .ServerHello ∨
  s = .EncryptedExtensions ∨ s = .Certificate ∨ s = .CertificateVerify ∨
  s = .WaitFinished

/-- RFC 8446 sections 2, 5.1 and 5.4: content length, noninterleaving and
alert framing of handshake, alert and application_data content. A
change_cipher_spec record is handled before this check, in receiveRecord and
sendRecord (section 5). A zero length application record is legal cover traffic.
Application data is received only after the client Finished; the server
may send it after its own Finished. -/
def ContentError (sending : Bool) (s : RecordState) (kind : UInt8) (body : Bytes) :
    Option Alert :=
  if body.length > 16384 then some .recordOverflow
  else if kind != 21 && kind != 22 && kind != 23 then some .unexpectedMessage
  else if s.partialHandshake && kind != 22 then some .unexpectedMessage
  else if (kind == 22 || kind == 21) && body.isEmpty then some .unexpectedMessage
  else if kind == 21 && body.length != 2 then some .decodeError
  else if kind == 23 && s.phase != .Connected &&
      !(sending && s.phase == .WaitFinished) then some .unexpectedMessage
  else none

/-- RFC 8446 sections 5.1 through 5.4: authenticated plaintext delivery. -/
def deliverRecord (s : RecordState) (kind : UInt8) (body : Bytes) : RecordResult :=
  match ContentError false s kind body with
  | some error => recordFailure s error
  | none => .content kind body s

/-- RFC 8446 section 4.2.10: the counted size of a skipped 0-RTT record.
A rejecting server cannot tell padding from content, so it counts the
inner plaintext length: the fragment less the AES-GCM tag and content type. -/
def earlyCost (r : Record) : Nat := r.fragment.length - 17

/-- RFC 8446 sections 4.2.10, 4.6.1, 5 and 5.2: skip one rejected 0-RTT
record. Within the budget it is discarded ("up to the configured
max_early_data_size"). Beyond it the exception ends and the record gets the
general rule: `otherwise` is the alert sections 5 and 5.2 require for it
(bad_record_mac for a deprotection failure, unexpected_message for an
application_data record with no read key). "A server receiving more than
max_early_data_size bytes of 0-RTT data SHOULD terminate the connection with
an unexpected_message alert", so a server that chose terminateEarly uses
unexpected_message instead. Either way the connection terminates. -/
def skipEarlyRecord (s : RecordState) (budget : Nat) (r : Record) (otherwise : Alert) :
    RecordResult :=
  if earlyCost r ≤ budget then .discarded { s with skipEarly := some (budget - earlyCost r) }
  else if s.terminateEarly then recordFailure s .unexpectedMessage
  else recordFailure s otherwise

/-- RFC 8446 sections 4.2.10, 4.6.1 and 5 through 6: total record
reception. Legacy record version is ignored as required by section 5.1. CCS
is recognized before decryption. It neither consumes a sequence number nor
changes keys. While early data is being skipped, a record that fails
deprotection, or an application_data record before the second ClientHello,
is skipped by skipEarlyRecord: discarded within the budget, and beyond it
the server terminates. A skipped record is a TLSCiphertext record, so its
limit is 2^14 + 256 octets (sections 5.2 and 6.2), checked before the 2^14
TLSPlaintext limit of section 5.1. The first successful deprotection, or
the first delivered plaintext record, ends skipping. On a CCS between two
fragments of a handshake message, section 5 makes the receiver drop it and
section 5.1's no-interleaving rule binds the sender, so it is dropped. -/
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
      if r.kind = 23 ∧ s.skipEarly.isSome then
        if r.fragment.length > 16640 then recordFailure s .recordOverflow
        else match s.skipEarly with
        | some budget => skipEarlyRecord s budget r .unexpectedMessage
        | none => recordFailure s .unexpectedMessage
      else if r.fragment.length > 16384 then recordFailure s .recordOverflow
      else if r.kind != 21 && r.kind != 22 then recordFailure s .unexpectedMessage
      else deliverRecord { s with skipEarly := none } r.kind r.fragment
    | some key =>
      if r.fragment.length > 16640 then recordFailure s .recordOverflow
      else if r.kind != 23 then recordFailure s .unexpectedMessage
      else if ¬ReadUsable key then recordFailure s .unexpectedMessage
      else match crypto.openRecord (trafficKey crypto key) (nonce crypto key)
          (recordHeader r) r.fragment with
      | none =>
        match s.skipEarly with
        | some budget => skipEarlyRecord s budget r .badRecordMac
        | none => recordFailure s .badRecordMac
      | some plain =>
        if plain.length > 16385 then recordFailure s .recordOverflow
        else match scanPadding plain.reverse with
        | none => recordFailure s .unexpectedMessage
        | some (kind, body) =>
          deliverRecord { s with
              key := some { key with sequence := key.sequence + 1 }
              skipEarly := none }
            kind body

/-- RFC 8446 sections 5.3 and 5.5: the result of a local record write.
Refused is a record the RFC forbids sending; Rekey means the key reached
its budget and the caller must send KeyUpdate or close (section 5.3:
"MUST either rekey or terminate"); Internal is a primitive fault. -/
inductive SendResult where
  | sent (record : Record) (next : RecordState)
  | refused
  | rekey
  | internal
  deriving DecidableEq, Repr

/-- RFC 8446 section 5 and Appendix D.4: when the server may send the
compatibility change_cipher_spec. The client drops it "at any time after the
first ClientHello message has been sent ... and before the peer's Finished
message has been received", so the server sends it after receiving
ClientHello and before sending its own Finished. -/
def SendCcsWindow (s : State) : Prop :=
  s = .Retry ∨ s = .WaitRetryHello ∨ s = .Negotiated ∨ s = .ServerHello ∨
  s = .EncryptedExtensions ∨ s = .Certificate ∨ s = .CertificateVerify

/-- RFC 8446 sections 5.1 through 5.5 and Appendix D.4: record generation,
including complete zero padding, current key authentication, the plaintext
and ciphertext limits, and exactly one sequence increment per protected
record. The compatibility change_cipher_spec is "an unencrypted record of
type change_cipher_spec consisting of the single byte value 0x01" (section
5): it is never protected, even after the handshake write key is installed,
and uses no sequence number. Like any record type it is not sent between
fragments of a handshake message (section 5.1). Directional application and
key boundary
permission is supplied by the handshake relation. -/
noncomputable def sendRecord (crypto : Crypto) (budget : Nat) (s : RecordState)
    (kind : UInt8) (body padding : Bytes) : SendResult := by
  classical
  exact
    if s.closed || s.failed then .refused
    else if kind = 20 then
      if body = [1] ∧ padding = [] ∧ SendCcsWindow s.phase ∧ s.partialHandshake = false then
        .sent ⟨20, 0x0303, [1]⟩ s
      else .refused
    else match ContentError true s kind body with
    | some _ => .refused
    | none => match s.key with
      | none =>
        if kind = 23 then .refused
        else if padding ≠ [] then .refused
        else .sent ⟨kind, 0x0303, body⟩ s
      | some key =>
        if ¬WriteUsable budget key kind then .rekey
        else if ∃ b ∈ padding, b ≠ 0 then .refused
        else if body.length + 1 + padding.length > 16385 then .refused
        else
          let plain := body ++ [kind] ++ padding
          let header : Record := ⟨23, 0x0303, List.replicate (plain.length + 16) 0⟩
          let cipher := crypto.encrypt (trafficKey crypto key) (nonce crypto key)
            (recordHeader header) plain
          if cipher.length ≠ plain.length + 16 ∨ cipher.length > 16640 then .internal
          else .sent ⟨23, 0x0303, cipher⟩
            { s with key := some { key with sequence := key.sequence + 1 } }

/-- RFC 8446 sections 6, 6.1 and 6.2: close_notify (0) and user_canceled (90)
are the closure alerts of section 6.1 and close the read side; every other
description, known or unknown, is fatal regardless of alert level ("All
alerts defined below in this section, as well as all unknown alerts, are
universally considered fatal"). -/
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

/-- RFC 8446 Appendix A.2: a rank that every handshake message lowers. -/
def remaining : State → Nat
  | .Start => 9
  | .Retry => 8
  | .WaitRetryHello => 7
  | .Negotiated => 6
  | .ServerHello => 5
  | .EncryptedExtensions => 4
  | .Certificate => 3
  | .CertificateVerify => 2
  | .WaitFinished => 1
  | .Connected | .Closed | .Failed => 0

/-- RFC 8446 sections 4 and 6: completed, gracefully closed or aborted. -/
def Resolved (c : Connection) : Prop := remaining c.state = 0

/-- RFC 8446 Appendix A.2: the message the server owes next. -/
def ServerDue : State → Option Event
  | .Retry => some .HelloRetryRequest
  | .Negotiated => some .ServerHello
  | .ServerHello => some .EncryptedExtensions
  | .EncryptedExtensions => some .Certificate
  | .Certificate => some .CertificateVerify
  | .CertificateVerify => some .Finished
  | _ => none

/-- RFC 8446 Appendix A.1: the message a conformant client sends next. -/
def PeerDue : State → Option Event
  | .Start => some .ClientHello
  | .WaitRetryHello => some .ClientHello
  | .WaitFinished => some .Finished
  | _ => none

/-- The server sends the message it owes, validly, at step m. -/
def ServerSends (crypto : Crypto) (run : Run crypto) (m : Nat) : Prop :=
  ∃ e, ServerDue (run.connection m).state = some e ∧ (run.input m).event = e ∧
    (run.input m).direction = .write ∧ WriteValid crypto (run.connection m) (run.input m)

/-- The client's next message arrives, valid and in order, at step m. Only
the client's part is stated: PeerValid and SecretValid, which depends on the
client's public value alone (a conformant client sends a valid point whose
X25519 output is not all zero, sections 4.2.8.2 and 7.4.2). The server's
part of accepting a ClientHello is ServerContinues. -/
def PeerSends (crypto : Crypto) (run : Run crypto) (m : Nat) : Prop :=
  ∃ e, PeerDue (run.connection m).state = some e ∧ (run.input m).event = e ∧
    (run.input m).direction = .read ∧ (run.connection m).readClosed = false ∧
    Framed (run.connection m) (run.input m) ∧
    PeerValid crypto (run.connection m) (run.input m) ∧
    SecretValid crypto (run.connection m) (run.input m)

/-- RFC 8446 sections 4.1.1, 4.2.8 and 7.4, and RFC 6066 section 3: the
server's part of accepting each valid ClientHello, stated as an obligation of
the server and not as an assumption about the client. It computes its key
exchange and selections correctly (ServerComputed, a conformance
obligation), and it continues: its configuration overlaps the offer
(section 4.1.1), it does not exercise its option to refuse an unrecognized
host name (RFC 6066 section 3), and it supports an application protocol the
client advertises or does not use ALPN (RFC 7301 section 3.2). A server that
aborts for one of these reasons instead is covered by handshake_completes,
which needs no such obligation. -/
def ServerContinues (crypto : Crypto) (run : Run crypto) : Prop :=
  ∀ m, PeerSends crypto run m → (run.input m).event = .ClientHello →
    Negotiable crypto (run.input m) ∧ ¬RefusesName (run.input m) ∧
    ¬ProtocolMismatch (run.input m) ∧
    ServerComputed crypto (run.connection m) (run.input m)

/-- RFC 8446 sections 2, 4.1.1, 4.1.4 and Appendix A.2: the server's
obligation, part of conformance and not an assumption. Once a message is
due and its write side is open, the server eventually sends it, unless the
state changes first or it closes its write side (section 6.1 permits
close_notify at any time). A server that never answers satisfies none of
this. -/
def ServerObligation (crypto : Crypto) (run : Run crypto) : Prop :=
  ∀ n e, ServerDue (run.connection n).state = some e →
    (run.connection n).writeClosed = false →
    ∃ m, n ≤ m ∧ ((run.connection m).state ≠ (run.connection n).state ∨
      (run.connection m).writeClosed = true ∨ ServerSends crypto run m)

/-- RFC 8446 Appendix A.1 and section 6.1: the environment. A conformant
client answers each server flight, and the reliable ordered transport that
section 6.1 assumes delivers its message, unless the state changes first. -/
def PeerProgress (crypto : Crypto) (run : Run crypto) : Prop :=
  ∀ n e, PeerDue (run.connection n).state = some e →
    ∃ m, n ≤ m ∧ ((run.connection m).state ≠ (run.connection n).state ∨
      PeerSends crypto run m)

/-- A received change_cipher_spec that section 5 says to drop. -/
def PeerCcs (crypto : Crypto) (run : Run crypto) (m : Nat) : Prop :=
  (run.input m).event = .ChangeCipherSpec ∧ (run.input m).direction = .read ∧
    (nextRead (run.connection m).state .ChangeCipherSpec).isSome ∧
    Framed (run.connection m) (run.input m) ∧
    PeerValid crypto (run.connection m) (run.input m)

/-- Until the handshake completes, nothing interrupts it: no local close or
internal fault, and every received event is silence, the client's next
message or a compatibility change_cipher_spec. -/
def Uninterrupted (crypto : Crypto) (run : Run crypto) (n : Nat) : Prop :=
  ∀ k, n ≤ k → (run.connection k).state ≠ .Connected →
    (run.input k).event ≠ .Close ∧ (run.input k).event ≠ .InternalFailure ∧
    ((run.input k).direction = .read →
      (run.input k).event = .Idle ∨ PeerSends crypto run k ∨ PeerCcs crypto run k)

/-- Healthy means not terminal and both directions open. -/
def Healthy (c : Connection) : Prop :=
  c.state ≠ .Closed ∧ c.state ≠ .Failed ∧ c.writeClosed = false ∧ c.readClosed = false

/-! Basic properties of the relation. -/

/-- RFC 8446 sections 4 through 6: every event has a specified disposition. -/
theorem step_total (crypto : Crypto) (c : Connection) (i : Input) :
    ∃ outputs d, Step crypto c i outputs d :=
  ⟨(step crypto c i).2, (step crypto c i).1, by simp [Step]⟩

/-- RFC 8446 sections 4 through 6: for one input, including the server's
choices, processing has one outcome. -/
theorem step_deterministic (a : Step crypto c i os d) (b : Step crypto c i ps e) :
    d = e ∧ os = ps := by
  have h : (d, os) = (e, ps) := a.symm.trans b
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- RFC 8446 sections 6.1 and 6.2: terminal states absorb all later events. -/
theorem terminal_absorbs (h : c.state = .Closed ∨ c.state = .Failed) :
    step crypto c i = (c, []) := by
  simp [step, h]

/-- RFC 8446 section 6.1: once the server has sent close_notify, an abort
sends no alert. -/
theorem fail_silent_after_close (closed : c.writeClosed = true) :
    (fail c i a).2 = [.Failed] := by
  simp [fail, closed]

/-- RFC 8446 sections 6 and 6.2: abort clears every stored secret and key. -/
theorem abort_erases (c : Connection) :
    (abort c).read = none ∧ (abort c).write = none ∧
    (abort c).secret = [] ∧ (abort c).clientHandshake = [] ∧
    (abort c).serverHandshake = [] ∧ (abort c).responsePending = false := by
  simp [abort]

theorem fail_state (c : Connection) (i : Input) (a : Alert) :
    (fail c i a).1.state = .Failed := by
  simp [fail, abort]

/-- RFC 8446 section 6.1: closing one direction preserves the other. -/
theorem close_is_directional (c : Connection) :
    (closeDirection c .read).writeClosed = c.writeClosed ∧
    (closeDirection c .write).readClosed = c.readClosed := by
  simp only [closeDirection]
  constructor <;> split <;> rfl

theorem close_responsePending (c : Connection) (direction : Direction) :
    (closeDirection c direction).responsePending = c.responsePending := by
  cases direction <;> simp only [closeDirection] <;> split <;> rfl

theorem close_state (c : Connection) (direction : Direction) :
    (closeDirection c direction).state = .Closed ∨
    (closeDirection c direction).state = c.state := by
  cases direction <;> simp only [closeDirection] <;> split <;> simp

/-- RFC 8446 section 6.1: data after peer closure has no effects. -/
theorem closed_input_ignored (active : c.state ≠ .Closed ∧ c.state ≠ .Failed)
    (h : c.readClosed = true) (direction : i.direction = .read)
    (notClose : i.event ≠ .Close) (notInternal : i.event ≠ .InternalFailure) :
    step crypto c i = (c, []) := by
  by_cases idle : i.event = .Idle
  · simp [step, idle]
  · simp [step, active.1, active.2, idle, notClose, notInternal, direction, h]

/-- RFC 8446 section 6.1: after close_notify the server sends nothing more;
a write attempt is refused locally with no wire output. -/
theorem write_after_close_refused (active : c.state ≠ .Closed ∧ c.state ≠ .Failed)
    (closed : c.writeClosed = true) (direction : i.direction = .write)
    (notIdle : i.event ≠ .Idle) (notClose : i.event ≠ .Close)
    (notInternal : i.event ≠ .InternalFailure) :
    step crypto c i = (c, [.Refused]) := by
  simp only [step, active.1, active.2, or_self, notIdle, notClose, notInternal,
    direction, ↓reduceIte]
  split
  · rfl
  · simp [WriteValid, closed]

/-- RFC 8446 section 6.1: closing an already closed write side is silent. -/
theorem close_twice_silent (active : c.state ≠ .Closed ∧ c.state ≠ .Failed)
    (closed : c.writeClosed = true) (close : i.event = .Close) :
    (step crypto c i).2 = [] := by
  simp [step, active.1, active.2, close, closed]

/-- RFC 8446 section 4: a received handshake message in an unexpected order,
including any message only a server sends and any message off this path,
aborts with unexpected_message. -/
theorem out_of_order_rejected (active : c.state ≠ .Closed ∧ c.state ≠ .Failed)
    (openRead : c.readClosed = false) (direction : i.direction = .read)
    (notLocal : i.event ≠ .Idle ∧ i.event ≠ .Close ∧ i.event ≠ .InternalFailure)
    (notAlert : i.event ≠ .Fatal ∧ i.event ≠ .Invalid ∧ i.event ≠ .PeerClose ∧
      i.event ≠ .UserCanceled)
    (unexpected : nextRead c.state i.event = none) :
    step crypto c i = fail c i .unexpectedMessage := by
  simp only [step, active.1, active.2, or_self, notLocal.1, notLocal.2.1, notLocal.2.2,
    direction, openRead, notAlert.1, notAlert.2.1, notAlert.2.2.1, notAlert.2.2.2,
    unexpected, reduceCtorEq, Bool.false_eq_true, ↓reduceIte]

/-- RFC 8446 section 4.1.2: a second ClientHello after the handshake cannot
renegotiate TLS. -/
theorem no_renegotiation (state : c.state = .Connected)
    (openRead : c.readClosed = false) (direction : i.direction = .read)
    (hello : i.event = .ClientHello) :
    step crypto c i = fail c i .unexpectedMessage :=
  out_of_order_rejected (by simp [state]) openRead direction (by simp [hello])
    (by simp [hello]) (by simp [state, hello, nextRead])

/-- RFC 8446 sections 4.4.4 and 4.6.3: without early data, peer application
data and KeyUpdate before the peer Finished cause unexpected_message. -/
theorem premature_peer_data_aborts (active : c.state ≠ .Closed ∧ c.state ≠ .Failed)
    (unfinished : c.state ≠ .Connected) (openRead : c.readClosed = false)
    (direction : i.direction = .read)
    (event : i.event = .Application ∨ i.event = .KeyUpdate) :
    step crypto c i = fail c i .unexpectedMessage := by
  apply out_of_order_rejected active openRead direction
  · rcases event with e | e <;> simp [e]
  · rcases event with e | e <;> simp [e]
  · rcases event with e | e <;> cases state : c.state <;> simp_all [nextRead]

/-- RFC 8446 section 6: a message that cannot be parsed gets decode_error. -/
theorem invalid_is_decode_error (active : c.state ≠ .Closed ∧ c.state ≠ .Failed)
    (openRead : c.readClosed = false) (direction : i.direction = .read)
    (invalid : i.event = .Invalid) :
    step crypto c i = fail c i .decodeError := by
  simp [step, active.1, active.2, invalid, direction, openRead]

/-- RFC 8446 section 6: a received error alert aborts without a reply. -/
theorem fatal_alert_silent (active : c.state ≠ .Closed ∧ c.state ≠ .Failed)
    (openRead : c.readClosed = false) (direction : i.direction = .read)
    (fatal : i.event = .Fatal) :
    step crypto c i = (abort c, [.Failed]) := by
  simp [step, active.1, active.2, fatal, direction, openRead]

/-- RFC 8446 sections 4 through 6: valid received events take their edge. -/
theorem valid_read_step (active : c.state ≠ .Closed ∧ c.state ≠ .Failed)
    (openRead : c.readClosed = false) (direction : i.direction = .read)
    (notLocal : i.event ≠ .Idle ∧ i.event ≠ .Close ∧ i.event ≠ .InternalFailure)
    (notAlert : i.event ≠ .Fatal ∧ i.event ≠ .Invalid ∧ i.event ≠ .PeerClose ∧
      i.event ≠ .UserCanceled)
    (edge : nextRead c.state i.event = some s) (framed : Framed c i)
    (valid : PeerValid crypto c i) (accept : acceptError crypto c i = none) :
    step crypto c i = accepted crypto c i (target c i s) := by
  simp only [step, active.1, active.2, or_self, notLocal.1, notLocal.2.1, notLocal.2.2,
    direction, openRead, notAlert.1, notAlert.2.1, notAlert.2.2.1, notAlert.2.2.2,
    edge, framed, valid, accept, reduceCtorEq, Bool.false_eq_true,
    not_true_eq_false, ↓reduceIte]

/-- RFC 8446 sections 4.1.1, 6.2 and 7.4.2: a valid ClientHello the server
does not continue with aborts with the alert of acceptError. -/
theorem valid_read_rejected (active : c.state ≠ .Closed ∧ c.state ≠ .Failed)
    (openRead : c.readClosed = false) (direction : i.direction = .read)
    (notLocal : i.event ≠ .Idle ∧ i.event ≠ .Close ∧ i.event ≠ .InternalFailure)
    (notAlert : i.event ≠ .Fatal ∧ i.event ≠ .Invalid ∧ i.event ≠ .PeerClose ∧
      i.event ≠ .UserCanceled)
    (edge : nextRead c.state i.event = some s) (framed : Framed c i)
    (valid : PeerValid crypto c i) (reject : acceptError crypto c i = some a) :
    step crypto c i = fail c i a := by
  simp only [step, active.1, active.2, or_self, notLocal.1, notLocal.2.1, notLocal.2.2,
    direction, openRead, notAlert.1, notAlert.2.1, notAlert.2.2.1, notAlert.2.2.2,
    edge, framed, valid, reject, reduceCtorEq, Bool.false_eq_true,
    not_true_eq_false, ↓reduceIte]

/-- RFC 8446 section 6.1: user_canceled is a closure alert. It closes the
read side, without indicating end-of-data, and everything received after it
is ignored (closed_input_ignored). -/
theorem user_canceled_closes_read (active : c.state ≠ .Closed ∧ c.state ≠ .Failed)
    (openRead : c.readClosed = false) (direction : i.direction = .read)
    (canceled : i.event = .UserCanceled) :
    step crypto c i = (closeDirection c .read, [.Canceled]) ∧
    (closeDirection c .read).readClosed = true := by
  constructor
  · simp [step, active.1, active.2, canceled, direction, openRead]
  · cases w : c.writeClosed <;> simp [closeDirection, w]

/-- RFC 8446 sections 4 through 6: valid writes take their edge. -/
theorem valid_write_step (active : c.state ≠ .Closed ∧ c.state ≠ .Failed)
    (direction : i.direction = .write)
    (notLocal : i.event ≠ .Idle ∧ i.event ≠ .Close ∧ i.event ≠ .InternalFailure)
    (edge : nextWrite c.state i.event = some s) (valid : WriteValid crypto c i) :
    step crypto c i = accepted crypto c i s := by
  simp only [step, active.1, active.2, or_self, notLocal.1, notLocal.2.1, notLocal.2.2,
    direction, edge, valid, ↓reduceIte]

/-! ClientHello negotiation. -/

/-- RFC 8446 section 4.2.1: legacy_version is not used for negotiation.
Any value above 0x0300 gives the same verdict. -/
theorem legacy_version_ignored
    (rules : ClientHelloRules ch h versions groups signatures certSignatures names shares
      protocols)
    (above : 0x0300 < v) (fits : v ≤ 65535) :
    ClientHelloRules ch { h with legacyVersion := v } versions groups signatures
      certSignatures names shares protocols := by
  unfold ClientHelloRules HelloSyntax Offers HasExtension at *
  obtain ⟨⟨_, common⟩, _, rest⟩ := rules
  exact ⟨⟨fits, common⟩, above, rest⟩

/-- RFC 8446 sections 4.2.8 and 4.2.10 and RFC 6066 section 3: the checks of
rules that bind only the client are optional. Whatever a checking server
accepts, a non checking server accepts; in particular a non checking server
ignores early_data offered without pre_shared_key (section 4.2.10, "Ignore
the extension and return a regular 1-RTT response"). -/
theorem checks_optional
    (rules : ClientHelloRules ch h versions groups signatures certSignatures names shares
      protocols) :
    ClientHelloRules { ch with checkShares := false, checkEarly := false, checkNames := false }
      h versions groups signatures certSignatures names shares protocols := by
  unfold ClientHelloRules at *
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, _,
    a18, a19, a20, _, a22, a23, a24, a25, _, a27⟩ := rules
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, by simp,
    a18, a19, a20, by simp, a22, a23, a24, a25, by simp, a27⟩

/-- RFC 8446 sections 4.1.1 and 4.1.4: an acceptable ClientHello1 without a
share for the group the server selected is answered with HelloRetryRequest,
never rejected, even when it carries shares for other groups. -/
theorem retry_without_share (state : c.state = .Start) (openRead : c.readClosed = false)
    (direction : i.direction = .read) (hello : i.event = .ClientHello)
    (framed : Framed c i) (valid : PeerValid crypto c i)
    (noShare : chosenShare i = none) (accept : acceptError crypto c i = none) :
    step crypto c i = accepted crypto c i .Retry ∧
    (step crypto c i).1.state = .Retry ∧ (step crypto c i).2 = [] := by
  have result := valid_read_step (s := .Negotiated) (by simp [state]) openRead direction
    (by simp [hello]) (by simp [hello]) (by simp [state, hello, nextRead]) framed valid
    accept
  have retry : target c i .Negotiated = .Retry := by
    simp [target, hello, Retrying, state, noShare]
  rw [retry] at result
  refine ⟨result, ?_, ?_⟩ <;> simp [result, accepted, hello]

/-- RFC 8446 sections 4.1.1 and 4.4.2.2: when the offer overlaps the
server's certificate configuration, some chain may be sent, so the
Certificate obligation can be met. -/
theorem overlap_allows_chain
    (overlap : CredentialOverlap crypto fallback credentials signatures certSchemes) :
    ∃ chain, ChainAllowed crypto credentials signatures certSchemes chain := by
  by_cases preferred : ∃ ch ∈ credentials, Preferred crypto signatures certSchemes ch
  · obtain ⟨chain, mem, fits⟩ := preferred
    obtain ⟨scheme, offered, auth⟩ := fits.1
    exact ⟨chain, mem, ⟨scheme, auth, Or.inl offered⟩,
      fun a inChain _ => fits.2 a inChain, fun _ => fits⟩
  · rcases overlap with fits | ⟨_, chain, mem, sha1, scheme, auth⟩
    · exact absurd fits preferred
    · exact ⟨chain, mem, ⟨scheme, auth, Or.inr preferred⟩, sha1,
        fun some => absurd some preferred⟩

/-- RFC 8446 section 4.4.2.2: whenever a configured chain fits the client's
advertisement, the chain sent fits it. -/
theorem sent_chain_fits (valid : WriteValid crypto c i) (certificate : i.event = .Certificate)
    (exists' : ∃ ch ∈ c.credentials, Preferred crypto c.signatures c.certSchemes ch) :
    Preferred crypto c.signatures c.certSchemes i.chain := by
  have payload := valid.2.2.2
  simp only [certificate] at payload
  exact payload.1.2.2.2 exists'

/-- RFC 8446 section 4.4.3: the CertificateVerify algorithm is compatible
with the end-entity key, is one this server signs with (never PKCS #1 v1.5
or SHA-1), and is one the client offered unless no fitting chain exists. -/
theorem verify_scheme_allowed (valid : WriteValid crypto c i)
    (verify : i.event = .CertificateVerify) :
    i.scheme ∈ serverSchemes ∧
    (i.scheme ∈ c.signatures ∨
      ¬∃ ch ∈ c.credentials, Preferred crypto c.signatures c.certSchemes ch) := by
  have payload := valid.2.2.2
  simp only [verify] at payload
  obtain ⟨⟨⟨_, _, _, member, _⟩, offered⟩, _⟩ := payload
  exact ⟨member, offered⟩

/-- RFC 8446 section 4.4.1: after a HelloRetryRequest the transcript starts
with message_hash of ClientHello1. -/
theorem retry_transcript (hello : i.event = .ClientHello) :
    (accepted crypto c i .Retry).1.transcript =
      messageHash crypto (handshakeBytes 1 i.body) := by
  simp [accepted, hello]

/-- RFC 8446 sections 4.2.8.2 and 7.4.2: an unusable client share aborts
with illegal_parameter (section 6.2: a field inconsistent with others). -/
theorem unusable_share_rejected (active : c.state ≠ .Closed ∧ c.state ≠ .Failed)
    (openRead : c.readClosed = false) (direction : i.direction = .read)
    (hello : i.event = .ClientHello) (edge : nextRead c.state i.event = some s)
    (framed : Framed c i) (valid : PeerValid crypto c i)
    (negotiable : Negotiable crypto i)
    (named : ¬RefusesName i) (common : ¬ProtocolMismatch i)
    (computed : ServerComputed crypto c i) (bad : ¬SecretValid crypto c i) :
    step crypto c i = fail c i .illegalParameter := by
  have reject : acceptError crypto c i = some .illegalParameter := by
    unfold acceptError
    rw [ite_eq_right (not_not_intro hello), ite_eq_right (not_not_intro negotiable),
      ite_eq_right named, ite_eq_right common, ite_eq_right (not_not_intro computed),
      ite_eq_left bad]
  exact valid_read_rejected active openRead direction (by simp [hello]) (by simp [hello])
    edge framed valid reject

/-- RFC 8446 section 7.4.2: an all-zero X25519 shared secret aborts with
illegal_parameter. -/
theorem zero_secret_rejected (active : c.state ≠ .Closed ∧ c.state ≠ .Failed)
    (openRead : c.readClosed = false) (direction : i.direction = .read)
    (hello : i.event = .ClientHello) (edge : nextRead c.state i.event = some s)
    (framed : Framed c i) (valid : PeerValid crypto c i)
    (negotiable : Negotiable crypto i)
    (named : ¬RefusesName i) (common : ¬ProtocolMismatch i)
    (computed : ServerComputed crypto c i) (proceeding : ¬Retrying c i)
    (share : chosenShare i = some sh) (x25519 : i.group = 29)
    (zero : i.shared = List.replicate 32 0) :
    step crypto c i = fail c i .illegalParameter :=
  unusable_share_rejected active openRead direction hello edge framed valid negotiable named
    common computed fun secret => (secret proceeding sh share).2.1 x25519 zero

/-- RFC 8446 section 4.2.8.2: a secp256r1 share that is not a valid point
aborts the handshake with illegal_parameter. -/
theorem invalid_point_rejected (active : c.state ≠ .Closed ∧ c.state ≠ .Failed)
    (openRead : c.readClosed = false) (direction : i.direction = .read)
    (hello : i.event = .ClientHello) (edge : nextRead c.state i.event = some s)
    (framed : Framed c i) (valid : PeerValid crypto c i)
    (negotiable : Negotiable crypto i)
    (named : ¬RefusesName i) (common : ¬ProtocolMismatch i)
    (computed : ServerComputed crypto c i) (proceeding : ¬Retrying c i)
    (share : chosenShare i = some sh) (p256 : i.group = 23)
    (invalid : ¬crypto.pointValid sh.exchange) :
    step crypto c i = fail c i .illegalParameter :=
  unusable_share_rejected active openRead direction hello edge framed valid negotiable named
    common computed fun secret => invalid ((secret proceeding sh share).2.2 p256)

/-- RFC 8446 section 4.2.8.2: a selected share with the wrong encoding for
its group aborts with illegal_parameter, while shares for other groups are
checked only under `checkShares` (section 4.2.8, "Servers MAY check"). -/
theorem malformed_selected_share_rejected (active : c.state ≠ .Closed ∧ c.state ≠ .Failed)
    (openRead : c.readClosed = false) (direction : i.direction = .read)
    (hello : i.event = .ClientHello) (edge : nextRead c.state i.event = some s)
    (framed : Framed c i) (valid : PeerValid crypto c i)
    (negotiable : Negotiable crypto i)
    (named : ¬RefusesName i) (common : ¬ProtocolMismatch i)
    (computed : ServerComputed crypto c i) (proceeding : ¬Retrying c i)
    (share : chosenShare i = some sh) (malformed : ¬ShareForm i.group sh.exchange) :
    step crypto c i = fail c i .illegalParameter :=
  unusable_share_rejected active openRead direction hello edge framed valid negotiable named
    common computed fun secret => malformed (secret proceeding sh share).1

/-- RFC 6066 section 3: the unrecognized_name abort is only for a name the
server does not recognize. A ClientHello whose host name the server is
configured for, or holds its own chains for, never gets it. -/
theorem recognized_name_not_refused (name : requestedName i = some n)
    (known : i.recognizes n = true ∨ i.policy (some n) ≠ i.policy none) :
    ¬RefusesName i := by
  rintro ⟨_, n', same, unknown, default⟩
  rw [name] at same
  cases same
  rcases known with k | k
  · simp [k] at unknown
  · exact k default

/-- RFC 7301 section 3.2: a valid ClientHello whose advertised protocols the
server supports none of aborts with no_application_protocol. -/
theorem protocol_mismatch_rejected (active : c.state ≠ .Closed ∧ c.state ≠ .Failed)
    (openRead : c.readClosed = false) (direction : i.direction = .read)
    (hello : i.event = .ClientHello) (edge : nextRead c.state i.event = some s)
    (framed : Framed c i) (valid : PeerValid crypto c i)
    (negotiable : Negotiable crypto i) (named : ¬RefusesName i)
    (mismatch : ProtocolMismatch i) :
    step crypto c i = fail c i .noApplicationProtocol := by
  have reject : acceptError crypto c i = some .noApplicationProtocol := by
    unfold acceptError
    rw [ite_eq_right (not_not_intro hello), ite_eq_right (not_not_intro negotiable),
      ite_eq_right named, ite_eq_left mismatch]
  exact valid_read_rejected active openRead direction (by simp [hello]) (by simp [hello])
    edge framed valid reject

/-- RFC 7301 sections 3.1 and 3.2 and RFC 8446 section 4.2: an accepted
ClientHello fixes a protocol the client advertised and the server supports,
or none; EncryptedExtensions then carries exactly that selection. -/
theorem selected_protocol_offered (computed : ServerComputed crypto c i)
    (selected : i.protocol = some p) :
    p ∈ requestedProtocols i ∧ p ∈ i.serverProtocols :=
  computed.2.2.1 p selected

theorem encrypted_extensions_carry_protocol (valid : WriteValid crypto c i)
    (ee : i.event = .EncryptedExtensions) :
    EncryptedExtensionsBody c.ackName c.protocol i.body := by
  have payload := valid.2.2.2
  simp only [ee] at payload
  exact payload

/-- RFC 8446 section 4.1.1: a valid ClientHello whose offer does not overlap
the server's configuration aborts with handshake_failure or
insufficient_security. -/
theorem no_overlap_rejected (active : c.state ≠ .Closed ∧ c.state ≠ .Failed)
    (openRead : c.readClosed = false) (direction : i.direction = .read)
    (hello : i.event = .ClientHello) (edge : nextRead c.state i.event = some s)
    (framed : Framed c i) (valid : PeerValid crypto c i)
    (disjoint : ¬Negotiable crypto i) :
    step crypto c i = fail c i (noOverlap i.choices) := by
  have reject : acceptError crypto c i = some (noOverlap i.choices) := by
    unfold acceptError
    rw [ite_eq_right (not_not_intro hello), ite_eq_left disjoint]
  exact valid_read_rejected active openRead direction (by simp [hello]) (by simp [hello])
    edge framed valid reject

/-- RFC 8446 Appendix D.4: when the client's session ID is not empty, the
server's first handshake message is immediately followed by
change_cipher_spec. -/
theorem compatibility_ccs_sent (hello : c.hello = some h) (session : h.session ≠ [])
    (first : i.event = .HelloRetryRequest ∨ (i.event = .ServerHello ∧ c.retried = false))
    (valid : WriteValid crypto c i) :
    (accepted crypto c i s).2.take 2 = [.Write .initial (handshakeBytes 2 i.body), .SendCcs] := by
  have payload := valid.2.2.2
  rcases first with retry | ⟨server, notRetried⟩
  · simp only [retry] at payload
    obtain ⟨h', same, _, ccs⟩ := payload
    rw [hello] at same
    cases same
    simp [accepted, retry, ccsOutput, ccs session]
  · simp only [server] at payload
    obtain ⟨h', same, _, _, _, _, ccs⟩ := payload
    rw [hello] at same
    cases same
    simp [accepted, server, ccsOutput, ccs notRetried session]

/-! Received Finished and key updates. -/

/-- RFC 8446 section 5.1: every accepted key changing message ends at a
record boundary. -/
theorem key_changes_at_boundaries (framed : Framed c i)
    (changes : NeedsBoundary i.event) : i.boundary = true :=
  framed.1 changes

/-- RFC 8446 section 4.4.4: acceptance of the client Finished requires its
exact transcript authenticator, length and handshake protection epoch. -/
theorem peer_finished_authenticated (finished : i.event = .Finished)
    (framed : Framed c i) (valid : PeerValid crypto c i) :
    i.epoch = .handshake ∧ i.boundary = true ∧
    i.body.length = 32 ∧ i.body = verifyData crypto c.clientHandshake c.transcript := by
  have epoch := framed.2
  have boundary := key_changes_at_boundaries framed (by simp [NeedsBoundary, finished])
  have authenticator := valid.2
  simp only [EpochValid, finished] at epoch
  simp only [finished] at authenticator
  exact ⟨epoch, boundary, authenticator⟩

/-- RFC 8446 sections 4 through 6: a received message that does not abort
the connection has passed the message specific rules. -/
theorem successful_read_valid (active : c.state ≠ .Closed ∧ c.state ≠ .Failed)
    (openRead : c.readClosed = false) (direction : i.direction = .read)
    (notLocal : i.event ≠ .Idle ∧ i.event ≠ .Close ∧ i.event ≠ .InternalFailure)
    (notAlert : i.event ≠ .Fatal ∧ i.event ≠ .Invalid ∧ i.event ≠ .PeerClose ∧
      i.event ≠ .UserCanceled)
    (success : (step crypto c i).1.state ≠ .Failed) :
    PeerValid crypto c i := by
  refine Classical.byContradiction fun invalid => success ?_
  have notWrite : ¬i.direction = .write := by simp [direction]
  have live : ¬(c.state = .Closed ∨ c.state = .Failed) := by simp [active.1, active.2]
  have notClosed : ¬c.readClosed = true := by simp [openRead]
  unfold step
  rw [ite_eq_right live, ite_eq_right notLocal.1, ite_eq_right notLocal.2.1, ite_eq_right notLocal.2.2,
    ite_eq_right notWrite, ite_eq_right notClosed, ite_eq_right notAlert.1, ite_eq_right notAlert.2.1,
    ite_eq_right notAlert.2.2.1, ite_eq_right notAlert.2.2.2]
  cases edge : nextRead c.state i.event with
  | none => exact fail_state c i _
  | some s =>
    dsimp only
    by_cases framed : ¬Framed c i
    · rw [ite_eq_left framed]; exact fail_state c i _
    · rw [ite_eq_right framed, ite_eq_left invalid]; exact fail_state c i _

/-- RFC 8446 section 4.4.4: a client Finished that does not abort the
connection has passed the transcript check. -/
theorem successful_finished_authenticated (state : c.state = .WaitFinished)
    (openRead : c.readClosed = false) (direction : i.direction = .read)
    (finished : i.event = .Finished)
    (success : (step crypto c i).1.state ≠ .Failed) :
    i.body = verifyData crypto c.clientHandshake c.transcript := by
  have valid := successful_read_valid (by simp [state]) openRead direction
    (by simp [finished]) (by simp [finished]) success
  have payload := valid.2
  simp only [finished] at payload
  exact payload.2

/-- RFC 8446 section 5.1: key changing messages end at actual record
boundaries, not merely at a caller supplied message boundary. -/
theorem reassembled_key_boundary (assembly : Reassembly epoch records messages)
    (split : messages = before ++ i :: after) (framed : Framed c i)
    (changes : NeedsBoundary i.event) :
    RecordBoundary records ((before.flatMap inputBytes).length + (inputBytes i).length) :=
  (assembly.2.2.2 before i after split).mp (key_changes_at_boundaries framed changes)

/-- RFC 8446 sections 4.6.3 and 7.2: reading KeyUpdate advances only the
read secret and latches a requested response. -/
theorem received_update_is_directional (event : i.event = .KeyUpdate)
    (direction : i.direction = .read) (request : i.body = [1]) :
    (accepted crypto c i .Connected).1.write = c.write ∧
    (accepted crypto c i .Connected).1.read = c.read.map (updatedTraffic crypto) ∧
    (accepted crypto c i .Connected).1.responsePending = true := by
  simp [accepted, event, direction, request, appendTranscript, messageKind]

/-- RFC 8446 section 4.6.3: a pending response blocks application writes. -/
theorem pending_response_blocks_application (pending : c.responsePending = true) :
    ¬CanSendApplication c := by
  simp [CanSendApplication, pending]

/-- RFC 8446 section 4.6.3: a KeyUpdate is protected with the old write key
and only then installs the next generation, leaving the read key unchanged.
Only update_not_requested discharges a pending response. -/
theorem update_write_order (event : i.event = .KeyUpdate)
    (direction : i.direction = .write) (write : c.write = some key) :
    (accepted crypto c i s).2 =
      [.Write key.epoch (handshakeBytes 24 i.body), .Install .write (updatedTraffic crypto key)] ∧
    (accepted crypto c i s).1.read = c.read ∧
    (accepted crypto c i s).1.write = some (updatedTraffic crypto key) ∧
    (accepted crypto c i s).1.responsePending =
      (if i.body = [0] then false else c.responsePending) := by
  simp [accepted, event, direction, write, appendTranscript, messageKind]

/-- RFC 8446 sections 5.3 and 7.2: a key update advances its generation,
resets its sequence and derives its new secret from the old one. -/
theorem update_resets_sequence (epoch : key.epoch = .application n) :
    (updatedTraffic crypto key).epoch = .application (n + 1) ∧
    (updatedTraffic crypto key).sequence = 0 ∧
    (updatedTraffic crypto key).secret = nextSecret crypto key.secret := by
  simp [updatedTraffic, epoch, traffic]

/-- RFC 8446 section 7.1: HKDF-Expand-Label is HKDF-Expand over HkdfLabel,
whose label carries the "tls13 " prefix. -/
theorem expand_label_structure :
    expandLabel crypto secret label context length =
      hkdfExpand crypto secret
        (networkBytes 2 length ++ vector 1 ("tls13 ".toUTF8.toList ++ label) ++
          vector 1 context) length := rfl

/-! Local writes never blame the peer. -/

theorem accepted_phase : (accepted crypto c i s).1.state = s := by
  unfold accepted
  cases i.event <;> simp only [appendTranscript] <;> (repeat' split) <;> rfl

theorem accepted_flags :
    (accepted crypto c i s).1.readClosed = c.readClosed ∧
    (accepted crypto c i s).1.writeClosed = c.writeClosed := by
  unfold accepted
  cases i.event <;> simp only [appendTranscript] <;> (repeat' split) <;> exact ⟨rfl, rfl⟩

theorem accepted_no_alert : Output.SendAlert a ∉ (accepted crypto c i s).2 := by
  unfold accepted
  cases i.event <;> simp only [ccsOutput] <;> (repeat' split) <;> simp

theorem accepted_data (h : Output.WriteData e b ∈ (accepted crypto c i s).2) :
    i.event = .Application ∧ i.direction = .write := by
  unfold accepted at h
  cases event : i.event <;> simp only [event, ccsOutput] at h <;>
    (repeat' split at h) <;> cases dir : i.direction <;> simp_all

theorem nextWrite_live (edge : nextWrite st e = some s) : s ≠ .Closed ∧ s ≠ .Failed := by
  cases st <;> cases e <;> simp [nextWrite] at edge <;> subst edge <;> simp

/-- The possible results of one step, read off the definition of step. -/
inductive Shape (crypto : Crypto) (c : Connection) (i : Input) :
    Connection × List Output → Prop where
  | same : Shape crypto c i (c, [])
  | refused : Shape crypto c i (c, [.Refused])
  | fail (alert : Alert) (dir : i.direction = .read ∨ i.event = .InternalFailure) :
      Shape crypto c i (fail c i alert)
  | fatal (dir : i.direction = .read) : Shape crypto c i (abort c, [.Failed])
  | close (outputs : List Output) (h : outputs = [] ∨ outputs = [.SendClose])
      (ev : i.event = .Close) : Shape crypto c i (closeDirection c .write, outputs)
  | peerClose (dir : i.direction = .read) :
      Shape crypto c i (closeDirection c .read, [.EndOfData])
  | canceled (dir : i.direction = .read) :
      Shape crypto c i (closeDirection c .read, [.Canceled])
  | write (s : State) (dir : i.direction = .write) (edge : nextWrite c.state i.event = some s)
      (valid : WriteValid crypto c i) : Shape crypto c i (accepted crypto c i s)
  | read (s : State) (dir : i.direction = .read) (edge : nextRead c.state i.event = some s)
      (valid : PeerValid crypto c i) (accept : acceptError crypto c i = none) :
      Shape crypto c i (accepted crypto c i (target c i s))

theorem step_shape : Shape crypto c i (step crypto c i) := by
  unfold step
  by_cases terminal : c.state = .Closed ∨ c.state = .Failed
  · rw [ite_eq_left terminal]; exact .same
  rw [ite_eq_right terminal]
  by_cases idle : i.event = .Idle
  · rw [ite_eq_left idle]; exact .same
  rw [ite_eq_right idle]
  by_cases close : i.event = .Close
  · rw [ite_eq_left close]
    exact .close _ (by by_cases w : c.writeClosed = true <;> simp [w]) close
  rw [ite_eq_right close]
  by_cases internal : i.event = .InternalFailure
  · rw [ite_eq_left internal]; exact .fail _ (Or.inr internal)
  rw [ite_eq_right internal]
  by_cases direction : i.direction = .write
  · rw [ite_eq_left direction]
    cases edge : nextWrite c.state i.event with
    | none => exact .refused
    | some s =>
      dsimp only
      by_cases valid : WriteValid crypto c i
      · rw [ite_eq_left valid]; exact .write s direction edge valid
      · rw [ite_eq_right valid]; exact .refused
  rw [ite_eq_right direction]
  have read : i.direction = .read := by cases h : i.direction <;> simp_all
  by_cases closed : c.readClosed = true
  · rw [ite_eq_left closed]; exact .same
  rw [ite_eq_right closed]
  by_cases fatal : i.event = .Fatal
  · rw [ite_eq_left fatal]; exact .fatal read
  rw [ite_eq_right fatal]
  by_cases invalid : i.event = .Invalid
  · rw [ite_eq_left invalid]; exact .fail _ (Or.inl read)
  rw [ite_eq_right invalid]
  by_cases peerClose : i.event = .PeerClose
  · rw [ite_eq_left peerClose]; exact .peerClose read
  rw [ite_eq_right peerClose]
  by_cases canceled : i.event = .UserCanceled
  · rw [ite_eq_left canceled]; exact .canceled read
  rw [ite_eq_right canceled]
  cases edge : nextRead c.state i.event with
  | none => exact .fail _ (Or.inl read)
  | some s =>
    dsimp only
    by_cases framed : ¬Framed c i
    · rw [ite_eq_left framed]; exact .fail _ (Or.inl read)
    rw [ite_eq_right framed]
    by_cases invalidPeer : ¬PeerValid crypto c i
    · rw [ite_eq_left invalidPeer]; exact .fail _ (Or.inl read)
    rw [ite_eq_right invalidPeer]
    cases accept : acceptError crypto c i with
    | some alert => exact .fail _ (Or.inl read)
    | none => exact .read s read edge (by simpa using invalidPeer) accept

/-- RFC 8446 sections 6.1 and 6.2: no local write, valid or not, sends an
alert or fails the connection. Only a received event or an internal fault
can abort. -/
theorem write_never_fails (live : c.state ≠ .Failed) (direction : i.direction = .write)
    (notInternal : i.event ≠ .InternalFailure) :
    (step crypto c i).1.state ≠ .Failed ∧ ∀ a, Output.SendAlert a ∉ (step crypto c i).2 := by
  have shape := step_shape (crypto := crypto) (c := c) (i := i)
  generalize step crypto c i = r at shape ⊢
  cases shape with
  | same => simp [live]
  | refused => simp [live]
  | fail _ dir => simp_all
  | fatal dir => simp_all
  | close outputs h =>
    constructor
    · rcases close_state c .write with h' | h' <;> simp [h', live]
    · rcases h with h | h <;> simp [h]
  | peerClose =>
    constructor
    · rcases close_state c .read with h' | h' <;> simp [h', live]
    · simp
  | canceled dir => simp_all
  | write s _ edge _ =>
    exact ⟨by rw [accepted_phase]; exact (nextWrite_live edge).2, fun _ => accepted_no_alert⟩
  | read _ dir => simp_all

/-- RFC 8446 sections 6 and 6.2: every abort comes from a received event or
an internal fault, never from a server write. -/
theorem failure_cause (live : c.state ≠ .Failed)
    (failed : (step crypto c i).1.state = .Failed) :
    i.event = .InternalFailure ∨ i.direction = .read := by
  by_cases internal : i.event = .InternalFailure
  · exact Or.inl internal
  · cases direction : i.direction with
    | read => exact Or.inr rfl
    | write => exact absurd failed (write_never_fails live direction internal).1

/-! Update responses precede application data. -/

def Responded (outputs : List Output) : Prop :=
  ∃ epoch, Output.Write epoch (handshakeBytes 24 [0]) ∈ outputs

theorem accepted_pending (pending : c.responsePending = true)
    (hasKey : i.event = .KeyUpdate → i.direction = .write → c.write ≠ none) :
    (accepted crypto c i s).1.responsePending = true ∨ Responded (accepted crypto c i s).2 := by
  by_cases update : i.event = .KeyUpdate
  · cases direction : i.direction with
    | read =>
      left
      simp [accepted, update, direction, pending]
    | write =>
      by_cases response : i.body = [0]
      · cases write : c.write with
        | none => exact absurd write (hasKey update direction)
        | some key =>
          right
          exact ⟨key.epoch, by simp [accepted, update, direction, write, response]⟩
      · left
        simp [accepted, update, direction, response, pending]
  · left
    unfold accepted
    cases event : i.event <;> simp only [appendTranscript, messageKind] <;>
      (repeat' split) <;> simp_all

/-- RFC 8446 sections 4.6.3 and 6: each step preserves the response
obligation, transmits the response, or aborts. -/
theorem step_pending (pending : c.responsePending = true) :
    (step crypto c i).1.responsePending = true ∨
    (step crypto c i).1.state = .Failed ∨ Responded (step crypto c i).2 := by
  have shape := step_shape (crypto := crypto) (c := c) (i := i)
  generalize step crypto c i = r at shape ⊢
  cases shape with
  | same => exact Or.inl pending
  | refused => exact Or.inl pending
  | fail => exact Or.inr (Or.inl (fail_state _ _ _))
  | fatal => exact Or.inr (Or.inl rfl)
  | close => exact Or.inl ((close_responsePending _ _).trans pending)
  | peerClose => exact Or.inl ((close_responsePending _ _).trans pending)
  | canceled => exact Or.inl ((close_responsePending _ _).trans pending)
  | write s dir _ valid =>
    have hasKey : i.event = .KeyUpdate → i.direction = .write → c.write ≠ none := by
      intro update _
      have payload := valid.2.2.2
      simp only [update] at payload
      obtain ⟨_, key, _, write, _⟩ := payload
      simp [write]
    rcases accepted_pending (crypto := crypto) (s := s) pending hasKey with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  | read s dir =>
    have hasKey : i.event = .KeyUpdate → i.direction = .write → c.write ≠ none := by
      intro _ write; simp [dir] at write
    rcases accepted_pending (crypto := crypto) (s := target c i s) pending hasKey with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

/-- Only a valid application write emits application data. -/
theorem data_needs_valid (h : Output.WriteData e b ∈ (step crypto c i).2) :
    WriteValid crypto c i ∧ i.event = .Application := by
  have shape := step_shape (crypto := crypto) (c := c) (i := i)
  generalize step crypto c i = r at shape h
  cases shape with
  | same => simp at h
  | refused => simp at h
  | fail => simp only [fail] at h; split at h <;> simp at h
  | fatal => simp at h
  | close outputs hs => rcases hs with hs | hs <;> simp [hs] at h
  | peerClose => simp at h
  | canceled => simp at h
  | write s dir _ valid => exact ⟨valid, (accepted_data h).1⟩
  | read s dir =>
    have d := (accepted_data h).2
    simp [dir] at d

/-- RFC 8446 section 4.6.3: when the peer requests an update, the server
sends KeyUpdate with update_not_requested before its next application data
record. This holds over every run, with no fairness assumption. -/
theorem response_precedes_application (run : Run crypto)
    (pending : (run.connection n).responsePending = true) (order : n ≤ m)
    (data : Output.WriteData e b ∈ run.output m) :
    ∃ k, n ≤ k ∧ k ≤ m ∧ Responded (run.output k) := by
  classical
  refine Classical.byContradiction fun none => ?_
  have silent : ∀ k, n ≤ k → k ≤ m → ¬Responded (run.output k) :=
    fun k lo hi r => none ⟨k, lo, hi, r⟩
  have follows (k : Nat) : step crypto (run.connection k) (run.input k) =
      (run.connection (k + 1), run.output k) := run.follows k
  have invariant : ∀ j, n + j ≤ m →
      (run.connection (n + j)).responsePending = true ∨
      (run.connection (n + j)).state = .Failed := by
    intro j
    induction j with
    | zero => intro _; exact Or.inl pending
    | succ j ih =>
      intro bound
      rcases ih (by omega) with still | failed
      · have outcome := step_pending (crypto := crypto) (i := run.input (n + j)) still
        rw [follows] at outcome
        rcases outcome with remains | failure | reply
        · exact Or.inl remains
        · exact Or.inr failure
        · exact absurd reply (silent (n + j) (by omega) (by omega))
      · have same := terminal_absorbs (crypto := crypto) (i := run.input (n + j))
          (Or.inr failed)
        rw [follows] at same
        have : run.connection (n + j + 1) = run.connection (n + j) := congrArg Prod.fst same
        exact Or.inr (by rw [show n + (j + 1) = n + j + 1 by omega, this]; exact failed)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le order
  rcases invariant j (Nat.le_refl _) with still | failed
  · have outputs := follows (n + j)
    have same : run.output (n + j) = (step crypto (run.connection (n + j)) (run.input (n + j))).2 := by
      rw [outputs]
    rw [same] at data
    have valid := (data_needs_valid data)
    have payload := valid.1.2.2.2
    simp only [valid.2] at payload
    simp [payload.2.1] at still
  · have same := terminal_absorbs (crypto := crypto) (i := run.input (n + j)) (Or.inr failed)
    rw [follows] at same
    have empty : run.output (n + j) = [] := congrArg Prod.snd same
    simp [empty] at data

/-! Record layer. -/

/-- RFC 8446 section 5.3: a read sequence is strictly increased and never
wraps; the bound is the sixty four bit width, not the sender's limit. -/
theorem sequence_does_not_wrap (key : Traffic) (usable : ReadUsable key) :
    key.sequence < key.sequence + 1 ∧ key.sequence + 1 ≤ 2 ^ 64 := by
  unfold ReadUsable at usable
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
another record. The caller must rekey or close. -/
theorem exhausted_write_rejected (openWrite : s.closed = false) (healthy : s.failed = false)
    (present : s.key = some key) (content : ContentError true s kind body = none)
    (exhausted : ¬WriteUsable budget key kind) :
    sendRecord crypto budget s kind body padding = .rekey := by
  have notCcs : kind ≠ 20 := by
    rintro rfl
    simp only [ContentError] at content
    split at content <;> simp at content
  simp [sendRecord, openWrite, healthy, present, content, exhausted, notCcs]

/-- RFC 8446 section 5 and Appendix D.4: the compatibility change_cipher_spec
goes out as an unprotected record holding the single byte 0x01, whether or
not a write key is installed, and leaves the key and its sequence number
unchanged. -/
theorem sendRecord_ccs (openWrite : s.closed = false) (healthy : s.failed = false)
    (window : SendCcsWindow s.phase) (whole : s.partialHandshake = false) :
    sendRecord crypto budget s 20 [1] [] = .sent ⟨20, 0x0303, [1]⟩ s := by
  simp [sendRecord, openWrite, healthy, window, whole]

/-- RFC 8446 section 4.2.10: while early data is skipped, a record that
fails deprotection under the handshake key is discarded within the budget. -/
theorem early_record_skipped (openRead : s.closed = false) (healthy : s.failed = false)
    (keyPresent : s.key = some key) (kind : r.kind = 23)
    (length : r.fragment.length ≤ 16640) (usable : ReadUsable key)
    (skipping : s.skipEarly = some budget) (within : earlyCost r ≤ budget)
    (fails : crypto.openRecord (trafficKey crypto key) (nonce crypto key)
      (recordHeader r) r.fragment = none) :
    receiveRecord crypto s r = .discarded { s with skipEarly := some (budget - earlyCost r) } := by
  simp [receiveRecord, openRead, healthy, keyPresent, kind, Nat.not_lt_of_ge length,
    usable, fails, skipping, within, skipEarlyRecord]

/-- RFC 8446 sections 4.2.10, 4.6.1 and 5.2: beyond the early data budget a
record that fails deprotection terminates the connection, with
unexpected_message (the section 4.6.1 SHOULD) or bad_record_mac (section
5.2). -/
theorem early_excess_terminates (openRead : s.closed = false) (healthy : s.failed = false)
    (keyPresent : s.key = some key) (kind : r.kind = 23)
    (length : r.fragment.length ≤ 16640) (usable : ReadUsable key)
    (skipping : s.skipEarly = some budget) (beyond : budget < earlyCost r)
    (fails : crypto.openRecord (trafficKey crypto key) (nonce crypto key)
      (recordHeader r) r.fragment = none) :
    receiveRecord crypto s r =
      recordFailure s (if s.terminateEarly then .unexpectedMessage else .badRecordMac) := by
  cases t : s.terminateEarly <;>
  simp [receiveRecord, openRead, healthy, keyPresent, kind, Nat.not_lt_of_ge length,
    usable, fails, skipping, skipEarlyRecord, Nat.not_le_of_gt beyond, t]

/-- RFC 8446 sections 4.2.10, 5.2 and 6.2: after a HelloRetryRequest,
application_data records before the second ClientHello are skipped within
the budget, up to the TLSCiphertext limit of 2^14 + 256 octets. -/
theorem early_record_skipped_before_retry (openRead : s.closed = false)
    (healthy : s.failed = false) (keyAbsent : s.key = none) (kind : r.kind = 23)
    (length : r.fragment.length ≤ 16640)
    (skipping : s.skipEarly = some budget) (within : earlyCost r ≤ budget) :
    receiveRecord crypto s r = .discarded { s with skipEarly := some (budget - earlyCost r) } := by
  simp [receiveRecord, openRead, healthy, keyAbsent, kind, Nat.not_lt_of_ge length,
    skipping, within, skipEarlyRecord]

/-- RFC 8446 sections 4.2.10 and 5: after a HelloRetryRequest, an
application_data record beyond the early data budget terminates the
connection with unexpected_message. -/
theorem early_excess_before_retry_terminates (openRead : s.closed = false)
    (healthy : s.failed = false) (keyAbsent : s.key = none) (kind : r.kind = 23)
    (length : r.fragment.length ≤ 16640)
    (skipping : s.skipEarly = some budget) (beyond : budget < earlyCost r) :
    receiveRecord crypto s r = recordFailure s .unexpectedMessage := by
  cases t : s.terminateEarly <;>
  simp [receiveRecord, openRead, healthy, keyAbsent, kind, Nat.not_lt_of_ge length,
    skipping, skipEarlyRecord, Nat.not_le_of_gt beyond, t]

/-- RFC 8446 sections 5.2 and 6.2: when early data is not being skipped, a
deprotection failure returns no content and discards its key. -/
theorem bad_mac_aborts (openRead : s.closed = false) (healthy : s.failed = false)
    (keyPresent : s.key = some key) (kind : r.kind = 23)
    (length : r.fragment.length ≤ 16640) (usable : ReadUsable key)
    (notSkipping : s.skipEarly = none)
    (badMac : crypto.openRecord (trafficKey crypto key) (nonce crypto key)
      (recordHeader r) r.fragment = none) :
    receiveRecord crypto s r =
      .error .badRecordMac { s with key := none, failed := true, closed := true } := by
  simp [receiveRecord, openRead, healthy, keyPresent, kind, Nat.not_lt_of_ge length,
    usable, badMac, notSkipping, recordFailure]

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
  simp only [present] at content
  repeat' split at content
  all_goals first
    | (simp [recordFailure] at content)
    | (simp only [skipEarlyRecord] at content
       split at content
       · simp at content
       · split at content <;> simp [recordFailure] at content
       done)
    | (simp only [skipEarlyRecord] at content
       split at content
       · simp at content
       · simp [recordFailure] at content
       done)
    | cases content
    | skip
  have same := delivered_state content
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

/-! Handshake liveness. -/

theorem nextWrite_remaining (edge : nextWrite st e = some s) :
    remaining s ≤ remaining st := by
  cases st <;> cases e <;> simp [nextWrite] at edge <;> subst edge <;> decide

theorem target_remaining (edge : nextRead c.state i.event = some s) :
    remaining (target c i s) ≤ remaining c.state := by
  unfold target
  split
  · rename_i h
    rw [h.2.1]
    decide
  · cases state : c.state <;> cases event : i.event <;>
      simp [state, event, nextRead] at edge <;> subst edge <;> decide

/-- RFC 8446 section 6.1: directional closure cannot restart a handshake. -/
theorem close_remaining (c : Connection) (direction : Direction) :
    remaining (closeDirection c direction).state ≤ remaining c.state := by
  rcases close_state c direction with h | h <;> rw [h]
  · simp [remaining]
  · exact Nat.le_refl _

/-- RFC 8446 Appendix A.2 and section 6: no event raises the rank. -/
theorem step_remaining :
    remaining (step crypto c i).1.state ≤ remaining c.state := by
  have shape := step_shape (crypto := crypto) (c := c) (i := i)
  generalize step crypto c i = r at shape ⊢
  cases shape with
  | same => exact Nat.le_refl _
  | refused => exact Nat.le_refl _
  | fail => rw [fail_state]; exact Nat.zero_le _
  | fatal => simp [abort, remaining]
  | close => exact close_remaining _ _
  | peerClose => exact close_remaining _ _
  | canceled => exact close_remaining _ _
  | write s _ edge => rw [accepted_phase]; exact nextWrite_remaining edge
  | read s _ edge => rw [accepted_phase]; exact target_remaining edge

/-- RFC 8446 Appendix A.2: the rank cannot increase along a run. -/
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

theorem remaining_injective (same : remaining a = remaining b) (positive : 0 < remaining a) :
    a = b := by
  cases a <;> cases b <;> simp_all [remaining]

theorem due_cover (positive : 0 < remaining st) :
    (∃ e, ServerDue st = some e) ∨ (∃ e, PeerDue st = some e) := by
  cases st <;> simp_all [remaining, ServerDue, PeerDue]

theorem server_due_strict (due : ServerDue st = some e) :
    ∃ s, nextWrite st e = some s ∧ remaining s < remaining st := by
  cases st <;> simp [ServerDue] at due <;> subst due <;> simp [nextWrite, remaining]

theorem peer_due_strict (due : PeerDue c.state = some i.event)
    (edge : nextRead c.state i.event = some s) :
    remaining (target c i s) < remaining c.state := by
  unfold target
  split
  · rename_i h
    rw [h.2.1]
    decide
  · cases state : c.state <;> rw [state] at due edge <;> simp [PeerDue] at due <;>
      rw [← due] at edge <;> simp [nextRead] at edge <;> subst edge <;> decide

theorem server_due_live (due : ServerDue st = some e) :
    st ≠ .Closed ∧ st ≠ .Failed ∧ e ≠ .Idle ∧ e ≠ .Close ∧ e ≠ .InternalFailure := by
  cases st <;> simp [ServerDue] at due <;> subst due <;> simp

theorem peer_due_live (due : PeerDue st = some e) :
    st ≠ .Closed ∧ st ≠ .Failed ∧ (e ≠ .Idle ∧ e ≠ .Close ∧ e ≠ .InternalFailure) ∧
    (e ≠ .Fatal ∧ e ≠ .Invalid ∧ e ≠ .PeerClose ∧ e ≠ .UserCanceled) ∧
    ∃ s, nextRead st e = some s := by
  cases st <;> simp [PeerDue] at due <;> subst due <;> simp [nextRead]

/-- A valid due server write strictly lowers the rank. -/
theorem server_sends_strict (run : Run crypto) (sends : ServerSends crypto run m) :
    remaining (run.connection (m + 1)).state < remaining (run.connection m).state := by
  obtain ⟨e, due, event, direction, valid⟩ := sends
  obtain ⟨s, edge, smaller⟩ := server_due_strict due
  obtain ⟨notClosed, notFailed, notIdle, notClose, notInternal⟩ := server_due_live due
  rw [← event] at edge notIdle notClose notInternal
  have result := valid_write_step (crypto := crypto) ⟨notClosed, notFailed⟩ direction
    ⟨notIdle, notClose, notInternal⟩ edge valid
  have follows := run.follows m
  change step crypto (run.connection m) (run.input m) = _ at follows
  rw [result] at follows
  have reached := congrArg (fun p => p.1.state) follows
  simp only [accepted_phase] at reached
  rw [← reached]
  exact smaller

theorem peer_due_positive (due : PeerDue st = some e) : 0 < remaining st := by
  cases st <;> simp_all [PeerDue, remaining]

/-- A valid due client message strictly lowers the rank, whether the server
continues or aborts. -/
theorem peer_sends_strict (run : Run crypto) (sends : PeerSends crypto run m) :
    remaining (run.connection (m + 1)).state < remaining (run.connection m).state := by
  obtain ⟨e, due, event, direction, openRead, framed, valid, _⟩ := sends
  obtain ⟨notClosed, notFailed, notLocal, notAlert, s, edge⟩ := peer_due_live due
  rw [← event] at due edge notLocal notAlert
  have follows := run.follows m
  change step crypto (run.connection m) (run.input m) = _ at follows
  cases accept : acceptError crypto (run.connection m) (run.input m) with
  | some alert =>
    have result := valid_read_rejected (crypto := crypto) ⟨notClosed, notFailed⟩ openRead
      direction notLocal notAlert edge framed valid accept
    rw [result] at follows
    have reached := congrArg (fun p => p.1.state) follows
    simp only [fail_state] at reached
    rw [← reached]
    have positive := peer_due_positive due
    have zero : remaining State.Failed = 0 := rfl
    omega
  | none =>
    have result := valid_read_step (crypto := crypto) ⟨notClosed, notFailed⟩ openRead
      direction notLocal notAlert edge framed valid accept
    rw [result] at follows
    have reached := congrArg (fun p => p.1.state) follows
    simp only [accepted_phase] at reached
    rw [← reached]
    exact peer_due_strict due edge

/-- Under the server's obligation, a valid due client message is accepted. -/
theorem continues_accept (run : Run crypto) (continues : ServerContinues crypto run)
    (sends : PeerSends crypto run m) :
    acceptError crypto (run.connection m) (run.input m) = none := by
  by_cases hello : (run.input m).event = .ClientHello
  · obtain ⟨negotiable, named, common, computed⟩ := continues m sends hello
    obtain ⟨_, _, _, _, _, _, _, secret⟩ := sends
    unfold acceptError
    rw [ite_eq_right (not_not_intro hello), ite_eq_right (not_not_intro negotiable),
      ite_eq_right named, ite_eq_right common, ite_eq_right (not_not_intro computed),
      ite_eq_right (not_not_intro secret)]
  · unfold acceptError
    rw [ite_eq_left hello]

/-- RFC 8446 Appendix A.2: a conformant server that owes its flight sends
it, and a conformant client with the reliable transport of section 6.1
answers. Then the handshake reaches Connected, Closed or Failed, or the
server has closed its write side. No progress by the server is assumed;
it is the obligation stated by ServerObligation. By write_never_fails and
failure_cause, Failed here can only come from a received event or an
internal fault. -/
theorem handshake_completes (run : Run crypto) (obligation : ServerObligation crypto run)
    (peer : PeerProgress crypto run) (n : Nat) :
    ∃ m, n ≤ m ∧ (Resolved (run.connection m) ∨ (run.connection m).writeClosed = true) := by
  have progress : ∀ r n, remaining (run.connection n).state = r →
      ∃ m, n ≤ m ∧ (Resolved (run.connection m) ∨ (run.connection m).writeClosed = true) := by
    intro r
    induction r using Nat.strongRecOn with
    | ind r ih =>
      intro n rank
      by_cases resolved : Resolved (run.connection n)
      · exact ⟨n, Nat.le_refl _, Or.inl resolved⟩
      by_cases closed : (run.connection n).writeClosed = true
      · exact ⟨n, Nat.le_refl _, Or.inr closed⟩
      have positive : 0 < remaining (run.connection n).state := by
        unfold Resolved at resolved; omega
      have later (m : Nat) (order : n ≤ m)
          (moved : (run.connection m).state ≠ (run.connection n).state) :
          ∃ k, n ≤ k ∧ (Resolved (run.connection k) ∨ (run.connection k).writeClosed = true) := by
        have monotone := run_remaining run n m order
        have smaller : remaining (run.connection m).state < r := by
          rcases Nat.lt_or_eq_of_le monotone with lt | eq
          · omega
          · exact absurd (remaining_injective eq (by omega)) moved
        obtain ⟨k, order', done⟩ := ih _ smaller m rfl
        exact ⟨k, Nat.le_trans order order', done⟩
      have stepped (m : Nat) (order : n ≤ m)
          (strict : remaining (run.connection (m + 1)).state < remaining (run.connection m).state) :
          ∃ k, n ≤ k ∧ (Resolved (run.connection k) ∨ (run.connection k).writeClosed = true) := by
        have monotone := run_remaining run n m order
        obtain ⟨k, order', done⟩ := ih _ (by omega) (m + 1) rfl
        exact ⟨k, by omega, done⟩
      rcases due_cover positive with ⟨e, due⟩ | ⟨e, due⟩
      · have open' : (run.connection n).writeClosed = false := by simpa using closed
        obtain ⟨m, order, moved | shut | sends⟩ := obligation n e due open'
        · exact later m order moved
        · exact ⟨m, order, Or.inr shut⟩
        · exact stepped m order (server_sends_strict run sends)
      · obtain ⟨m, order, moved | sends⟩ := peer n e due
        · exact later m order moved
        · exact stepped m order (peer_sends_strict run sends)
  exact progress _ n rfl

theorem nextRead_live (edge : nextRead st e = some s) (live : st ≠ .Closed ∧ st ≠ .Failed) :
    s ≠ .Closed ∧ s ≠ .Failed := by
  cases st <;> cases e <;> simp [nextRead] at edge <;> subst edge <;> simp_all

theorem target_live (live : s ≠ .Closed ∧ s ≠ .Failed) :
    target c i s ≠ .Closed ∧ target c i s ≠ .Failed := by
  unfold target
  split
  · simp
  · exact live

theorem healthy_accepted (healthy : Healthy c) (live : s ≠ .Closed ∧ s ≠ .Failed) :
    Healthy (accepted crypto c i s).1 := by
  obtain ⟨r, w⟩ := accepted_flags (crypto := crypto) (c := c) (i := i) (s := s)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [accepted_phase]; exact live.1
  · rw [accepted_phase]; exact live.2
  · rw [w]; exact healthy.2.2.1
  · rw [r]; exact healthy.2.2.2

theorem healthy_step (healthy : Healthy c) (notClose : i.event ≠ .Close)
    (notInternal : i.event ≠ .InternalFailure)
    (quiet : i.direction = .read →
      i.event = .Idle ∨
      (∃ e, PeerDue c.state = some e ∧ i.event = e ∧ Framed c i ∧ PeerValid crypto c i ∧
        acceptError crypto c i = none) ∨
      (i.event = .ChangeCipherSpec ∧ (nextRead c.state .ChangeCipherSpec).isSome ∧
        Framed c i ∧ PeerValid crypto c i)) :
    Healthy (step crypto c i).1 := by
  have active : c.state ≠ .Closed ∧ c.state ≠ .Failed := ⟨healthy.1, healthy.2.1⟩
  by_cases idle : i.event = .Idle
  · rw [show step crypto c i = (c, []) by simp [step, idle]]
    exact healthy
  cases direction : i.direction with
  | write =>
    have shape := step_shape (crypto := crypto) (c := c) (i := i)
    generalize step crypto c i = r at shape ⊢
    cases shape with
    | same => exact healthy
    | refused => exact healthy
    | fail _ dir => simp_all
    | fatal dir => simp_all
    | close _ _ ev => exact absurd ev notClose
    | peerClose dir => simp_all
    | canceled dir => simp_all
    | write s _ edge => exact healthy_accepted healthy (nextWrite_live edge)
    | read _ dir => simp_all
  | read =>
    rcases quiet direction with idle' | ⟨e, due, event, framed, valid, accept⟩ |
        ⟨ccs, window, framed, valid⟩
    · exact absurd idle' idle
    · obtain ⟨_, _, notLocal, notAlert, s, edge⟩ := peer_due_live due
      rw [← event] at edge notLocal notAlert
      rw [valid_read_step active healthy.2.2.2 direction notLocal notAlert edge
        framed valid accept]
      exact healthy_accepted healthy (target_live (nextRead_live edge active))
    · obtain ⟨s, edge⟩ := Option.isSome_iff_exists.mp window
      rw [← ccs] at edge
      have accept : acceptError crypto c i = none := by
        unfold acceptError
        rw [ite_eq_left (by simp [ccs])]
      rw [valid_read_step active healthy.2.2.2 direction (by simp [ccs])
        (by simp [ccs]) edge framed valid accept]
      exact healthy_accepted healthy (target_live (nextRead_live edge active))

/-- RFC 8446 Appendix A.2: with the server's obligations (it sends what it
owes, computes its key exchange correctly and continues with an overlapping
offer), a conformant client and nothing interrupting the handshake, a healthy
connection reaches Connected. -/
theorem conformant_handshake_connects (run : Run crypto)
    (obligation : ServerObligation crypto run) (continues : ServerContinues crypto run)
    (peer : PeerProgress crypto run)
    (healthy : Healthy (run.connection n)) (quiet : Uninterrupted crypto run n) :
    ∃ m, n ≤ m ∧ (run.connection m).state = .Connected := by
  classical
  refine Classical.byContradiction fun never => ?_
  have notConnected : ∀ k, n ≤ k → (run.connection k).state ≠ .Connected :=
    fun k order connected => never ⟨k, order, connected⟩
  have invariant : ∀ j, Healthy (run.connection (n + j)) := by
    intro j
    induction j with
    | zero => exact healthy
    | succ j ih =>
      obtain ⟨notClose, notInternal, reads⟩ := quiet (n + j) (by omega)
        (notConnected (n + j) (by omega))
      have next := healthy_step (crypto := crypto) ih notClose notInternal (by
        intro direction
        rcases reads direction with idle | sends | ccs
        · exact Or.inl idle
        · have accept := continues_accept run continues sends
          obtain ⟨e, due, event, _, _, framed, valid, _⟩ := sends
          exact Or.inr (Or.inl ⟨e, due, event, framed, valid, accept⟩)
        · obtain ⟨event, _, window, framed, valid⟩ := ccs
          exact Or.inr (Or.inr ⟨event, window, framed, valid⟩))
      have follows := run.follows (n + j)
      change step crypto (run.connection (n + j)) (run.input (n + j)) = _ at follows
      rw [follows] at next
      simpa [show n + (j + 1) = n + j + 1 by omega] using next
  obtain ⟨m, order, done⟩ := handshake_completes run obligation peer n
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le order
  obtain ⟨notClosed, notFailed, writeOpen, _⟩ := invariant j
  rcases done with resolved | shut
  · unfold Resolved at resolved
    cases state : (run.connection (n + j)).state <;> simp_all [remaining]
  · simp [writeOpen] at shut

#print axioms step_total
#print axioms step_deterministic
#print axioms terminal_absorbs
#print axioms fail_silent_after_close
#print axioms abort_erases
#print axioms close_is_directional
#print axioms closed_input_ignored
#print axioms write_after_close_refused
#print axioms close_twice_silent
#print axioms out_of_order_rejected
#print axioms no_renegotiation
#print axioms premature_peer_data_aborts
#print axioms invalid_is_decode_error
#print axioms fatal_alert_silent
#print axioms valid_read_step
#print axioms valid_write_step
#print axioms legacy_version_ignored
#print axioms checks_optional
#print axioms valid_read_rejected
#print axioms user_canceled_closes_read
#print axioms overlap_allows_chain
#print axioms sent_chain_fits
#print axioms verify_scheme_allowed
#print axioms unusable_share_rejected
#print axioms invalid_point_rejected
#print axioms no_overlap_rejected
#print axioms continues_accept
#print axioms retry_without_share
#print axioms retry_transcript
#print axioms zero_secret_rejected
#print axioms malformed_selected_share_rejected
#print axioms recognized_name_not_refused
#print axioms protocol_mismatch_rejected
#print axioms selected_protocol_offered
#print axioms encrypted_extensions_carry_protocol
#print axioms early_excess_terminates
#print axioms sendRecord_ccs
#print axioms compatibility_ccs_sent
#print axioms key_changes_at_boundaries
#print axioms peer_finished_authenticated
#print axioms successful_finished_authenticated
#print axioms reassembled_key_boundary
#print axioms received_update_is_directional
#print axioms pending_response_blocks_application
#print axioms update_write_order
#print axioms update_resets_sequence
#print axioms expand_label_structure
#print axioms write_never_fails
#print axioms failure_cause
#print axioms step_pending
#print axioms data_needs_valid
#print axioms response_precedes_application
#print axioms sequence_does_not_wrap
#print axioms ccs_is_inert
#print axioms record_after_close_ignored
#print axioms exhausted_write_rejected
#print axioms early_record_skipped
#print axioms early_record_skipped_before_retry
#print axioms early_excess_before_retry_terminates
#print axioms bad_mac_aborts
#print axioms delivered_content_rules
#print axioms delivered_state
#print axioms protected_record_sequence
#print axioms padding_scan_bounded
#print axioms padding_without_type_rejected
#print axioms step_remaining
#print axioms run_remaining
#print axioms handshake_completes
#print axioms conformant_handshake_connects

end Rfc8446
