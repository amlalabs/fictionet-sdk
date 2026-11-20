import Std
import TlsRecordCodec
import KeysProtoSpec
import X509ProtoSpec
import X509TlsCertificate
import Asn1ProtoSpec

/-! # TLS endpoint: RFC 8446 sections 4, 5, 6 and 7

## MUST table

Section numbers refer to RFC 8446. Names are in `TlsEngine` unless
qualified. Wire rules are named at their definitions in `TlsProtoSpec`,
`X509ProtoSpec` and `KeysProtoSpec`; service assumptions with mandatory
TLS semantics have predicates here. This endpoint does not claim
older-version handshakes or a proof
of cryptographic primitive security. Every run starts with `Supported`;
local progress is required by `Obligation`. SHOULD rules intentionally
required by this existing endpoint profile remain so.

| RFC section | Mandatory rule | Definition |
| --- | --- | --- |
| 2, 4, 4.4.1 | Send and receive the prescribed flights in order; unexpected messages fail. | `nextPhase`, `handshakeChecks`, `Consume`, `ReceiveHandshake`, `LocalFlight` |
| 2, 4.4.4 | No application send before local Finished except explicit early data; do not deliver ordinary data before peer authentication. | `appAllowed`, `earlyAllowed`, `contentChecks`, `Step.application`, `Step.earlyApplication` |
| 2.1, 4.1.1 | Abort when no compatible suite, key exchange or credential exists; retry a selected group lacking a share. | `LocalAbortAllowed`, `CommonSuite`, `KnownPsk`, `UsableCredential`, `RetryChecks`, `ServerChecks` |
| 4.1.1, 4.1.2, 4.2.3 | Send a HelloRetryRequest only when a key exchange stays open after it: a common group with signature_algorithms, or a PSK with a valid binder. | `RetryOpen`, `BinderPsk`, `SentServerHello` |
| 2.2, 4.2.11 | Each PSK has its fixed hash and early-data parameters. | `Psk`, `SentHello`, `selectedPsk`, `EarlyParameters` |
| 3, 4, 6 | Lengths, vectors, handshake types and bodies have their exact wire grammar; malformed peer encodings produce decode_error. | `Tls.Grammar.Parses`, `Tls.Body.syn`, `Consume.malformed`, `Step.malformedRecord`, `recordChecks` |
| 4.1.2 | Initial/retry ClientHello positions are enforced; legacy_version and compression are fixed; unknown offers are ignored. | `nextPhase`, `SentHello`, `helloChecks`, `extChecks` |
| 4.1.2 | Compatibility session IDs are cached or fresh thirty-two-octet values; repeated ClientHello preserves all fields except permitted changes. | `SentHello`, `RetryHello`, `RetryOrder`, `FreshOk` |
| 4.1.3 | ServerHello echoes the session ID, chooses an offered supported suite, has zero compression and TLS 1.3 selected version. | `commonHelloChecks`, `ServerChecks`, `SentServerHello` |
| 4.1.3, 4.1.4 | Identify HRR by its fixed random; check downgrade sentinels; no second HRR; retry makes a change and retains suite/version/group. | `Supported`, `commonHelloChecks`, `RetryChecks`, `RetryHello`, `ServerChecks`, `commitMessage` |
| 4.2 | No duplicate, misplaced or unsolicited response extensions except HRR cookie. | `ExtensionsOk`, `Responses`, `extChecks`, `placements` |
| 4.2 | Decoded extension values have the exact protocol payload, type and message context; shared grammars decode consistently. | `CodecExtensions`, `ExtValue.Parses`, `ExtValue.protocol_valid`, `ReceiveHandshake.client_extensions`, `ReceiveHandshake.alpn` |
| 4.2.1 | Advertise TLS 1.3 supported_versions, ignore Tls.ClientHello.legacy_version, select only an offered version, and reject older handshakes. | `SentHello`, `helloChecks`, `commonHelloChecks`, `SentServerHello` |
| 4.2.2 | Initial ClientHello has no cookie, and one received with a cookie is refused (illegal_parameter); retry copies the cookie exactly. | `SentHello`, `cookieChecks`, `RetryHello`, `RetryChecks` |
| 4.2.3 | Advertised signatures are supported, SHA-1 is last, and unallocated legacy algorithms are never offered or used. | `SentHello`, `SenderChecks`, `unallocatedSignature`, `legacySignature`, `cvChecks`, `SentVerify` |
| 4.2.3 | Both PSS families use the scheme's digest for signing and MGF1 with digest-sized salt and the matching key OID; certificate PSS parameters are DER, with exact signing-key parameter equality for PSS keys when present. | `Crypto.keyCompatible`, `CertificateServicesOk`, `Tls.SchemeKey`, `Tls.EntryKey`, `Tls.PssCertificateParametersOk`, `Tls.TlsSignatureVerifies` |
| 4.2.5 | OID filters are unique, well formed, exclude anyExtendedKeyUsage, and recognized filters match all values. | `messageChecks`, `filterChecks`, `SentCertificate`, `Crypto.matchesFilter`, `Tls.CertificateRequestOk`, `Tls.CertFacts.keyUsageMatching`, `Tls.CertFacts.extendedKeyUsageMatching` |
| 4.2.6, 4.3.2 | No post-handshake request without the offer; no server post_handshake_auth extension. | `requestChecks`, `extChecks`, `placements` |
| 4.2.7 | Server group preferences are not exposed before handshake completion. | `commitMessage`, `messageEffects`, `Tls.RuntimeTraceOk` |
| 4.2.8 | Client shares use distinct offered groups in order; separate preparations consume separate fresh-source draws and produce group-valid public values. | `SentHello`, `Step.share`, `GroupServicesOk` |
| 4.2.8 | HRR selects an offered group absent from shares; retry replaces the list with one share; ServerHello selects that group. | `RetryChecks`, `RetryHello`, `ServerChecks`, `SentServerHello` |
| 4.2.8.1, 4.2.8.2 | Validate finite-field public ranges and NIST points; use full-width group encodings. | `GroupServicesOk`, `Tls.ShareValid`, `Tls.FfdheShare`, `Tls.UncompressedPoint`, `Tls.SentShareValid` |
| 4.2.9 | PSK offers require modes; use only offered modes; psk_ke has no share and psk_dhe_ke has shares. | `helloChecks`, `ServerChecks`, `SentServerHello`, `placements` |
| 4.2.10 | Early keys use the first PSK; early_data without pre_shared_key is refused (missing_extension); ticket ages are fresh; accepted early data retains the PSK's suite/version/ALPN. | `SentHello`, `helloChecks`, `earlyPsk`, `EarlyParameters`, `eeChecks`, `installEarly` |
| 4.2.10 | Reject/skip early data or acknowledge it only with valid matching parameters; retry removes early_data. | `eeChecks`, `RetryHello`, `Skippable`, `ReceiveRecord`, `earlyAllowed` |
| 4.2.10, A.2 | Accepted early records use normal errors: a record the early key does not open ends the connection with bad_record_mac, with no handshake-key retry; ordinary application input cannot silently resend rejected early data. | `ReceiveRecord`, `ReceiveRecord.badMac`, `contentChecks`, `Input`, `Step.application` |
| 4.2.11 | pre_shared_key is last; binder count equals identity count; validate selected binder before accepting the PSK. | `helloChecks`, `SentHello`, `binderTranscript`, `binder`, `SelectedBinder`, `Step.invalidSelectedBinder` |
| 4.2.11 | Client checks selected index, compatible PSK hash, required shares and early-data index zero; ignore external ticket ages. | `ServerChecks`, `selectedPsk`, `SelectedBinder`, `eeChecks` |
| 4.2.11.1 | Tickets are not used past lifetime; obfuscated age uses milliseconds modulo 2^32. | `SentHello`, `SelectedBinder`, `SentServerHello`, `Psk`, `State.nowMs` |
| 4.2.11.2 | Binder input omits only the binder list with full length fields and reinjects ClientHello1 as message_hash after HRR. | `binderTranscript`, `binder`, `commitMessage`, `Tls.truncateClientHello`, `Tls.transcriptBytes` |
| 4.2.11.3 | Send the server flight before waiting for EndOfEarlyData. | `nextPhase`, `LocalTurn`, `Obligation` |
| 4.3.1 | EncryptedExtensions immediately follows ServerHello under handshake keys; forbidden/unsolicited extensions fail. | `nextPhase`, `installHandshake`, `eeChecks`, `extChecks` |
| 4.3.2 | Request context is empty in the main flight, unique per connection, and requests contain signature_algorithms; no main PSK request. | `requestChecks`, `nextPhase`, `State.requestContexts`, `SenderChecks` |
| 4.4.1 | Hash the exact encoded handshake history, with HRR message_hash and isolated post-handshake response transcripts. | `append`, `commitMessage`, `authenticationTranscript`, `startResponse` |
| 4.4.2 | Certificate is sent iff required; empty client Certificate declines authentication; Finished still follows; own certificate is first. | `nextPhase`, `certificateChecks`, `SentCertificate`, `Obligation` |
| 4.4.2 | Context matches the request; server list is nonempty; raw public-key lists have at most one entry; OpenPGP is forbidden. | `certificateChecks`, `certificateType`, `CertificateServicesOk`, `Tls.DerSubjectPublicKeyInfo` |
| 4.4.2.1 | Certificate status bodies have the protocol grammar; status_request_v2 is ignored in ClientHello and prohibited in server messages; verify stapled OCSP freshness. | `placements`, `interpreted`, `certificateChecks`, `Tls.certificateStatusG`, `Tls.OcspRequestExtensions`, `Crypto.ocsp` |
| 4.4.2.2, 4.4.2.3 | Use X.509v3 unless negotiated otherwise, keys permit signing and fit peer schemes, chains use offered signatures when available, SHA-1 needs the permitted fallback, filters match. | `SentCertificate`, `ChainFits`, `NoSha1`, `UsableCredential`, `CertificateServicesOk`, `Tls.DerX509v3`, `X509Spec.KeyUsageAllows`, `Keys.KeyMaterial.Permits` |
| 4.4.2.4 | Reject empty server certificates, paths requiring MD5 and unacceptable certificate validation; use the corresponding certificate alert. | `certificateFailure`, `certificateChecks`, `Abort` |
| 4.4.3 | CertificateVerify immediately follows a nonempty certificate, uses a compatible nonlegacy signature offered by the peer unless a server cannot produce a valid chain without unsupported algorithms, and verifies the exact side-specific content. | `nextPhase`, `cvContent`, `cvChecks`, `SentVerify`, `ChainSigned`, `Tls.TlsSignatureVerifies` |
| 4.4.4 | Verify Finished over the correct side's traffic secret and transcript; failure is decrypt_error; following traffic uses application keys. | `finishedBase`, `finished`, `messageChecks`, `installApplication`, `readTraffic`, `writeTraffic` |
| 4.5 | Only the client sends EndOfEarlyData, after accepted early data and verified server Finished, under early keys. | `nextPhase`, `messageChecks`, `recordTraffic`, `commitMessage` |
| 4.6.1 | Resume with the same hash and valid new SNI; application sees the new SNI; ticket lifetime/cache use does not exceed seven days, and a received ticket_lifetime over seven days is refused (illegal_parameter). | `SentHello`, `ServerChecks`, `messageEffects`, `ticketPsk`, `SenderChecks`, `ticketChecks` |
| 4.6.1 | Generate fresh ticket_age_add and unique nonces; ignore unknown ticket extensions; derive each ticket's PSK from the saved resumption master and nonce. | `SenderChecks`, `State.ticketNonces`, `extChecks`, `ticketPsk` |
| 4.6.1 | Limit early application bytes independently of padding/type bytes. | `earlyLimit`, `Step.earlyApplication`, `Deliver.application`, `State.earlySent`, `State.earlyReceived` |
| 4.6.2 | Answer every post-handshake request with consecutive authentication messages; empty Certificate plus Finished declines; request contexts disambiguate delayed responses. | `requestFor`, `startResponse`, `nextPhase`, `State.response`, `Obligation` |
| 4.6.2 | Unexpected post-handshake requests without an offer send unexpected_message. | `requestChecks`, `fault`, `Consume`, `Abort` |
| 4.6.3 | KeyUpdate occurs after Finished, invalid request values fail, and update_requested is answered with update_not_requested before application send. | `nextPhase`, `messageChecks`, `State.updatePending`, `appAllowed`, `commitMessage` |
| 4.6.3 | Send KeyUpdate under the old key; update secret and reset sequence only after it; receiving old-key update precedes use of the new read key. | `SendChunks`, `commitMessage`, `ReceiveHandshake`, `ReceiveRecord` |
| 5 | Ignore only unprotected CCS value 01 inside the handshake window; reject protected or out-of-window CCS and undefined content types. | `ccsWindow`, `recordChecks`, `ReceiveRecord`, `contentChecks` |
| 5.1 | Fragments do not interleave or cross keys; key-changing messages end records; handshake fragments are nonempty; alerts occupy one record. | `SendChunks`, `boundaryMessage`, `Consume`, `Deliver`, `SendRecord`, `contentChecks` |
| 5.1 | Sent records use 0303 except initial ClientHello compatibility; ignore plaintext received legacy_record_version; enforce 2^14 plaintext limit and protected application data. | `SendRecord`, `recordChecks`, `contentChecks`, `recordTraffic` |
| 5.2 | Ciphertext is at most 2^14+256 and inner plaintext at most 2^14+1; AEAD expansion at most 255; bad authentication is bad_record_mac. | `Supported`, `SendRecord`, `ReceiveRecord` |
| 5.3 | Each traffic key starts sequence zero; increment per record and never wrap; nonce range permits at least eight octets and nonce XOR uses full sequence. | `Supported`, `Traffic`, `installHandshake`, `installApplication`, `bump`, `keyBytes`, `nonce`, `SendRecord`, `ReceiveRecord` |
| 5.4 | Padding is zero, scanning stays within decrypted bytes, all-zero plaintext and empty handshake/alert content fail. | `inner`, `splitInner`, `contentChecks`, `ReceiveRecord` |
| 6 | Error/unknown alerts are fatal regardless of level; sent error alerts have fatal level; error stops traffic and erases secrets. Alerts are protected "as specified by the current connection state". | `Deliver`, `Abort`, `erase`, `Step.ignored`, `Tls.AlertSendOk`, `recordTraffic` |
| A.1, A.2 | After the ServerHello a client alert goes under the handshake key, except from an accepting EncryptedExtensions to EndOfEarlyData, where the server still reads under the early key. | `recordTraffic`, `bumpWrite`, `writeTraffic` |
| 6, 6.2 | Malformed/semantically invalid peer messages close with the required alert; no additional data after a fatal error. | `fault`, `Consume`, `ReceiveRecord`, `Abort`, `Transition.input` |
| 6.1 | Ignore data after peer closure; send close_notify before local write closure; require peer close_notify before reporting clean end, otherwise report truncation. | `Step.ignored`, `Step.close`, `Step.cleanEnd`, `Step.truncatedEnd`, `Step.transportFailure`, `Deliver` |
| 5.5, 6.1, 6.2 | Under every protected key application data leaves two records (a KeyUpdate and an alert), a handshake record one (an alert), and an alert may take the last; user_canceled is sent once, with a record left for close_notify, and with one record left the cancel is carried by close_notify alone. | `recordReserve`, `SendRecord`, `AlertRoom`, `Step.cancel`, `Step.cancelClose` |
| 7.1, B.4 | Bind the suite's HKDF hash to the protocol assignment; use fixed HKDF labels and transcript cutoffs; derive early, handshake, application, exporter and resumption secrets at the specified stages. | `RecordServicesOk.suiteHash`, `ReceiveHandshake.suite_hash`, `HkdfLabelEncoding`, `Supported`, `extract`, `expandLabel`, `derive`, `installEarly`, `installHandshake`, `installApplication`, `resumptionForTicket` |
| 7.2, 7.3 | Update traffic secret using traffic upd; derive key/IV from the current directional secret. | `commitMessage`, `keyBytes`, `nonce` |
| 7.4.1, 7.4.2 | Preserve the full FFDHE/ECDHE shared-secret width, including leading zeros; reject all-zero X25519/X448. | `SharedSecretOk`, `GroupServicesOk`, `ServerChecks`, `agreement` |
| 7.5 | Use exporter_master_secret unless early use is explicitly requested, and only once it is installed; absent and empty contexts are equivalent. | `Input.exporter`, `Input.earlyExporter`, `exporter`, `Step.exporter`, `Step.earlyExporter`, `exporter_enabled` |
| 8, 8.2 | A server instance accepts 0-RTT for the same 0-RTT handshake at most once; an apparent replay is answered by rejecting 0-RTT, never by an abort; the record's key comes only from validated sections of the ClientHello. | `ReplayRecord`, `Config.replay`, `SenderChecks`, `Tls.ZeroRttValidatedEq`, `Tls.instanceZeroRttOk_of_policies` |
| 9.1 | Support required AES-GCM, RSA and ECDSA schemes and secp256r1. | `Supported` |
| 9.2 | Implement mandatory extensions; signatures/groups accompany non-PSK hellos; groups and shares occur together; server rejects missing requirements. | `Tls.MandatoryExt`, `Tls.Recognition`, `helloChecks`, `extChecks` |
| 9.3 | Support advertised parameters and ignore unknown offers and ticket extensions. | `Supported`, `SentHello`, `ServerChecks`, `extChecks`, `interpreted` |
| Appendix D.3, D.5 | Reject older versions, SSL3 and downgrade sentinels; never send obsolete hellos, algorithms or record formats. | `commonHelloChecks`, `SentHello`, `SentServerHello`, `Supported`, `SendRecord` |
| RFC 9001 section 8.2 | Send quic_transport_parameters in ClientHello and EncryptedExtensions exactly over QUIC; require it on receive over QUIC (109); refuse it over a stream when supported (110). | `Config.transport`, `Config.quicCapable`, `SentHello`, `SenderChecks`, `quicChecks` |
| Appendix D.4 | Server emits compatibility CCS for a nonempty client session ID. | `compatibilityEffects` |
| RFC 6066 sections 3, 8 | SNI names and acknowledgements and OCSP request/status bodies use the protocol grammar; verify OCSP responses. | `SentHello`, `Tls.DnsHostName`, `Tls.serverNameEE`, `Tls.OcspRequestExtensions`, `Tls.certificateStatusG`, `certificateChecks` |
| RFC 7301 section 3 | ALPN selects exactly one offered supported protocol or aborts for no common protocol. | `eeChecks`, `SenderChecks`, `LocalAbortAllowed`, `Tls.protocolNameListG` |
| RFC 6962 section 3.3.1; RFC 7685 section 3 | Only requested SCT responses with a nonempty list; initial and retry ClientHello padding is zero and never echoed. | `Responses`, `placements`, `helloChecks`, `Tls.sctListG`, `Tls.PaddingBody` |
| RFC 7250 section 3 | Raw public-key entries carry exactly a DER SubjectPublicKeyInfo. | `CertificateServicesOk`, `Tls.DerSubjectPublicKeyInfo`, `certificateChecks` |
| 4, 5.2, 6 | Handshake serialization is the protocol grammar; a decode preserves exactly one encoded message and its suffix, with a 24-bit body length; an alert is two octets; an AEAD adds exactly its expansion, at most 255 octets. | `Codec.encode`, `CodecFraming`, `ReceiveHandshake.body_parses`, `Consume.partition`, `AeadServicesOk`, `Supported` |
| 5.1--5.3, 7.3 | Record bytes and additional data use the protocol serializer, nonces use the protocol XOR construction, HKDF-Expand returns the requested length, and every suite admits the TLS nonce width. | `RecordServicesOk`, `nonce` |
| 4.3.2, 4.6.1, 6.2 | The RFC sets no count for CertificateRequest contexts, tickets or pending output. Each has a limit from Config: a request past `requestLimit` is refused with internal_error, a server issues at most `ticketLimit` tickets and a client stores no more, and an input is taken only when its effects fit `outputLimit`. | `requestChecks`, `SenderChecks`, `applyMessage`, `messageEffects`, `Transition.input`, `Supported` |

## INTERFACE

This is an endpoint over one reliable ordered byte stream. `Config.side`
selects client or server. The upper layer starts a client with a ClientHello,
supplies local handshake choices when that side has the turn, writes bytes,
requests closure or exporters, and receives authenticated peer parameters,
application bytes, tickets, alerts and clean or truncated end of stream.
Time starts at `Config.startTimeMs`, on the same clock as cached PSKs,
and advances only through a millisecond `tick` delta.
The lower layer supplies complete record bytes, transport end of stream,
and ordered delivery of the record bytes emitted here. `Endpoint.output` is
a FIFO effect queue, exposed one item at a time by `Action.drain`. Transport must flush
pending writes before applying the emitted write closure. The queue holds at
most `Config.outputLimit` effects: an input whose effects do not fit has no
transition and stays with its caller until the queue drains. `Supported`
keeps the limit large enough for any one peer record.

`Step` connects record protection, fragment reassembly, handshake transitions,
transcript updates and sequence numbers. There is no second handshake input
which can invent a message independently of received records. Local handshake
choices are semantic messages; their exact encoded bytes are what is hashed
and what is passed through the record sender. A local choice that violates a
premise has no send transition. A malformed peer input has a fatal transition.

`Codec` is the fixed RFC wire codec from the protocol layer. Its functions
are encoding, decoding and header operations only, with no policy or handshake
validation arguments. In particular `ExtValue` names the decoded payloads
whose byte shapes are specified by `TlsProtoSpec`.
`CodecExtensions` binds successful extension decodes to those exact typed
grammars and the canonical contexts used by negotiation checks. It proves
sound decoding, not completeness for every valid encoding or parser runtime.
The message structures below are aliases of the protocol's types.
No serializer or parser is reimplemented here. `encodable` is exactly the
protocol grammar predicate `Tls.Body.syn`, including vector bounds and the
outer handshake length bound. Finished has no self-describing length; its
negotiated hash length is checked by `messageChecks`, not by this service. The fixed codec must implement
the RFC vector bounds and reject malformed lengths,
trailing bytes in a body, and invalid known extension body encodings. Unknown
handshake type tags produce unexpected, rather than malformed. The engine
reassembles header-first (sections 4 and 5.1): it reads a message's length
from its four-octet header and hands the decoder only whole messages, so the
decoder never sees a partial message and never rescans buffered bytes. On a
whole message the decoder consumes exactly that message. `encode` includes
the handshake type and three-byte length; `truncateHello` omits only the binder
list while retaining the original full length fields. `messageHash` is the
synthetic message_hash handshake encoding. These are wire-codec obligations,
not unconstrained verdicts about whether a TLS exchange is valid.

`Crypto` supplies fixed hash, HMAC, HKDF-Expand, signature, key generation,
public-key validation and agreement, AEAD, certificate and secure-randomness
services. Certificate syntax means X.509v3 for type zero and DER
SubjectPublicKeyInfo for type two; certificate-key services support both.
A service is fixed for a run, rather than chosen on each input.
Certificate path construction and DER, OCSP, DNS name matching, secure random
generation and the mathematical algorithms are external services. All TLS
selection, transcript, context, certificate-usage and alert rules stay here.
The upper layer supplies credentials, supported parameters and PSKs in Config;
it must implement the mandatory and recommended algorithm set in `Supported`.

The endpoint scope is TLS 1.3 over a stream. X.509 is the default certificate
type; explicitly negotiated raw public keys are also represented. Older
versions are rejected with protocol_version and downgrade sentinels are
checked. DTLS and QUIC use transports specified by other documents.
Extension-specific algorithms from other RFCs remain codec or cryptographic
services; RFC 8446 placement and request correlation are enforced here.
Unknown ClientHello and ticket extensions are ignored. The
RFC-defined PSK-only, PSK with DHE, certificate, early-data, retry-cookie,
client-authentication and post-handshake paths are all choices in the relation.
Section 8: a server accepts early data only for a ClientHello its
instance's 0-RTT record does not report (`Config.replay`, `SenderChecks`).
The record is the instance's state across connections; `ReplayRecord`
states what it must hold, and `Tls.instanceZeroRttOk_of_policies` gives the
at-most-once rule for an instance whose record is kept.
SHOULD and RECOMMENDED requirements are required in this specification.
MAY alternatives have separate transitions or explicit disjunctions, with no
free pass/fail input that can bypass authentication or mandatory checks.
-/

namespace TlsEngine

noncomputable section

local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- RFC 8446 sections 3.1. Corresponds to protocol spec Tls.Bytes. -/
abbrev Bytes := List UInt8

/-- RFC 8446 sections 4. -/
inductive Side where
  | client | server
  deriving DecidableEq, Repr

/-- RFC 8446 sections 4. -/
def Side.peer : Side → Side
  | .client => .server
  | .server => .client

/-- RFC 8446 sections 4.2. Corresponds to protocol spec Tls.Extension. -/
abbrev Extension := Tls.Extension

deriving instance DecidableEq, Repr for Tls.Extension

/-- RFC 8446 sections 4.2.8. Corresponds to protocol spec Tls.KeyShareEntry. -/
abbrev KeyShareEntry := Tls.KeyShareEntry

deriving instance DecidableEq, Repr for Tls.KeyShareEntry

/-- RFC 8446 sections 4.2.11. Corresponds to protocol spec Tls.PskIdentity. -/
abbrev PskIdentity := Tls.PskIdentity

deriving instance DecidableEq, Repr for Tls.PskIdentity

/-- RFC 8446 sections 4.2.11. Corresponds to protocol spec Tls.OfferedPsks. -/
abbrev OfferedPsks := Tls.OfferedPsks

deriving instance DecidableEq, Repr for Tls.OfferedPsks

/-- RFC 8446 sections 4.2.5. Corresponds to protocol spec Tls.OidFilter. -/
abbrev OidFilter := Tls.OidFilter

deriving instance DecidableEq, Repr for Tls.OidFilter

/-- RFC 8446 sections 4.2. Corresponds to protocol spec Tls.ServerName. -/
abbrev ServerName := Tls.ServerName

deriving instance DecidableEq, Repr for Tls.ServerName

/-- RFC 8446 sections 4.1.2. Corresponds to protocol spec Tls.ClientHello. -/
abbrev ClientHello := Tls.ClientHello

deriving instance DecidableEq, Repr for Tls.ClientHello

/-- RFC 8446 sections 4.1.3. Corresponds to protocol spec Tls.ServerHello. -/
abbrev ServerHello := Tls.ServerHello

deriving instance DecidableEq, Repr for Tls.ServerHello

/-- RFC 8446 sections 4.3.2. Corresponds to protocol spec Tls.CertificateRequest. -/
abbrev CertificateRequest := Tls.CertificateRequest

deriving instance DecidableEq, Repr for Tls.CertificateRequest

/-- RFC 8446 sections 4.4.2. Corresponds to protocol spec Tls.CertificateEntry. -/
abbrev CertificateEntry := Tls.CertificateEntry

deriving instance DecidableEq, Repr for Tls.CertificateEntry

/-- RFC 8446 sections 4.4.2. Corresponds to protocol spec Tls.Certificate. -/
abbrev Certificate := Tls.Certificate

deriving instance DecidableEq, Repr for Tls.Certificate

/-- RFC 8446 sections 4.4.3. Corresponds to protocol spec Tls.CertificateVerify. -/
abbrev CertificateVerify := Tls.CertificateVerify

deriving instance DecidableEq, Repr for Tls.CertificateVerify

/-- RFC 8446 sections 4.6.1. Corresponds to protocol spec Tls.NewSessionTicket. -/
abbrev NewSessionTicket := Tls.NewSessionTicket

deriving instance DecidableEq, Repr for Tls.NewSessionTicket

/-- RFC 8446 sections 4. Corresponds to protocol spec Tls.Body. -/
abbrev Body := Tls.Body

deriving instance DecidableEq, Repr for Tls.Body

/-- Decoded extension bodies; constructor names follow the protocol grammars.
An extension's location is validated below, separately from its syntax.
RFC 8446 sections 4.2. -/
inductive ExtValue where
  | versions (vs : List UInt16)
  | version (v : UInt16)
  | groups (gs : List UInt16)
  | schemes (ss : List UInt16)
  | shares (ks : List KeyShareEntry)
  | share (k : KeyShareEntry)
  | selectedGroup (g : UInt16)
  | offeredPsks (o : OfferedPsks)
  | selectedPsk (i : UInt16)
  | modes (ms : Bytes)
  | cookie (cookie : Bytes)
  | empty
  | earlyLimit (n : UInt32)
  | authorities (names : List Bytes)
  | filters (fs : List OidFilter)
  | names (ns : List ServerName)
  | protocols (ns : List Bytes)
  | certificateTypes (types : Bytes)
  | certificateType (type : UInt8)
  | status (response : Bytes)
  | opaque (data : Bytes)
  deriving DecidableEq, Repr

/-- RFC 8446 sections 4.2. -/
inductive Place where
  | ch | sh | hrr | ee | cr | cert | ticket
  deriving DecidableEq

/-- RFC 8446 sections 4 and 5.1. -/
inductive Decode where
  | incomplete
  | malformed
  | unexpected
  | message (body : Body) (remaining : Bytes)
  deriving DecidableEq, Repr

/-- RFC 8446 sections 5.1 and 5.2. Corresponds to protocol spec
Tls.TLSPlaintext, also the common header view of Tls.TLSCiphertext. -/
abbrev TLSPlaintext := Tls.TLSPlaintext

deriving instance DecidableEq, Repr for Tls.TLSPlaintext

/-- RFC 8446 sections 6. Corresponds to protocol spec Tls.AlertMsg. -/
abbrev AlertMsg := Tls.AlertMsg

deriving instance DecidableEq, Repr for Tls.AlertMsg

/-- RFC 8446 sections 4, 5 and 6. -/
structure Codec where
  decode : Bytes → Decode
  extension : Place → UInt16 → Bytes → Option ExtValue
  recordBytes : TLSPlaintext → Bytes
  header : UInt8 → UInt16 → Nat → Bytes
  label : Bytes → Bytes → Nat → Bytes
  retryRandom : Bytes

/-- Section 4: the transmitted and transcript bytes use the protocol
grammar directly, including the type and three-octet body length. -/
abbrev Codec.encode (_ : Codec) (m : Body) : Bytes :=
  Tls.handshakeG.enc ⟨m.msgType, m.enc⟩

/-- Section 4: Finished's negotiated length is checked by messageChecks.
All other vector bounds and the outer 24-bit length are codec syntax. -/
abbrev Codec.encodable (_ : Codec) (m : Body) : Prop :=
  (match m with | .finished _ => True | _ => m.syn .sha256) ∧ m.enc.length < 2 ^ 24

/-- Section 4.4.1: the retry transcript replaces ClientHello1 by the
protocol's synthetic message_hash encoding of its digest. -/
abbrev Codec.messageHash (_ : Codec) (digest : Bytes) : Bytes := Tls.messageHash digest

/-- RFC 8446 sections 4.2. -/
def findExt (es : List Extension) (t : UInt16) : Option Bytes :=
  (es.find? fun e => e.etype == t).map Tls.Extension.data

/-- Section 4.2.11.2: remove the decoded binder vector from the exact
ClientHello encoding. All enclosing lengths remain their original values.
The hello checks require pre_shared_key to be the last extension. -/
def Codec.truncateHello (w : Codec) (hello : ClientHello) : Bytes :=
  let encoded := w.encode (.clientHello hello)
  match (findExt hello.exts 41).bind (w.extension .ch 41) with
  | some (.offeredPsks offered) => Tls.truncateClientHello encoded offered.binders
  | _ => encoded

/-- RFC 8446 sections 4.2. -/
def Has (es : List Extension) (t : UInt16) : Prop := (findExt es t).isSome

/-- Sections 4.2 and 4.4.2: choose the payload grammar, not a negotiation
verdict. Payloads shared by several messages use the identical grammar.
RFC 8446 sections 4.2. -/
def payloadPlace (t : UInt16) : ExtValue → Place
  | .version _ | .share _ | .selectedPsk _ => .sh
  | .selectedGroup _ => .hrr
  | .earlyLimit _ => .ticket
  | .filters _ => .cr
  | .status _ => .cert
  | .certificateType _ => .ee
  | .empty => if t = 0 then .ee else if t = 5 then .cr else .ch
  | _ => .ch

/-- RFC 8446 sections 4.2. -/
def ExtIs (w : Codec) (es : List Extension) (t : UInt16) (v : ExtValue) : Prop :=
  ∃ bytes, findExt es t = some bytes ∧ w.extension (payloadPlace t v) t bytes = some v

/-- RFC 8446 sections 4.2. -/
def extTypes (es : List Extension) := es.map Tls.Extension.etype

/-- Section 4.2's table, including the extensions inherited from earlier
TLS versions. No registry is maintained by the engine.
RFC 8446 sections 4.2. -/
def placements (t : UInt16) : Option (List Place) :=
  match t.toNat with
  | 0 => some [.ch, .ee]
  | 1 => some [.ch, .ee]
  | 5 => some [.ch, .cr, .cert]
  | 10 => some [.ch, .ee]
  | 13 => some [.ch, .cr]
  | 14 | 15 | 16 => some [.ch, .ee]
  | 18 => some [.ch, .cr, .cert]
  | 19 | 20 => some [.ch, .ee]
  | 21 => some [.ch]
  | 41 => some [.ch, .sh]
  | 42 => some [.ch, .ee, .ticket]
  | 43 => some [.ch, .sh, .hrr]
  | 44 => some [.ch, .hrr]
  | 45 => some [.ch]
  | 47 => some [.ch, .cr]
  | 48 => some [.cr]
  | 49 => some [.ch]
  | 50 => some [.ch, .cr]
  | 51 => some [.ch, .sh, .hrr]
  | _ => none

/-- RFC-defined extension bodies this specification interprets. Other
documents' extension semantics belong to their own endpoint specifications.
RFC 8446 sections 4.2. -/
def interpreted (t : UInt16) : Bool :=
  [0, 5, 10, 13, 16, 18, 19, 20, 21, 41, 42, 43, 44, 45, 47, 48, 49, 50, 51].contains t

/-- The decoded payload has the protocol grammar, extension type and
message context. In particular, an opaque value cannot stand in for an
interpreted list and make its negotiation checks vacuous. -/
def ExtValue.Parses (p : Place) (t : UInt16) (bytes : Bytes) : ExtValue → Prop
  | .versions vs => t = 43 ∧ p = .ch ∧ Tls.supportedVersionsCH.Parses bytes vs
  | .version v => t = 43 ∧ (p = .sh ∨ p = .hrr) ∧ Tls.supportedVersionsSH.Parses bytes v
  | .groups gs => t = 10 ∧ (p = .ch ∨ p = .ee) ∧ Tls.namedGroupListG.Parses bytes gs
  | .schemes ss => (t = 13 ∨ t = 50) ∧ (p = .ch ∨ p = .cr) ∧ Tls.signatureSchemeListG.Parses bytes ss
  | .shares ks => t = 51 ∧ p = .ch ∧ Tls.keyShareCH.Parses bytes ks
  | .share k => t = 51 ∧ p = .sh ∧ Tls.keyShareSH.Parses bytes k
  | .selectedGroup g => t = 51 ∧ p = .hrr ∧ Tls.keyShareHRR.Parses bytes g
  | .offeredPsks o => t = 41 ∧ p = .ch ∧ Tls.offeredPsksG.Parses bytes o
  | .selectedPsk i => t = 41 ∧ p = .sh ∧ Tls.preSharedKeySH.Parses bytes i
  | .modes ms => t = 45 ∧ p = .ch ∧ Tls.pskModesG.Parses bytes ms
  | .cookie value => t = 44 ∧ (p = .ch ∨ p = .hrr) ∧ Tls.cookieG.Parses bytes value
  | .empty =>
      ((t = 0 ∧ p = .ee) ∨ (t = 5 ∧ p = .cr) ∨
       (t = 42 ∧ (p = .ch ∨ p = .ee)) ∨ (t = 49 ∧ p = .ch)) ∧ Tls.emptyG.Parses bytes ()
  | .earlyLimit n => t = 42 ∧ p = .ticket ∧ Tls.earlyDataNST.Parses bytes n
  | .authorities ns => t = 47 ∧ (p = .ch ∨ p = .cr) ∧ Tls.certificateAuthoritiesG.Parses bytes ns
  | .filters fs => t = 48 ∧ p = .cr ∧ Tls.oidFiltersG.Parses bytes fs
  | .names ns => t = 0 ∧ p = .ch ∧ Tls.serverNameListG.Parses bytes ns
  | .protocols ns => t = 16 ∧ (p = .ch ∨ p = .ee) ∧ Tls.protocolNameListG.Parses bytes ns
  | .certificateTypes types => (t = 19 ∨ t = 20) ∧ p = .ch ∧ Tls.certificateTypesG.Parses bytes types
  | .certificateType type => (t = 19 ∨ t = 20) ∧ p = .ee ∧ Tls.certificateTypeG.Parses bytes type
  | .status response => t = 5 ∧ p = .cert ∧ Tls.certificateStatusG.Parses bytes response
  | .opaque data => data = bytes ∧
      ((t = 5 ∧ p = .ch ∧ Tls.statusRequestCH.Valid bytes) ∨
       (t = 18 ∧ (p = .ch ∨ p = .cr ∨ (p = .cert ∧ Tls.sctListG.Valid bytes))) ∨
       (t = 21 ∧ p = .ch))

/-- Soundness of the fixed extension decoder. Shared payload grammars
decode identically at the canonical context used by ExtIs. Completeness
and runtime bounds are separate codec obligations. -/
structure CodecExtensions (w : Codec) : Prop where
  sound : ∀ p t bytes value, interpreted t = true → w.extension p t bytes = some value →
    ExtValue.Parses p t bytes value
  context : ∀ p t bytes value, interpreted t = true → w.extension p t bytes = some value →
    w.extension (payloadPlace t value) t bytes = some value

/-- RFC 8446 sections 4.2. -/
def ExtensionsOk (w : Codec) (p : Place) (es : List Extension) : Prop :=
  (extTypes es).Nodup ∧
  (∀ e ∈ es, ∀ ps, placements e.etype = some ps → p ∈ ps) ∧
  (∀ e ∈ es, interpreted e.etype = true → (w.extension p e.etype e.data).isSome)

/-- RFC 8446 sections 4.2. -/
def Responses (sent received : List Extension) (cookie : Bool := false) : Prop :=
  ∀ e ∈ received, e.etype ∈ extTypes sent ∨ (cookie = true ∧ e.etype = 44)

/-- RFC 8446 section 7.1 and Appendix B.4: the handshake HKDF hashes
are the protocol's hashes. Signature hashes have their separate type. -/
abbrev HashAlg := Tls.HashAlg

deriving instance Repr for Tls.HashAlg

/-- RFC 8446 sections 5.2, 5.3 and 5.5. -/
structure SuiteInfo where
  hash : HashAlg
  keyLength : Nat
  nonceMin : Nat
  nonceMax : Nat
  expansion : Nat
  recordLimit : Nat
  deriving DecidableEq, Repr

/-- RFC 8446 sections 4.4.2.4. -/
inductive ChainResult where
  | acceptable
  | unacceptable (alert : UInt8)
  | needsMd5 | needsSha1
  deriving DecidableEq, Repr

/-- These fixed mathematical and certificate services must implement the
cited algorithms, including group-specific fixed-width shared-secret output
and public-value checks of sections 4.2.8 and 7.4. `agree` returns none for
an invalid peer key or an all-zero X25519/X448 result. `fresh` is the secure
random generator's stream, not a peer-supplied success bit.
RFC 8446 sections 4.2.3, 4.2.8, 4.4, 5.2 and 7. -/
structure Crypto where
  suite : UInt16 → Option SuiteInfo
  hash : HashAlg → Bytes → Bytes
  hmac : HashAlg → Bytes → Bytes → Bytes
  expand : HashAlg → Bytes → Bytes → Nat → Bytes
  /-- Section 7.4: map secure seed material to an algorithm-specific
  private key, including scalar generation and fixed-width representation. -/
  privateKey : UInt16 → Bytes → Bytes
  publicKey : UInt16 → Bytes → Bytes
  /-- Sections 4.2.8.1 and 4.2.8.2: FFDHE requires 1 < Y < p - 1.
  NIST points must be non-infinite, have in-range coordinates, and satisfy
  the curve equation; X25519 and X448 use their specified public lengths. -/
  validPublic : UInt16 → Bytes → Bool
  agree : UInt16 → Bytes → Bytes → Option Bytes
  sign : UInt16 → Bytes → Bytes → Bytes
  verify : UInt16 → Bytes → Bytes → Bytes → Bool
  aeadSeal : UInt16 → Bytes → Bytes → Bytes → Bytes → Bytes
  aeadOpen : UInt16 → Bytes → Bytes → Bytes → Bytes → Option Bytes
  certKey : Bytes → Bytes
  certScheme : Bytes → Option UInt16
  /-- RFC 8446 section 4.2.3: corresponding signing public-key parameters
  supplied by the PKI service. Signature parameters come from the certificate DER. -/
  signerKeyParameters : Bytes → Option Bytes
  beginsPath : Bytes → Bool
  /-- RFC 8446 sections 4.2.3 and 4.4.2.2: whether the certificate library
  validates one of this endpoint's own X.509 chains ("no valid certificate
  chain can be produced without it"), independently of TLS offers. -/
  ownChainValid : List Bytes → Bool
  /-- Sections 4.2.3 and 4.4.3: enforce the public-key algorithm and
  restrictions, including RSAE versus PSS OIDs, matching hash and MGF1 hash,
  PSS salt equal to digest length, and ECDSA curve and hash compatibility. -/
  keyCompatible : Bytes → UInt16 → Bool
  /-- Section 4.4.2.2: X.509 Key Usage, if present, has digitalSignature. -/
  signingAllowed : Bytes → Bool
  certificateSyntax : UInt8 → Bytes → Bool
  /-- RFC 7250 section 3 and RFC 8446 section 4.4.2.4: the authorization of a
  raw public key (certificate type 2) at the supplied millisecond time, with
  the requested server name only for a server key. X.509 certificates
  (type 0) never reach this service; they go through `x509`. -/
  chain : Side → UInt8 → Nat → List Bytes → Bytes → ChainResult
  /-- RFC 8446 section 4.4.2.4 and RFC 5280 section 6: X.509 path
  validation at a UTC time, for a peer role, over the exact `cert_data`
  list (first entry the target). On success it returns the effective
  subject public key of the validated target. `X509ServicesOk` binds it to
  the X.509 path specification. -/
  x509 : X509Spec.DateTime → X509Spec.Path.TlsCertificate.Peer → List Bytes →
    Except X509Spec.Path.Failure X509Spec.Path.Result
  issuedBy : Bytes → Bytes → Bool
  issuerOf : Bytes → Bytes → Bool
  oidRecognized : Bytes → Bool
  /-- Section 4.2.5: the recognized OID must occur, with every requested
  value. Key Usage matches by bit inclusion; Extended Key Usage matches by
  key-purpose OID inclusion. Extra certificate values remain allowed. -/
  matchesFilter : Bytes → OidFilter → Bool
  /-- Section 4.4.2.1: OCSP verification includes freshness at this time. -/
  ocsp : Bytes → Bytes → Nat → Bool
  fresh : Nat → Nat → Bytes

/-- RFC 8446 sections 7.1. -/
def text (s : String) : Bytes := s.toUTF8.toList
/-- RFC 8446 sections 7.1. -/
def zeros (h : HashAlg) : Bytes := List.replicate h.length 0

/-- HKDF-Extract is HMAC; Expand is the fixed RFC 5869 primitive.
Codec.label is exactly HkdfLabel with the tls13 prefix.
RFC 8446 sections 7.1. -/
def extract (k : Crypto) (h : HashAlg) (salt ikm : Bytes) := k.hmac h salt ikm
/-- RFC 8446 sections 7.1. -/
def expandLabel (w : Codec) (k : Crypto) (h : HashAlg)
    (secret label context : Bytes) (length : Nat) :=
  k.expand h secret (w.label (text "tls13 " ++ label) context length) length
/-- RFC 8446 sections 7.1. -/
def derive (w : Codec) (k : Crypto) (h : HashAlg)
    (secret : Bytes) (label : String) (transcript : Bytes) :=
  expandLabel w k h secret (text label) (k.hash h transcript) h.length
/-- RFC 8446 sections 4.4.4. -/
def finished (w : Codec) (k : Crypto) (h : HashAlg) (base transcript : Bytes) :=
  k.hmac h (expandLabel w k h base (text "finished") [] h.length) (k.hash h transcript)

/-- RFC 8446 sections 4.2.11 and 4.6.1. -/
structure Psk where
  identity : Bytes
  secret : Bytes
  hash : HashAlg
  external : Bool
  issuedAt : Nat
  lifetime : Nat
  ageAdd : UInt32
  earlyLimit : Nat
  suite : UInt16
  alpn : Option Bytes
  serverName : Bytes
  certificateChain : List Bytes
  /-- RFC 8446 section 4.4.2 and RFC 7250: the type of the certificate that
  authenticated the original session, 0 for X.509. -/
  certificateType : UInt8 := 0
  authenticationAt : Nat := 0
  externallySharedNames : List Bytes
  deriving DecidableEq, Repr

/-- RFC 8446 sections 4.4.2 and 4.4.3. -/
structure Credential where
  chain : List Bytes
  signingKey : Bytes
  schemes : List UInt16
  certificateType : UInt8 := 0
  deriving DecidableEq, Repr

/-- RFC 8446 section 8: the server instance's record of the 0-RTT handshakes
it accepted before this connection ("The server MUST ensure that any
instance of it ... would accept 0-RTT for the same 0-RTT handshake at most
once"). `accepted` holds their ClientHellos. `apparent` is the record's
answer for a ClientHello, an apparent replay; a store with false positives
(section 8.2, "such as Bloom filters") answers yes for more than it
recorded. `recorded`: it answers yes for every ClientHello it accepted
0-RTT for. `keyValidated`: section 8.2, "The server MUST derive the storage
key only from validated sections of the ClientHello"
(`Tls.ZeroRttValidatedEq`). The default is the record of an instance that
has accepted no 0-RTT. -/
structure ReplayRecord where
  accepted : List ClientHello := []
  apparent : ClientHello → Bool := fun _ => false
  recorded : ∀ ch ∈ accepted, apparent ch = true := by simp
  keyValidated : ∀ ch ch', Tls.ZeroRttValidatedEq ch ch' → apparent ch = apparent ch' := by simp

/-- Parameter support is not a hardcoded single-suite profile. Section 9.1's
mandatory and recommended algorithms constrain Config at initialization.
RFC 8446 sections 4.1.1 and 4.4.2. -/
structure Config where
  side : Side
  suites : List UInt16
  groups : List UInt16
  signatureAlgorithms : List UInt16
  certificateAlgorithms : List UInt16
  credentials : List Credential
  psks : List Psk
  serverName : Bytes
  alpn : List Bytes
  cachedSessionId : Option Bytes
  allowUnauthenticatedClient : Bool
  earlySkipLimit : Nat
  /-- Section 4.6.1: total resumption key material lifetime in milliseconds,
  measured from the original authentication rather than renewed per ticket. -/
  ticketMaterialLifetime : Nat
  /-- Section 4.2.10: a small local freshness tolerance in milliseconds. The
  RFC does not prescribe a numerical tolerance; it never changes ticket age. -/
  ticketAgeTolerance : Nat
  /-- Sections 4.3.2 and 4.6.2: the most CertificateRequest contexts one
  connection remembers, the main-handshake request included. The RFC sets no
  number; a request past it is refused with internal_error (section 6.2). -/
  requestLimit : Nat
  /-- Section 4.6.1: the most NewSessionTicket messages one connection
  issues or stores. The RFC sets no number. A server sends no more; a client
  ignores later tickets, which it is never required to use. -/
  ticketLimit : Nat
  /-- Sections 4 through 6: the most undrained effects the endpoint holds.
  An input whose effects do not fit is not taken until the queue drains. -/
  outputLimit : Nat
  certificateTypes : Bytes := [0, 2]
  /-- Sections 4.2.11 and 4.6.1: the same monotone millisecond clock as
  cached PSK issuance and receipt times, before the first tick. -/
  startTimeMs : Nat := 0
  /-- Section 4.4.2.4: the X.509 path validation policy (RFC 5280 section
  6.1.1 inputs other than the time and the trust anchors). -/
  x509 : X509Spec.Path.Config
  /-- Section 4.4.2.4: the trust anchors and locally held intermediates. -/
  trustStore : X509Spec.Path.TlsCertificate.TrustStore
  /-- Section 4.4.2.4: the trusted world clock's UTC time at each value of
  the millisecond clock `State.nowMs`. -/
  utc : Nat → X509Spec.DateTime
  /-- RFC 6125: the binary IP address a client checks the server certificate
  against, when it connects by address. Otherwise it checks `serverName`. -/
  serverAddress : Option Bytes := none
  /-- RFC 9001 section 8.2: what carries the handshake. Over QUIC the
  ClientHello and EncryptedExtensions carry quic_transport_parameters (57);
  over a byte stream they do not. -/
  transport : Tls.Transport := .stream
  /-- RFC 9001 section 8.2: this endpoint implements
  quic_transport_parameters, so over a byte stream it refuses the extension
  with unsupported_extension. -/
  quicCapable : Bool := false
  /-- Section 8: the server instance's 0-RTT record when this connection
  starts. A server accepts early data only for a ClientHello the record
  does not report (`SenderChecks`). -/
  replay : ReplayRecord := {}

/-- RFC 8446 sections 7.4.1 and 7.4.2: shared secrets preserve their
group's full width, including leading zeros; X25519 and X448 all-zero
results MUST be rejected. This constrains the actual agreement service,
whose failure is checked by ServerChecks before installing keys. -/
def SharedSecretOk (group : UInt16) (secret : Bytes) : Prop :=
  (group = 23 → secret.length = 32) ∧
  (group = 24 → secret.length = 48) ∧
  (group = 25 → secret.length = 66) ∧
  (group = 29 → secret.length = 32 ∧ secret ≠ List.replicate 32 0) ∧
  (group = 30 → secret.length = 56 ∧ secret ≠ List.replicate 56 0) ∧
  (group = 256 → secret.length = 256) ∧
  (group = 257 → secret.length = 384) ∧
  (group = 258 → secret.length = 512) ∧
  (group = 259 → secret.length = 768) ∧
  (group = 260 → secret.length = 1024)

/-- Engine limit on a private key-share value. RFC 8446 section 4.2.7 lists
the groups; the largest, ffdhe8192 (RFC 7919), has 1024-octet elements, and
the scalars of section 4.2.8.2 are at most 66 octets. -/
def privateKeyLimit : Nat := 1024

/-- RFC 8446 sections 4.2.8.1, 4.2.8.2 and 7.4: bind primitive public
validation and agreement to the protocol's definitions, including the
mandatory all-zero rejection. The public output obligation applies to
generated private values rather than arbitrary byte strings. A private
value is at most `privateKeyLimit` octets. -/
def GroupServicesOk (k : Crypto) (groups : List UInt16) : Prop :=
  ∀ group ∈ groups,
    (∀ peer, k.validPublic group peer = true → Tls.ShareValid group peer) ∧
    (∀ seed, Tls.SentShareValid group (k.publicKey group (k.privateKey group seed))) ∧
    (∀ privateValue peer secret, k.agree group privateValue peer = some secret →
      Tls.ShareValid group peer ∧ SharedSecretOk group secret) ∧
    (∀ seed, (k.privateKey group seed).length ≤ privateKeyLimit)

/-- RFC 8446 section 4.4.2.4: certificate signature algorithms using MD5
("MUST abort") or SHA-1 ("RECOMMENDED" abort, required here as SHOULDs are)
that path validation may never accept: md2WithRSAEncryption,
md5WithRSAEncryption, sha1WithRSAEncryption (RFC 8017 Appendix C),
dsa-with-sha1 (RFC 3279 section 2.2.2) and ecdsa-with-SHA1 (RFC 3279 section
2.2.3). The trust anchor's own signature is not a path signature (RFC 5280
section 6.1). -/
def weakCertificateSignatures : List X509Spec.Oid :=
  [[1, 2, 840, 113549, 1, 1, 2], [1, 2, 840, 113549, 1, 1, 4], [1, 2, 840, 113549, 1, 1, 5],
   [1, 2, 840, 10040, 4, 3], [1, 2, 840, 10045, 4, 1]]

/-- RFC 8446 sections 4.2.3 and 4.4.2, RFC 7250 section 3: the fixed
certificate service recognizes the actual protocol-spec DER syntax and
enforces both families' PSS certificate parameters, including the PSS signing
key's exact parameters when present. RSAE key parameters are not PSS
parameters. X.509 path validation is the `x509` service, sound and complete
for the X.509 path specification (RFC 8446 section 4.4.2.4). The key read
from a certificate entry is no longer than the entry: an X.509
subjectPublicKeyInfo is a field of the certificate (RFC 5280 section
4.1.2.7) and a raw public-key entry is the SubjectPublicKeyInfo itself
(RFC 7250 section 3). A key the service calls compatible with a scheme is a
key of the kind section 4.2.3 defines the scheme for: the rsaEncryption or
RSASSA-PSS OID, the ECDSA curve, the EdDSA key (`Tls.SchemeKey`). -/
def CertificateServicesOk (k : Crypto) (cfg : Config) : Prop :=
  (∀ bytes, k.certificateSyntax 0 bytes = true ↔ Tls.DerX509v3 bytes) ∧
  (∀ bytes, k.certificateSyntax 2 bytes = true ↔ Tls.DerSubjectPublicKeyInfo bytes) ∧
  (∀ certificate scheme hash pssKeyOid, k.beginsPath certificate = false →
    k.certScheme certificate = some scheme →
    Tls.signatureParameters scheme = some (.pss hash pssKeyOid) →
    Tls.CertificatePssSignatureOk hash certificate
      (if pssKeyOid then k.signerKeyParameters certificate else none)) ∧
  X509Spec.Path.TlsCertificate.ServiceOk cfg.x509 cfg.trustStore k.x509 ∧
  (∀ alg key tbs signature, cfg.x509.signature alg key tbs signature →
    alg.algorithm ∉ weakCertificateSignatures) ∧
  (∀ bytes, (k.certKey bytes).length ≤ bytes.length) ∧
  (∀ cert scheme, k.keyCompatible cert scheme = true →
    ∃ key, Tls.EntryKey cert key ∧ Tls.SchemeKey scheme key)

/-- RFC 8446 section 7.1: Codec.label serializes the complete HkdfLabel;
expandLabel supplies the tls13 prefix before invoking it. -/
def HkdfLabelEncoding (label context : Bytes) (length : Nat) : Bytes :=
  Tls.be 2 length ++ Tls.be 1 label.length ++ label ++
    Tls.be 1 context.length ++ context

/-- RFC 8446 sections 4 and 5.1: the octet count of the handshake message
that begins `bytes`, read from its four-octet header alone: one octet of
`msg_type`, then the 24-bit `length` of the body. A receiver learns from
the header whether a message is complete, without parsing the body. -/
def frameLength : Bytes → Option Nat
  | _ :: a :: b :: c :: _ => some (4 + (a.toNat * 65536 + b.toNat * 256 + c.toNat))
  | _ => none

/-- RFC 8446 section 5.1: `bytes` is one whole handshake message `frame`,
whose header gives its exact length, followed by `rest`. -/
def Frame (bytes frame rest : Bytes) : Prop :=
  bytes = frame ++ rest ∧ frameLength frame = some frame.length

/-- RFC 8446 section 5.1: no whole message begins `bytes`. Its header is
cut short, or it declares more octets than have arrived. -/
def Incomplete (bytes : Bytes) : Prop :=
  ∀ n, frameLength bytes = some n → bytes.length < n

/-- RFC 8446 section 4: successful decoding consumes exactly the protocol
encoding of one syntactically valid message and retains the exact suffix.
Given one whole message, as its header measures it, the decoder returns a
verdict rather than asking for more octets. These are obligations on the
supplied parser, not assumptions about peer input. -/
def CodecFraming (w : Codec) : Prop :=
  (∀ bytes m rest, w.decode bytes = .message m rest →
    bytes = w.encode m ++ rest ∧ w.encodable m) ∧
  (∀ frame, frameLength frame = some frame.length → w.decode frame ≠ .incomplete)

theorem be3_frameLength (t : UInt8) (n : Nat) (small : n < 2 ^ 24) (rest : Bytes) :
    frameLength (Tls.u8 t ++ Tls.be 3 n ++ rest) = some (4 + n) := by
  simp [Tls.u8, Tls.be, List.range_succ, frameLength]
  omega

/-- The header of an encoded message measures exactly that message. -/
theorem frameLength_encode (w : Codec) (m : Body) (small : m.enc.length < 2 ^ 24) (rest : Bytes) :
    frameLength (w.encode m ++ rest) = some (w.encode m).length := by
  have length : (w.encode m).length = 4 + m.enc.length := by
    simp [Codec.encode, Tls.handshakeG, Tls.u8, Tls.be]
    omega
  rw [length]
  simpa [Codec.encode, Tls.handshakeG, List.append_assoc] using
    be3_frameLength m.msgType m.enc.length small (m.enc ++ rest)

theorem frameLength_four {bytes : Bytes} {n : Nat} (framed : frameLength bytes = some n) :
    4 ≤ n ∧ n < 4 + 2 ^ 24 := by
  match bytes, framed with
  | _ :: a :: b :: c :: _, framed =>
    simp only [frameLength, Option.some.injEq] at framed
    have := a.toNat_lt
    have := b.toNat_lt
    have := c.toNat_lt
    omega

theorem frameLength_take {bytes : Bytes} {n : Nat} (framed : frameLength bytes = some n) :
    frameLength (bytes.take n) = some n := by
  have four := (frameLength_four framed).1
  match bytes, framed with
  | _ :: _ :: _ :: _ :: _, framed =>
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 4 := ⟨n - 4, by omega⟩
    simpa [frameLength, List.take_succ_cons] using framed

/-- Section 5.1: a header-complete message splits off by its length alone. -/
theorem Frame.split {bytes : Bytes} {n : Nat} (framed : frameLength bytes = some n)
    (enough : n ≤ bytes.length) : Frame bytes (bytes.take n) (bytes.drop n) := by
  refine ⟨(List.take_append_drop n bytes).symm, ?_⟩
  rw [List.length_take_of_le enough]
  exact frameLength_take framed

/-- Every buffer either begins with a whole message or is incomplete. -/
theorem frame_or_incomplete (bytes : Bytes) :
    (∃ frame rest, Frame bytes frame rest) ∨ Incomplete bytes := by
  cases framed : frameLength bytes with
  | none => exact Or.inr fun n found => by rw [framed] at found; cases found
  | some n =>
    by_cases enough : n ≤ bytes.length
    · exact Or.inl ⟨_, _, Frame.split framed enough⟩
    · exact Or.inr fun n' found => by
        rw [framed] at found
        cases found
        omega

theorem Frame.four {bytes frame rest : Bytes} (framed : Frame bytes frame rest) :
    4 ≤ frame.length ∧ rest.length + 4 ≤ bytes.length := by
  have := (frameLength_four framed.2).1
  rw [framed.1, List.length_append]
  omega

theorem Incomplete.length_lt {bytes : Bytes} (incomplete : Incomplete bytes) :
    bytes.length < 4 + 2 ^ 24 := by
  cases framed : frameLength bytes with
  | none =>
    match bytes, framed with
    | [], _ | [_], _ | [_, _], _ | [_, _, _], _ => simp
  | some n => exact Nat.lt_trans (incomplete n framed) (frameLength_four framed).2

/-- The decoder, handed one whole message, consumes all of it. -/
theorem CodecFraming.whole {w : Codec} (framing : CodecFraming w) {bytes frame rest rest' : Bytes}
    {m : Body} (framed : Frame bytes frame rest) (decoded : w.decode frame = .message m rest') :
    rest' = [] ∧ frame = w.encode m := by
  obtain ⟨same, valid⟩ := framing.1 frame m rest' decoded
  have header := frameLength_encode w m valid.2 rest'
  rw [← same, framed.2] at header
  have lengths := congrArg List.length same
  simp only [List.length_append] at lengths
  have header := Option.some.inj header
  have empty : rest'.length = 0 := by omega
  have := List.length_eq_zero_iff.mp empty
  subst this
  simpa using same

theorem CodecFraming.progress {w : Codec} (framing : CodecFraming w)
    {bytes rest : Bytes} {m : Body} (decoded : w.decode bytes = .message m rest) :
    rest.length + 4 ≤ bytes.length := by
  rw [(framing.1 bytes m rest decoded).1]
  simp [Codec.encode, Tls.handshakeG, Tls.u8, Tls.be]
  omega

/-- RFC 8446 section 5.2: every AEAD the service implements adds exactly its
fixed expansion, which MUST NOT exceed 255 octets. -/
def AeadServicesOk (k : Crypto) : Prop :=
  ∀ s info, k.suite s = some info → info.expansion ≤ 255 ∧
    ∀ key nonce header plaintext,
      (k.aeadSeal s key nonce header plaintext).length = plaintext.length + info.expansion

/-- RFC 8446 sections 5.1--5.3 and 7.3: record serialization and the
mathematical service lengths. These bind the supplied functions to the wire
specification; merely naming a function `recordBytes` or `header` is not
an encoding contract. -/
structure RecordServicesOk (w : Codec) (k : Crypto) : Prop where
  recordBytes : ∀ r, w.recordBytes r = Tls.tlsPlaintextG.enc r
  header : ∀ kind version length,
    w.header kind version length = [kind] ++ Tls.u16 version ++ Tls.be 2 length
  expandLength : ∀ h secret label length, (k.expand h secret label length).length = length
  /-- Sections 4.4.1 and 7.1: a digest and an HKDF-Extract output are
  `Hash.length` octets. -/
  hashLength : ∀ h bytes, (k.hash h bytes).length = h.length
  hmacLength : ∀ h key bytes, (k.hmac h key bytes).length = h.length
  nonceParameters : ∀ s info, k.suite s = some info →
    Tls.AeadNonceParametersOk info.nonceMin info.nonceMax
  /-- Appendix B.4: a suite identifies its handshake HKDF hash. The
  crypto service cannot reinterpret a registered wire identifier. -/
  suiteHash : ∀ s info, k.suite s = some info → Tls.suiteHash s = some info.hash

/-- RFC 8701 sections 2, 3.2 and 4.2: GREASE values are reserved ("no
longer available"), and "Servers MUST NOT negotiate any GREASE value",
"Clients MUST NOT negotiate any GREASE value". The engine negotiates
groups from `groups`, CertificateVerify schemes from its credentials'
`schemes` and protocols from `alpn`, so none of them holds a GREASE value.
(Cipher suites need no clause: a supported suite has a TLS 1.3 hash, which
no GREASE value has.) -/
def GreaseFree (cfg : Config) : Prop :=
  (∀ g ∈ cfg.groups, ¬ Tls.IsGrease g) ∧
  (∀ cred ∈ cfg.credentials, ∀ s ∈ cred.schemes, ¬ Tls.IsGrease s) ∧
  (∀ n ∈ cfg.alpn, ¬ Tls.IsGreaseAlpn n)

/-- RFC 8446 sections 4.2.3 and 4.4.3. -/
def legacySignature (s : UInt16) : Bool :=
  [0x0201, 0x0203, 0x0401, 0x0501, 0x0601].contains s
/-- RFC 8446 sections 4.2.3. -/
def unallocatedSignature (s : UInt16) : Bool :=
  s.toNat / 256 ≤ 6 && s.toNat % 256 ≤ 3 &&
  !([0x0201, 0x0203, 0x0401, 0x0403, 0x0501, 0x0503, 0x0601, 0x0603] :
    List UInt16).contains s

/-- Engine limit. RFC 8446 section 4.6.3 updates only application keys, so
every protected handshake message of one side goes under one key. A server
sends at most five (EncryptedExtensions, CertificateRequest, Certificate,
CertificateVerify, Finished), a client three. A message is under 2^24 + 4
octets (section 4), which is 1025 records of 2^14 octets (section 5.1).
Section 5.5's limits for the defined suites are far above this
(AES-GCM: 2^24.5 records). -/
def handshakeRecords : Nat := 5 * 1025

/-- RFC 8446 sections 4.2.3 and 4.4.3: a credential's schemes are
CertificateVerify schemes (RSASSA-PKCS1-v1_5 and SHA-1 "refer solely to
signatures which appear in certificates"), its private key is the key of
its leaf certificate, and a signature fits `opaque signature<0..2^16-1>`. -/
def CredentialsOk (k : Crypto) (cfg : Config) : Prop :=
  ∀ cred ∈ cfg.credentials, ∀ s ∈ cred.schemes,
    legacySignature s = false ∧ unallocatedSignature s = false ∧
    ∀ leaf rest, cred.chain = leaf :: rest → k.keyCompatible leaf s = true → ∀ content,
      k.verify s (k.certKey leaf) content (k.sign s cred.signingKey content) = true ∧
      (k.sign s cred.signingKey content).length < 2 ^ 16

/-- RFC 8446 section 4.1.2 and Appendix C.1: the entropy source returns as
many octets as it is asked for. -/
def FreshOk (k : Crypto) : Prop := ∀ draw length, (k.fresh draw length).length = length

/-- RFC 8446 sections 4.2.3, 4.2.8, 4.4.2, 4.4.3, 4.6.3, 5.3, 5.5, 7.1, 7.4
and 9.1, and RFC 8701 (`GreaseFree`). The `outputLimit` clause gives the
effect queue room for everything one peer record can produce: a ticket
effect for each ticket still storable, the two handshake completion effects,
and the four effects of a fatal alert. Every suite's record limit leaves
room for a full handshake flight under one key and one more record for a
fatal alert (`handshakeRecords`), every credential signs
(`CredentialsOk`), and the entropy source returns the octets asked
for (`FreshOk`). -/
def Supported (w : Codec) (k : Crypto) (cfg : Config) : Prop :=
  0x1301 ∈ cfg.suites ∧ 0x1302 ∈ cfg.suites ∧ 0x1303 ∈ cfg.suites ∧
  23 ∈ cfg.groups ∧ 29 ∈ cfg.groups ∧
  0x0804 ∈ cfg.signatureAlgorithms ∧ 0x0403 ∈ cfg.signatureAlgorithms ∧
  0x0401 ∈ cfg.certificateAlgorithms ∧ 0x0804 ∈ cfg.certificateAlgorithms ∧
  0x0403 ∈ cfg.certificateAlgorithms ∧
  (∀ s ∈ cfg.suites, ∃ info, k.suite s = some info ∧
    8 ≤ info.nonceMax ∧ max 8 info.nonceMin ≤ info.nonceMax ∧
    info.expansion ≤ 255 ∧ handshakeRecords < info.recordLimit ∧ info.recordLimit ≤ 2 ^ 64 ∧
    ((s = 0x1301 ∨ s = 0x1302) → info.recordLimit * info.recordLimit < 2 ^ 49)) ∧
  w.retryRandom.length = 32 ∧ 0 < cfg.ticketMaterialLifetime ∧
  GroupServicesOk k cfg.groups ∧ CertificateServicesOk k cfg ∧
  w.retryRandom = Tls.helloRetryRequestRandom ∧
  (∀ label context length, w.label label context length = HkdfLabelEncoding label context length) ∧
  CodecFraming w ∧ AeadServicesOk k ∧ cfg.ticketLimit + 6 ≤ cfg.outputLimit ∧
  RecordServicesOk w k ∧ CodecExtensions w ∧ GreaseFree cfg ∧ CredentialsOk k cfg ∧
  FreshOk k

/-- RFC 8446 sections 4. -/
inductive Phase where
  | start | answerHello | retryHello | encryptedExtensions | serverAuth
  | serverCertificate | serverVerify | serverFinished | clientStart
  | clientCertificate | clientVerify | clientFinished | connected
  deriving DecidableEq, Repr

/-- RFC 8446 sections 4.4.4, 4.5, 4.6 and 7.2. The application tag
alternates on each key change. It distinguishes adjacent keys for record
boundaries and `sentFlight`; key derivation uses the previous secret, not
a generation number. No unbounded generation counter is retained. -/
inductive Epoch where
  | plaintext | early | handshake | application (tag : Bool)
  deriving DecidableEq, Repr

/-- RFC 8446 sections 5.3 and 7.3. -/
structure Traffic where
  epoch : Epoch := .plaintext
  secret : Bytes := []
  sequence : Nat := 0
  deriving DecidableEq, Repr

/-- RFC 8446 sections 4.6.2. -/
structure AuthResponse where
  request : CertificateRequest
  transcript : Bytes
  certificate : Option Certificate := none
  /-- Section 4.4.3: the key the response's CertificateVerify is checked with. -/
  key : Option Bytes := none
  awaitingVerify : Bool := false
  awaitingFinished : Bool := false
  deriving DecidableEq, Repr

/-- What one step hands the caller, in order (sections 4 through 7). -/
inductive Effect where
  | wire (bytes : Bytes)
  | application (bytes : Bytes) (early : Bool)
  | parameters (suite : UInt16) (alpn : Option Bytes) (serverName : Bytes)
  | groups (preferences : List UInt16)
  | ticket (psk : Psk)
  | peerAlert (description : UInt8)
  | cleanEnd
  | truncatedEnd
  | closeWrite
  | failed (description : UInt8)
  | log (description : UInt8)
  | exported (bytes : Bytes) (early : Bool)
  deriving DecidableEq, Repr

/-- A sealed record (RFC 8446 section 5.3: records leave in the order they
were sealed). -/
def Effect.isWire : Effect → Bool
  | .wire _ => true
  | _ => false

/-- RFC 8446 sections 4, 5, 6 and 7. -/
structure State where
  nowMs : Nat := 0
  phase : Phase := .start
  firstHello : Option ClientHello := none
  hello : Option ClientHello := none
  retry : Option ServerHello := none
  serverHello : Option ServerHello := none
  transcript : Bytes := []
  initialTranscript : Bytes := []
  suite : UInt16 := 0
  hash : HashAlg := .sha256
  psk : Option Psk := none
  selectedPsk : Option Nat := none
  localShares : List (UInt16 × Bytes) := []
  randomCounter : Nat := 0
  handshakeSecret : Bytes := []
  masterSecret : Bytes := []
  clientHandshakeSecret : Bytes := []
  serverHandshakeSecret : Bytes := []
  clientApplicationSecret : Bytes := []
  serverApplicationSecret : Bytes := []
  exporterMaster : Bytes := []
  earlyExporterMaster : Bytes := []
  resumptionMaster : Bytes := []
  read : Traffic := {}
  write : Traffic := {}
  incomingFragment : Bytes := []
  /-- Section 5.1: the effects of a committed send that have not left yet,
  in order. Their records were sealed at send time; `.flush` emits them. -/
  outgoing : List Effect := []
  incomingEpoch : Epoch := .plaintext
  outgoingEpoch : Epoch := .plaintext
  earlyOffered : Bool := false
  earlyAccepted : Bool := false
  earlyEnded : Bool := false
  earlySent : Nat := 0
  earlyReceived : Nat := 0
  earlySkipped : Nat := 0
  earlySkipEnded : Bool := false
  earlySuite : UInt16 := 0
  earlyHash : HashAlg := .sha256
  authenticationAt : Nat := 0
  earlyRead : Option Traffic := none
  earlyWrite : Option Traffic := none
  selectedAlpn : Option Bytes := none
  peerGroups : List UInt16 := []
  initialRequest : Option CertificateRequest := none
  peerCertificate : Option Certificate := none
  /-- Sections 4.4.2.4 and 4.4.3: the key the peer's CertificateVerify is
  checked with, as validation of `peerCertificate` returned it. -/
  peerKey : Option Bytes := none
  ownCertificate : Option Certificate := none
  ownCertificateType : UInt8 := 0
  peerCertificateType : UInt8 := 0
  requests : List CertificateRequest := []
  requestContexts : List Bytes := []
  response : Option AuthResponse := none
  ticketNonces : List Bytes := []
  tickets : List Psk := []
  firstServerMessage : Bool := false
  serverFinished : Bool := false
  clientFinished : Bool := false
  updatePending : Bool := false
  readCanceled : Bool := false
  readClosed : Bool := false
  writeCanceled : Bool := false
  writeClosed : Bool := false
  failed : Bool := false
  deriving DecidableEq, Repr

/-- RFC 8446 sections 4.4.1. -/
def append (w : Codec) (c : State) (m : Body) :=
  { c with transcript := c.transcript ++ w.encode m }

/-- RFC 8446 sections 4.4.4. -/
def localFinished (cfg : Config) (c : State) : Bool :=
  if cfg.side = .server then c.serverFinished else c.clientFinished
/-- RFC 8446 sections 4.4.4. -/
def peerFinished (cfg : Config) (c : State) : Bool :=
  if cfg.side = .server then c.clientFinished else c.serverFinished

/-- RFC 8446 sections 4.1.2. -/
def helloOf (c : State) : ClientHello :=
  c.hello.getD ⟨0, [], [], [], [], none⟩
/-- RFC 8446 sections 4.1.3. -/
def serverOf (c : State) : ServerHello :=
  c.serverHello.getD ⟨0, [], [], 0, 0, none⟩
/-- RFC 8446 sections 4.2.8. -/
def offered (w : Codec) (ch : ClientHello) (g : UInt16) : Prop :=
  ∃ ks, ExtIs w ch.exts 51 (.shares ks) ∧ ∃ entry ∈ ks, entry.group = g
/-- RFC 8446 sections 4.2.7. -/
def grouped (w : Codec) (ch : ClientHello) (g : UInt16) : Prop :=
  ∃ gs, ExtIs w ch.exts 10 (.groups gs) ∧ g ∈ gs
/-- RFC 8446 sections 4.2.3. -/
def sigs (w : Codec) (es : List Extension) (ss : List UInt16) : Prop :=
  ExtIs w es 13 (.schemes ss)
/-- RFC 8446 sections 4.2.3. -/
def certSigs (w : Codec) (es : List Extension) (ss : List UInt16) : Prop :=
  ExtIs w es 50 (.schemes ss) ∨ (¬ Has es 50 ∧ sigs w es ss)
/-- RFC 8446 sections 4.2.9. -/
def modes (w : Codec) (ch : ClientHello) (mode : UInt8) : Prop :=
  ∃ ms, ExtIs w ch.exts 45 (.modes ms) ∧ mode ∈ ms
/-- RFC 8446 sections 4.6.1. -/
def nameOf (w : Codec) (ch : ClientHello) : Bytes :=
  match (findExt ch.exts 0).bind (w.extension .ch 0) with
  | some (.names ns) => ((ns.find? fun n => n.nameType == 0).map Tls.ServerName.name).getD []
  | _ => []

/-- RFC 8446 sections 4.2.3. -/
def sha1 (s : UInt16) : Bool := s == 0x0201 || s == 0x0203

/-- A list of mandatory checks paired with the alert for failure. Lists
are evaluated in order; a failed earlier check cannot be bypassed by choosing
a different alert. Neither checks nor their results are event inputs.
RFC 8446 sections 6. -/
abbrev Checks := List (Prop × UInt8)

/-- RFC 8446 sections 6. -/
def Good (cs : Checks) : Prop := ∀ p ∈ cs, p.1

/-- RFC 8446 sections 6. -/
noncomputable def fault : Checks → Option UInt8
  | [] => none
  | (p, a) :: rest => if p then fault rest else some a

/-- RFC 8446 sections 4.2. -/
def extChecks (w : Codec) (p : Place) (es : List Extension)
    (sent : Option (List Extension) := none) (cookie : Bool := false) : Checks :=
  [((extTypes es).Nodup, (47 : UInt8)),
   ((∀ e ∈ es, ∀ ps, placements e.etype = some ps → p ∈ ps), 47),
   ((∀ e ∈ es, interpreted e.etype = true → (w.extension p e.etype e.data).isSome), 50)] ++
  (match sent with
   | none => []
   | some xs => [(Responses xs es cookie, 110)])

/-- Section 4.2.11.2, including the synthetic hash after a retry.
RFC 8446 sections 4.2.11.2. -/
def binderTranscript (w : Codec) (k : Crypto) (h : HashAlg)
    (c : State) (ch : ClientHello) : Bytes :=
  (match c.firstHello, c.retry with
   | some first, some retry =>
       w.messageHash (k.hash h (w.encode (.clientHello first))) ++ w.encode (.serverHello retry)
   | _, _ => []) ++ w.truncateHello ch

/-- RFC 8446 sections 4.2.11.2 and 7.1. -/
def binder (w : Codec) (k : Crypto) (c : State) (ch : ClientHello) (p : Psk) :=
  let early := extract k p.hash (zeros p.hash) p.secret
  let key := derive w k p.hash early (if p.external then "ext binder" else "res binder") []
  finished w k p.hash key (binderTranscript w k p.hash c ch)

/-- RFC 8446 sections 4.2.11. -/
def pskByIdentity (cfg : Config) (identity : Bytes) : Option Psk :=
  cfg.psks.find? fun p => p.identity == identity

/-- The sender must support every parameter advertised, and generate every
share independently. Share generation seeds are saved local private values.
Every extension it sends has a valid body for the ClientHello (section 4.2
and the extension grammars), and every host_name is a DNS host name (RFC
6066 section 3). Each offered identity names the one configured PSK that
`pskByIdentity` finds, and a resumption PSK's hash is its ticket suite's
hash (sections 4.2.11 and 4.6.1).
RFC 8446 sections 4.1.2, 4.2, 4.2.11 and 4.6.1, RFC 6066 section 3. -/
def SentHello (w : Codec) (k : Crypto) (cfg : Config) (now : Nat)
    (c : State) (ch : ClientHello) : Prop :=
  ch.legacyVersion = 0x0303 ∧
  (c.firstHello = none → ch.random = k.fresh c.randomCounter 32) ∧
  (ch.legacySessionId = [] ∨ ch.legacySessionId.length = 32 ∨
    cfg.cachedSessionId = some ch.legacySessionId) ∧
  (c.retry = none → ch.legacySessionId ≠ [] →
    cfg.cachedSessionId ≠ some ch.legacySessionId →
    ch.legacySessionId = k.fresh (c.randomCounter + 1) 32) ∧
  (∀ s ∈ ch.cipherSuites, s ∈ cfg.suites) ∧
  (c.retry = none → ¬ Has ch.exts 44) ∧
  (cfg.serverName ≠ [] → nameOf w ch = cfg.serverName) ∧
  (∀ vs, ExtIs w ch.exts 43 (.versions vs) → vs = [0x0304]) ∧
  (∀ gs, ExtIs w ch.exts 10 (.groups gs) → ∀ g ∈ gs, g ∈ cfg.groups) ∧
  (∀ ss, sigs w ch.exts ss →
    (∀ s ∈ ss, (s ∈ cfg.signatureAlgorithms ∨ s ∈ cfg.certificateAlgorithms) ∧
      unallocatedSignature s = false) ∧
    ∀ (i j : Nat) (a b : UInt16), i < j → ss[i]? = some a → ss[j]? = some b → sha1 a = true → sha1 b = true) ∧
  (∀ ss, ExtIs w ch.exts 50 (.schemes ss) →
    (∀ s ∈ ss, s ∈ cfg.certificateAlgorithms ∧ unallocatedSignature s = false) ∧
    ∀ (i j : Nat) (a b : UInt16), i < j → ss[i]? = some a → ss[j]? = some b → sha1 a = true → sha1 b = true) ∧
  (∀ ks, ExtIs w ch.exts 51 (.shares ks) →
    (ks.map Tls.KeyShareEntry.group).Nodup ∧
    (∃ gs, ExtIs w ch.exts 10 (.groups gs) ∧ (ks.map Tls.KeyShareEntry.group).Sublist gs) ∧
    (∀ entry ∈ ks, ∃ secret, (entry.group, secret) ∈ c.localShares ∧
      k.publicKey entry.group secret = entry.keyExchange ∧
      k.validPublic entry.group entry.keyExchange = true) ∧
    (c.localShares.map Prod.fst).Nodup) ∧
  (∀ o, ExtIs w ch.exts 41 (.offeredPsks o) →
    ∀ (i : Nat) (identity : PskIdentity), o.identities[i]? = some identity →
      ∃ p, pskByIdentity cfg identity.identity = some p ∧
        (∃ suite ∈ ch.cipherSuites, ∃ info, k.suite suite = some info ∧ info.hash = p.hash) ∧
        (p.external = false → (k.suite p.suite).map SuiteInfo.hash = some p.hash) ∧
        (∀ retry, c.retry = some retry → (k.suite retry.cipherSuite).map SuiteInfo.hash = some p.hash) ∧
        o.binders[i]? = some (binder w k c ch p) ∧
        (if p.external then identity.obfuscatedTicketAge = 0 else
          p.issuedAt ≤ now ∧ now - p.issuedAt ≤ min p.lifetime 604800 * 1000 ∧
          now - p.authenticationAt ≤ cfg.ticketMaterialLifetime ∧
          identity.obfuscatedTicketAge = UInt32.ofNat (now - p.issuedAt + p.ageAdd.toNat) ∧
          (p.certificateType = 0 → X509Spec.Path.TlsCertificate.SavedDnsIdentity
            cfg.x509.recognition p.certificateChain (nameOf w ch)) ∧
          (nameOf w ch = p.serverName ∨ nameOf w ch ∈ p.externallySharedNames))) ∧
  (∀ t ∈ ([19, 20] : List UInt16), ∀ kinds,
    ExtIs w ch.exts t (.certificateTypes kinds) → ∀ kind ∈ kinds,
      kind ∈ cfg.certificateTypes ∧ (kind = 0 ∨ kind = 2)) ∧
  (∀ ns, ExtIs w ch.exts 0 (.names ns) → (ns.map Tls.ServerName.nameType).Nodup ∧
    ∀ n ∈ ns, n.nameType = 0 → Tls.DnsHostName n.name) ∧
  (∀ e ∈ ch.exts, Tls.QuicExt cfg.transport .ch e.etype ∨ Tls.ExtBodyValid .ch e.etype e.data) ∧
  (cfg.transport = .quic ↔ Has ch.exts 57) ∧
  (Has ch.exts 42 → ∃ o p, ExtIs w ch.exts 41 (.offeredPsks o) ∧
    o.identities.head?.map Tls.PskIdentity.identity = some p.identity ∧
    pskByIdentity cfg p.identity = some p ∧
    0 < p.earlyLimit ∧ p.suite ∈ ch.cipherSuites ∧
    (k.suite p.suite).map SuiteInfo.hash = some p.hash ∧
    (∀ ns, ExtIs w ch.exts 16 (.protocols ns) → ∀ n, p.alpn = some n → n ∈ ns))

/-- Receiver checks do not negotiate from legacy_version. A TLS 1.3-only
endpoint rejects an offer lacking TLS 1.3. The optional share-list checks a
server MAY perform are deliberately not acceptance requirements. The last
check is section 4.2.10 ("it MUST supply both the "pre_shared_key" and
"early_data" extensions"): a hello with early_data and no pre_shared_key
lacks an extension mandatory for what it negotiates (section 6.2
"missing_extension"), as `Tls.ClientHelloFault.earlyDataWithoutPsk` states.
RFC 8446 sections 4.1.2, 4.2 and 4.2.10. -/
def helloChecks (w : Codec) (ch : ClientHello) : Checks :=
  extChecks w .ch ch.exts ++
  [((∀ e ∈ ch.exts, e.etype = 21 → Tls.PaddingBody e.data), 47),
   (Has ch.exts 43, 70),
   ((∃ vs, ExtIs w ch.exts 43 (.versions vs) ∧ 0x0304 ∈ vs), 70),
   (ch.legacyCompressionMethods = [0], 47),
   ((¬ Has ch.exts 41 → Has ch.exts 13 ∧ Has ch.exts 10), 109),
   ((Has ch.exts 10 ↔ Has ch.exts 51), 109),
   ((Has ch.exts 41 → Has ch.exts 45), 109),
   ((Has ch.exts 41 → ch.exts.getLast?.map Tls.Extension.etype = some 41), 47),
   ((∀ o, ExtIs w ch.exts 41 (.offeredPsks o) →
      o.identities.length = o.binders.length), 47),
   (ch.legacyVersion ≠ 0x0300, 70),
   ((∀ ns, ExtIs w ch.exts 0 (.names ns) → (ns.map Tls.ServerName.nameType).Nodup), 47),
   ((Has ch.exts 42 → Has ch.exts 41), 109)]

/-- RFC 8446 section 4.2.2: "Clients MUST NOT use cookies in their initial
ClientHello in subsequent connections." This endpoint keeps the state of
every HelloRetryRequest it sends (`State.retry`), so a ClientHello that
arrives before one carries a cookie this endpoint never issued: a
semantically invalid message (section 6, illegal_parameter), as
`Tls.ClientHelloFault.unrequestedCookie` states for a server that keeps
state. -/
@[simp] def cookieChecks (c : State) (ch : ClientHello) : Checks :=
  [((c.retry = none → ¬ Has ch.exts 44), 47)]

/-- RFC 8446 section 4.6.1: "Servers MUST NOT use any value greater than
604800 seconds (7 days)." A larger ticket_lifetime is a semantically invalid
field (section 6, illegal_parameter), as
`Tls.NewSessionTicketFault.lifetime` states. -/
@[simp] def ticketChecks (t : NewSessionTicket) : Checks :=
  [(t.ticketLifetime.toNat ≤ 604800, 47)]

/-- All fields not explicitly permitted to change remain identical, including
extension order. Only incompatible PSKs may be removed; ages and binders are
recomputed by SentHello on the sending side and by selected-binder validation
on the receiving side. Unknown PSK hashes cannot justify removal at a server,
which therefore allows removal there as the section 4.1.2 SHOULD comparison
requires only checking what the server can know. Removal is by position
(`keep`): each removed identity, not only each identity name that no longer
appears, must be incompatible, so a compatible PSK listed twice cannot lose
one of its entries.
RFC 8446 sections 4.1.2. -/
def RetryHello (w : Codec) (k : Crypto) (cfg : Config)
    (first : ClientHello) (retry : ServerHello) (ch : ClientHello) : Prop :=
  ch.legacyVersion = first.legacyVersion ∧ ch.random = first.random ∧
  ch.legacySessionId = first.legacySessionId ∧ ch.cipherSuites = first.cipherSuites ∧
  ch.legacyCompressionMethods = first.legacyCompressionMethods ∧
  ¬ Has ch.exts 42 ∧
  findExt ch.exts 44 = findExt retry.exts 44 ∧
  (let unchanged := fun (es : List Extension) => es.filter fun e =>
    !([21, 41, 42, 44, 51] : List UInt16).contains e.etype
   unchanged ch.exts = unchanged first.exts) ∧
  (∀ g, ExtIs w retry.exts 51 (.selectedGroup g) →
    ∃ share, ExtIs w ch.exts 51 (.shares [share]) ∧ share.group = g) ∧
  (¬ Has retry.exts 51 → findExt ch.exts 51 = findExt first.exts 51) ∧
  (∀ old, ExtIs w first.exts 41 (.offeredPsks old) →
    ∃ keep : List Bool, keep.length = old.identities.length ∧
      (∀ (i : Nat) (identity : PskIdentity), old.identities[i]? = some identity →
        keep[i]? = some false → ∀ p, pskByIdentity cfg identity.identity = some p →
          (k.suite retry.cipherSuite).map SuiteInfo.hash ≠ some p.hash) ∧
      (if ((old.identities.zip keep).filter (·.2)) = [] then ¬ Has ch.exts 41 else
        ∃ fresh, ExtIs w ch.exts 41 (.offeredPsks fresh) ∧
          fresh.identities.map Tls.PskIdentity.identity =
            ((old.identities.zip keep).filter (·.2)).map (·.1.identity))) ∧
  (¬ Has first.exts 41 → ¬ Has ch.exts 41) ∧
  (∀ e ∈ ch.exts, e.etype = 21 → ∀ b ∈ e.data, b = 0)

/-- The same permitted mutation slots must stay in the same relative
positions; padding, early_data and cookie are the only position exceptions.
RFC 8446 sections 4.1.2. -/
def RetryOrder (first ch : ClientHello) : Prop :=
  (extTypes (ch.exts.filter fun e => !([21, 44] : List UInt16).contains e.etype)) =
  (extTypes (first.exts.filter fun e =>
    !([21, 42, 44] : List UInt16).contains e.etype &&
      (e.etype != 41 || decide (Has ch.exts 41))))

/-- RFC 8446 sections 4.2.11. -/
def selectedIndex (w : Codec) (sh : ServerHello) : Option Nat :=
  match (findExt sh.exts 41).bind (w.extension .sh 41) with
  | some (.selectedPsk i) => some i.toNat
  | _ => none

/-- RFC 8446 sections 4.2.8. -/
def selectedShare (w : Codec) (sh : ServerHello) : Option KeyShareEntry :=
  match (findExt sh.exts 51).bind (w.extension .sh 51) with
  | some (.share entry) => some entry
  | _ => none

/-- RFC 8446 sections 4.2.11. -/
def selectedIdentity (w : Codec) (ch : ClientHello) (i : Nat) : Option PskIdentity :=
  match (findExt ch.exts 41).bind (w.extension .ch 41) with
  | some (.offeredPsks o) => o.identities[i]?
  | _ => none

/-- RFC 8446 sections 4.2.11. -/
def selectedPsk (w : Codec) (cfg : Config) (ch : ClientHello) (sh : ServerHello) : Option Psk :=
  (selectedIndex w sh).bind fun i =>
    (selectedIdentity w ch i).bind fun identity => pskByIdentity cfg identity.identity

/-- RFC 8446 sections 4.2.11.2. -/
def SelectedBinder (w : Codec) (k : Crypto) (cfg : Config) (now : Nat)
    (c : State) (ch : ClientHello) (sh : ServerHello) : Prop :=
  ∀ i, selectedIndex w sh = some i →
    ∃ o identity p, ExtIs w ch.exts 41 (.offeredPsks o) ∧
      o.identities[i]? = some identity ∧ pskByIdentity cfg identity.identity = some p ∧
      (p.external = true ∨ (p.issuedAt ≤ now ∧ now - p.issuedAt ≤ p.lifetime * 1000)) ∧
      o.binders[i]? = some (binder w k c ch p)

/-- RFC 8446 sections 4.1.2, 4.1.4 and 4.2.2. The HelloRetryRequest `hrr`
itself asks for a change to the ClientHello `ch`: it requests a group, or
carries a cookie `ch` did not already carry. -/
abbrev RetryAsks (hrr : ServerHello) (ch : ClientHello) : Prop :=
  Has hrr.exts 51 ∨ ∃ e ∈ hrr.exts, e.etype = 44 ∧ e ∉ ch.exts

/-- RFC 8446 sections 4.1.2 and 4.1.4: the HelloRetryRequest `hrr` results
in a change to the ClientHello `ch` (section 4.1.4: "Clients MUST abort the
handshake with an "illegal_parameter" alert if the HelloRetryRequest would
not result in any change in the ClientHello"). Besides what `hrr` asks for
(`RetryAsks`), section 4.1.2 makes the client remove "early_data" ("Early
data is not permitted after a HelloRetryRequest") and update
"pre_shared_key" ("recomputing the "obfuscated_ticket_age" and binder
values"), so a ClientHello carrying either changes in reply to any
HelloRetryRequest. This is the protocol's criterion
(`Tls.RetryFault.noChange`, `Tls.HelloRetryRequestOk`). -/
abbrev RetryChanges (hrr : ServerHello) (ch : ClientHello) : Prop :=
  RetryAsks hrr ch ∨ Has ch.exts 42 ∨ Has ch.exts 41

/-- RFC 8446 sections 4.1.4 and 4.2.8: the checks on a HelloRetryRequest,
for the ClientHello it answers. These hold on both sides: a client
receiving one aborts with illegal_parameter only when it results in no
change (`RetryChanges`). The server's own, stricter rule for the
HelloRetryRequests it sends (`RetryAsks`) is a sender rule, in
`SentServerHello`. -/
def RetryChecks (w : Codec) (k : Crypto) (c : State) (sh : ServerHello) : Checks :=
  extChecks w .hrr sh.exts (some (helloOf c).exts) true ++
  [(c.retry = none, 10),
   (RetryChanges sh (helloOf c), 47),
   ((∀ g, ExtIs w sh.exts 51 (.selectedGroup g) →
      grouped w (helloOf c) g ∧ ¬ offered w (helloOf c) g), 47),
   ((k.suite sh.cipherSuite).isSome, 47)]

/-- RFC 8446 sections 4.1.1, 4.1.3 and 4.2. -/
def ServerChecks (w : Codec) (k : Crypto) (cfg : Config)
    (c : State) (sh : ServerHello) : Checks :=
  extChecks w .sh sh.exts (some (helloOf c).exts) ++
  [((Has sh.exts 41 ∨ Has sh.exts 51), (109 : UInt8)),
   ((¬ Has sh.exts 41 → Has (helloOf c).exts 13), 109),
   ((∀ old, c.retry = some old → sh.cipherSuite = old.cipherSuite ∧
     ∀ g, ExtIs w old.exts 51 (.selectedGroup g) →
       ∃ entry, selectedShare w sh = some entry ∧ entry.group = g), 47),
   ((∀ entry, selectedShare w sh = some entry →
      offered w (helloOf c) entry.group ∧ grouped w (helloOf c) entry.group ∧
      k.validPublic entry.group entry.keyExchange = true), 47),
   ((∀ i, selectedIndex w sh = some i →
      ∃ p identity, selectedIdentity w (helloOf c) i = some identity ∧
        pskByIdentity cfg identity.identity = some p ∧
        (k.suite sh.cipherSuite).map SuiteInfo.hash = some p.hash), 47),
   ((Has sh.exts 41 →
      if Has sh.exts 51 then modes w (helloOf c) 1 else modes w (helloOf c) 0), 47),
   ((∀ entry, selectedShare w sh = some entry →
      ∃ secret, (entry.group, secret) ∈ c.localShares ∧
        (if cfg.side = .client then k.agree entry.group secret entry.keyExchange else
          (match (findExt (helloOf c).exts 51).bind (w.extension .ch 51) with
           | some (.shares ks) => (ks.find? fun s => s.group == entry.group).bind fun s =>
               k.agree entry.group secret s.keyExchange
           | _ => none)).isSome), 47)]

/-- RFC 8446 sections 4.1.3 and 4.2.1. -/
def commonHelloChecks (w : Codec) (k : Crypto) (c : State) (sh : ServerHello) : Checks :=
  [(sh.legacySessionIdEcho = (helloOf c).legacySessionId, 47),
   (sh.cipherSuite ∈ (helloOf c).cipherSuites, 47),
   (sh.legacyCompressionMethod = 0, 47),
   (sh.legacyVersion ≠ 0x0300, 70),
   ((Has sh.exts 43 ∨
      (sh.random.drop 24 ≠ [68,79,87,78,71,82,68,1] ∧
       sh.random.drop 24 ≠ [68,79,87,78,71,82,68,0])), 47),
   (Has sh.exts 43, 70), (ExtIs w sh.exts 43 (.version 0x0304), 47),
   ((k.suite sh.cipherSuite).isSome, 47)]

/-- A configured, unexpired PSK the held ClientHello offers at index `i`,
whose hash is that of a suite both sides support, with an offered key
exchange mode the server can complete, and whose binder validates against
the ClientHello as it stands. RFC 8446 sections 4.1.1, 4.2.9, 4.2.11 and
4.2.11.2. -/
def BinderPsk (w : Codec) (k : Crypto) (cfg : Config) (c : State) (i : Nat) : Prop :=
  ∃ o identity p suite info, ExtIs w (helloOf c).exts 41 (.offeredPsks o) ∧
    o.identities[i]? = some identity ∧ pskByIdentity cfg identity.identity = some p ∧
    (p.external = true ∨ (p.issuedAt ≤ c.nowMs ∧ c.nowMs - p.issuedAt ≤ p.lifetime * 1000)) ∧
    o.binders[i]? = some (binder w k c (helloOf c) p) ∧
    suite ∈ cfg.suites ∧ suite ∈ (helloOf c).cipherSuites ∧ k.suite suite = some info ∧
    info.hash = p.hash ∧
    (modes w (helloOf c) 0 ∨
      (modes w (helloOf c) 1 ∧ ∃ group ∈ cfg.groups, grouped w (helloOf c) group))

/-- A HelloRetryRequest leaves a handshake the server can complete: an
(EC)DHE group both sides support with the client's "signature_algorithms"
for certificate authentication, or a PSK with a valid binder. Section 4.1.2
lets the second ClientHello change only key_share, early_data, cookie,
pre_shared_key and padding, so a missing overlap or a missing
"signature_algorithms" carries over to it, and the abort is owed to the
first ClientHello: section 4.1.1 "If the server is unable to negotiate a
supported set of parameters (i.e., there is no overlap between the client
and server parameters), it MUST abort the handshake"; section 4.2.3 "If a
server is authenticating via a certificate and the client has not sent a
"signature_algorithms" extension, then the server MUST abort the handshake
with a "missing_extension" alert". RFC 8446 sections 4.1.1, 4.1.2, 4.1.4
and 4.2.3. -/
def RetryOpen (w : Codec) (k : Crypto) (cfg : Config) (c : State) : Prop :=
  ((∃ g ∈ cfg.groups, grouped w (helloOf c) g) ∧ Has (helloOf c).exts 13) ∨
    ∃ i, BinderPsk w k cfg c i

/-- RFC 8446 sections 4.2.3 and 4.4.2.2. -/
def ChainFits (w : Codec) (k : Crypto) (es : List Extension) (cred : Credential) : Prop :=
  (∃ leaf rest, cred.chain = leaf :: rest ∧ ∃ ss scheme, sigs w es ss ∧
    scheme ∈ ss ∧ scheme ∈ cred.schemes ∧ k.keyCompatible leaf scheme = true) ∧
  (cred.certificateType = 0 → ∀ cert ∈ cred.chain, k.beginsPath cert = false →
    ∃ ss scheme, certSigs w es ss ∧ k.certScheme cert = some scheme ∧ scheme ∈ ss)

/-- RFC 8446 sections 4.2.3. -/
def NoSha1 (k : Crypto) (cred : Credential) : Prop :=
  ∀ cert ∈ cred.chain, k.beginsPath cert = false →
    ∀ scheme, k.certScheme cert = some scheme → sha1 scheme = false

/-- RFC 8446 sections 4.2.3, 4.4.2.2 and 4.4.3: an X.509 credential whose
certificates, apart from those that begin a path, are signed with schemes
the peer advertised for certificates. When no credential is, "no valid
certificate chain can be produced without unsupported algorithms", and a
server's CertificateVerify may use a scheme the client did not offer. -/
def ChainSigned (w : Codec) (k : Crypto) (es : List Extension) (cred : Credential) : Prop :=
  cred.certificateType = 0 ∧ cred.chain ≠ [] ∧
  ∀ cert ∈ cred.chain, k.beginsPath cert = false →
    ∃ ss scheme, certSigs w es ss ∧ k.certScheme cert = some scheme ∧ scheme ∈ ss

/-- Sections 4.4.2.2 and 4.4.3: a nonempty credential store alone does not
provide a usable authentication choice. The leaf must sign with an allowed
CertificateVerify scheme, and a compatible chain is preferred when available.
Raw public keys use the negotiated certificate-type offer. -/
def UsableCredential (w : Codec) (k : Crypto) (cfg : Config) (c : State) : Prop :=
  ∃ cred ∈ cfg.credentials, ∃ leaf rest scheme,
    cred.chain = leaf :: rest ∧ scheme ∈ cred.schemes ∧ scheme ∈ cfg.signatureAlgorithms ∧
    legacySignature scheme = false ∧ unallocatedSignature scheme = false ∧
    k.keyCompatible leaf scheme = true ∧
    (cred.certificateType = 0 → k.signingAllowed leaf = true) ∧
    (cred.certificateType = 0 ∨
      (cred.certificateType = 2 ∧ rest = [] ∧ ∃ types,
        ExtIs w (helloOf c).exts 20 (.certificateTypes types) ∧ 2 ∈ types)) ∧
    ((∃ available ∈ cfg.credentials, available.certificateType = cred.certificateType ∧
       ChainFits w k (helloOf c).exts available) →
      ChainFits w k (helloOf c).exts cred) ∧
    (cred.certificateType = 0 → ∀ certificate ∈ cred.chain,
      k.beginsPath certificate = false → ∀ scheme, k.certScheme certificate = some scheme →
        sha1 scheme = true → ∃ ss, certSigs w (helloOf c).exts ss ∧ scheme ∈ ss) ∧
    ((∃ available ∈ cfg.credentials, ChainFits w k (helloOf c).exts available ∧ NoSha1 k available) →
      NoSha1 k cred) ∧
    (cred.certificateType = 0 →
      (∃ available ∈ cfg.credentials, ChainSigned w k (helloOf c).exts available) →
      ChainSigned w k (helloOf c).exts cred) ∧
    (cred.certificateType = 0 →
      (∃ available ∈ cfg.credentials, available.certificateType = 0 ∧ available.chain ≠ [] ∧
        k.ownChainValid available.chain = true ∧
        NoSha1 k available) → NoSha1 k cred) ∧
    ∃ schemes, sigs w (helloOf c).exts schemes ∧ scheme ∈ schemes

/-- The sender's rules for a ServerHello or HelloRetryRequest. A
HelloRetryRequest carries only supported_versions, cookie and key_share,
and a ServerHello only supported_versions, key_share and pre_shared_key,
each with a valid body for its message (section 4.1.3: "The ServerHello
MUST only include extensions which are required to establish the
cryptographic context and negotiate the protocol version"; section 4.1.4;
the HRR and SH columns of the section 4.2 table). The receive checks let an
unknown extension type the client sent pass (`placements` has no row for
it), so without this clause the engine could echo one. A HelloRetryRequest
is sent only when the handshake stays open after it (`RetryOpen`), and it
asks for a change itself (`RetryAsks`: a group or a new cookie), so the
second ClientHello always differs from the first. That is the server's
policy, stricter than the receive check `RetryChanges`: section 4.1.4 has
the client accept any HelloRetryRequest that results in a change, which
includes removing early_data. A
ServerHello's group has every client share for it valid: sections 4.2.8.1
and 4.2.8.2 ("Peers MUST validate each other's public key"), and section
4.2.8 lets a server proceed without checking that the client sent one share
per group, so the share the client agrees with is not fixed by the
ServerHello; the agreement check in `ServerChecks` reads only the first.
RFC 8446 sections 4.1.1, 4.1.3, 4.1.4, 4.2, 4.2.3, 4.2.8, 4.2.8.1 and
4.2.8.2.

A ServerHello selects only an unexpired PSK. Section 4.2.11 lets a server
abort over a selected PSK only when its binder "is not present or does not
validate"; an expired ticket is not an acceptable PSK (section 4.6.1: the
server "MAY treat a ticket as valid for a shorter period of time than what
is stated in the ticket_lifetime"; section 4.2.11: "If no acceptable PSKs
are found, the server SHOULD perform a non-PSK handshake if possible"), so
the server does not select it. Without this clause the engine could select
an expired ticket whose binder validates and then abort with decrypt_error
(`Step.invalidSelectedBinder`, whose `SelectedBinder` includes freshness),
an abort `Tls.ServerAbort` does not allow. RFC 8446 sections 4.2.11 and
4.6.1.

A ServerHello that selects no PSK is sent only with a usable credential
(`UsableCredential`). It commits the server to a Certificate and a
CertificateVerify whose algorithm "MUST be one offered in the client's
signature_algorithms extension" (section 4.4.3); a server that cannot
negotiate "MUST abort the handshake with either a handshake_failure or
insufficient_security fatal alert" (section 4.1.1), which
`LocalAbortAllowed` allows exactly there. -/
def SentServerHello (w : Codec) (k : Crypto) (cfg : Config)
    (c : State) (sh : ServerHello) : Prop :=
  sh.legacyVersion = 0x0303 ∧ sh.cipherSuite ∈ cfg.suites ∧
  (if sh.random = w.retryRandom then
    (∀ g, ExtIs w sh.exts 51 (.selectedGroup g) → g ∈ cfg.groups) ∧ RetryOpen w k cfg c ∧
      RetryAsks sh (helloOf c)
   else sh.random = k.fresh c.randomCounter 32 ∧
    (∀ entry, selectedShare w sh = some entry → entry.group ∈ cfg.groups ∧
      (∃ secret, (entry.group, secret) ∈ c.localShares ∧
        k.publicKey entry.group secret = entry.keyExchange) ∧
      ∀ ks, ExtIs w (helloOf c).exts 51 (.shares ks) → ∀ e ∈ ks, e.group = entry.group →
        k.validPublic e.group e.keyExchange = true) ∧
    (∀ p, selectedPsk w cfg (helloOf c) sh = some p →
      p.external = true ∨ (p.issuedAt ≤ c.nowMs ∧ c.nowMs - p.issuedAt ≤ p.lifetime * 1000)) ∧
    -- Sections 4.1.1 and 4.4.3: a ServerHello without pre_shared_key commits the
    -- server to a Certificate and a CertificateVerify, so it is sent only with a
    -- credential it can use; otherwise the server aborts (`LocalAbortAllowed`).
    (selectedPsk w cfg (helloOf c) sh = none → UsableCredential w k cfg c)) ∧
  (∀ e ∈ sh.exts, if sh.random = w.retryRandom then
    (e.etype = 43 ∨ e.etype = 44 ∨ e.etype = 51) ∧ Tls.ExtBodyValid .hrr e.etype e.data
   else (e.etype = 43 ∨ e.etype = 51 ∨ e.etype = 41) ∧ Tls.ExtBodyValid .sh e.etype e.data)

/-- RFC 8446 sections 4.2.10. -/
def earlyPsk (w : Codec) (cfg : Config) (ch : ClientHello) : Option Psk :=
  (selectedIdentity w ch 0).bind fun i => pskByIdentity cfg i.identity

/-- RFC 8446 sections 4.2.10. -/
def EarlyParameters (w : Codec) (cfg : Config) (now : Nat)
    (c : State) (es : List Extension) : Prop :=
  c.retry = none ∧ c.earlySkipped = 0 ∧ c.selectedPsk = some 0 ∧ Has (helloOf c).exts 42 ∧
  ∃ p, c.psk = some p ∧ 0 < p.earlyLimit ∧ p.suite = c.suite ∧
    (match p.alpn with
     | none => ¬ Has es 16
     | some n => ExtIs w es 16 (.protocols [n])) ∧
    (cfg.side = .client ∨ p.external = true ∨
      ∃ identity, selectedIdentity w (helloOf c) 0 = some identity ∧
        let apparent := (identity.obfuscatedTicketAge - p.ageAdd).toNat
        let actual := now - p.issuedAt
        actual ≤ apparent + cfg.ticketAgeTolerance ∧
        apparent ≤ actual + cfg.ticketAgeTolerance)

/-- RFC 9001 section 8.2 on a received ClientHello or EncryptedExtensions
block `es`: over QUIC, quic_transport_parameters is required ("MUST close
the connection with an error of type 0x016d (equivalent to a fatal TLS
missing_extension alert"); over a byte stream, an endpoint that implements
it refuses it ("A fatal unsupported_extension alert MUST be sent by an
implementation that supports this extension if the extension is received
when the transport is not QUIC"). -/
def quicChecks (cfg : Config) (es : List Extension) : Checks :=
  [((cfg.transport = .quic → Has es 57), 109),
   ((cfg.transport = .stream → cfg.quicCapable = true → ¬ Has es 57), 110)]

/-- RFC 8446 sections 4.3.1 and 4.2.10. -/
def eeChecks (w : Codec) (cfg : Config) (now : Nat) (c : State)
    (es : List Extension) : Checks :=
  extChecks w .ee es (some (helloOf c).exts) ++
  [((Has es 42 → EarlyParameters w cfg now c es), 47),
   ((∀ t ∈ ([19, 20] : List UInt16), ∀ kind, ExtIs w es t (.certificateType kind) →
      (kind = 0 ∨ kind = 2) ∧ ∃ kinds,
        ExtIs w (helloOf c).exts t (.certificateTypes kinds) ∧ kind ∈ kinds), 47),
   ((∀ ns, ExtIs w es 16 (.protocols ns) → ∃ n offeredNames,
      ns = [n] ∧ ExtIs w (helloOf c).exts 16 (.protocols offeredNames) ∧ n ∈ offeredNames), 47)] ++
  quicChecks cfg es

/-- RFC 8446 sections 4.3.2 and 4.6.2. -/
def requestChecks (w : Codec) (cfg : Config) (c : State) (cr : CertificateRequest) : Checks :=
  extChecks w .cr cr.extensions ++
  [(Has cr.extensions 13, 109),
   ((c.phase = .connected → Has (helloOf c).exts 49), 10),
   ((c.phase ≠ .connected → c.selectedPsk = none), 10),
   ((c.phase ≠ .connected → cr.context = []), 47),
   (cr.context ∉ c.requestContexts, 47),
   (c.requestContexts.length < cfg.requestLimit, 80)]

/-- RFC 8446 section 4.2.5 on a received "oid_filters", as the protocol
states it (`Tls.CertificateRequestFault`). First the syntax: each
certificate_extension_oid is a DER object identifier, and the values of a
Key Usage or Extended Key Usage filter are DER for that extension, or empty
(section 6: a message that "cannot be parsed according to the syntax" gets
decode_error; `malformedOid`, `malformedKeyUsage`,
`malformedExtendedKeyUsage`). Then the two rules on a well-formed list: "Any
given OID MUST NOT appear more than once in the filters list" and "The
special anyExtendedKeyUsage OID MUST NOT be used in the request"
(semantically invalid, illegal_parameter; `duplicateOid`, `anyEku`). These
are the protocol's own predicates, not a verdict of a service. -/
@[simp] def filterChecks (w : Codec) (cr : CertificateRequest) : Checks :=
  [((∀ fs, ExtIs w cr.extensions 48 (.filters fs) → ∀ f ∈ fs, Tls.DerOid f.oid ∧
      (Tls.OidIs f.oid Tls.oidKeyUsage → f.values = [] ∨ ∃ bits, Tls.KeyUsageValues f.values bits) ∧
      (Tls.OidIs f.oid Tls.oidExtKeyUsage → f.values = [] ∨ ∃ oids, Tls.EkuValues f.values oids)), 50),
   ((∀ fs, ExtIs w cr.extensions 48 (.filters fs) → (fs.map Tls.OidFilter.oid).Nodup ∧
      ∀ f ∈ fs, Tls.OidIs f.oid Tls.oidExtKeyUsage → ∀ oids, Tls.EkuValues f.values oids →
        Tls.derAnyExtendedKeyUsage ∉ oids), 47)]

/-- RFC 8446 sections 4.3.2 and 4.4.2. -/
def requestFor (c : State) (sender : Side) (context : Bytes) : Option CertificateRequest :=
  if sender = .server then none else
  if c.phase = .connected then c.requests.find? fun r => r.context == context else
    c.initialRequest.filter fun r => r.context == context

/-- RFC 8446 sections 4.4.2. -/
def certificateExtensions (c : State) (sender : Side) (cert : Certificate) : List Extension :=
  if sender = .server then (helloOf c).exts else
    ((requestFor c sender cert.context).map Tls.CertificateRequest.extensions).getD []

/-- Sections 4.4.2 and 4.4.2.4: negotiated type is directional. -/
def certificateType (cfg : Config) (c : State) (sender : Side) : UInt8 :=
  if sender = cfg.side then c.ownCertificateType else c.peerCertificateType

/-- RFC 6125 and RFC 8446 section 4.4.2.4: the reference identity a peer's
X.509 certificate is checked against. A client checks the server against the
address it connected to, or else the server name it requested. -/
def x509Peer (cfg : Config) (sender : Side) : X509Spec.Path.TlsCertificate.Peer :=
  if sender = .server then
    match cfg.serverAddress with
    | some address => .serverIp address
    | none => .serverDns cfg.serverName
  else .client

/-- RFC 8446 section 4.4.2.4: X.509 validation of the peer's exact
`cert_data` list at the current UTC time. -/
def x509Validation (k : Crypto) (cfg : Config) (c : State) (sender : Side) (cert : Certificate) :=
  k.x509 (cfg.utc c.nowMs) (x509Peer cfg sender) (cert.certificateList.map Tls.CertificateEntry.certData)

/-- RFC 8446 section 6.2: the most specific alert for a failed X.509 path.
An expired certificate is certificate_expired, a path to no configured
anchor is unknown_ca, a revoked certificate is certificate_revoked, a
certificate whose status is not established is certificate_unknown, and any
other defect is bad_certificate. -/
def x509Alert : X509Spec.Path.Failure → UInt8
  | .validity => 45
  | .pathInput | .issuer => 48
  | .revoked => 44
  | .revocation => 46
  | _ => 42

/-- Sections 4.4.2.4 and 6.2: certificate failures retain their specific
alert. An X.509 certificate (type 0) goes through path validation; a raw
public key (type 2) through its authorization service. -/
def certificateFailure (k : Crypto) (cfg : Config) (c : State) (sender : Side)
    (cert : Certificate) : Option UInt8 :=
  if sender = cfg.side ∨ (sender = .client ∧ cert.certificateList = []) then none else
  if certificateType cfg c sender = 0 then
    match x509Validation k cfg c sender cert with
    | .ok _ => none
    | .error failure =>
        if sender = .client ∧ cfg.allowUnauthenticatedClient then none else some (x509Alert failure)
  else
  match k.chain sender (certificateType cfg c sender) c.nowMs
      (cert.certificateList.map Tls.CertificateEntry.certData)
      (if sender = .server then cfg.serverName else []) with
  | .acceptable => none
  | .unacceptable a =>
      if sender = .client ∧ cfg.allowUnauthenticatedClient then none
      else if a ∈ ([42, 43, 44, 45, 46, 48, 49, 113] : Bytes) then some a else some 43
  | .needsMd5 | .needsSha1 => some 42

/-- Sections 4.4.2.4 and 4.4.3: the key a peer's CertificateVerify is
checked with. For X.509 it is the effective subject key that path
validation returned. A client certificate the server accepted without
validating (`allowUnauthenticatedClient`) and a raw public key contribute
their own leaf key. -/
def peerKeyOf (k : Crypto) (cfg : Config) (c : State) (sender : Side) (cert : Certificate) :
    Option Bytes :=
  match cert.certificateList with
  | [] => none
  | leaf :: _ =>
    if certificateType cfg c sender = 0 then
      match x509Validation k cfg c sender cert with
      | .ok result => some result.publicKey.der.encode
      | .error _ => some (k.certKey leaf.certData)
    else some (k.certKey leaf.certData)

/-- Section 4.4.3: the key a Certificate establishes for the CertificateVerify
after it. A local certificate uses the local credential's leaf key. -/
def certificateKey (k : Crypto) (cfg : Config) (c : State) (sender : Side) (cert : Certificate) :
    Option Bytes :=
  if sender = cfg.side then cert.certificateList.head?.map fun leaf => k.certKey leaf.certData
  else peerKeyOf k cfg c sender cert

/-- RFC 8446 sections 4.4.2. -/
def certificateChecks (w : Codec) (k : Crypto) (cfg : Config)
    (c : State) (sender : Side) (cert : Certificate) : Checks :=
  [(if sender = .server then cert.context = [] else (requestFor c sender cert.context).isSome, 47),
   ((sender = .server → cert.certificateList ≠ []), 50),
   ((sender ≠ cfg.side → sender = .client → cert.certificateList = [] →
      cfg.allowUnauthenticatedClient = true), 116),

   ((certificateType cfg c sender = 0 ∨ certificateType cfg c sender = 2), 43),
   ((certificateType cfg c sender = 2 → cert.certificateList.length ≤ 1), 47),
   ((∀ entry ∈ cert.certificateList,
      k.certificateSyntax (certificateType cfg c sender) entry.certData = true), 42)] ++
  cert.certificateList.flatMap (fun entry =>
    extChecks w .cert entry.extensions (some (certificateExtensions c sender cert))) ++
  (match certificateFailure k cfg c sender cert with
   | none => []
   | some a => [(False, a)]) ++ [
   ((∀ entry ∈ cert.certificateList, ∀ response,
      ExtIs w entry.extensions 5 (.status response) →
        sender ≠ cfg.side → k.ocsp entry.certData response c.nowMs = true), 113)]

/-- RFC 8446 sections 4.4.2.2 and 4.4.2.3. A server's end-entity key must
sign with a scheme from the client's "signature_algorithms" (section 4.4.2.2:
"MUST be compatible with the selected authentication algorithm from the
client's "signature_algorithms" extension"). -/
def SentCertificate (w : Codec) (k : Crypto) (cfg : Config)
    (c : State) (sender : Side) (cert : Certificate) : Prop :=
  cert.certificateList = [] ∧ sender = .client ∨
  ∃ cred ∈ cfg.credentials,
    cert.certificateList.map Tls.CertificateEntry.certData = cred.chain ∧
    cred.certificateType = certificateType cfg c sender ∧
    (cred.certificateType = 0 → ∀ i a b, cred.chain[i]? = some a → cred.chain[i + 1]? = some b → k.issuerOf b a = true) ∧
    (let es := certificateExtensions c sender cert
     (sender = .client → ChainFits w k es cred) ∧
     (sender = .server → ∃ leaf rest ss scheme, cred.chain = leaf :: rest ∧ sigs w es ss ∧
       scheme ∈ ss ∧ scheme ∈ cred.schemes ∧ k.keyCompatible leaf scheme = true) ∧
     ((∃ available ∈ cfg.credentials, available.certificateType = cred.certificateType ∧
        ChainFits w k es available) → ChainFits w k es cred) ∧
     (cred.certificateType = 0 → ∀ certificate ∈ cred.chain,
       k.beginsPath certificate = false → ∀ scheme, k.certScheme certificate = some scheme →
       sha1 scheme = true → ∃ ss, certSigs w es ss ∧ scheme ∈ ss) ∧
     ((∃ available ∈ cfg.credentials, ChainFits w k es available ∧ NoSha1 k available) →
       NoSha1 k cred) ∧
     /- Sections 4.2.3 and 4.4.2.2: a server that can provide an X.509 chain
     signed only with schemes the client advertised for certificates sends
     one, and "TLS 1.3 servers MUST NOT offer a SHA-1 signed certificate
     unless no valid certificate chain can be produced without it". -/
     (sender = .server → cred.certificateType = 0 →
       (∃ available ∈ cfg.credentials, ChainSigned w k es available) → ChainSigned w k es cred) ∧
     (sender = .server → cred.certificateType = 0 →
       (∃ available ∈ cfg.credentials, available.certificateType = 0 ∧ available.chain ≠ [] ∧
         k.ownChainValid available.chain = true ∧
         NoSha1 k available) → NoSha1 k cred) ∧
     /- Sections 4.2 and 4.4.2: entry extensions are ones the section 4.2
     table allows in a Certificate, with a valid body where the protocol
     states one. -/
     (∀ entry ∈ cert.certificateList, ∀ e ∈ entry.extensions, Tls.AllowedIn .ct e.etype ∧
       (Tls.InScope e.etype → Tls.ExtBodyValid .ct e.etype e.data))) ∧
    (∀ leaf rest, cred.chain = leaf :: rest →
      (cred.certificateType = 0 → k.signingAllowed leaf = true) ∧
      (sender = .client → cred.certificateType = 0 → ∀ names,
        ExtIs w (certificateExtensions c sender cert) 47 (.authorities names) →
        ∃ certificate ∈ cred.chain, ∃ authority ∈ names, k.issuedBy certificate authority = true) ∧
      /- Section 4.2.5: the filters are those of the request's "oid_filters"
      as the protocol grammar reads it, so the clause binds whatever the
      codec decodes. -/
      (cred.certificateType = 0 →
        ∀ fs, Tls.ExtIs (certificateExtensions c sender cert) Tls.ExtType.oidFilters
            Tls.oidFiltersG fs →
          ∀ filter ∈ fs, k.oidRecognized filter.oid = true → k.matchesFilter leaf filter = true))

/-- RFC 8446 sections 4.4.1 and 4.6.2. -/
def authenticationTranscript (c : State) : Bytes :=
  (c.response.map AuthResponse.transcript).getD c.transcript

/-- RFC 8446 sections 4.4.3. -/
def authenticationCertificate (cfg : Config) (c : State) (sender : Side) : Option Certificate :=
  if c.phase = .connected then c.response.bind AuthResponse.certificate else
  if sender = cfg.side then c.ownCertificate else c.peerCertificate

/-- Sections 4.4.2.4 and 4.4.3: the key the CertificateVerify of `sender` is
checked with: the one its Certificate established (`certificateKey`). -/
def authenticationKey (k : Crypto) (cfg : Config) (c : State) (sender : Side) : Option Bytes :=
  if c.phase = .connected then c.response.bind AuthResponse.key else
  if sender = cfg.side then c.ownCertificate.bind (certificateKey k cfg c sender) else c.peerKey

/-- RFC 8446 sections 4.4.3. -/
def cvContent (k : Crypto) (c : State) (sender : Side) : Bytes :=
  List.replicate 64 32 ++ text
    (if sender = .server then "TLS 1.3, server CertificateVerify"
     else "TLS 1.3, client CertificateVerify") ++ [0] ++
    k.hash c.hash (authenticationTranscript c)

/-- RFC 8446 sections 4.4.3. -/
def cvChecks (w : Codec) (k : Crypto) (cfg : Config)
    (c : State) (sender : Side) (cv : CertificateVerify) : Checks :=
  [((legacySignature cv.algorithm = false ∧ unallocatedSignature cv.algorithm = false), 47),
   ((∃ cert leaf rest, authenticationCertificate cfg c sender = some cert ∧
      cert.certificateList = leaf :: rest ∧ k.keyCompatible leaf.certData cv.algorithm = true), 47),
   ((sender = .client → ∃ req ss,
      (c.response.map AuthResponse.request).or c.initialRequest = some req ∧
      sigs w req.extensions ss ∧ cv.algorithm ∈ ss), 47),
   ((∃ key, authenticationKey k cfg c sender = some key ∧
      k.verify cv.algorithm key (cvContent k c sender) cv.signature = true), 51)]

/-- RFC 8446 section 4.4.3: "If sent by a server, the signature algorithm
MUST be one offered in the client's "signature_algorithms" extension unless
no valid certificate chain can be produced without unsupported algorithms".
The exception is about the chain's signatures (`ChainSigned`); the leaf key
always has an offered scheme (section 4.4.2.2, `SentCertificate`). -/
def SentVerify (w : Codec) (k : Crypto) (cfg : Config)
    (c : State) (sender : Side) (cv : CertificateVerify) : Prop :=
  ∃ cred ∈ cfg.credentials, ∃ cert,
    authenticationCertificate cfg c sender = some cert ∧
    cert.certificateList.map Tls.CertificateEntry.certData = cred.chain ∧ cv.algorithm ∈ cred.schemes ∧
    cv.signature = k.sign cv.algorithm cred.signingKey (cvContent k c sender) ∧
    (sender = .server →
      ((∃ ss, sigs w (helloOf c).exts ss ∧ cv.algorithm ∈ ss) ∨
       ¬ ∃ available ∈ cfg.credentials, ChainSigned w k (helloOf c).exts available))

/-- RFC 8446 sections 4.4 and 4.4.4. -/
def finishedBase (c : State) (sender : Side) : Bytes :=
  if c.phase = .connected then c.clientApplicationSecret else
  if sender = .server then c.serverHandshakeSecret else c.clientHandshakeSecret

/-- RFC 8446 sections 4. -/
def messageChecks (w : Codec) (k : Crypto) (cfg : Config)
    (now : Nat) (c : State) (sender : Side) : Body → Checks
  | .clientHello ch => helloChecks w ch ++
      (match c.firstHello, c.retry with
       | some first, some retry => [(RetryHello w k cfg first retry ch ∧ RetryOrder first ch, 47)]
       | _, _ => []) ++
      cookieChecks c ch ++ quicChecks cfg ch.exts
  | .serverHello sh => commonHelloChecks w k c sh ++
      (if sh.random = w.retryRandom then RetryChecks w k c sh else ServerChecks w k cfg c sh) ++
      (if cfg.side = .server ∧ sh.random ≠ w.retryRandom then
        [(SelectedBinder w k cfg now c (helloOf c) sh, 51)] else [])
  | .encryptedExtensions es => eeChecks w cfg now c es
  | .certificateRequest cr => requestChecks w cfg c cr ++ filterChecks w cr
  | .certificate cert => certificateChecks w k cfg c sender cert
  | .certificateVerify cv => cvChecks w k cfg c sender cv
  | .finished verifyData =>
      [(verifyData.length = c.hash.length, 50),
       (verifyData = finished w k c.hash (finishedBase c sender) (authenticationTranscript c), 51)]
  | .endOfEarlyData => [(c.earlyAccepted = true ∧ c.earlyEnded = false, 10)]
  | .newSessionTicket t => extChecks w .ticket t.extensions ++ ticketChecks t
  | .keyUpdate request => [(request = 0 ∨ request = 1, 47)]

/-- Sections 4.1 through 4.6: both roles follow this message order. -/
def nextPhase (w : Codec) (c : State) (sender : Side) (m : Body) : Option Phase :=
  match c.phase, sender, m with
  | .start, .client, .clientHello _ => some .answerHello
  | .retryHello, .client, .clientHello _ => some .answerHello
  | .answerHello, .server, .serverHello sh =>
      some (if sh.random = w.retryRandom then .retryHello else .encryptedExtensions)
  | .encryptedExtensions, .server, .encryptedExtensions _ => some .serverAuth
  | .serverAuth, .server, .certificateRequest _ =>
      if c.selectedPsk = none then some .serverCertificate else none
  | .serverAuth, .server, .certificate _ =>
      if c.selectedPsk = none then some .serverVerify else none
  | .serverCertificate, .server, .certificate _ => some .serverVerify
  | .serverVerify, .server, .certificateVerify _ => some .serverFinished
  | .serverAuth, .server, .finished _ =>
      if c.selectedPsk.isSome then some .clientStart else none
  | .serverFinished, .server, .finished _ => some .clientStart
  | .clientStart, .client, .endOfEarlyData =>
      some (if c.initialRequest.isSome then .clientCertificate else .clientFinished)
  | .clientStart, .client, .certificate cert =>
      if c.earlyAccepted = false ∧ c.initialRequest.isSome then
        some (if cert.certificateList = [] then .clientFinished else .clientVerify) else none
  | .clientCertificate, .client, .certificate cert =>
      some (if cert.certificateList = [] then .clientFinished else .clientVerify)
  | .clientVerify, .client, .certificateVerify _ => some .clientFinished
  | .clientStart, .client, .finished _ =>
      if c.earlyAccepted = false ∧ c.initialRequest = none then some .connected else none
  | .clientFinished, .client, .finished _ => some .connected
  | _, _, .keyUpdate _ =>
      if (if sender = .server then c.serverFinished else c.clientFinished) = true ∧
          (sender = .server ∨ c.response = none) then some c.phase else none
  | _, .server, .newSessionTicket _ =>
      if c.clientFinished = true ∨ (c.serverFinished = true ∧ c.initialRequest = none) then
        some c.phase else none
  | .connected, .server, .certificateRequest _ => some .connected
  | .connected, .client, .certificate _ =>
      if c.response = none then some .connected else none
  | .connected, .client, .certificateVerify _ =>
      if (c.response.map AuthResponse.awaitingVerify) = some true then some .connected else none
  | .connected, .client, .finished _ =>
      if (c.response.map AuthResponse.awaitingFinished) = some true then some .connected else none
  | _, _, _ => none

/-- Sender requirements are separate from peer validation. -/
def SenderChecks (w : Codec) (k : Crypto) (cfg : Config) (now : Nat)
    (c : State) (sender : Side) : Body → Prop
  | .clientHello ch => SentHello w k cfg now c ch
  /- The common sender predicate also checks second-flight binders. -/
  | .serverHello sh => SentServerHello w k cfg c sh ∧
      (cfg.alpn ≠ [] → ∀ names, ExtIs w (helloOf c).exts 16 (.protocols names) →
        ∃ protocol ∈ names, protocol ∈ cfg.alpn)
  /- RFC 8446 sections 4.2 and 4.3.1: only extensions with a valid
  EncryptedExtensions body (the EE column of the section 4.2 table). The
  receive checks let an unknown type the client sent pass. -/
  | .encryptedExtensions es =>
      (∀ e ∈ es, Tls.QuicExt cfg.transport .ee e.etype ∨ Tls.ExtBodyValid .ee e.etype e.data) ∧
      (cfg.transport = .quic ↔ Has es 57) ∧
      (∀ ns, ExtIs w es 16 (.protocols ns) → ∀ n ∈ ns, n ∈ cfg.alpn) ∧
      (Has (helloOf c).exts 10 → ∀ group, cfg.groups.head? = some group →
        ¬ offered w (helloOf c) group → ExtIs w es 10 (.groups cfg.groups)) ∧
      (∀ groups, ExtIs w es 10 (.groups groups) → groups = cfg.groups) ∧
      /- RFC 8446 section 8: 0-RTT is accepted at most once for the same
      0-RTT handshake, and section 8.2: a server "MUST respond to apparent
      replay by rejecting 0-RTT". -/
      (Has es 42 → cfg.replay.apparent (helloOf c) = false)
  | .certificateRequest cr =>
      (c.phase = .connected → cr.context ≠ [] ∧
        cr.context = k.fresh c.randomCounter cr.context.length) ∧
      (∀ ss, sigs w cr.extensions ss →
        (∀ scheme ∈ ss, unallocatedSignature scheme = false ∧
          (scheme ∈ cfg.signatureAlgorithms ∨ scheme ∈ cfg.certificateAlgorithms)) ∧
        ∀ (i j : Nat) (a b : UInt16), i < j → ss[i]? = some a → ss[j]? = some b →
          sha1 a = true → sha1 b = true) ∧
      (∀ ss, ExtIs w cr.extensions 50 (.schemes ss) →
        (∀ scheme ∈ ss, scheme ∈ cfg.certificateAlgorithms ∧ unallocatedSignature scheme = false) ∧
        ∀ (i j : Nat) (a b : UInt16), i < j → ss[i]? = some a → ss[j]? = some b →
          sha1 a = true → sha1 b = true) ∧
      /- RFC 8446 sections 4.2 and 4.3.2: only extensions the section 4.2
      table allows in a CertificateRequest, with a valid body where the
      protocol states one. The receive checks let an unknown type pass. -/
      (∀ e ∈ cr.extensions, Tls.AllowedIn .cr e.etype ∧
        (Tls.InScope e.etype → Tls.ExtBodyValid .cr e.etype e.data)) ∧
      /- RFC 8446 section 4.2.5: "Any given OID MUST NOT appear more than
      once in the filters list"; each OID is DER, Key Usage and Extended Key
      Usage values are well formed, and "The special anyExtendedKeyUsage
      OID MUST NOT be used in the request." -/
      (∀ fs, Tls.ExtIs cr.extensions Tls.ExtType.oidFilters Tls.oidFiltersG fs →
        (fs.map (·.oid)).Nodup ∧
        (∀ f ∈ fs, Tls.DerOid f.oid ∧
          (Tls.OidIs f.oid Tls.oidKeyUsage → f.values = [] ∨ ∃ bits, Tls.KeyUsageValues f.values bits) ∧
          (Tls.OidIs f.oid Tls.oidExtKeyUsage → f.values = [] ∨ ∃ oids, Tls.EkuValues f.values oids)) ∧
        ∀ f ∈ fs, Tls.OidIs f.oid Tls.oidExtKeyUsage → ∀ oids, Tls.EkuValues f.values oids →
          Tls.derAnyExtendedKeyUsage ∉ oids)
  | .certificate cert => SentCertificate w k cfg c sender cert
  | .certificateVerify cv => SentVerify w k cfg c sender cv
  | .newSessionTicket t =>
      t.ticketLifetime.toNat ≤ 604800 ∧ t.ticketNonce ∉ c.ticketNonces ∧
      c.ticketNonces.length < cfg.ticketLimit ∧
      t.ticketLifetime.toNat * 1000 ≤ cfg.ticketMaterialLifetime - (c.nowMs - c.authenticationAt) ∧
      t.ticketAgeAdd.toNat = (k.fresh c.randomCounter 4).foldl
        (fun n b => 256 * n + b.toNat) 0 ∧
      /- RFC 8446 sections 4.2 and 4.6.1: only extensions with a valid
      NewSessionTicket body (the NST column of the section 4.2 table). The
      receive checks pass a type with no `placements` row, so without this
      clause the engine could send one. -/
      (∀ e ∈ t.extensions, Tls.ExtBodyValid .nst e.etype e.data)
  | _ => True

/-- Section 7.4's group-specific agreement, always from the saved local
private value and the peer's saved public value. RFC 8446 sections 7.4. -/
def agreement (w : Codec) (k : Crypto) (cfg : Config) (c : State)
    (sh : ServerHello) : Option Bytes := do
  let entry ← selectedShare w sh
  let secret ← (c.localShares.find? fun p => p.1 == entry.group).map Prod.snd
  let peer ← if cfg.side = .client then some entry.keyExchange else do
    let bytes ← findExt (helloOf c).exts 51
    match w.extension .ch 51 bytes with
    | some (.shares ks) => (ks.find? fun s => s.group == entry.group).map Tls.KeyShareEntry.keyExchange
    | _ => none
  k.agree entry.group secret peer

/-- RFC 8446 sections 4.4.4, 4.6.3 and 7.3. -/
def setTraffic (cfg : Config) (c : State) (sender : Side) (t : Traffic) : State :=
  if sender = cfg.side then { c with write := t } else { c with read := t }

/-- Section 7.1: derive all early outputs before erasing the early secret. The early
traffic key is installed only when the hello offers early_data: in section 4.2.10 a
client that sends 0-RTT data "MUST supply both the \"pre_shared_key\" and \"early_data\"
extensions", so without early_data no record uses the key. The early exporter secret is
derived either way. RFC 8446 sections 4.2.10 and 7.1. -/
def installEarly (w : Codec) (k : Crypto) (cfg : Config) (c : State)
    (ch : ClientHello) : State :=
  match earlyPsk w cfg ch with
  | none => c
  | some p =>
      let early := extract k p.hash (zeros p.hash) p.secret
      let traffic := derive w k p.hash early "c e traffic" (w.encode (.clientHello ch))
      let exporter := derive w k p.hash early "e exp master" (w.encode (.clientHello ch))
      let key : Traffic := ⟨.early, traffic, 0⟩
      { c with earlySuite := p.suite, earlyHash := p.hash, earlyRead := if cfg.side = .server ∧ Has ch.exts 42 then some key else none, earlyWrite := if cfg.side = .client ∧ Has ch.exts 42 then some key else none, earlyExporterMaster := exporter }

/-- Section 7.1: handshake secrets use the transcript through ServerHello;
the raw early secret, agreement and local private shares are then erased. RFC 8446 sections 7.1. -/
def installHandshake (w : Codec) (k : Crypto) (cfg : Config) (c : State)
    (sh : ServerHello) : State :=
  match k.suite sh.cipherSuite with
  | none => c
  | some info =>
      let h := info.hash
      let psk := selectedPsk w cfg (helloOf c) sh
      let early := extract k h (zeros h) ((psk.map Psk.secret).getD (zeros h))
      let shared := (agreement w k cfg c sh).getD (zeros h)
      let hs := extract k h (derive w k h early "derived" []) shared
      let transcript := c.transcript ++ w.encode (.serverHello sh)
      let client := derive w k h hs "c hs traffic" transcript
      let server := derive w k h hs "s hs traffic" transcript
      let master := extract k h (derive w k h hs "derived" []) (zeros h)
      { c with suite := sh.cipherSuite, hash := h, psk := psk.map (fun p => { p with secret := [] }), authenticationAt := (psk.map Psk.authenticationAt).getD c.nowMs, selectedPsk := selectedIndex w sh, serverHello := some sh, clientHandshakeSecret := client, serverHandshakeSecret := server, masterSecret := master, localShares := [], handshakeSecret := [], read := ⟨.handshake, if cfg.side = .server then client else server, 0⟩, write := ⟨.handshake, if cfg.side = .server then server else client, 0⟩ }

/-- Section 7.1: application and exporter outputs use server Finished's
transcript. Client-auth messages later do not change these secrets. RFC 8446 sections 7.1. -/
def installApplication (w : Codec) (k : Crypto) (cfg : Config) (c : State)
    (m : Body) : State :=
  let transcript := c.transcript ++ w.encode m
  let client := derive w k c.hash c.masterSecret "c ap traffic" transcript
  let server := derive w k c.hash c.masterSecret "s ap traffic" transcript
  let exporter := derive w k c.hash c.masterSecret "exp master" transcript
  let base := { c with clientApplicationSecret := client, serverApplicationSecret := server, exporterMaster := exporter, serverFinished := true, serverHandshakeSecret := [] }
  setTraffic cfg base .server ⟨.application false, server, 0⟩

/-- Sections 4.6.1 and 7.1: without client authentication the server may
predict the remaining client flight and issue a ticket immediately. -/
def resumptionForTicket (w : Codec) (k : Crypto) (c : State) : Bytes :=
  if c.clientFinished then c.resumptionMaster else
  let beforeFinished := c.transcript ++
    (if c.earlyAccepted ∧ c.earlyEnded = false then w.encode .endOfEarlyData else [])
  let clientFinished := finished w k c.hash c.clientHandshakeSecret beforeFinished
  derive w k c.hash c.masterSecret "res master"
    (beforeFinished ++ w.encode (.finished clientFinished))

/-- Section 4.6.1's ticket PSK is fixed by the saved resumption master. RFC 8446 sections 4.6.1 and 7.1. -/
def ticketPsk (w : Codec) (k : Crypto) (cfg : Config) (c : State)
    (t : NewSessionTicket) : Psk :=
  { identity := t.ticket, secret := expandLabel w k c.hash (resumptionForTicket w k c) (text "resumption") t.ticketNonce c.hash.length, hash := c.hash, external := false, issuedAt := c.nowMs, lifetime := min t.ticketLifetime.toNat 604800, ageAdd := t.ticketAgeAdd, earlyLimit := match (findExt t.extensions 42).bind (w.extension .ticket 42) with | some (.earlyLimit n) => n.toNat | _ => 0, suite := c.suite, alpn := c.selectedAlpn, serverName := nameOf w (helloOf c), certificateChain := ((if cfg.side = .server then c.ownCertificate else c.peerCertificate).map fun cert => cert.certificateList.map Tls.CertificateEntry.certData).getD ((c.psk.map Psk.certificateChain).getD []), certificateType := if (if cfg.side = .server then c.ownCertificate else c.peerCertificate).isSome then (if cfg.side = .server then c.ownCertificateType else c.peerCertificateType) else (c.psk.map Psk.certificateType).getD 0, authenticationAt := c.authenticationAt, externallySharedNames := [] }

/-- Sections 4.4.1 and 4.6.2: post-handshake authentication starts from the
initial handshake through client Finished plus only its own request. RFC 8446 sections 4.6.2 and 4.4.1. -/
def startResponse (w : Codec) (k : Crypto) (cfg : Config) (c : State) (sender : Side)
    (cert : Certificate) : State :=
  match c.requests.find? fun r => r.context == cert.context with
  | none => c
  | some req =>
      { c with response := some { request := req, transcript := c.initialTranscript ++ w.encode (.certificateRequest req) ++ w.encode (.certificate cert), certificate := some cert, key := certificateKey k cfg c sender cert, awaitingVerify := cert.certificateList != [], awaitingFinished := cert.certificateList == [] }, requests := c.requests.filter fun r => r.context != cert.context }

/-- What one accepted message changes, before the transcript and the phase
are recorded. RFC 8446 sections 4.1 through 4.6 and 7. -/
def applyMessage (w : Codec) (k : Crypto) (cfg : Config) (c : State)
    (sender : Side) (m : Body) : State :=
  match m with
  | .clientHello ch =>
      let base := { c with hello := some ch, firstHello := c.firstHello.or (some ch), earlyOffered := decide (Has ch.exts 42), randomCounter := c.randomCounter + 2 }
      if c.retry.isSome then base else installEarly w k cfg base ch
  | .serverHello sh =>
      if sh.random = w.retryRandom then
        { c with retry := some sh, earlyWrite := none, earlyRead := none, earlyExporterMaster := [], earlyAccepted := false, hash := ((k.suite sh.cipherSuite).map SuiteInfo.hash).getD c.hash, transcript := w.messageHash (k.hash (((k.suite sh.cipherSuite).map SuiteInfo.hash).getD c.hash) c.transcript), randomCounter := c.randomCounter + 1 }
      else { installHandshake w k cfg c sh with randomCounter := c.randomCounter + 1 }
  | .encryptedExtensions es =>
      let selectedType := fun (t : UInt16) =>
        match (findExt es t).bind (w.extension .ee t) with
        | some (.certificateType kind) => kind | _ => 0
      { c with earlyAccepted := decide (Has es 42), peerGroups := (match (findExt es 10).bind (w.extension .ee 10) with | some (.groups gs) => gs | _ => []), ownCertificateType := selectedType (if cfg.side = .client then 19 else 20), peerCertificateType := selectedType (if cfg.side = .client then 20 else 19), earlyRead := if Has es 42 then c.earlyRead else none, earlyWrite := if Has es 42 then c.earlyWrite else none, selectedAlpn := match (findExt es 16).bind (w.extension .ee 16) with | some (.protocols [n]) => some n | _ => none }
  | .certificateRequest req =>
      if c.phase = .connected then
        { c with requests := c.requests ++ [req], requestContexts := c.requestContexts ++ [req.context], randomCounter := c.randomCounter + 1 }
      else { c with initialRequest := some req, requestContexts := c.requestContexts ++ [req.context], randomCounter := c.randomCounter + 1 }
  | .certificate cert =>
      if c.phase = .connected then startResponse w k cfg c sender cert else
      if sender = cfg.side then { c with ownCertificate := some cert }
      else { c with peerCertificate := some cert, peerKey := certificateKey k cfg c sender cert }
  | .certificateVerify _ =>
      if c.phase = .connected then
        { c with response := c.response.map fun r => { r with transcript := r.transcript ++ w.encode m, awaitingVerify := false, awaitingFinished := true } }
      else c
  | .finished _ =>
      if c.phase = .connected then { c with response := none } else
      if sender = .server then installApplication w k cfg c m else
      let transcript := c.transcript ++ w.encode m
      let resumption := derive w k c.hash c.masterSecret "res master" transcript
      let base := { c with clientFinished := true, initialTranscript := transcript, resumptionMaster := resumption, masterSecret := [], clientHandshakeSecret := [], earlyRead := none, earlyWrite := none }
      setTraffic cfg base .client ⟨.application false, c.clientApplicationSecret, 0⟩
  | .endOfEarlyData => { c with earlyEnded := true, earlyRead := none, earlyWrite := none }
  | .newSessionTicket t =>
      if c.ticketNonces.length < cfg.ticketLimit then
        { c with ticketNonces := c.ticketNonces ++ [t.ticketNonce], tickets := if t.ticketLifetime = 0 then c.tickets else c.tickets ++ [ticketPsk w k cfg c t], randomCounter := c.randomCounter + 1 }
      else c
  | .keyUpdate request =>
      let old := if sender = cfg.side then c.write else c.read
      let next := expandLabel w k c.hash old.secret (text "traffic upd") [] c.hash.length
      let tag := match old.epoch with | .application tag => !tag | _ => false
      let base := setTraffic cfg c sender ⟨.application tag, next, 0⟩
      { base with updatePending := if sender = cfg.side then (if request = 0 then false else c.updatePending) else c.updatePending || request == 1, clientApplicationSecret := if sender = .client then next else c.clientApplicationSecret, serverApplicationSecret := if sender = .server then next else c.serverApplicationSecret }

/-- Successful message processing. The caller has checked order, syntax,
authentication, sender obligations and the record boundary. RFC 8446 sections 4.1 through 4.6 and 7. -/
def commitMessage (w : Codec) (k : Crypto) (cfg : Config) (c : State)
    (sender : Side) (m : Body) (phase : Phase) : State :=
  let updated := applyMessage w k cfg c sender m
  let withTranscript := if c.phase = .connected ∨
      (match m with | .newSessionTicket _ | .keyUpdate _ => true | _ => false) then updated
    else append w updated m
  { withTranscript with phase := phase, firstServerMessage :=
      c.firstServerMessage || (match m with | .serverHello _ => true | _ => false) }

/-- Alignment before every possible key change, section 5.1. RFC 8446 sections 5.1. -/
def boundaryMessage : Body → Bool
  | .clientHello _ | .serverHello _ | .endOfEarlyData | .finished _ | .keyUpdate _ => true
  | _ => false

/-- RFC 8446 sections 4 and 6. -/
def handshakeChecks (w : Codec) (k : Crypto) (cfg : Config)
    (c : State) (sender : Side) (m : Body) : Checks :=
  [(((nextPhase w c sender m).isSome : Prop), (10 : UInt8))] ++ messageChecks w k cfg c.nowMs c sender m


/-- RFC 8446 sections 4.4.4 and 4.6.1. -/
def messageEffects (w : Codec) (k : Crypto) (cfg : Config) (c : State)
    (sender : Side) (m : Body) : List Effect :=
  match m with
  | .finished _ => if sender = .client ∧ c.phase ≠ .connected then
      [.parameters c.suite c.selectedAlpn (nameOf w (helloOf c))] ++
        (if cfg.side = .client then [.groups c.peerGroups] else []) else []
  | .newSessionTicket t => if cfg.side = .client ∧ t.ticketLifetime != 0 ∧
        c.ticketNonces.length < cfg.ticketLimit then
      [.ticket (ticketPsk w k cfg c t)] else []
  | _ => []

/-- Appendix D.4: a nonempty legacy session identifier requires one CCS
immediately after the server first sends ServerHello or HelloRetryRequest. -/
def compatibilityEffects (w : Codec) (cfg : Config) (c : State) (messages : List Body) : List Effect :=
  if cfg.side = .server ∧ c.firstServerMessage = false ∧
      (helloOf c).legacySessionId ≠ [] ∧
      (messages.any fun m => match m with | .serverHello _ => true | _ => false) then
    [.wire (w.recordBytes ⟨20, 0x0303, [1]⟩)] else []

/-- Sections 4 and 5.1: the record path alone can invoke this processing
relation. The rest of the record is supplied, so key changes cannot swallow
bytes encrypted under the wrong epoch. -/
inductive ReceiveHandshake (w : Codec) (k : Crypto) (cfg : Config) :
    State → Body → Bytes → State → List Effect → Prop where
  | accept (c : State) (m : Body) (rest : Bytes) (phase : Phase) :
      nextPhase w c cfg.side.peer m = some phase →
      Good (handshakeChecks w k cfg c cfg.side.peer m) →
      (boundaryMessage m = true → rest = []) →
      ReceiveHandshake w k cfg c m rest
        (commitMessage w k cfg c cfg.side.peer m phase)
        (messageEffects w k cfg c cfg.side.peer m)

/-- Per-record key derivation, nonce XOR and update-before-wrap, sections
5.3, 5.5 and 7.3. The cipher's recommended usage limit is mandatory here. RFC 8446 sections 7.3. -/
def keyBytes (w : Codec) (k : Crypto) (c : State) (t : Traffic) (info : SuiteInfo) :=
  expandLabel w k (if t.epoch = .early then c.earlyHash else c.hash) t.secret (text "key") [] info.keyLength
/-- RFC 8446 sections 5.3. -/
def nonce (w : Codec) (k : Crypto) (c : State) (t : Traffic) (info : SuiteInfo) : Bytes :=
  let length := max 8 info.nonceMin
  let iv := expandLabel w k (if t.epoch = .early then c.earlyHash else c.hash) t.secret (text "iv") [] length
  Tls.recordNonce iv t.sequence

/-- RFC 8446 sections 5.3. -/
def bump (t : Traffic) : Traffic :=
  if t.epoch = .plaintext then t else { t with sequence := t.sequence + 1 }

/-- RFC 8446 sections 5.2 and 5.4. -/
def inner (kind : UInt8) (content : Bytes) (padding : Nat) : Bytes :=
  content ++ [kind] ++ List.replicate padding 0

/-- RFC 8446 sections 5.4. -/
def splitInner (bytes : Bytes) : Option (UInt8 × Bytes) :=
  let reversed := bytes.reverse.dropWhile (· == 0)
  match reversed with
  | [] => none
  | kind :: rest => some (kind, rest.reverse)

/-- RFC 8446 sections 5. -/
def ccsWindow (cfg : Config) (c : State) : Prop :=
  c.firstHello.isSome ∧ peerFinished cfg c = false

/-- RFC 8446 sections 4.4.4, 4.5 and 7.3. -/
def readTraffic (cfg : Config) (c : State) : Traffic :=
  if cfg.side = .server ∧ c.earlyAccepted = true ∧ c.earlyEnded = false then
    c.earlyRead.getD c.read else c.read
/-- RFC 8446 sections 4.4.4, 4.5 and 7.3. -/
def writeTraffic (cfg : Config) (c : State) : Traffic :=
  if cfg.side = .client ∧ c.earlyOffered = true ∧ c.retry = none ∧
      c.earlyEnded = false ∧ c.earlyWrite.isSome then c.earlyWrite.getD c.write else c.write

/-- RFC 8446 sections 5.3. -/
def bumpRead (cfg : Config) (c : State) : State :=
  if cfg.side = .server ∧ c.earlyAccepted = true ∧ c.earlyEnded = false then
    { c with earlyRead := c.earlyRead.map bump } else { c with read := bump c.read }
/-- RFC 8446 sections 5.3. -/
def bumpWrite (cfg : Config) (c : State) (kind : UInt8) : State :=
  if (kind ≠ 21 ∨ (cfg.side = .client ∧ c.earlyAccepted = true)) ∧ cfg.side = .client ∧
      c.earlyOffered = true ∧ c.retry = none ∧ c.earlyEnded = false ∧ c.earlyWrite.isSome then
    { c with earlyWrite := c.earlyWrite.map bump } else { c with write := bump c.write }

/-- Sections 5.2 and 7.3: early records keep the PSK cipher and hash. -/
def trafficSuite (c : State) (t : Traffic) : UInt16 :=
  if t.epoch = .early then c.earlySuite else c.suite

/-- Section 6: an alert is protected "as specified by the current connection
state". Appendix A.1: after the ServerHello a client alert goes under the
handshake key "if possible". Once the server has accepted 0-RTT it reads
under the early key until EndOfEarlyData (Appendix A.2, section 4.2.10), and
the client sends EndOfEarlyData only after the server's Finished (section
4.5). So from the accepting EncryptedExtensions to EndOfEarlyData a client
alert stays under the early key (`Tls.ClientAlertKey`). -/
def recordTraffic (cfg : Config) (c : State) (kind : UInt8) : Traffic :=
  if kind = 21 ∧ ¬ (cfg.side = .client ∧ c.earlyAccepted = true) then c.write
  else writeTraffic cfg c

/-- A concrete wire record produced with the current traffic secret and
sequence number. No supplied encryption-success bit is accepted. -/
def SendContentOk (kind : UInt8) (bytes : Bytes) : Prop :=
  (kind = 21 ∨ kind = 22 ∨ kind = 23) ∧
  (kind = 22 → bytes ≠ []) ∧ (kind = 21 → bytes.length = 2)

/-- RFC 8446 sections 5.5, 6.1 and 6.2: the records a record of this content
type leaves unused under its key. Application data leaves two (a handshake
record, so a KeyUpdate can still replace the key, and an alert). A handshake
record leaves one (an alert). An alert may take the last. -/
def recordReserve (kind : UInt8) : Nat :=
  if kind = 21 then 0 else if kind = 22 then 1 else 2

@[simp] theorem recordReserve_alert : recordReserve 21 = 0 := rfl
@[simp] theorem recordReserve_handshake : recordReserve 22 = 1 := rfl
@[simp] theorem recordReserve_application : recordReserve 23 = 2 := rfl

/-- Record protection, with the content-type rules shared by both forms. -/
inductive SendRecord (w : Codec) (k : Crypto) (cfg : Config) :
    State → UInt8 → Bytes → State → Bytes → Prop where
  | plain (c : State) (kind : UInt8) (bytes : Bytes) (version : UInt16) :
      (recordTraffic cfg c kind).epoch = .plaintext → kind ≠ 23 → bytes.length ≤ 16384 →
      (version = 0x0303 ∨
        (cfg.side = .client ∧ c.firstHello = none ∧ kind = 22 ∧ version = 0x0301)) →
      SendContentOk kind bytes →
      SendRecord w k cfg c kind bytes c
        (w.recordBytes ⟨kind, version, bytes⟩)
  | encrypted (c : State) (kind : UInt8) (bytes : Bytes) (padding : Nat)
      (info : SuiteInfo) (ciphertext : Bytes) :
      k.suite (trafficSuite c (recordTraffic cfg c kind)) = some info → (recordTraffic cfg c kind).epoch ≠ .plaintext → kind ≠ 20 →
      (recordTraffic cfg c kind).sequence < 2 ^ 64 →
      (recordTraffic cfg c kind).sequence + recordReserve kind < info.recordLimit →
      (inner kind bytes padding).length ≤ 16385 →
      (kind = 22 ∨ kind = 21 → bytes ≠ []) →
      ciphertext = k.aeadSeal (trafficSuite c (recordTraffic cfg c kind)) (keyBytes w k c (recordTraffic cfg c kind) info)
        (nonce w k c (recordTraffic cfg c kind) info)
        (w.header 23 0x0303 ((inner kind bytes padding).length + info.expansion))
        (inner kind bytes padding) →
      ciphertext.length ≤ 16640 →
      SendContentOk kind bytes →
      SendRecord w k cfg c kind bytes (bumpWrite cfg c kind)
        (w.recordBytes ⟨23, 0x0303, ciphertext⟩)

/-- RFC 8446 sections 5.5 and 6.1: the alert key has `n` unused records. -/
def AlertRoom (k : Crypto) (cfg : Config) (c : State) (n : Nat) : Prop :=
  (recordTraffic cfg c 21).epoch = .plaintext ∨
  ∃ info, k.suite (trafficSuite c (recordTraffic cfg c 21)) = some info ∧
    (recordTraffic cfg c 21).sequence + n ≤ info.recordLimit

/-- Sending fragmentation permits arbitrary nonempty chunks. Messages which
end a key epoch finish the final record; records never interleave an unfinished
handshake with application or alert traffic. -/
inductive SendChunks (w : Codec) (k : Crypto) (cfg : Config) :
    State → Bytes → State → List Effect → Prop where
  | done (c : State) : SendChunks w k cfg c [] c []
  | more (c d e : State) (chunk rest : Bytes) (wire : Bytes) (effects : List Effect) :
      chunk ≠ [] → SendRecord w k cfg c 22 chunk d wire →
      SendChunks w k cfg d rest e effects →
      SendChunks w k cfg c (chunk ++ rest) e (.wire wire :: effects)

/-- A send in one record uses the fewest records: its bytes are nonempty. -/
theorem SendChunks.one_record {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {bytes : Bytes} {e : Effect} (sent : SendChunks w k cfg c bytes d [e]) :
    [e].length ≤ (bytes.length + 16383) / 16384 := by
  cases sent with
  | more _ _ _ chunk rest _ _ ne _ _ =>
    have : 0 < chunk.length := List.length_pos_iff.mpr ne
    simp only [List.length_append, List.length_singleton]
    omega

/-- `one_record`, stated for bytes equal to the sent ones (such as
`w.encode m` or `messages.flatMap w.encode`), so that checking it never
evaluates a closed length. -/
theorem SendChunks.one_record_of {w : Codec} {k : Crypto} {cfg : Config} {c d : State}
    {bytes target : Bytes} {e : Effect} (sent : SendChunks w k cfg c bytes d [e])
    (same : bytes = target) :
    [e].length ≤ (target.length + 16383) / 16384 :=
  same ▸ sent.one_record

/-- RFC 8446 section 5.1: a send's effects need not all leave in its own
step. The records are sealed at send time, with the keys and sequence
numbers then current, so a message that ends a key epoch cannot put its tail
under the next one. The step emits a prefix of its effects (`all` emits
every one); the rest waits, in order, in `State.outgoing` for `.flush`. -/
inductive Emit : State → List Effect → State → List Effect → Prop where
  | all (d : State) (effects : List Effect) : Emit d effects d effects
  | held (d : State) (now later : List Effect) : later ≠ [] →
      Emit d (now ++ later) { d with outgoing := later } now

/-- Fatal termination erases connection secrets, PSKs, cached tickets,
fragments and pending authentication work. Config is external immutable
credential storage; its lifecycle belongs to the caller. -/
def erase (c : State) : State :=
  { nowMs := c.nowMs, failed := true, readClosed := true, writeClosed := true }

/-- A fatal alert is itself sent before erasure using the current write
epoch. When the write direction is already closed there is no alert to send.
RFC 8446 sections 5.3 and 6.2: the sequence number is implicit, so the
peer can open the alert only after every record sealed before it. A record
still held in `State.outgoing` was never emitted and is dropped by the
erasure, so with one held no alert is sent (section 6.2: an endpoint
"SHOULD send an appropriate fatal alert"; it never permits one the peer
cannot open). Reads never reach `held`: no record is read while a sealed
record is held (`ReadsRecords`). -/
inductive Abort (w : Codec) (k : Crypto) (cfg : Config) :
    State → UInt8 → State → List Effect → Prop where
  | alert (c d : State) (a : UInt8) (wire : Bytes) :
      c.writeClosed = false → c.outgoing.any Effect.isWire = false →
      SendRecord w k cfg { c with outgoing := [] } 21
        (Tls.alertG.enc ⟨2, a⟩) d wire →
      Abort w k cfg c a (erase c) [.wire wire, .log a, .failed a, .closeWrite]
  | held (c : State) (a : UInt8) :
      c.writeClosed = false → c.outgoing.any Effect.isWire = true →
      Abort w k cfg c a (erase c) [.log a, .failed a, .closeWrite]
  | closed (c : State) (a : UInt8) :
      c.writeClosed = true → Abort w k cfg c a (erase c) [.log a, .failed a]
  | exhausted (c : State) (a : UInt8) :
      c.writeClosed = false →
      (recordTraffic cfg c 21).epoch ≠ .plaintext →
      ((recordTraffic cfg c 21).sequence ≥ 2 ^ 64 ∨
       ∀ info, k.suite (trafficSuite c (recordTraffic cfg c 21)) = some info →
         (recordTraffic cfg c 21).sequence ≥ info.recordLimit) →
      Abort w k cfg c a (erase c) [.log a, .failed a, .closeWrite]

/-- Sections 4.2.8 and 6: the server may check the offered share list. -/
def OptionalPeerFault (w : Codec) (k : Crypto) (cfg : Config)
    (_c : State) (m : Body) (a : UInt8) : Prop :=
  cfg.side = .server ∧ a = 47 ∧
  match m with
  | .clientHello ch => ∃ ks, ExtIs w ch.exts 51 (.shares ks) ∧
      ¬ ((ks.map Tls.KeyShareEntry.group).Nodup ∧
        (∃ gs, ExtIs w ch.exts 10 (.groups gs) ∧ (ks.map Tls.KeyShareEntry.group).Sublist gs) ∧
        ∀ entry ∈ ks, entry.group ∈ cfg.groups → k.validPublic entry.group entry.keyExchange = true)
  | _ => False

/-- Section 4.1.1: common suites and PSK modes are computed from the saved offer. -/
def CommonSuite (k : Crypto) (cfg : Config) (c : State) (suite : UInt16) : Prop :=
  suite ∈ cfg.suites ∧ suite ∈ (helloOf c).cipherSuites ∧ (k.suite suite).isSome

/-- Sections 4.1.1, 4.2.11 and 4.6.1: a known compatible PSK before binder
checking. An expired ticket is not one the server may select (`BinderPsk`,
`SentServerHello`), so it does not count here either: an offer whose only
known PSK has expired leaves the server the negotiation aborts. -/
def KnownPsk (w : Codec) (k : Crypto) (cfg : Config) (c : State) : Prop :=
  ∃ o identity p suite info, ExtIs w (helloOf c).exts 41 (.offeredPsks o) ∧
    identity ∈ o.identities ∧ pskByIdentity cfg identity.identity = some p ∧
    (p.external = true ∨ (p.issuedAt ≤ c.nowMs ∧ c.nowMs - p.issuedAt ≤ p.lifetime * 1000)) ∧
    CommonSuite k cfg c suite ∧ k.suite suite = some info ∧ info.hash = p.hash ∧
    (modes w (helloOf c) 0 ∨ (modes w (helloOf c) 1 ∧
      ∃ group ∈ cfg.groups, grouped w (helloOf c) group))

/-- Sections 4.1.1 and 6.2: refusal is tied to an actual negotiation failure. -/
def LocalAbortAllowed (w : Codec) (k : Crypto) (cfg : Config)
    (c : State) (a : UInt8) : Prop :=
  cfg.side = .server ∧ c.phase = .answerHello ∧
  (((a = 40 ∨ a = 71) ∧
     ((¬ ∃ suite, CommonSuite k cfg c suite) ∨
      (¬ KnownPsk w k cfg c ∧
        ((¬ ∃ group ∈ cfg.groups, grouped w (helloOf c) group) ∨
          ¬ UsableCredential w k cfg c)))) ∨
   (a = 120 ∧ cfg.alpn ≠ [] ∧ Has (helloOf c).exts 16 ∧
     ∀ names, ExtIs w (helloOf c).exts 16 (.protocols names) →
       ∀ protocol ∈ names, protocol ∉ cfg.alpn) ∨
   ((a = 115 ∨ a = 51) ∧ Has (helloOf c).exts 41 ∧ ¬ KnownPsk w k cfg c ∧
     ¬ UsableCredential w k cfg c) ∨
   (a = 109 ∧ ¬ Has (helloOf c).exts 13 ∧ ¬ KnownPsk w k cfg c) ∨
   (a = 112 ∧ cfg.serverName ≠ [] ∧ nameOf w (helloOf c) ≠ [] ∧
     nameOf w (helloOf c) ≠ cfg.serverName))

/-- Section 5.1: consume all complete messages in one record, saving only
the final proper prefix. Reassembly is header-first: the four-octet header
(section 4) says whether a whole message has arrived, the decoder sees only
that whole message, and a buffered prefix is never decoded. The last index
counts the octets handed to the decoder; each received octet is decoded at
most once (`Consume.decoder_work`, `Deliver.decoder_work`). -/
inductive Consume (w : Codec) (k : Crypto) (cfg : Config) :
    State → Bytes → State → List Effect → Nat → Prop where
  | empty (c : State) : Consume w k cfg c [] { c with incomingFragment := [] } [] 0
  | prefix (c : State) (bytes : Bytes) :
      bytes ≠ [] → Incomplete bytes →
      Consume w k cfg c bytes { c with incomingFragment := bytes, incomingEpoch := (readTraffic cfg c).epoch } [] 0
  | message (c d e : State) (bytes frame rest : Bytes) (m : Body) (first tail : List Effect)
      (work : Nat) :
      Frame bytes frame rest → w.decode frame = .message m [] →
      ReceiveHandshake w k cfg c m rest d first → Consume w k cfg d rest e tail work →
      Consume w k cfg c bytes e (first ++ tail) (frame.length + work)
  | malformed (c d : State) (bytes frame rest : Bytes) (effects : List Effect) :
      Frame bytes frame rest → w.decode frame = .malformed → Abort w k cfg c 50 d effects →
      Consume w k cfg c bytes d effects frame.length
  | unknown (c d : State) (bytes frame rest : Bytes) (effects : List Effect) :
      Frame bytes frame rest → w.decode frame = .unexpected → Abort w k cfg c 10 d effects →
      Consume w k cfg c bytes d effects frame.length
  | rejected (c d : State) (bytes frame rest : Bytes) (m : Body) (a : UInt8)
      (effects : List Effect) :
      Frame bytes frame rest → w.decode frame = .message m [] →
      fault (handshakeChecks w k cfg c cfg.side.peer m) = some a →
      Abort w k cfg c a d effects → Consume w k cfg c bytes d effects frame.length
  | boundary (c d : State) (bytes frame rest : Bytes) (m : Body) (effects : List Effect) :
      Frame bytes frame rest → w.decode frame = .message m [] → boundaryMessage m = true →
      rest ≠ [] → Abort w k cfg c 10 d effects → Consume w k cfg c bytes d effects frame.length
  | optional (c d : State) (bytes frame rest : Bytes) (m : Body) (a : UInt8)
      (effects : List Effect) :
      Frame bytes frame rest → w.decode frame = .message m [] → OptionalPeerFault w k cfg c m a →
      Abort w k cfg c a d effects → Consume w k cfg c bytes d effects frame.length

/-- RFC 8446 sections 4.4.4 and 4.6.2. A client reads application data once
both Finished messages are in the run (the protocol's `MainComplete`): a
client that closed its write side before its Finished (decision 19) refuses
the server's 0.5-RTT data. -/
def appAllowed (cfg : Config) (c : State) (sending : Bool) : Prop :=
  if sending then
    (cfg.side = .client → c.response = none) ∧ c.updatePending = false ∧
    (if cfg.side = .server then c.serverFinished = true else c.clientFinished = true)
  else if cfg.side = .client then c.serverFinished = true ∧ c.clientFinished = true else
    c.clientFinished = true ∧ c.response = none

/-- RFC 8446 sections 4.2.10 and 4.6.3. Early records are Application Data
records, so an owed KeyUpdate response comes before them too ("prior to
sending its next Application Data record"). -/
def earlyAllowed (cfg : Config) (c : State) (sending : Bool) : Prop :=
  if sending then cfg.side = .client ∧ c.earlyOffered = true ∧ c.retry = none ∧
    c.earlyEnded = false ∧ c.earlyWrite.isSome ∧ c.updatePending = false
  else cfg.side = .server ∧ c.earlyAccepted = true ∧ c.earlyEnded = false ∧ c.earlyRead.isSome

/-- RFC 8446 sections 4.6.1. -/
def earlyLimit (w : Codec) (cfg : Config) (c : State) : Nat :=
  ((earlyPsk w cfg (helloOf c)).map Psk.earlyLimit).getD 0

/-- RFC 8446 sections 5.1 and 5.4: the record-layer rules on the content of
a record: a defined content type, no empty Handshake or Alert content, and
no other content inside a partly received handshake message. They hold
after a closure alert too (section 6.1 ignores data, not the record
layer). -/
@[simp] def shapeChecks (c : State) (kind : UInt8) (bytes : Bytes) : Checks :=
  [((kind = 21 ∨ kind = 22 ∨ kind = 23), 10),
   ((kind = 22 ∨ kind = 21 → bytes ≠ []), 10),
   ((kind ≠ 22 → c.incomingFragment = []), 10)]

/-- RFC 8446 sections 4.4.4, 5.1 and 6. -/
def contentChecks (w : Codec) (cfg : Config) (c : State)
    (kind : UInt8) (bytes : Bytes) : Checks :=
  shapeChecks c kind bytes ++
  [((kind = 23 → appAllowed cfg c false ∨ earlyAllowed cfg c false), 10),
   ((kind = 23 → earlyAllowed cfg c false →
      c.earlyReceived + bytes.length ≤ earlyLimit w cfg c), 10),
   ((kind = 21 → (decodeAlert bytes).isSome), 50),
   ((kind = 22 → c.incomingFragment ≠ [] → c.incomingEpoch = (readTraffic cfg c).epoch), 10)]

/-- Section 6.1 closure is directional. user_canceled suppresses further
application input, but processing continues far enough to distinguish the
following close_notify from a truncated transport. -/
inductive Deliver (w : Codec) (k : Crypto) (cfg : Config) :
    State → UInt8 → Bytes → State → List Effect → Prop where
  | handshake (c d : State) (bytes : Bytes) (effects : List Effect) (work : Nat) :
      c.readCanceled = false → Good (contentChecks w cfg c 22 bytes) →
      Consume w k cfg c (c.incomingFragment ++ bytes) d effects work →
      Deliver w k cfg c 22 bytes d effects
  | application (c : State) (bytes : Bytes) :
      Good (contentChecks w cfg c 23 bytes) → c.readCanceled = false →
      Deliver w k cfg c 23 bytes
        { c with earlyReceived := if earlyAllowed cfg c false then c.earlyReceived + bytes.length else c.earlyReceived }
        [.application bytes (decide (earlyAllowed cfg c false))]
  /-- Section 6.1: data after the peer's user_canceled is ignored, once it
  passes the record-layer rules of sections 5.1 and 5.4. -/
  | canceledData (c : State) (kind : UInt8) (bytes : Bytes) :
      c.readCanceled = true → kind ≠ 21 → Good (shapeChecks c kind bytes) →
      Deliver w k cfg c kind bytes c []
  /-- Sections 5.1 and 5.4: content after the peer's user_canceled that
  breaks a record-layer rule ends the connection like any other. -/
  | canceledRejected (c d : State) (kind : UInt8) (bytes : Bytes) (a : UInt8)
      (effects : List Effect) :
      c.readCanceled = true → kind ≠ 21 → fault (shapeChecks c kind bytes) = some a →
      Abort w k cfg c a d effects → Deliver w k cfg c kind bytes d effects
  | closure (c : State) (bytes : Bytes) (a : AlertMsg) :
      Good (contentChecks w cfg c 21 bytes) → decodeAlert bytes = some a → a.description = 0 →
      Deliver w k cfg c 21 bytes { c with readClosed := true, incomingFragment := [] }
        [.peerAlert 0, .cleanEnd]
  | canceled (c : State) (bytes : Bytes) (a : AlertMsg) :
      Good (contentChecks w cfg c 21 bytes) → decodeAlert bytes = some a → a.description = 90 →
      Deliver w k cfg c 21 bytes { c with readCanceled := true } [.peerAlert 90]
  | fatal (c : State) (bytes : Bytes) (a : AlertMsg) :
      Good (contentChecks w cfg c 21 bytes) → decodeAlert bytes = some a →
      a.description ≠ 0 → a.description ≠ 90 →
      Deliver w k cfg c 21 bytes (erase c)
        [.peerAlert a.description, .log a.description, .failed a.description, .closeWrite]
  | rejected (c d : State) (kind : UInt8) (bytes : Bytes) (a : UInt8) (effects : List Effect) :
      (c.readCanceled = false ∨ kind = 21) → fault (contentChecks w cfg c kind bytes) = some a → Abort w k cfg c a d effects →
      Deliver w k cfg c kind bytes d effects

/-- Unprotected CCS is ignored only in its RFC-defined window. It never
advances a traffic sequence number and is never part of the transcript. RFC 8446 sections 5.1 and 5.2. -/
def recordChecks (cfg : Config) (c : State) (r : TLSPlaintext) : Checks :=
  [((if r.ctype = 20 then ccsWindow cfg c ∧ r.fragment = [1] else True), 10),
   ((if (readTraffic cfg c).epoch = .plaintext ∨ r.ctype = 20 then
      r.fragment.length ≤ 16384 else r.fragment.length ≤ 16640), 22),
   (((readTraffic cfg c).epoch = .plaintext → r.ctype ≠ 23), 10),
   (((readTraffic cfg c).epoch ≠ .plaintext → r.ctype = 20 ∨ r.ctype = 23), 10)]

/-- Section 4.2.10 rejection: after a HelloRetryRequest all early-data
application records are skipped; after a ServerHello trial decryption under
the handshake key separates rejected early records from the client's
handshake flight. Both rules are named by the server's reply, so a server
that has not replied reads no record (`ReadsRecords`). The budget bounds
work even when the rejected PSK is unknown. The trial needs a nonce (section
5.3): a handshake read key whose sequence numbers are spent has no trial,
and its record ends the connection (`ReceiveRecord.exhausted`). RFC 8446
sections 4.2.10 and 5.3. -/
def Skippable (cfg : Config) (c : State) (r : TLSPlaintext) : Prop :=
  cfg.side = .server ∧ c.earlyOffered = true ∧ c.earlyAccepted = false ∧
  c.clientFinished = false ∧ c.earlySkipEnded = false ∧ r.ctype = 23 ∧
  (c.phase = .retryHello ∨ c.serverHello.isSome)

inductive ReceiveRecord (w : Codec) (k : Crypto) (cfg : Config) :
    State → TLSPlaintext → State → List Effect → Prop where
  | ccs (c : State) (r : TLSPlaintext) :
      r.ctype = 20 → Good (recordChecks cfg c r) → ReceiveRecord w k cfg c r c []
  | plain (c d : State) (r : TLSPlaintext) (effects : List Effect) :
      r.ctype ≠ 20 → Good (recordChecks cfg c r) →
      (readTraffic cfg c).epoch = .plaintext → Deliver w k cfg c r.ctype r.fragment d effects →
      ReceiveRecord w k cfg c r d effects
  | encrypted (c d : State) (r : TLSPlaintext) (info : SuiteInfo)
      (clear content : Bytes) (kind : UInt8) (effects : List Effect) :
      Good (recordChecks cfg c r) → r.ctype = 23 → k.suite c.suite = some info →
      (readTraffic cfg c).epoch ≠ .plaintext → (readTraffic cfg c).sequence < 2 ^ 64 →
      k.aeadOpen c.suite (keyBytes w k c (readTraffic cfg c) info)
        (nonce w k c (readTraffic cfg c) info)
        (w.header r.ctype r.legacyRecordVersion r.fragment.length) r.fragment = some clear →
      clear.length ≤ 16385 → splitInner clear = some (kind, content) →
      Deliver w k cfg (bumpRead cfg { c with earlySkipEnded := true }) kind content d effects →
      ReceiveRecord w k cfg c r d effects
  | badHeader (c d : State) (r : TLSPlaintext) (a : UInt8) (effects : List Effect) :
      fault (recordChecks cfg c r) = some a →
      (¬ Skippable cfg c r ∨ r.fragment.length > 16640) →
      Abort w k cfg c a d effects → ReceiveRecord w k cfg c r d effects
  | badMac (c d : State) (r : TLSPlaintext) (info : SuiteInfo) (effects : List Effect) :
      Good (recordChecks cfg c r) → r.ctype = 23 → k.suite c.suite = some info →
      (readTraffic cfg c).epoch ≠ .plaintext → ¬ Skippable cfg c r →
      k.aeadOpen c.suite (keyBytes w k c (readTraffic cfg c) info)
        (nonce w k c (readTraffic cfg c) info)
        (w.header r.ctype r.legacyRecordVersion r.fragment.length) r.fragment = none →
      Abort w k cfg c 20 d effects → ReceiveRecord w k cfg c r d effects
  | badInner (c d : State) (r : TLSPlaintext) (info : SuiteInfo) (clear : Bytes)
      (a : UInt8) (effects : List Effect) :
      Good (recordChecks cfg c r) → r.ctype = 23 → k.suite c.suite = some info →
      k.aeadOpen c.suite (keyBytes w k c (readTraffic cfg c) info)
        (nonce w k c (readTraffic cfg c) info)
        (w.header r.ctype r.legacyRecordVersion r.fragment.length) r.fragment = some clear →
      (if clear.length > 16385 then a = 22 else splitInner clear = none ∧ a = 10) →
      Abort w k cfg c a d effects → ReceiveRecord w k cfg c r d effects
  | skip (c : State) (r : TLSPlaintext) :
      Skippable cfg c r → r.fragment.length ≤ 16640 →
      (c.serverHello = none ∨ c.read.sequence < 2 ^ 64 ∧ ∀ info, k.suite c.suite = some info →
        k.aeadOpen c.suite (keyBytes w k c c.read info) (nonce w k c c.read info)
          (w.header r.ctype r.legacyRecordVersion r.fragment.length) r.fragment = none) →
      c.earlySkipped + r.fragment.length ≤ cfg.earlySkipLimit →
      ReceiveRecord w k cfg c r { c with earlySkipped := c.earlySkipped + r.fragment.length } []
  | skipExceeded (c d : State) (r : TLSPlaintext) (effects : List Effect) :
      Skippable cfg c r → r.fragment.length ≤ 16640 →
      (c.serverHello = none ∨ c.read.sequence < 2 ^ 64 ∧ ∀ info, k.suite c.suite = some info →
        k.aeadOpen c.suite (keyBytes w k c c.read info) (nonce w k c c.read info)
          (w.header r.ctype r.legacyRecordVersion r.fragment.length) r.fragment = none) →
      cfg.earlySkipLimit < c.earlySkipped + r.fragment.length →
      Abort w k cfg c 10 d effects → ReceiveRecord w k cfg c r d effects
  | exhausted (c d : State) (r : TLSPlaintext) (effects : List Effect) :
      (readTraffic cfg c).sequence ≥ 2 ^ 64 →
      Abort w k cfg c 80 d effects → ReceiveRecord w k cfg c r d effects

/-- The two exporter entry points make use of early material explicit.
Section 7.5 treats absent and empty context identically. RFC 8446 sections 7.5. -/
def exporter (w : Codec) (k : Crypto) (c : State) (early : Bool)
    (label : Bytes) (context : Option Bytes) (length : Nat) : Bytes :=
  let h := if early then c.earlyHash else c.hash
  expandLabel w k h
    (expandLabel w k h (if early then c.earlyExporterMaster else c.exporterMaster)
      label (k.hash h []) h.length)
    (text "exporter") (k.hash h (context.getD [])) length

/-- A sequence of local messages which can share record protection. An
intermediate key-changing message ends the group, so no boundary is lost by
coalescing the encoded bytes. -/
inductive LocalFlight (w : Codec) (k : Crypto) (cfg : Config) :
    State → List Body → State → List Effect → Prop where
  | last (c : State) (m : Body) (phase : Phase) :
      nextPhase w c cfg.side m = some phase → Good (handshakeChecks w k cfg c cfg.side m) →
      SenderChecks w k cfg c.nowMs c cfg.side m → w.encodable m →
      LocalFlight w k cfg c [m] (commitMessage w k cfg c cfg.side m phase)
        (messageEffects w k cfg c cfg.side m)
  | more (c d : State) (m : Body) (rest : List Body) (phase : Phase) (effects : List Effect) :
      boundaryMessage m = false → nextPhase w c cfg.side m = some phase →
      Good (handshakeChecks w k cfg c cfg.side m) → SenderChecks w k cfg c.nowMs c cfg.side m →
      w.encodable m → LocalFlight w k cfg (commitMessage w k cfg c cfg.side m phase) rest d effects →
      LocalFlight w k cfg c (m :: rest) d (messageEffects w k cfg c cfg.side m ++ effects)

/-- Preserve the actual record counters unless the final message changed
the corresponding key, in which case the new key starts at zero. An early
write key the flight installs (a first ClientHello offering early data) is
kept as installed, as a direct send keeps it. RFC 8446 sections 4.2.10, 5.1,
5.3 and 7.1. -/
def sentFlight (c planned sent : State) : State :=
  { planned with
    write := if planned.write.epoch = c.write.epoch then sent.write else planned.write
    earlyWrite := if planned.earlyWrite.isSome then
      (if c.earlyWrite.isSome then sent.earlyWrite else planned.earlyWrite) else none }

/-- Decision 1: the millisecond clock is a 64-bit machine integer. RFC 8446
gives the clock no range (section 4.2.11.1 measures ticket age in
milliseconds). This is the engine's limit. -/
def clockLimit : Nat := 2 ^ 64

/-- Decision 1: the engine's byte counters (early data sent, received and
skipped) are 64-bit machine integers. RFC 8446 section 4.2.10 bounds early
data by `max_early_data_size`, a uint32 in a ticket; section 4.2.10's skip
budget is the engine's own. -/
def counterLimit : Nat := 2 ^ 64

/-- Machine limits on the configuration (decision 1). -/
structure Config.Fits (cfg : Config) : Prop where
  startTime : cfg.startTimeMs < clockLimit
  /-- The early-data skip budget fits the skip counter. -/
  earlySkip : cfg.earlySkipLimit < counterLimit
  /-- Each configured PSK's early-data limit fits the early-data counters. -/
  earlyLimits : ∀ p ∈ cfg.psks, p.earlyLimit < counterLimit

inductive Input where
  | record (wire : Bytes)
  | send (message : Body)
  | sendFlight (messages : List Body)
  | abortNegotiation (description : UInt8)
  | application (bytes : Bytes)
  | earlyApplication (bytes : Bytes)
  | prepareShare (group : UInt16)
  | changeCipherSpec
  | close
  | cancel
  | transportEnd
  | transportFailure
  | internalFailure
  | tick (elapsedMs : Nat)
  | flush
  | exporter (label : Bytes) (context : Option Bytes) (length : Nat)
  | earlyExporter (label : Bytes) (context : Option Bytes) (length : Nat)
  deriving DecidableEq, Repr

/-- The time an input adds to the clock. -/
def Input.elapsed : Input → Nat
  | .tick elapsedMs => elapsedMs
  | _ => 0

/-- RFC 8446 sections 4.4.4 and 4.2.10. The endpoint owes a handshake send
that decides how the next record is read, and can still send it: a client
between the server's Finished and its own, and a server between a
ClientHello and its EncryptedExtensions (or HelloRetryRequest). Section 6.1:
closing the write side does not affect the read side, so a closed write
side ends the wait. -/
def OwesFlight (cfg : Config) (c : State) : Prop :=
  c.writeClosed = false ∧
  ((cfg.side = .client ∧ c.serverFinished = true ∧ c.clientFinished = false) ∨
   (cfg.side = .server ∧ (c.phase = .answerHello ∨ c.phase = .encryptedExtensions)))

/-- RFC 8446 sections 4.4.4, 4.2.10, 5.3 and 6.2. An endpoint reads no
record while it owes a flight (`OwesFlight`), and the record stays in the
transport: a client that has verified the server's Finished reads nothing
before its own (section 4.4.4), and a server says how the next record is
read (both early-data skip rules, and acceptance) only in its reply and its
EncryptedExtensions (section 4.2.10). And no endpoint reads while a record
it sealed is still held: a peer record can require a fatal alert (section
6.2), and the alert must leave after the records sealed before it (section
5.3). -/
def ReadsRecords (cfg : Config) (c : State) : Prop :=
  ¬ OwesFlight cfg c ∧ c.outgoing = []

/-- The public engine relation. Every accepted receive originates in exactly
one decoded record and every handshake send emits the exact transcript bytes.
There are no unchecked peer-authentication booleans in the input interface.
A handshake send uses the fewest records its bytes need, `⌈n / 2^14⌉`
(engine choice: section 5.1 lets a sender fragment as it likes, and
sections 4.6.3 and 5.5 give the handshake key a fixed budget with no
update). -/
inductive Step (w : Codec) (k : Crypto) (cfg : Config) :
    State → Input → State → List Effect → Prop where
  | receive (c d : State) (wire : Bytes) (r : TLSPlaintext) (effects : List Effect) :
      c.failed = false → c.readClosed = false → ReadsRecords cfg c → decodeRecord wire = .ok r →
      ReceiveRecord w k cfg c r d effects → Step w k cfg c (.record wire) d effects
  | malformedRecord (c d : State) (wire : Bytes) (alert : UInt8) (effects : List Effect) :
      c.failed = false → c.readClosed = false → ReadsRecords cfg c →
      decodeRecord wire = .error alert →
      Abort w k cfg c alert d effects → Step w k cfg c (.record wire) d effects
  | ignored (c : State) (wire : Bytes) :
      (c.failed = true ∨ c.readClosed = true) → Step w k cfg c (.record wire) c []
  | send (c sent : State) (m : Body) (phase : Phase) (effects : List Effect) :
      c.failed = false → c.writeClosed = false → c.writeCanceled = false →
      nextPhase w c cfg.side m = some phase →
      Good (handshakeChecks w k cfg c cfg.side m) →
      SenderChecks w k cfg c.nowMs c cfg.side m →
      w.encodable m →
      SendChunks w k cfg c (w.encode m) sent effects →
      effects.length ≤ ((w.encode m).length + 16383) / 16384 → c.outgoing = [] →
      ∀ (d : State) (emitted : List Effect),
      Emit (commitMessage w k cfg sent cfg.side m phase)
        (effects ++ compatibilityEffects w cfg c [m] ++ messageEffects w k cfg c cfg.side m)
        d emitted →
      Step w k cfg c (.send m) d emitted
  | sendFlight (c planned sent : State) (messages : List Body)
      (wireEffects semanticEffects : List Effect) :
      c.failed = false → c.writeClosed = false → c.writeCanceled = false →
      LocalFlight w k cfg c messages planned semanticEffects →
      SendChunks w k cfg c (messages.flatMap w.encode) sent wireEffects →
      wireEffects.length ≤ ((messages.flatMap w.encode).length + 16383) / 16384 →
      c.outgoing = [] →
      ∀ (d : State) (emitted : List Effect),
      Emit (sentFlight c planned sent)
        (wireEffects ++ compatibilityEffects w cfg c messages ++ semanticEffects) d emitted →
      Step w k cfg c (.sendFlight messages) d emitted
  | abortNegotiation (c d : State) (a : UInt8) (effects : List Effect) :
      c.failed = false → LocalAbortAllowed w k cfg c a → Abort w k cfg c a d effects →
      Step w k cfg c (.abortNegotiation a) d effects
  | invalidSelectedBinder (c d : State) (sh : ServerHello) (effects : List Effect) :
      c.failed = false → c.writeClosed = false → cfg.side = .server →
      c.phase = .answerHello → sh.random ≠ w.retryRandom →
      (selectedIndex w sh).isSome →
      Good (commonHelloChecks w k c sh ++ ServerChecks w k cfg c sh) →
      SenderChecks w k cfg c.nowMs c .server (.serverHello sh) →
      ¬ SelectedBinder w k cfg c.nowMs c (helloOf c) sh →
      Abort w k cfg c 51 d effects →
      Step w k cfg c (.send (.serverHello sh)) d effects
  /-- The same request as a flight of one (a server's ServerHello is
  always alone in its flight): the same fatal outcome. RFC 8446 section
  4.2.11. -/
  | invalidSelectedBinderFlight (c d : State) (sh : ServerHello) (effects : List Effect) :
      c.failed = false → c.writeClosed = false → cfg.side = .server →
      c.phase = .answerHello → sh.random ≠ w.retryRandom →
      (selectedIndex w sh).isSome →
      Good (commonHelloChecks w k c sh ++ ServerChecks w k cfg c sh) →
      SenderChecks w k cfg c.nowMs c .server (.serverHello sh) →
      ¬ SelectedBinder w k cfg c.nowMs c (helloOf c) sh →
      Abort w k cfg c 51 d effects →
      Step w k cfg c (.sendFlight [.serverHello sh]) d effects
  | share (c : State) (group : UInt16) :
      c.failed = false → c.phase = .start ∨ c.phase = .retryHello ∨ c.phase = .answerHello →
      group ∈ cfg.groups →
      Step w k cfg c (.prepareShare group)
        { c with localShares := c.localShares.filter (fun p => p.1 != group) ++ [(group, k.privateKey group (k.fresh c.randomCounter 64))], randomCounter := c.randomCounter + 1 } []
  | application (c d : State) (bytes wire : Bytes) :
      c.failed = false → c.writeClosed = false → c.writeCanceled = false →
      appAllowed cfg c true → SendRecord w k cfg c 23 bytes d wire → c.outgoing = [] →
      Step w k cfg c (.application bytes) d [.wire wire]
  | earlyApplication (c d : State) (bytes wire : Bytes) :
      c.failed = false → c.writeClosed = false → c.writeCanceled = false →
      earlyAllowed cfg c true → c.earlySent + bytes.length ≤ earlyLimit w cfg c →
      SendRecord w k cfg c 23 bytes d wire → c.outgoing = [] →
      Step w k cfg c (.earlyApplication bytes)
        { d with earlySent := c.earlySent + bytes.length } [.wire wire]
  | ccs (c : State) :
      c.failed = false → c.writeClosed = false → c.firstHello.isSome ∧ localFinished cfg c = false →
      c.outgoing = [] →
      Step w k cfg c .changeCipherSpec c [.wire (w.recordBytes ⟨20, 0x0303, [1]⟩)]
  | close (c d : State) (wire : Bytes) :
      c.failed = false → c.writeClosed = false →
      SendRecord w k cfg c 21 (Tls.alertG.enc ⟨1, 0⟩) d wire → c.outgoing = [] →
      Step w k cfg c .close { d with writeClosed := true }
        [.wire wire, .closeWrite]
  /-- Section 6.1: user_canceled, once per connection, with a record left
  under its key for the close_notify that should follow. -/
  | cancel (c d : State) (wire : Bytes) :
      c.failed = false → c.writeClosed = false → c.writeCanceled = false →
      AlertRoom k cfg c 2 →
      SendRecord w k cfg c 21 (Tls.alertG.enc ⟨1, 90⟩) d wire → c.outgoing = [] →
      Step w k cfg c .cancel { d with writeCanceled := true } [.wire wire]
  /-- Section 6.1: with one record left, the cancel is carried by
  close_notify alone ("just closing the connection by sending a
  close_notify"). -/
  | cancelClose (c d : State) (wire : Bytes) :
      c.failed = false → c.writeClosed = false → c.writeCanceled = false →
      ¬ AlertRoom k cfg c 2 →
      SendRecord w k cfg c 21 (Tls.alertG.enc ⟨1, 0⟩) d wire → c.outgoing = [] →
      Step w k cfg c .cancel { d with writeCanceled := true, writeClosed := true }
        [.wire wire, .closeWrite]
  | cleanEnd (c : State) :
      c.readClosed = true → Step w k cfg c .transportEnd c []
  | truncatedEnd (c : State) :
      c.readClosed = false → c.failed = false →
      Step w k cfg c .transportEnd (erase c) [.truncatedEnd, .failed 80, .closeWrite]
  /-- A broken write direction or whole transport cannot carry an alert.
  Preserve a previously authenticated read end; otherwise report truncation.
  Repeated transport failures produce no duplicate terminal notifications. -/
  | transportFailure (c : State) :
      Step w k cfg c .transportFailure (erase c)
        (if c.failed then [] else
          (if c.readClosed then [] else [.truncatedEnd]) ++ [.failed 80, .closeWrite])
  | internalFailure (c d : State) (effects : List Effect) :
      c.failed = false → Abort w k cfg c 80 d effects →
      Step w k cfg c .internalFailure d effects
  | tick (c : State) (elapsed : Nat) :
      c.nowMs + elapsed < clockLimit →
      Step w k cfg c (.tick elapsed)
        { c with nowMs := c.nowMs + elapsed, tickets := c.tickets.filter fun p =>
          c.nowMs + elapsed - p.issuedAt ≤ min p.lifetime 604800 * 1000 ∧
          c.nowMs + elapsed - p.authenticationAt ≤ cfg.ticketMaterialLifetime } []
  | exporter (c : State) (label : Bytes) (context : Option Bytes) (length : Nat) :
      c.failed = false → c.clientFinished = true → c.exporterMaster ≠ [] →
      0 < label.length → label.length + 6 ≤ 255 →
      (∀ b ∈ label, 0 < b.toNat ∧ b.toNat < 128) →
      length ≤ 255 * c.hash.length →
      Step w k cfg c (.exporter label context length) c
        [.exported (exporter w k c false label context length) false]
  | earlyExporter (c : State) (label : Bytes) (context : Option Bytes) (length : Nat) :
      c.failed = false → c.earlyExporterMaster ≠ [] → 0 < label.length → label.length + 6 ≤ 255 →
      (∀ b ∈ label, 0 < b.toNat ∧ b.toNat < 128) →
      length ≤ 255 * c.earlyHash.length →
      Step w k cfg c (.earlyExporter label context length) c
        [.exported (exporter w k c true label context length) true]
  /-- Section 5.1: the held effects of a send leave in order, at least
  one at a time, with no new sealing and no state change but the queue. -/
  | flush (c : State) (now later : List Effect) :
      c.failed = false → now ≠ [] → c.outgoing = now ++ later →
      Step w k cfg c .flush { c with outgoing := later } now

/-- Sections 4, 5 and 6: effects are FIFO queues, including the write-close
marker after all pending record bytes. An abort discards undelivered data. -/
structure Endpoint where
  connection : State := {}
  output : List Effect := []

/-- Sections 4 and 4.2.11: initial state shares the cache clock origin. -/
def initial (cfg : Config) : Endpoint :=
  ⟨{ nowMs := cfg.startTimeMs }, []⟩

/-- Sections 4 through 7: input processing appends effects; draining exposes
one oldest output. No caller-provided queue contents participate in checks.
An input is taken only when the queue after it holds at most
`Config.outputLimit` effects. -/
inductive Action where
  | input (value : Input)
  | drain

/-- Sections 4 through 7: observable drain result. -/
inductive Observation where
  | silent
  | output (effect : Option Effect)

/-- The queue after an input (RFC 8446 sections 5.3 and 6.2). A fresh
failure that sends an alert keeps the wire records already queued, ahead of
it, so the alert leaves after every record sealed before it; any other
fresh failure drops the queue. Pending notifications are dropped by every
fresh failure. -/
def queueAfter (c d : State) (pending effects : List Effect) : List Effect :=
  if d.failed && !c.failed then
    (if effects.any Effect.isWire then pending.filter Effect.isWire else []) ++ effects
  else pending ++ effects

/-- Sections 4 through 7: the sans-I/O interface with retained output queues. -/
inductive Transition (w : Codec) (k : Crypto) (cfg : Config) :
    Endpoint → Action → Observation → Endpoint → Prop where
  | input (c d : State) (pending effects : List Effect) (value : Input) :
      Step w k cfg c value d effects →
      (queueAfter c d pending effects).length ≤ cfg.outputLimit →
      Transition w k cfg ⟨c, pending⟩ (.input value) .silent ⟨d, queueAfter c d pending effects⟩
  | drain (c : State) (effect : Effect) (rest : List Effect) :
      Transition w k cfg ⟨c, effect :: rest⟩ .drain (.output (some effect)) ⟨c, rest⟩
  | empty (c : State) :
      Transition w k cfg ⟨c, []⟩ .drain (.output none) ⟨c, []⟩

/-- A run starts from an empty endpoint and supported configuration; every
observable operation is connected to the state before it. Time is monotone. -/
structure Run (w : Codec) (k : Crypto) (cfg : Config) where
  states : Nat → State
  inputs : Nat → Input
  effects : Nat → List Effect
  supported : Supported w k cfg
  initial : states 0 = ({ nowMs := cfg.startTimeMs } : State)
  step : ∀ n, Step w k cfg (states n) (inputs n) (states (n + 1)) (effects n)

/-- Required local progress is an obligation on the engine, not a premise
that the peer authenticates. A local flight eventually sends its next valid
message or terminates. The server does not wait for EndOfEarlyData before
finishing its flight; a client eventually answers each authentication request;
cancel is followed by close_notify; and pending key updates are answered before
the next application send by appAllowed. Peer and transport progress are
environmental and do not assume a successful handshake. RFC 8446 sections 4.1 through 4.6. -/
def LocalTurn (cfg : Config) (c : State) : Prop :=
  if cfg.side = .server then
    c.phase ∈ [.answerHello, .encryptedExtensions, .serverAuth, .serverCertificate,
      .serverVerify, .serverFinished]
  else c.phase ∈ [.start, .retryHello, .clientStart, .clientCertificate,
    .clientVerify, .clientFinished] ∨ c.requests ≠ [] ∨ c.response.isSome

/-- RFC 8446 sections 4.1 through 4.6 and 6.1. -/
def Obligation (w : Codec) (k : Crypto) (cfg : Config) (r : Run w k cfg) : Prop :=
  (∀ n, (r.states n).failed = false → (r.states n).writeClosed = false →
    LocalTurn cfg (r.states n) → (r.states n).phase ≠ .connected →
    ∃ m, n < m ∧ ((r.states m).failed = true ∨ (r.states m).writeClosed = true ∨
      (r.states m).phase ≠ (r.states n).phase)) ∧
  (∀ n, (r.states n).writeCanceled = true → (r.states n).writeClosed = false →
    ∃ m, n < m ∧ ((r.states m).failed = true ∨ (r.states m).writeClosed = true)) ∧
  (∀ n req, cfg.side = .client → req ∈ (r.states n).requests →
    ∃ m, n < m ∧ ((r.states m).failed = true ∨ (r.states m).writeClosed = true ∨
      (req ∉ (r.states m).requests ∧
        ((r.states m).response.map (fun response => response.request.context)) ≠ some req.context))) ∧
  (∀ n response, cfg.side = .client → (r.states n).response = some response →
    ∃ m, n < m ∧ ((r.states m).failed = true ∨ (r.states m).writeClosed = true ∨
      ((r.states m).response.map (fun active => active.request.context)) ≠ some response.request.context))

end

/-! ## RFC examples

The published wire examples are checked in TlsProtoSpec. These endpoint
checks include a complete accepted handshake run, progress and transcript
ordering, a rejected premature Finished run, and record/key-schedule framing.
-/

/-- RFC 8446 section 4.2.3: the certificate service enforces each RSAE
scheme's digest/MGF1/salt parameters on non-anchor certificate signatures. -/
example (k : Crypto) (cfg : Config) (valid : CertificateServicesOk k cfg) (certificate : Bytes)
    (nonAnchor : k.beginsPath certificate = false) :
    (k.certScheme certificate = some Tls.Sig.rsaPssRsaeSha256 →
      Tls.CertificatePssSignatureOk .sha256 certificate none) ∧
    (k.certScheme certificate = some Tls.Sig.rsaPssRsaeSha384 →
      Tls.CertificatePssSignatureOk .sha384 certificate none) ∧
    (k.certScheme certificate = some Tls.Sig.rsaPssRsaeSha512 →
      Tls.CertificatePssSignatureOk .sha512 certificate none) := by
  exact ⟨fun scheme => valid.2.2.1 certificate Tls.Sig.rsaPssRsaeSha256 .sha256 false
      nonAnchor scheme rfl,
    fun scheme => valid.2.2.1 certificate Tls.Sig.rsaPssRsaeSha384 .sha384 false
      nonAnchor scheme rfl,
    fun scheme => valid.2.2.1 certificate Tls.Sig.rsaPssRsaeSha512 .sha512 false
      nonAnchor scheme rfl⟩

/-- RFC 8446 section 7.1: the finished label is the full tls13-prefixed
HkdfLabel with a thirty-two-octet output and empty context. -/
example : HkdfLabelEncoding (text "tls13 finished") [] 32 =
    [0, 32, 14, 0x74, 0x6C, 0x73, 0x31, 0x33, 0x20,
     0x66, 0x69, 0x6E, 0x69, 0x73, 0x68, 0x65, 0x64, 0] := by
  decide +kernel

/-- RFC 8446 sections 5.2 and 5.4: padding follows the inner content
type; even an empty application payload has a nonzero type to locate. -/
example : inner 23 [] 3 = [23, 0, 0, 0] ∧
    splitInner [23, 0, 0, 0] = some (23, []) ∧
    splitInner [0, 0, 0, 0] = none := by
  decide +kernel

/-- RFC 8446 section 7.4.2: full-width P-256 and Montgomery results;
all-zero X25519 and X448 are rejected even when their lengths are correct. -/
example : SharedSecretOk 23 (List.replicate 31 0 ++ [1]) ∧
    ¬ SharedSecretOk 23 [1] ∧
    SharedSecretOk 29 (List.replicate 31 0 ++ [1]) ∧
    ¬ SharedSecretOk 29 (List.replicate 32 0) ∧
    ¬ SharedSecretOk 30 (List.replicate 56 0) := by
  simp [SharedSecretOk]

/-! RFC 8446 section 2, Figure 1, with server authentication and no client
authentication. The fixed services below are symbolic cryptographic fixtures:
they test the endpoint relation, not cryptographic security. Handshake and
record framing use the protocol encoders. RawPublicKey is negotiated so the
certificate fixture needs only a DER SubjectPublicKeyInfo, not a PKI path.
No endpoint acceptance or progress premise is supplied to the final checks. -/

namespace HandshakeExample

noncomputable section

def publicValue (group : UInt16) : Bytes :=
  if group = 23 then [4] ++
    Tls.be 32 0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296 ++
    Tls.be 32 0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5
  else List.replicate 32 0

def spki : X509Spec.SubjectPublicKeyInfo :=
  ⟨⟨[1, 3, 101, 112], none⟩,
    ([0xd7, 0x5a, 0x98, 0x01, 0x82, 0xb1, 0x0a, 0xb7,
      0xd5, 0x4b, 0xfe, 0xd3, 0xc9, 0x64, 0x07, 0x3a,
      0x0e, 0xe1, 0x72, 0xf3, 0xda, 0xa6, 0x23, 0x25,
      0xaf, 0x02, 0x1a, 0x68, 0xf7, 0x07, 0x51, 0x1a] : Bytes).flatMap
        (fun byte => X509Spec.octetBits byte.toNat)⟩

def certificate : Certificate := ⟨[], [⟨spki.der.encode, []⟩]⟩
def verify : CertificateVerify := ⟨0x0807, [1]⟩
def finishedBytes : Bytes := List.replicate 32 0

def clientHello : ClientHello :=
  ⟨0x0303, List.replicate 32 0, [], [0x1301], [0], some [
    ⟨43, [2, 3, 4]⟩, ⟨13, [0, 2, 8, 7]⟩, ⟨10, [0, 2, 0, 29]⟩,
    ⟨51, [0, 36, 0, 29, 0, 32] ++ publicValue 29⟩, ⟨20, [1, 2]⟩]⟩

def serverHello : ServerHello :=
  ⟨0x0303, List.replicate 32 1, [], 0x1301, 0, some [
    ⟨43, [3, 4]⟩, ⟨51, [0, 29, 0, 32] ++ publicValue 29⟩]⟩

def encryptedExtensions : List Extension := [⟨20, [2]⟩]

def encode (m : Body) : Bytes :=
  Tls.handshakeG.enc ⟨m.msgType, m.enc⟩

@[local simp] theorem codec_encode (w : Codec) (m : Body) : w.encode m = encode m := rfl

def peerMessage (bytes : Bytes) : Decode :=
  if bytes = encode (.serverHello serverHello) then .message (.serverHello serverHello) []
  else if bytes = encode (.encryptedExtensions encryptedExtensions) then
    .message (.encryptedExtensions encryptedExtensions) []
  else if bytes = encode (.certificate certificate) then .message (.certificate certificate) []
  else if bytes = encode (.certificateVerify verify) then .message (.certificateVerify verify) []
  else if bytes = encode (.finished finishedBytes) then .message (.finished finishedBytes) []
  else .malformed

def extension (place : Place) (kind : UInt16) (bytes : Bytes) : Option ExtValue :=
  match place, kind with
  | .ch, 43 => if bytes = [2, 3, 4] then some (.versions [0x0304]) else none
  | .ch, 13 => if bytes = [0, 2, 8, 7] then some (.schemes [0x0807]) else none
  | .ch, 10 => if bytes = [0, 2, 0, 29] then some (.groups [29]) else none
  | .ch, 51 => if bytes = [0, 36, 0, 29, 0, 32] ++ publicValue 29 then
      some (.shares [⟨29, publicValue 29⟩]) else none
  | .ch, 20 => if bytes = [1, 2] then some (.certificateTypes [2]) else none
  | .sh, 43 => if bytes = [3, 4] then some (.version 0x0304) else none
  | .sh, 51 => if bytes = [0, 29, 0, 32] ++ publicValue 29 then some (.share ⟨29, publicValue 29⟩) else none
  | .ee, 20 => if bytes = [2] then some (.certificateType 2) else none
  | _, _ => none

def recordBytes (r : TLSPlaintext) : Bytes :=
  Tls.tlsPlaintextG.enc ⟨r.ctype, r.legacyRecordVersion, r.fragment⟩

def peerRecord (m : Body) : TLSPlaintext :=
  if m = .serverHello serverHello then ⟨22, 0x0303, encode m⟩
  else ⟨23, 0x0303, inner 22 (encode m) 0⟩

def codec : Codec where
  decode := peerMessage
  extension := extension
  recordBytes := recordBytes
  header kind version length := [kind] ++ Tls.u16 version ++ Tls.be 2 length
  label := HkdfLabelEncoding
  retryRandom := Tls.helloRetryRequestRandom

def info : SuiteInfo := ⟨.sha256, 16, 12, 12, 0, 2 ^ 24⟩

def x509Matching : X509Spec.NameMatching where
  comparesLegacy _ := false
  teletexToUnicode _ := none
  otherMatch _ a b := a = b
  otherSymm _ _ _ := Eq.symm
  otherTrans _ _ _ _ := Eq.trans
  otherWithin _ _ := False
  boundedWithin _ _ := False

/-- The example's X.509 policy and trust store. Its handshake authenticates
with a raw public key, so they are never consulted there; the type-0 path is
exercised by `x509_client_certificate_accepted` (TlsCertificateX509). -/
def x509Config : X509Spec.Path.Config where
  recognition := X509Spec.Recognition.full
  nameMatching := x509Matching
  signature _ _ _ _ := False
  revocation := .requireGood fun _ _ _ _ => .unknown
  legacyCA _ := False

def trustStore : X509Spec.Path.TlsCertificate.TrustStore := ⟨[], []⟩

open Classical in
/-- A path validation service that reports the path algorithm's own failure.
It returns a validated path's result when one authenticates the peer. When
none does, it reports `revoked` if some selectable path fails with it (RFC
8446 section 6.2 names certificate_revoked for that case), else the failure
of some selectable path, else `identity` (a selectable path validates but
its target fails the peer's identity or usage), and `pathInput` only when
no path can be selected. It meets `ServiceOk` for any policy and trust
store. -/
noncomputable def x509Service (policy : X509Spec.Path.Config)
    (store : X509Spec.Path.TlsCertificate.TrustStore) (time : X509Spec.DateTime)
    (peer : X509Spec.Path.TlsCertificate.Peer) (entries : List Bytes) :
    Except X509Spec.Path.Failure X509Spec.Path.Result :=
  if found : ∃ result, X509Spec.Path.TlsCertificate.Authenticated policy store time peer entries result
  then .ok found.choose
  else if ∃ anchor path, X509Spec.Path.TlsCertificate.SelectedPath store entries anchor path ∧
      X509Spec.Path.validate policy anchor time path = .error .revoked
  then .error .revoked
  else if failed : ∃ failure anchor path, X509Spec.Path.TlsCertificate.SelectedPath store entries
      anchor path ∧ X509Spec.Path.validate policy anchor time path = .error failure
  then .error failed.choose
  else if ∃ anchor path, X509Spec.Path.TlsCertificate.SelectedPath store entries anchor path
  then .error .identity
  else .error .pathInput

theorem x509Service_ok (policy : X509Spec.Path.Config)
    (store : X509Spec.Path.TlsCertificate.TrustStore) :
    X509Spec.Path.TlsCertificate.ServiceOk policy store (x509Service policy store) where
  sound time peer entries result checked := by
    unfold x509Service at checked
    split at checked
    · rename_i found
      cases checked
      exact found.choose_spec
    · split at checked
      · cases checked
      · split at checked
        · cases checked
        · split at checked <;> cases checked
  complete time peer entries found := by
    unfold x509Service
    rw [dite_eq_left found]
    exact ⟨_, rfl⟩
  failure time peer entries f checked := by
    unfold x509Service at checked
    split at checked
    · cases checked
    · rename_i notFound
      split at checked
      · rename_i revoked
        cases checked
        exact Or.inr (Or.inl revoked)
      · split at checked
        · rename_i failed
          cases checked
          exact Or.inr (Or.inl failed.choose_spec)
        · rename_i noFailure
          split at checked
          · rename_i selectable
            cases checked
            obtain ⟨anchor, path, selected⟩ := selectable
            cases valid : X509Spec.Path.validate policy anchor time path with
            | error e => exact absurd ⟨e, anchor, path, selected, valid⟩ noFailure
            | ok result =>
              refine Or.inr (Or.inr ⟨rfl, anchor, path, result, selected,
                X509Spec.Path.validate_ok_iff.mp valid, fun ⟨ident, allowed⟩ => ?_⟩)
              exact notFound ⟨result, anchor, path, selected,
                X509Spec.Path.validate_ok_iff.mp valid, ident, allowed⟩
          · rename_i none_
            cases checked
            exact Or.inl ⟨rfl, none_⟩

open scoped Classical in
noncomputable def crypto : Crypto where
  suite s := (Tls.suiteHash s).map (fun hash => { info with hash })
  hash h _ := List.replicate h.length 0
  hmac h _ _ := List.replicate h.length 0
  expand _ _ _ length := List.replicate length 0
  privateKey _ seed := seed.take privateKeyLimit
  publicKey group _ := publicValue group
  validPublic group bytes := decide (Tls.ShareValid group bytes)
  agree group _ peer := if group = 29 ∧ Tls.ShareValid group peer then
    some (List.replicate 31 0 ++ [1]) else none
  sign _ _ _ := [1]
  verify _ _ _ signature := signature == [1]
  aeadSeal _ _ _ _ bytes := bytes
  aeadOpen _ _ _ _ bytes := some bytes
  certKey bytes := bytes
  certScheme _ := none
  signerKeyParameters _ := none
  beginsPath _ := true
  ownChainValid _ := true
  keyCompatible cert scheme := decide (∃ key, Tls.EntryKey cert key ∧ Tls.SchemeKey scheme key)
  signingAllowed _ := true
  certificateSyntax kind bytes :=
    if kind = 0 then decide (Tls.DerX509v3 bytes)
    else if kind = 2 then decide (Tls.DerSubjectPublicKeyInfo bytes) else false
  chain _ _ _ _ _ := .acceptable
  issuedBy _ _ := true
  x509 := x509Service x509Config trustStore
  issuerOf _ _ := true
  oidRecognized _ := false
  matchesFilter _ _ := true
  ocsp _ _ _ := true
  fresh _ length := List.replicate length 0

def config : Config where
  side := .client
  suites := [0x1301, 0x1302, 0x1303]
  groups := [23, 29]
  signatureAlgorithms := [0x0804, 0x0403, 0x0807]
  certificateAlgorithms := [0x0401, 0x0804, 0x0403]
  credentials := []
  psks := []
  serverName := []
  alpn := []
  cachedSessionId := none
  allowUnauthenticatedClient := true
  earlySkipLimit := 0
  ticketMaterialLifetime := 1
  ticketAgeTolerance := 0
  requestLimit := 4
  ticketLimit := 4
  outputLimit := 16
  x509 := x509Config
  trustStore := trustStore
  utc _ := ⟨2026, 1, 2, 0, 0, 0, []⟩

theorem codec_extensions : CodecExtensions codec := by
  constructor
  all_goals
    intro place kind bytes value _ decoded
    simp only [codec, extension] at decoded
    split at decoded <;> try contradiction
    all_goals split at decoded <;> try contradiction
    all_goals cases decoded
  all_goals
    first
    | (subst bytes
       dsimp only [ExtValue.Parses, Tls.Grammar.Parses]
       simp [Tls.supportedVersionsCH, Tls.supportedVersionsSH, Tls.namedGroupListG,
         Tls.signatureSchemeListG, Tls.keyShareCH, Tls.keyShareSH, Tls.keyShareEntryG,
         Tls.certificateTypesG, Tls.certificateTypeG, Tls.u16G, Tls.u16Vec, Tls.u8Vec,
         Tls.listVec, Tls.Bound.Holds, Tls.vec, Tls.u16, Tls.u8, Tls.be, publicValue])
    | (subst bytes; rfl)
  all_goals decide +kernel

/-- The example crypto signs every content with `[1]` and accepts `[1]`, so
its credentials sign whenever their schemes are CertificateVerify schemes. -/
theorem credentialsOk_crypto (cfg : Config)
    (schemes : ∀ cred ∈ cfg.credentials, ∀ s ∈ cred.schemes,
      legacySignature s = false ∧ unallocatedSignature s = false) :
    CredentialsOk crypto cfg := fun cred hc s hs =>
  ⟨(schemes cred hc s hs).1, (schemes cred hc s hs).2, fun _ _ _ _ _ => by simp [crypto]⟩

/-- The example entropy source returns zero octets, as many as asked. -/
theorem freshOk_crypto : FreshOk crypto := fun _ _ => by simp [crypto]

/-- The example's private value is the seed, cut to the engine limit. -/
theorem privateKey_crypto (group : UInt16) (seed : Bytes) :
    (crypto.privateKey group seed).length ≤ privateKeyLimit := by
  simp [crypto]

/-- The example's certificate key is the whole entry. -/
theorem certKey_crypto (bytes : Bytes) : (crypto.certKey bytes).length ≤ bytes.length :=
  Nat.le_refl _

theorem supported : Supported codec crypto config := by
  simp only [Supported, config, List.mem_cons, List.not_mem_nil, or_false]
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, ?_,
    by decide, by decide, ?_, ?_, rfl, fun _ _ _ => rfl, ?_, ?_, by decide, ?_, codec_extensions,
    by unfold GreaseFree; decide +kernel, by intro _ h; simp at h, freshOk_crypto⟩
  · intro s _
    rename_i member
    rcases member with rfl | rfl | rfl
    all_goals exact ⟨_, rfl, by decide, by decide, by decide, by decide, by decide, fun _ => by decide⟩
  · intro group member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    all_goals
      refine ⟨?_, ?_, ?_, privateKey_crypto _⟩
      · intro peer valid
        simpa only [crypto, decide_eq_true_eq] using valid
      · intro seed
        dsimp only [crypto]
        simp +decide only [Tls.SentShareValid, Tls.ShareValid]
        simp
        all_goals
          unfold Tls.UncompressedPoint Tls.OnCurve
          decide +kernel
      · intro privateValue peer secret agreement
        simp only [crypto] at agreement
        first
        | contradiction
        | split at agreement
          next h =>
            cases agreement
            exact ⟨h.2, by simp [SharedSecretOk]⟩
          next => contradiction
  · constructor
    · intro bytes
      simp [crypto]
    · constructor
      · intro bytes
        simp [crypto]
      · refine ⟨?_, x509Service_ok x509Config trustStore, fun _ _ _ _ accepted => accepted.elim,
          certKey_crypto, fun _ _ compatible => by simpa [crypto] using compatible⟩
        intro certificate scheme hash pssKeyOid nonAnchor
        contradiction
  · refine ⟨?_, ?_⟩
    · intro bytes m rest decoded
      simp only [codec, peerMessage] at decoded
      split_ifs at decoded with h1 h2 h3 h4 h5
      all_goals
        injection decoded with message empty
        subst message
        subst empty
        constructor
      · simpa only [List.append_nil, codec_encode] using h1
      · simp +decide [Codec.encodable, Tls.Body.syn, Tls.serverHelloG, serverHello,
          Tls.extsG, Tls.listVec, Tls.extensionG, Tls.Bound.Holds,
          Tls.vec, Tls.u16, Tls.u8, Tls.be, publicValue]
      · simpa only [List.append_nil, codec_encode] using h2
      · simp +decide [Codec.encodable, Tls.Body.syn, Tls.encryptedExtensionsG,
          encryptedExtensions, Tls.extsG, Tls.listVec, Tls.extensionG, Tls.Bound.Holds,
          Tls.vec, Tls.u16, Tls.be]
      · simpa only [List.append_nil, codec_encode] using h3
      · simp +decide [Codec.encodable, Tls.Body.syn, Tls.certificateG, certificate,
          Tls.certificateEntryG, Tls.extsG, Tls.listVec, Tls.extensionG, Tls.Bound.Holds,
          Tls.Body.enc, Tls.vec, Tls.u16, Tls.be]
        decide +kernel
      · simpa only [List.append_nil, codec_encode] using h4
      · simp +decide [Codec.encodable, Tls.Body.syn, Tls.certificateVerifyG, verify,
          Tls.Bound.Holds, Tls.vec, Tls.u16, Tls.be]
      · simpa only [List.append_nil, codec_encode] using h5
      · dsimp only [Codec.encodable]; decide +kernel
    · intro frame _
      simp only [codec, peerMessage]
      split_ifs <;> simp
  · intro s found seen
    cases hash : Tls.suiteHash s with
    | none => simp [crypto, hash] at seen
    | some hash =>
      simp only [crypto, hash, Option.map_some, Option.some.injEq] at seen
      subst found
      exact ⟨by change 0 ≤ 255; decide, fun _ _ _ _ => rfl⟩
  · refine ⟨fun _ => rfl, fun _ _ _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro h secret label length
      simp [crypto]
    · intro h bytes
      simp [crypto]
    · intro h key bytes
      simp [crypto]
    · intro s found seen
      cases hash : Tls.suiteHash s with
      | none => simp [crypto, hash] at seen
      | some hash =>
        simp only [crypto, hash, Option.map_some, Option.some.injEq] at seen
        subst found
        change 12 ≤ 12 ∧ 8 ≤ 12 ∧ max 8 12 ≤ 12
        decide
    · intro s found seen
      cases hash : Tls.suiteHash s with
      | none => simp [crypto, hash] at seen
      | some hash =>
        simp only [crypto, hash, Option.map_some, Option.some.injEq] at seen
        subst found
        rfl

theorem framing : CodecFraming codec := supported.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Each example message arrives as one whole frame. -/
theorem whole (m : Body) (decoded : codec.decode (encode m) = .message m []) :
    Frame (encode m) (encode m) [] := by
  have valid := (framing.1 _ m [] decoded).2
  exact ⟨by simp, by simpa using frameLength_encode codec m valid.2 []⟩

def start : State := {}
def shared : State :=
  { start with localShares := [(29, List.replicate 64 0)], randomCounter := 1 }
def afterHello : State :=
  { shared with
    firstHello := some clientHello, hello := some clientHello,
    phase := .answerHello, randomCounter := 3, transcript := encode (.clientHello clientHello) }
def afterServerHello : State :=
  { afterHello with
    serverHello := some serverHello, phase := .encryptedExtensions,
    suite := 0x1301, randomCounter := 4, firstServerMessage := true, localShares := [],
    clientHandshakeSecret := finishedBytes, serverHandshakeSecret := finishedBytes,
    masterSecret := finishedBytes, read := ⟨.handshake, finishedBytes, 0⟩,
    write := ⟨.handshake, finishedBytes, 0⟩,
    transcript := afterHello.transcript ++ encode (.serverHello serverHello) }
def afterExtensions : State :=
  { afterServerHello with
    phase := .serverAuth, peerCertificateType := 2,
    read := ⟨.handshake, finishedBytes, 1⟩, earlySkipEnded := true,
    transcript := afterServerHello.transcript ++ encode (.encryptedExtensions encryptedExtensions) }
def afterCertificate : State :=
  { afterExtensions with
    phase := .serverVerify, peerCertificate := some certificate, peerKey := some spki.der.encode,
    read := ⟨.handshake, finishedBytes, 2⟩,
    transcript := afterExtensions.transcript ++ encode (.certificate certificate) }
def afterVerify : State :=
  { afterCertificate with
    phase := .serverFinished, read := ⟨.handshake, finishedBytes, 3⟩,
    transcript := afterCertificate.transcript ++ encode (.certificateVerify verify) }
def afterFinished : State :=
  { afterVerify with
    phase := .clientStart, serverFinished := true,
    serverHandshakeSecret := [], clientApplicationSecret := finishedBytes,
    serverApplicationSecret := finishedBytes, exporterMaster := finishedBytes,
    read := ⟨.application false, finishedBytes, 0⟩,
    transcript := afterVerify.transcript ++ encode (.finished finishedBytes) }
def connected : State :=
  { afterFinished with
    phase := .connected, clientFinished := true, masterSecret := [],
    clientHandshakeSecret := [], resumptionMaster := finishedBytes,
    write := ⟨.application false, finishedBytes, 0⟩,
    transcript := afterFinished.transcript ++ encode (.finished finishedBytes),
    initialTranscript := afterFinished.transcript ++ encode (.finished finishedBytes) }

def states : Nat → State
  | 0 => start | 1 => shared | 2 => afterHello | 3 => afterServerHello
  | 4 => afterExtensions | 5 => afterCertificate | 6 => afterVerify
  | 7 => afterFinished | _ => connected

def inputs : Nat → Input
  | 0 => .prepareShare 29
  | 1 => .send (.clientHello clientHello)
  | 2 => .record (recordBytes (peerRecord (.serverHello serverHello)))
  | 3 => .record (recordBytes (peerRecord (.encryptedExtensions encryptedExtensions)))
  | 4 => .record (recordBytes (peerRecord (.certificate certificate)))
  | 5 => .record (recordBytes (peerRecord (.certificateVerify verify)))
  | 6 => .record (recordBytes (peerRecord (.finished finishedBytes)))
  | 7 => .send (.finished finishedBytes)
  | _ => .tick 0

def effects : Nat → List Effect
  | 1 => [.wire (recordBytes ⟨22, 0x0301, encode (.clientHello clientHello)⟩)]
  | 7 => [.wire (recordBytes ⟨23, 0x0303, inner 22 (encode (.finished finishedBytes)) 0⟩),
      .parameters 0x1301 none [], .groups []]
  | _ => []

theorem spkiWF : X509Spec.OidValid spki.algorithm.algorithm ∧ spki.der.WF := by
  refine ⟨(by change 1 ≤ 2 ∧ (1 < 2 → 3 < 40); decide), ?_⟩
  change X509Spec.Der.WF (X509Spec.seqDer [spki.algorithm.der,
    X509Spec.bitsDer spki.subjectPublicKey])
  apply X509Spec.Der.WF.cons
  · exact Or.inl (by decide +kernel)
  · intro d member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · apply X509Spec.Der.WF.cons
      · exact Or.inl (by decide +kernel)
      · intro d member
        change d ∈ [X509Spec.oidDer [1, 3, 101, 112]] at member
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        subst d
        apply X509Spec.Der.WF.prim
        · exact Or.inl (by decide +kernel)
        · intro _
          exact ⟨[1, 3, 101, 112], (by change 1 ≤ 2 ∧ (1 < 2 → 3 < 40); decide), rfl⟩
      · simp [X509Spec.ConsOk, X509Spec.tU, X509Spec.universalConstructed]
    · apply X509Spec.Der.WF.prim
      · exact Or.inl (by decide +kernel)
      · intro _
        exact ⟨spki.subjectPublicKey, rfl⟩
  · simp [X509Spec.ConsOk, X509Spec.tU, X509Spec.universalConstructed]

theorem spkiValid : Tls.DerSubjectPublicKeyInfo spki.der.encode :=
  ⟨spki, spkiWF.1, spkiWF.2, rfl⟩

/-- RFC 8446 section 4.2.3 and RFC 8410 section 3: the example key is an
id-Ed25519 key, the key of scheme ed25519 (0x0807). -/
@[simp] theorem spkiSchemeKey :
    ∃ key, Tls.EntryKey spki.der.encode key ∧ Tls.SchemeKey 0x0807 key := by
  refine ⟨spki, Or.inr ⟨spkiWF.1, spkiWF.2, rfl⟩, ?_⟩
  have parameters : Tls.signatureParameters 0x0807 = some .ed25519 := rfl
  simp only [Tls.SchemeKey, parameters]
  rfl

theorem spkiCompatible : crypto.keyCompatible spki.der.encode 0x0807 = true := by
  simp [crypto]

theorem publicValid : Tls.ShareValid 29 (publicValue 29) := by
  simp +decide [Tls.ShareValid, publicValue]

theorem goodNil : Good [] := by
  intro p member
  cases member

theorem goodCons (p : Prop) (a : UInt8) (rest : Checks) :
    Good ((p, a) :: rest) ↔ p ∧ Good rest := by
  constructor
  · intro valid
    exact ⟨valid (p, a) (List.mem_cons_self),
      fun q member => valid q (List.mem_cons_of_mem _ member)⟩
  · rintro ⟨first, valid⟩ q member
    rcases List.mem_cons.mp member with equal | member
    · cases equal
      exact first
    · exact valid q member

theorem placeVersions (vs : List UInt16) : payloadPlace 43 (.versions vs) = .ch := rfl
theorem placeGroups (gs : List UInt16) : payloadPlace 10 (.groups gs) = .ch := rfl
theorem placeSchemes (ss : List UInt16) : payloadPlace 13 (.schemes ss) = .ch := rfl
theorem placeShares (ks : List KeyShareEntry) : payloadPlace 51 (.shares ks) = .ch := rfl
theorem placeCertificateTypes (ts : Bytes) : payloadPlace 20 (.certificateTypes ts) = .ch := rfl
theorem placeVersion (v : UInt16) : payloadPlace 43 (.version v) = .sh := rfl
theorem placeShare (entry : KeyShareEntry) : payloadPlace 51 (.share entry) = .sh := rfl
theorem placeCertificateType (t : UInt8) : payloadPlace 20 (.certificateType t) = .ee := rfl

attribute [local simp] config states inputs effects start shared afterHello
  afterServerHello afterExtensions afterCertificate afterVerify afterFinished
  connected readTraffic writeTraffic
attribute [local simp]
  recordTraffic trafficSuite helloOf serverOf earlyPsk selectedIdentity
  selectedIndex selectedShare selectedPsk agreement extract derive expandLabel
attribute [local simp]
  zeros finished finishedBase authenticationTranscript authenticationCertificate
  certificateType certificateExtensions certificateFailure requestFor
  authenticationKey certificateKey peerKeyOf
attribute [local simp]
  publicValid spkiValid codec crypto info clientHello serverHello
  encryptedExtensions certificate verify finishedBytes
  Tls.ClientHello.exts Tls.ServerHello.exts Side.peer
attribute [local simp]
  findExt Has ExtIs extension sigs certSigs offered grouped modes
attribute [local simp] Tls.HashAlg.length Tls.suiteHash
attribute [local simp] placeVersions placeGroups placeSchemes placeShares
  placeCertificateTypes placeVersion placeShare placeCertificateType
attribute [local simp] goodNil goodCons
attribute [local simp] handshakeChecks
attribute [local simp] messageChecks quicChecks Tls.QuicExt
attribute [local simp] helloChecks
attribute [local simp] commonHelloChecks
attribute [local simp] ServerChecks
attribute [local simp] eeChecks
attribute [local simp] certificateChecks
attribute [local simp] cvChecks
attribute [local simp] extChecks extTypes placements interpreted
attribute [local simp]
  Responses nextPhase SenderChecks SentHello legacySignature unallocatedSignature
  sha1 recordChecks contentChecks boundaryMessage compatibilityEffects messageEffects nameOf

theorem receiveChecks :
    Good (handshakeChecks codec crypto config afterHello .server (.serverHello serverHello)) ∧
    Good (handshakeChecks codec crypto config afterServerHello .server
      (.encryptedExtensions encryptedExtensions)) ∧
    Good (handshakeChecks codec crypto config afterExtensions .server (.certificate certificate)) ∧
    Good (handshakeChecks codec crypto config afterCertificate .server (.certificateVerify verify)) ∧
    Good (handshakeChecks codec crypto config afterVerify .server (.finished finishedBytes)) := by
  dsimp
  simp +decide

/-- The example ClientHello's five extension bodies are valid ClientHello
bodies (RFC 8446 section 4.2). -/
theorem clientHello_bodies :
    ∀ e ∈ clientHello.exts, Tls.ExtBodyValid .ch e.etype e.data := by
  intro e he
  simp only [clientHello, Tls.ClientHello.exts, Option.getD_some, List.mem_cons,
    List.not_mem_nil, or_false] at he
  have u16v : ∀ (r : Tls.Bound) (xs : List UInt16) (d : Tls.Bytes), Tls.vec r (xs.flatMap Tls.u16) = d →
      r.Holds (xs.flatMap Tls.u16) → (Tls.u16Vec r).Valid d :=
    fun r xs d enc holds => ⟨xs, holds, enc⟩
  rcases he with rfl | rfl | rfl | rfl | rfl
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨rfl, rfl, u16v _ [0x0304] _ ?_ ?_⟩))))))))))))))))))))))
    · simp [Tls.u16, Tls.be, Tls.vec, Tls.lenWidth]; decide
    · simp [Tls.u16, Tls.be, Tls.Bound.Holds]
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨rfl, Or.inl rfl, u16v _ [0x0807] _ ?_ ?_⟩)))))))
    · simp [Tls.u16, Tls.be, Tls.vec, Tls.lenWidth]; decide
    · simp [Tls.u16, Tls.be, Tls.Bound.Holds]
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨rfl, Or.inl rfl, u16v _ [29] _ ?_ ?_⟩))))))
    · simp [Tls.u16, Tls.be, Tls.vec, Tls.lenWidth]; decide
    · simp [Tls.u16, Tls.be, Tls.Bound.Holds]
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, [⟨29, publicValue 29⟩], ⟨?_, ?_⟩, ?_⟩)))))))))))))
    · intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      simp [Tls.keyShareEntryG, Tls.Bound.Holds, publicValue]
    · simp [Tls.keyShareEntryG, Tls.Bound.Holds, publicValue, Tls.u16, Tls.be, Tls.vec, Tls.lenWidth]
    · simp [Tls.keyShareCH, Tls.listVec, Tls.keyShareEntryG, publicValue, Tls.u16, Tls.be, Tls.vec,
        Tls.lenWidth]
      decide
  · exact Or.inl ⟨Or.inr rfl, Or.inl ⟨rfl, [2], by simp [Tls.certificateTypesG, Tls.u8Vec, Tls.Bound.Holds],
      by simp [Tls.certificateTypesG, Tls.u8Vec, Tls.vec, Tls.lenWidth, Tls.be]⟩⟩

theorem sendChecks :
    Good (handshakeChecks codec crypto config shared .client (.clientHello clientHello)) ∧
    SenderChecks codec crypto config shared.nowMs shared .client (.clientHello clientHello) ∧
    Good (handshakeChecks codec crypto config afterFinished .client (.finished finishedBytes)) := by
  dsimp
  simp
  have body : ∀ e ∈ clientHello.exts, Tls.ExtBodyValid .ch e.etype e.data := clientHello_bodies
  simp only [clientHello, Tls.ClientHello.exts, Option.getD_some, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq] at body
  refine ⟨?_, body⟩
  intro i j a b _ atA _ sha
  cases i with
  | zero =>
    have equal := Option.some.inj atA
    subst a
    simp +decide at sha
  | succ i => simp at atA

theorem helloStep : Step codec crypto config shared (inputs 1) afterHello (effects 1) := by
  have chunk : SendChunks codec crypto config shared (encode (.clientHello clientHello))
      shared [.wire (recordBytes ⟨22, 0x0301, encode (.clientHello clientHello)⟩)] := by
    simpa only [List.append_nil] using
      SendChunks.more shared shared shared (encode (.clientHello clientHello)) []
        (recordBytes ⟨22, 0x0301, encode (.clientHello clientHello)⟩) []
        (by decide +kernel)
        (SendRecord.plain shared 22 (encode (.clientHello clientHello)) 0x0301
          (by simp) (by decide) (by decide +kernel) (by simp)
          (by simp [SendContentOk, encode, Tls.handshakeG, Tls.u8, Tls.be]))
        (SendChunks.done shared)
  have step := Step.send shared shared (.clientHello clientHello) .answerHello
    [.wire (recordBytes ⟨22, 0x0301, encode (.clientHello clientHello)⟩)]
    (by rfl) (by rfl) (by rfl) (by simp) sendChecks.1 sendChecks.2.1
    (by
      dsimp only [Codec.encodable, Tls.Body.syn, Tls.clientHelloG, Tls.extsG,
        Tls.listVec, Tls.extensionG, Tls.Bound.Holds]
      simp +decide) chunk chunk.one_record rfl _ _ (Emit.all _ _)
  simpa [commitMessage, applyMessage, append, installEarly] using step

theorem finishedStep :
    Step codec crypto config afterFinished (inputs 7) connected (effects 7) := by
  let bumped := bumpWrite config afterFinished 22
  let wire := recordBytes ⟨23, 0x0303, inner 22 (encode (.finished finishedBytes)) 0⟩
  have record : SendRecord codec crypto config afterFinished 22
      (encode (.finished finishedBytes)) bumped wire := by
    apply SendRecord.encrypted (padding := 0) (info := info)
    all_goals simp +decide [SendContentOk]
  have chunk : SendChunks codec crypto config afterFinished (encode (.finished finishedBytes))
      bumped [.wire wire] := by
    simpa only [List.append_nil] using
      SendChunks.more afterFinished bumped bumped (encode (.finished finishedBytes)) [] wire []
        (by decide +kernel) record (SendChunks.done bumped)
  have step := Step.send afterFinished bumped (.finished finishedBytes) .connected [.wire wire]
    (by rfl) (by rfl) (by rfl) (by simp) sendChecks.2.2 (by trivial)
    (by change True ∧ finishedBytes.length < 2 ^ 24; decide) chunk chunk.one_record rfl _ _ (Emit.all _ _)
  convert step using 1 <;>
    simp [bumped, wire, commitMessage, applyMessage, append, setTraffic, bumpWrite, bump, List.append_assoc]

/-- A successful record receive, including decoding, reassembly, record-key
selection and handshake validation. This lemma only factors constructor use;
the named run below supplies every premise with its concrete states. -/
theorem receiveStep (c : State) (m : Body) (phase : Phase)
    (ready : c.failed = false ∧ c.readClosed = false ∧ c.readCanceled = false ∧
      c.incomingFragment = [] ∧ (readTraffic config c).epoch = .handshake ∧
      c.suite = 0x1301 ∧ (readTraffic config c).sequence < 2 ^ 64)
    (reads : ReadsRecords config c)
    (framed : decodeRecord (recordBytes (peerRecord m)) = .ok (peerRecord m) ∧
      codec.decode (encode m) = .message m [] ∧ (peerRecord m).ctype = 23 ∧
      (peerRecord m).fragment = inner 22 (encode m) 0 ∧
      (inner 22 (encode m) 0).length ≤ 16385 ∧ encode m ≠ [])
    (recordGood : Good (recordChecks config c (peerRecord m)))
    (order : nextPhase codec (bumpRead config { c with earlySkipEnded := true }) .server m = some phase)
    (checked : Good (handshakeChecks codec crypto config
      (bumpRead config { c with earlySkipEnded := true }) .server m)) :
    Step codec crypto config c (.record (recordBytes (peerRecord m)))
      { commitMessage codec crypto config
          (bumpRead config { c with earlySkipEnded := true }) .server m phase with incomingFragment := [] }
      (messageEffects codec crypto config
        (bumpRead config { c with earlySkipEnded := true }) .server m) := by
  apply Step.receive _ _ _ (peerRecord m) _ ready.1 ready.2.1 reads framed.1
  apply ReceiveRecord.encrypted (info := info) (clear := inner 22 (encode m) 0)
    (content := encode m) (kind := 22)
  · exact recordGood
  · exact framed.2.2.1
  · simp only [crypto, ready.2.2.2.2.2.1]
    rfl
  · simp only [ready.2.2.2.2.1, ne_eq, reduceCtorEq, not_false_eq_true]
  · exact ready.2.2.2.2.2.2
  · simp only [crypto, framed.2.2.2.1]
  · exact framed.2.2.2.2.1
  · simp [inner, splitInner]
  · apply Deliver.handshake
    · simpa [bumpRead] using ready.2.2.1
    · simp [contentChecks, framed.2.2.2.2.2, bumpRead, ready.2.2.2.1]
    · rw [show (bumpRead config { c with earlySkipEnded := true }).incomingFragment ++ encode m =
          encode m by simp [bumpRead, ready.2.2.2.1]]
      convert Consume.message _ _ _ (encode m) (encode m) [] m _ [] 0 (whole m framed.2.1) framed.2.1
        (ReceiveHandshake.accept _ m [] phase order checked (by simp)) (Consume.empty _) using 1 <;>
          simp only [List.append_nil, config, Side.peer]

theorem serverHelloStep :
    Step codec crypto config afterHello (inputs 2) afterServerHello [] := by
  have accept := ReceiveHandshake.accept (w := codec) (k := crypto) (cfg := config)
    afterHello (.serverHello serverHello) [] .encryptedExtensions
    (by simp +decide) receiveChecks.1 (by simp)
  have decoded : codec.decode (encode (.serverHello serverHello)) = .message (.serverHello serverHello) [] := by
    decide +kernel
  have consume := Consume.message afterHello _ _ (encode (.serverHello serverHello))
    (encode (.serverHello serverHello)) [] (.serverHello serverHello) [] [] 0
    (whole _ decoded) decoded accept (Consume.empty _)
  have deliver := Deliver.handshake (w := codec) (k := crypto) (cfg := config)
    afterHello _ (encode (.serverHello serverHello)) [] _ (by rfl) (by simp +decide) consume
  have record := ReceiveRecord.plain (w := codec) (k := crypto) (cfg := config)
    afterHello _ (peerRecord (.serverHello serverHello)) []
    (by decide +kernel) (by simp +decide) (by rfl)
    (by simpa [peerRecord] using deliver)
  have step := Step.receive afterHello _
    (recordBytes (peerRecord (.serverHello serverHello))) (peerRecord (.serverHello serverHello)) []
    (by rfl) (by rfl) (by simp +decide [ReadsRecords, OwesFlight]) (by decide +kernel) record
  simpa +decide [commitMessage, applyMessage, installHandshake, append] using step

theorem encryptedSteps : ∀ n ∈ [3, 4, 5, 6],
    Step codec crypto config (states n) (inputs n) (states (n + 1)) (effects n) := by
  intro n member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · have step := receiveStep afterServerHello (.encryptedExtensions encryptedExtensions) .serverAuth
      (by simp) (by simp +decide [ReadsRecords, OwesFlight]) (by decide +kernel) (by simp +decide)
      (by simp [bumpRead, bump]) (by simp [bumpRead, bump])
    simpa [commitMessage, applyMessage, append, bumpRead, bump] using step
  · have step := receiveStep afterExtensions (.certificate certificate) .serverVerify
      (by simp) (by simp +decide [ReadsRecords, OwesFlight]) (by decide +kernel) (by
        simp +decide [peerRecord]
        decide +kernel)
      (by simp [bumpRead, bump]) (by simp [bumpRead, bump])
    simpa [commitMessage, applyMessage, append, bumpRead, bump] using step
  · have step := receiveStep afterCertificate (.certificateVerify verify) .serverFinished
      (by simp) (by simp +decide [ReadsRecords, OwesFlight]) (by decide +kernel) (by simp +decide)
      (by simp [bumpRead, bump]) (by simp [bumpRead, bump])
    simpa [commitMessage, applyMessage, append, bumpRead, bump] using step
  · have step := receiveStep afterVerify (.finished finishedBytes) .clientStart
      (by simp) (by simp +decide [ReadsRecords, OwesFlight]) (by decide +kernel) (by simp +decide)
      (by simp [bumpRead, bump]) (by simp [bumpRead, bump])
    convert step using 1 <;>
      simp [commitMessage, applyMessage, installApplication, setTraffic, append, bumpRead, bump, List.append_assoc]

/-- RFC 8446 section 2, Figure 1: a complete client endpoint run, with
one input per handshake message and idle clock inputs after connection. -/
def acceptedRun : Run codec crypto config where
  states := states
  inputs := inputs
  effects := effects
  supported := supported
  initial := rfl
  step n := by
    match n with
    | 0 => exact Step.share start 29 rfl (Or.inl rfl) (by decide)
    | 1 => exact helloStep
    | 2 => exact serverHelloStep
    | 3 => exact encryptedSteps 3 (by decide)
    | 4 => exact encryptedSteps 4 (by decide)
    | 5 => exact encryptedSteps 5 (by decide)
    | 6 => exact encryptedSteps 6 (by decide)
    | 7 => exact finishedStep
    | n + 8 => simpa using Step.tick (w := codec) (k := crypto) (cfg := config) connected 0 (by decide)

#print axioms acceptedRun

/-- The full handshake reaches connection; each local turn makes progress,
and no cancellation or outstanding client-auth request is left unanswered. -/
example : Obligation codec crypto config acceptedRun ∧
    (acceptedRun.states 8).phase = .connected ∧
    (acceptedRun.states 8).clientFinished = true ∧
    (acceptedRun.states 8).serverFinished = true := by
  refine ⟨?_, rfl, rfl, rfl⟩
  constructor
  · intro n _ _ _ phase
    by_cases h : n < 8
    · refine ⟨8, h, Or.inr (Or.inr ?_)⟩
      exact Ne.symm phase
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
      simp [acceptedRun, Nat.add_comm] at phase
  · constructor
    · intro n canceled
      match n with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 => simp [acceptedRun] at canceled
    · constructor
      · intro n req _ member
        match n with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 => simp [acceptedRun] at member
      · intro n response _ active
        match n with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 => simp [acceptedRun] at active

/-- RFC 8446 section 4.4.1: this bad run tries to send client Finished
where the server Certificate and CertificateVerify must still precede it. -/
def badRun : (Nat → State) × (Nat → Input) :=
  (states, fun n => if n = 4 then .send (.finished finishedBytes) else inputs n)

example : ¬ ∃ r : Run codec crypto config, r.states = badRun.1 ∧ r.inputs = badRun.2 := by
  have impossible : ∀ d effects, ¬ Step codec crypto config afterExtensions
      (.send (.finished finishedBytes)) d effects := by
    intro d effects step
    cases step with
    | send _ _ _ _ _ _ _ _ order => simp at order
  rintro ⟨r, stateEq, inputEq⟩
  have step := r.step 4
  rw [stateEq, inputEq] at step
  change Step codec crypto config afterExtensions (.send (.finished finishedBytes))
    afterCertificate (r.effects 4) at step
  exact impossible _ _ step

/-- Section 4.4.1: the actual accepted run retains exactly the ordered
handshake encodings, including their headers and excluding record headers. -/
example : (acceptedRun.states 8).transcript =
    [.clientHello clientHello, .serverHello serverHello,
     .encryptedExtensions encryptedExtensions, .certificate certificate,
     .certificateVerify verify, .finished finishedBytes,
     .finished finishedBytes].flatMap codec.encode := by
  simp [acceptedRun, List.append_assoc]

end
end HandshakeExample

end TlsEngine
