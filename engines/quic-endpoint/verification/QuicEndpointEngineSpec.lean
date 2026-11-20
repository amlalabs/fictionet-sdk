import Std
import QuicProtoSpec
import CryptoSpec.AesModes

open Classical

namespace QuicEndpointSpec

/-!
# QUIC endpoint

## MUST and MUST NOT coverage

Names are in `QuicEndpointSpec`. `ConnectionPort` states handoffs to the
connection and protocol layers. `Crypto` states external source contracts;
it is not a proof of the security of its cryptographic primitives.

| RFC section | Mandatory obligation | Definition |
| --- | --- | --- |
| 9000 5.1 | Issued IDs observer-uncorrelated and never repeated | Never repeated: every nonzero issued ID is the source's output `Crypto.connectionId` at the counter `s.next` or at a Retry's reserved `RetryState.index` (`Fresh`, `Operation.retry`, `Operation.issueId`, `Operation.preferred`), the source is one-to-one below `Crypto.idSpace` (`idsDistinct`), and the counter never moves back: `fresh_never_repeats` (QuicEndpointIssue.lean), which discharges the connection's `BoundaryContract.issueFresh`. Uncorrelated: assumed external contract on the source `Crypto.connectionId`, not stated in Lean |
| 9000 5.1 | Zero-length IDs do not share a local tuple among concurrent connections | `Fresh`, `ConfigValid` |
| 9000 5.1.1 | Newly issued ID sequence increases by one; route every active issued ID; respect peer active limit | `Operation.issueId`, `Binding.localNext`, `owns`, `activeIds` |
| 9000 5.1.1 | Excess peer active IDs closes with CONNECTION_ID_LIMIT_ERROR | `PeerError`, `Operation.badPeerId` |
| 9000 5.1.2 | Stop sending below cutoff immediately; queue retirement before adding replacement; never forget unretired IDs | `pendingRetirePriorTo`, `SendAllowed`, `PeerUpdate`, `Retirements`, `PeerRetired`, `Operation.peerId`, `Operation.retirePeerId`, `Operation.retirementAck` |
| 9000 5.2 | Provisional failures roll back or close | `Operation.failedAdmission`, `Operation.failedReset`, `ConnectionPort` |
| 9000 5.2.1; 9369 4.1 | Drop wrong versions except retained original-version Initial and zero-RTT | `VersionAccept`, `acceptable` |
| 9000 5.2.2 | Drop small unsupported-version packets and other unmatched traffic | `InitialRequest`, `Operation.retainNegotiation`, `Enabled`, `Step.ignore` |
| 9000 17.2; 9369 3 | Drop a long-header Initial with a connection ID over 20 bytes before admission | `InitialRequest`, `oversized_not_request`, `Step.ignore` |
| 9000 5.2.3, 21.11 | Avoid reset oracle across all instances sharing static reset key | `ConnectionPort.resetOwner`, `Fresh`, `Operation.retainReset`, `Operation.resetOutput` |
| 9000 6.1; 9368 2.1 | Clients never send VN; servers ignore VN; never respond to VN with VN | `Operation.retainNegotiation`, `NegotiationResponse`, `Step.ignore` |
| 9000 6.2; 9368 4 | Ignore VN after processed traffic or acted-on VN, or containing original version; otherwise select fresh attempt or abandon | `CanNegotiate`, `NegotiationValid`, `Operation.negotiateClient`, `Operation.abandon` |
| 9000 7.2 | Initial client destination ID unpredictable and at least eight bytes; update only on first valid Initial or Retry | Eight to twenty bytes, an output `Crypto.destinationId s.next` of the source, updated only on first valid Initial or Retry: `Operation.open`, `Operation.negotiateClient`, `Operation.processed`, `Operation.retryClient`. Unpredictable: assumed external contract on the source `Crypto.destinationId`, not stated in Lean |
| 9000 7.2 | Reject changed source ID after first processed Initial | `acceptable`, `ResultOrder`, `Operation.processed` |
| 9000 7.3 | Match authenticated initial, original and Retry IDs; missing or inconsistent fields are transport parameter errors | `sentIds`, `IdError`, `IdsValid`, `Operation.badParameters` |
| 9000 8, 8.1 | Limit each unvalidated address to three times received bytes; count all attributable datagrams, even discarded packets | `account`, `Binding.note`, `beforeInput`, `CanSend`, `SendAllowed`, `Operation.network` |
| 9000 8.1.1 | Tokens integrity protected; Retry tokens authenticate original destination ID | Retry tokens carry and are checked against the original destination ID: `retryState`, `tokenValid`; issued tokens decode to their claims: `Crypto.issuedClaims`. Integrity protected: assumed external contract on the source `Crypto.tokenClaims`, not stated in Lean |
| 9000 8.1.1 | Distinguish Retry tokens from NEW_TOKEN tokens | `TokenKind`, `Crypto.tokenKind`, `Crypto.tokenKindCorrect` |
| 9000 8.1.2 | Invalid Retry token refuses with INVALID_TOKEN; one Retry response per datagram | `Operation.invalidRetry`, `Operation.retry`, `Operation.retryPull`, `RefusalResponse` |
| 9000 8.1.3; 9001 9.2 | Client stores tokens as opaque values, uses at most once and never reuses Retry tokens in new connections | `CachedToken`, `Operation.open`, `Operation.retryClient`, `Operation.receiveToken`, `Operation.discardUsedToken` |
| 9000 8.1.3 | Token applies to target server and appears in every Initial until Retry replaces it | `Operation.open`, `SendAllowed`, `Operation.retryClient` |
| 9000 8.1.3 | NEW_TOKEN values unlinked to issuance connection and unique except retransmissions | Unique: `Crypto.tokenUnique`, `Operation.issueToken`. Unlinked: assumed external contract on the source `Crypto.issueToken`, not stated in Lean |
| 9000 8.1.3 | NEW_TOKEN is nonempty and server-only; distinct token issuance and address validation | `Operation.issueToken`, `Operation.receiveToken`, `tokenValidates` |
| 9000 8.1.4 | Validate token integrity, freshness, version and single use; Retry binds client tuple | `tokenValid`, `tokenValidates`, `Operation.admit` |
| 9000 8.1.4 | Unguessable tokens; verify client IP or retain amplification bound; prevent or bound replay | `tokenValidates`, `CanSend`, `tokenValid`, `State.usedTokens`, `Config.replayCapacity`. Unguessable: assumed external contract on the source `Crypto.issueToken`, not stated in Lean; its random part is stated by entropy spec `tokenNonce` (core/verification/entropy-spec/EntropySpec.lean) |
| 9000 9, 9.1 | No client deliberate migration before confirmation; connection supplies actual validated paths | `Operation.path`, `ConnectionPort.pathValidated` |
| 9000 9.5 | Fresh IDs for deliberate path changes; reuse only for authenticated NAT rebinding | `Operation.path`, `Operation.rebind`, `Binding.usedPeerPaths`, `Binding.authenticatedPaths` |
| 9000 9.6.2 | Preferred address ID nonempty and unique; authenticated preferred paths remain connection-bound | `Operation.preferred`, `Operation.path`, `ConnectionPort.preferredPaths` |
| 9000 9.7 | Apply an IPv6 flow label unless the local API cannot set one (SHOULD, required); flow labels minimize linkability with previously used labels | On IPv6 paths with `Config.canSetFlowLabel`, every datagram carries `Crypto.flowLabel` of the path and Destination Connection ID, a nonzero label (RFC 6437 2: zero marks an unlabeled packet; `Crypto.flowLabelNonzero`), and any label applied is that one: `UdpSendOk`, `Ipv6Path` (premise of `Operation.network`, `Operation.networkControl`, `Operation.resetOutput`). Minimal linkability: assumed external contract on the source `Crypto.flowLabel`, not stated in Lean |
| 9000 10.2.1 | Closing retains routing and output obligation; keyless or unvalidated output remains amplification limited | `closingWith`, `CanSend`, `Operation.closingPacket`, `Operation.network` |
| 9000 10.2.2 | Draining emits no packets and does not resurrect ordinary traffic | `drained`, `Operation.peerClose`, `Operation.network`, `NoticeValid` |
| 9000 10.2.3 | Type 0x1d close only in 0-RTT and 1-RTT; in Initial or Handshake replaced by a type 0x1c close (APPLICATION_ERROR, or a section 11 generic error) with an empty reason | `ContainsCloseReason` |
| 9001 8.1, 8.2 | missing_extension and no_application_protocol closes keep their codes; no generic substitute | `ContainsClose`, `mandatory_close_exact` |
| 9000 10.3, 11 | Never reset an associated connection; stateful fatal errors request close | `unrouted`, `Operation.retainReset`, `Operation.resetOutput`, `closing`, `RefusalResponse` |
| 9000 10.3 | Reset short header and below three times trigger | `Operation.resetPull`, `Operation.resetOutput`, `Crypto.resetPrefix`, `resetBytes` |
| 9000 10.3.1 | Check reset when unmatched or first packet fails; match either header form and drain | `resetHit`, `resetAll`, `Operation.failedReset`, `Operation.reset` |
| 9000 10.3.1 | Only used unretired IDs; constant-information token comparison | Only used unretired IDs, compared through `Crypto.equalToken` (`Crypto.equalCorrect`): `resetHit`. Comparison without leaking the token's value: `Crypto.equalTokenCost`, `Crypto.equalBlind` (a contract on the comparison the implementation supplies) |
| 9000 10.3.2 | Unguessable tokens, state-free fixed CID length, persistent unique CID/key ownership and no duplicate token across IDs | `Crypto.resetToken`, `Crypto.tokensDistinct`, `Fresh`, `fresh_never_repeats`, `ConfigValid`, `initialState`. Unguessable: assumed external contract on the source `Crypto.resetToken`, not stated in Lean; stated by entropy spec `resetToken` (core/verification/entropy-spec/EntropySpec.lean) for the draw |
| 9000 10.3.3 | Reset shrinks unless retained budget prevents loops | `Operation.resetPull`, `Operation.resetOutput` |
| 9000 12.2 | Process all coalesced packets separately after failures; outgoing packets share destination ID | `Datagram.routedPackets`, `ResultOrder`, `Operation.receive`, `Operation.processed`, `ConnectionPort`, `SendAllowed` |
| 9000 14 | Datagrams never fragmented at the IP layer; IPv4 DF set where possible | `UdpSend`, `UdpSendOk`, `DontFragmentPossible`, `Operation.network`, `Operation.networkControl`, `Operation.resetOutput` |
| 9000 14.1 | Client Initial and ack-eliciting server Initial datagrams at least twelve hundred bytes; discard undersized server Initial | `AckInitial`, `SendAllowed`, `InitialRequest`, `acceptable` |
| 9000 17.2.1 | VN zero version, both IDs echoed, unused bits ignored, at most one response | `Packet.versionNegotiation`, `NegotiationResponse`, `NegotiationValid`, `Operation.negotiate` |
| 9000 17.2.2 | Server Initial token empty; use actual saved client token | `SendAllowed` |
| 9000 17.2.5 | Retry original version and echoed client source ID; ignore unused bits; discard empty token, bad tag or unchanged original destination ID | `RetryValid`, `Operation.retryClient`, `Operation.retryPull`; the valid tag: `Crypto.retryTagAead`, `retryTag_valid` |
| 9000 17.2.5.2, 17.2.5.3 | First Retry only, before processed server traffic; preserve source ID, ClientHello and packet numbers | `CanRetry`, `Operation.retryClient`, `ConnectionPort`, `RestartCause.retry` |
| 9000 18.2 | Active CID limit at least two; client omits server-only parameters; server sends matching ID and reset values | `LocalView`, `sentIds`, `IdError`, `Operation.parameters`, `Operation.badParameters` |
| 9000 19.15 | Retire Prior To no larger than sequence; reject zero-ID mode; exact duplicates are harmless; stale cutoffs ignored; low-sequence IDs retired | `PeerError`, `PeerUpdate`, `Retirements`, `Operation.duplicatePeerId`, `Operation.peerId` |
| 9000 19.16 | Reject unsent retirement and zero-ID mode; emitted retirement cannot name packet destination ID | `Operation.badRetire`, `Operation.retireId`, `ConnectionPort` |
| 9001 5.8 | Retry integrity uses original destination ID and version-specific tag calculation | `Crypto.retryTagAead` (AES-128-GCM `retryAead`, protocol `QuicSpec.retryKey`, `QuicSpec.retryNonce`, `QuicSpec.retryPseudoPacket`, `QuicSpec.retryWithoutTag`), `retryTag_valid` (agrees with protocol `QuicSpec.RetryTagValid`), `RetryValid`, `Operation.retryPull` |
| 9368 2.2, 2.3 | Explicit compatibility and supported offered version only | `Selection`, `Operation.compatibleVersion` |
| 9368 3, 4 | Authenticated chosen and available lists; parse failure, zero versions and missing client chosen version cause parameter error | `SentVersionInfo`, `VersionInfoError`, `VersionInfoValid`, `Operation.badParameters` |
| 9368 4, 8 | Validate chosen version and downgrade selection after VN; forbid missing information after negotiated restart except specified legacy fallback | `effectiveVersionInfo`, `VersionInfoError`, `Operation.parameters`, `Operation.badParameters` |
| 9368 6 | Incompatible restart starts fresh application negotiation | `ConnectionPort`, `RestartCause.versionNegotiation`, `Operation.negotiateClient` |
| 9369 4 | Version-two endpoints send, process and validate version information | `SentVersionInfo`, `VersionInfoValid`, `LocalView` |
| 9369 4.1 | Retry and token-bearing Initial keep original version; negotiated server CRYPTO waits for parameters | `RetryValid`, `Operation.retryClient`, `SendAllowed`, `Operation.compatibleVersion` |
| 9369 4.1 | Retain original Initial keys until negotiated Handshake success; Handshake and one-RTT use negotiated version, zero-RTT stays original | `VersionAccept`, `Operation.processed`, `SendAllowed`, `ConnectionPort` |
| 9369 5 | No token or ticket crosses versions; server validates the originating version of tokens and tickets | `Operation.open`, `tokenValid`, `Operation.issueToken`; connection `QuicSpec.TicketExecution` for tickets |

RFC 9000 sections 5 to 10, 12.2, 14.1, 17.2 and 18.2; RFC 9001
sections 4 and 5.8; RFC 9368 sections 2 to 4 and 8; RFC 9369 sections 3 to 5.

INTERFACE

This is the endpoint at a UDP socket, with client and server connections.
UDP supplies reassembled datagrams, including both addresses and the complete
payload. The packet codec supplies the invariant header and every parseable
coalesced packet in order. Its header protection and packet protection results
are owned by the connection. Codec requirements, lengths, fixed and reserved
bits, Retry encoding and integrity input are in the protocol specification.

The Packet constructors below have the names, order and shapes of
QuicSpec.Packet in protocols/quic/verification/spec/QuicProtoSpec.lean. Version and
Bytes have the same meanings. Header.unsupported is the RFC 8999 invariant
prefix of a version the codec cannot interpret. Header.invalid retains a
datagram whose first header cannot be decoded; it still needs reset checking.
No encoding, bit extraction or frame parsing is performed here.

The connection consumes receive notifications individually for every supplied
packet, even after another packet fails decryption. The endpoint follows the
RFC 9000 section 12.2 SHOULD to ignore subsequent packets with a different
Destination Connection ID. A receipt identifies one outstanding delivery:
results cannot name historical deliveries. A successful result means packet
protection, duplicate detection and frame processing succeeded under the
protocol specification and RFC 9001. A failure after provisional processing
must either fully roll back connection state or request a connection error.
Server admission and its selected peer Source Connection ID remain provisional;
a failed Initial is closed before the endpoint can complete its handshake.

The connection owns TLS, frames, stream state, packet numbers, recovery and
congestion control. It reports authenticated peer parameters before handshake
completion, authenticated NEW_CONNECTION_ID and RETIRE_CONNECTION_ID frames,
and successful path validation. The endpoint maintains the resulting peer ID inventory and queues required
retirements; the connection transmits these frames and handles their recovery.
Path installation selects only peer-issued, not-retired IDs. Deliberate path
changes use fresh IDs; authenticated NAT rebinding has the section 9.5 exception. The endpoint enforces the resulting
path and cumulative per-address amplification budget on every transmission.
Already authenticated CID callbacks can finish during closing: their cutoff
still applies, and an existing path can select its replacement ID for the
close packet. No newly received frames need processing in closing.

The connection builds protected Initial CONNECTION_CLOSE datagrams for refused
connections and invalid Retry tokens, and closing responses. A retained
request stays until a response is supplied. They are logical output queues;
UDP output and connection notifications require the consumer to pull them.
`Config.capacity` limits admission, optional buffering and retained refusals
together (`room`): an Initial that arrives with that storage full is dropped,
as RFC 9000 5.2.2 has a server do with packets it cannot act on.

Connections, Retry
reservations, refusals, reset requests, negotiation requests and buffered
0-RTT share `capacity`. Notices and each connection's waiting frames have
no enforced bound yet. A connection stores at most
`localIdLimit` issued IDs, the two peer IDs its advertised
active_connection_id_limit allows, four pending retirements, and
`pathMemory` authenticated paths. Client tokens have `tokenCapacity` and
accepted server tokens `replayCapacity`.
It also preserves the ClientHello and all packet number spaces across Retry,
changes Initial keys for Retry, implements packet-number and key limits, and
implements the PTO obligations of RFC 9002. A restart notification carries its
cause so Retry preserves these values while version negotiation starts a new
attempt. Application close requests retain their application code; idle expiry
is a separate silent cleanup event.

Inputs are UDP datagrams, application admission/open/close decisions, clock
ticks in milliseconds, and the connection's authenticated processing, parameter,
path, recovery and frame notifications. Outputs wait in queues: noticePull
delivers application and connection notices, networkPull emits a UDP datagram,
and resetOutputPull emits a reset for the protocol codec to format. A run starts
at initialState with ConfigValid configuration and the preserved key-domain
history, source position and clock epoch described there. TLS and packet
protection (RFC 9001), streams (RFC 9000 sections 2 to 4), recovery (RFC 9002),
idle timers (10.1), full migration/path validation (8.2 and 9), ECN (13.4) and
PMTU discovery (14.2 to 14.4) belong to each connection, rather than this
socket's shared routing table. ConnectionPort states their required handoffs.

Randomness and cryptography are source contracts, as in the protocol spec.
Crypto.retryTag is RFC 9001 section 5.8's AEAD integrity tag over the protocol
Retry Pseudo-Packet, with version-specific constants from RFC 9369, stated by
`Crypto.retryTagAead` over the shared crypto spec's AES-128-GCM (`retryAead`).
That Crypto.connectionId is observer-uncorrelated, that Crypto.destinationId,
Crypto.issueToken, Crypto.resetToken and Crypto.resetPrefix are hard to
guess, that tokens are integrity protected and unlinkable, and that token
comparison leaks nothing are assumed contracts on the sources, listed at
`Crypto`; no Lean predicate here states them. The reset PRF is fixed across
endpoint restarts, collision-free over issued IDs, and shared only within a
routing domain that preserves unique ownership (RFC 9000 21.11).

All SHOULD requirements in scope are required. MAYs remain alternatives:
Retry, bounded early 0-RTT buffering or discard, NEW_TOKEN issuance,
token discard, stateless reset, reset loop-state budget, reserved versions,
early closing cleanup only with a closed socket, and missing version
information outside downgrade checks. Tokens are accepted once. A Retry token
is used only in its own connection attempt and never enters the token cache.
The client remembers used tokens, Retry tokens included. If this history
reaches `Config.tokenCapacity`, the client clears its optional token cache
and permanently stops accepting NEW_TOKEN values. It continues processing
Retry tokens for their own connection attempts. Forgetting history therefore
never permits a token to be used for a later connection (RFC 9000 8.1.3).
Nonzero IDs
use a configured fixed length; zero IDs have a separate configuration with no
static reset support and at most one connection per local address and port.
Local IDs rotate through NEW_CONNECTION_ID and remain routable until retired.
The endpoint retires peer IDs in sequence order: retiring one retires every
lower sequence number too and raises the cutoff below which a late
NEW_CONNECTION_ID is retired on arrival (RFC 9000 19.15).
This client disables compatible version negotiation by advertising only its
chosen version and optional reserved versions (RFC 9368 section 2.3). The
server can select either compatible version offered by another client.
Preferred-address and migration mechanics are connection responsibilities;
the endpoint accepts their authenticated path installation.
-/

/- RFC 9000 17: QuicSpec.Bytes, an opaque sequence of protocol octets. -/
abbrev Bytes := QuicSpec.Bytes

/- RFC 9000 5.2: an IP address and UDP port supplied by UDP. -/
structure Peer where
  address : Bytes
  port : Fin 65536
  deriving DecidableEq

/- RFC 9000 9: both local and remote socket addresses identify a path. -/
structure Path where
  localAddress : Peer
  remote : Peer
  deriving DecidableEq

/- RFC 9000 15 and RFC 9369 3.1: the supported versions. -/
inductive Version where
  | v1 | v2
  deriving DecidableEq

/- The protocol spec's `QuicSpec.Version`. -/
def Version.proto : Version → QuicSpec.Version
  | .v1 => .v1
  | .v2 => .v2

/- RFC 9000 15 and RFC 9369 3.1: the version's wire identifier. -/
def Version.wire (v : Version) : Nat := v.proto.wire

/- RFC 9000 17: the semantic counterpart of QuicSpec.Packet. The codec supplies this
value; the endpoint uses only routing and control fields. -/
inductive Packet where
  | versionNegotiation (unused : Nat) (dcid scid : Bytes) (versions : List Nat)
  | initial (v : Version) (reserved : Nat) (dcid scid token : Bytes)
      (pnLen pn : Nat) (payload : Bytes)
  | zeroRtt (v : Version) (reserved : Nat) (dcid scid : Bytes)
      (pnLen pn : Nat) (payload : Bytes)
  | handshake (v : Version) (reserved : Nat) (dcid scid : Bytes)
      (pnLen pn : Nat) (payload : Bytes)
  | retry (v : Version) (unused : Nat) (dcid scid token tag : Bytes)
  | oneRtt (spin : Bool) (reserved : Nat) (keyPhase : Bool) (dcid : Bytes)
      (pnLen pn : Nat) (payload : Bytes)
  deriving DecidableEq

/- RFC 9000 17: the Destination Connection ID of a decoded packet. -/
def Packet.dcid : Packet → Bytes
  | .versionNegotiation _ d _ _ | .initial _ _ d _ _ _ _ _
  | .zeroRtt _ _ d _ _ _ _ | .handshake _ _ d _ _ _ _
  | .retry _ _ d _ _ _ | .oneRtt _ _ _ d _ _ _ => d

/- RFC 9000 17.2: long-header Source Connection ID. -/
def Packet.scid : Packet → Bytes
  | .versionNegotiation _ _ s _ | .initial _ _ _ s _ _ _ _
  | .zeroRtt _ _ _ s _ _ _ | .handshake _ _ _ s _ _ _
  | .retry _ _ _ s _ _ => s
  | .oneRtt .. => []

/- RFC 9000 17: protected long packets and Retry name their version. -/
def Packet.version? : Packet → Option Version
  | .initial v .. | .zeroRtt v .. | .handshake v .. | .retry v .. => some v
  | _ => none

/- RFC 9000 17.2.2: identify Initial packets without wire parsing. -/
def Packet.isInitial : Packet → Bool
  | .initial .. => true
  | _ => false

/- RFC 9000 12.1: packets delivered for connection packet processing. -/
def Packet.protected : Packet → Bool
  | .versionNegotiation .. | .retry .. => false
  | _ => true

/- RFC 9000 17.2.2 and 17.2.5: address-validation token contents. -/
def Packet.token : Packet → Bytes
  | .initial _ _ _ _ token _ _ _ | .retry _ _ _ _ token _ => token
  | _ => []

/- RFC 8999 5 and RFC 9000 5.2: decoded invariant-header outcomes. -/
inductive Header where
  | known (packet : Packet)
  | unsupported (version : Nat) (dcid scid : Bytes)
  | invalid
  deriving DecidableEq

/- RFC 9000 5.2: the invariant destination used for demultiplexing. -/
def Header.dcid : Header → Bytes
  | .known p => p.dcid
  | .unsupported _ d _ => d
  | .invalid => []

/- RFC 9000 17.2.1: the source ID echoed by version negotiation. -/
def Header.scid : Header → Bytes
  | .known p => p.scid
  | .unsupported _ _ s => s
  | .invalid => []

/- RFC 9000 12.2: complete UDP payload plus its codec results. -/
structure Datagram where
  path : Path
  bytes : Bytes
  header : Header
  rest : List Packet
  deriving DecidableEq

/- RFC 9000 12.2: complete decoded packets, in datagram order. -/
def Datagram.packets (d : Datagram) : List Packet :=
  match d.header with
  | .known p => p :: d.rest
  | _ => []

/- RFC 9000 14.1: Initial presence at any coalesced position. -/
def Datagram.carriesInitial (d : Datagram) : Bool :=
  d.packets.any Packet.isInitial

/- RFC 9000 10.3.1: the suffix of the complete UDP payload. -/
def Datagram.tail (d : Datagram) : Bytes := d.bytes.drop (d.bytes.length - 16)

/- RFC 9000 section 12.2: the codec's list is in datagram order. Dropping
different-DCID coalesced packets is the required SHOULD policy. -/
def Datagram.routedPackets (d : Datagram) : List Packet :=
  d.packets.filter (fun p => p.dcid == d.header.dcid)

/- RFC 9000 8.1.1: distinguish Retry and NEW_TOKEN issuance. -/
inductive TokenKind where
  | retry | newToken
  deriving DecidableEq

/- RFC 9000 8.1.4 and RFC 9369 5: verified token claims. -/
structure TokenClaims where
  kind : TokenKind
  version : Version
  address : Bytes
  port : Option (Fin 65536)
  expires : Nat
  original : Bytes
  retrySource : Bytes
  initialSource : Bytes
  deriving DecidableEq

/- RFC 9001 5.8: AEAD_AES_128_GCM (RFC 5116 5.1), as the shared crypto spec
defines it (`CryptoSpec.gcmSeal` over `CryptoSpec.aes128`, NIST SP 800-38D
7.1), with the protocol spec's `QuicSpec.AesGcm128` argument order: key,
nonce, associated data, plaintext. The output is the ciphertext followed by
the 16-byte tag. The crypto spec works on the wire prelude's octets
(`QuicSpec.toWire`). -/
def retryAead : QuicSpec.AesGcm128 := fun key nonce aad plaintext =>
  (CryptoSpec.gcmSeal CryptoSpec.aes128 (QuicSpec.toWire key) (QuicSpec.toWire nonce)
    (QuicSpec.toWire plaintext) (QuicSpec.toWire aad)).map (fun b => ⟨b.bv⟩)

/- RFC 9000 5.1, 7.2, 8.1.4, 10.3.1 and 10.3.2. The abstract properties
describe whole cryptographic sources, as opposed to an unconstrained flag on
an individual input. Token decoding verifies integrity before returning claims. -/
structure Crypto where
  connectionId : Nat → Bytes
  destinationId : Nat → Bytes
  resetToken : Bytes → Bytes
  retryTag : Version → Nat → Bytes → Bytes → Bytes → Bytes → Bytes
  retryTagSize : ∀ v unused dcid scid token original,
    (retryTag v unused dcid scid token original).length = 16
  /- RFC 9001 5.8 and RFC 9369 3.3.3: the Retry Integrity Tag is the
  AEAD_AES_128_GCM output for the version's fixed key and nonce, the empty
  plaintext, and the Retry Pseudo-Packet (the client's original Destination
  Connection ID, then the Retry without its tag) as associated data. -/
  retryTagAead : ∀ v unused dcid scid token original,
    retryTag v unused dcid scid token original =
      retryAead (QuicSpec.retryKey v.proto) (QuicSpec.retryNonce v.proto)
        (QuicSpec.retryPseudoPacket original
          (QuicSpec.retryWithoutTag v.proto unused dcid scid token)) []
  issueToken : TokenClaims → Nat → Bytes
  tokenClaims : Bytes → Option TokenClaims
  resetPrefix : Nat → Nat → Bytes
  tokenKind : Bytes → Option TokenKind
  emptyTokenKind : tokenKind [] = none
  issuedNonempty : ∀ claims nonce, issueToken claims nonce ≠ []
  tokenKindCorrect : ∀ token claims, tokenClaims token = some claims → tokenKind token = some claims.kind
  equalToken : Bytes → Bytes → Bool
  issuedClaims : ∀ claims nonce, tokenClaims (issueToken claims nonce) = some claims
  tokenUnique : ∀ claims a other b,
    issueToken claims a = issueToken other b → claims = other ∧ a = b
  resetSize : ∀ id, (resetToken id).length = 16
  /- RFC 9000 5.1, 10.3.2: how many connection IDs this source gives under one
  key. Below it the source is one-to-one, and so are the reset tokens of its
  IDs; issuing refuses at exhaustion. -/
  idSpace : Nat
  idsDistinct : ∀ a b, a < idSpace → b < idSpace → connectionId a = connectionId b → a = b
  tokensDistinct : ∀ a b, a < idSpace → b < idSpace →
    resetToken (connectionId a) = resetToken (connectionId b) → a = b
  prefixSize : ∀ nonce n, (resetPrefix nonce n).length = n
  equalCorrect : ∀ a b, equalToken a b = true ↔ a = b
  /- RFC 9000 10.3.1: "An endpoint MUST perform the comparison without leaking
  information about the value of the token." `equalTokenCost stored tail` is
  everything an observer of `equalToken stored tail` can measure besides its
  result: how long it runs and what memory it reads. It is the same for any
  two stored tokens of one length, so it says nothing about the stored
  token's value, whether the tail matches it, or where the two first differ. -/
  equalTokenCost : Bytes → Bytes → Nat
  equalBlind : ∀ stored other tail, stored.length = other.length →
    equalTokenCost stored tail = equalTokenCost other tail
  /- Assumed external contracts on these sources, not stated in Lean: no
  predicate on a deterministic function states them, so this structure claims
  none of them.
  - RFC 9000 5.1: `connectionId` outputs carry no information an external
    observer can use to correlate them with other IDs of the connection.
  - RFC 9000 7.2: `destinationId` outputs are unpredictable.
  - RFC 9000 8.1.1: `tokenClaims` returns claims only for tokens this server
    issued (integrity protection).
  - RFC 9000 8.1.3: `issueToken` outputs cannot be linked to the connection
    they were issued on.
  - RFC 9000 8.1.4: `issueToken` outputs are difficult to guess.
  - RFC 9000 10.3 (SHOULD): `resetPrefix` bytes are unpredictable.
  - RFC 9000 10.3.2: `resetToken` outputs are difficult to guess.
  The draws behind 5.1, 7.2, 8.1.4, 10.3 and 10.3.2 are stated in the entropy
  spec (core/verification/entropy-spec/EntropySpec.lean): `issueConnectionId`,
  `initialDcid`, `tokenNonce`, `resetFiller` and `resetToken`. -/
  /- RFC 9000 9.7: the IPv6 flow label for a path and Destination Connection
  ID. "The flow label generation MUST be designed to minimize the chances of
  linkability with a previously used flow label"; deriving it from the
  addresses and the Destination Connection ID keeps its changes synchronized
  with the other observable identifiers. That the derivation minimizes
  linkability is an assumed external contract on this source, like the
  computational security of the other sources here: no Lean predicate on a
  function to 20-bit labels states it, so this structure claims none.
  RFC 9000 9.7 applies the label "in compliance with [RFC6437]", and RFC 6437
  2 says "A Flow Label of zero is used to indicate packets that have not been
  labeled", so every label this source gives is nonzero. -/
  flowLabel : Path → Bytes → Nat
  flowLabelSize : ∀ path dcid, flowLabel path dcid < 2 ^ 20
  flowLabelNonzero : ∀ path dcid, 0 < flowLabel path dcid

/- RFC 9000 17.2.5.2 and RFC 9001 5.8: every Retry image that carries
`Crypto.retryTag` passes the protocol spec's `QuicSpec.RetryTagValid` for the
client's original Destination Connection ID, so `RetryValid` and
`Operation.retryPull` use the tag the protocol spec checks. -/
theorem retryTag_valid (crypto : Crypto) (v : Version) (unused : Nat)
    (dcid scid token original wire : Bytes)
    (image : QuicSpec.PacketImage 0 (.retry v.proto unused dcid scid token
      (crypto.retryTag v unused dcid scid token original)) wire 0) :
    QuicSpec.RetryTagValid retryAead v.proto original wire := by
  obtain ⟨-, -, -, size, -, rfl⟩ := image
  have valid : ∀ start tag : Bytes, tag.length = 16 →
      tag = retryAead (QuicSpec.retryKey v.proto) (QuicSpec.retryNonce v.proto)
        (QuicSpec.retryPseudoPacket original start) [] →
      QuicSpec.RetryTagValid retryAead v.proto original (start ++ tag) := by
    intro start tag length eq
    have cut : (start ++ tag).length - 16 = start.length := by simp [length]
    refine ⟨by simp [length], ?_⟩
    rw [cut, List.drop_left, List.take_left]
    exact eq
  exact valid (QuicSpec.retryWithoutTag v.proto unused dcid scid token) _ size
    (crypto.retryTagAead ..)

/- RFC 9368 2.1 and 4: one consistent client selection policy, indexed by
the Original Version across attempts. If that original version is supported
by the server, the client would have attempted it without negotiation.
Ordering, reserved values and duplicate entries cannot change the policy. -/
structure Selection where
  select : Version → List Nat → Option Version
  listed : ∀ original versions v, select original versions = some v → v.wire ∈ versions
  complete : ∀ original versions, select original versions = none →
    ∀ v : Version, v.wire ∉ versions
  originalPreferred : ∀ original versions, original.wire ∈ versions →
    select original versions = some original
  sameSupported : ∀ original left right,
    (∀ v : Version, v.wire ∈ left ↔ v.wire ∈ right) →
      select original left = select original right

/- RFC 9000 5.3, 6.2 and 10.2: endpoint lifecycle. -/
inductive Phase where
  | pending | active | closing | draining | abandoned
  deriving DecidableEq

/- RFC 9000 20.1: QuicSpec.TransportError, extended by RFC 9368 10.2. -/
inductive TransportError where
  | noError | internalError | connectionRefused | flowControlError | streamLimitError
  | streamStateError | finalSizeError | frameEncodingError | transportParameterError
  | connectionIdLimitError | protocolViolation | invalidToken | applicationError
  | cryptoBufferExceeded | keyUpdateError | aeadLimitReached | noViablePath
  | cryptoError (alert : Nat)
  | versionNegotiationError
  deriving DecidableEq

/- RFC 9000 10.2: transport and application close requests. -/
inductive CloseReason where
  | transport (error : TransportError)
  | application (code : Nat)
  deriving DecidableEq

/- RFC 9000 5.1.1: local issued connection IDs and their sequence numbers.
A connection stores an ID from its issue until the peer retires it
(`Operation.retireId` drops it); `Binding.localNext` is the next sequence
number, so every lower sequence number without a stored ID is retired. -/
structure LocalId where
  sequence : Nat
  id : Bytes
  retired : Bool
  deriving DecidableEq

/- RFC 9000 5.1.2: peer-issued CID inventory. A connection stores the IDs it
has not retired. Retiring one drops it and queues its sequence number in
`Binding.retirePending` for RETIRE_CONNECTION_ID, so no ID is forgotten
without being retired. `retired` is set only inside `PeerUpdate`, on the IDs
an update retires. -/
structure PeerId where
  sequence : Nat
  id : Bytes
  token : Option Bytes
  retired : Bool
  deriving DecidableEq

/- RFC 9000 8 and 9: selected peer CID and path validation. -/
structure Route where
  path : Path
  peerId : Bytes
  validated : Bool
  deriving DecidableEq

/- RFC 9000 5.2 and 12.2: identify one delivery and its packet order. -/
structure Receipt where
  number : Nat
  datagram : Datagram
  packets : List Packet
  deriving DecidableEq

/- RFC 9000 8.1.3 and RFC 9369 5: unused applicable client tokens. -/
structure CachedToken where
  value : Bytes
  version : Version
  servers : List Bytes
  deriving DecidableEq

/- RFC 9000 19.3: exact semantic counterparts of QuicSpec.AckRange and
QuicSpec.EcnCounts. No frame encoding is duplicated. -/
structure AckRange where
  gap : Nat
  len : Nat
  deriving DecidableEq

/- RFC 9000 19.3.2: decoded ECN counters. -/
structure EcnCounts where
  ect0 : Nat
  ect1 : Nat
  ce : Nat
  deriving DecidableEq

/- RFC 9000 2.1: QuicSpec.Dir. -/
inductive Dir where
  | bidi | uni
  deriving DecidableEq

/- RFC 9000 19: exact semantic QuicSpec.Frame constructors. These values
come from the connection's authenticated payloads, not endpoint parsing. -/
inductive Frame where
  | padding
  | ping
  | ack (largest ackDelay firstRange : Nat) (ranges : List AckRange) (ecn : Option EcnCounts)
  | resetStream (streamId appError finalSize : Nat)
  | stopSending (streamId appError : Nat)
  | crypto (offset : Nat) (data : Bytes)
  | newToken (token : Bytes)
  | stream (streamId offset : Nat) (data : Bytes) (fin : Bool)
  | maxData (maximum : Nat)
  | maxStreamData (streamId maximum : Nat)
  | maxStreams (dir : Dir) (maximum : Nat)
  | dataBlocked (maximum : Nat)
  | streamDataBlocked (streamId maximum : Nat)
  | streamsBlocked (dir : Dir) (maximum : Nat)
  | newConnectionId (seq retirePriorTo : Nat) (cid : Bytes) (resetToken : Bytes)
  | retireConnectionId (seq : Nat)
  | pathChallenge (data : Bytes)
  | pathResponse (data : Bytes)
  | connectionCloseQuic (errorCode frameType : Nat) (reason : Bytes)
  | connectionCloseApp (errorCode : Nat) (reason : Bytes)
  | handshakeDone
  deriving DecidableEq

/- RFC 9000 13.2: ACK, PADDING and CONNECTION_CLOSE are not ack-eliciting. -/
def Frame.ackEliciting : Frame → Bool
  | .padding | .ack .. | .connectionCloseQuic .. | .connectionCloseApp .. => false
  | _ => true

/- initialId and retryId remain distinct: Retry IDs have no sequence number,
and initial_source_connection_id always names the first Initial, not a later
rotated local ID (RFC 9000 5.1.1 and 7.3). -/
structure Binding where
  conn : Nat
  localAddress : Peer
  peer : Peer
  server : Bytes
  client : Bool
  version : Version
  attemptVersion : Version
  originalVersion : Version
  originalInitialKeys : Bool
  cryptoSent : Bool
  compatibleSelected : Bool
  phase : Phase
  original : Bytes
  initialId : Bytes
  peerInitial : Bytes
  retryId : Option Bytes
  localIds : List LocalId
  localNext : Nat
  peerIds : List PeerId
  routes : List Route
  token : Bytes
  authenticated : Bool
  negotiated : Bool
  retried : Bool
  parametersChecked : Bool
  deadline : Nat
  pto : Nat
  /- RFC 9000 8.1: per remote address, the bytes received from it and sent
  to it (`Binding.received`, `Binding.sent`, `Binding.note`). -/
  ledger : List (Peer × Nat × Nat)
  inflight : Option Receipt
  retirePriorTo : Nat
  supplyNeeded : Bool
  peerLimit : Nat
  usedPeerPaths : List (Bytes × Path)
  pendingFrames : List (Packet × Frame)
  authenticatedPaths : List (Path × Bytes)
  peerRetirePriorTo : Nat
  retirePending : List Nat
  closingKeys : Bool
  closeSent : Bool
  closeError : Option CloseReason
  preferredId : Option Bytes
  advertiseReset : Bool
  resetAddresses : List Peer
  closingResponse : Option Datagram
  closingNext : Nat

/- RFC 9000 8.1: cumulative bytes received from a remote address; an address
with no ledger entry has none. -/
def Binding.received (b : Binding) (p : Peer) : Nat :=
  ((b.ledger.find? (fun e => decide (e.1 = p))).map (fun e => e.2.1)).getD 0

/- RFC 9000 8.1: cumulative bytes sent to a remote address. -/
def Binding.sent (b : Binding) (p : Peer) : Nat :=
  ((b.ledger.find? (fun e => decide (e.1 = p))).map (fun e => e.2.2)).getD 0

/- RFC 9000 8.1: whether a ledger entry may be forgotten: its address is not
the remote address of a route the connection sends on. -/
def Binding.evictable (b : Binding) (e : Peer × Nat × Nat) : Bool :=
  !(b.routes.any (fun r => decide (r.path.remote = e.1)))

/- RFC 9000 8.1 and 9: count `received` and `sent` bytes for remote address
`p`. A source address the peer can choose freely gets an entry only by
displacing the oldest entry of an address no route uses; the received and
sent counts of that address are forgotten together. That only shrinks the
budget: "an endpoint MUST limit the amount of data it sends to the
unvalidated address to three times the amount of data received from that
address" holds over the address's whole history, because an unvalidated
address's forgotten sends were within three times its forgotten receipts
(sends happen only on routes, `CanSend`), and a returning address starts
again at zero. -/
def Binding.noteLedger (capacity : Nat) (b : Binding) (p : Peer) (received sent : Nat) :
    List (Peer × Nat × Nat) :=
  if b.ledger.any (fun e => decide (e.1 = p)) then
    b.ledger.map (fun e => if e.1 = p then (e.1, e.2.1 + received, e.2.2 + sent) else e)
  else
    let kept := if b.ledger.length < capacity then b.ledger
      else match b.ledger.findIdx? (b.evictable ·) with
        | some i => b.ledger.eraseIdx i
        | none => b.ledger
    kept ++ [(p, received, sent)]

def Binding.note (capacity : Nat) (b : Binding) (p : Peer) (received sent : Nat) : Binding :=
  { b with ledger := b.noteLedger capacity p received sent }

/- RFC 9000 8.1.2 and 17.2.5: one reserved Retry response. -/
structure RetryState where
  localAddress : Peer
  peer : Peer
  version : Version
  original : Bytes
  initialSource : Bytes
  retrySource : Bytes
  token : Bytes
  expires : Nat
  received : Nat
  sent : Nat
  armed : Bool
  /- RFC 9000 5.1: the counter value `retrySource` was drawn at; the
  admitting Initial consumes it once. -/
  index : Nat
  deriving DecidableEq

/- RFC 9000 6.2 and 17.2.5.3: distinguish two restart semantics. -/
inductive RestartCause where
  | retry | versionNegotiation
  deriving DecidableEq

/- RFC 9000 5.3: queued application and adjacent-connection outputs. -/
inductive Notice where
  | opened (conn : Nat)
  | request (conn : Nat)
  | receive (conn : Nat) (receipt : Receipt)
  | restart (conn : Nat) (cause : RestartCause) (version : Version)
      (localId destination token : Bytes)
  | close (conn : Nat) (reason : CloseReason)
  | peerReset (conn : Nat)
  | abandoned (conn : Nat)
  | newConnectionId (conn sequence retirePriorTo : Nat) (cid token : Bytes)
  | newToken (conn : Nat) (token : Bytes)
  | needConnectionId (conn : Nat)
  | retireConnectionId (conn sequence : Nat)
  | preferredAddress (conn : Nat) (id token : Bytes)
  | versionSelected (conn : Nat) (original negotiated : Version)
  deriving DecidableEq

/- RFC 9000 5.2.2 and 8.1.2: a required protected Initial close. -/
structure Refusal where
  trigger : Datagram
  version : Version
  error : TransportError
  deriving DecidableEq

/- RFC 9000 10.3: optional retained reset trigger. -/
structure ResetRequest where
  trigger : Datagram
  id : Bytes
  deriving DecidableEq

/- RFC 9000 5.3 and 10.2: retain phase and owner until UDP emission. -/
structure PendingNetwork where
  conn : Option Nat
  closing : Bool
  datagram : Datagram

/- RFC 9000 10.3: the codec sets the two fixed bits to 01 while retaining
the remaining unpredictable bits and token (QuicSpec.StatelessResetEnc). -/
structure PendingReset where
  request : ResetRequest
  unpredictable : Bytes
  budget : Bool
  size : Nat

/- RFC 9000 5.2, 8.1 and 10.3: endpoint configuration. -/
structure Config where
  capacity : Nat
  listening : Bool
  localIdLength : Nat
  zeroIds : Bool
  multiplexed : Bool
  admissionLifetime : Nat
  retryLifetime : Nat
  tokenLifetime : Nat
  resetBudget : Nat
  /- RFC 9000 9.7: whether the local API supports setting IPv6 flow labels.
  This describes API capability, not a choice to disable labels. -/
  canSetFlowLabel : Bool
  /- RFC 9000 8.1.3: cached client tokens and remembered used tokens.
  Once the used-token history would overflow, optional caching stops. -/
  tokenCapacity : Nat
  /- RFC 9000 8.1.4: accepted, unexpired server tokens remembered for single
  use. While this many are held no token-bearing Initial is admitted. -/
  replayCapacity : Nat
  /- RFC 9000 5.1.1: connection IDs a connection has issued and its peer has
  not retired (`Operation.issueId`, `Operation.preferred`). -/
  localIdLimit : Nat
  /- RFC 9000 9.5: authenticated (path, Destination Connection ID) pairs
  kept per connection for NAT rebinding; the oldest goes first. -/
  pathMemory : Nat

/- RFC 9000 8.1: how many remote addresses a connection keeps amplification
counts for: its authenticated path memory plus room for the remote addresses
of its routes, of which there are at most two. -/
def ledgerCapacity (config : Config) : Nat := config.pathMemory + 2

/- RFC 9000 5 through 10: socket state and pending endpoint work. -/
structure State where
  connections : List Binding
  retries : List RetryState
  refusals : List Refusal
  resets : List ResetRequest
  negotiations : List Datagram
  notices : List Notice
  early : List (Datagram × Nat)
  network : List PendingNetwork
  resetOutput : List PendingReset
  usedTokens : List (Bytes × Nat)
  clientUsedTokens : List Bytes
  clientTokensFull : Bool
  socketOpen : Bool
  instanceId : Nat
  cache : List CachedToken
  now : Nat
  next : Nat
  resetRemaining : Nat
  config : Config
  selection : Selection

 /- RFC 9000 5.3: network output is queued until UDP pulls it. -/
def queue (s : State) (conn : Option Nat) (isClosing : Bool) (d : Datagram) : State :=
  { s with network := s.network ++ [⟨conn, isClosing, d⟩] }

/- RFC 9000 5.3: update only the addressed connection. -/
def replace (s : State) (b : Binding) : State :=
  { s with connections := s.connections.map (fun old => if old.conn = b.conn then b else old) }

/- RFC 9000 8.1: cumulative bytes for one remote address. -/
def add (counts : Peer → Nat) (peer : Peer) (amount : Nat) : Peer → Nat :=
  fun p => if p = peer then counts p + amount else counts p

/- The newest `limit` entries of a list whose newest entry is last. -/
def recent {α : Type} (limit : Nat) (entries : List α) : List α :=
  entries.drop (entries.length - limit)

/- RFC 9000 8.1.3: clients may discard NEW_TOKEN values, but cannot forget
used tokens and then use them again. The saturation flag permanently closes
the optional cache if this history would overflow. -/
def rememberTokens (limit : Nat) (entries : List Bytes) : List Bytes :=
  if entries.length ≤ limit then entries else []

/- RFC 9000 5.1.1: all issued IDs remain active until peer retirement. -/
def activeIds (b : Binding) : List LocalId := b.localIds.filter (fun i => !i.retired)

/- RFC 9000 6.2 and 10.2: abandoned attempts no longer own incoming data. -/
def live (b : Binding) : Bool := b.phase != .abandoned

/- Zero IDs are scoped to the local IP and UDP port. Allocation reserves the
entire local tuple, so migration and NAT rebinding cannot select another zero
ID connection (RFC 9000 5.1, 5.2). -/
def owns (b : Binding) (d : Datagram) : Prop :=
  live b = true ∧ d.header ≠ .invalid ∧
  ((b.initialId = [] ∧ d.header.dcid = [] ∧ d.path.localAddress = b.localAddress) ∨
   (d.header.dcid ≠ [] ∧ ∃ i ∈ activeIds b, i.id = d.header.dcid) ∨
   (b.client = false ∧ d.path = ⟨b.localAddress, b.peer⟩ ∧
    (d.header.dcid = b.original ∨ b.retryId = some d.header.dcid) ∧ ∃ p, d.header = .known p ∧ p.version? ≠ none))

/- RFC 9000 5.2: no current endpoint routing owner. -/
def unrouted (s : State) (d : Datagram) : Prop :=
  ∀ b ∈ s.connections, ¬ owns b d

/- RFC 9000 5.2: exact local IDs take priority over original-ID aliases. -/
def matched (s : State) (d : Datagram) (b : Binding) : Prop :=
  b ∈ s.connections ∧ owns b d ∧
  ((d.header.dcid ≠ [] ∧ ∃ i ∈ activeIds b, i.id = d.header.dcid) ∨
    ∀ other ∈ s.connections, ∀ i ∈ activeIds other, i.id ≠ d.header.dcid) ∧
  ∀ other ∈ s.connections,
    (d.header.dcid ≠ [] ∧ ∃ i ∈ activeIds other, i.id = d.header.dcid) → other.conn = b.conn

/- RFC 9000 10.3.1: compare only tokens for peer IDs actually used and not
retired, on recently used remote addresses. A zero-length peer ID has none. -/
def resetHit (crypto : Crypto) (b : Binding) (d : Datagram) : Prop :=
  (b.phase = .active ∨ b.phase = .closing) ∧ 21 ≤ d.bytes.length ∧ d.path.remote ∈ b.resetAddresses ∧
  ∃ i ∈ b.peerIds, i.retired = false ∧ i.id ≠ [] ∧
    (∃ sentPath, (i.id, sentPath) ∈ b.usedPeerPaths ∧ sentPath.remote = d.path.remote) ∧
    ∃ token, i.token = some token ∧ crypto.equalToken token d.tail = true

/- RFC 9000 10.3.1: no eligible peer reset token matches. -/
def noReset (crypto : Crypto) (s : State) (d : Datagram) : Prop :=
  ∀ b ∈ s.connections, ¬ resetHit crypto b d

/- RFC 9000 10.2.2: retain IDs and an existing closing deadline. -/
def drained (s : State) (b : Binding) : Binding :=
  { b with
    phase := .draining, deadline := if b.phase = .closing ∧ b.closeSent = true then
      b.deadline else s.now + 3 * b.pto,
    inflight := none, closingResponse := none }

/- Address counts include each whole datagram exactly once, including those
discarded before decryption. Ambiguous attribution supplies no budget. -/
noncomputable def account (s : State) (d : Datagram) : State :=
  { s with
    connections := s.connections.map (fun b =>
      if matched s d b ∧ (∃ p, d.header = .known p) then
        b.note (ledgerCapacity s.config) d.path.remote d.bytes.length 0
      else b) }


/- RFC 9000 7.3 and 18.2: semantic transport parameter values from TLS.
preferredAddress is its Connection ID field; the connection validates the
address and stateless reset token fields under section 18.2. -/
structure TransportIds where
  originalDestination : Option Bytes
  initialSource : Option Bytes
  retrySource : Option Bytes
  statelessReset : Option Bytes
  preferredAddress : Option Bytes
  preferredResetToken : Option Bytes
  deriving DecidableEq

/- RFC 9368 3: QuicSpec.VersionInformation, the semantic parameter payload. -/
abbrev VersionInformation := QuicSpec.VersionInformation

/- RFC 9368 3: framing is decoded by the transport parameter codec. -/
inductive VersionInfoField where
  | missing | malformed
  | present (info : VersionInformation)
  deriving DecidableEq

/- RFC 9000 7.3, 18.2: the first Initial ID remains unchanged by rotation.
A zero-length local ID has no stateless reset token (10.3.2). -/
def sentIds (crypto : Crypto) (b : Binding) : TransportIds :=
  { originalDestination := if b.client then none else some b.original,
    initialSource := some b.initialId,
    retrySource := if b.client then none else b.retryId,
    statelessReset := if b.client || b.initialId.isEmpty || !b.advertiseReset then none
      else some (crypto.resetToken b.initialId),
    preferredAddress := b.preferredId,
    preferredResetToken := b.preferredId.map crypto.resetToken }

/- RFC 9000 7.3 and 18.2: absence and forbidden parameters require a
transport parameter error; inconsistent received IDs permit either error. -/
def IdError (b : Binding) (t : TransportIds) (error : TransportError) : Prop :=
  let missing := t.preferredAddress.isSome ≠ t.preferredResetToken.isSome ∨
    (∃ token, t.preferredResetToken = some token ∧ token.length ≠ 16) ∨
    t.initialSource = none ∨
    (b.client = true ∧ t.originalDestination = none)
  let forbidden := (b.client = false ∧
    (t.originalDestination ≠ none ∨ t.retrySource ≠ none ∨
      t.statelessReset ≠ none ∨ t.preferredAddress ≠ none ∨ t.preferredResetToken ≠ none)) ∨
    (b.client = true ∧ ∃ id, t.preferredAddress = some id ∧
      (b.peerInitial = [] ∨ id = []))
  let mismatch := (∃ id, t.initialSource = some id ∧ id ≠ b.peerInitial) ∨
    (b.client = true ∧
      ((∃ id, t.originalDestination = some id ∧ id ≠ b.original) ∨
        t.retrySource ≠ b.retryId))
  ((missing ∨ forbidden) ∧ error = .transportParameterError) ∨
    (¬ missing ∧ ¬ forbidden ∧ mismatch ∧
      (error = .transportParameterError ∨ error = .protocolViolation))

/- RFC 9000 7.3 and 18.2: received IDs all correspond to the actual Initial
and Retry fields. The codec checks lengths, duplicate parameters and values. -/
def IdsValid (b : Binding) (t : TransportIds) : Prop :=
  ∀ error, ¬ IdError b t error

/- RFC 9368 3 and 9369 4: the client elects to disable compatible switching.
The server advertises both fully deployed versions and optional grease. -/
def SentVersionInfo (b : Binding) : VersionInfoField → Prop
  | .present ⟨chosen, available⟩ =>
      chosen = b.version.wire ∧
      (if b.client then b.version.wire ∈ available ∧
          ∀ v ∈ available, v = b.version.wire ∨ QuicSpec.ReservedVersion v
       else 1 ∈ available ∧ 0x6b3343cf ∈ available ∧
         ∀ v ∈ available, v = 1 ∨ v = 0x6b3343cf ∨ QuicSpec.ReservedVersion v)
  | _ => False

/- RFC 9368 8: a version-one attempt following incompatible negotiation
uses the legacy singleton when the server omits Version Information. -/
def effectiveVersionInfo (b : Binding) (info : VersionInfoField) : VersionInfoField :=
  if b.client && b.negotiated && b.originalVersion == .v1 && info == .missing then
    .present ⟨1, [1]⟩ else info

/- RFC 9368 4 and 8: malformed Version Information is a transport parameter
error; a mismatch or failed downgrade check is a version negotiation error. -/
def VersionInfoError (selection : Selection) (b : Binding)
    (info : VersionInfoField) (error : TransportError) : Prop :=
  let effective := effectiveVersionInfo b info
  let malformed := match effective with
    | .malformed => True
    | .missing => False
    | .present ⟨chosen, available⟩ =>
        chosen = 0 ∨ 0 ∈ available ∨ (b.client = false ∧ chosen ∉ available)
  let downgrade := match effective with
    | .present ⟨chosen, available⟩ =>
        chosen ≠ (if b.client then b.version else b.originalVersion).wire ∨
        (b.client = true ∧ b.negotiated = true ∧
          (available = [] ∨
            selection.select b.attemptVersion (available ++ [b.version.wire]) ≠ some b.version))
    | .missing => b.client = true ∧ b.negotiated = true
    | .malformed => False
  (malformed ∧ error = .transportParameterError) ∨
    (¬ malformed ∧ downgrade ∧ error = .versionNegotiationError)

/- RFC 9368 4 and 8: accept only after the ordinary or legacy downgrade
checks. Missing information outside negotiation can also be accepted. -/
def VersionInfoValid (selection : Selection) (b : Binding) (info : VersionInfoField) : Prop :=
  ∀ error, ¬ VersionInfoError selection b info error

/- RFC 9000 5.1, 10.3.2, 21.11: a nonzero local ID is the source's output at
the counter, or at the index a Retry reserved. The source is one-to-one below
`Crypto.idSpace` and the counter never moves back, so no ID or reset token is
issued twice in one endpoint lifetime (`fresh_never_repeats`). Empty IDs
reserve a local tuple. -/
def Fresh (crypto : Crypto) (s : State) (localAddress : Peer) (id : Bytes) : Prop :=
  (if s.config.zeroIds then id = [] ∧
      ∀ b ∈ s.connections, b.localAddress ≠ localAddress
   else (id = crypto.connectionId s.next ∨ ∃ r ∈ s.retries, r.retrySource = id ∧
        r.index < crypto.idSpace ∧ id = crypto.connectionId r.index) ∧
      id.length = s.config.localIdLength ∧
      1 ≤ id.length ∧ id.length ≤ 20 ∧
      s.next < crypto.idSpace) ∧
  (∀ b ∈ s.connections, b.retryId ≠ some id ∧ (b.client = false → b.original ≠ id)) ∧
  ∀ b ∈ s.connections, b.conn ≠ s.next

/- RFC 9000 5.2.2 and 21.2: local admission storage is bounded. -/
def room (s : State) : Prop :=
  s.connections.length + s.retries.length + s.refusals.length +
    s.resets.length + s.negotiations.length + s.early.length < s.config.capacity

/- RFC 9000 8.1.1, 8.1.3, 8.1.4 and RFC 9369 5: integrity, version,
expiry and single use are checked before token claims can validate an address.
RFC 9000 8.1.4: "servers MUST ensure that replay of tokens is prevented or
limited". An accepted token is remembered with its expiry until it expires
(`Operation.tick`), after which the expiry check rejects it. The memory holds
`Config.replayCapacity` tokens; admission refuses more tokens while full
without classifying otherwise valid Retry tokens as invalid. -/
def tokenValid (crypto : Crypto) (s : State) (d : Datagram) (v : Version)
    (token : Bytes) (claims : TokenClaims) : Prop :=
  token ≠ [] ∧ crypto.tokenClaims token = some claims ∧
  claims.version = v ∧ s.now < claims.expires ∧
  token ∉ s.usedTokens.map Prod.fst ∧
  (claims.kind = .retry →
    claims.address = d.path.remote.address ∧ claims.port = some d.path.remote.port ∧
    claims.retrySource = d.header.dcid ∧ claims.initialSource = d.header.scid)

/- RFC 9000 8.1.4: an otherwise valid NEW_TOKEN may skip Retry after address
change, but does not validate that new address. Retry must validate its tuple. -/
def tokenValidates (claims : TokenClaims) (d : Datagram) : Bool :=
  claims.address == d.path.remote.address &&
    (claims.kind != .retry || claims.port == some d.path.remote.port)


/- RFC 9000 5.2.1 and RFC 9369 4.1: a compatible server retains original
Initial reception until negotiated Handshake success; 0-RTT stays original,
while Handshake and all subsequent traffic use the negotiated version. -/
def VersionAccept (b : Binding) : Packet → Prop
  | .initial v .. => v = b.version ∨
      (b.client = false ∧ b.originalInitialKeys = true ∧ v = b.originalVersion)
  | .zeroRtt v .. => b.client = false ∧ v = b.originalVersion
  | .handshake v .. => v = b.version
  | .oneRtt .. => True
  | _ => False

/- RFC 9000 5.2 and 7.2: long header versions and handshake Source IDs
remain fixed. Client source addresses are not frozen: the connection owns
preferred-address migration and path validation. A small Initial is filtered
individually, preserving other packets in the datagram (14.1). -/
def acceptable (b : Binding) (d : Datagram) (p : Packet) : Prop :=
  p ∈ d.routedPackets ∧ p.protected = true ∧ VersionAccept b p ∧
  (b.client = true → d.path.remote = b.peer ∨ ∃ route ∈ b.routes, route.path = d.path) ∧
  (p.version? ≠ none →
    (b.client = false ∨ b.authenticated = true → p.scid = b.peerInitial)) ∧
  (b.client = false → p.isInitial = true → 1200 ≤ d.bytes.length)

/- INTERFACE: the codec result is determined by the actual bytes. decode
implements QuicSpec.PacketImage and the invariant header rules, splitting with
QuicSpec.DatagramPackets and removing protection as QuicSpec.Decoded specifies.
payload is the successful AEAD plaintext parsed by QuicSpec.PrefixParse, for
incoming processed packets and for outgoing protected packets. The connection
must not report payload success before its protocol RecvAllowed succeeds.
Outgoing payloads and packets must satisfy QuicSpec.PayloadSendOk,
QuicSpec.PacketSendOk and QuicSpec.DatagramSendOk using the actual role,
keys, packet number, recovery state and plaintext frame list; returning payload
contents is not permission to send a packet forbidden by those relations.
The send contexts use LocalView and the endpoint's actual ID inventory.
NEW_CONNECTION_ID and NEW_TOKEN contents come from their queued notices;
the connection must not invent IDs, reset tokens or address tokens that the
endpoint has not issued. Required retirement notices are sent and recovered
using the connection's frame and acknowledgment machinery.
pathValidated is true only after the RFC 9000 8.2 path validation procedure.
preferredPaths comes from the peer's authenticated preferred_address parameter.
parameters comes from TLS and includes the actual peer active CID limit.
clientVersions is the ClientHello version information and original wire version.
retirementAcknowledged means an ACK covered a sent RETIRE_CONNECTION_ID.
peerClosed means a protected CONNECTION_CLOSE was successfully processed.
idleExpired means the negotiated section 10.1 timeout has elapsed.
currentPto is the current RFC 9002 recovery PTO, not a freely chosen duration.
resetOwner is a fixed deployment routing function across all instances sharing
the reset key: packets for an ID go to that owner, including after a restart,
and no other instance can issue or reset that ID (RFC 9000 21.11).
The connection retains original-version Initial keys through negotiated
Handshake processing, accepts original-version 0-RTT with its original keys,
and sends all CRYPTO in the negotiated version (RFC 9369 4.1).
TLS session tickets are scoped to their originating QUIC version and discarded
when an incompatible version restart changes it (RFC 9369 5).
The UDP handoff of each network output is `UdpSendOk`, a premise of the operations that emit it: no IP fragmentation, DF
on every IPv4 path (`DontFragmentPossible`) (RFC 9000 14), and the flow label of RFC 9000 9.7 on IPv6 paths whose local API can set one (`Config.canSetFlowLabel`). This interface contains no policy verdict to waive a rule. -/
structure ConnectionPort where
  decode : Path → Bytes → Header × List Packet
  payload : Packet → Option (List Frame)
  resetOwner : Bytes → Nat
  preferredPaths : Nat → List Path
  idleExpired : Nat → Prop
  currentPto : Nat → Nat
  currentPtoPositive : ∀ conn, 0 < currentPto conn
  peerClosed : Nat → Prop
  pathValidated : Nat → Path → Prop
  retirementAcknowledged : Nat → Nat → Prop
  clientVersions : Nat → Option (Version × List Version)
  parameters : Nat → Option (TransportIds × VersionInfoField × Nat)

/- RFC 9000 10.3.1: eager comparison is permitted for every datagram;
matching connections drain using the current recovery PTO. -/
noncomputable def resetAll (crypto : Crypto) (port : ConnectionPort) (s : State) (d : Datagram) : State :=
  { s with
    connections := s.connections.map (fun b =>
      if resetHit crypto b d then drained s { b with pto := port.currentPto b.conn } else b),
    notices := s.notices ++ s.connections.filterMap (fun b =>
      if resetHit crypto b d then some (.peerReset b.conn) else none) }


/- RFC 9000 12.2 and 17: actual decoded header and coalesced packets. -/
def Decoded (port : ConnectionPort) (d : Datagram) : Prop :=
  port.decode d.path d.bytes = (d.header, d.rest)

/- RFC 9000 14.1: ack-elicitation is derived from actual Initial frames. -/
def AckInitial (port : ConnectionPort) (d : Datagram) : Bool :=
  d.packets.any (fun p => p.isInitial &&
    (port.payload p |>.getD []).any Frame.ackEliciting)

/- RFC 9000 19.19 and 20.1: close payloads contain the actual requested code. -/
def TransportError.code : TransportError → Nat
  | .noError => 0
  | .internalError => 1
  | .connectionRefused => 2
  | .flowControlError => 3
  | .streamLimitError => 4
  | .streamStateError => 5
  | .finalSizeError => 6
  | .frameEncodingError => 7
  | .transportParameterError => 8
  | .connectionIdLimitError => 9
  | .protocolViolation => 10
  | .invalidToken => 11
  | .applicationError => 12
  | .cryptoBufferExceeded => 13
  | .keyUpdateError => 14
  | .aeadLimitReached => 15
  | .noViablePath => 16
  | .cryptoError alert => 256 + alert
  | .versionNegotiationError => 17

/- RFC 9000 10.2 and 19.19: a concrete CONNECTION_CLOSE in the protected
payload, with its matching transport error. Encryption/encoding is the port's.
Section 11 lets a generic PROTOCOL_VIOLATION or INTERNAL_ERROR stand in, except
for the two codes RFC 9001 fixes: missing_extension "MUST" close with 0x016d
(section 8.2) and no_application_protocol with 0x0178 (section 8.1), as the
connection's `CloseFrame` also requires. -/
def ContainsClose (port : ConnectionPort) (d : Datagram) (error : TransportError) : Prop :=
  ∃ p ∈ d.packets, ∃ frames, port.payload p = some frames ∧
    ∃ frameType reason, (Frame.connectionCloseQuic error.code frameType reason ∈ frames ∨
      (error ≠ .cryptoError 109 ∧ error ≠ .cryptoError 120 ∧
        (Frame.connectionCloseQuic TransportError.protocolViolation.code frameType reason ∈ frames ∨
          Frame.connectionCloseQuic TransportError.internalError.code frameType reason ∈ frames)))

/-- RFC 9001 sections 8.1 and 8.2 (review Q2-7): a close for missing_extension or
no_application_protocol carries exactly that code. -/
theorem mandatory_close_exact (port : ConnectionPort) (d : Datagram) (alert : Nat)
    (fixed : alert = 109 ∨ alert = 120) (h : ContainsClose port d (.cryptoError alert)) :
    ∃ p ∈ d.packets, ∃ frames, port.payload p = some frames ∧
      ∃ frameType reason, Frame.connectionCloseQuic (256 + alert) frameType reason ∈ frames := by
  obtain ⟨p, mem, frames, payload, frameType, reason, exact_ | ⟨n109, n120, _⟩⟩ := h
  · exact ⟨p, mem, frames, payload, frameType, reason, exact_⟩
  · rcases fixed with rfl | rfl
    · exact absurd rfl n109
    · exact absurd rfl n120


/- RFC 9000 10.2 and 10.2.3: application errors use CONNECTION_CLOSE_APP
(type 0x1d) only in 0-RTT and 1-RTT packets. "A CONNECTION_CLOSE of type 0x1d
MUST be replaced by a CONNECTION_CLOSE of type 0x1c when sending the frame in
Initial or Handshake packets", and "Endpoints MUST clear the value of the
Reason Phrase field": there they use APPLICATION_ERROR in a transport close
with an empty reason, or the generic-error alternatives of section 11. -/
def ContainsCloseReason (port : ConnectionPort) (d : Datagram) : CloseReason → Prop
  | .transport error => ContainsClose port d error
  | .application code =>
      (∃ p ∈ d.packets, (match p with
          | .zeroRtt .. | .oneRtt .. => True
          | _ => False) ∧
        ∃ frames, port.payload p = some frames ∧
        ∃ reason, Frame.connectionCloseApp code reason ∈ frames) ∨
      (∃ p ∈ d.packets, (match p with
          | .initial .. | .handshake .. => True
          | _ => False) ∧
        ∃ frames, port.payload p = some frames ∧ ∃ frameType,
          Frame.connectionCloseQuic TransportError.applicationError.code frameType [] ∈ frames ∨
          Frame.connectionCloseQuic TransportError.protocolViolation.code frameType [] ∈ frames ∨
          Frame.connectionCloseQuic TransportError.internalError.code frameType [] ∈ frames)

/- RFC 9000 5.2 and 12.2: results preserve packet order, and a later
coalesced long-header packet cannot change the Source ID established by the
first successfully processed Initial in that datagram. -/
def ResultOrder (b : Binding) (receipt : Receipt) (packets : List Packet) : Prop :=
  packets.Sublist receipt.packets ∧
  ∀ first before after, packets = before ++ first :: after →
    first.isInitial = true →
    (b.client = true ∧ b.authenticated = false ∧
      (∀ p ∈ before, p.isInitial = false)) →
    ∀ p ∈ after, p.version? ≠ none → p.scid = first.scid


/- RFC 9000 8.1, 9.3 and 10.2.1: all sends, including close responses,
share one cumulative budget for each remote address. -/
def CanSend (b : Binding) (d : Datagram) : Prop :=
  (b.phase = .closing → b.closingKeys = false →
    b.sent d.path.remote + d.bytes.length ≤ 3 * b.received d.path.remote) ∧
  ∃ route ∈ b.routes, route.path = d.path ∧
    ((b.client = true ∧ (b.phase ≠ .closing ∨ b.closeSent = false)) ∨ route.validated = true ∨
      b.sent d.path.remote + d.bytes.length ≤ 3 * b.received d.path.remote)

/- RFC 9000 5.1.2 and 19.15: receipt of an increased cutoff stops old-ID
transmission immediately, including while the authenticated frame callback
is waiting to update the inventory. -/
def pendingRetirePriorTo (b : Binding) : Nat :=
  b.pendingFrames.foldl (fun cutoff entry => match entry.2 with
    | .newConnectionId _ rpt .. => max cutoff rpt
    | _ => cutoff) b.peerRetirePriorTo

/- RFC 9000 5.1.1, 7.2, 8.1.3, 12.2, 14.1 and 10.3: every coalesced
packet uses the selected path ID and the correct Initial token. The connection
supplies ack-elicitation as an authenticated frame-processing fact. -/
def SendAllowed (port : ConnectionPort) (b : Binding) (d : Datagram) (ackElicitingInitial : Bool) : Prop :=
  CanSend b d ∧ Decoded port d ∧ d.packets ≠ [] ∧
  ackElicitingInitial = AckInitial port d ∧
  22 + b.initialId.length ≤ d.bytes.length ∧
  (∀ p ∈ d.packets, p.protected = true ∧ p.dcid = d.header.dcid ∧
    (port.payload p).isSome = true ∧
    (b.client = false → (port.payload p |>.getD []).any
      (fun frame => match frame with | .crypto .. => true | _ => false) = true →
        b.parametersChecked = true) ∧
    (∃ route ∈ b.routes, route.path = d.path ∧ p.dcid = route.peerId) ∧
    (∃ peer ∈ b.peerIds, peer.id = p.dcid ∧ peer.retired = false ∧
      pendingRetirePriorTo b ≤ peer.sequence) ∧
    (p.version? ≠ none → p.version? = some b.version ∧ p.scid = b.initialId) ∧
    (p.isInitial = true → p.token = if b.client then b.token else [])) ∧
  (d.carriesInitial = true → b.client = true ∨ ackElicitingInitial = true →
    1200 ≤ d.bytes.length)

/- RFC 9000 10.2: closing intent stops ordinary output immediately. Before
the first close is emitted, closeSent is false and routing cannot expire as
though a closing period had already elapsed. Emission starts the three-PTO
retention period; a received close or reset can instead start draining. -/
def closingWith (port : ConnectionPort) (s : State) (b : Binding) (error : CloseReason) : State :=
  let after := replace s { b with
    phase := .closing, deadline := s.now + 3 * port.currentPto b.conn,
    pto := port.currentPto b.conn, closeSent := false,
    inflight := none,
    pendingFrames := b.pendingFrames.filter (fun entry => match entry.2 with
      | .newConnectionId .. => true | _ => false),
    closingResponse := none, closeError := some error }
  { after with
    network := after.network.filter (fun pending => pending.conn != some b.conn),
    notices := after.notices ++ [.close b.conn error] }

/- RFC 9000 10.2: a transport error requests a transport close. -/
def closing (port : ConnectionPort) (s : State) (b : Binding) (error : TransportError) : State :=
  closingWith port s b (.transport error)

/- RFC 9000 5.3 and 8.1: initialize the connection's complete endpoint state.
The first peer ID has sequence zero, even when its value is empty. -/
def binding (s : State) (conn : Nat) (localAddress peer : Peer) (server : Bytes)
    (client : Bool) (v : Version) (id original remote token : Bytes)
    (retryId : Option Bytes) (validated : Bool) (pto : Nat) : Binding :=
  { conn, localAddress, peer, server, client, version := v, attemptVersion := v, originalVersion := v,
    originalInitialKeys := true, cryptoSent := false, compatibleSelected := false,
    phase := if client then .active else .pending,
    original, initialId := id, peerInitial := remote, retryId,
    localIds := [⟨0, id, false⟩], localNext := 1, peerIds := [⟨0, remote, none, false⟩],
    routes := [⟨⟨localAddress, peer⟩, remote, validated⟩], token,
    authenticated := false, negotiated := false, retried := retryId.isSome,
    parametersChecked := false,
    deadline := s.now + s.config.admissionLifetime, pto,
    ledger := [], inflight := none,
    retirePriorTo := 0, supplyNeeded := !id.isEmpty, peerLimit := 2,
    resetAddresses := [],
    usedPeerPaths := [], pendingFrames := [], authenticatedPaths := [], peerRetirePriorTo := 0, retirePending := [],
    closingKeys := true, closeSent := false, closeError := none, preferredId := none,
    advertiseReset := true,
    closingResponse := none,
    closingNext := s.now }

/- RFC 9000 6.2 and 17.2.5.2: Retry and Version Negotiation have separate
gates. Version Negotiation is processed once; Retry remains possible in the
fresh attempt begun by version negotiation. -/
def CanRetry (b : Binding) : Prop :=
  b.client = true ∧ b.phase = .active ∧ b.authenticated = false ∧
    b.retried = false ∧ b.inflight = none

def CanNegotiate (b : Binding) : Prop :=
  CanRetry b ∧ b.negotiated = false

/- RFC 9000 17.2.5 and RFC 9001 5.8: tag generation/validation is the
protocol crypto primitive, including the original destination ID prefix. -/
def RetryValid (crypto : Crypto) (b : Binding) : Packet → Prop
  | .retry v unused dcid scid token tag =>
      v = b.version ∧ dcid = b.initialId ∧ scid ≠ b.original ∧ token ≠ [] ∧
        tag = crypto.retryTag v unused dcid scid token b.original
  | _ => False

/- RFC 9000 6.2, 17.2.1 and RFC 9368 2.1: validate both echoed IDs, ignore
unused bits, and discard an offer containing the current version. -/
def NegotiationValid (b : Binding) : Packet → Prop
  | .versionNegotiation _ dcid scid versions =>
      CanNegotiate b ∧ dcid = b.initialId ∧ scid = b.original ∧
        versions ≠ [] ∧ b.version.wire ∉ versions
  | _ => False

/- RFC 9000 5.3: inputs distinguish network traffic, application decisions,
and concrete facts reported by the adjacent connection. -/
inductive Action where
  | datagram (d : Datagram)
  | open (localAddress peer : Peer) (server : Bytes) (v : Version)
      (token : Option CachedToken) (pto : Nat)
  | accept (conn : Nat)
  | reject (conn : Nat)
  | processed (conn receipt : Nat) (packets : List Packet)
  | peerParameters (conn : Nat) (ids : TransportIds) (info : VersionInfoField)
      (peerLimit pto : Nat)
  | close (conn : Nat) (error : TransportError) (pto : Nat)
  | applicationClose (conn code pto : Nat)
  | peerClose (conn : Nat) (pto : Nat)
  | send (conn : Nat) (d : Datagram) (ackElicitingInitial : Bool)
  | closingPacket (conn : Nat) (d : Datagram)
  | issueId (conn retirePriorTo : Nat)
  | retireId (conn sequence : Nat) (packetDcid : Bytes)
  | peerId (conn sequence retirePriorTo : Nat) (id token : Bytes)
  | retirePeerId (conn sequence : Nat)
  | retirementAck (conn sequence : Nat)
  | idleExpired (conn : Nat)
  | discardClosingKeys (conn : Nat)
  | path (conn : Nat) (path : Path) (peerSequence : Nat) (validated : Bool)
  | validatePath (conn : Nat) (path : Path)
  | recentAddresses (conn : Nat) (addresses : List Peer)
  | receiveToken (conn : Nat) (token : Bytes)
  | discardToken (token : Bytes)
  | issueToken (conn : Nat) (peer : Peer)
  | retryPull (index : Nat)
  | negotiationPull
  | refusalPacket (index : Nat) (d : Datagram)
  | resetPull (index size : Nat) (useBudget : Bool)
  | noticePull
  | bufferedPull (conn index : Nat)
  | discardBuffered (index : Nat)
  | networkPull
  | resetOutputPull
  | updatePto (conn pto : Nat)
  | advanceSource
  | advertiseReset (conn : Nat) (enabled : Bool)
  | issuePreferred (conn : Nat)
  | compatibleVersion (conn : Nat) (version : Version)
  | rebind (conn : Nat) (path : Path) (peerSequence : Nat)
  | tick (now : Nat)
  | socketClosed
  deriving DecidableEq

/- RFC 9000 14 and 9.7: what the endpoint hands UDP/IP for one datagram.
`fragmentable` allows the IP layer to fragment it; `dontFragment` sets the
IPv4 DF bit; `flowLabel` is the IPv6 flow label, if one is applied. -/
structure UdpSend where
  path : Path
  bytes : Bytes
  fragmentable : Bool
  dontFragment : Bool
  flowLabel : Option Nat
  deriving DecidableEq

/- RFC 9000 5.3: network output is separate from connection notifications.
A network datagram and a stateless reset each carry the `UdpSend` that hands
them to UDP. -/
inductive Output where
  | consumed | ignored
  | network (d : Datagram) (send : UdpSend)
  | notification (notice : Notice)
  | statelessReset (path : Path) (resetPrefix token : Bytes) (send : UdpSend)
  deriving DecidableEq

/- RFC 9000 14: "In IPv4, the DF bit MUST be set if possible". It is possible
on every IPv4 path (four-byte addresses): the UDP send below this endpoint
carries DF and passes it to IP as given (RFC 1122 3.4 SEND and 4.1.4; the
UDP engine spec's `Send.dontFragment`), so no configuration can make it
impossible. -/
def DontFragmentPossible (path : Path) : Bool :=
  path.localAddress.address.length == 4

/- An IPv6 path (sixteen-byte addresses). -/
def Ipv6Path (path : Path) : Bool :=
  path.localAddress.address.length == 16

/- RFC 9000 14: "UDP datagrams MUST NOT be fragmented at the IP layer. In
IPv4, the DF bit MUST be set if possible". RFC 9000 9.7: "Endpoints that send
data using IPv6 SHOULD apply an IPv6 flow label ... unless the local API does
not allow setting IPv6 flow labels" (required here, as every SHOULD in scope).
On an IPv6 path whose local API allows it (`canSetFlowLabel`, from
`Config.canSetFlowLabel`), the datagram carries the endpoint's `Crypto.flowLabel`
for the path and its Destination Connection ID, which is nonzero
(`Crypto.flowLabelNonzero`; RFC 6437 2: "A Flow Label of zero is used to
indicate packets that have not been labeled"); any label applied is that one.
A premise of every operation that hands UDP a datagram (`Operation.network`,
`Operation.networkControl`, `Operation.resetOutput`). -/
def UdpSendOk (crypto : Crypto) (canSetFlowLabel : Bool) (path : Path) (bytes dcid : Bytes)
    (u : UdpSend) : Prop :=
  u.path = path ∧ u.bytes = bytes ∧ u.fragmentable = false ∧
  (DontFragmentPossible path = true → u.dontFragment = true) ∧
  (∀ label, u.flowLabel = some label → label = crypto.flowLabel path dcid) ∧
  (Ipv6Path path = true → canSetFlowLabel = true → u.flowLabel = some (crypto.flowLabel path dcid))

/- RFC 9000 10.3, Figure 10: the Stateless Reset datagram built from the
unpredictable bytes and the token: "Fixed Bits (2) = 1, Unpredictable Bits
(38..), Stateless Reset Token (128)". The first two bits of the first byte are
0 and 1 (a short header); its other six bits and every later byte before the
token are the unpredictable bytes. This is protocol `StatelessResetEnc`. -/
def resetBytes (resetPrefix token : Bytes) : Bytes :=
  match resetPrefix with
  | [] => token
  | first :: rest => (first % 64 + 64) :: rest ++ token

/- RFC 9000 10.2.1: only the connection's closing packet can be repeated.
It is rate limited by at least one current PTO and still obeys amplification. -/
def closeResponse (s : State) (b : Binding) (d : Datagram) : Prop :=
  b.phase = .closing ∧ b.closingResponse = some d ∧
    s.now ≥ b.closingNext ∧ CanSend b d

/- RFC 9000 6.1, 17.2.1: complete semantic VN response, including both
supported versions, optional reserved versions and fixed bit when multiplexed.
The codec encodes unused with bit 6 set in the multiplexed case. -/
def NegotiationResponse (s : State) (trigger response : Datagram) : Prop :=
  response.path.localAddress = trigger.path.localAddress ∧
  response.path.remote = trigger.path.remote ∧ response.rest = [] ∧
  ∃ unused versions, response.header =
    .known (.versionNegotiation unused trigger.header.scid trigger.header.dcid versions) ∧
    (s.config.multiplexed = true → 64 ≤ unused ∧ unused < 128) ∧
    1 ∈ versions ∧ 0x6b3343cf ∈ versions ∧
    (∀ v ∈ versions, v = 1 ∨ v = 0x6b3343cf ∨ QuicSpec.ReservedVersion v) ∧
    response.bytes.length ≤ 3 * trigger.bytes.length

/- RFC 9000 5.2.2 and 8.1.2: protected close construction is requested from
the connection. Its response contains Initial CONNECTION_CLOSE with precisely
the requested error; the protocol/connection boundary supplies that fact. -/
def RefusalResponse (port : ConnectionPort) (request : Refusal) (d : Datagram) : Prop :=
  Decoded port d ∧ ContainsClose port d request.error ∧
  d.path = request.trigger.path ∧ d.rest = [] ∧
    (∃ reserved dcid scid pnLen pn payload,
      d.header = .known (.initial request.version reserved dcid scid [] pnLen pn payload) ∧
      dcid = request.trigger.header.scid) ∧
    d.bytes.length ≤ 3 * request.trigger.bytes.length


/- RFC 9000 5.3: a connection's current endpoint view can be read without a
state transition. Sent parameters and CID requests use these actual values. -/
def LocalView (crypto : Crypto) (b : Binding) (ids : TransportIds)
    (info : VersionInfoField) (activeConnectionIdLimit : Nat) : Prop :=
  ids = sentIds crypto b ∧ SentVersionInfo b info ∧ activeConnectionIdLimit = 2

/- RFC 9000 5.2.2 and 8.1: admission begins only for a conforming Initial,
at least 1200 bytes. The codec and connection retain responsibility for its
public integrity protection; source ID changes are provisional until success.
RFC 9000 17.2: in version 1 neither connection ID exceeds 20 bytes, and
"Endpoints that receive a version 1 long header with a value larger than 20
MUST drop the packet" (RFC 9369 section 3 keeps the long header for version 2);
such a datagram is not admitted, retried or refused, so it is ignored. -/
def InitialRequest (d : Datagram) (v : Version) (dcid scid token : Bytes) : Prop :=
  1200 ≤ d.bytes.length ∧ dcid.length ≤ 20 ∧ scid.length ≤ 20 ∧
  ∃ reserved pnLen pn payload,
    d.header = .known (.initial v reserved dcid scid token pnLen pn payload)

/-- RFC 9000 17.2 (review Q2-6): an Initial with a 21-byte connection ID in
either field is no admission request. -/
theorem oversized_not_request (d : Datagram) (v : Version) (dcid scid token : Bytes)
    (long : 20 < dcid.length ∨ 20 < scid.length) : ¬ InitialRequest d v dcid scid token := by
  rintro ⟨_, short, short', _⟩
  omega

/- RFC 9000 8.1.2 and 17.2.5: generate one Retry for a triggering datagram.
This helper retains the original ID, token and lifetime required to validate
its return; Retry is not itself a connection with a numbered ID. -/
def retryState (crypto : Crypto) (s : State) (d : Datagram) (v : Version)
    (dcid scid retryId : Bytes) : RetryState :=
  let claims : TokenClaims := {
    kind := .retry, version := v, address := d.path.remote.address,
    port := some d.path.remote.port, expires := s.now + s.config.retryLifetime,
    original := dcid, retrySource := retryId, initialSource := scid }
  { localAddress := d.path.localAddress, peer := d.path.remote, version := v,
    original := dcid, initialSource := scid, retrySource := retryId,
    token := crypto.issueToken claims s.next, expires := claims.expires,
    received := d.bytes.length, sent := 0, armed := true, index := s.next }

/- RFC 9000 5 to 10: complete enabled endpoint transitions. Neighbor-origin
actions state facts produced by authenticated connection processing, never
claims from the network. Datagram receipt is always accounted before dispatch;
the wrappers below supply this accounting even for discarded datagrams. -/


/- RFC 9000 19.15 and 5.1.2: apply the greatest retirement cutoff seen,
retain historical ID values, and queue every required RETIRE_CONNECTION_ID.
The endpoint advertises active_connection_id_limit = 2 and tracks four
outstanding retirements, meeting the twice-limit SHOULD. -/
def PeerUpdate (b : Binding) (seq rpt : Nat) (id token : Bytes) : List PeerId :=
  let cutoff := max b.peerRetirePriorTo rpt
  let previous := b.peerIds.filter (fun i => i.sequence != seq)
  previous.map (fun i => if i.sequence < cutoff then { i with retired := true } else i) ++
    [⟨seq, id, some token,
      decide (seq < cutoff) || b.peerIds.any (fun i => i.sequence == seq && i.retired)⟩]

/- RFC 9000 5.1.2 and 19.15: every newly retired peer sequence needs a
retirement frame; duplicate retirement frames need not create another debt. -/
def Retirements (b : Binding) (ids : List PeerId) : List Nat :=
  (ids.filter (fun i => i.retired &&
    !(b.peerIds.any (fun old => old.sequence == i.sequence && old.retired)))).map PeerId.sequence

/- RFC 9000 5.1.2: the sequence numbers a voluntary retirement up to and
including `seq` retires. -/
def PeerRetired (b : Binding) (seq : Nat) : List Nat :=
  (b.peerIds.filter (fun i => i.sequence ≤ seq)).map PeerId.sequence

/- RFC 9000 10.3.1 and 9.5: the peer IDs this connection has sent with, each
with the path it was last sent on, after sending datagram `d`. An ID the
connection no longer stores is dropped: it is retired and never sent again. -/
def usedAfter (b : Binding) (d : Datagram) : List (Bytes × Path) :=
  b.usedPeerPaths.filter (fun used =>
    used.1 != d.header.dcid && b.peerIds.any (fun i => i.id == used.1)) ++
    [(d.header.dcid, d.path)]

/- RFC 9000 19.15: validate the peer's actual authenticated frame contents.
The protocol neighbor has already checked frame lengths and packet types. -/
def PeerFrame (b : Binding) (seq rpt : Nat) (id token : Bytes) : Prop :=
  ∃ p, (p, Frame.newConnectionId seq rpt id token) ∈ b.pendingFrames

/- RFC 9000 19.15: an inconsistent sequence permits a protocol violation or retaining its old value; an
invalid Retire Prior To is a frame encoding error. A zero-ID peer cannot
introduce nonzero IDs. -/
def PeerError (b : Binding) (seq rpt : Nat) (id token : Bytes)
    (error : TransportError) : Prop :=
  ((rpt > seq ∨ id.length < 1 ∨ 20 < id.length ∨ token.length ≠ 16) ∧
    error = .frameEncodingError) ∨
  ((b.peerInitial = [] ∨ ∃ old ∈ b.peerIds,
      old.sequence = seq ∧ (old.id ≠ id ∨ ∃ oldToken, old.token = some oldToken ∧ oldToken ≠ token)) ∧
    error = .protocolViolation) ∨
  (((PeerUpdate b seq rpt id token).filter (fun i => !i.retired)).length > 2 ∨
    (b.retirePending ++ Retirements b (PeerUpdate b seq rpt id token)).eraseDups.length > 4) ∧
      error = .connectionIdLimitError

/- RFC 9000 5.3: queued receive/admission work is delivered only while its
owning row and receipt still exist; final reset and abandonment remain
observable even after storage is released. -/
def NoticeValid (s : State) : Notice → Prop
  | .request conn => ∃ b ∈ s.connections, b.conn = conn ∧ b.phase = .pending
  | .receive conn receipt =>
      ∃ b ∈ s.connections, b.conn = conn ∧ b.phase = .active ∧ b.inflight = some receipt
  | .opened conn | .restart conn .. | .newConnectionId conn .. | .newToken conn ..
  | .preferredAddress conn ..
  | .versionSelected conn .. =>
      ∃ b ∈ s.connections, b.conn = conn ∧ b.phase = .active
  | .retireConnectionId conn .. =>
      ∃ b ∈ s.connections, b.conn = conn ∧ (b.phase = .active ∨ b.phase = .closing)
  | .needConnectionId conn =>
      ∃ b ∈ s.connections, b.conn = conn ∧ b.phase = .active ∧ b.supplyNeeded = true
  | .close conn _ => ∃ b ∈ s.connections, b.conn = conn ∧ b.phase = .closing
  | .peerReset _ | .abandoned _ => True

/- RFC 9000 5 to 10, 12.2, 14.1 and 17 to 19; RFC 9368 2 to 4:
each transition gives all premises, queued effects and resulting state. -/
inductive Operation (crypto : Crypto) (port : ConnectionPort) : State → Action → Output → State → Prop where
  | open (s localAddress peer server v cached pto id destination)
      (space : room s) (fresh : Fresh crypto s localAddress id)
      (owner : id ≠ [] → port.resetOwner id = s.instanceId)
      (retryFree : ∀ r ∈ s.retries, r.retrySource ≠ id)
      (destinationSource : destination = crypto.destinationId s.next)
      (length : 8 ≤ destination.length ∧ destination.length ≤ 20)
      (unusedToken : ∀ entry, cached = some entry → entry.value ∉ s.clientUsedTokens)
      (token : match cached with
        | none => ∀ entry ∈ s.cache, server ∉ entry.servers ∨ entry.version ≠ v
        | some entry => entry ∈ s.cache ∧ server ∈ entry.servers ∧ entry.version = v ∧
            s.clientTokensFull = false)
      (positivePto : 0 < pto) (current : port.currentPto s.next = pto) :
      ∀ b : Binding, b = (binding s s.next localAddress peer server true v id destination destination
        (cached.map CachedToken.value |>.getD []) none false pto) →
      Operation crypto port s (.open localAddress peer server v cached pto) .consumed
        { s with
          connections := s.connections ++ [b],
          next := s.next + 1,
          cache := if s.clientTokensFull ||
              decide (s.config.tokenCapacity < (s.clientUsedTokens ++
                cached.toList.map CachedToken.value).length) then [] else
            s.cache.filter (fun t => match cached with
              | some selected => t.value != selected.value | none => true),
          clientTokensFull := s.clientTokensFull ||
            decide (s.config.tokenCapacity < (s.clientUsedTokens ++
              cached.toList.map CachedToken.value).length),
          clientUsedTokens := rememberTokens s.config.tokenCapacity
            (s.clientUsedTokens ++ (cached.toList.map CachedToken.value)),
          notices := s.notices ++ [.opened s.next] }
  | admit (s d v dcid scid token id) (claims : Option TokenClaims) (pto : Nat)
      (listening : s.config.listening = true) (space : room s)
      (initial : InitialRequest d v dcid scid token) (unmatched : unrouted s d)
      (notReset : noReset crypto s d) (fresh : Fresh crypto s d.path.localAddress id)
      (owner : id ≠ [] → port.resetOwner id = s.instanceId)
      (reserved : ∀ r ∈ s.retries, r.retrySource = id →
        r.token = token ∧ d.path = ⟨r.localAddress, r.peer⟩)
      (destination : 8 ≤ dcid.length ∨
        ∃ c, claims = some c ∧ c.kind = .retry)
      (assessment : match claims with
        | some c => tokenValid crypto s d v token c
        | none => (∀ c, ¬ tokenValid crypto s d v token c) ∧
            crypto.tokenKind token ≠ some .retry)
      (replaySpace : claims.isSome = true → s.usedTokens.length < s.config.replayCapacity)
      (positivePto : 0 < pto) (current : port.currentPto s.next = pto) :
      ∀ original : Bytes, original = (claims.filter (fun c => c.kind == .retry) |>.map TokenClaims.original |>.getD dcid) →
      ∀ retryId : Option Bytes, retryId = (claims.filter (fun c => c.kind == .retry) |>.map TokenClaims.retrySource) →
      ∀ b : Binding, b = (binding s s.next d.path.localAddress d.path.remote [] false v id original scid []
        retryId (claims.map (fun c => tokenValidates c d) |>.getD false) pto) →
      Operation crypto port s (.datagram d) .consumed
        { s with
          connections := s.connections ++
            [{ b.note (ledgerCapacity s.config) d.path.remote d.bytes.length 0 with
                inflight := some ⟨s.next, d,
                  d.routedPackets.filter (fun p => decide (acceptable b d p))⟩ }],
          next := s.next + 1,
          retries := s.retries.filter (fun r => r.token != token),
          usedTokens := match claims with
            | some c => s.usedTokens ++ [(token, c.expires)]
            | none => s.usedTokens,
          notices := s.notices ++ [.request s.next] }
  | retry (s d v dcid scid token id)
      (listening : s.config.listening = true) (space : room s)
      (initial : InitialRequest d v dcid scid token)
      (destination : 8 ≤ dcid.length)
      (unmatched : unrouted s d) (notReset : noReset crypto s d)
      (idSource : id = crypto.connectionId s.next) (length : 1 ≤ id.length ∧ id.length ≤ 20)
      (different : id ≠ dcid)
      (inSpace : s.next < crypto.idSpace)
      (notLive : ∀ b ∈ s.connections, b.retryId ≠ some id ∧ (b.client = false → b.original ≠ id) ∧
        ∀ i ∈ b.localIds, i.id ≠ id)
      (notReserved : ∀ r ∈ s.retries, r.retrySource ≠ id)
      (notRetry : crypto.tokenKind token ≠ some .retry)
      (unvalidated : ∀ c, ¬ tokenValid crypto s d v token c) :
      Operation crypto port s (.datagram d) .consumed
        { s with
          retries := s.retries ++ [retryState crypto s d v dcid scid id],
          next := s.next + 1 }
  | invalidRetry (s d v dcid scid token)
      (listening : s.config.listening = true) (space : room s)
      (initial : InitialRequest d v dcid scid token) (unmatched : unrouted s d)
      (notReset : noReset crypto s d) (kind : crypto.tokenKind token = some .retry)
      (invalid : ∀ c, ¬ tokenValid crypto s d v token c) :
      Operation crypto port s (.datagram d) .consumed
        { s with refusals := s.refusals ++ [⟨d, v, .invalidToken⟩] }
  | refuse (s d v dcid scid token)
      (listening : s.config.listening = true) (space : room s)
      (initial : InitialRequest d v dcid scid token) (unmatched : unrouted s d)
      (notReset : noReset crypto s d)
      (validToken : crypto.tokenKind token = some .retry →
        ∃ c, tokenValid crypto s d v token c) :
      Operation crypto port s (.datagram d) .consumed
        { s with refusals := s.refusals ++ [⟨d, v, .connectionRefused⟩] }
  | accept (s b) (present : b ∈ s.connections)
      (pending : b.phase = .pending) :
      Operation crypto port s (.accept b.conn) .consumed
        { (replace s { b with phase := .active }) with
          notices := s.notices ++ (b.inflight.toList.map (fun r => .receive b.conn r)) }
  | reject (s b) (present : b ∈ s.connections)
      (pending : b.phase = .pending) :
      Operation crypto port s (.reject b.conn) .consumed (closing port s b .connectionRefused)
  | receive (s b d packets)
      (route : matched s d b) (notReset : noReset crypto s d)
      (active : b.phase = .active ∨ b.phase = .pending)
      (settled : b.inflight = none)
      (packetsExact : packets = d.routedPackets.filter (fun p => decide (acceptable b d p)))
      (nonempty : packets ≠ []) :
      ∀ receipt : Receipt, receipt = (⟨s.next, d, packets⟩) →
      Operation crypto port s (.datagram d) .consumed
        { (replace s { b with
          inflight := some receipt }) with
          next := s.next + 1, notices := s.notices ++ [.receive b.conn receipt] }
  | processed (s b receipt packets)
      (present : b ∈ s.connections) (active : b.phase = .active)
      (outstanding : b.inflight = some receipt)
      (subset : ResultOrder b receipt packets)
      (contents : ∀ p ∈ packets, (port.payload p).isSome = true)
      (serverFailure : b.client = false → b.authenticated = false → packets ≠ [])
      (first : b.client = true → b.authenticated = false → packets ≠ [] →
        ∃ p ∈ packets, p.isInitial = true)
      (failedReset : packets = [] → noReset crypto s receipt.datagram) :
      ∀ firstInitial : Option Packet, firstInitial = (packets.find? Packet.isInitial) →
      ∀ remote : Bytes, remote = (if b.client && !b.authenticated then
        firstInitial.map Packet.scid |>.getD b.peerInitial else b.peerInitial) →
      ∀ firstRoute : Route, firstRoute = (⟨receipt.datagram.path, remote,
        b.client || packets.any (fun p => match p with | .handshake .. => true | _ => false)⟩) →
      Operation crypto port s (.processed b.conn receipt.number packets) .consumed
        (replace s { b with
          inflight := none,
          authenticatedPaths := if packets.isEmpty then b.authenticatedPaths else
            recent s.config.pathMemory
              (b.authenticatedPaths.filter (fun seen =>
                  seen != (receipt.datagram.path, receipt.datagram.header.dcid)) ++
                [(receipt.datagram.path, receipt.datagram.header.dcid)]),
          pendingFrames := b.pendingFrames ++ packets.flatMap (fun p =>
            (port.payload p |>.getD []).filterMap (fun frame => match frame with
              | .newConnectionId .. | .retireConnectionId .. | .newToken .. => some (p, frame)
              | _ => none)),
          originalInitialKeys := b.originalInitialKeys &&
            !(packets.any (fun p => match p with
              | .handshake v .. => v == b.version | _ => false)),
          authenticated := b.authenticated || !packets.isEmpty,
          peerInitial := remote,
          peerIds := if b.client && !b.authenticated && !packets.isEmpty then
            [⟨0, remote, none, false⟩] else b.peerIds,
          routes := if b.client && !b.authenticated && !packets.isEmpty then
            [firstRoute] else b.routes.map (fun route =>
              if route.path = receipt.datagram.path &&
                packets.any (fun p => match p with | .handshake .. => true | _ => false) then
                { route with validated := true } else route) })
  | failedAdmission (s b receipt)
      (present : b ∈ s.connections) (outstanding : b.inflight = some receipt)
      (server : b.client = false) (unauthenticated : b.authenticated = false)
      (notReset : noReset crypto s receipt.datagram) :
      Operation crypto port s (.processed b.conn receipt.number []) .consumed
        (closing port s b .protocolViolation)
  | failedReset (s b receipt)
      (present : b ∈ s.connections) (outstanding : b.inflight = some receipt)
      (hit : ∃ other ∈ s.connections, resetHit crypto other receipt.datagram) :
      Operation crypto port s (.processed b.conn receipt.number []) .consumed
        (resetAll crypto port s receipt.datagram)
  | retryClient (s b d p)
      (route : matched s d b) (notReset : noReset crypto s d)
      (first : d.header = .known p) (canRetry : CanRetry b)
      (valid : RetryValid crypto b p) :
      ∀ after : State, after = (replace s { b with
        retried := true, retryId := some p.scid,
        peerInitial := p.scid, token := p.token,
        peerIds := [⟨0, p.scid, none, false⟩],
        routes := [⟨d.path, p.scid, true⟩] }) →
      Operation crypto port s (.datagram d) .consumed
        { after with
          clientTokensFull := s.clientTokensFull ||
            decide (s.config.tokenCapacity < (s.clientUsedTokens ++ [p.token]).length),
          clientUsedTokens := rememberTokens s.config.tokenCapacity (s.clientUsedTokens ++ [p.token]),
          cache := if s.clientTokensFull ||
              decide (s.config.tokenCapacity < (s.clientUsedTokens ++ [p.token]).length) then [] else
            s.cache.filter (fun cached => cached.value != p.token),
          notices := after.notices ++
            [.restart b.conn .retry b.version b.initialId p.scid p.token] }
  | negotiateClient (s b d unused dcid scid versions v destination localId)
      (route : matched s d b) (notReset : noReset crypto s d)
      (first : d.header = .known (.versionNegotiation unused dcid scid versions))
      (valid : NegotiationValid b (.versionNegotiation unused dcid scid versions))
      (selected : s.selection.select b.attemptVersion versions = some v)
      (source : destination = crypto.destinationId s.next)
      (localFresh : Fresh crypto { s with
        connections := s.connections.filter (fun old => old.conn != b.conn) } b.localAddress localId)
      (retryFree : ∀ r ∈ s.retries, r.retrySource ≠ localId)
      (owner : localId ≠ [] → port.resetOwner localId = s.instanceId)
      (length : 8 ≤ destination.length ∧ destination.length ≤ 20) :
      ∀ after : State, after = (replace s { b with
        version := v, originalVersion := v, originalInitialKeys := true,
        cryptoSent := false, compatibleSelected := false, original := destination,
        initialId := localId, localIds := [⟨0, localId, false⟩], localNext := 1, preferredId := none,
        peerRetirePriorTo := 0, retirePriorTo := 0, retirePending := [],
        supplyNeeded := !localId.isEmpty, pendingFrames := [], authenticatedPaths := [],
        resetAddresses := [], usedPeerPaths := [],
        peerInitial := destination, token := [], negotiated := true, retried := false,
        retryId := none, peerIds := [⟨0, destination, none, false⟩],
        routes := [⟨⟨b.localAddress, b.peer⟩, destination, true⟩],
        ledger := [] }) →
      Operation crypto port s (.datagram d) .consumed
        { after with
          next := s.next + 1,
          network := s.network.filter (fun pending => pending.conn != some b.conn),
          notices := after.notices ++
            [.restart b.conn .versionNegotiation v localId destination []] }
  | abandon (s b d unused dcid scid versions)
      (route : matched s d b) (notReset : noReset crypto s d)
      (first : d.header = .known (.versionNegotiation unused dcid scid versions))
      (valid : NegotiationValid b (.versionNegotiation unused dcid scid versions))
      (unsupported : s.selection.select b.attemptVersion versions = none) :
      ∀ after : State, after = (replace s { b with phase := .abandoned, inflight := none }) →
      Operation crypto port s (.datagram d) .consumed
        { after with notices := after.notices ++ [.abandoned b.conn] }
  | parameters (s b ids info limit pto)
      (present : b ∈ s.connections) (active : b.phase = .active ∨ b.phase = .closing)
      (ready : b.client = true → b.authenticated = true)
      (unchecked : b.parametersChecked = false)
      (reported : port.parameters b.conn = some (ids, info, limit))
      (current : port.currentPto b.conn = pto)
      (idsValid : IdsValid b ids) (infoValid : VersionInfoValid s.selection b info)
      (limitValid : (b.initialId = [] ∨ 2 ≤ limit) ∧ 0 < pto) :
      Operation crypto port s (.peerParameters b.conn ids info limit pto) .consumed
        { (replace s { b with
          parametersChecked := true, peerLimit := limit, pto := pto,
          peerIds := b.peerIds.map (fun i => if i.sequence = 0 then
            { i with token := ids.statelessReset } else i) ++
              (if b.client then ids.preferredAddress.toList.map
                (fun id => ⟨1, id, ids.preferredResetToken, false⟩) else []) }) with
          notices := s.notices ++ (if b.initialId.isEmpty then [] else [.needConnectionId b.conn]) }
  | badParameters (s b ids info limit pto error)
      (present : b ∈ s.connections) (active : b.phase = .active)
      (ready : b.client = true → b.authenticated = true)
      (unchecked : b.parametersChecked = false)
      (reported : port.parameters b.conn = some (ids, info, limit))
      (bad : IdError b ids error ∨ VersionInfoError s.selection b info error ∨
        (info = .missing ∧ (b.client = false ∨ b.negotiated = false) ∧
          error = .versionNegotiationError) ∨
        (b.initialId ≠ [] ∧ limit < 2 ∧ error = .transportParameterError)) :
      Operation crypto port s (.peerParameters b.conn ids info limit pto) .consumed
        (closing port s b error)
  | send (s b d ack)
      (present : b ∈ s.connections) (active : b.phase = .active)
      (queueEmpty : s.network = []) (allowed : SendAllowed port b d ack) :
      Operation crypto port s (.send b.conn d ack) .consumed (queue s (some b.conn) false d)
  | close (s b error pto)
      (present : b ∈ s.connections) (active : b.phase = .active)
      (positive : 0 < pto) (current : port.currentPto b.conn = pto) :
      Operation crypto port s (.close b.conn error pto) .consumed
        (closing port s { b with pto := pto } error)

  | applicationClose (s b code pto)
      (present : b ∈ s.connections) (active : b.phase = .active)
      (validCode : code < 2 ^ 62) (current : port.currentPto b.conn = pto)
      (positive : 0 < pto) :
      Operation crypto port s (.applicationClose b.conn code pto) .consumed
        (closingWith port s { b with pto := pto } (.application code))
  | peerClose (s b pto)
      (present : b ∈ s.connections)
      (phase : b.phase = .active ∨ b.phase = .closing) (positive : 0 < pto)
      (current : port.currentPto b.conn = pto) (closed : port.peerClosed b.conn) :
      Operation crypto port s (.peerClose b.conn pto) .consumed
        (replace s { (drained s { b with
          pto := pto }) with
          deadline := if b.phase = .closing ∧ b.closeSent = true then
            b.deadline else s.now + 3 * pto })
  | closingPacket (s b d)
      (present : b ∈ s.connections) (phase : b.phase = .closing)
      (deadline : b.closeSent = false ∨ s.now < b.deadline) (queueEmpty : s.network = [])
      (rate : b.closingNext ≤ s.now)
      (allowed : SendAllowed port b d (AckInitial port d))
      (close : ∃ error, b.closeError = some error ∧ ContainsCloseReason port d error) :
      Operation crypto port s (.closingPacket b.conn d) .consumed
        (queue (replace s { b with closingResponse := some d }) (some b.conn) true d)
  | repeatClose (s b trigger response)
      (route : matched s trigger b) (notReset : noReset crypto s trigger)
      (queueEmpty : s.network = []) (allowed : closeResponse s b response)
      (authenticatedTrigger : b.closingKeys = false ∨
        ∃ p ∈ trigger.routedPackets, (port.payload p).isSome = true) :
      Operation crypto port s (.datagram trigger) .consumed
        (queue s (some b.conn) true response)
  | reset (s d) (hit : ∃ b ∈ s.connections, resetHit crypto b d) :
      Operation crypto port s (.datagram d) .consumed (resetAll crypto port s d)
  | issueId (s b rpt id)
      (present : b ∈ s.connections) (active : b.phase = .active)
      (checked : b.parametersChecked = true)
      (nonzero : b.initialId ≠ []) (source : id = crypto.connectionId s.next)
      (owner : port.resetOwner id = s.instanceId)
      (length : id.length = s.config.localIdLength ∧ 1 ≤ id.length ∧ id.length ≤ 20)
      (notReserved : ∀ r ∈ s.retries, r.retrySource ≠ id)
      (notAlias : ∀ other ∈ s.connections, other.retryId ≠ some id ∧
        (other.client = false → other.original ≠ id))
      (inSpace : s.next < crypto.idSpace)
      (rptOrder : b.retirePriorTo ≤ rpt ∧ rpt ≤ b.localNext)
      (priorRetired : rpt ≠ b.retirePriorTo →
        ∀ i ∈ b.localIds, i.sequence < b.retirePriorTo → i.retired = true)
      (limit : (b.localIds.filter (fun i => !i.retired && rpt ≤ i.sequence)).length + 1 ≤ b.peerLimit)
      (storage : b.localIds.length < s.config.localIdLimit) :
      ∀ idState : LocalId, idState = (⟨b.localNext, id, false⟩) →
      ∀ after : State, after = (replace s { b with
        localIds := b.localIds ++ [idState], localNext := b.localNext + 1,
        retirePriorTo := rpt, supplyNeeded := false }) →
      Operation crypto port s (.issueId b.conn rpt) .consumed
        { after with
          next := s.next + 1,
          notices := after.notices ++
            [.newConnectionId b.conn idState.sequence rpt id (crypto.resetToken id)] }
  | retireId (s b seq packetDcid packet)
      (present : b ∈ s.connections) (active : b.phase = .active)
      (received : (packet, Frame.retireConnectionId seq) ∈ b.pendingFrames)
      (dcid : packet.dcid = packetDcid)
      (issued : ∃ i ∈ b.localIds, i.sequence = seq ∧ i.id ≠ packetDcid ∧ i.retired = false)
      (nonzero : b.initialId ≠ []) :
      Operation crypto port s (.retireId b.conn seq packetDcid) .consumed
        { (replace s { b with
            localIds := b.localIds.filter (fun i => i.sequence != seq),
            pendingFrames := b.pendingFrames.filter
              (fun entry => entry != (packet, .retireConnectionId seq)),
            supplyNeeded := true }) with
          notices := s.notices ++ [.needConnectionId b.conn] }
  | badRetire (s b seq packetDcid packet)
      (present : b ∈ s.connections) (active : b.phase = .active)
      (received : (packet, Frame.retireConnectionId seq) ∈ b.pendingFrames)
      (dcid : packet.dcid = packetDcid)
      (bad : b.initialId = [] ∨ b.localNext ≤ seq ∨
        ∃ i ∈ b.localIds, i.sequence = seq ∧ i.id = packetDcid) :
      Operation crypto port s (.retireId b.conn seq packetDcid) .consumed
        (closing port s b .protocolViolation)
  | peerId (s b seq rpt id token)
      (present : b ∈ s.connections) (active : b.phase = .active ∨ b.phase = .closing)
      (checked : b.parametersChecked = true)
      (received : PeerFrame b seq rpt id token)
      (valid : ∀ error, ¬ PeerError b seq rpt id token error) :
      Operation crypto port s (.peerId b.conn seq rpt id token) .consumed
        { (replace s { b with
            peerIds := (PeerUpdate b seq rpt id token).filter (fun i => !i.retired),
            peerRetirePriorTo := max b.peerRetirePriorTo rpt,
            retirePending := (b.retirePending ++ Retirements b (PeerUpdate b seq rpt id token)).eraseDups,
            pendingFrames := b.pendingFrames.filter
              (fun entry => entry.2 != .newConnectionId seq rpt id token),
            routes := if b.phase == .closing then b.routes else b.routes.filter (fun route =>
              (PeerUpdate b seq rpt id token).any (fun i => i.id == route.peerId && !i.retired)) }) with
          notices := s.notices ++ (Retirements b (PeerUpdate b seq rpt id token)).map
            (fun sequence => .retireConnectionId b.conn sequence) }
  | badPeerId (s b seq rpt id token error)
      (present : b ∈ s.connections) (active : b.phase = .active)
      (received : PeerFrame b seq rpt id token)
      (bad : PeerError b seq rpt id token error) :
      Operation crypto port s (.peerId b.conn seq rpt id token) .consumed (closing port s b error)
  | duplicatePeerId (s b seq rpt id token)
      (present : b ∈ s.connections) (active : b.phase = .active)
      (received : PeerFrame b seq rpt id token)
      (reused : ∃ old ∈ b.peerIds,
        old.sequence ≠ seq ∧ (old.id = id ∨ old.token = some token)) :
      Operation crypto port s (.peerId b.conn seq rpt id token) .consumed
        (closing port s b .protocolViolation)
  | retirePeerId (s b seq)
      (present : b ∈ s.connections) (active : b.phase = .active)
      (existsId : ∃ i ∈ b.peerIds, i.sequence = seq)
      (unused : ∀ route ∈ b.routes,
        ∀ i ∈ b.peerIds, i.sequence ≤ seq → route.peerId ≠ i.id)
      (limit : (b.retirePending ++ PeerRetired b seq).eraseDups.length ≤ 4) :
      Operation crypto port s (.retirePeerId b.conn seq) .consumed
        { (replace s { b with
            peerIds := b.peerIds.filter (fun i => seq < i.sequence),
            peerRetirePriorTo := max b.peerRetirePriorTo (seq + 1),
            retirePending := (b.retirePending ++ PeerRetired b seq).eraseDups }) with
          notices := s.notices ++ (PeerRetired b seq).map
            (fun sequence => .retireConnectionId b.conn sequence) }
  | retirementAck (s b seq)
      (present : b ∈ s.connections)
      (acknowledged : port.retirementAcknowledged b.conn seq) :
      Operation crypto port s (.retirementAck b.conn seq) .consumed
        (replace s { b with retirePending := b.retirePending.filter (fun n => n != seq) })
  | path (s b path seq validated id)
      (present : b ∈ s.connections) (active : b.phase = .active ∨ b.phase = .closing)
      (closingPath : b.phase = .closing → ∃ route ∈ b.routes, route.path = path)
      (checked : b.parametersChecked = true)
      (clientAddress : b.client = true → path.remote = b.peer ∨ path ∈ port.preferredPaths b.conn)
      (peerId : id ∈ b.peerIds ∧ id.sequence = seq ∧ id.retired = false)
      (singlePath : ∀ old ∈ b.routes, old.peerId = id.id → old.path = path)
      (previousUse : ∀ used ∈ b.usedPeerPaths, used.1 = id.id → used.2 = path)
      (validation : validated = true →
        ∃ old ∈ b.routes, old.path = path ∧ old.validated = true) :
      Operation crypto port s (.path b.conn path seq validated) .consumed
        (replace s { b with
          routes := b.routes.filter (fun r => r.path != path) ++
          [⟨path, id.id, validated⟩] })
  | validatedPath (s b path)
      (present : b ∈ s.connections) (active : b.phase = .active)
      (existsPath : ∃ route ∈ b.routes, route.path = path)
      (validated : port.pathValidated b.conn path) :
      Operation crypto port s (.validatePath b.conn path) .consumed
        (replace s { b with
          routes := b.routes.map (fun route =>
          if route.path = path then { route with validated := true } else route) })
  | recentAddresses (s b addresses)
      (present : b ∈ s.connections) (distinct : addresses.Nodup)
      (recent : ∀ address ∈ addresses, ∃ used ∈ b.usedPeerPaths, used.2.remote = address) :
      Operation crypto port s (.recentAddresses b.conn addresses) .consumed
        (replace s { b with resetAddresses := addresses })
  | receiveToken (s b token)
      (present : b ∈ s.connections) (client : b.client = true)
      (cacheOpen : s.clientTokensFull = false)
      (checked : b.parametersChecked = true) (active : b.phase = .active)
      (nonempty : token ≠ [])
      (received : ∃ p, (p, Frame.newToken token) ∈ b.pendingFrames)
      (unused : token ∉ s.clientUsedTokens) :
      Operation crypto port s (.receiveToken b.conn token) .consumed
        { (replace s { b with
            pendingFrames := b.pendingFrames.filter
              (fun entry => entry.2 != .newToken token) }) with
          cache := recent s.config.tokenCapacity (s.cache ++ [⟨token, b.version, [b.server]⟩]) }
  | discardToken (s token) :
      Operation crypto port s (.discardToken token) .consumed
        { s with cache := s.cache.filter (fun t => t.value != token) }
  | issueToken (s b peer)
      (present : b ∈ s.connections) (server : b.client = false)
      (checked : b.parametersChecked = true) (active : b.phase = .active)
      (versionFixed : b.compatibleSelected = true ∨ b.cryptoSent = true)
      (lifetime : 0 < s.config.tokenLifetime)
      (path : ∃ route ∈ b.routes, route.path.remote = peer) :
      ∀ claims : TokenClaims, claims = ({
        kind := .newToken, version := b.version, address := peer.address,
        port := none, expires := s.now + s.config.tokenLifetime,
        original := [], retrySource := [], initialSource := [] }) →
      Operation crypto port s (.issueToken b.conn peer) .consumed
        { s with
          next := s.next + 1, notices := s.notices ++
          [.newToken b.conn (crypto.issueToken claims s.next)] }
  | retryPull (s index r response)
      (held : s.retries[index]? = some r) (armed : r.armed = true)
      (unexpired : s.now < r.expires) (queueEmpty : s.network = [])
      (decoded : Decoded port response)
      (packet : response.path = ⟨r.localAddress, r.peer⟩ ∧ response.rest = [] ∧
        ∃ unused, response.header = .known
          (.retry r.version unused r.initialSource r.retrySource r.token
            (crypto.retryTag r.version unused r.initialSource r.retrySource r.token r.original)))
      (budget : r.sent + response.bytes.length ≤ 3 * r.received) :
      Operation crypto port s (.retryPull index) .consumed
        (queue { s with retries := s.retries.set index { r with armed := false } }
          none false response)
  | retainNegotiation (s d version dcid scid)
      (listening : s.config.listening = true) (space : room s)
      (header : d.header = .unsupported version dcid scid)
      (unsupported : version ≠ 0 ∧ version ≠ 1 ∧ version ≠ 0x6b3343cf)
      (size : 1200 ≤ d.bytes.length) (notReset : noReset crypto s d) :
      Operation crypto port s (.datagram d) .consumed
        { s with negotiations := s.negotiations ++ [d] }
  | negotiate (s trigger rest response)
      (held : s.negotiations = trigger :: rest) (queueEmpty : s.network = [])
      (valid : NegotiationResponse s trigger response) (decoded : Decoded port response) :
      Operation crypto port s .negotiationPull .consumed
        (queue { s with negotiations := rest } none false response)
  | limitNegotiation (s trigger rest)
      (held : s.negotiations = trigger :: rest) :
      Operation crypto port s .negotiationPull .consumed { s with negotiations := rest }
  | refusalPacket (s index request response)
      (held : s.refusals[index]? = some request) (queueEmpty : s.network = [])
      (valid : RefusalResponse port request response) :
      Operation crypto port s (.refusalPacket index response) .consumed
        (queue { s with refusals := s.refusals.eraseIdx index } none false response)
  | retainReset (s d)
      (unmatched : unrouted s d) (notReset : noReset crypto s d)
      (nonzero : d.header.dcid ≠ []) (enabled : s.config.zeroIds = false)
      (known : ∃ p, d.header = .known p)
      (size : 21 < d.bytes.length) (space : room s) :
      Operation crypto port s (.datagram d) .consumed
        { s with resets := s.resets ++ [⟨d, d.header.dcid⟩] }
  | resetPull (s index request size budget)
      (held : s.resets[index]? = some request) (empty : s.resetOutput = [])
      (stillUnrouted : unrouted s request.trigger)
      (owner : port.resetOwner request.id = s.instanceId)
      (nonzero : request.id ≠ []) (enabled : s.config.zeroIds = false)
      (minimum : 21 ≤ size)
      (amplification : size < 3 * request.trigger.bytes.length)
      (small : request.trigger.bytes.length ≤ 43 → size + 1 = request.trigger.bytes.length)
      (loop : if budget then 0 < s.resetRemaining else size < request.trigger.bytes.length) :
      Operation crypto port s (.resetPull index size budget) .consumed
        { s with
          resets := s.resets.eraseIdx index, next := s.next + 1,
          resetOutput := [⟨request, crypto.resetPrefix s.next (size - 16), budget, size⟩] }
  | cancelReset (s index request size budget)
      (held : s.resets[index]? = some request)
      (associated : ¬ unrouted s request.trigger) :
      Operation crypto port s (.resetPull index size budget) .consumed
        { s with resets := s.resets.eraseIdx index }
  | discardReset (s index request size budget)
      (held : s.resets[index]? = some request) :
      Operation crypto port s (.resetPull index size budget) .consumed
        { s with resets := s.resets.eraseIdx index }
  | notice (s notice rest) (held : s.notices = notice :: rest)
      (valid : NoticeValid s notice) :
      Operation crypto port s .noticePull (.notification notice) { s with notices := rest }
  | cancelNotice (s notice rest) (held : s.notices = notice :: rest)
      (stale : ¬ NoticeValid s notice) :
      Operation crypto port s .noticePull .consumed { s with notices := rest }
  | network (s pending rest b send)
      (held : s.network = pending :: rest) (owner : pending.conn = some b.conn)
      (present : b ∈ s.connections)
      (phase : if pending.closing then
        b.phase = .closing ∧ (b.closeSent = false ∨ s.now < b.deadline)
        else b.phase = .active)
      (allowed : SendAllowed port b pending.datagram (AckInitial port pending.datagram))
      (rate : pending.closing = true → b.closingNext ≤ s.now)
      (handoff : UdpSendOk crypto s.config.canSetFlowLabel pending.datagram.path pending.datagram.bytes
        pending.datagram.header.dcid send) :
      Operation crypto port s .networkPull (.network pending.datagram send)
        (replace { s with network := rest } 
          { b.note (ledgerCapacity s.config) pending.datagram.path.remote 0
              pending.datagram.bytes.length with
          closeSent := b.closeSent || pending.closing,
          deadline := if pending.closing && !b.closeSent then
            max b.deadline (s.now + 3 * port.currentPto b.conn) else b.deadline,
          cryptoSent := b.cryptoSent || pending.datagram.packets.any (fun p =>
            (port.payload p |>.getD []).any
              (fun frame => match frame with | .crypto .. => true | _ => false)),
          usedPeerPaths := usedAfter b pending.datagram,
          resetAddresses := (usedAfter b pending.datagram).map (fun used => used.2.remote),
          closingNext := if pending.closing then s.now + b.pto else b.closingNext })
  | networkControl (s pending rest send)
      (held : s.network = pending :: rest) (unowned : pending.conn = none)
      (handoff : UdpSendOk crypto s.config.canSetFlowLabel pending.datagram.path pending.datagram.bytes
        pending.datagram.header.dcid send) :
      Operation crypto port s .networkPull (.network pending.datagram send)
        { s with network := rest, retries := s.retries.map (fun r =>
            if pending.datagram.path = ⟨r.localAddress, r.peer⟩ ∧
                pending.datagram.header.scid = r.retrySource then
              { r with sent := r.sent + pending.datagram.bytes.length } else r) }
  | cancelNetwork (s pending rest)
      (held : s.network = pending :: rest) (owned : pending.conn ≠ none)
      (expired : ∀ b ∈ s.connections, pending.conn = some b.conn →
        ¬ ((if pending.closing then
           b.phase = .closing ∧ (b.closeSent = false ∨ s.now < b.deadline)
           else b.phase = .active) ∧
          SendAllowed port b pending.datagram (AckInitial port pending.datagram))) :
      Operation crypto port s .networkPull .consumed { s with network := rest }
  | resetOutput (s pending rest send)
      (held : s.resetOutput = pending :: rest)
      (stillUnrouted : unrouted s pending.request.trigger)
      (owner : port.resetOwner pending.request.id = s.instanceId)
      (budget : pending.budget = true → 0 < s.resetRemaining)
      (handoff : UdpSendOk crypto s.config.canSetFlowLabel pending.request.trigger.path
        (resetBytes pending.unpredictable (crypto.resetToken pending.request.id)) [] send) :
      Operation crypto port s .resetOutputPull
        (.statelessReset pending.request.trigger.path pending.unpredictable
          (crypto.resetToken pending.request.id) send)
        { s with
          resetOutput := rest,
          resetRemaining := if pending.budget then s.resetRemaining - 1 else s.resetRemaining }
  | cancelResetOutput (s pending rest)
      (held : s.resetOutput = pending :: rest)
      (cancel : ¬ unrouted s pending.request.trigger ∨
        (pending.budget = true ∧ s.resetRemaining = 0)) :
      Operation crypto port s .resetOutputPull .consumed { s with resetOutput := rest }
  | updatePto (s b pto)
      (present : b ∈ s.connections) (active : b.phase = .active) (positive : 0 < pto)
      (current : port.currentPto b.conn = pto) :
      Operation crypto port s (.updatePto b.conn pto) .consumed (replace s { b with pto := pto })
  | advanceSource (s) :
      Operation crypto port s .advanceSource .consumed { s with next := s.next + 1 }

  | advertiseReset (s b enabled)
      (present : b ∈ s.connections) (server : b.client = false)
      (beforeSending : b.cryptoSent = false ∧ s.network = [])
      (nonzero : enabled = true → b.initialId ≠ []) :
      Operation crypto port s (.advertiseReset b.conn enabled) .consumed
        (replace s { b with advertiseReset := enabled })
  | preferred (s b id)
      (present : b ∈ s.connections) (server : b.client = false)
      (beforeSending : b.cryptoSent = false ∧ s.network = [])
      (nonzero : b.initialId ≠ []) (first : b.localNext = 1)
      (storage : b.localIds.length < s.config.localIdLimit)
      (source : id = crypto.connectionId s.next)
      (owner : port.resetOwner id = s.instanceId)
      (length : id.length = s.config.localIdLength ∧ 1 ≤ id.length ∧ id.length ≤ 20)
      (notReserved : ∀ r ∈ s.retries, r.retrySource ≠ id)
      (notAlias : ∀ other ∈ s.connections, other.retryId ≠ some id ∧
        (other.client = false → other.original ≠ id))
      (inSpace : s.next < crypto.idSpace) :
      Operation crypto port s (.issuePreferred b.conn) .consumed
        { (replace s { b with
            preferredId := some id,
            localIds := b.localIds ++ [⟨1, id, false⟩], localNext := 2, supplyNeeded := false }) with
          next := s.next + 1,
          notices := s.notices ++ [.preferredAddress b.conn id (crypto.resetToken id)] }
  | compatibleVersion (s b version available)
      (present : b ∈ s.connections) (active : b.phase = .active)
      (checked : b.parametersChecked = true) (unselected : b.compatibleSelected = false)
      (server : b.client = false) (beforeSending : b.cryptoSent = false ∧ s.network = [])
      (clientOffer : port.clientVersions b.conn = some (b.originalVersion, available))
      (offered : version ∈ available) :
      Operation crypto port s (.compatibleVersion b.conn version) .consumed
        { (replace s { b with version := version, compatibleSelected := true }) with
          notices := s.notices ++ [.versionSelected b.conn b.originalVersion version] }
  | rebind (s b path id oldPath localId)
      (present : b ∈ s.connections) (active : b.phase = .active)
      (server : b.client = false)
      (peerId : id ∈ b.peerIds ∧ id.retired = false)
      (oldRoute : ∃ route ∈ b.routes, route.path = oldPath ∧ route.peerId = id.id)
      (sameLocal : oldPath.localAddress = path.localAddress)
      (oldPacket : (oldPath, localId) ∈ b.authenticatedPaths)
      (newPacket : (path, localId) ∈ b.authenticatedPaths) :
      Operation crypto port s (.rebind b.conn path id.sequence) .consumed
        (replace s { b with routes := b.routes.filter (fun route =>
            route.path != oldPath && route.path != path) ++ [⟨path, id.id, false⟩] })
  | retirementPressure (s b seq)
      (present : b ∈ s.connections) (active : b.phase = .active)
      (overLimit : 4 < (b.retirePending ++ PeerRetired b seq).eraseDups.length) :
      Operation crypto port s (.retirePeerId b.conn seq) .consumed
        (closing port s b .connectionIdLimitError)

  | alreadyRetired (s b seq packetDcid packet)
      (present : b ∈ s.connections) (active : b.phase = .active)
      (received : (packet, Frame.retireConnectionId seq) ∈ b.pendingFrames)
      (dcid : packet.dcid = packetDcid)
      (retired : seq < b.localNext ∧ ∀ i ∈ b.localIds, i.sequence ≠ seq) :
      Operation crypto port s (.retireId b.conn seq packetDcid) .consumed
        (replace s { b with
          pendingFrames := b.pendingFrames.filter
            (fun entry => entry != (packet, .retireConnectionId seq)) })
  | retainInconsistentPeerId (s b seq rpt id token old)
      (present : b ∈ s.connections) (active : b.phase = .active ∨ b.phase = .closing)
      (received : PeerFrame b seq rpt id token)
      (existing : old ∈ b.peerIds ∧ old.sequence = seq)
      (nonzero : b.peerInitial ≠ [])
      (frameValid : 1 ≤ id.length ∧ id.length ≤ 20 ∧ token.length = 16 ∧ rpt ≤ seq)
      (inconsistent : old.id ≠ id ∨ ∃ previous, old.token = some previous ∧ previous ≠ token)
      (limit : ((PeerUpdate b seq rpt old.id (old.token.getD token)).filter
        (fun i => !i.retired)).length ≤ 2)
      (retirementLimit : (b.retirePending ++
        Retirements b (PeerUpdate b seq rpt old.id (old.token.getD token))).eraseDups.length ≤ 4) :
      Operation crypto port s (.peerId b.conn seq rpt id token) .consumed
        { (replace s { b with
            peerIds := (PeerUpdate b seq rpt old.id (old.token.getD token)).filter
              (fun i => !i.retired),
            peerRetirePriorTo := max b.peerRetirePriorTo rpt,
            retirePending := (b.retirePending ++
              Retirements b (PeerUpdate b seq rpt old.id (old.token.getD token))).eraseDups,
            pendingFrames := b.pendingFrames.filter
              (fun entry => entry.2 != .newConnectionId seq rpt id token),
            routes := if b.phase == .closing then b.routes else b.routes.filter (fun route =>
              (PeerUpdate b seq rpt old.id (old.token.getD token)).any
                (fun i => i.id == route.peerId && !i.retired)) }) with
          notices := s.notices ++ (Retirements b
            (PeerUpdate b seq rpt old.id (old.token.getD token))).map
              (fun sequence => .retireConnectionId b.conn sequence) }
  | idleExpired (s b)
      (present : b ∈ s.connections) (active : b.phase = .active)
      (expired : port.idleExpired b.conn) :
      Operation crypto port s (.idleExpired b.conn) .consumed
        { s with
          connections := s.connections.filter (fun other => other.conn != b.conn),
          network := s.network.filter (fun pending => pending.conn != some b.conn) }
  | discardClosingKeys (s b)
      (present : b ∈ s.connections) (closing : b.phase = .closing)
      (initialCloseSent : b.closeSent = true) :
      Operation crypto port s (.discardClosingKeys b.conn) .consumed
        (replace s { b with closingKeys := false })

  | discardUsedToken (s b token)
      (present : b ∈ s.connections) (client : b.client = true)
      (received : ∃ p, (p, Frame.newToken token) ∈ b.pendingFrames)
      (used : token ∈ s.clientUsedTokens ∨ s.clientTokensFull = true) :
      Operation crypto port s (.receiveToken b.conn token) .consumed
        (replace s { b with
          pendingFrames := b.pendingFrames.filter
            (fun entry => entry.2 != .newToken token) })

  | bufferZeroRtt (s d v reserved dcid scid pnLen pn payload)
      (listening : s.config.listening = true) (space : room s)
      (unmatched : unrouted s d) (notReset : noReset crypto s d)
      (header : d.header = .known (.zeroRtt v reserved dcid scid pnLen pn payload)) :
      Operation crypto port s (.datagram d) .consumed
        { s with early := s.early ++ [(d, s.now + s.config.admissionLifetime)] }
  | discardZeroRtt (s d v reserved dcid scid pnLen pn payload)
      (listening : s.config.listening = true)
      (unmatched : unrouted s d) (notReset : noReset crypto s d)
      (header : d.header = .known (.zeroRtt v reserved dcid scid pnLen pn payload)) :
      Operation crypto port s (.datagram d) .consumed s
  | bufferedPull (s b index d deadline packets)
      (present : b ∈ s.connections) (active : b.phase = .active)
      (held : s.early[index]? = some (d, deadline)) (timely : s.now < deadline)
      (route : matched s d b) (settled : b.inflight = none)
      (packetsExact : packets = d.routedPackets.filter (fun p => decide (acceptable b d p)))
      (nonempty : packets ≠ []) :
      Operation crypto port s (.bufferedPull b.conn index) .consumed
        { (replace s { b.note (ledgerCapacity s.config) d.path.remote d.bytes.length 0 with
            inflight := some ⟨s.next, d, packets⟩ }) with
          early := s.early.eraseIdx index, next := s.next + 1,
          notices := s.notices ++ [.receive b.conn ⟨s.next, d, packets⟩] }
  | discardBuffered (s index) :
      Operation crypto port s (.discardBuffered index) .consumed
        { s with early := s.early.eraseIdx index }
  | tick (s now) :
      Operation crypto port s (.tick now) .consumed
        { s with
          now := max s.now now,
          early := s.early.filter (fun entry => max s.now now < entry.2),
          connections := s.connections.filter (fun b =>
            !((b.phase == .pending || (b.phase == .closing && b.closeSent) || b.phase == .draining ||
               b.phase == .abandoned) && b.deadline ≤ max s.now now)),
          retries := s.retries.filter (fun r => max s.now now < r.expires),
          usedTokens := s.usedTokens.filter (fun entry => max s.now now < entry.2) }
  | socketClosed (s) :
      Operation crypto port s .socketClosed .consumed
        { s with
          connections := [], retries := [], refusals := [], resets := [], early := [], network := [], resetOutput := [],
          negotiations := [], notices := [], socketOpen := false,
          config := { s.config with listening := false } }


/- RFC 9000 5.1, 8.1.3, 8.1.4 and 10.3.3: key-scoped history and source
nonce and clock epoch survive restarts using the same cryptographic key. A closed socket is
terminal for this machine; opening another socket creates another state.
RFC 9000 5.1, 10.3.2: a restart that keeps the source key must pass a `next`
no lower than the last one used, so the new run draws only indices the old one
did not (`restart_fresh`); instances of a routing domain that share a reset key
draw from disjoint index ranges. -/
def initialState (instanceId : Nat) (config : Config) (selection : Selection)
    (usedTokens : List (Bytes × Nat)) (clientUsedTokens : List Bytes)
    (clientTokensFull : Bool)
    (now next resetRemaining : Nat) : State :=
  { connections := [], retries := [], refusals := [], resets := [], negotiations := []
    notices := [], early := [], network := [], resetOutput := [], usedTokens,
    clientUsedTokens := rememberTokens config.tokenCapacity clientUsedTokens
    clientTokensFull := clientTokensFull || decide (config.tokenCapacity < clientUsedTokens.length)
    cache := [], socketOpen := true, instanceId, now, next, resetRemaining := min resetRemaining config.resetBudget, config, selection }

/- RFC 9000 5.1 and 8.1.4: the fixed-length nonzero mode and the no-reset
zero-ID mode are separate configurations, with finite positive token lives. -/
def ConfigValid (config : Config) : Prop :=
  0 < config.capacity ∧ 0 < config.admissionLifetime ∧
  0 < config.retryLifetime ∧ 0 < config.tokenLifetime ∧
  (config.zeroIds = true → config.localIdLength = 0) ∧
  (config.zeroIds = false → 1 ≤ config.localIdLength ∧ config.localIdLength ≤ 20) ∧
  2 ≤ config.localIdLimit ∧ 2 ≤ config.pathMemory

/- RFC 9000 5.2: an enabled transition cannot be replaced by silent ignore.
All attributable datagrams count once before dispatch, including drops. -/
def Enabled (crypto : Crypto) (port : ConnectionPort) (s : State) (action : Action) : Prop :=
  ∃ output after, Operation crypto port s action output after

/- RFC 9000 5.2 and 8.1: accounting is applied once, outside dispatch. -/
noncomputable def beforeInput (port : ConnectionPort) (s : State) : Action → State
  | .datagram d => if Decoded port d ∧ s.socketOpen = true then account s d else s
  | _ => s

/- RFC 9000 5.2: total consumption of invalid/disabled inputs, without
permitting an ignored alternative to a mandatory enabled action. -/
inductive Step (crypto : Crypto) (port : ConnectionPort) : State → Action → Output → State → Prop where
  | perform (socket : s.socketOpen = true)
      (decoded : ∀ d, action = .datagram d → Decoded port d)
      (operation : Operation crypto port (beforeInput port s action) action output after) :
      Step crypto port s action output after
  | ignore (disabled : s.socketOpen = false ∨
      (∃ d, action = .datagram d ∧ ¬ Decoded port d) ∨
      ¬ Enabled crypto port (beforeInput port s action) action) :
      Step crypto port s action .ignored (beforeInput port s action)

/- RFC 9000 5.2: every input has an outcome. -/
theorem total (crypto : Crypto) (port : ConnectionPort) (s : State) (action : Action) :
    ∃ output after, Step crypto port s action output after := by
  classical
  by_cases enabled : Enabled crypto port (beforeInput port s action) action
  · by_cases socket : s.socketOpen = true
    · by_cases decoded : ∀ d, action = .datagram d → Decoded port d
      · obtain ⟨output, after, operation⟩ := enabled
        exact ⟨output, after, .perform socket decoded operation⟩
      · simp only [not_forall] at decoded
        obtain ⟨d, same, invalid⟩ := decoded
        exact ⟨_, _, .ignore (Or.inr (Or.inl ⟨d, same, invalid⟩))⟩
    · have closed : s.socketOpen = false := by cases h : s.socketOpen <;> simp_all
      exact ⟨_, _, .ignore (Or.inl closed)⟩
  · exact ⟨_, _, .ignore (Or.inr (Or.inr enabled))⟩

/- RFC 9000 10.3.3: stateless resets with no retained loop-prevention budget
strictly shrink, and cannot form an infinite exchange. -/
theorem no_infinite_reset_loop (size : Nat → Nat)
    (shrinks : ∀ n, size (n + 1) < size n) : False := by
  have bound : ∀ n, n + size n ≤ size 0 := by
    intro n
    induction n with
    | zero => omega
    | succ n ih => have decrease := shrinks n; omega
  have impossible := bound (size 0 + 1)
  omega

/- RFC 9000 10.2.2: entering draining clears the pending delivery and close
response, retaining routing identifiers until the three-PTO deadline. -/
theorem draining_keeps_ids (s : State) (b : Binding) :
    (drained s b).localIds = b.localIds ∧
    (drained s b).deadline = (if b.phase = .closing ∧ b.closeSent = true then
      b.deadline else s.now + 3 * b.pto) ∧
    (drained s b).closingResponse = none := ⟨rfl, rfl, rfl⟩

/- RFC 9000 6.2 and 17.2.5.2: an authenticated server packet excludes
both kinds of unauthenticated restart. -/
theorem authenticated_no_restart (b : Binding) (done : b.authenticated = true) :
    ¬ CanRetry b ∧ ¬ CanNegotiate b := by
  simp [CanRetry, CanNegotiate, done]

/- RFC 9000 17.2.5.2: Retry remains available after version negotiation,
but not after a Retry in that new attempt. -/
theorem retried_no_retry (b : Binding) (done : b.retried = true) :
    ¬ CanRetry b := by simp [CanRetry, done]


/- RFC 9000 5.2 and 8.1: a forged decoded header cannot create receive
credit; the decoder must first associate it with the actual bytes. -/
theorem undecoded_no_credit (port : ConnectionPort) (s : State) (d : Datagram)
    (invalid : ¬ Decoded port d) :
    beforeInput port s (.datagram d) = s := by
  simp [beforeInput, invalid]

/- RFC 9000 5.2.2: unsupported-version datagrams fund their own negotiation
response and do not also create connection amplification credit. -/
theorem unsupported_no_connection_credit (s : State) (d : Datagram)
    (header : d.header = .unsupported version dcid scid) : account s d = s := by
  simp [account, header]

/- RFC 9000 5.1.2 and 8.1: staging network data checks its current CID/path
and anti-amplification allowance, and retains it for a later UDP pull. -/
theorem sending_checks
    (edge : Operation crypto port s (.send conn d ack) output after) :
    ∃ b ∈ s.connections, b.conn = conn ∧ b.phase = .active ∧
      SendAllowed port b d ack ∧ output = .consumed := by
  cases edge with
  | send b _ _ present active _ allowed =>
    exact ⟨b, present, rfl, active, allowed, rfl⟩

/- RFC 9000 10.3: actual reset emission rechecks association even after a
response has already been generated and queued. -/
theorem reset_emission_unassociated
    (edge : Operation crypto port s .resetOutputPull (.statelessReset path random token send) after) :
    ∃ pending ∈ s.resetOutput, pending.request.trigger.path = path ∧
      unrouted s pending.request.trigger := by
  cases edge with
  | resetOutput pending rest _ held unassociated _ _ _ =>
    exact ⟨pending, by simp [held], rfl, unassociated⟩

#print axioms undecoded_no_credit
#print axioms unsupported_no_connection_credit
#print axioms sending_checks
#print axioms reset_emission_unassociated

#print axioms total
#print axioms no_infinite_reset_loop
#print axioms draining_keeps_ids
#print axioms authenticated_no_restart
#print axioms retried_no_retry
#print axioms oversized_not_request
#print axioms mandatory_close_exact

/-! ## RFC examples and rejected runs -/

/-- RFC 9000 section 5.2.2: a named unsupported-version receive run cannot
manufacture amplification credit for a connection. -/
private def unsupportedDatagram : Datagram :=
  ⟨⟨⟨[127, 0, 0, 1], 443⟩, ⟨[127, 0, 0, 2], 50000⟩⟩,
    List.replicate 1200 0, .unsupported 0x1a1a1a1a [1] [2], []⟩

example (s : State) : account s unsupportedDatagram = s := by
  exact unsupported_no_connection_credit s unsupportedDatagram rfl

/-- RFC 9000 section 10: the socket's closed state consumes no further
inputs. The closing transition clears pending network traffic. -/
private def openSocket (s : State) : State := { s with socketOpen := true }

private def closedSocket (s : State) : State :=
  { openSocket s with
    connections := [], retries := [], refusals := [], resets := [], early := [],
    network := [], resetOutput := [], negotiations := [], notices := [],
    socketOpen := false, config := { s.config with listening := false } }

example (crypto : Crypto) (port : ConnectionPort) (s : State) :
    Step crypto port (openSocket s) .socketClosed .consumed (closedSocket s) ∧
    Step crypto port (closedSocket s) (.tick 1) .ignored (closedSocket s) := by
  constructor
  · apply Step.perform rfl
    · intro d impossible
      cases impossible
    · exact Operation.socketClosed (openSocket s)
  · exact Step.ignore (.inl rfl)

/-- The rejected run silently ignores closure while the socket is open,
even though the mandatory close operation is enabled. -/
example (crypto : Crypto) (port : ConnectionPort) (s : State) :
    ¬ Step crypto port (openSocket s) .socketClosed .ignored (openSocket s) := by
  intro bad
  cases bad with
  | perform _ _ operation => cases operation
  | ignore disabled =>
    rcases disabled with closed | ⟨d, impossible, _⟩ | absent
    · cases closed
    · cases impossible
    · exact absent ⟨.consumed, closedSocket s, Operation.socketClosed (openSocket s)⟩

/-- RFC 9000 section 10.3: five unpredictable bytes and a token make a
21-byte reset whose first two bits are 0 and 1 and whose last 16 bytes are
the token. -/
example : resetBytes [0xff, 1, 2, 3, 4] (List.replicate 16 7) =
    [0x7f, 1, 2, 3, 4] ++ List.replicate 16 7 := by decide

/-- RFC 9001 Appendix A.4 and RFC 9369 Appendix A.4: every `Crypto` gives the
published Retry Integrity Tags. For the v1 vector, the valid tag is not all zeros. -/
example (crypto : Crypto) :
    crypto.retryTag .v1 15 [] (QuicSpec.ofHex "f067a5502a4262b5") (QuicSpec.ofHex "746f6b656e")
        (QuicSpec.ofHex "8394c8f03e515708") = QuicSpec.ofHex "04a265ba2eff4d829058fb3f0f2496ba" ∧
    crypto.retryTag .v1 15 [] (QuicSpec.ofHex "f067a5502a4262b5") (QuicSpec.ofHex "746f6b656e")
        (QuicSpec.ofHex "8394c8f03e515708") ≠ List.replicate 16 0 := by
  rw [crypto.retryTagAead]
  decide +kernel

example (crypto : Crypto) :
    crypto.retryTag .v2 15 [] (QuicSpec.ofHex "f067a5502a4262b5") (QuicSpec.ofHex "746f6b656e")
        (QuicSpec.ofHex "8394c8f03e515708") = QuicSpec.ofHex "c8646ce8bfe33952d955543665dcc7b6" := by
  rw [crypto.retryTagAead]
  decide +kernel

/-- RFC 9000 section 14: on an IPv4 path, a send without DF, or one the IP
layer may fragment, is not a valid handoff; on an IPv6 path DF is not
required. RFC 9000 section 9.7: on an IPv6 path where the local API cannot
set flow labels, a send without one is valid; where it can, a send without
one is not, nor is one with label zero (RFC 6437 2: an unlabeled packet), and
one with the endpoint's label is. -/
private def ipv4Path : Path := ⟨⟨[192, 0, 2, 1], 443⟩, ⟨[192, 0, 2, 2], 50000⟩⟩

private def ipv6Path : Path :=
  ⟨⟨List.replicate 15 0 ++ [1], 443⟩, ⟨List.replicate 15 0 ++ [2], 50000⟩⟩

example (crypto : Crypto) (labels : Bool) :
    ¬ UdpSendOk crypto labels ipv4Path [1] [] ⟨ipv4Path, [1], false, false, none⟩ ∧
    ¬ UdpSendOk crypto labels ipv4Path [1] [] ⟨ipv4Path, [1], true, true, none⟩ ∧
    UdpSendOk crypto false ipv6Path [1] [] ⟨ipv6Path, [1], false, false, none⟩ ∧
    ¬ UdpSendOk crypto true ipv6Path [1] [] ⟨ipv6Path, [1], false, false, none⟩ ∧
    ¬ UdpSendOk crypto true ipv6Path [1] [] ⟨ipv6Path, [1], false, false, some 0⟩ ∧
    UdpSendOk crypto true ipv6Path [1] []
      ⟨ipv6Path, [1], false, false, some (crypto.flowLabel ipv6Path [])⟩ := by
  have notDf : DontFragmentPossible ipv6Path = false := by simp [DontFragmentPossible, ipv6Path]
  have six : Ipv6Path ipv6Path = true := by simp [Ipv6Path, ipv6Path]
  refine ⟨fun ok => ?_, fun ok => ?_, ?_, fun ok => ?_, fun ok => ?_, ?_⟩
  · have := ok.2.2.2.1 (by simp [DontFragmentPossible, ipv4Path])
    exact nomatch this
  · exact nomatch ok.2.2.1
  · refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
    · simp [notDf]
    · intro _ h
      cases h
    · intro _ h
      cases h
  · exact nomatch ok.2.2.2.2.2 six rfl
  · have zero := ok.2.2.2.2.1 0 rfl
    have := crypto.flowLabelNonzero ipv6Path []
    omega
  · refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
    · simp [notDf]
    · intro _ h
      exact (Option.some.inj h).symm
    · intro _ _
      rfl

/-- RFC 9000 section 10.2.3: an application close carried as a type 0x1d
frame with a reason phrase in an Initial packet is not a valid close for an
application error; the same frame in a 1-RTT packet is. -/
private def closeDatagram (p : Packet) : Datagram := ⟨ipv4Path, List.replicate 1200 0, .known p, []⟩

private def initialPacket (v : Version) : Packet := .initial v 0 [1] [2] [] 1 0 []

private def shortPacket : Packet := .oneRtt false 0 false [1] 1 0 []

example (port : ConnectionPort) (v : Version)
    (inInitial : port.payload (initialPacket v) = some [Frame.connectionCloseApp 7 [0x78]]) :
    ¬ ContainsCloseReason port (closeDatagram (initialPacket v)) (.application 7) := by
  rintro (⟨p, mem, kind, _⟩ | ⟨p, mem, _, frames, payload, frameType, has⟩)
  · simp only [closeDatagram, Datagram.packets, List.mem_singleton] at mem
    subst mem
    exact kind
  · simp only [closeDatagram, Datagram.packets, List.mem_singleton] at mem
    subst mem
    rw [inInitial] at payload
    cases payload
    simp at has

example (port : ConnectionPort)
    (inShort : port.payload shortPacket = some [Frame.connectionCloseApp 7 [0x78]]) :
    ContainsCloseReason port (closeDatagram shortPacket) (.application 7) :=
  .inl ⟨shortPacket, List.mem_singleton_self _, trivial, _, inShort, _,
    List.mem_singleton_self _⟩

end QuicEndpointSpec
