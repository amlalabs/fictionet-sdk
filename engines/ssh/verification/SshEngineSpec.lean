import SshEngineSpec.Connection
import SshStrictKex
import ByteStream.Credit
import Admission.Erase
import Admission.Ids


/-!
## Mandatory requirements

This is the server role described below. Names without a namespace are in
`SshSpec`; names beginning `Ssh.` are the imported protocol adapter contract.
The adapter's wire duties are listed separately so that an engine transition
is not mistaken for a proof of parsing, encryption, entropy or external policy.
The protocol table gives each underlying wire requirement in detail.

| RFC section | Mandatory requirement | Existing definition |
| --- | --- | --- |
| 4253 4.2 | Send the prescribed 2.0 identification once | `Config.Valid`, `EngineStep.identify`, `ConformingRun` |
| 4253 4.2 | Preamble lines do not start SSH- | `EngineStep.preamble` |
| 4253 4.2 | Identification has CR LF, no null, printable version/software without whitespace or minus | `Codec.identificationValid`, `Ssh.Ident.SendValid`, `Ssh.identLine` |
| 4253 6, 6.4 | Initially use no compression, encryption or MAC, with zero MAC length | `initial`, `Ssh.EpochState.initial`, `Ssh.MacAlg.len` |
| 4253 6 | At least four padding bytes and enforced block/eight-byte alignment | `Ssh.SendPacket`, `Ssh.RecvPacketForm` |
| 4253 6.1 | Accept payloads through 32768 bytes and total packets through 35000 bytes | `Codec`, `Config.Valid`, `Ssh.RecvLimits`, `Ssh.RecvDirectionComplete` |
| 4253 6.2 | Compression and its selection are independent in each direction; support none | `negotiate`, `Algorithms.Valid`, `receiveNewkeys`, `sentEffects`, `Ssh.CompressOk` |
| 4253 6.3 | Encrypt all packet fields before the MAC; cipher state and selection are independent per direction | `negotiate`, `receiveNewkeys`, `sentEffects`, `Ssh.DirectionWire` |
| 4253 6.3 | Support 3des-cbc and use outer chaining | `Algorithms.Valid`, `Ssh.CipherAlg.cipher`, `Ssh.des3Enc` |
| 4253 6.4 | MAC state and selection are independent per direction; transmit MAC unencrypted at packet end | `negotiate`, `deriveMaterial`, `Ssh.DirectionWire`, `Ssh.wireOf` |
| 4253 6.4 | Support hmac-sha1 | `Algorithms.Valid` |
| 4253 6.5, 8.1, 8.2; 9142 4 | Run group1-sha1 and group14-sha1 when offered; neither is required (RFC 9142 section 4: SHOULD NOT, MAY) | `kexOf`, `groupPrime` |
| 4251 4.1 | A host with keys has an ssh-dss key | `offerValid` |
| 8332 3 | Sign RSA SHA-2 at the length of the modulus | `Interface.ServiceObligations.sign`, `Ssh.SignatureSendValid` |
| 8308 2.1, 2.2 | Offer "ext-info-s" only as a marker; a marker chosen as the method fails the exchange | `serverMarkers`, `offerValid`, `negotiate` |
| 9142 3.2.2, 4; 8268 3 | Support group14-sha256: group 14 with SHA-256 for H and the keys | `Algorithms.Valid`, `kexOf`, `Kex.hash`, `groupPrime`, `receiveDh` |
| 8332 3; 8709 | Admit rsa-sha2-256, rsa-sha2-512 and ssh-ed25519 host keys | `negotiate`, `Ssh.signingKeyAlgs` |
| 4253 6.6 | Support ssh-dss; know key type and use the matching signature identifier | `Algorithms.Valid`, `Config.hostKey`, `Crypto.sign`, `Ssh.SignatureVerifies` |
| 4253 7, 7.1 | Process the correct optimistic guess; silently discard exactly the next packet for a wrong guess | `wrongGuess`, `receiveKexinit`, `receive` |
| 4253 7, 7.1 | Run the correct exchange after a discarded guess | `receiveDh`, `EngineStep.flushTransport`, `ConformingRun` |
| 4253 7.1 | Nonempty algorithm lists contain valid names in preference order; first is the guess | `offerValid`, `Codec.messageSendValid`, `Ssh.KexInit.SendValid`, `negotiate` |
| 4253 7.1 | Generate a random cookie | `Crypto.cookie`, `Config.connection`, `Config.Valid`, `freshOffer`; `SshDraws`: `freshOffer_cookie`, `step_randomIndex`, `run_draws_increase`, `draws_distinct` |
| 4253 7.1 | Choose the first suitable common client key exchange and host key; disconnect on failure | `negotiate`, `receiveKexinit`, `offerValid` |
| 4253 7.1 | Choose first common client cipher, MAC and compression separately for both directions; disconnect on failure | `firstCommon`, `negotiate`, `receiveKexinit` |
| 4253 7.1 | first_kex_packet_follows states whether a guessed packet follows | `freshOffer`, `wrongGuess`, `receiveKexinit` |
| 4253 7.1 | From own KEXINIT to NEWKEYS send only allowed transport, negotiation and exchange messages | `duringKex`, `transportSendAllowed`, `EngineStep.flushTransport`, `maySendService` |
| 4253 7.1 | Do not send service request/accept or another KEXINIT in that interval | `duringKex`, `transportSendAllowed` |
| 4253 7.1 | Continue receiving in-flight service messages before the peer KEXINIT during rekey, up to the engine's limits (see "Deviation from RFC 4253 section 7.1") | `mayReceiveService`, `receive`, `process`, `Config.readyLimit`, `Message.held`, `readyBatchRoom`, `Config.inboxLimit`, `Config.keptLimit`, `Config.inboxPayloadLimit`, `Message.kept`, `receiveRoom` |
| 4253 7.2 | Use the exchange hash for the specified K/H/letter/session-id key derivation | `Crypto.hash`, `Kex.hash`, `deriveKey`, `deriveMaterial` |
| 4253 7.2 | Take key bytes from hash beginning; extend long keys | `deriveKey`, `extendKey` |
| 4253 7.3 | Switch send keys after sending NEWKEYS, receive keys after receiving it | `emit`, `sentEffects`, `receiveNewkeys` |
| 4253 8 | Do not send or accept DH values outside 1 through p-1 | `receiveDh`, `Crypto.exponent`, `Crypto.modPow`, `Config.Valid` |
| 4253 8 | Apply the signature to H, not its unhashed input | `receiveDh`, `exchangeFields`, `Crypto.sign` |
| 4253 9 | Respond to a new KEXINIT, preserve the server role | `receiveKexinit`, `beginExchange`, `ConformingRun` |
| 4251 9.3.2 | Rekey after 2^28 packets at the very most (SHOULD, kept as the engine's rule) | `rekeyPackets`, `rekeyDue` |
| 4344 3.1, 4251 9.3.3 | Rekey after receiving more than 2^31 packets under one set of keys | `rekeyReceived`, `rekeyDue`, `receive`, `receiveNewkeys` |
| 8308 2.2, 2.4, 2.5 | Having offered ext-info-s, accept the client's EXT_INFO right after its first NEWKEYS; ignore unrecognized extensions | `firstKexinit`, `extInfoAtNewkeys`, `placeOf`, `receiveMessage`, `process` |
| strict KEX 3.1-3.3 (companion `SshStrictKex`) | With both markers, the KEXINIT is the first packet, only KEXINIT, KEXDH_INIT, NEWKEYS and a guessed method packet until the first NEWKEYS, each once, sequences restart at every NEWKEYS | `serverMarkers`, `offerValid`, `firstKexinitRefused`, `strictRefuses`, `receiveNewkeys`, `sentEffects`, `Interface.SentWire` |
| 4251 9.3.3 (receiving) | Take no packet that would repeat a sequence number under one set of receive keys | `State.receivedUnderKeys`, `receivePacket`, `receiveNewkeys` |

| 4251 9.3.3 | Rekey before the sequence numbers wrap; never repeat a sequence number under one set of keys | `packetLimit`, `keysSpent`, `emit`, `disconnect`, `EngineStep.transportKeysSpent`, `EngineStep.serviceKeysSpent`; `SshSequences`: `run_stamps_distinct` |
| 4253 10 | Reject unsupported/forbidden services by disconnecting; otherwise send SERVICE_ACCEPT | `process`, `flushService`, `ConformingRun` |
| 4253 11.1 | Process DISCONNECT and accept/send no further protocol data | `receive`, `stop`, `disconnect`, `EngineStep` |
| 4253 11.2 | Understand and ignore IGNORE after identification | `receive` |
| 4253 11.3 | Understand DEBUG | `receive` |
| 4253 11.4 | Unrecognized messages receive FIFO UNIMPLEMENTED replies and are otherwise ignored | `process`, `receive`, `flushTransport`, `ConformingRun` |
| 4252 4, 5.2 | Never advertise none; accept it exactly when no authentication is needed | `canContinue`, `authenticate`, `authComplete` |
| 4252 5 | Requests use the prescribed fields | `Ssh.Msg.userauthRequest`, `Ssh.decodeMsg`, `Ssh.encodeMsg` |
| 4252 5 | Check user/service every request, reset accumulated state when either changes | `authenticate` |
| 4252 5 | Do not accept nonexistent users or services | `authenticate`, `Config.accounts`, `Config.serviceAvailable` |
| 4252 5 | New requests abandon prior continuation | `authenticate`, `authReply` |
| 4252 5.1 | Rejections get FAILURE, acceptance gets SUCCESS; partial flag exactly records method success | `authResult`, `authReply`, `flushService`, `ConformingRun` |
| 4252 5.1 | Complete/acknowledge a failed request before processing the next; do not fail an aborted method | `processEnabled`, `authReply`, `sentEffects`, `authenticate` |
| 4252 5.1 | Send SUCCESS only once; pass later non-authentication messages to the selected service | `process`, `sentEffects`, `activeService` |
| 4252 6 | Disconnect for numbers 80 and higher before authentication completion | `process`, `connectionMessage` |
| 4252 7 | Support publickey; check authorized key and valid signature, succeed exactly when both pass | `authenticate`, `authResult`, `Account.publicKeys`, `Crypto.verify` |
| 4252 7 | Reject unsupported algorithms; answer unsigned probes with FAILURE or matching PK_OK | `authenticate`, `Config.authAlgorithms` |
| 4252 7 | Signed request returns SUCCESS if complete or FAILURE with the correct partial flag | `authenticate`, `authResult`, `ConformingRun` |
| 4252 8 | Convert received UTF-8 passwords to local password encoding | `Config.normalizePassword`, `authenticate` |
| 4252 8 | Do not authenticate using an expired password | `authenticate` |
| 4252 9 | Verify host key belongs to named host, user login permission and signature | `authenticate`, `Config.hostKeyBelongs`, `Config.hostLoginAllowed`, `Crypto.verify` |
| 4254 4 | Respond to global requests appropriately, in request order | `answerGlobal`, `forwardResult`, `flushService`, `ConformingRun` |
| 4254 4 | Reply in order within each channel | `answerRequest`, `closeChannel`, `State.requestsIn` |
| 4254 4, 5.4 | An answer applies to the request the application was shown; a full queue waits | `requestFull`, `EngineStep.process` |
| 4254 5.1 | Unknown channel type fails with reason three | `receiveOpen` |
| 4254 5.1 | Resource shortage fails with reason four | `channelRoom`, `Config.channelLimit`, `receiveOpen` |
| 4254 5.2, 6.6 | Received data waits for the application at a held-segment bound | `bufferFull`, `Config.bufferLimit`, `EngineStep.process` |
| 4254 5.2 | Support windows through 2^32-1, never increase above it | `windowLimit`, `receiveChannel`, `EngineStep.grantWindow`, `ByteStream.Credit.grant` |
| 4254 5.2 | Advertised maximum fits receive transport; generated data fits send transport | `Config.Valid`, `Codec.channelAdvertisementFits`, `EngineStep.sendData`, `EngineStep.splitData`, `Config.DataBounds`, `splitCut` |
| 4254 5.3 | Return CLOSE on receiving CLOSE unless already sent | `receiveClose`, `closeChannel`, `flushService`, `ConformingRun` |
| 4254 6.2 | Ignore zero terminal dimensions | `Ssh.terminalDimension`, `applyRequest`, `Notice.terminal` |
| 4254 6.3.1 | X11 cookie is hexadecimal | `Codec.messageSendValid`, `Ssh.ChanReq.SendValid` |
| 4254 6.3.2 | Reject X11 opens without requested forwarding | `incomingOpenAllowed`, `receiveOpen` |
| 4254 6.5 | Prevent execution of unauthorized commands | `answerRequest`, `Config.authorizeRequest` |
| 4254 7.2 | Reject forwarded-tcpip opens without requested forwarding for that port | `incomingOpenAllowed`, `receiveOpen` |

RFC 4251 sections 5-6's boolean, mpint, name-list and identifier duties
belong to the adapter: `Ssh.pBool`, `Ssh.encBool`, `Ssh.pMpint`,
`Ssh.encMpint`, `Ssh.pNameList`, `Ssh.validAlgName`. They are enumerated
in the protocol table, including every prohibited encoding. Client-only
preamble handling, 1.99 recognition, authentication request scheduling and
password encoding are outside this server's role. Both defined DH methods
use explicit server authentication. IANA registration/assignment procedures
and ownership of private naming domains are outside endpoint behavior.
Cryptographic randomness and standards conformance of `Crypto`/`Codec`,
account normalization and policy checks are external service duties as
described in the existing interface; `Config.Valid` alone does not prove them.

## Deviation from RFC 4253 section 7.1

This engine does not meet one MUST of RFC 4253 as written. Section 7.1 says:
"during a key re-exchange, after sending a SSH_MSG_KEXINIT message, each
party MUST be prepared to process an arbitrary number of messages that may
be in-flight before receiving a SSH_MSG_KEXINIT message from the other
party."

The engine processes a bounded number, not an arbitrary one. The peer's
in-flight messages wait in one of two places, and each has its bound: the
answers they are owed wait in `State.ready`, and while processing waits for
an authentication reply to be sent, the packets themselves wait in
`State.inbox`.

### The answers

The bound is `Config.readyLimit`, 65536 by default and at most 1048576
(`Config.TableBounds`).

Why there is a bound. From our KEXINIT until our NEWKEYS no service message
may be sent (`maySendService`, the same section 7.1). The peer's in-flight
messages are still processed in that interval, and each answer they are owed
(CHANNEL_SUCCESS, CHANNEL_FAILURE, REQUEST_SUCCESS, REQUEST_FAILURE,
CHANNEL_OPEN_CONFIRMATION, CHANNEL_OPEN_FAILURE, CHANNEL_CLOSE) waits in
`State.ready`. An unbounded number of in-flight messages would need unbounded
memory for those answers.

What happens at the bound. `process` needs room for the answers one packet
can add (`readyBatchRoom`: `requestLimit + 1` entries). Without that room it
waits, the inbox fills (`receiveRoom`), and no further packet is pulled from
the stream. If the peer's KEXINIT is behind those packets, the exchange
cannot finish and nothing waiting can be sent: the connection makes no
progress until it is closed (`EngineStep.disconnect`, `transportLost`, or
the peer's timeout). No packet is dropped, answered out of order or refused
with an error at the bound.

Why a peer that follows the RFCs does not reach it. A waiting answer is a
few numbers, so the engine keeps it as a record of twelve octets
(`Message.held` is false for it) and 65536 of them take under a megabyte.
Each answer needs a packet of its own from the peer, and RFC 4253 section 6
makes a packet at least 16 octets, so the bound is reached only with more
than a megabyte of requests in flight ahead of the peer's KEXINIT.
The messages the application queues that carry byte strings (data, its own
requests and opens) are kept whole and counted separately
(`Config.heldLimit`), so they never take room from these answers.

The same bound applies outside a key exchange, where it is not a deviation:
answers leave as fast as the stream takes them.

### The packets, during authentication

The bound is `Config.inboxLimit` packets, 65536 by default and at most
1048576 (`Config.TableBounds`). Of these, at most `Config.keptLimit` (32 by
default) are kept whole (`Message.kept`), and the payload of the others is
at most `Config.inboxPayloadLimit` octets, 1048576 by default and at most
2^32 - 1 (`recordPayload`).

Why there is a bound. After a USERAUTH_REQUEST the server processes no
further packet until its reply has been sent (RFC 4252 section 5.1,
`processEnabled`, `State.auth.busy`). From our KEXINIT until our NEWKEYS
that reply cannot be sent (`maySendService`), so the peer's packets in
flight wait in `State.inbox`, unprocessed. They hold the peer's bytes, and
an unbounded number of them would need unbounded memory.

What happens at the bound. `receiveRoom` is false, and no further packet is
pulled from the stream. If the peer's KEXINIT is behind the waiting packets,
the exchange cannot finish, the reply cannot be sent and processing cannot
resume: the connection makes no progress until it is closed
(`EngineStep.disconnect`, `transportLost`, or the peer's timeout). No packet
is dropped, processed out of order or refused with an error at the bound.

Which peers reach it. A client waiting for an authentication reply may send
more requests: "The client MAY send several authentication requests without
waiting for responses from previous requests" (RFC 4252 section 5.1).
Processing reads nothing of a USERAUTH_REQUEST but the request, so the
engine keeps each as a record of 24 octets (`Message.kept` is false for it),
and 65536 of them take 1.5 MiB. For these requests the bound is reached only
with 65536 of them, or more than a megabyte of their payload, in flight ahead
of the peer's KEXINIT. Every other packet is kept whole with its payload,
since processing may hand the payload to the application
(`Notice.serviceMessage`) or keep its byte strings. In this interval a client
sends such packets only after the request that ends authentication: "Any
non-authentication messages sent by the client after the request that
resulted in SSH_MSG_USERAUTH_SUCCESS being sent MUST be passed to the
service being run on top of this protocol" (RFC 4252 section 5.1). A client
that sends more than `keptLimit` of them before it reads the reply, while we
rekey, reaches the bound.

The same bounds apply outside a key exchange, where they are not a
deviation: the reply leaves as soon as the stream takes it, and processing
resumes.
-/

namespace SshSpec

/-! # SSH server engine

INTERFACE

One instance is one SSH transport server on an ordered, reliable, full duplex byte
stream. Inputs are the peer identification, authenticated and decoded protocol messages,
transport errors, application commands, and ticks measured in elapsed milliseconds.
Outputs are FIFO queues of identification/messages for the transport adapter and
notifications for the application. `Transition` is the complete engine relation;
`ConformingRun` also requires internal work, the application's answers and its reads of
buffered data to progress (`SshReadRelease.full_wait_ends`). A disabled application command
returns `refused`, not a peer protocol error. Queue insertion commits a send; the
adapter drains in order.

Receive admission precedes ownership transfer of the next packet. When
`receiveRoom` is false, the adapter leaves the packet in the lower stream;
it does not call `receive`, reject the packet, or change a sequence number.
RFC 4253 sections 4 and 6 place this transport over an ordered byte stream.
The inbox and notice bounds do not reserve the other effects of processing.

The protocol adapter implements SshProtoSpec: Ssh.Ident,
Ssh.KexInit, Ssh.Msg, Ssh.AuthMethod, Ssh.GlobalReq, Ssh.ChanType and Ssh.ChanReq.
The local wire type names below are aliases for these types. All fields are retained.
Identification parsing, message numbers, byte encodings, frame validation, compression
and encryption belong to that adapter. Its receive events preserve the original KEXINIT
payload, including its reserved field. It supplies actual transmitted packet sizes for
rekey accounting and message-size bounds for the negotiated framing/compression,
including future rekeys of an existing channel. It accepts at least 32768 uncompressed
payload bytes and 35000 total bytes, and implements larger configured limits when needed
(RFC 4253 sections 6 and 6.1).

The adapter starts with no encryption, MAC or compression, maintains cipher, MAC and
compression contexts independently in each direction, carries them across packets, and
resets them only at that direction's NEWKEYS. It checks integrity before delivery,
computes MACs with the supplied sequence number. The engine advances sequences even for
ignored/guessed packets. NEWKEYS itself is stamped with the old epoch. It uses the new
epoch on the next packet, not when both directions have switched (RFC 4253 sections
6.2-6.4, 7.2-7.3, 9). Padding and cookies come from fresh cryptographic randomness.
`Crypto` and `Codec` are the named cryptographic and canonical serialization services,
not application-controlled verdicts. Their implementations must implement their cited
standards. Hash inputs below are typed concatenations, not a second definition of their
byte encodings.

Above the engine, account storage supplies existing users, normalized password records,
public-key authorizations and authentication plans. The host resolver and listener
service implement address scopes, allocation of available ports, and connection
authorization. The application answers pending opens, global requests and channel
requests. The engine can refuse an undecided optional request itself; progress never
depends on an application approval. It runs programs without blocking SSH,
redirects program I/O through channels, and drains data before EOF/CLOSE notifications.
Terminal-mode application only changes recognized, specified modes and preserves
unspecified defaults.

Scope is the server role of RFC 4253 sections 4, 6-11, RFC 4252 sections 4-9, and either
direction of RFC 4254 sections 4-8. Publickey is supported, password is supported as a
SHOULD, hostbased is an optional configured choice. RFC 4253's required algorithm
capabilities are explicit, independent of which algorithms local policy allows in a
particular offer. This is a specification of the assigned RFCs, not a recommendation to
enable their historical ciphers. Algorithms introduced by other RFCs need companion
method specifications; their mathematical details are not defined by these three RFCs.
SSH 1.x compatibility is excluded because its protocol is outside RFC 4253; this server
identifies as 2.0. Client-only user authentication and client host-key trust decisions
do not apply to a transport server. The X11 service retains fake-to-real cookie
mappings, verifies the fake cookie before exposing a forwarded connection to X11,
replaces it with the real cookie, and refuses mismatches. It retains mappings for
existing X11 channels after a session closes. IANA allocation duties apply to
registrants, not to an endpoint processing registered or private-use values.

MUST and SHOULD rules are premises or fixed results. MAY choices have several
transitions, including rejection of optional application features. Resource sizes are
configuration, not invented protocol limits. In particular, local refusal never
authorizes rejecting an otherwise valid received packet.

`Interface` at the end of this file states this interface in Lean. -/

/-- RFC 4251 section 5, through all three assigned RFCs. -/
abbrev Bytes := Ssh.Bytes

/-- ASCII constants in RFC 4253 sections 7 and 10, RFC 4252 sections 4-9. -/
def «name» (s : String) : Bytes := s.toUTF8.data.toList

abbrev Identification := Ssh.Ident

abbrev KexInit := Ssh.KexInit

abbrev AuthMethod := Ssh.AuthMethod

abbrev GlobalReq := Ssh.GlobalReq

abbrev ChanType := Ssh.ChanType

abbrev ChanReq := Ssh.ChanReq

abbrev Message := Ssh.Msg

/-- RFC 4253 sections 7.1, 12; RFC 4252 section 6; RFC 4254 section 9. Message numbers are
used here only for state-dependent dispatch. -/
def Message.number : Message → Nat := Ssh.msgNum

/-- RFC 4253 section 7.1: services are forbidden between our KEXINIT and our NEWKEYS; other
generic transport and method messages remain possible. -/
def duringKex (m : Message) : Bool :=
  (1 ≤ m.number && m.number ≤ 4) || (20 ≤ m.number && m.number ≤ 49)

/-- RFC 4253 sections 6.2-6.6, 8: implementation capabilities, distinct from the locally
permitted preference lists of a particular negotiation. -/
structure Algorithms where
  kex : List Bytes
  host : List Bytes
  cipher : List Bytes
  mac : List Bytes
  compression : List Bytes
  deriving Repr

/-- RFC 4253 required and recommended capabilities, with RFC 9142 section 4's required
diffie-hellman-group14-sha256; SHOULD is required here. RFC 9142 section 4 (updating
RFC 4253) makes diffie-hellman-group1-sha1 SHOULD NOT and diffie-hellman-group14-sha1
MAY, so neither is required. Offers may omit disabled algorithms: section 7.1 lists
supported (allowed). -/
def Algorithms.Valid (a : Algorithms) : Prop :=
  «name» "diffie-hellman-group14-sha256" ∈ a.kex ∧
  «name» "ssh-dss" ∈ a.host ∧ «name» "ssh-rsa" ∈ a.host ∧
  «name» "3des-cbc" ∈ a.cipher ∧ «name» "aes128-cbc" ∈ a.cipher ∧
  «name» "hmac-sha1" ∈ a.mac ∧ «name» "hmac-sha1-96" ∈ a.mac ∧
  «name» "none" ∈ a.compression

/-- RFC 4253 sections 7.1, 8: both assigned DH methods require signatures, so a usable host
key must exist for the first common DH method selected. -/
abbrev Negotiated := Ssh.Negotiated

/-- RFC 4253 section 7.1: client preference wins independently per direction. -/
def firstCommon (client server : List Bytes) : Option Bytes :=
  Ssh.chooseFirst client server

/-- RFC 4253 section 7.1: fail if any category lacks a common permitted algorithm. Language
lists are preferences that either side may ignore. The key exchange method is the
client's first name the server lists ("Iterate over client's kex algorithms, one at a
time. Choose the first algorithm that ... the server also supports"). Only the DH
methods of section 8 and RFC 9142 section 3.2.2 (`Ssh.dhGroupOf`) run here, so any
other name chosen there fails the exchange: RFC 8308 section 2.2, "If "ext-info-c" or
"ext-info-s" ends up being negotiated as a key exchange method, the parties MUST
disconnect"; a strict KEX marker is no method either. Every host-key algorithm of
`Ssh.signingKeyAlgs` can sign. -/
def negotiate (c s : KexInit) : Option Negotiated := do
  let host ← firstCommon (c.hostKeyAlgs.filter (· ∈ Ssh.signingKeyAlgs)) s.hostKeyAlgs
  let kex ← (firstCommon c.kexAlgs s.kexAlgs).filter (fun a => (Ssh.dhGroupOf a).isSome)

  let ec ← firstCommon c.encC2S s.encC2S
  let es ← firstCommon c.encS2C s.encS2C
  let mc ← firstCommon c.macC2S s.macC2S
  let ms ← firstCommon c.macS2C s.macS2C
  let cc ← firstCommon c.compC2S s.compC2S
  let cs ← firstCommon c.compS2C s.compS2C
  return ⟨kex, host, ec, es, mc, ms, cc, cs⟩

/-- RFC 4253 sections 7 and 7.1: discard exactly the packet after a wrong guess. "The
guess is considered wrong if: the kex algorithm and/or the host key algorithm is guessed
wrong (server and client have different preferred algorithm), or if any of the other
algorithms cannot be agreed upon." The client `c` guesses its first algorithms; the
server `s` prefers its own first ones. -/
def wrongGuess (c s : KexInit) : Bool :=
  c.firstKexFollows && match negotiate c s with
    | none => true
    | some _ => c.kexAlgs.head? != s.kexAlgs.head? || c.hostKeyAlgs.head? != s.hostKeyAlgs.head?

/-- RFC 4253 sections 8.1-8.2 and RFC 9142 section 3.2.2: the Diffie-Hellman methods the
server runs, each with its group and hash. -/
inductive Kex where
  | group1Sha1
  | group14Sha1
  | group14Sha256
  deriving DecidableEq, Repr

/-- The method a negotiated key exchange name names: exactly the names `Ssh.dhGroupOf`
knows (`kexOf_isSome`). -/
def kexOf (method : Bytes) : Option Kex :=
  if method = «name» "diffie-hellman-group1-sha1" then some .group1Sha1
  else if method = «name» "diffie-hellman-group14-sha1" then some .group14Sha1
  else if method = «name» "diffie-hellman-group14-sha256" then some .group14Sha256
  else none

/-- RFC 4253 sections 7.2, 8 and RFC 8268 section 3: the hash of the exchange hash H and of
the key derivation. -/
def Kex.hash : Kex → Ssh.HashAlg
  | .group1Sha1 => .sha1
  | .group14Sha1 => .sha1
  | .group14Sha256 => .sha256

/-- RFC 4253 sections 8.1-8.2: the actual fixed groups, not caller-chosen primes. Group one
is Oakley group two despite its SSH name; both group 14 methods use Oakley group 14. -/
def groupPrime : Kex → Nat
  | .group1Sha1 => Ssh.oakleyGroup2Prime
  | .group14Sha1 => Ssh.oakleyGroup14Prime
  | .group14Sha256 => Ssh.oakleyGroup14Prime

/-- The output length of a hash: 20 octets for SHA-1, 32 for SHA-256 (FIPS 180-4). -/
def hashLength : Ssh.HashAlg → Nat
  | .sha1 => 20
  | .sha256 => 32

theorem name_group1 :
    «name» "diffie-hellman-group1-sha1" = Ssh.nm "diffie-hellman-group1-sha1" := by decide

theorem name_group14 :
    «name» "diffie-hellman-group14-sha1" = Ssh.nm "diffie-hellman-group14-sha1" := by decide

theorem name_group14_sha256 :
    «name» "diffie-hellman-group14-sha256" = Ssh.nm "diffie-hellman-group14-sha256" := by decide

theorem kexOf_isSome (method : Bytes) : (kexOf method).isSome = (Ssh.dhGroupOf method).isSome := by
  unfold kexOf Ssh.dhGroupOf
  rw [name_group1, name_group14, name_group14_sha256]
  by_cases h1 : method = Ssh.nm "diffie-hellman-group1-sha1"
  · rw [ite_eq_left h1, ite_eq_left h1]; rfl
  rw [ite_eq_right h1, ite_eq_right h1]
  by_cases h2 : method = Ssh.nm "diffie-hellman-group14-sha1"
  · rw [ite_eq_left h2, ite_eq_left h2]; rfl
  rw [ite_eq_right h2, ite_eq_right h2]
  by_cases h3 : method = Ssh.nm "diffie-hellman-group14-sha256"
  · rw [ite_eq_left h3, ite_eq_left h3]; rfl
  rw [ite_eq_right h3, ite_eq_right h3]; rfl

/-- The method's group is the protocol's group for its name, with the method's hash. -/
theorem kexOf_group {method : Bytes} {m : Kex} (h : kexOf method = some m) :
    ∃ G, Ssh.dhGroupOf method = some G ∧ G.p = groupPrime m ∧ G.g = 2 ∧
      G.q = (groupPrime m - 1) / 2 ∧ G.hash = m.hash := by
  unfold kexOf at h
  unfold Ssh.dhGroupOf
  rw [name_group1, name_group14, name_group14_sha256] at h
  by_cases h1 : method = Ssh.nm "diffie-hellman-group1-sha1"
  · rw [ite_eq_left h1] at h; cases h; rw [ite_eq_left h1]; exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩
  rw [ite_eq_right h1] at h; rw [ite_eq_right h1]
  by_cases h2 : method = Ssh.nm "diffie-hellman-group14-sha1"
  · rw [ite_eq_left h2] at h; cases h; rw [ite_eq_left h2]; exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩
  rw [ite_eq_right h2] at h; rw [ite_eq_right h2]
  by_cases h3 : method = Ssh.nm "diffie-hellman-group14-sha256"
  · rw [ite_eq_left h3] at h; cases h; rw [ite_eq_left h3]; exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩
  rw [ite_eq_right h3] at h; cases h

/-- RFC 4253 sections 7.2, 8 and RFC 4252 sections 7, 9: concatenated fields are serialized
by their protocol types before hashing/signing. -/
inductive Field where
  | string (bytes : Bytes)
  | mpint (value : Int)
  | byte (value : UInt8)
  | raw (bytes : Bytes)
  deriving DecidableEq, Repr

/-- RFC 4253 sections 6.3-6.4 and 7.2: one direction's IV, encryption key and integrity key.
None algorithms have zero required key lengths. -/
structure Keys where
  iv : Bytes
  encryption : Bytes
  integrity : Bytes
  deriving DecidableEq, Repr

/-- RFC 4253 sections 7.2-7.3: material switches independently per direction. -/
structure Material where
  negotiated : Negotiated
  clientToServer : Keys
  serverToClient : Keys
  deriving DecidableEq, Repr

/-- RFC 4253 sections 6.6, 7.2, 8; RFC 4252 sections 7-9. External primitives are fixed
implementations of cryptographic standards, not unconstrained success inputs. The DH
hash is the method's (`Kex.hash`): SHA-1 in both methods of RFC 4253 section 8, SHA-256 in
diffie-hellman-group14-sha256 (RFC 9142 section 3.2.2). -/
structure Crypto where
  hash : Ssh.HashAlg → List Field → Bytes
  sign : Bytes → Bytes → Bytes → Bytes
  verify : Bytes → Bytes → List Field → Bytes → Bool
  /-- RFC 4253 section 7.1: the cookie of draw `index` of connection `connection`.
  Draws of different connections have different indices (`Config.connection`). -/
  cookie : Nat → Nat → Bytes
  /-- RFC 4254 section 6.3.1: fresh random fake cookie, already hex encoded. -/
  fakeX11Cookie : Nat → Nat → Bytes
  /-- RFC 4253 section 8: the exponent y of draw `index` of connection `connection`,
  for the group order q. -/
  exponent : Nat → Nat → Nat → Nat
  /-- RFC 4253 section 8: `base ^ exponent mod modulus`, one call to the crypto
  service. Both DH exponentiations are made through it. -/
  modPow : Nat → Nat → Nat → Nat
  modPow_eq : ∀ base exponent modulus, modPow base exponent modulus = base ^ exponent % modulus

/-- RFC 4253 sections 4.2, 7.1, 8; RFC 4254 sections 5.2, 7.1, 8. Canonical protocol
operations. Size predicates use actual adapter limits/algorithms, not a free packet
acceptance flag supplied with an input. -/
structure Codec where
  identificationBody : Identification → Bytes
  identificationValid : Identification → Bool
  kexPayload : KexInit → Bytes
  messageSendValid : Message → Bool
  encodedSize : Message → Nat
  sendPayloadLimit : Option Material → Nat
  receiveDataLimit : Nat
  boundPortData : UInt32 → Bytes
  /-- RFC 4254 section 7.1: the response data is the uint32 port that was bound. -/
  boundPortData_length : ∀ p, (boundPortData p).length = 4
  parseBoundPort : Bytes → Option UInt32
  terminalModes : Bytes → List (UInt8 × UInt32)
  /-- RFC 4254 section 8: each encoded mode is an opcode byte and a uint32
  argument, so the modes read from a string are no more than its octets. -/
  terminalModes_length : ∀ b, (terminalModes b).length ≤ b.length
  /-- RFC 4253 section 11.3 and RFC 4251 section 9.2: the text of an
  always-display DEBUG message as shown, control characters removed or
  replaced with safe sequences (so the result may be longer than the text). -/
  filterDisplay : Bytes → Bytes

/-- RFC 4253 section 6.1, RFC 4254 section 5.2: use canonical encoded
payload size and the adapter's actual payload capacity. This is not an
unconstrained permission bit that can veto a required response. -/
def Codec.sendFits (c : Codec) (material : Option Material) (message : Message) : Bool :=
  c.encodedSize message ≤ c.sendPayloadLimit material

/-- RFC 4254 section 5.2: the adapter computes the largest data field its
receive framing can carry under every permitted rekey, ordinary and extended
data included. The advertised channel maximum cannot exceed it. -/
def Codec.channelAdvertisementFits (c : Codec) (maxPacket : UInt32) : Bool :=
  maxPacket.toNat ≤ c.receiveDataLimit

/-- RFC 4253 section 7.2: append HASH(K || H || all key bytes so far). -/
def extendKey (crypto : Crypto) (alg : Ssh.HashAlg) (k : Int) (h : Bytes) : Nat → Bytes → Bytes
  | 0, acc => acc
  | n + 1, acc => extendKey crypto alg k h n
      (acc ++ crypto.hash alg [.mpint k, .raw h, .raw acc])

/-- RFC 4253 section 7.2: start with HASH(K || H || X || session_id), take the required
prefix, extending with the same hash used for the exchange ("The same hash algorithm MUST
be used in key derivation"). -/
def deriveKey (crypto : Crypto) (alg : Ssh.HashAlg) (k : Int) (h sid : Bytes) (letter : UInt8)
    (n : Nat) : Bytes :=
  (extendKey crypto alg k h n (crypto.hash alg [.mpint k, .raw h, .byte letter, .raw sid])).take n

/-- RFC 4253 section 7.2: A/C/E client to server; B/D/F server to client, with the
exchange's hash `alg`. IV and key lengths are those of RFC 4253 sections 6.3-6.4;
truncated MACs keep their full key length. `offerValid` admits only algorithms whose
lengths are known. -/
def deriveMaterial (c : Crypto) (alg : Ssh.HashAlg) (n : Negotiated) (k : Int) (h sid : Bytes) :
    Material :=
  let iv a := ((Ssh.cipherAlgOf a).map Ssh.CipherAlg.ivLen).getD 0
  let key a := ((Ssh.cipherAlgOf a).map Ssh.CipherAlg.keyLen).getD 0
  let mac a := ((Ssh.macAlgOf a).map Ssh.MacAlg.keyLen).getD 0
  ⟨n, ⟨deriveKey c alg k h sid 65 (iv n.encC2S), deriveKey c alg k h sid 67 (key n.encC2S),
      deriveKey c alg k h sid 69 (mac n.macC2S)⟩,
    ⟨deriveKey c alg k h sid 66 (iv n.encS2C), deriveKey c alg k h sid 68 (key n.encS2C),
      deriveKey c alg k h sid 70 (mac n.macS2C)⟩⟩

/-- RFC 4252 sections 5, 7-9. Account facts are application storage, not peer claims.
Passwords here are mathematical normalized records, not a required plaintext storage
implementation. -/
structure Account where
  password : Option Bytes
  expired : Bool
  publicKeys : List (Bytes × Bytes)
  privileged : Bool

/-- RFC 4253 sections 4.2, 7.1, 10; RFC 4252 sections 4-9; RFC 4254 sections 5-8. Local
choices are explicit services and authorization policies. An authentication plan is an
alternative multiset of successful methods; empty plans allow access without
authentication. Repeated methods represent an explicit requirement to authenticate
again. -/
structure Config where
  identification : Identification
  algorithms : Algorithms
  offer : Nat → KexInit
  crypto : Crypto
  /-- RFC 4253 sections 7.1 and 8: this connection's index among the server's
  connections. Every random draw is indexed by the connection and by the
  connection's own draw counter (`State.randomIndex`), so two connections never
  use the same index (`SshDraws.draws_distinct`). -/
  connection : Nat
  codec : Codec
  hostKey : Nat → Bytes → Bytes
  accounts : Bytes → Option Account
  serviceAvailable : Bytes → Bool
  transportServicePermitted : Bytes → Bool
  plans : Bytes → Bytes → List (List Bytes)
  normalizeUser : Bytes → Bytes
  normalizePassword : Bytes → Bytes
  passwordAcceptable : Bytes → Bool
  passwordChangeSupported : Bool
  hostbasedSupported : Bool
  hostKeyBelongs : Bytes → Bytes → Bytes → Bool
  hostLoginAllowed : Bytes → Bytes → Bytes → Bool
  hostAddressMatches : Bytes → Bool
  hostAddressCheckPossible : Bool
  authAlgorithms : List Bytes
  authTimeout : Nat := 600000
  maxFailures : Nat := 20
  changePrompt : Bytes
  supportedChannel : ChanType → Bool
  authorizeOpen : Bytes → ChanType → Bool
  authorizeRequest : Bytes → ChanReq → Bool
  environmentAllowed : Bytes → Bool
  privilegesDropped : Bool
  knownTerminalMode : UInt8 → Bool
  signalsSupported : Bool
  authorizeForward : Bytes → Ssh.BindScope → UInt32 → Bool
  listenerMatches : Ssh.BindScope → Bytes → Bool
  portAvailable : List (Ssh.BindScope × UInt32) → Ssh.BindScope → UInt32 → Bool
  receiveWindow : UInt32
  receiveMaxPacket : UInt32
  /-- RFC 4253 sections 4, 6 and 11.4: pending service packets. The
  previous receive rule admitted an arbitrarily long finite prefix without
  processing any packet. Stop pulling the byte stream when this queue is
  full; do not reject a valid packet or advance its sequence number.

  DEVIATION from RFC 4253 section 7.1 ("after sending a SSH_MSG_KEXINIT
  message, each party MUST be prepared to process an arbitrary number of
  messages that may be in-flight before receiving a SSH_MSG_KEXINIT message
  from the other party"): while an authentication reply waits to be sent,
  processing waits (RFC 4252 section 5.1, `processEnabled`), and during the
  exchange that reply cannot be sent (`maySendService`), so the peer's
  in-flight packets wait here. This, with `keptLimit` and
  `inboxPayloadLimit`, is the engine's limit on their number. A
  USERAUTH_REQUEST is kept as a record of 24 octets (`Message.kept` is false
  for it), and 65536 records take 1.5 MiB. The file's header, "Deviation
  from RFC 4253 section 7.1", says what happens at the limit. -/
  inboxLimit : Nat := 65536
  /-- Of the pending service packets, those kept whole with their payload
  (`Message.kept`): every message but a USERAUTH_REQUEST. Stop pulling the
  byte stream while this many wait. -/
  keptLimit : Nat := 32
  /-- The payload octets of the pending service packets that are not kept
  whole (`recordPayload`). Such a packet's record keeps parts of the packet,
  so this bounds the peer's bytes the records hold. Stop pulling the byte
  stream once they reach it. At most 2^32 - 1 (`Config.TableBounds`). -/
  inboxPayloadLimit : Nat := 1048576
  /-- RFC 4253 section 11.3: notices for the application, among them every
  DEBUG message with always_display set, which "SHOULD be displayed". Such
  a message is consumed by `receive` itself and never enters the inbox, so
  inbox admission did not bound the notices it adds
  (`SshSpec.Capacity.debug_notices_unbounded`). Stop pulling the byte
  stream while this queue is full; the application drains it. -/
  noticeLimit : Nat := 32
  /-- Pending transport replies and local generic messages. Key exchange
  has its own three reserved entries. Stop processing the inbox while this
  queue is full; receiving and sending exchange packets remain available. -/
  transportLimit : Nat := 32
  /-- Committed wire outputs waiting for the byte-stream writer. Terminal
  failure may additionally retain one farewell packet and one close. -/
  outputLimit : Nat := 32
  /-- Service messages awaiting transport. Processing or closing a channel
  reserves a reply for every pending request and its final CLOSE.

  DEVIATION from RFC 4253 section 7.1 ("after sending a SSH_MSG_KEXINIT
  message, each party MUST be prepared to process an arbitrary number of
  messages that may be in-flight before receiving a SSH_MSG_KEXINIT message
  from the other party"): this is the engine's limit on that number. The
  answers to those messages cannot be sent until the exchange ends
  (`maySendService`), so they wait here, and `process` stops when fewer than
  `requestLimit + 1` entries are free (`readyBatchRoom`). An answer is a few
  numbers (`Message.held` is false for it), so the engine keeps it as a
  record of twelve octets and the default queue takes under a megabyte. The
  file's header, "Deviation from RFC 4253 section 7.1", says what happens at
  the limit. -/
  readyLimit : Nat := 65536
  /-- Of the service messages awaiting transport, those that carry byte
  strings and are kept whole (`Message.held`): the application's data,
  requests and opens, and the replies of the authentication protocol. The
  API is busy at this bound, and `process` waits there before a
  SERVICE_REQUEST or USERAUTH_REQUEST (`heldFull`). No answer to a
  connection-protocol message counts against it, so a full bound never stops
  the processing of RFC 4253 section 7.1's in-flight messages. -/
  heldLimit : Nat := 64
  /-- RFC 4254 section 4 and engine policy: pending global decisions and
  our own global calls. Our API is busy at its bound.
  At capacity processing waits for the application's oldest decision
  (`requestFull`), so every answer applies to the request it was shown.
  Trusted configuration does not consume this capacity. -/
  globalLimit : Nat := 32
  /-- RFC 4254 sections 4, 5.4: undecided requests per channel. At
  capacity processing waits for the application's oldest decision on that
  channel (`requestFull`). -/
  requestLimit : Nat := 32
  /-- RFC 4254 section 5.1: channels and pending opens held together, in
  either direction. A peer CHANNEL_OPEN beyond it fails with
  SSH_OPEN_RESOURCE_SHORTAGE (4); a local open is refused by the API.
  Previously only the uint32 number space bounded a peer's undecided opens,
  and every later lookup walks this table. -/
  channelLimit : Nat := 32
  /-- RFC 4254 sections 5.2 and 6.6: received data segments held per
  channel. The window bounds their bytes, not their count, so one-byte
  packets could each pin a segment. Processing waits while the oldest
  packet is data for a channel holding this many; reading frees them. -/
  bufferLimit : Nat := 32

/-- RFC 8308 section 2.1 and strict KEX section 3.1: the names a server lists in
kex_algorithms that are not key exchange methods: its extension indicator "ext-info-s",
and its strict KEX markers "kex-strict-s" and the pre-standard
"kex-strict-s-v00@openssh.com". RFC 8308 section 2.2: "Implementations MUST NOT send an
incorrect indicator name for their role", so the client's names are not among them. -/
def serverMarkers : List Bytes := [Ssh.extInfoServer, Ssh.strictServer, Ssh.strictServerV00]

/-- RFC 4253 sections 6.2-6.6, 7.1, 8 and RFC 4252 sections 4, 7-8. Fresh random cookies are
16 bytes; random y is in (0,q). The SHA-1 output length is fixed. The source of entropy
must provide independent unpredictable draws. This length/range contract does not
purport to prove randomness. A kex_algorithms name is a DH method this server runs or one
of its markers (`serverMarkers`: RFC 8308 section 2.1 "MUST add ... "ext-info-s"" to
implement extension negotiation; strict KEX section 3.1 "SHOULD offer both the standard and
pre-standard names"). RFC 4251 section 4.1: "If a host has keys at all, it MUST have at
least one key that uses each REQUIRED public key algorithm (DSS [FIPS-186-2])"; a valid
offer names a host key, so the host has an "ssh-dss" key in every epoch. -/
def offerValid (c : Config) (epoch : Nat) : Prop :=
  let k := c.offer epoch
  k.kexAlgs ≠ [] ∧ k.hostKeyAlgs ≠ [] ∧
  k.encC2S ≠ [] ∧ k.encS2C ≠ [] ∧
  k.macC2S ≠ [] ∧ k.macS2C ≠ [] ∧
  k.compC2S ≠ [] ∧ k.compS2C ≠ [] ∧
  (∀ a ∈ k.kexAlgs, a ∈ c.algorithms.kex ∧
    ((Ssh.dhGroupOf a).isSome = true ∨ a ∈ serverMarkers)) ∧
  (∀ a ∈ k.hostKeyAlgs, a ∈ c.algorithms.host ∧ a ∈ Ssh.signingKeyAlgs ∧ c.hostKey epoch a ≠ []) ∧
  (∀ a ∈ k.encC2S ++ k.encS2C, a ∈ c.algorithms.cipher ∧ (Ssh.cipherAlgOf a).isSome = true) ∧
  (∀ a ∈ k.macC2S ++ k.macS2C, a ∈ c.algorithms.mac ∧ (Ssh.macAlgOf a).isSome = true) ∧
  (∀ a ∈ k.compC2S ++ k.compS2C, a ∈ c.algorithms.compression ∧ (a = «name» "none" ∨ a = «name» "zlib")) ∧
  c.hostKey epoch («name» "ssh-dss") ≠ []

/-- The documented maximum of every table limit, 2^20 entries. Each limit
sizes a table the engine lays out once, one slot per entry, so a limit
the machine cannot address is not a configuration. Trusted growth the
spec does not bound (a channel's requests awaiting the peer's reply, the
forwardings) has no such limit. The engine counts a waiting record's
payload in 32 bits, so `inboxPayloadLimit` is at most 2^32 - 1. -/
def Config.TableBounds (c : Config) : Prop :=
  c.inboxLimit ≤ 1048576 ∧ c.noticeLimit ≤ 1048576 ∧ c.transportLimit ≤ 1048576 ∧
  c.outputLimit ≤ 1048576 ∧ c.readyLimit ≤ 1048576 ∧ c.globalLimit ≤ 1048576 ∧
  c.requestLimit ≤ 1048576 ∧ c.channelLimit ≤ 1048576 ∧ c.bufferLimit ≤ 1048576 ∧
  c.heldLimit ≤ 1048576 ∧ c.keptLimit ≤ 1048576 ∧ c.inboxPayloadLimit ≤ 4294967295

/-- RFC 4254 section 5.2: a data message, ordinary (`none`) or extended with its code. -/
def dataMsg (peer : UInt32) (kind : Option UInt32) (bytes : Bytes) : Message :=
  match kind with
  | none => .channelData peer bytes
  | some code => .channelExtendedData peer code bytes

/-- RFC 4254 section 5.2: CHANNEL_DATA is a byte, the recipient and the data string
(9 octets besides the data); CHANNEL_EXTENDED_DATA adds the code (13). So a data
message encodes in at most its data length plus 13 octets. The data is any string, so
whether a data message may be sent does not depend on where its data is cut: both
nonempty pieces of sendable data cut strictly inside it are sendable (owner decision 7:
the cut of `splitData`). -/
def Config.DataBounds (c : Config) : Prop :=
  (∀ peer kind bytes, c.codec.encodedSize (dataMsg peer kind bytes) ≤ bytes.length + 13) ∧
  (∀ peer kind bytes, c.codec.messageSendValid (dataMsg peer kind bytes) = true → ∀ n,
    0 < n → n < bytes.length →
    c.codec.messageSendValid (dataMsg peer kind (bytes.take n)) = true ∧
    c.codec.messageSendValid (dataMsg peer kind (bytes.drop n)) = true)

/-- RFC 4254 section 5.2, RFC 4253 section 6.1 (owner decision 7): where data that no
longer fits the payload limit is cut, the largest data field the limit carries for any
data message by `Config.DataBounds`. -/
def splitCut (c : Config) (material : Option Material) : Nat :=
  c.codec.sendPayloadLimit material - 13

/-- RFC 4253 sections 4.2, 6-9, RFC 4252 sections 4-9, RFC 4254 section 5.2: every epoch has
a valid allowed offer; algorithms and host keys may change at rekey, while receive
advertisements remain valid for live channels. The normalization functions implement RFC
4252 section 8's conversion to the local password encoding and RFC 4013 normalization at
the storage boundary. RFC 4254 sections 5.1, 5.2 and 6.6: room for at least one channel and
one received segment, so a local open and a data packet can each be taken. RFC 4254 section
5.2: data encodes in at most its length plus 13 octets (`Config.DataBounds`), so the
`splitCut` prefix of data fits every payload limit. Room for at least one message kept
whole (`Config.heldLimit`), so SERVICE_ACCEPT and an authentication reply can be queued.
Room for at least one received packet kept whole and some records' payload
(`Config.keptLimit`, `Config.inboxPayloadLimit`), so a packet can be received. -/
def Config.Valid (c : Config) : Prop :=
  c.algorithms.Valid ∧ c.codec.identificationValid c.identification = true ∧
  c.identification.proto = «name» "2.0" ∧ (∀ epoch, offerValid c epoch) ∧
  (∀ i, (c.crypto.cookie c.connection i).length = 16) ∧
  (∀ i q, 1 < q → 0 < c.crypto.exponent c.connection i q ∧ c.crypto.exponent c.connection i q < q) ∧
  (∀ alg fields, (c.crypto.hash alg fields).length = hashLength alg) ∧
  (∀ material, 32768 ≤ c.codec.sendPayloadLimit material) ∧
  (∀ epoch i, c.codec.messageSendValid (.kexinit
    { c.offer epoch with cookie := c.crypto.cookie c.connection i, firstKexFollows := false, reserved := 0 }) = true) ∧
  c.codec.messageSendValid (.userauthPasswdChangereq c.changePrompt []) = true ∧
  c.codec.encodedSize (.userauthPasswdChangereq c.changePrompt []) ≤ 32768 ∧
  c.codec.channelAdvertisementFits c.receiveMaxPacket = true ∧
  (∀ user account, c.accounts user = some account → account.expired = true →
    c.passwordChangeSupported = true) ∧
  (∀ u s plan, plan ∈ c.plans u s → «name» "none" ∉ plan ∧
    ∀ m ∈ plan, m = «name» "publickey" ∨ m = «name» "password" ∨
      (m = «name» "hostbased" ∧ c.hostbasedSupported = true)) ∧
  0 < c.inboxLimit ∧ 0 < c.noticeLimit ∧ 0 < c.transportLimit ∧ 0 < c.outputLimit ∧
  c.requestLimit + 1 ≤ c.readyLimit ∧ 0 < c.heldLimit ∧ 0 < c.keptLimit ∧ 0 < c.inboxPayloadLimit ∧
  0 < c.channelLimit ∧ 0 < c.bufferLimit ∧ c.TableBounds ∧ c.DataBounds

/-- Owner decision 7: under a valid configuration the `splitCut` prefix of any data fits
every payload limit, so a cut always sends something (at least 32755 octets). -/
theorem Config.Valid.split_fits {c : Config} (valid : c.Valid) (material : Option Material)
    (peer : UInt32) (kind : Option UInt32) (bytes : Bytes) :
    c.codec.sendFits material (dataMsg peer kind (bytes.take (splitCut c material))) = true ∧
      32755 ≤ splitCut c material := by
  obtain ⟨_, _, _, _, _, _, _, limit, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, size⟩ := valid
  have l := limit material
  have e := size.1 peer kind (bytes.take (splitCut c material))
  have t : (bytes.take (splitCut c material)).length ≤ splitCut c material := by simp
  unfold Codec.sendFits splitCut at *
  constructor
  · simp only [decide_eq_true_eq]; omega
  · omega

/-- Owner decision 7: data that does not fit whole is longer than the cut, so the
`splitCut` prefix is a strict prefix. -/
theorem Config.Valid.cut_lt {c : Config} (valid : c.Valid) (material : Option Material)
    (peer : UInt32) (kind : Option UInt32) (bytes : Bytes)
    (nofit : c.codec.sendFits material (dataMsg peer kind bytes) = false) :
    splitCut c material < bytes.length := by
  obtain ⟨_, _, _, _, _, _, _, limit, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, size⟩ := valid
  have l := limit material
  have e := size.1 peer kind bytes
  unfold Codec.sendFits at nofit
  unfold splitCut
  simp only [decide_eq_false_iff_not, Nat.not_le] at nofit
  omega

/-- Owner decision 7: both pieces of sendable data cut strictly inside it are sendable. -/
theorem Config.Valid.cut_valid {c : Config} (valid : c.Valid) {peer : UInt32}
    {kind : Option UInt32} {bytes : Bytes}
    (ok : c.codec.messageSendValid (dataMsg peer kind bytes) = true) (n : Nat)
    (pos : 0 < n) (inside : n < bytes.length) :
    c.codec.messageSendValid (dataMsg peer kind (bytes.take n)) = true ∧
      c.codec.messageSendValid (dataMsg peer kind (bytes.drop n)) = true := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, size⟩ := valid
  exact size.2 peer kind bytes ok n pos inside

/-- RFC 4253 sections 7.1-7.3, 8-9: one active exchange; old keys remain active until each
direction's NEWKEYS. Local roles never change. -/
structure Exchange where
  own : KexInit
  ownSent : Bool := false
  peer : Option KexInit := none
  peerPayload : Bytes := []
  negotiated : Option Negotiated := none
  skipNext : Bool := false
  material : Option Material := none
  replySent : Bool := false
  pendingDh : Option Int := none
  sentNewkeys : Bool := false
  receivedNewkeys : Bool := false
  deriving Repr

/-- RFC 4252 section 5: completed methods belong to one exact user/service pair. A
continuation has already produced its method-specific response. -/
structure Authentication where
  user : Bytes := []
  service : Bytes := []
  completed : List Bytes := []
  busy : Bool := false
  continuation : Bool := false
  accepted : Bool := false
  failures : Nat := 0
  deriving Repr

/-- RFC 4254 sections 5.1-5.4, 6: channel state and actual buffered bytes. Windows are Nat
arithmetic checked against uint32 bounds, never wrapping. `localSession` means this
endpoint originated the session, not transport role. -/
structure Channel where
  localId : UInt32
  peer : UInt32
  kind : ChanType
  localSession : Bool
  confirmed : Bool := false
  sendWindow : Nat
  receiveWindow : Nat
  peerMax : UInt32
  ownMax : UInt32
  sentEof : Bool := false
  receivedEof : Bool := false
  sentClose : Bool := false
  receivedClose : Bool := false
  closing : Bool := false
  eofDelivered : Bool := false
  buffered : List (Option UInt32 × Bytes) := []
  started : Bool := false
  x11 : Option Bool := none
  x11Used : Bool := false
  exitReported : Bool := false
  localFlow : Bool := false
  deriving Repr

/-- RFC 4254 sections 4, 5.4: replies are FIFO globally or per channel. -/
structure PendingGlobal where
  wantReply : Bool
  request : GlobalReq
  deriving Repr

/-- RFC 4254 sections 5.1, 5.4: pending application decisions. -/
structure PendingRequest where
  wantReply : Bool
  request : ChanReq
  deriving Repr

/-- RFC 4254 sections 5.1, 7.2: opens in either direction reserve numbers. -/
structure Opening where
  localId : UInt32
  peer : Option UInt32
  window : UInt32
  maxPacket : UInt32
  kind : ChanType
  sent : Bool := false
  deriving Repr

/-- RFC 4254 section 7.1: granted local listeners and requested remote binds. -/
structure Forward where
  address : Bytes
  port : UInt32
  deriving DecidableEq, Repr

/-- RFC 4253 sections 6.4, 7.3: immutable send stamp, selected before NEWKEYS. -/
structure Packet where
  message : Message
  sequence : UInt32
  epoch : Nat
  material : Option Material
  deriving Repr

/-- RFC 4253 section 4.2 and sections 6-11: adapter output queue. -/
inductive TransportOutput where
  | identification (value : Identification)
  | preamble (text : Bytes)
  | packet (value : Packet)
  | close
  deriving Repr

/-- RFC 4252 sections 5, 8; RFC 4254 sections 4-8. Notifications carry complete values.
Terminal dimensions preserve the units of the chosen axis. -/
inductive Notice where
  | authenticated (user service : Bytes)
  | serviceStarted (service : Bytes)
  | serviceMessage (service : Bytes) (payload : Bytes)
  | x11Cookie (session : UInt32) (protocol fake real : Bytes)
  | global (request : GlobalReq)
  | openRequested (localId : UInt32) (kind : ChanType)
  | opened (localId : UInt32)
  | openFailed (localId reason : UInt32)
  | request (localId : UInt32) (value : ChanReq)
  | requestResult (localId : UInt32) (value : ChanReq) (accepted : Bool)
  | globalResult (value : GlobalReq) (accepted : Bool) (data : Bytes)
  | data (localId : UInt32) (kind : Option UInt32) (bytes : Bytes)
  | eof (localId : UInt32)
  | closed (localId : UInt32)
  | terminal (localId : UInt32) (width height : Option Ssh.TerminalDimension)
      (modes : List (UInt8 × UInt32))
  | display (text : Bytes)
  | disconnected (reason : UInt32)
  | refused
  deriving Repr

/-- RFC 4253 sections 6.4, 7.1: receipt preserves the adapter's original
payload; it is not a second, independently supplied KEXINIT transcript. -/
structure Received where
  message : Message
  payload : Bytes
  deriving Repr

/-- RFC 8308 sections 2.2 and 2.4: whether the client may send SSH_MSG_EXT_INFO, and
whether the next packet is the one where it may. "If a client sends SSH_MSG_EXT_INFO, it
MUST send it as the next packet following the client's first SSH_MSG_NEWKEYS message to
the server." -/
inductive ExtInfo where
  /-- Our first KEXINIT did not list "ext-info-s". -/
  | notOffered
  /-- It did; the client's first NEWKEYS is still to come. -/
  | offered
  /-- The next packet is the one after the client's first NEWKEYS. -/
  | next
  /-- That packet has arrived. -/
  | past
  deriving DecidableEq, Repr

/-- RFC 8308 section 2.4: the place after a packet received at `e`. -/
def extInfoAfter : ExtInfo → ExtInfo
  | .next => .past
  | e => e

/-- RFC 8308 section 2.4: the client's first NEWKEYS makes its next packet the place of its
EXT_INFO. -/
def extInfoAtNewkeys : ExtInfo → ExtInfo
  | .offered => .next
  | e => e

/-- RFC 8308 section 2.4: whether a received message came where the client's EXT_INFO
may. -/
inductive Place where
  | extInfo
  | other
  deriving DecidableEq, Repr

/-- RFC 8308 sections 2.3, 2.4: message number 7 at the place of the client's EXT_INFO is
its EXT_INFO. -/
def placeOf (e : ExtInfo) (n : Nat) : Place :=
  match e with
  | .next => if n = 7 then .extInfo else .other
  | _ => .other

/-- RFC 4253 sections 7.1, 7.3: remember whether service traffic was legal when received;
buffering during a local rekey cannot turn it into an error. RFC 8308 section 2.4: and
whether it came as the client's EXT_INFO. -/
structure Inbound where
  packet : Received
  sequence : UInt32
  serviceAllowed : Bool
  place : Place
  deriving Repr

/-- RFC 4253 sections 4, 6-11; RFC 4252 sections 4-9; RFC 4254 sections 4-8. Ready messages
await send permission. Transport replies can bypass blocked higher-layer output during
kex. Channel request queues are per local number. -/
structure State where
  closed : Bool := false
  identificationSent : Bool := false
  peerIdentification : Option Identification := none
  exchange : Option Exchange := none
  sessionId : Option Bytes := none
  receiveMaterial : Option Material := none
  sendMaterial : Option Material := none
  receiveEpoch : Nat := 0
  sendEpoch : Nat := 0
  receiveSequence : UInt32 := 0
  sendSequence : UInt32 := 0
  randomIndex : Nat := 0
  now : Nat := 0
  keySince : Nat := 0
  transmitted : Nat := 0
  /-- RFC 4251 section 9.3.3: packets stamped under the current sending keys. -/
  sentUnderKeys : Nat := 0
  /-- RFC 4344 section 3.1: the receive sequence number of the first packet under the
  current receive keys; `receiveSequence - receiveKeysAt` packets were received under
  them. -/
  receiveKeysAt : UInt32 := 0
  /-- RFC 4251 section 9.3.3: packets taken under the current receive keys. -/
  receivedUnderKeys : Nat := 0
  /-- Strict KEX (`SshStrictKex`), fixed by the first KEXINITs. -/
  strict : Ssh.Strict := .off
  /-- RFC 8308 section 2.4: where the client's EXT_INFO may arrive. -/
  extInfo : ExtInfo := .notOffered
  unaccounted : Option Nat := none
  service : Option Bytes := none
  auth : Authentication := {}
  accounts : Bytes → Option Account
  channels : List Channel := []
  openings : List Opening := []
  localForwards : List Forward := []
  remoteForwards : List Forward := []
  globalIn : List PendingGlobal := []
  globalOut : List PendingGlobal := []
  requestsIn : UInt32 → List PendingRequest := fun _ => []
  requestsOut : UInt32 → List PendingRequest := fun _ => []
  inbox : List Inbound := []
  transportReady : List Message := []
  ready : List Message := []
  output : List TransportOutput := []
  notices : List Notice := []

/-- RFC 4253 sections 4.2, 6.4: start at zero with initial none contexts; the identification
send is an engine action, permitting server preambles. -/
def initial (c : Config) : State := { accounts := c.accounts }

/-- RFC 4253 section 7.1: fresh cookie, configured preference lists, zero reserved, no
guessed server DH packet (the server needs the client's e). -/
def freshOffer (c : Config) (s : State) : KexInit :=
  { c.offer s.sendEpoch with cookie := c.crypto.cookie c.connection s.randomIndex, firstKexFollows := false, reserved := 0 }

/-- RFC 4253 sections 7.1, 9: either initial exchange or local rekey. -/
def beginExchange (c : Config) (s : State) : State :=
  let k := freshOffer c s
  { s with
    exchange := some { own := k },
    randomIndex := s.randomIndex + 1,
    transportReady := s.transportReady ++ [.kexinit k]
  }

/-- RFC 4251 section 9.3.2: "rekeying SHOULD happen after 2**28 packets at the very most". -/
def rekeyPackets : Nat := 2 ^ 28

/-- RFC 4251 section 9.3.3: "peers MUST rekey before a wrap of the sequence numbers". The
packets one set of sending keys may stamp: the next would repeat a sequence number under
them, since the sequence wraps after 2^32 packets and rekeying never resets it (RFC 4253
section 6.4). -/
def packetLimit : Nat := 2 ^ 32

/-- RFC 4344 section 3.1: "the preferred way to do this is to rekey after receiving more
than 2**31 packets since the last rekey operation"; RFC 4251 section 9.3.3: "peers MUST
rekey before a wrap of the sequence numbers". -/
def rekeyReceived : UInt32 := 2147483648

/-- RFC 4253 section 9, RFC 4251 sections 9.3.2, 9.3.3, RFC 4344 section 3.1: after a
gigabyte, an hour or 2^28 packets sent, or more than 2^31 packets received, under one set
of keys, initiate as soon as there is no active exchange. Rekeying does not clear channels
or authentication. -/
def rekeyDue (s : State) : Bool :=
  s.sendMaterial.isSome && (1073741824 ≤ s.transmitted || rekeyPackets ≤ s.sentUnderKeys ||
    rekeyReceived < s.receiveSequence - s.receiveKeysAt || 3600000 ≤ s.now - s.keySince)

/-- RFC 4251 section 9.3.3: only the last sequence number under the current sending keys is
left. It is kept for the DISCONNECT that ends a connection whose peer did not complete the
exchange in time (`EngineStep.transportKeysSpent`, `EngineStep.serviceKeysSpent`). -/
def keysSpent (s : State) : Bool := packetLimit ≤ s.sentUnderKeys + 1

/-- RFC 4253 sections 7.1, 7.3, 9: send and receive gates are independent. -/
def maySendService (s : State) : Bool :=
  s.sendMaterial.isSome && match s.exchange with
    | none => true
    | some x => !x.ownSent || x.sentNewkeys

/-- RFC 4253 section 7.1: arbitrary service packets may cross our KEXINIT until the peer's
KEXINIT; after their NEWKEYS service traffic is legal again. -/
def mayReceiveService (s : State) : Bool :=
  s.receiveMaterial.isSome && match s.exchange with
    | none => true
    | some x => x.peer.isNone || x.receivedNewkeys

/-- RFC 4253 section 10, RFC 4252 section 5.3: a service is started either directly with
explicit local permission, or after USERAUTH_SUCCESS. -/
def activeService (s : State) : Option Bytes :=
  if s.auth.accepted then some s.auth.service
  else if s.service = some («name» "ssh-userauth") then none else s.service

/-- RFC 4254 section 4: this endpoint may use the connection protocol only after it has
actually started, whether authentication is required or waived by the service's
configured authorization policy. -/
def connectionActive (s : State) : Bool := activeService s == some («name» "ssh-connection")

/-- RFC 4253 section 11.1: cease protocol processing and arrange stream close. Previously
committed output stays ordered; unsent work is canceled. -/
def stop (s : State) (reason : UInt32) : State :=
  { s with
    closed := true,
    inbox := [],
    ready := [],
    transportReady := [],
    output := s.output ++ [.close],
    notices := s.notices ++ [.disconnected reason]
  }

/-- RFC 4253 sections 6.4, 7.3: append a packet under current outgoing keys. UInt32 addition
wraps exactly after 2^32 packets; rekey never resets it. Every caller stamps only while
`sentUnderKeys < packetLimit` (RFC 4251 section 9.3.3). -/
def emit (s : State) (m : Message) : State :=
  { s with
    sendSequence := s.sendSequence + 1,
    sentUnderKeys := s.sentUnderKeys + 1,
    unaccounted := some s.sendEpoch,
    output := s.output ++ [.packet ⟨m, s.sendSequence, s.sendEpoch, s.sendMaterial⟩]
  }

/-- RFC 4253 sections 10, 11.1: an explicit farewell is supported. It is stamped only while
a sequence number is left under the current keys (RFC 4251 section 9.3.3). -/
def disconnect (s : State) (reason : UInt32) : State :=
  stop (if s.identificationSent && decide (s.sentUnderKeys < packetLimit) then
    emit s (.disconnect reason [] []) else s) reason

/-- Strict KEX section 3.1 and RFC 8308 section 2.1: the markers count only in the first
KEXINIT of each side. On the first exchange (no session identifier yet), strict KEX is on
by `Ssh.strictOf` of the peer's and our kex_algorithms, and the client's EXT_INFO may come
if our KEXINIT listed "ext-info-s". -/
def firstKexinit (s : State) (peer : KexInit) : State :=
  match s.exchange with
  | none => s
  | some x =>
    { s with
      strict := Ssh.strictOf peer.kexAlgs x.own.kexAlgs,
      extInfo := if x.own.kexAlgs.contains («name» "ext-info-s") then .offered else .notOffered }

/-- Strict KEX sections 3.1, 3.2: on the first exchange, take the markers
(`firstKexinit`); with strict KEX on, the peer's KEXINIT must have been the first packet
received ("implementations MUST verify that the SSH_MSG_KEXINIT was the first message
received from the peer"). The result says whether the KEXINIT is refused. -/
def firstKexinitRefused (s : State) (peer : KexInit) : Bool × State :=
  if s.sessionId.isSome then (false, s) else
  let s := firstKexinit s peer
  match s.strict with
  | .off => (false, s)
  | .on => (s.receiveSequence != 1, s)

/-- The markers of the first KEXINITs change only the strict flag and the place of the
client's EXT_INFO. -/
theorem firstKexinitRefused_state (s : State) (peer : KexInit) :
    ∃ st e, (firstKexinitRefused s peer).2 = { s with strict := st, extInfo := e } := by
  have first : ∃ st e, firstKexinit s peer = { s with strict := st, extInfo := e } := by
    unfold firstKexinit
    split
    · exact ⟨s.strict, s.extInfo, rfl⟩
    · exact ⟨_, _, rfl⟩
  obtain ⟨st, e, h⟩ := first
  unfold firstKexinitRefused
  split
  · exact ⟨s.strict, s.extInfo, rfl⟩
  · dsimp only
    rw [h]
    exact ⟨st, e, by cases st <;> rfl⟩

section FirstKexinit
variable (s : State) (peer : KexInit)
@[simp] theorem firstKexinitRefused_exchange :
    (firstKexinitRefused s peer).2.exchange = s.exchange := by
  obtain ⟨_, _, h⟩ := firstKexinitRefused_state s peer; rw [h]
@[simp] theorem firstKexinitRefused_closed :
    (firstKexinitRefused s peer).2.closed = s.closed := by
  obtain ⟨_, _, h⟩ := firstKexinitRefused_state s peer; rw [h]
@[simp] theorem firstKexinitRefused_inbox :
    (firstKexinitRefused s peer).2.inbox = s.inbox := by
  obtain ⟨_, _, h⟩ := firstKexinitRefused_state s peer; rw [h]
@[simp] theorem firstKexinitRefused_notices :
    (firstKexinitRefused s peer).2.notices = s.notices := by
  obtain ⟨_, _, h⟩ := firstKexinitRefused_state s peer; rw [h]
@[simp] theorem firstKexinitRefused_output :
    (firstKexinitRefused s peer).2.output = s.output := by
  obtain ⟨_, _, h⟩ := firstKexinitRefused_state s peer; rw [h]
@[simp] theorem firstKexinitRefused_transportReady :
    (firstKexinitRefused s peer).2.transportReady = s.transportReady := by
  obtain ⟨_, _, h⟩ := firstKexinitRefused_state s peer; rw [h]
@[simp] theorem firstKexinitRefused_ready :
    (firstKexinitRefused s peer).2.ready = s.ready := by
  obtain ⟨_, _, h⟩ := firstKexinitRefused_state s peer; rw [h]
@[simp] theorem firstKexinitRefused_randomIndex :
    (firstKexinitRefused s peer).2.randomIndex = s.randomIndex := by
  obtain ⟨_, _, h⟩ := firstKexinitRefused_state s peer; rw [h]
@[simp] theorem firstKexinitRefused_receiveEpoch :
    (firstKexinitRefused s peer).2.receiveEpoch = s.receiveEpoch := by
  obtain ⟨_, _, h⟩ := firstKexinitRefused_state s peer; rw [h]
@[simp] theorem firstKexinitRefused_receiveMaterial :
    (firstKexinitRefused s peer).2.receiveMaterial = s.receiveMaterial := by
  obtain ⟨_, _, h⟩ := firstKexinitRefused_state s peer; rw [h]
@[simp] theorem firstKexinitRefused_sendMaterial :
    (firstKexinitRefused s peer).2.sendMaterial = s.sendMaterial := by
  obtain ⟨_, _, h⟩ := firstKexinitRefused_state s peer; rw [h]
@[simp] theorem firstKexinitRefused_sendSequence :
    (firstKexinitRefused s peer).2.sendSequence = s.sendSequence := by
  obtain ⟨_, _, h⟩ := firstKexinitRefused_state s peer; rw [h]
@[simp] theorem firstKexinitRefused_sendEpoch :
    (firstKexinitRefused s peer).2.sendEpoch = s.sendEpoch := by
  obtain ⟨_, _, h⟩ := firstKexinitRefused_state s peer; rw [h]
@[simp] theorem firstKexinitRefused_sentUnderKeys :
    (firstKexinitRefused s peer).2.sentUnderKeys = s.sentUnderKeys := by
  obtain ⟨_, _, h⟩ := firstKexinitRefused_state s peer; rw [h]
@[simp] theorem firstKexinitRefused_globalIn :
    (firstKexinitRefused s peer).2.globalIn = s.globalIn := by
  obtain ⟨_, _, h⟩ := firstKexinitRefused_state s peer; rw [h]
@[simp] theorem firstKexinitRefused_channels :
    (firstKexinitRefused s peer).2.channels = s.channels := by
  obtain ⟨_, _, h⟩ := firstKexinitRefused_state s peer; rw [h]
@[simp] theorem firstKexinitRefused_openings :
    (firstKexinitRefused s peer).2.openings = s.openings := by
  obtain ⟨_, _, h⟩ := firstKexinitRefused_state s peer; rw [h]
@[simp] theorem firstKexinitRefused_receiveSequence :
    (firstKexinitRefused s peer).2.receiveSequence = s.receiveSequence := by
  obtain ⟨_, _, h⟩ := firstKexinitRefused_state s peer; rw [h]
@[simp] theorem firstKexinitRefused_sessionId :
    (firstKexinitRefused s peer).2.sessionId = s.sessionId := by
  obtain ⟨_, _, h⟩ := firstKexinitRefused_state s peer; rw [h]
@[simp] theorem firstKexinitRefused_peerIdentification :
    (firstKexinitRefused s peer).2.peerIdentification = s.peerIdentification := by
  obtain ⟨_, _, h⟩ := firstKexinitRefused_state s peer; rw [h]
@[simp] theorem firstKexinitRefused_identificationSent :
    (firstKexinitRefused s peer).2.identificationSent = s.identificationSent := by
  obtain ⟨_, _, h⟩ := firstKexinitRefused_state s peer; rw [h]
@[simp] theorem firstKexinitRefused_auth :
    (firstKexinitRefused s peer).2.auth = s.auth := by
  obtain ⟨_, _, h⟩ := firstKexinitRefused_state s peer; rw [h]
@[simp] theorem firstKexinitRefused_service :
    (firstKexinitRefused s peer).2.service = s.service := by
  obtain ⟨_, _, h⟩ := firstKexinitRefused_state s peer; rw [h]
@[simp] theorem firstKexinitRefused_unaccounted :
    (firstKexinitRefused s peer).2.unaccounted = s.unaccounted := by
  obtain ⟨_, _, h⟩ := firstKexinitRefused_state s peer; rw [h]
@[simp] theorem firstKexinitRefused_globalOut :
    (firstKexinitRefused s peer).2.globalOut = s.globalOut := by
  obtain ⟨_, _, h⟩ := firstKexinitRefused_state s peer; rw [h]
@[simp] theorem firstKexinitRefused_localForwards :
    (firstKexinitRefused s peer).2.localForwards = s.localForwards := by
  obtain ⟨_, _, h⟩ := firstKexinitRefused_state s peer; rw [h]
@[simp] theorem firstKexinitRefused_remoteForwards :
    (firstKexinitRefused s peer).2.remoteForwards = s.remoteForwards := by
  obtain ⟨_, _, h⟩ := firstKexinitRefused_state s peer; rw [h]
@[simp] theorem firstKexinitRefused_requestsIn :
    (firstKexinitRefused s peer).2.requestsIn = s.requestsIn := by
  obtain ⟨_, _, h⟩ := firstKexinitRefused_state s peer; rw [h]
@[simp] theorem firstKexinitRefused_requestsOut :
    (firstKexinitRefused s peer).2.requestsOut = s.requestsOut := by
  obtain ⟨_, _, h⟩ := firstKexinitRefused_state s peer; rw [h]
@[simp] theorem firstKexinitRefused_now :
    (firstKexinitRefused s peer).2.now = s.now := by
  obtain ⟨_, _, h⟩ := firstKexinitRefused_state s peer; rw [h]
@[simp] theorem firstKexinitRefused_keySince :
    (firstKexinitRefused s peer).2.keySince = s.keySince := by
  obtain ⟨_, _, h⟩ := firstKexinitRefused_state s peer; rw [h]
@[simp] theorem firstKexinitRefused_transmitted :
    (firstKexinitRefused s peer).2.transmitted = s.transmitted := by
  obtain ⟨_, _, h⟩ := firstKexinitRefused_state s peer; rw [h]
@[simp] theorem firstKexinitRefused_receiveKeysAt :
    (firstKexinitRefused s peer).2.receiveKeysAt = s.receiveKeysAt := by
  obtain ⟨_, _, h⟩ := firstKexinitRefused_state s peer; rw [h]
end FirstKexinit

/-- RFC 4253 sections 7.1, 9: preserve our outstanding offer on crossed KEXINIT; send a
reply only if we have not already started this exchange. -/
def receiveKexinit (c : Config) (s : State) (k : KexInit) (payload : Bytes) : State :=
  let s := if s.exchange.isNone then beginExchange c s else s
  let r := firstKexinitRefused s k
  let s := r.2
  if r.1 then disconnect s 2 else
  match s.exchange with
  | none => disconnect s 3
  | some x =>
    if x.peer.isSome then disconnect s 2
    else match negotiate k x.own with
    | none => disconnect s 3
    | some n => { s with exchange := some { x with peer := some k, peerPayload := payload, negotiated := some n, skipNext := wrongGuess k x.own } }

/-- RFC 4253 section 8: exact typed exchange transcript, including the two identification
bodies and actual peer KEXINIT payload, then e, f and K. -/
def exchangeFields (c : Config) (s : State) (x : Exchange) (host : Bytes)
    (e f k : Int) : List Field :=
  [.string (s.peerIdentification.map c.codec.identificationBody |>.getD []), .string (c.codec.identificationBody c.identification), .string x.peerPayload, .string (c.codec.kexPayload x.own), .string host, .mpint e, .mpint f, .mpint k]

/-- RFC 4253 section 8, RFC 8268 section 4: reject e outside 1 < e < p-1 before any
exponentiation (and fail if f is outside 1 < f < p-1); compute f and K
with the crypto service (`Crypto.modPow`), sign H, keep the first H as
session identifier, derive all six keys, and queue NEWKEYS. The exchange hash and
private exponent are not delivered to applications. -/
def receiveDh (c : Config) (s : State) (e : Int) : State :=
  match s.exchange with
  | none => disconnect s 2
  | some x => match x.negotiated with
    | none => disconnect s 2
    | some n =>
      if x.material.isSome || x.peer.isNone || x.pendingDh.isSome then disconnect s 2
      else if !x.ownSent then { s with exchange := some { x with pendingDh := some e } }
      else if s.peerIdentification.isNone then disconnect s 2
      else match kexOf n.kex with
      | none => disconnect s 3
      | some m =>
        let p := groupPrime m
        -- RFC 8268 section 4 (updating RFC 4253 section 8): 1 < e < p-1 and 1 < f < p-1.
        -- The peer's e is checked before any exponentiation.
        if e ≤ 1 || (p : Int) - 1 ≤ e then disconnect s 3
        else
          let q := (p - 1) / 2
          let y := c.crypto.exponent c.connection s.randomIndex q
          let f := c.crypto.modPow 2 y p
          if f ≤ 1 || p - 1 ≤ f then disconnect s 3
          else
            let k := c.crypto.modPow e.toNat y p
            let host := c.hostKey s.sendEpoch n.hostKey
            let h := c.crypto.hash m.hash (exchangeFields c s x host e f k)
            let sid := s.sessionId.getD h
            { s with sessionId := some sid, randomIndex := s.randomIndex + 1, exchange := some { x with material := some (deriveMaterial c.crypto m.hash n k h sid) }, transportReady := s.transportReady ++
                [.kexdhReply host f (c.crypto.sign n.hostKey host h), .newkeys] }

/-- RFC 4253 sections 7.3, 9: end bookkeeping only after both independent switches.
Authentication and higher protocol state survive unchanged. -/
def finishExchange (s : State) : State :=
  match s.exchange with
  | some x => if x.sentNewkeys && x.receivedNewkeys then { s with exchange := none } else s
  | none => s

/-- RFC 4253 section 7.3: the received NEWKEYS uses the old receive epoch; subsequent
packets use the new one even while our NEWKEYS is unsent. Strict KEX section 3.3: the
receive sequence restarts at zero (`Ssh.restart`). RFC 4344 section 3.1: the count of
packets under the new keys starts here. RFC 8308 section 2.4: the client's first NEWKEYS
makes its next packet the place of its EXT_INFO. -/
def receiveNewkeys (s : State) : State :=
  match s.exchange with
  | none => disconnect s 2
  | some x => match x.material with
    | none => disconnect s 2
    | some keys =>
      if x.receivedNewkeys || !x.replySent then disconnect s 2
      else
        let sequence := Ssh.restart s.strict s.receiveSequence
        finishExchange { s with
          receiveEpoch := s.receiveEpoch + 1,
          receiveSequence := sequence,
          receiveKeysAt := sequence,
          receivedUnderKeys := 0,
          extInfo := extInfoAtNewkeys s.extInfo,
          receiveMaterial := some keys,
          exchange := some { x with receivedNewkeys := true }
        }

/-- RFC 4253 sections 7.1, 11: the handling of a received packet that is not a discarded
guess. A service message waits in the inbox with its sequence number, whether service
traffic was allowed, and whether it came as the client's EXT_INFO (RFC 8308 section 2.4,
`placeOf`). -/
def receiveMessage (c : Config) (s : State) (p : Received) (seq : UInt32) (e : ExtInfo) :
    State :=
  match p.message with
  | .disconnect reason _ _ => stop s reason
  | .ignore _ | .unimplemented _ => s
  | .debug always text _ =>
      if always then { s with notices := s.notices ++ [.display (c.codec.filterDisplay text)] }
      else s
  | .kexinit k => receiveKexinit c s k p.payload
  | .kexdhInit e => receiveDh c s e
  | .newkeys => receiveNewkeys s
  | _ => { s with inbox := s.inbox ++ [⟨p, seq, mayReceiveService s, placeOf e p.message.number⟩] }

/-- RFC 4253 section 7.1: the next received packet is the discarded wrong
guess. -/
def skipping (s : State) : Bool :=
  match s.exchange with
  | some x => x.skipNext
  | none => false

/-- Strict KEX section 3.2: "implementations MUST terminate the connection if they receive
a non-KEX message during the initial key exchange", which ends at the first NEWKEYS
received. "Permitted messages include only SSH_MSG_KEXINIT, SSH_MSG_NEWKEYS and the
messages specific to each KEX algorithm: SSH_MSG_KEXDH_INIT and SSH_MSG_KEXDH_REPLY for
the modp-DH diffie-hellman-* algorithms". This server runs only DH methods, so from the
client it takes KEXINIT, NEWKEYS and KEXDH_INIT (`Ssh.initialKexMessage`); the packet
after a wrong guess is a message of the guessed method, numbered 30 to 49 (RFC 4253
sections 7.1 and 12). "Any message permitted during KEX only be accepted the expected
number of times": a second KEXINIT, KEXDH_INIT or an early NEWKEYS disconnects in
`receiveKexinit`, `receiveDh` and `receiveNewkeys`. So at most four packets are taken
before the first NEWKEYS, and the sequence number cannot wrap there. -/
def strictRefuses (s : State) (n : Nat) : Bool :=
  match s.strict with
  | .off => false
  | .on => s.receiveMaterial.isNone &&
      !(if skipping s then Ssh.isKexMethodSpecific n else Ssh.initialKexMessage .client n)

/-- RFC 4253 sections 6.4, 7.1, 11: every integrity-checked packet advances the sequence.
Wrong guesses precede decoding/dispatch and are silent. The adapter supplies a
placeholder unrecognized message if that payload has no decode; the guessed packet's
payload is never interpreted. Strict KEX section 3.2: a message outside the exchange
before the first NEWKEYS ends the connection (`strictRefuses`). RFC 8308 section 2.4: the
packet takes the place it came in (`extInfoAfter`). -/
def receivePacket (c : Config) (s : State) (p : Received) : State :=
  -- RFC 4251 section 9.3.3: "peers MUST rekey before a wrap of the sequence numbers".
  -- 2^32 packets were taken under the current receive keys, so this one would repeat a
  -- sequence number under them: the peer did not rekey in time, and it is not taken.
  if packetLimit ≤ s.receivedUnderKeys then disconnect s 2 else
  let seq := s.receiveSequence
  let s := { s with receiveSequence := s.receiveSequence + 1,
                    receivedUnderKeys := s.receivedUnderKeys + 1 }
  if strictRefuses s p.message.number then disconnect s 2 else
  let e := s.extInfo
  let s := { s with extInfo := extInfoAfter e }
  match s.exchange with
  | some x =>
    if x.skipNext then { s with exchange := some { x with skipNext := false } }
    else receiveMessage c s p seq e
  | none => receiveMessage c s p seq e

/-- RFC 4253 section 9, RFC 4344 section 3.1: after a received packet, an exchange starts if
the connection is live, rekeying is due and none is running. It changes only the exchange,
the draw counter and the transport queue (`beginExchange`). -/
def rekeyOnReceipt (c : Config) (s : State) : State :=
  if !s.closed && rekeyDue s && s.exchange.isNone then beginExchange c s else s

section RekeyOnReceipt
variable (c : Config) (s : State)
@[simp] theorem rekeyOnReceipt_closed : (rekeyOnReceipt c s).closed = s.closed := by
  unfold rekeyOnReceipt; split <;> rfl
@[simp] theorem rekeyOnReceipt_inbox : (rekeyOnReceipt c s).inbox = s.inbox := by
  unfold rekeyOnReceipt; split <;> rfl
@[simp] theorem rekeyOnReceipt_notices : (rekeyOnReceipt c s).notices = s.notices := by
  unfold rekeyOnReceipt; split <;> rfl
@[simp] theorem rekeyOnReceipt_output : (rekeyOnReceipt c s).output = s.output := by
  unfold rekeyOnReceipt; split <;> rfl
@[simp] theorem rekeyOnReceipt_ready : (rekeyOnReceipt c s).ready = s.ready := by
  unfold rekeyOnReceipt; split <;> rfl
@[simp] theorem rekeyOnReceipt_channels : (rekeyOnReceipt c s).channels = s.channels := by
  unfold rekeyOnReceipt; split <;> rfl
@[simp] theorem rekeyOnReceipt_openings : (rekeyOnReceipt c s).openings = s.openings := by
  unfold rekeyOnReceipt; split <;> rfl
@[simp] theorem rekeyOnReceipt_peerIdentification :
    (rekeyOnReceipt c s).peerIdentification = s.peerIdentification := by
  unfold rekeyOnReceipt; split <;> rfl
@[simp] theorem rekeyOnReceipt_identificationSent :
    (rekeyOnReceipt c s).identificationSent = s.identificationSent := by
  unfold rekeyOnReceipt; split <;> rfl
@[simp] theorem rekeyOnReceipt_sendSequence :
    (rekeyOnReceipt c s).sendSequence = s.sendSequence := by
  unfold rekeyOnReceipt; split <;> rfl
@[simp] theorem rekeyOnReceipt_sendEpoch : (rekeyOnReceipt c s).sendEpoch = s.sendEpoch := by
  unfold rekeyOnReceipt; split <;> rfl
@[simp] theorem rekeyOnReceipt_sentUnderKeys :
    (rekeyOnReceipt c s).sentUnderKeys = s.sentUnderKeys := by
  unfold rekeyOnReceipt; split <;> rfl
@[simp] theorem rekeyOnReceipt_sendMaterial :
    (rekeyOnReceipt c s).sendMaterial = s.sendMaterial := by
  unfold rekeyOnReceipt; split <;> rfl
@[simp] theorem rekeyOnReceipt_receiveMaterial :
    (rekeyOnReceipt c s).receiveMaterial = s.receiveMaterial := by
  unfold rekeyOnReceipt; split <;> rfl
@[simp] theorem rekeyOnReceipt_receiveEpoch :
    (rekeyOnReceipt c s).receiveEpoch = s.receiveEpoch := by
  unfold rekeyOnReceipt; split <;> rfl
@[simp] theorem rekeyOnReceipt_receiveSequence :
    (rekeyOnReceipt c s).receiveSequence = s.receiveSequence := by
  unfold rekeyOnReceipt; split <;> rfl
@[simp] theorem rekeyOnReceipt_auth : (rekeyOnReceipt c s).auth = s.auth := by
  unfold rekeyOnReceipt; split <;> rfl
@[simp] theorem rekeyOnReceipt_service : (rekeyOnReceipt c s).service = s.service := by
  unfold rekeyOnReceipt; split <;> rfl
@[simp] theorem rekeyOnReceipt_sessionId : (rekeyOnReceipt c s).sessionId = s.sessionId := by
  unfold rekeyOnReceipt; split <;> rfl
@[simp] theorem rekeyOnReceipt_unaccounted :
    (rekeyOnReceipt c s).unaccounted = s.unaccounted := by
  unfold rekeyOnReceipt; split <;> rfl

/-- With no keys to send under, no rekey is due. -/
theorem rekeyOnReceipt_unkeyed (h : s.sendMaterial = none) : rekeyOnReceipt c s = s := by
  simp [rekeyOnReceipt, rekeyDue, h]

/-- With an exchange running, no new one starts. -/
theorem rekeyOnReceipt_busy (h : s.exchange.isSome) : rekeyOnReceipt c s = s := by
  cases hx : s.exchange with
  | none => simp [hx] at h
  | some _ => simp [rekeyOnReceipt, hx]

/-- A closed connection starts nothing. -/
theorem rekeyOnReceipt_stopped (h : s.closed = true) : rekeyOnReceipt c s = s := by
  simp [rekeyOnReceipt, h]
end RekeyOnReceipt

/-- RFC 4253 sections 6.4, 7.1, 9, 11 and RFC 4344 section 3.1: take the packet, then
start an exchange if rekeying is now due (more than 2^31 packets received under the
current keys among the reasons), without waiting for a send or a tick. -/
def receive (c : Config) (s : State) (p : Received) : State :=
  rekeyOnReceipt c (receivePacket c s p)

/-- The four outcomes of `receivePacket`: the receive keys are spent (RFC 4251 section
9.3.3), the strict KEX refusal, the skipped guess, and the dispatch of the message on the
state with the sequence and the count under the keys advanced and the place taken. -/
theorem receivePacket_cases (c : Config) (s : State) (p : Received) (P : State → Prop)
    (spent : P (disconnect s 2))
    (refused : P (disconnect { s with receiveSequence := s.receiveSequence + 1,
                                      receivedUnderKeys := s.receivedUnderKeys + 1 } 2))
    (skipped : ∀ x, s.exchange = some x → x.skipNext = true →
      P { s with receiveSequence := s.receiveSequence + 1,
                 receivedUnderKeys := s.receivedUnderKeys + 1,
                 extInfo := extInfoAfter s.extInfo,
                 exchange := some { x with skipNext := false } })
    (taken : P (receiveMessage c
      { s with receiveSequence := s.receiveSequence + 1,
               receivedUnderKeys := s.receivedUnderKeys + 1,
               extInfo := extInfoAfter s.extInfo }
      p s.receiveSequence s.extInfo)) :
    P (receivePacket c s p) := by
  unfold receivePacket
  dsimp only
  split
  · exact spent
  · split
    · exact refused
    · cases hx : s.exchange with
      | none => rw [hx] at taken; exact taken
      | some x =>
        dsimp only
        cases hs : x.skipNext
        · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hx] at taken; exact taken
        · simp only [↓reduceIte]; exact skipped x hx hs


/-- RFC 4252 sections 5, 7-9: the exact method name, independent of variants. -/
def methodName : AuthMethod → Bytes := Ssh.methodName

/-- RFC 4252 section 5.1: completed requirements are removed as a multiset, so methods can
be performed in any order and repeats remain explicit. -/
def remaining (plan completed : List Bytes) : List Bytes :=
  completed.foldl (fun rest m => rest.erase m) plan

/-- RFC 4252 sections 4, 5.2: an empty remaining plan grants access. -/
def authComplete (c : Config) (a : Authentication) : Bool :=
  (c.plans a.user a.service).any (fun p => (remaining p a.completed).isEmpty)

/-- RFC 4252 sections 4, 5.1: never list none; omit already completed methods unless an
explicit plan requires repeating them. Account camouflage may use the same list as real
accounts, but never changes acceptance checks. -/
def canContinue (c : Config) (a : Authentication) : List Bytes :=
  (((c.plans a.user a.service).map (fun p => remaining p a.completed)).flatten.filter
    (fun m => m != «name» "none")).eraseDups

/-- RFC 4252 section 5.1: retain a successful method only while a plan
still requires it. Removing another occurrence after every plan has
exhausted that method cannot change any remaining requirement. -/
def methodNeeded (c : Config) (a : Authentication) (method : Bytes) : Bool :=
  (c.plans a.user a.service).any (fun p => method ∈ remaining p a.completed)

/-- RFC 4252 sections 5, 5.1: only one request's response is committed before the next
request is processed. A continuation is abandoned by the next request with no extra
failure for the abandoned method. -/
def authReply (s : State) (m : Message) (continuation : Bool := false) : State :=
  { s with auth := { s.auth with busy := true, continuation }, ready := s.ready ++ [m] }

/-- RFC 4252 sections 5.1, 7-9: successful method versus complete login. Partial success is
true exactly when this method succeeded. -/
def authResult (c : Config) (s : State) (method : Bytes) (ok : Bool) : State :=
  let s := if ok && methodNeeded c s.auth method then
    { s with auth := { s.auth with completed := s.auth.completed ++ [method] } } else s
  if ok && authComplete c s.auth then authReply s .userauthSuccess
  else authReply s (.userauthFailure (canContinue c s.auth) ok)

/-- RFC 4252 section 8: disable passwords without confidentiality and disable password
changing without confidentiality and integrity in both directions. -/
def passwordProtected (s : State) (change : Bool) : Bool :=
  match s.sendMaterial, s.receiveMaterial with
  | some a, some b =>
      a.negotiated.encS2C != «name» "none" && b.negotiated.encC2S != «name» "none" &&
      (!change || (a.negotiated.macS2C != «name» "none" && b.negotiated.macC2S != «name» "none"))
  | _, _ => false

/-- RFC 4252 section 7: a signature is bound to the immutable session id, the exact user and
service of this request, its key and its algorithm. -/
def publickeySignedData (sid user service alg key : Bytes) : List Field :=
  [.string sid, .byte 50, .string user, .string service, .string («name» "publickey"), .byte 1, .string alg, .string key]

/-- RFC 4252 section 9: hostbased additionally signs the claimed client hostname and client
username, not merely the host key. -/
def hostbasedSignedData (sid user service alg key host clientUser : Bytes) : List Field :=
  [.string sid, .byte 50, .string user, .string service, .string («name» "hostbased"), .string alg, .string key, .string host, .string clientUser]

/-- RFC 4252 sections 5, 7-9: check account/service on every request, reset all accumulated
method state on an exact user/service change, normalize at the database boundary, and
never grant expired-password authentication. Public-key algorithms are independent of
the transport host-key negotiation. Changing the password updates storage before a
partial/full success reply. -/
def authenticate (c : Config) (s : State) (user service : Bytes) (m : AuthMethod) : State :=
  let changed := s.auth.user != user || s.auth.service != service
  let a := if changed then { s.auth with user, service, completed := [], continuation := false }
           else { s.auth with continuation := false }
  let s := { s with auth := a }
  if !c.serviceAvailable service then authResult c s (methodName m) false
  else match s.accounts (c.normalizeUser user) with
  | none => authResult c s (methodName m) false
  | some account => match m with
    | .methodNone =>
        if authComplete c s.auth then authReply s .userauthSuccess
        else authResult c s («name» "none") false
    | .publickeyQuery alg key =>
        if alg ∈ c.authAlgorithms && (alg, key) ∈ account.publicKeys then
          authReply s (.userauthPkOk alg key) true
        else authResult c s («name» "publickey") false
    | .publickeySigned alg key sig =>
        let ok := alg ∈ c.authAlgorithms && (alg, key) ∈ account.publicKeys &&
          c.crypto.verify alg key (publickeySignedData (s.sessionId.getD []) user service alg key) sig
        authResult c s («name» "publickey") ok
    | .password pw =>
        if !passwordProtected s false || account.password != some (c.normalizePassword pw) then
          authResult c s («name» "password") false
        else if account.expired then
          authReply s (.userauthPasswdChangereq c.changePrompt []) true
        else authResult c s («name» "password") true
    | .passwordChange old new =>
        if !c.passwordChangeSupported || !passwordProtected s true ||
            account.password != some (c.normalizePassword old) then
          authResult c s («name» "password") false
        else if !c.passwordAcceptable (c.normalizePassword new) then
          authReply s (.userauthPasswdChangereq c.changePrompt []) true
        else
          let who := c.normalizeUser user
          let s := { s with accounts := (fun u =>
            if u = who then some { account with password := some (c.normalizePassword new), expired := false }
            else s.accounts u) }
          authResult c s («name» "password") true
    | .hostbased alg key host clientUser sig =>
        let ok := c.hostbasedSupported && (alg ∈ c.authAlgorithms) &&
          c.hostKeyBelongs alg key host && c.hostLoginAllowed user host clientUser &&
          (!c.hostAddressCheckPossible || c.hostAddressMatches host) &&
          c.crypto.verify alg key
            (hostbasedSignedData (s.sessionId.getD []) user service alg key host clientUser) sig
        authResult c s («name» "hostbased") ok
    | .other .. => authResult c s (methodName m) false

/-- RFC 4254 section 5.1: a local channel number is taken when a channel or an opening
holds it, or when it does not fit in a uint32. -/
def channelTaken (s : State) (n : Nat) : Bool :=
  !decide (n < 2 ^ 32) || s.channels.any (fun c => c.localId.toNat == n) ||
    s.openings.any (fun o => o.localId.toNat == n)

/-- RFC 4254 sections 5.1, 5.3: allocate any free number; this deterministic choice searches
a prefix with one more entry than the number of reservations (core's
`Admission.firstFree`). It permits reuse after retirement and never wraps a live
identifier. -/
def allocate (s : State) : Option UInt32 :=
  (Admission.firstFree (s.channels.length + s.openings.length) (channelTaken s)).map
    UInt32.ofNat

/-- RFC 4254 section 5.1: an allocated number names no channel and no opening, so a
retired channel's number is reused only once nothing holds it. -/
theorem allocate_free {s : State} {id : UInt32} (found : allocate s = some id) :
    (∀ c ∈ s.channels, c.localId ≠ id) ∧ ∀ o ∈ s.openings, o.localId ≠ id := by
  obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp found
  have free := (Admission.firstFree_free hn).1
  simp only [channelTaken, Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq,
    List.any_eq_false, beq_iff_eq] at free
  obtain ⟨⟨fits, chans⟩, opens⟩ := free
  have back : (UInt32.ofNat n).toNat = n := UInt32.toNat_ofNat_of_lt' fits
  exact ⟨fun c mem same => chans c mem (by rw [same, back]),
    fun o mem same => opens o mem (by rw [same, back])⟩

/-- RFC 4254 sections 5.1 and 5.3: while fewer than 2^32 numbers are held, a free one
exists, so an incoming open fails for want of a number (reason 4,
SSH_OPEN_RESOURCE_SHORTAGE) only when every uint32 is held. -/
theorem allocate_some (s : State) (room : s.channels.length + s.openings.length < 2 ^ 32) :
    (allocate s).isSome := by
  obtain ⟨n, hn⟩ := Admission.firstFree_some (n := s.channels.length + s.openings.length)
    (taken := channelTaken s)
    (held := s.channels.map (fun c => c.localId.toNat) ++ s.openings.map (fun o => o.localId.toNat))
    (by simp) (fun k le taken => by
      simp only [channelTaken, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        List.any_eq_true, beq_iff_eq] at taken
      rcases taken with (wide | ⟨c, mem, same⟩) | ⟨o, mem, same⟩
      · omega
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨c, mem, same⟩)
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨o, mem, same⟩))
  simp [allocate, hn]

/-- RFC 4254 sections 5.1, 5.3: a peer number cannot name two live channels. -/
def peerFree (s : State) (peer : UInt32) : Bool :=
  !s.channels.any (fun c => c.peer == peer && !(c.sentClose && c.receivedClose)) &&
  !s.openings.any (fun o => o.peer == some peer)

/-- RFC 4254 section 5: recipient numbers select this endpoint's channel. -/
def channel (s : State) (id : UInt32) : Option Channel :=
  s.channels.find? (fun c => c.localId == id)

/-- RFC 4254 section 5: changing one channel preserves every other channel. -/
def putChannel (s : State) (ch : Channel) : State :=
  { s with channels := s.channels.map (fun old => if old.localId = ch.localId then ch else old) }

/-- RFC 4254 section 6.3: requested/granted single-connection forwarding is spent at channel
opening, not after confirmation; existing X11 channels are independent of the session. -/
def x11Grant (s : State) (localSession : Bool) : Option Channel :=
  s.channels.find? (fun ch => ch.kind == .session && ch.localSession == localSession &&
    !ch.closing && !ch.receivedClose && ch.x11.isSome &&
      !(ch.x11 == some true && ch.x11Used))

/-- RFC 4254 sections 6.3.2, 7.2: no unsolicited X11 or forwarded TCP opens; direct TCP
opens require no prior forwarding request. -/
def incomingOpenAllowed (s : State) : ChanType → Bool
  | .x11 .. => (x11Grant s true).isSome
  | .forwardedTcpip _ p _ _ => s.remoteForwards.any (fun f => f.port == p)
  | _ => true

/-- RFC 4254 sections 5.1, 6.1, 6.3.2, 7.2: unknown type fails with 3; known but
unauthorized type fails with 1; exhaustion of the configured channel table
(`Config.channelLimit`) or of channel numbers fails with 4. -/
def receiveOpen (c : Config) (s : State) (peer window maxPacket : UInt32) (kind : ChanType) : State :=
  if !peerFree s peer then disconnect s 2
  else if !c.supportedChannel kind then
    { s with ready := s.ready ++ [.channelOpenFailure peer 3 [] []] }
  else if !incomingOpenAllowed s kind || !c.authorizeOpen s.auth.user kind then
    { s with ready := s.ready ++ [.channelOpenFailure peer 1 [] []] }
  else if c.channelLimit ≤ s.channels.length + s.openings.length then
    { s with ready := s.ready ++ [.channelOpenFailure peer 4 [] []] }
  else match allocate s with
  | none => { s with ready := s.ready ++ [.channelOpenFailure peer 4 [] []] }
  | some id =>
    let s := match kind, x11Grant s true with
      | .x11 .., some ch => putChannel s { ch with x11Used := true }
      | _, _ => s
    { s with
      openings := s.openings ++ [⟨id, some peer, window, maxPacket, kind, false⟩],
      notices := s.notices ++ [.openRequested id kind]
    }

/-- RFC 4254 sections 5.1-5.2: actual negotiated windows, with no invented 4096-byte cap.
Confirmation of a peer open still needs to leave the queue. -/
def newChannel (c : Config) (o : Opening) (peer window maxPacket : UInt32) : Channel :=
  {
    localId := o.localId,
    peer,
    kind := o.kind,
    localSession := o.peer.isNone,
    confirmed := o.peer.isNone,
    sendWindow := window.toNat,
    receiveWindow := c.receiveWindow.toNat,
    peerMax := maxPacket,
    ownMax := c.receiveMaxPacket
  }

/-- RFC 4254 sections 5.4, 6.7-6.10: notifications carry want-reply false. -/
def isNotice : ChanReq → Bool
  | .windowChange .. | .xonXoff .. | .signal .. | .exitStatus .. | .exitSignal .. => true
  | _ => false

/-- RFC 4254 sections 6.2-6.10: supported request directions for a session. Application
authorization is required for commands, subsystems and resources. Only environment
variables safe for the current privilege state may succeed. Shell, exec and subsystem
(`Ssh.isProgramReq`) share one success budget (section 6.5). -/
def requestAllowed (c : Config) (ch : Channel) (r : ChanReq) : Bool :=
  if ch.kind != .session || ch.closing || ch.receivedClose then false
  else match r with
  | .ptyReq .. | .x11Req .. | .env .. | .shell | .exec .. | .subsystem .. =>
      !ch.localSession && !(Ssh.isProgramReq r && ch.started) &&
        (match r with
         | .env n _ => c.privilegesDropped || c.environmentAllowed n
         | _ => true)
  | .windowChange .. | .signal .. => !ch.localSession
  | .xonXoff .. | .exitStatus .. | .exitSignal .. => ch.localSession
  | .other .. => false

/-- RFC 4254 sections 6.2-6.10: applying an accepted request updates only the session's
state. Unknown terminal modes are ignored; specified known modes are passed to the
terminal service, which retains all other defaults. A zero dimension is reported as
unspecified, and characters take precedence over pixels (sections 6.2, 6.7). The X11 arm
is reached only for the peer's request: our own request's grant is set when it is sent
(`receiveRequestReply`). -/
def applyRequest (c : Config) (s : State) (ch : Channel) (r : ChanReq) : State :=
  let ch := { ch with started := ch.started || Ssh.isProgramReq r }
  let s := putChannel s ch
  match r with
  | .ptyReq _ cols rows px py modes =>
      { s with notices := s.notices ++ [.terminal ch.localId (Ssh.terminalDimension none cols px)
        (Ssh.terminalDimension none rows py)
        ((c.codec.terminalModes modes).filter (fun m => c.knownTerminalMode m.1))] }
  | .windowChange cols rows px py =>
      { s with notices := s.notices ++ [.terminal ch.localId (Ssh.terminalDimension none cols px)
        (Ssh.terminalDimension none rows py) []] }
  | .x11Req single _ _ _ => putChannel s { ch with x11 := some single, x11Used := false }
  | .xonXoff canDo => putChannel s { ch with localFlow := canDo }
  | _ => s

/-- RFC 4254 sections 5.2-5.3: release no more than the uint32 window permits.
Every WINDOW_ADJUST is the shared `ByteStream.Credit.grant` with this maximum. -/
def windowLimit : Nat := 2 ^ 32 - 1

/-- RFC 4254 sections 5.2, 6.6: ordinary and extended data share one window, but retain
their bytes and type tags. Ignoring excess is an allowed choice;
`EngineStep.excessError` supplies the error alternative. -/
def receiveData (s : State) (ch : Channel) (kind : Option UInt32) (data : Bytes) : State :=
  if ch.receivedEof || ch.receivedClose || data.length > ch.ownMax.toNat then disconnect s 2
  else
    let taken := data.take ch.receiveWindow
    putChannel s { ch with
      receiveWindow := ch.receiveWindow - taken.length,
      buffered := if taken.isEmpty then ch.buffered else ch.buffered ++ [(kind, taken)]
    }

/-- RFC 4254 section 5.4: ready reply messages use the peer's number. -/
def requestReply (peer : UInt32) (wantReply accepted : Bool) : List Message :=
  if wantReply then [if accepted then .channelSuccess peer else .channelFailure peer] else []

/-- RFC 4254 sections 5.3-5.4: pending requests are failed in order before our close;
closing a session stops new X11 opens but leaves existing forwarded channels alone. EOF
is not a prerequisite and uses no window. -/
def closeChannel (s : State) (ch : Channel) : State :=
  let replies := ((s.requestsIn ch.localId).map
    (fun r => requestReply ch.peer r.wantReply false)).flatten
  let s := putChannel s { ch with closing := true, x11 := none }
  { s with
    requestsIn := fun id => if id = ch.localId then [] else s.requestsIn id,
    ready := s.ready ++ replies ++ (if ch.closing then [] else [.channelClose ch.peer])
  }

/-- RFC 4254 sections 5, 5.4: these messages name a peer channel on output. -/
def Message.recipient : Message → Option UInt32 := Ssh.chanRecipient

/-- RFC 4254 sections 5.3, 6.10: on peer close, cancel unsent application data/requests,
retain replies already owed, echo CLOSE once, and retain input until the application
drains it. Local numbering is released by retirement. -/
def receiveClose (s : State) (ch : Channel) : State :=
  let ready := s.ready.filter (fun m => match m with
    | .channelData r .. | .channelExtendedData r .. | .channelRequest r .. => r != ch.peer
    | _ => true)
  let s := { s with ready }
  closeChannel (putChannel s { ch with receivedClose := true, x11 := none })
    { ch with receivedClose := true, x11 := none }

/-- RFC 4254 section 7.1: privileged binds need a privileged authenticated account. No hard-
coded address length limit is imposed by SSH. -/
def forwardAuthorized (c : Config) (s : State) (addr : Bytes) (port : UInt32) : Bool :=
  let privileged := s.auth.accepted && (s.accounts (c.normalizeUser s.auth.user)).any (·.privileged)
  (port == 0 || 1024 ≤ port.toNat || privileged) &&
    c.authorizeForward s.auth.user (Ssh.bindScope addr) port

/-- RFC 4254 section 7.1: for a reply-wanted zero-port request, allocate an available
unprivileged TCP port. Other cases have no response-specific data. -/
def forwardResult (c : Config) (s : State) (q : PendingGlobal) (accepted : Bool)
    (allocated : UInt32) : State × Bool × Bytes :=
  if !accepted then (s, false, [])
  else match q.request with
  | .tcpipForward addr port =>
      let actual := if port = 0 then allocated else port
      let privileged := s.auth.accepted && (s.accounts (c.normalizeUser s.auth.user)).any (·.privileged)
      if !forwardAuthorized c s addr port || actual == 0 || 65536 ≤ actual.toNat ||
          (actual.toNat < 1024 && !privileged) ||
          (port == 0 && q.wantReply && actual.toNat < 1024) ||
          !c.portAvailable (s.localForwards.map (fun f => (Ssh.bindScope f.address, f.port))) (Ssh.bindScope addr) actual ||
          (⟨addr, actual⟩ : Forward) ∈ s.localForwards then (s, false, [])
      else ({ s with localForwards := s.localForwards ++ [⟨addr, actual⟩] }, true, if port = 0 && q.wantReply then c.codec.boundPortData actual else [])
  | .cancelTcpipForward addr port =>
      if (⟨addr, port⟩ : Forward) ∈ s.localForwards then
        ({ s with localForwards := s.localForwards.filter (fun f => f != ⟨addr, port⟩) }, true, [])
      else (s, false, [])
  | .other .. => (s, false, [])

/-- The list without its newest entry equal to `f`: the record of the request a reply
answers. Records are added when a request is sent (`sentEffects`), so an equal record
granted earlier stays. -/
def eraseNewest (fs : List Forward) (f : Forward) : List Forward := (fs.reverse.erase f).reverse

/-- RFC 4254 sections 4, 7.1: match replies to the oldest reply-wanted request. Cancel
permissions only after its reply, allowing in-flight opens. An allocated port is learned
from the response to a zero-port request. A failed request drops only its own record: a
server that refuses a duplicate forward (OpenSSH's sshd keeps the first listener when the
second bind fails) still forwards the port granted earlier. -/
def receiveGlobalReply (c : Config) (s : State) (success : Bool) (data : Bytes) : State :=
  match s.globalOut with
  | [] => disconnect s 2
  | q :: tail =>
    let s := { s with globalOut := tail, notices := s.notices ++ [.globalResult q.request success data] }
    match q.request with
    | .tcpipForward addr port =>
      let previous := eraseNewest s.remoteForwards ⟨addr, port⟩
      if !success then { s with remoteForwards := previous }
      else if port = 0 then
        match c.codec.parseBoundPort data with
        | none => disconnect s 2
        | some actual =>
          if actual.toNat < 1024 || 65536 ≤ actual.toNat then disconnect s 2
          else { s with remoteForwards := previous ++ [⟨addr, actual⟩] }
      else if data != [] then disconnect s 2 else s
    | .cancelTcpipForward addr port =>
      if data != [] then disconnect s 2
      else if success then
        { s with remoteForwards := s.remoteForwards.filter (fun f => f != ⟨addr, port⟩) }
      else s
    | .other .. => s

/-- RFC 4254 sections 5.1-5.2: only a sent open may be confirmed; the peer's sender number
must be free, and its full uint32 window is retained. -/
def receiveConfirmation (c : Config) (s : State) (localId peer window maxPacket : UInt32)
    (data : Bytes) : State :=
  match s.openings.find? (fun o => o.localId == localId && o.peer.isNone && o.sent) with
  | none => disconnect s 2
  | some o =>
    if !peerFree s peer || data != [] then disconnect s 2
    else
      { s with
        openings := s.openings.filter (fun o => o.localId != localId),
        channels := s.channels ++ [newChannel c o peer window maxPacket],
        notices := s.notices ++ [.opened localId]
      }

/-- RFC 4254 sections 5.1, 5.3: failed local opens release their number without a CLOSE
handshake because a channel was never established. -/
def receiveOpenFailure (s : State) (localId reason : UInt32) : State :=
  if s.openings.any (fun o => o.localId == localId && o.peer.isNone && o.sent) then
    { s with
      openings := s.openings.filter (fun o => o.localId != localId),
      notices := s.notices ++ [.openFailed localId reason]
    }
  else disconnect s 2

/-- RFC 4254 sections 4, 5.4, 6.5: replies match requests per channel, and even an untrusted
peer cannot successfully start a second program. RFC 4254 section 6.3.1: the grant of our
own X11 request was set when it was sent (`sentEffects`), and the peer's X11 open may
arrive before this reply; success leaves the grant, spent or not ("No more connections will
be forwarded after the first"), and failure withdraws it. -/
def receiveRequestReply (c : Config) (s : State) (ch : Channel) (accepted : Bool) : State :=
  match s.requestsOut ch.localId with
  | [] => disconnect s 2
  | q :: tail =>
    if accepted && Ssh.isProgramReq q.request && ch.started then disconnect s 2
    else
      let s := { s with
        requestsOut := fun id => if id = ch.localId then tail else s.requestsOut id,
        notices := s.notices ++ [.requestResult ch.localId q.request accepted]
      }
      match q.request with
      | .x11Req .. => if accepted then s else putChannel s { ch with x11 := none }
      | r => if accepted then applyRequest c s ch r else s

/-- RFC 4254 sections 4, 5.4: bound undecided channel requests at their
failure response. A zero capacity refuses at once; false want-reply produces
no response and no refused request takes effect. `process` waits before a
request that would find the queue full (`requestFull`), so a step always
finds room (`Capacity.Requests.process_never_evicts`); the last branch is
only there to make the function total. -/
def queueChannelRequest (c : Config) (s : State) (ch : Channel)
    (reply : Bool) (request : ChanReq) : State :=
  let pending : PendingRequest := ⟨reply, request⟩
  if c.requestLimit = 0 then
    { s with ready := s.ready ++ requestReply ch.peer reply false }
  else if (s.requestsIn ch.localId).length < c.requestLimit then
    { s with
      requestsIn := fun id => if id = ch.localId then s.requestsIn id ++ [pending] else s.requestsIn id,
      notices := s.notices ++ [.request ch.localId request] }
  else s

/-- RFC 4254 sections 5-8: process only established channels. Data after EOF or CLOSE and
overflowing WINDOW_ADJUST are peer errors. Crossed input after our CLOSE is still
processed until the peer's CLOSE; no new request replies are sent after our close
because the peer may already reuse its id. -/
def receiveChannel (c : Config) (s : State) (ch : Channel) (m : Message) : State :=
  if ch.receivedClose || !ch.confirmed then disconnect s 2
  else match m with
  | .channelData _ bytes => receiveData s ch none bytes
  | .channelExtendedData _ code bytes => receiveData s ch (some code) bytes
  | .channelWindowAdjust _ n =>
      if ((ByteStream.Credit.ofWindow ch.sendWindow).grant n.toNat windowLimit).isNone then
        disconnect s 2
      else putChannel s { ch with sendWindow := ch.sendWindow + n.toNat }
  | .channelEof _ =>
      if ch.receivedEof then disconnect s 2
      else putChannel s { ch with receivedEof := true }
  | .channelClose _ => receiveClose s ch
  | .channelRequest _ reply request =>
      if ch.closing then s
      else if isNotice request then
        if reply then disconnect s 2
        else if requestAllowed c ch request then
          let s := { s with notices := s.notices ++ [.request ch.localId request] }
          if (match request with | .signal .. => !c.signalsSupported | _ => false) then s
          else applyRequest c s ch request
        else s
      else queueChannelRequest c s ch reply request
  | .channelSuccess _ => receiveRequestReply c s ch true
  | .channelFailure _ => receiveRequestReply c s ch false
  | _ => disconnect s 2

/-- RFC 4254 section 4: retain the request for the application's decision.
A zero capacity refuses immediately and a false want-reply produces no
packet. `process` waits before a request that would find the queue full
(`requestFull`), so a step always finds room
(`Capacity.Requests.process_never_evicts`); the last branch is only there to
make the function total. No forwarding operation is performed by a refusal. -/
def queueGlobal (c : Config) (s : State) (reply : Bool) (request : GlobalReq) : State :=
  let q : PendingGlobal := ⟨reply, request⟩
  if c.globalLimit = 0 then
    { s with ready := s.ready ++ (if reply then [.requestFailure] else []) }
  else if s.globalIn.length < c.globalLimit then
    { s with globalIn := s.globalIn ++ [q], notices := s.notices ++ [.global request] }
  else s

/-- RFC 4254 sections 4-7: all higher service messages handled by this engine. Unknown
requests are queued for an ordered failure, never answered with UNIMPLEMENTED. Other
services receive their messages unchanged. -/
def connectionMessage (c : Config) (s : State) (m : Message) : State :=
  match m with
  | .globalRequest reply request => queueGlobal c s reply request
  | .requestSuccess data => receiveGlobalReply c s true data
  | .requestFailure => receiveGlobalReply c s false []
  | .channelOpen peer window maxPacket kind => receiveOpen c s peer window maxPacket kind
  | .channelOpenConfirmation id peer window maxPacket data =>
      receiveConfirmation c s id peer window maxPacket data
  | .channelOpenFailure id reason _ _ => receiveOpenFailure s id reason
  | _ => match m.recipient with
    | none => disconnect s 2
    | some id => match channel s id with
      | none => disconnect s 2
      | some ch => receiveChannel c s ch m

/-- RFC 4253 sections 10-11, RFC 4252 sections 5-6: process the oldest service packet.
Success is effective only when sent; pipelined following packets wait for that response.
Service support and user existence are checked independently, so neither can be bypassed
by an authentication plan. -/
def process (c : Config) (s : State) : State :=
  match s.inbox with
  | [] => s
  | p :: tail =>
    let s := { s with inbox := tail }
    let m := p.packet.message
    if 80 ≤ m.number && (activeService s).isNone then disconnect s 2
    else if s.auth.accepted && 50 ≤ m.number && m.number ≤ 79 then s
    else match m with
    | .unrecognized _ _ =>
        -- RFC 8308 sections 2.2, 2.5: the client's EXT_INFO is taken. This server
        -- implements no extension, so every name in it is unrecognized and ignored with
        -- its value.
        if p.place = .extInfo then s
        else if 80 ≤ m.number && activeService s != some («name» "ssh-connection") then
          { s with notices := s.notices ++ [.serviceMessage ((activeService s).getD []) p.packet.payload] }
        else { s with transportReady := s.transportReady ++ [.unimplemented p.sequence] }
    | .serviceRequest n =>
        if !p.serviceAllowed || s.service.isSome then disconnect s 2
        else if c.transportServicePermitted n then
          { s with
            service := some n,
            ready := s.ready ++ [.serviceAccept n],
            notices := if n = «name» "ssh-userauth" then s.notices else s.notices ++ [.serviceStarted n]
          }
        else disconnect s 7
    | .userauthRequest user service method =>
        if !p.serviceAllowed || s.service != some («name» "ssh-userauth") then disconnect s 2
        else authenticate c s user service method
    | .userauthFailure .. | .userauthSuccess | .userauthBanner .. |
        .userauthPkOk .. | .userauthPasswdChangereq .. =>
        { s with transportReady := s.transportReady ++ [.unimplemented p.sequence] }
    | _ => if !p.serviceAllowed then disconnect s 2
        else if connectionActive s then connectionMessage c s m
        else if 80 ≤ m.number then
          { s with notices := s.notices ++ [.serviceMessage ((activeService s).getD []) p.packet.payload] }
        else disconnect s 2

/-- RFC 4253 section 7.3: apply a send's state changes only after stamping the packet with
the old keys. RFC 4252 section 5.3: SUCCESS starts the named service once, with no
additional transport SERVICE_REQUEST/ACCEPT exchange. -/
def sentEffects (c : Config) (s : State) (m : Message) : State :=
  match m with
  | .kexinit _ =>
      let pending := s.exchange.bind (·.pendingDh)
      let s := { s with exchange := s.exchange.map (fun x => { x with ownSent := true, pendingDh := none }) }
      match pending with
      | none => s
      | some e => receiveDh c s e
  | .kexdhReply .. =>
      { s with exchange := s.exchange.map (fun x => { x with replySent := true }) }
  | .newkeys => match s.exchange with
    | none => s
    | some x => finishExchange { s with
      sendEpoch := s.sendEpoch + 1,
      -- Strict KEX section 3.3: the send sequence restarts at zero.
      sendSequence := Ssh.restart s.strict s.sendSequence,
      sendMaterial := x.material,
      keySince := s.now,
      transmitted := 0,
      sentUnderKeys := 0,
      exchange := some { x with sentNewkeys := true }
    }
  | .userauthSuccess =>
      { s with
        auth := { s.auth with busy := false, accepted := true, continuation := false },
        notices := s.notices ++ [.authenticated s.auth.user s.auth.service]
      }
  | .userauthFailure _ partialSuccess =>
      let s := { s with auth := { s.auth with busy := false, continuation := false, failures := s.auth.failures + (if partialSuccess then 0 else 1) } }
      if s.auth.failures > c.maxFailures then disconnect s 14 else s
  | .userauthPkOk .. | .userauthPasswdChangereq .. =>
      { s with auth := { s.auth with busy := false } }
  | .disconnect reason _ _ => stop s reason
  | .globalRequest reply request =>
      let s := if reply then { s with globalOut := s.globalOut ++ [⟨reply, request⟩] } else s
      match request with
      | .tcpipForward addr port =>
          { s with remoteForwards := s.remoteForwards ++ [⟨addr, port⟩] }
      | .cancelTcpipForward .. => s
      | _ => s
  | .channelRequest peer reply r =>
      match s.channels.find? (fun ch => ch.peer == peer && !(ch.sentClose && ch.receivedClose)) with
      | none => s
      | some ch =>
        let s := if reply then { s with requestsOut := (fun id => if id = ch.localId then
          s.requestsOut id ++ [⟨reply, r⟩] else s.requestsOut id) } else s
        match r with
        | .x11Req single _ _ _ => putChannel s { ch with x11 := some single, x11Used := false }
        | _ => s
  | .channelClose peer =>
      match s.channels.find? (fun ch => ch.peer == peer && !(ch.sentClose && ch.receivedClose)) with
      | none => s
      | some ch => putChannel s { ch with sentClose := true }
  | .channelOpen id .. =>
      { s with openings := s.openings.map (fun o => if o.localId = id then { o with sent := true } else o) }
  | .channelOpenConfirmation peer id .. =>
      match channel s id with
      | none => s
      | some ch => if ch.peer = peer then
          { putChannel s { ch with confirmed := true } with notices := s.notices ++ [.opened id] }
        else s
  | _ => s

/-- RFC 4253 sections 7.1, 7.3, 9: transport output is independent of blocked application
replies. Packet size is measured by the adapter, then reported with `transmitted`; it is
not guessed from uncompressed payload. -/
def flushTransport (c : Config) (s : State) : State :=
  match s.transportReady with
  | [] => s
  | m :: tail => sentEffects c (emit { s with transportReady := tail } m) m

/-- RFC 4253 sections 7.1, 7.3: application replies resume as soon as our NEWKEYS is sent,
even if the peer's NEWKEYS has not arrived. -/
def flushService (c : Config) (s : State) : State :=
  match s.ready with
  | [] => s
  | m :: tail => sentEffects c (emit { s with ready := tail } m) m

/-- RFC 4254 sections 5.1, 5.4: application acceptance cannot override unsupported channel
types, missing forwarding grants or command authority. -/
def answerOpen (c : Config) (s : State) (o : Opening) (accepted : Bool) (reason : UInt32) : State :=
  match o.peer with
  | none => s
  | some peer =>
    let s := { s with openings := s.openings.filter (fun x => x.localId != o.localId) }
    if accepted && c.authorizeOpen s.auth.user o.kind then
      { s with
        channels := s.channels ++ [newChannel c o peer o.window o.maxPacket],
        ready := s.ready ++ [.channelOpenConfirmation peer o.localId c.receiveWindow c.receiveMaxPacket []]
      }
    else { s with ready := s.ready ++ [.channelOpenFailure peer reason [] []] }

/-- RFC 4254 sections 4, 7.1: global answers preserve request order including unsupported
requests; false want-reply never generates a response. -/
def answerGlobal (c : Config) (s : State) (accepted : Bool) (allocated : UInt32) : State :=
  match s.globalIn with
  | [] => s
  | q :: tail =>
    let (s, ok, data) := forwardResult c { s with globalIn := tail } q accepted allocated
    { s with ready := s.ready ++
      (if q.wantReply then [if ok then .requestSuccess data else .requestFailure] else []) }

/-- RFC 4254 sections 4, 5.4, 6.2-6.5: reply order is per channel, not global. A failed
start does not spend the one-success budget. No-reply requests still take effect when
accepted. Unknown/unsupported requests always fail. -/
def answerRequest (c : Config) (s : State) (ch : Channel) (accepted : Bool) : State :=
  match s.requestsIn ch.localId with
  | [] => s
  | q :: tail =>
    let ok := accepted && requestAllowed c ch q.request && c.authorizeRequest s.auth.user q.request
    let s := { s with requestsIn := fun id => if id = ch.localId then tail else s.requestsIn id }
    let s := if ok then applyRequest c s ch q.request else s
    { s with ready := s.ready ++ requestReply ch.peer q.wantReply ok }

/-- RFC 4254 sections 6.3.2, 7.2: outgoing forwarded opens correspond to an actual listener
and its address scope, not exact wildcard string equality. -/
def outgoingOpenAllowed (c : Config) (s : State) : ChanType → Bool
  | .forwardedTcpip addr port _ _ =>
      s.localForwards.any (fun f => f.port == port && c.listenerMatches (Ssh.bindScope f.address) addr)
  | .x11 .. => (x11Grant s false).isSome
  | .session | .directTcpip .. => true
  | .other .. => false

/-- RFC 4254 sections 5.1, 6.3.2, 7.2: a local open reserves its number until a reply, and
spends a single X11 grant before another open can race it. -/
def openLocal (c : Config) (s : State) (id : UInt32) (kind : ChanType) : State :=
  let s := match kind, x11Grant s false with
    | .x11 .., some ch => putChannel s { ch with x11Used := true }
    | _, _ => s
  { s with
    openings := s.openings ++ [⟨id, none, c.receiveWindow, c.receiveMaxPacket, kind, false⟩],
    ready := s.ready ++ [.channelOpen id c.receiveWindow c.receiveMaxPacket kind]
  }

/-- RFC 4254 sections 5.2, 6.6: preserve actual bytes and their extended type. Reserve the
shared window on enqueue to prevent overlapping sends. -/
def sendData (s : State) (ch : Channel) (kind : Option UInt32) (bytes : Bytes) : State :=
  let s := putChannel s { ch with sendWindow := ch.sendWindow - bytes.length }
  { s with ready := s.ready ++ [match kind with
    | none => .channelData ch.peer bytes
    | some code => .channelExtendedData ch.peer code bytes] }

/-- RFC 4254 sections 5.2-5.3: consume a prefix of the oldest received segment. Draining
data does not itself grant new receive window space. -/
def readData (s : State) (ch : Channel) (n : Nat) : State :=
  match ch.buffered with
  | [] => s
  | (kind, bytes) :: tail =>
    let s := putChannel s { ch with buffered := if n = bytes.length then tail
      else (kind, bytes.drop n) :: tail }
    { s with notices := s.notices ++ [.data ch.localId kind (bytes.take n)] }

/-- RFC 4254 sections 6.5, 6.10: sending a program's exit status creates a close obligation.
It does not forbid data before EOF or the eventual CLOSE. -/
def reportExit (s : State) (ch : Channel) (r : ChanReq) : State :=
  let s := putChannel s { ch with exitReported := true }
  { s with ready := s.ready ++ [.channelRequest ch.peer false r] }

/-- RFC 4253 section 9, RFC 4252 section 4: elapsed milliseconds, never an arbitrary
replacement clock. Authentication expiry also runs during rekey. -/
def tick (c : Config) (s : State) (elapsed : Nat) : State :=
  let s := { s with now := s.now + elapsed }
  if (activeService s).isNone && c.authTimeout ≤ s.now then disconnect s 14
  else if rekeyDue s && s.exchange.isNone then beginExchange c s else s

/-- RFC 4253 sections 6.4, 9: the adapter reports actual wire octets as it
serializes each committed packet, carrying its epoch. Another packet cannot
be committed before this accounting. Thus an undrained output queue cannot
hide a gigabyte of sends from the rekey rule. A NEWKEYS packet is charged to
its old epoch; counts for an old epoch do not consume the new key's budget.
Reports are measured by the adapter, not invented by an application. -/
def transmitted (c : Config) (s : State) (epoch bytes : Nat) : State :=
  let s := { s with unaccounted := none }
  let s := if epoch = s.sendEpoch then { s with transmitted := s.transmitted + bytes } else s
  if rekeyDue s && s.exchange.isNone then beginExchange c s else s

/-- RFC 4253 sections 4, 6-11; RFC 4252 sections 4-9; RFC 4254 sections 4-8. Receive events
are authenticated decoded packets from the adapter. Local commands never supply
cryptographic success or a replacement protocol state. -/
inductive Input where
  | identify
  /-- RFC 4253 section 4.2: content of a line to be terminated with CR LF. -/
  | preamble (text : Bytes)
  | peerIdentification (identification : Identification)
  | invalidIdentification
  | receive (packet : Received)
  | transportError (reason : UInt32)
  | transportLost
  | process
  | rekey
  | flushTransport
  | flushService
  | transmitted (epoch bytes : Nat)
  | tick (elapsed : Nat)
  | banner (text language : Bytes)
  | sendGeneric (message : Message)
  | answerOpen (localId : UInt32) (accepted : Bool) (reason : UInt32)
  | answerGlobal (accepted : Bool) (allocated : UInt32)
  | answerRequest (localId : UInt32) (accepted : Bool)
  | openLocal (kind : ChanType)
  | globalRequest (wantReply : Bool) (request : GlobalReq)
  | channelRequest (localId : UInt32) (wantReply : Bool) (request : ChanReq)
  | sendData (localId : UInt32) (kind : Option UInt32) (bytes : Bytes)
  | endOutput (localId : UInt32)
  | closeChannel (localId : UInt32)
  | grantWindow (localId : UInt32) (bytes : UInt32)
  | read (localId : UInt32) (bytes : Nat)
  | deliverEof (localId : UInt32)
  | programExit (localId : UInt32) (exit : ChanReq)
  | closeAfterExit (localId : UInt32)
  | retire (localId : UInt32)
  | disconnect (reason : UInt32)
  | drainTransport
  | drainNotice
  deriving Repr

/-- RFC 4254 sections 6.2-6.10: session originators request ptys/programs, the execution
side sends flow-control and exit notices; other channel types have no assigned requests
in this RFC. This transport server may originate a session; a peer client is expected to
reject that open (section 6.1 SHOULD). -/
def outgoingRequestAllowed (ch : Channel) (r : ChanReq) : Bool :=
  ch.kind == .session && !ch.closing && !ch.receivedClose &&
    match r with
    | .ptyReq .. | .x11Req .. | .env .. | .shell | .exec .. | .subsystem .. |
        .windowChange .. | .signal .. => ch.localSession
    | .xonXoff .. => !ch.localSession
    | .exitStatus .. | .exitSignal .. | .other .. => false

/-- RFC 4254 section 6.3.1: a locally originated X11 request uses a fresh fake random
cookie. The real cookie from the local command stays at the X11 service, which receives
the mapping through its notification queue. -/
def localRequestValue (c : Config) (s : State) : ChanReq → ChanReq
  | .x11Req single protocol _ screen =>
      .x11Req single protocol (c.crypto.fakeX11Cookie c.connection s.randomIndex) screen
  | r => r

/-- RFC 4254 sections 5.4, 6.3.1: commit an application request in order; cookie replacement
happens only at the dedicated X11 service boundary. -/
def localRequest (c : Config) (s : State) (ch : Channel) (reply : Bool) (r : ChanReq) : State :=
  let value := localRequestValue c s r
  let s := { s with ready := s.ready ++ [.channelRequest ch.peer reply value] }
  match r with
  | .x11Req _ protocol real _ =>
      { s with
        randomIndex := s.randomIndex + 1,
        notices := s.notices ++ [.x11Cookie ch.localId protocol (c.crypto.fakeX11Cookie c.connection s.randomIndex) real]
      }
  | _ => s

/-- RFC 4253 section 7.1: while our exchange is active only transport messages and that
exchange's method packets may be sent; no second KEXINIT. -/
def transportSendAllowed (s : State) (m : Message) : Bool :=
  match s.exchange with
  | some x => if x.ownSent && !x.sentNewkeys then duringKex m && m.number != 20 else true
  | none => true

/-- RFC 4253 section 11.2-11.3: discretionary generic transport output. -/
def genericSend : Message → Bool
  | .ignore .. | .debug .. => true
  | _ => false

/-- RFC 4252 section 5.1: no next authentication request or later service packet is
processed until the previous request's response has been sent. Other transport traffic
is always received, including during this pause. -/
def processEnabled (s : State) : Bool := !s.inbox.isEmpty && !s.auth.busy

/-- RFC 4254 sections 5.2 and 6.6: whether `receiveData` appends `data` to `ch`:
a confirmed channel that has received neither EOF nor CLOSE, data within its
maximum packet, and some of it inside the window. -/
def appendsData (ch : Channel) (data : Bytes) : Bool :=
  ch.confirmed && !ch.receivedEof && !ch.receivedClose &&
    decide (data.length ≤ ch.ownMax.toNat) && !(data.take ch.receiveWindow).isEmpty

/-- RFC 4254 sections 5.2 and 6.6: the oldest packet is data `process` would
append (admitted for the connection service while it is active, `appendsData`)
to a channel that already holds `bufferLimit` received segments. Processing
waits until the application reads; the window bounds the bytes, this bounds
the entries. Data `process` would refuse as a protocol error never waits: its
disconnect stays enabled. -/
def bufferFull (c : Config) (s : State) : Bool :=
  match s.inbox with
  | p :: _ => p.serviceAllowed && connectionActive s && match p.packet.message with
    | .channelData id data | .channelExtendedData id _ data => match channel s id with
      | some ch => appendsData ch data && decide (c.bufferLimit ≤ ch.buffered.length)
      | none => false
    | _ => false
  | [] => false

/-- RFC 4254 sections 4 and 5.4: the oldest packet is a request `process`
would queue for the application while its queue is full: admitted for the
connection service while it is active, and either a global request with
`globalLimit` undecided, or a channel request that is not a notice on a
confirmed channel that has not received or sent CLOSE, with `requestLimit`
undecided. Processing waits until the application answers the oldest. The
application answers by position (`answerGlobal`, `answerRequest`), so
evicting a request it was shown would let its answer apply to a later
request it has not seen. A request `process` would refuse as a protocol
error (not admitted, or for a closed or unconfirmed channel) never waits:
its disconnect stays enabled. -/
def requestFull (c : Config) (s : State) : Bool :=
  match s.inbox with
  | p :: _ => p.serviceAllowed && connectionActive s && match p.packet.message with
    | .globalRequest _ _ => decide (0 < c.globalLimit ∧ c.globalLimit ≤ s.globalIn.length)
    | .channelRequest id _ r => match channel s id with
      | some ch => !ch.receivedClose && ch.confirmed && !ch.closing && !isNotice r &&
          decide (0 < c.requestLimit ∧ c.requestLimit ≤ (s.requestsIn id).length)
      | none => false
    | _ => false
  | [] => false

/-- Whether the engine keeps a received service packet whole, with its
payload. `process` reads nothing of a USERAUTH_REQUEST but the request
(never its payload), so the engine keeps one as a small record instead.
Every other packet is kept whole, since `process` may hand its payload to
the application (`Notice.serviceMessage`) or keep its byte strings;
`Config.keptLimit` bounds how many wait. -/
def Message.kept : Message → Bool
  | .userauthRequest .. => false
  | _ => true

/-- The payload octets of the waiting packets that are not kept whole
(`Config.inboxPayloadLimit`). -/
def recordPayload (s : State) : Nat :=
  ((s.inbox.filter (fun p => !Message.kept p.packet.message)).map (·.packet.payload.length)).sum

/-- RFC 4253 sections 4, 6, 11.3 and 11.4: admission happens before the next
packet is pulled from the ordered stream. The packet may be a DEBUG message
whose notice `receive` adds at once, so admission needs room for one notice
as well as one inbox entry, and for one packet kept whole
(`Config.keptLimit`), with the records' payload under its limit
(`Config.inboxPayloadLimit`): which packet comes next is not known before it
is pulled. Full storage leaves that packet with the provider. This is
backpressure, not a protocol refusal. Transport flow control belongs to the
provider. Packet processing and output and notice draining remain available.
Other retained resources need their own admission rules.

DEVIATION from RFC 4253 section 7.1: these limits bound the peer's in-flight
messages that wait while processing waits for an authentication reply (see
"Deviation from RFC 4253 section 7.1" in the file's header). -/
def receiveRoom (c : Config) (s : State) : Prop :=
  s.inbox.length < c.inboxLimit ∧
    (s.inbox.filter (fun p => Message.kept p.packet.message)).length < c.keptLimit ∧
    recordPayload s < c.inboxPayloadLimit ∧ s.notices.length < c.noticeLimit

/-- Reserve one transport reply before processing a packet or accepting a
local generic message. Exchange packets do not need this reservation. -/
def transportRoom (c : Config) (s : State) : Prop :=
  s.transportReady.length < c.transportLimit

/-- Commit a wire output only when the writer has room. Disconnect and
transport loss use their fixed terminal reserve instead. -/
def outputRoom (c : Config) (s : State) : Prop := s.output.length < c.outputLimit

theorem initial_output_room (c : Config) (valid : c.Valid) : outputRoom c (initial c) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, positive, _⟩ := valid
  exact positive

def readyRoom (c : Config) (s : State) : Prop := s.ready.length < c.readyLimit

/-- A peer CLOSE can discharge every pending reply for its channel in
one operation. Reserve that whole batch before processing any packet.

DEVIATION from RFC 4253 section 7.1: during a key re-exchange this is where
the "arbitrary number of messages that may be in-flight" becomes a bounded
number. Nothing in `ready` can be sent until our NEWKEYS (`maySendService`),
so once `readyLimit - requestLimit` answers wait, `process` waits too. -/
def readyBatchRoom (c : Config) (s : State) : Prop :=
  s.ready.length + (c.requestLimit + 1) ≤ c.readyLimit

/-- Whether the engine keeps a waiting service message whole. A message that
is only numbers is kept as a small record instead: the answers to the peer's
requests, opens and closes (REQUEST_SUCCESS, whose only data is a bound port,
REQUEST_FAILURE, CHANNEL_OPEN_CONFIRMATION, CHANNEL_OPEN_FAILURE,
CHANNEL_SUCCESS, CHANNEL_FAILURE, CHANNEL_CLOSE) and CHANNEL_WINDOW_ADJUST
and CHANNEL_EOF. The engine sends CHANNEL_OPEN_CONFIRMATION with no
type-specific data and CHANNEL_OPEN_FAILURE with an empty description and
language tag (`answerOpen`, `receiveOpen`). Every other message carries byte
strings and is kept whole; `Config.heldLimit` bounds how many wait. -/
def Message.held : Message → Bool
  | .requestSuccess _ | .requestFailure | .channelOpenConfirmation .. |
    .channelOpenFailure .. | .channelWindowAdjust .. | .channelEof _ |
    .channelClose _ | .channelSuccess _ | .channelFailure _ => false
  | _ => true

/-- Room for one more waiting message that is kept whole
(`Config.heldLimit`). The application's commands that queue one need it;
the API is busy without it. -/
def heldRoom (c : Config) (s : State) : Prop :=
  (s.ready.filter Message.held).length < c.heldLimit

/-- The oldest packet is one `process` answers with a message kept whole
(a SERVICE_REQUEST, answered by SERVICE_ACCEPT, or a USERAUTH_REQUEST,
answered by a message of the authentication protocol) while `heldLimit` such
messages wait. Processing waits until one is sent. `process` answers every
other packet with records only, so this never holds for a message of the
connection protocol, and a full `heldLimit` does not stop the in-flight
messages of RFC 4253 section 7.1. -/
def heldFull (c : Config) (s : State) : Bool :=
  match s.inbox with
  | p :: _ => (match p.packet.message with
      | .serviceRequest _ | .userauthRequest .. => true
      | _ => false) && decide (c.heldLimit ≤ (s.ready.filter Message.held).length)
  | [] => false

/-- Ordinary work reserves notice space before it starts. One additional
entry covers a two-notice process result, and one terminal entry remains
available for failure even when ordinary notice admission is blocked. -/
def noticeRoom (c : Config) (s : State) : Prop := s.notices.length < c.noticeLimit

/-- RFC 4254 section 5.1: a local open needs a free entry in the configured
channel table, which channels and pending opens share. -/
def channelRoom (c : Config) (s : State) : Prop :=
  s.channels.length + s.openings.length < c.channelLimit

/-- Global calls queued for transmission, including no-reply calls. -/
def globalRequests (messages : List Message) : List GlobalReq :=
  messages.filterMap (fun m => match m with | .globalRequest _ r => some r | _ => none)

/-- Engine policy at the local API: every queued global call spends a
slot. A sent reply-wanted call retains it until the peer reply (RFC 4254
section 4); a no-reply call releases it when sent. -/
def pendingGlobalReplies (s : State) : Nat :=
  s.globalOut.length + (globalRequests s.ready).length +
    (globalRequests s.transportReady).length

/-- RFC 4253 section 7.1: first exchange follows identification; a server may send KEXINIT
before receiving the client's line. No method is run until both identifications and
KEXINITs are known. -/
inductive EngineStep (c : Config) : State → Input → State → Prop where
  | identify (s) (live : s.closed = false) (once : s.identificationSent = false)
      (room : outputRoom c s) :
      EngineStep c s .identify { s with
        identificationSent := true,
        output := s.output ++ [.identification c.identification]
      }
  | preamble (s text) (live : s.closed = false) (before : s.identificationSent = false)
      (notSshPrefix : text.take 4 ≠ «name» "SSH-")
      (utf8 : (String.fromUTF8? (ByteArray.mk text.toArray)).isSome = true)
      (line : 10 ∉ text ∧ 13 ∉ text) (room : outputRoom c s) :
      EngineStep c s (.preamble text) { s with output := s.output ++ [.preamble text] }
  | peerIdentification (s v) (live : s.closed = false) (once : s.peerIdentification = none)
      (valid : c.codec.identificationValid v = true) (version : v.proto = «name» "2.0") :
      EngineStep c s (.peerIdentification v) { s with peerIdentification := some v }
  | invalidIdentification (s) (live : s.closed = false) :
      EngineStep c s .invalidIdentification (disconnect s 8)
  | receive (s p) (live : s.closed = false) (identified : s.peerIdentification.isSome = true)
      (ours : s.identificationSent = true) (room : receiveRoom c s) :
      EngineStep c s (.receive p) (receive c s p)
  /-- RFC 4253 section 11.1: provider diagnostics use a sender-valid
  disconnect reason before committing a farewell packet. -/
  | transportError (s reason) (live : s.closed = false)
      (reasonValid : s.identificationSent = true → Ssh.disconnectReasonSendable reason = true) :
      EngineStep c s (.transportError reason) (disconnect s reason)
  /-- The byte stream can no longer carry SSH. Cancel wire output rather
  than attempting a disconnect packet on the failed transport. -/
  | transportLost (s) (live : s.closed = false) :
      EngineStep c s .transportLost
        (stop { s with output := [], unaccounted := none } Ssh.SSH_DISCONNECT_CONNECTION_LOST)
  | transportLostClosed (s) (closed : s.closed = true) :
      EngineStep c s .transportLost { s with output := [.close], unaccounted := none }
  | process (s) (live : s.closed = false) (enabled : processEnabled s = true)
      (room : transportRoom c s) (serviceRoom : readyBatchRoom c s)
      (notices : noticeRoom c s) (buffers : bufferFull c s = false)
      (requests : requestFull c s = false) (held : heldFull c s = false) :
      EngineStep c s .process (process c s)
  | rekey (s) (live : s.closed = false) (ours : s.identificationSent = true)
      (idle : s.exchange = none) :
      EngineStep c s .rekey (beginExchange c s)
  | flushTransport (s m tail) (live : s.closed = false)
      (room : outputRoom c s)
      (notices : noticeRoom c s)
      (accounted : s.unaccounted = none)
      (head : s.transportReady = m :: tail)
      (fresh : keysSpent s = false)
      (allowed : transportSendAllowed s m = true)
      (valid : c.codec.messageSendValid m = true)
      (fits : c.codec.sendFits s.sendMaterial m = true) :
      EngineStep c s .flushTransport (flushTransport c s)
  /-- RFC 4251 section 9.3.3: "peers MUST rekey before a wrap of the sequence numbers".
  When only the last sequence number under the current keys is left (the peer did not
  complete the exchange `rekeyDue` began, after 2^28 packets), a waiting transport message
  is not sent: the last number carries DISCONNECT KEY_EXCHANGE_FAILED (RFC 4253 section
  11.1) and the connection ends. -/
  | transportKeysSpent (s m tail) (live : s.closed = false)
      (accounted : s.unaccounted = none)
      (head : s.transportReady = m :: tail) (spent : keysSpent s = true) :
      EngineStep c s .flushTransport (disconnect s 3)
  | flushService (s m tail) (live : s.closed = false)
      (room : outputRoom c s)
      (notices : noticeRoom c s)
      (accounted : s.unaccounted = none)
      (head : s.ready = m :: tail) (fresh : keysSpent s = false)
      (allowed : maySendService s = true)
      (valid : c.codec.messageSendValid m = true)
      (fits : c.codec.sendFits s.sendMaterial m = true) :
      EngineStep c s .flushService (flushService c s)
  /-- RFC 4251 section 9.3.3: as `transportKeysSpent`, for a waiting service message. -/
  | serviceKeysSpent (s m tail) (live : s.closed = false)
      (head : s.ready = m :: tail) (spent : keysSpent s = true) :
      EngineStep c s .flushService (disconnect s 3)
  | transmitted (s epoch bytes) (live : s.closed = false) (pending : s.unaccounted = some epoch) :
      EngineStep c s (.transmitted epoch bytes) (transmitted c s epoch bytes)
  | tick (s elapsed) (live : s.closed = false) :
      EngineStep c s (.tick elapsed) (tick c s elapsed)
  | banner (s text language) (live : s.closed = false) (serviceRoom : readyRoom c s) (held : heldRoom c s)
      (started : s.service = some («name» "ssh-userauth")) (before : s.auth.accepted = false)
      (noSuccess : Ssh.Msg.userauthSuccess ∉ s.ready)
      (valid : c.codec.messageSendValid (.userauthBanner text language) = true)
      (fits : c.codec.sendFits s.sendMaterial (.userauthBanner text language) = true) :
      EngineStep c s (.banner text language)
        { s with ready := s.ready ++ [.userauthBanner text language] }
  | sendGeneric (s m) (live : s.closed = false) (identified : s.identificationSent = true)
      (room : transportRoom c s)
      (kind : genericSend m = true) (valid : c.codec.messageSendValid m = true)
      (fits : c.codec.sendFits s.sendMaterial m = true) :
      EngineStep c s (.sendGeneric m) { s with transportReady := s.transportReady ++ [m] }
  | answerOpen (s o accepted reason) (live : s.closed = false) (serviceRoom : readyRoom c s)
      (pending : o ∈ s.openings) (remote : o.peer.isSome = true)
      (reasonValid : 1 ≤ reason.toNat ∧ reason.toNat ≤ 4 ∨ 0xFE000000 ≤ reason.toNat) :
      EngineStep c s (.answerOpen o.localId accepted reason) (answerOpen c s o accepted reason)
  | answerGlobal (s accepted allocated) (live : s.closed = false) (serviceRoom : readyRoom c s) (pending : s.globalIn ≠ []) :
      EngineStep c s (.answerGlobal accepted allocated) (answerGlobal c s accepted allocated)
  | answerRequest (s ch accepted) (live : s.closed = false) (serviceRoom : readyRoom c s) (notices : noticeRoom c s) (known : channel s ch.localId = some ch)
      (notClosing : ch.closing = false) (pending : s.requestsIn ch.localId ≠ []) :
      EngineStep c s (.answerRequest ch.localId accepted) (answerRequest c s ch accepted)
  | openLocal (s kind id) (live : s.closed = false) (serviceRoom : readyRoom c s) (held : heldRoom c s) (service : connectionActive s = true)
      (channels : channelRoom c s)
      (number : allocate s = some id)
      (permitted : outgoingOpenAllowed c s kind = true)
      (authorized : c.authorizeOpen s.auth.user kind = true)
      (valid : c.codec.messageSendValid (.channelOpen id c.receiveWindow c.receiveMaxPacket kind) = true)
      (fits : c.codec.sendFits s.sendMaterial (.channelOpen id c.receiveWindow c.receiveMaxPacket kind) = true) :
      EngineStep c s (.openLocal kind) (openLocal c s id kind)
  | globalRequest (s reply request) (live : s.closed = false) (serviceRoom : readyRoom c s) (held : heldRoom c s) (service : connectionActive s = true)
      (replyRoom : pendingGlobalReplies s < c.globalLimit)
      (valid : c.codec.messageSendValid (.globalRequest reply request) = true)
      (fits : c.codec.sendFits s.sendMaterial (.globalRequest reply request) = true) :
      EngineStep c s (.globalRequest reply request)
        { s with ready := s.ready ++ [.globalRequest reply request] }
  | channelRequest (s ch reply request) (live : s.closed = false) (serviceRoom : readyRoom c s) (held : heldRoom c s)
      (notices : noticeRoom c s) (known : channel s ch.localId = some ch) (allowed : outgoingRequestAllowed ch request = true)
      (confirmed : ch.confirmed = true)
      (noReply : isNotice request = true → reply = false)
      (startReply : Ssh.isProgramReq request = true → reply = true)
      (valid : c.codec.messageSendValid (.channelRequest ch.peer reply (localRequestValue c s request)) = true)
      (fits : c.codec.sendFits s.sendMaterial (.channelRequest ch.peer reply (localRequestValue c s request)) = true) :
      EngineStep c s (.channelRequest ch.localId reply request)
        (localRequest c s ch reply request)
  | sendData (s ch kind bytes) (live : s.closed = false) (serviceRoom : readyRoom c s) (held : heldRoom c s) (known : channel s ch.localId = some ch)
      (confirmed : ch.confirmed = true)
      (notClosing : ch.closing = false ∧ ch.receivedClose = false ∧ ch.sentEof = false)
      (window : bytes.length ≤ ch.sendWindow) (packet : bytes.length ≤ ch.peerMax.toNat)
      (valid : c.codec.messageSendValid (match kind with
        | none => .channelData ch.peer bytes | some k => .channelExtendedData ch.peer k bytes) = true)
      (fits : c.codec.sendFits s.sendMaterial (match kind with
        | none => .channelData ch.peer bytes | some k => .channelExtendedData ch.peer k bytes) = true) :
      EngineStep c s (.sendData ch.localId kind bytes) (sendData s ch kind bytes)
  | endOutput (s ch) (live : s.closed = false) (serviceRoom : readyRoom c s) (known : channel s ch.localId = some ch)
      (notClosing : ch.closing = false ∧ ch.receivedClose = false ∧ ch.sentEof = false) :
      EngineStep c s (.endOutput ch.localId)
        { putChannel s { ch with sentEof := true } with ready := s.ready ++ [.channelEof ch.peer] }
  | closeChannel (s ch) (live : s.closed = false) (serviceRoom : readyBatchRoom c s) (known : channel s ch.localId = some ch)
      (notClosing : ch.closing = false) :
      EngineStep c s (.closeChannel ch.localId) (closeChannel s ch)
  | grantWindow (s ch bytes) (live : s.closed = false) (serviceRoom : readyRoom c s) (known : channel s ch.localId = some ch)
      (notClosing : ch.closing = false ∧ ch.receivedClose = false)
      (bounded : ((ByteStream.Credit.ofWindow ch.receiveWindow).grant bytes.toNat windowLimit).isSome) :
      EngineStep c s (.grantWindow ch.localId bytes)
        { putChannel s { ch with receiveWindow := ch.receiveWindow + bytes.toNat } with
          ready := s.ready ++ [.channelWindowAdjust ch.peer bytes] }
  | read (s ch n kind bytes tail) (notices : noticeRoom c s) (known : channel s ch.localId = some ch)
      (head : ch.buffered = (kind, bytes) :: tail) (length : 0 < n ∧ n ≤ bytes.length) :
      EngineStep c s (.read ch.localId n) (readData s ch n)
  | deliverEof (s ch) (notices : noticeRoom c s) (known : channel s ch.localId = some ch)
      (eof : ch.receivedEof = true) (once : ch.eofDelivered = false) (empty : ch.buffered = []) :
      EngineStep c s (.deliverEof ch.localId)
        { putChannel s { ch with eofDelivered := true } with notices := s.notices ++ [.eof ch.localId] }
  | programExit (s ch r) (live : s.closed = false) (serviceRoom : readyRoom c s) (held : heldRoom c s) (known : channel s ch.localId = some ch)
      (execution : ch.kind = .session ∧ ch.localSession = false)
      (notClosing : ch.closing = false) (once : ch.exitReported = false)
      (kind : (∃ n, r = .exitStatus n) ∨ (∃ n d m l, r = .exitSignal n d m l))
      (valid : c.codec.messageSendValid (.channelRequest ch.peer false r) = true)
      (fits : c.codec.sendFits s.sendMaterial (.channelRequest ch.peer false r) = true) :
      EngineStep c s (.programExit ch.localId r) (reportExit s ch r)
  | closeAfterExit (s ch) (live : s.closed = false) (serviceRoom : readyBatchRoom c s) (known : channel s ch.localId = some ch)
      (owed : ch.exitReported = true) (notClosing : ch.closing = false) :
      EngineStep c s (.closeAfterExit ch.localId) (closeChannel s ch)
  /-- RFC 4254 section 5.3: once CLOSE went both ways, buffered data drained and
  any EOF was delivered, the channel and its pending requests are erased (core's
  `Admission.eraseKey` and `Admission.clearAt`), so its number may be reused. Unlike
  HTTP/2's reclamation, this step emits a notice and needs room for it. -/
  | retire (s ch) (notices : noticeRoom c s) (known : channel s ch.localId = some ch)
      (closed : ch.sentClose = true ∧ ch.receivedClose = true) (drained : ch.buffered = [])
      (eofFirst : ch.receivedEof = true → ch.eofDelivered = true) :
      EngineStep c s (.retire ch.localId) { s with
        channels := Admission.eraseKey Channel.localId ch.localId s.channels, requestsIn := Admission.clearAt [] s.requestsIn ch.localId, requestsOut := Admission.clearAt [] s.requestsOut ch.localId, notices := s.notices ++ [.closed ch.localId] }
  /-- RFC 4253 section 11.1: an invalid local reason is refused by the API;
  the sender's table and private-use ranges also apply to this path. -/
  | disconnect (s reason) (live : s.closed = false)
      (reasonValid : s.identificationSent = true → Ssh.disconnectReasonSendable reason = true) :
      EngineStep c s (.disconnect reason) (disconnect s reason)
  | drainTransport (s out tail) (head : s.output = out :: tail) :
      EngineStep c s .drainTransport { s with output := tail }
  | drainNotice (s out tail) (head : s.notices = out :: tail) :
      EngineStep c s .drainNotice { s with notices := tail }

  /-- RFC 4254 section 5.2: the alternative to ignoring excess window data   is a protocol
error. This cannot be used for valid within-window data. -/
  | excessError (s p tail ch) (bytes : Bytes) (kind : Option UInt32)
      (live : s.closed = false) (enabled : processEnabled s = true)
      (head : s.inbox = p :: tail) (service : connectionActive s = true)
      (allowed : p.serviceAllowed = true) (known : channel s ch.localId = some ch)
      (message : p.packet.message = (match kind with
        | none => .channelData ch.localId bytes
        | some code => .channelExtendedData ch.localId code bytes))
      (excess : ch.receiveWindow < bytes.length) :
      EngineStep c s .process (disconnect { s with inbox := tail } 2)

  /-- RFC 4254 section 5.2, RFC 4253 section 6.1 (owner decision 7): data reserved
  before a rekey that the new framing cannot carry whole is sent in pieces. The step
  sends the `splitCut` prefix, under the same conditions as `flushService`, and keeps
  the rest at the head of `ready` in the same place, so it needs no spare entry. Window
  reservations and byte order are preserved; this is not a second reservation. -/
  | splitData (s peer) (bytes : Bytes) (tail : List Message) (kind : Option UInt32)
      (live : s.closed = false) (room : outputRoom c s) (notices : noticeRoom c s)
      (accounted : s.unaccounted = none)
      (head : s.ready = dataMsg peer kind bytes :: tail) (fresh : keysSpent s = false)
      (allowed : maySendService s = true)
      (whole : c.codec.messageSendValid (dataMsg peer kind bytes) = false ∨
        c.codec.sendFits s.sendMaterial (dataMsg peer kind bytes) = false)
      (cut : splitCut c s.sendMaterial < bytes.length)
      (valid : c.codec.messageSendValid
        (dataMsg peer kind (bytes.take (splitCut c s.sendMaterial))) = true)
      (fits : c.codec.sendFits s.sendMaterial
        (dataMsg peer kind (bytes.take (splitCut c s.sendMaterial))) = true) :
      EngineStep c s .flushService
        (emit { s with ready := dataMsg peer kind (bytes.drop (splitCut c s.sendMaterial)) :: tail }
          (dataMsg peer kind (bytes.take (splitCut c s.sendMaterial))))

  /-- RFC 4253 sections 6.1, 11.1: an impossible non-data output is a local   transport
failure, not permission to drop an owed reply and continue.   Locally supplied oversized
requests should instead be refused at enqueue. -/
  | outputFailure (s m tail)
      (live : s.closed = false) (head : s.ready = m :: tail)
      (bad : c.codec.messageSendValid m = false ∨ c.codec.sendFits s.sendMaterial m = false)
      (notData : ∀ r d, m ≠ .channelData r d)
      (notExtended : ∀ r k d, m ≠ .channelExtendedData r k d) :
      EngineStep c s .flushService (disconnect s 2)

  /-- RFC 4253 sections 6.1, 7.1, 8: an oversized configured host-key blob
  or transport reply must fail the exchange instead of leaving a required
  transport response permanently disabled by the adapter's size bound. -/
  | transportOutputFailure (s m tail)
      (live : s.closed = false) (accounted : s.unaccounted = none)
      (head : s.transportReady = m :: tail)
      (bad : c.codec.messageSendValid m = false ∨ c.codec.sendFits s.sendMaterial m = false) :
      EngineStep c s .flushTransport (disconnect s (if 20 ≤ m.number && m.number ≤ 49 then 3 else 2))

/-- RFC 4253 section 11.1, RFC 4254 sections 4-8: local API misuse is reported to its
caller. Peer messages and protocol work cannot take this escape path. In particular,
receive/process/flush/rekey are not commands. -/
def applicationCommand : Input → Bool
  | .banner .. | .sendGeneric .. | .answerOpen .. | .answerGlobal .. |
    .answerRequest .. | .openLocal .. | .globalRequest .. | .channelRequest .. |
    .sendData .. | .endOutput .. | .closeChannel .. | .grantWindow .. |
    .read .. | .programExit .. | .disconnect .. | .preamble .. => true
  | _ => false

/-- RFC 4253 section 4.2, RFC 4254 sections 5-6: draining observes exactly the oldest queued
output, retaining complete messages and data. -/
inductive Observation where
  | none
  | transport (output : Option TransportOutput)
  | notice (notice : Option Notice)
  | refused
  deriving Repr

/-- RFC 4253 section 4.2, RFC 4254 sections 5-6: the queue head is returned before the
corresponding drain step removes it. -/
def observe (s : State) : Input → Observation
  | .drainTransport => .transport s.output.head?
  | .drainNotice => .notice s.notices.head?
  | _ => .none

/-- RFC 4253 sections 4, 6-11, RFC 4252 sections 4-9, RFC 4254 sections 4-8: the complete
engine interface. Only application commands can be refused as local misuse. Empty drains
are defined, including after disconnect. -/
inductive Transition (c : Config) : State → Input → Observation → State → Prop where
  | step (s i t) (config : c.Valid) (step : EngineStep c s i t) :
      Transition c s i (observe s i) t
  | refused (s i) (config : c.Valid) (application : applicationCommand i = true)
      (disabled : ¬∃ t, EngineStep c s i t) : Transition c s i .refused s
  | emptyTransport (s) (config : c.Valid) (empty : s.output = []) :
      Transition c s .drainTransport (.transport none) s
  | emptyNotice (s) (config : c.Valid) (empty : s.notices = []) :
      Transition c s .drainNotice (.notice none) s
  /-- RFC 4253 sections 7.1, 8, 11.1: failures require termination, but   usually do not
require a DISCONNECT packet. The service-rejection SHOULD   in section 10 is retained as
mandatory by excluding that reason here.   Only the newly generated farewell can be
omitted, never earlier output. -/
  | silentFailure (s i t packet reason desc lang)
      (config : c.Valid) (step : EngineStep c s i t)
      (input : (∃ p, i = .receive p) ∨ i = .process ∨
        (∃ r, i = .transportError r) ∨ i = .invalidIdentification)
      (closed : t.closed = true)
      (farewell : t.output = s.output ++ [.packet packet, .close])
      (message : packet.message = .disconnect reason desc lang)
      (notServiceRejection : reason ≠ 7) :
      Transition c s i (observe s i)
        { t with output := s.output ++ [.close], sendSequence := s.sendSequence }

/-- RFC 4253 sections 4.2, 7.1, 11.4, RFC 4254 sections 4, 5.1-5.4: classes of
mandatory local work. Application acceptance versus refusal is a choice within a class,
not a fairness demand to make both decisions. Reading a channel's buffered data is
mandatory too: `process` waits on a channel whose buffer is full (`bufferFull`,
RFC 4254 section 5.2), and only a read of that channel ends the wait. How much is
read is the application's choice. -/
inductive Work where
  | identify | initialExchange | process | transport | service | global
  | openReply (id : UInt32)
  | requestReply (id : UInt32)
  | eof (id : UInt32)
  | exitClose (id : UInt32)
  | retire (id : UInt32)
  | read (id : UInt32)
  deriving DecidableEq

/-- RFC 4253 sections 4.2, 7.1, 11.4, RFC 4254 sections 4-6: each work class is discharged
only by its actual engine action. -/
def workOf : Input → Option Work
  | .identify => some .identify
  | .rekey => some .initialExchange
  | .process => some .process
  | .flushTransport => some .transport
  | .flushService => some .service
  | .answerGlobal .. => some .global
  | .answerOpen id .. => some (.openReply id)
  | .answerRequest id .. => some (.requestReply id)
  | .deliverEof id => some (.eof id)
  | .closeAfterExit id => some (.exitClose id)
  | .retire id => some (.retire id)
  | .read id _ => some (.read id)
  | _ => none

/-- RFC 4253 sections 4.2, 7.1, 9: only initial exchange is compulsory without a time/byte
trigger. A rekey interrupted service step may become enabled repeatedly, so liveness
below uses recurring rather than continuous enablement. No obligation is discharged
merely by sending IGNORE forever. -/
def workEnabled (c : Config) (s : State) (w : Work) : Prop :=
  (w = .initialExchange → s.sessionId = none) ∧
  ∃ i t, workOf i = some w ∧ EngineStep c s i t

/-- RFC 4253 sections 4, 6-11, RFC 4252 sections 4-9, RFC 4254 sections 4-8: an infinite run
can include idle ticks or empty drains. -/
def Run (c : Config) (states : Nat → State) (inputs : Nat → Input)
    (observations : Nat → Observation) : Prop :=
  states 0 = initial c ∧ ∀ n, Transition c (states n) (inputs n) (observations n) (states (n + 1))

/-- RFC 4253 sections 4.2, 7.1, 11.4, RFC 4254 sections 4-6: mandatory work eventually runs
whenever it remains or becomes repeatedly possible. This rules out endless discretionary
sends/rekeys starving required replies. The work must actually run: an input of the
class that is refused (an application command with no enabled step, such as a read of
zero octets) does not discharge it. Waiting for a peer to finish an exchange is not
a local enabled action; clock advancement and draining outputs are environment duties. -/
def ConformingRun (c : Config) (states : Nat → State) (inputs : Nat → Input)
    (observations : Nat → Observation) : Prop :=
  Run c states inputs observations ∧
  ∀ w start, (∀ after, ∃ n, start ≤ n ∧ after ≤ n ∧ workEnabled c (states n) w) →
    ∃ n, start ≤ n ∧ workOf (inputs n) = some w ∧ observations n ≠ .refused

/-- RFC 4254 section 5.3: what a retirement step erases and what it keeps. The
channel's number no longer names a channel and its pending requests are gone;
every other channel and its requests stay; the transport output is untouched;
and exactly one `closed` notice is appended. SSH's retirement is not
output-free. -/
theorem EngineStep.retire_summary {c : Config} {s t : State} {id : UInt32}
    (step : EngineStep c s (.retire id) t) :
    channel t id = none ∧
    (∀ x ∈ s.channels, x.localId ≠ id → x ∈ t.channels) ∧
    t.requestsIn id = [] ∧ t.requestsOut id = [] ∧
    (∀ other, other ≠ id →
      t.requestsIn other = s.requestsIn other ∧ t.requestsOut other = s.requestsOut other) ∧
    t.notices = s.notices ++ [.closed id] ∧ t.output = s.output := by
  cases step with
  | retire ch =>
    refine ⟨?_, fun x member other => Admission.mem_eraseKey_of_ne member other,
      Admission.clearAt_self .., Admission.clearAt_self .., fun other different =>
        ⟨Admission.clearAt_of_ne _ _ different, Admission.clearAt_of_ne _ _ different⟩, rfl, rfl⟩
    rw [channel, List.find?_eq_none]
    intro x member same
    exact Admission.key_ne_of_mem_eraseKey member (by simpa using same)

/-! ## RFC examples and rejection checks

Wire examples are checked by the imported `SshProtoSpec`. These checks
exercise their engine-facing values and the state rules that accompany them.
-/

example : Ssh.terminalDimension none 0 0 = none ∧
    Ssh.terminalDimension none 80 640 = some (.characters 80) ∧
    Ssh.terminalDimension none 0 640 = some (.pixels 640) := by decide
example : firstCommon [«name» "3des-cbc", «name» "aes128-cbc"]
      [«name» "aes128-cbc", «name» "3des-cbc"] = some («name» "3des-cbc") ∧
    firstCommon [«name» "3des-cbc"] [«name» "aes128-cbc"] = none := by decide

namespace RfcExamples

/-- RFCs 4252, 4253 and 4254 section 3 supply foo and bar as channel data.
The channel numbers and windows are fixtures, not RFC example values. -/
private def dataChannel : Channel :=
  { localId := 4, peer := 7, kind := .session, localSession := false,
    confirmed := true, sendWindow := 6, receiveWindow := 6, peerMax := 3, ownMax := 3 }

private def dataState : State :=
  { accounts := fun _ => none, channels := [dataChannel] }

example : (sendData dataState dataChannel none («name» "foo")).ready =
      [.channelData 7 («name» "foo")] ∧
    (sendData dataState dataChannel none («name» "bar")).ready =
      [.channelData 7 («name» "bar")] := by decide

example : (receiveData dataState dataChannel none («name» "foo")).channels.map
      (fun ch => (ch.receiveWindow, ch.buffered)) = [(3, [(none, «name» "foo")])] ∧
    (receiveData dataState dataChannel (some 1) («name» "bar")).channels.map
      (fun ch => (ch.receiveWindow, ch.buffered)) = [(3, [(some 1, «name» "bar")])] := by decide

/-- Oversized channel data closes the connection; zero window never grows
because received bytes arrived. -/
example : (receiveData dataState dataChannel none («name» "four")).closed = true ∧
    (receiveData { dataState with channels := [{ dataChannel with receiveWindow := 0 }] }
      { dataChannel with receiveWindow := 0 }
      none («name» "foo")).channels.map (fun ch => (ch.receiveWindow, ch.buffered)) =
      [(0, [])] := by decide

/-- RFC 4253 sections 4.2 and 11.1: reject an invalid identification,
drain the close notification, then remain closed with empty transport drains. -/
private def rejectionStates (c : Config) : Nat → State
  | 0 => initial c
  | 1 => disconnect (initial c) 8
  | _ + 2 => { disconnect (initial c) 8 with output := [] }

private def rejectionInputs : Nat → Input
  | 0 => .invalidIdentification
  | _ + 1 => .drainTransport

private def rejectionObservations (c : Config) (n : Nat) : Observation :=
  observe (rejectionStates c n) (rejectionInputs n)

example (c : Config) (valid : c.Valid) :
    Run c (rejectionStates c) rejectionInputs (rejectionObservations c) := by
  refine ⟨rfl, ?_⟩
  intro n
  rcases n with _ | n
  · exact Transition.step _ _ _ valid (EngineStep.invalidIdentification _ rfl)
  rcases n with _ | n
  · exact Transition.step _ _ _ valid (EngineStep.drainTransport _ .close [] rfl)
  · exact Transition.emptyTransport _ valid rfl

example (c : Config) (valid : c.Valid) :
    ConformingRun c (rejectionStates c) rejectionInputs (rejectionObservations c) := by
  refine ⟨⟨rfl, ?_⟩, ?_⟩
  · intro n
    rcases n with _ | n
    · exact Transition.step _ _ _ valid (EngineStep.invalidIdentification _ rfl)
    rcases n with _ | n
    · exact Transition.step _ _ _ valid (EngineStep.drainTransport _ .close [] rfl)
    · exact Transition.emptyTransport _ valid rfl
  · intro w start recurring
    obtain ⟨n, _, later, enabled⟩ := recurring 2
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le later
    rw [Nat.add_comm 2 k] at enabled
    simp only [rejectionStates] at enabled
    rcases enabled with ⟨_, i, t, work, step⟩
    cases step <;> simp_all [rejectionStates, initial, disconnect, stop, channel, workOf]

/-- A purported run that identifies again after closure violates the engine
relation, even though its earlier rejection and drain are unchanged. -/
private def resumedInputs (n : Nat) : Input := if n = 2 then .identify else rejectionInputs n

example (c : Config) :
    ¬ Run c (rejectionStates c) resumedInputs
      (fun n => observe (rejectionStates c n) (resumedInputs n)) := by
  intro run
  have bad := run.2 2
  change Transition c (rejectionStates c 2) .identify .none (rejectionStates c 3) at bad
  have impossible (s t : State) (o : Observation) (closed : s.closed = true)
      (transition : Transition c s .identify o t) : False := by
    cases transition
    case step =>
      rename_i step
      cases step
      simp_all
    case refused =>
      have application : applicationCommand .identify = true := by assumption
      simp [applicationCommand] at application
    case silentFailure =>
      have input : (∃ p, Input.identify = .receive p) ∨ Input.identify = .process ∨
          (∃ r, Input.identify = .transportError r) ∨ Input.identify = .invalidIdentification := by
        assumption
      simp at input
  exact impossible _ _ _ rfl bad

end RfcExamples

/-! ## Interface in Lean

The INTERFACE section at the top of this file, as predicates. The engine
API is the existing relation: `Config` (with `Config.Valid`), `Input`,
`Observation`, `initial` and `Transition`. Below the engine is the
transport adapter, which uses the protocol codec (`Ssh.Interface`): it
reads the peer's identification and binary packets and gives the engine
`Input`s, and it writes the engine's `TransportOutput`s to the stream.
Beside it are the `Crypto` and `Codec` services of `Config`. This section
states what the engine assumes of each with the protocol package's
definitions, so the two specs meet in one place. Nothing here adds a rule:
the services' agreement with their standards is the INTERFACE text's
"Their implementations must implement their cited standards". -/

namespace Interface

/-! ### Services: hash and signature inputs, canonical encodings -/

/-- RFC 4251 section 5: the bytes of one typed hash or signature field. -/
def fieldBytes : Field → Bytes
  | .string b => Ssh.encStr b
  | .mpint v => Ssh.encMpint v
  | .byte b => [b]
  | .raw b => b

/-- RFC 4253 sections 7.2, 8, RFC 4252 sections 7, 9: a typed concatenation
is the concatenation of its fields' encodings. -/
def encodeFields : List Field → Bytes
  | [] => []
  | f :: fs => fieldBytes f ++ encodeFields fs

/-- What the engine assumes of the `Crypto` and `Codec` services of a
configuration, for the primitives `P`: each computes the protocol
package's function for its standard. Randomness of cookies, exponents and
fake X11 cookies is a property of the source, not of one value, and is not
stated here (protocol spec, `Prims`). -/
structure ServiceObligations (P : Ssh.Prims) (c : Config) : Prop where
  /-- RFC 4253 sections 7.2, 8, RFC 8268 section 3: the named hash (SHA-1 or SHA-256) of
  the fields' encoding. -/
  hash : ∀ alg fs, c.crypto.hash alg fs = alg.run P (encodeFields fs)
  /-- RFC 4253 sections 6.6, 8: the host signs H with the private key of each
  configured host key, in that key algorithm's signature format. -/
  sign : ∀ epoch alg h, alg ∈ Ssh.signingKeyAlgs → c.hostKey epoch alg ≠ [] →
    Ssh.SignatureVerifies P alg (c.hostKey epoch alg) (c.crypto.sign alg (c.hostKey epoch alg) h) h ∧
    -- RFC 8332 section 3: an RSA SHA-2 signature is sent at the length of the modulus.
    Ssh.SignatureSendValid alg (c.hostKey epoch alg) (c.crypto.sign alg (c.hostKey epoch alg) h)
  /-- RFC 4252 sections 7, 9: an authentication signature verifies exactly
  when `AuthSigVerifies` holds over the signed fields' encoding. -/
  verify : ∀ alg key fs sig, c.crypto.verify alg key fs sig = true ↔
    Ssh.AuthSigVerifies P alg key sig (encodeFields fs)
  /-- RFC 4253 section 4.2: the identification without CR LF. -/
  identificationBody : ∀ v, c.codec.identificationBody v = Ssh.identBody v
  /-- RFC 4253 section 4.2: the sender rules of an identification. -/
  identificationValid : ∀ v, c.codec.identificationValid v = true ↔ v.SendValid
  /-- RFC 4253 sections 7.1, 8: I_S is the encoded KEXINIT payload. -/
  kexPayload : ∀ k, c.codec.kexPayload k = Ssh.encodeMsg (.kexinit k)
  /-- RFC 4251-4254 sender rules: a server may send the message. -/
  messageSendValid : ∀ m, c.codec.messageSendValid m = true ↔ Ssh.MaySend .server m
  /-- RFC 4253 section 6.1: sizes are of the encoded payload. -/
  encodedSize : ∀ m, c.codec.encodedSize m = (Ssh.encodeMsg m).length
  /-- RFC 4254 section 7.1: "uint32 port that was bound on the server". -/
  boundPortData : ∀ p, c.codec.boundPortData p = Ssh.encU32 p
  /-- RFC 4254 section 7.1: a client reads that port back. -/
  parseBoundPort : ∀ p, c.codec.parseBoundPort (Ssh.encU32 p) = some p

/-- RFC 4253 section 8: the engine's exchange hash is the protocol's, with
V_C the peer's identification, V_S the configured one, I_C the peer's
KEXINIT payload as received and I_S the encoding of the engine's offer, under
the method's hash `alg`. -/
theorem exchangeFields_hash {P : Ssh.Prims} {c : Config} (h : ServiceObligations P c)
    (alg : Ssh.HashAlg) {s : State} {x : Exchange} {vC : Identification}
    (hv : s.peerIdentification = some vC) (host : Bytes) (e f k : Int) :
    c.crypto.hash alg (exchangeFields c s x host e f k) =
      Ssh.exchangeHash (alg.run P) vC c.identification x.peerPayload
        (Ssh.encodeMsg (.kexinit x.own)) host e f k := by
  simp [exchangeFields, hv, h.hash, h.identificationBody, h.kexPayload, encodeFields,
    fieldBytes, Ssh.exchangeHash, Ssh.exchangeHashInput, List.append_assoc]

/-- RFC 4252 section 7: the engine's publickey fields encode to the
protocol's signed data. -/
theorem publickeySignedData_bytes (sid user service alg key : Bytes) :
    encodeFields (publickeySignedData sid user service alg key) =
      Ssh.publickeySignedData sid user service alg key := by
  simp [publickeySignedData, Ssh.publickeySignedData, encodeFields, fieldBytes, Ssh.encBool,
    «name», Ssh.nm, List.append_assoc]
  rfl

/-- RFC 4252 section 9: the engine's hostbased fields encode to the
protocol's signed data. -/
theorem hostbasedSignedData_bytes (sid user service alg key host clientUser : Bytes) :
    encodeFields (hostbasedSignedData sid user service alg key host clientUser) =
      Ssh.hostbasedSignedData sid user service alg key host clientUser := by
  simp [hostbasedSignedData, Ssh.hostbasedSignedData, encodeFields, fieldBytes,
    «name», Ssh.nm, List.append_assoc]
  rfl

/-! ### Key epochs -/

/-- The direction's algorithms and keys in a material, as the protocol's
epoch state; `none` material is the initial state (RFC 4253 sections 6,
6.4). `none` for an algorithm outside RFC 4253. -/
def epochOf : Option Material → Ssh.Dir → Option Ssh.EpochState
  | none, _ => some Ssh.EpochState.initial
  | some m, d =>
    let keys := match d with
      | .c2s => m.clientToServer
      | .s2c => m.serverToClient
    let (cn, mn, zn) := Ssh.dirAlgNames m.negotiated d
    do
      let c ← Ssh.cipherAlgOf cn
      let a ← Ssh.macAlgOf mn
      let z ← Ssh.compAlgOf zn
      pure ⟨c, a, z, keys.iv, keys.encryption, keys.integrity⟩

theorem extendKey_prefix (cr : Crypto) (alg : Ssh.HashAlg) (k : Int) (h : Bytes) :
    ∀ n acc, acc <+: extendKey cr alg k h n acc
  | 0, _ => List.prefix_refl _
  | n + 1, acc => (List.prefix_append acc _).trans (extendKey_prefix cr alg k h n _)

/-- With the protocol's hash, the protocol's extension, which stops once
it has enough bytes, is a prefix of the engine's, which runs its full
count. -/
theorem extendKey_agrees {P : Ssh.Prims} {cr : Crypto} {alg : Ssh.HashAlg}
    (hsha : ∀ fs, cr.hash alg fs = alg.run P (encodeFields fs)) (k : Int) (h : Bytes)
    (need : Nat) :
    ∀ fuel n acc, fuel ≤ n →
      Ssh.extendKey (alg.run P) k h need fuel acc <+: extendKey cr alg k h n acc
  | 0, n, acc, _ => by simpa [Ssh.extendKey] using extendKey_prefix cr alg k h n acc
  | fuel + 1, 0, _, hle => absurd hle (by omega)
  | fuel + 1, n + 1, acc, hle => by
    simp only [Ssh.extendKey, extendKey]
    split
    · exact (List.prefix_append acc _).trans (extendKey_prefix cr alg k h n _)
    · have := extendKey_agrees hsha k h need fuel n
        (acc ++ alg.run P (Ssh.encMpint k ++ h ++ acc)) (by omega)
      simpa [hsha, encodeFields, fieldBytes, List.append_assoc] using this

/-- The protocol's extension yields at least `need` bytes when every hash
output is nonempty. -/
theorem extendKey_length {hash : Ssh.Bytes → Ssh.Bytes} (hlen : ∀ b, 0 < (hash b).length)
    (k : Int) (h : Bytes) (need : Nat) :
    ∀ fuel acc, need ≤ acc.length + fuel → need ≤ (Ssh.extendKey hash k h need fuel acc).length
  | 0, acc, hn => by simpa [Ssh.extendKey] using hn
  | fuel + 1, acc, hn => by
    simp only [Ssh.extendKey]
    split
    · assumption
    · apply extendKey_length hlen k h need fuel
      have := hlen (Ssh.encMpint k ++ h ++ acc)
      simp only [List.length_append]
      omega

/-- RFC 4253 section 7.2: the engine's key derivation is the protocol's, with the same
hash. -/
theorem deriveKey_agrees {P : Ssh.Prims} {cr : Crypto} {alg : Ssh.HashAlg}
    (hsha : ∀ fs, cr.hash alg fs = alg.run P (encodeFields fs))
    (hlen : ∀ b, 0 < (alg.run P b).length)
    (k : Int) (h sid : Bytes) (letter : UInt8) (n : Nat) :
    deriveKey cr alg k h sid letter n = Ssh.deriveKey (alg.run P) k h letter sid n := by
  have hfirst : cr.hash alg [.mpint k, .raw h, .byte letter, .raw sid] =
      alg.run P (Ssh.encMpint k ++ h ++ [letter] ++ sid) := by
    simp [hsha, encodeFields, fieldBytes, List.append_assoc]
  unfold deriveKey Ssh.deriveKey
  rw [hfirst]
  obtain ⟨t, ht⟩ := extendKey_agrees hsha k h n n n
    (alg.run P (Ssh.encMpint k ++ h ++ [letter] ++ sid)) (Nat.le_refl n)
  have hl := extendKey_length hlen k h n n (alg.run P (Ssh.encMpint k ++ h ++ [letter] ++ sid))
    (by omega)
  rw [← ht, List.take_append_of_le_length hl]

/-- RFC 4253 sections 7.2, 7.3: the material the engine derives in an
exchange with a DH method of section 8 or RFC 9142 section 3.2.2, under that
method's hash, is, in each direction, the epoch the protocol derives from
that exchange's K and H (`Ssh.epochFromKex`). So the adapter's obligations
below, stated over the protocol's key epochs, can be met with the engine's
own materials. -/
theorem deriveMaterial_epoch {P : Ssh.Prims} {cr : Crypto}
    (hsha : ∀ alg fs, cr.hash alg fs = alg.run P (encodeFields fs))
    (hlen : ∀ (alg : Ssh.HashAlg) b, 0 < (alg.run P b).length)
    {n : Negotiated} {m : Kex} (hk : kexOf n.kex = some m) (k : Int) (h sid : Bytes)
    (d : Ssh.Dir) :
    epochOf (some (deriveMaterial cr m.hash n k h sid)) d =
      Ssh.epochFromKex P sid d ⟨n, k, h⟩ := by
  obtain ⟨G, hG, _, _, _, hGh⟩ := kexOf_group hk
  have hhash : Ssh.kexHashOf P n.kex = some (m.hash.run P) := by
    simp [Ssh.kexHashOf, hG, hGh]
  cases d <;>
  · simp only [epochOf, Ssh.epochFromKex, hhash, deriveMaterial, Ssh.dirAlgNames,
      Ssh.dirLetters]
    cases Ssh.cipherAlgOf _ <;> cases Ssh.macAlgOf _ <;> cases Ssh.compAlgOf _ <;>
      simp [deriveKey_agrees (hsha m.hash) (hlen m.hash), Ssh.ivC2S, Ssh.ivS2C,
        Ssh.encKeyC2S, Ssh.encKeyS2C, Ssh.macKeyC2S, Ssh.macKeyS2C]

/-- The materials of a direction's epochs 1, 2, ... are the protocol's
epochs for the key exchange outputs `kexes`. -/
def MaterialsAt (P : Ssh.Prims) (d : Ssh.Dir) (mats : List Material)
    (kexes : List Ssh.KexOutput) : Prop :=
  mats.length = kexes.length ∧
    ∀ e m, mats[e]? = some m → epochOf (some m) d = Ssh.epochAt P d kexes (e + 1)

/-! ### Below the engine: the transport adapter -/

/-- RFC 4253 section 4.2: the engine input for the client's identification
line read from the front of the stream, with the bytes after it. A line
that is not yet complete gives nothing. A line `recvClientIdent` accepts
that also follows the sender rules is delivered; any other line, rejected
or breaking a sender rule (in lenient mode a line of 254 bytes before LF
has 256 with CR LF), is `invalidIdentification`. -/
def IdentInput (mode : Ssh.IdentMode) (bytes : Bytes) : Option (Input × Bytes) → Prop
  | none => Ssh.recvClientIdent mode bytes = .error .incomplete
  | some (i, rest) =>
    match Ssh.recvClientIdent mode bytes with
    | .ok (v, r) => rest = r ∧
        ((v.SendValid ∧ i = .peerIdentification v) ∨ (¬ v.SendValid ∧ i = .invalidIdentification))
    | .error .incomplete => False
    | .error _ => i = .invalidIdentification

/-- RFC 4251 section 7, RFC 4253 section 12, RFC 4252 section 6, RFC 4254
section 5.4: the context a received payload decodes in at engine state `s`.
Numbers 30-49 are those of the exchange's negotiated method; a client
sends no 60-79 (RFC 4252 section 6), so they have no meaning at this
server; a channel request's names are those of the type of the channel its
recipient number names. -/
def recvCtx (s : State) (payload : Bytes) : Ssh.Ctx where
  kex := match s.exchange with
    | some x => x.negotiated.map (fun n => Ssh.kexKind n.kex)
    | none => none
  auth := .other
  channelType := match payload with
    | 98 :: body => match Ssh.pU32.run body with
      | .ok (recipient, _) => (channel s recipient).map (·.kind)
      | .error _ => none
    | _ => none

/-- RFC 4253 sections 6.4, 7.1, 11, RFC 4251 sections 5-7: the engine input
for one received payload (decrypted, MAC checked, decompressed) at engine
state `s`. The payload is kept as received. The discarded wrong guess is
not decoded (RFC 4253 section 7.1: "silently ignored"): it is delivered as
its number and the bytes after it, the form the protocol relation gives it
(`Ssh.RecvMatches`), so strict KEX can judge its number (`strictRefuses`).
Any other payload is the message it decodes to, or, when it does not decode
or breaks a sender rule the receiver chooses to enforce (`RecvAllowed`), a
protocol error. -/
def PayloadInput (s : State) (payload : Bytes) : Input → Prop
  | .receive p => p.payload = payload ∧
      ((skipping s = true ∧ p.message = .unrecognized (payload.headD 0) payload.tail) ∨
        (skipping s = false ∧ Ssh.RecvAllowed (recvCtx s payload) payload (.accept p.message)))
  | .transportError r => skipping s = false ∧ r = Ssh.SSH_DISCONNECT_PROTOCOL_ERROR ∧
      ((∃ e, Ssh.RecvAllowed (recvCtx s payload) payload (.reject e)) ∨
        ∃ m, Ssh.RecvAllowed (recvCtx s payload) payload (.rejectContent m))
  | _ => False

/-- Every payload has an input, so `Obligations.deliver` can be met. -/
theorem payloadInput_total (s : State) (payload : Bytes) : ∃ i, PayloadInput s payload i := by
  cases hs : skipping s
  · cases hd : Ssh.decodeMsg (recvCtx s payload) payload with
    | ok m => exact ⟨.receive ⟨m, payload⟩, rfl, Or.inr ⟨hs, hd⟩⟩
    | error e => exact ⟨.transportError Ssh.SSH_DISCONNECT_PROTOCOL_ERROR, hs, rfl, Or.inl ⟨e, hd⟩⟩
  · exact ⟨.receive ⟨.unrecognized (payload.headD 0) payload.tail, payload⟩, rfl, Or.inl ⟨hs, rfl⟩⟩

/-- Every stream prefix has an identification result, so
`Obligations.identify` can be met. -/
theorem identInput_total (mode : Ssh.IdentMode) (bytes : Bytes) :
    ∃ r, IdentInput mode bytes r := by
  cases hr : Ssh.recvClientIdent mode bytes with
  | ok res =>
    obtain ⟨v, rest⟩ := res
    by_cases hv : v.SendValid
    · exact ⟨some (.peerIdentification v, rest), by simp [IdentInput, hr, hv]⟩
    · exact ⟨some (.invalidIdentification, rest), by simp [IdentInput, hr, hv]⟩
  | error e =>
    cases e
    case incomplete => exact ⟨none, hr⟩
    all_goals exact ⟨some (.invalidIdentification, []), by simp [IdentInput, hr]⟩

/-- RFC 4253 sections 6-6.4, 7.3: the server-to-client packet bytes for the
engine's stamped packets, from the first packet of the connection. Each
packet's material is the protocol's epoch for some key exchange outputs,
its sequence number is the protocol's (`Ssh.seqAt`): its position mod 2^32,
or, on a connection with strict KEX, its position since the last NEWKEYS
(strict KEX section 3.3; the engine restarts its stamps there, `sentEffects`).
Its epoch is the number of NEWKEYS packets before it, and the bytes are a
sending direction for the encoded messages (`Ssh.SendDirectionOk`):
compressed, padded, MACed with the stamp's keys and sequence number, and
encrypted as one stream per epoch.

RFC 4253 section 7.3: NEWKEYS "is sent with the old keys and algorithms.
All messages sent after this message MUST use the new keys and
algorithms." So a packet's key epoch is fixed by the NEWKEYS packets before
it, as `Ssh.SendDirectionOk` encrypts it, and a stamp naming another epoch
names keys the packet is not sent with. Without the epoch conjunct, outputs
whose stamps disagree with the NEWKEYS count counted as transmittable, and
no `write` could serve both them and their extensions
(`SshSatisfiable.Conflict`). -/
def SentWire (P : Ssh.Prims) (peer : Ssh.Limits) (pkts : List Packet) (wire : Bytes) : Prop :=
  ∃ (strict : Ssh.Strict) (kexes : List Ssh.KexOutput),
    (∀ p ∈ pkts, epochOf p.material .s2c = Ssh.epochAt P .s2c kexes p.epoch) ∧
    (∀ i p, pkts[i]? = some p →
      p.sequence.toNat = Ssh.seqAt strict [] (pkts.map (fun p => Ssh.encodeMsg p.message)) i) ∧
    Ssh.SendDirectionOk P .s2c kexes peer (pkts.map (fun p => Ssh.encodeMsg p.message)) wire
      strict ∧
    (∀ i p, pkts[i]? = some p →
      p.epoch = Ssh.epochIdx (pkts.map (fun p => Ssh.encodeMsg p.message)) i)

/-- RFC 4253 sections 4.2, 6: the bytes for the engine's transport outputs,
from the start of the connection: other lines, each ending in CR LF, then
the identification line, then binary packets, then possibly the end of the
stream (`close`). Before the identification only other lines and the end
of the stream can be output (a rejected client line closes the connection
before this server identifies). -/
def Transmits (P : Ssh.Prims) (peer : Ssh.Limits) (outs : List TransportOutput)
    (wire : Bytes) : Prop :=
  (∃ (pre : List Bytes) (closed : Bool),
    outs = pre.map .preamble ++ (if closed then [.close] else []) ∧
    (∀ l ∈ pre, ¬ Ssh.startsWithSSH l ∧ ¬ l.contains 10) ∧
    wire = (pre.map (fun l => l ++ [13, 10])).flatten) ∨
  ∃ (pre : List Bytes) (v : Identification) (pkts : List Packet) (closed : Bool)
    (greeting packets : Bytes),
    outs = pre.map .preamble ++ [.identification v] ++ pkts.map .packet ++
      (if closed then [.close] else []) ∧
    wire = greeting ++ packets ∧
    Ssh.ServerGreetingSendValid (pre.map (fun l => (l, true))) v greeting ∧
    SentWire P peer pkts packets

/-! ### The engine API -/

/-- An engine implementation over its own state `σ`. Rust: the SSH server
engine with its transport adapter. `step` takes one input and returns the
observation, or `none` when the input is not enabled (a refused application
command is an observation, `.refused`). The adapter calls: `identify` reads
the client's line from the front of the stream; `payloads` gives the
payloads read from the packet bytes after it, for the connection's strict
KEX mode, the receive materials of epochs 1, 2, ... and the positions of
discarded guesses, which the engine knows; `deliver` turns one payload into
an input at the engine state it
arrives at; `write` gives the bytes for the transport outputs drained so
far, from the start of the connection. -/
structure Engine (σ : Type) where
  start : Config → σ
  step : σ → Input → Option (Observation × σ)
  view : σ → State
  identify : Bytes → Option (Input × Bytes)
  payloads : Ssh.Strict → List Material → List Nat → Bytes → List Bytes
  deliver : State → Bytes → Input
  write : List TransportOutput → Bytes

/-- The implementation states reachable from the start by accepted steps. -/
inductive Engine.Reachable {σ : Type} (impl : Engine σ) (c : Config) : σ → Prop
  | start : Engine.Reachable impl c (impl.start c)
  | step {st st' : σ} {i : Input} {o : Observation} :
      Engine.Reachable impl c st → impl.step st i = some (o, st') → Engine.Reachable impl c st'

/-- A sequence of implementation steps from the start is a spec `Run` when
every accepted step is a `Transition`. -/
theorem start_run {σ : Type} {impl : Engine σ} {c : Config}
    (hstart : impl.view (impl.start c) = initial c)
    (hstep : ∀ st i o st', Engine.Reachable impl c st → impl.step st i = some (o, st') →
      Transition c (impl.view st) i o (impl.view st'))
    (states : Nat → σ) (inputs : Nat → Input) (observations : Nat → Observation)
    (h0 : states 0 = impl.start c)
    (hs : ∀ n, impl.step (states n) (inputs n) = some (observations n, states (n + 1))) :
    Run c (fun n => impl.view (states n)) inputs observations := by
  have reach : ∀ n, Engine.Reachable impl c (states n) := by
    intro n
    induction n with
    | zero => rw [h0]; exact .start
    | succ n ih => exact .step ih (hs n)
  exact ⟨by simp [h0, hstart], fun n => hstep _ _ _ _ (reach n) (hs n)⟩

/-! ### Checks

RFC 4254 section 5.4: a request on the session channel whose local number
is 4 decodes with the session type's request names. The channel numbers
and windows are fixtures. -/

private def sessionChannel : Channel :=
  { localId := 4, peer := 7, kind := .session, localSession := false,
    confirmed := true, sendWindow := 6, receiveWindow := 6, peerMax := 3, ownMax := 3 }

example : (recvCtx { accounts := fun _ => none, channels := [sessionChannel] }
      (Ssh.encodeMsg (.channelRequest 4 true .shell))).channelType = some .session ∧
    (recvCtx { accounts := fun _ => none, channels := [sessionChannel] }
      (Ssh.encodeMsg (.channelRequest 5 true .shell))).channelType = none := by decide

example : PayloadInput { accounts := fun _ => none, channels := [sessionChannel] }
      (Ssh.encodeMsg (.channelRequest 4 true .shell))
      (.receive ⟨.channelRequest 4 true .shell, Ssh.encodeMsg (.channelRequest 4 true .shell)⟩) :=
  ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩


/-! ### Obligations -/

/-- What an engine implementation proves for a configuration `c`, the
primitives `P`, its identification receive mode, its own receive limits
and the limits it assumes of the peer (`Ssh.defaultPeerLimits` unless the
peer's identification says more, RFC 4253 section 6.1). -/
structure Obligations {σ : Type} (P : Ssh.Prims) (mode : Ssh.IdentMode) (own peer : Ssh.Limits)
    (c : Config) (impl : Engine σ) : Prop where
  /-- RFC 4253 sections 4.2, 6.4: the engine starts in `initial`. -/
  start : c.Valid → impl.view (impl.start c) = initial c
  /-- Every accepted input is a transition of this spec, with its
  observation. -/
  step : c.Valid → ∀ st i o st', Engine.Reachable impl c st → impl.step st i = some (o, st') →
    Transition c (impl.view st) i o (impl.view st')
  /-- Every input this spec allows is accepted. -/
  accepts : c.Valid → ∀ st i o t, Engine.Reachable impl c st →
    Transition c (impl.view st) i o t → (impl.step st i).isSome = true
  /-- The configuration's services compute the protocol's functions. -/
  services : ServiceObligations P c
  /-- RFC 4253 section 6.1: the receive limits are at least 32768 and 35000. -/
  limits : Ssh.RecvLimits own
  /-- RFC 4253 section 4.2: the client's identification line. -/
  identify : ∀ b, IdentInput mode b (impl.identify b)
  /-- Each received payload becomes its input. -/
  deliver : ∀ s b, PayloadInput s b (impl.deliver s b)
  /-- RFC 4253 sections 6-6.4, 7.3, strict KEX section 3.3: only payloads of
  packets a receiver may accept are read, under the epochs of the receive
  materials and the sequence numbers of the connection's strict KEX mode. -/
  readSound : ∀ strict mats kexes ignored wire, MaterialsAt P .c2s mats kexes →
    Ssh.RecvDirectionSound P .c2s kexes own wire (impl.payloads strict mats ignored wire)
      ignored strict
  /-- RFC 4253 section 6.1: every payload a conforming client sends within
  the limits is read. -/
  readComplete : ∀ strict mats kexes ignored wire, MaterialsAt P .c2s mats kexes →
    Ssh.RecvDirectionComplete P .c2s kexes own wire (impl.payloads strict mats ignored wire)
      ignored strict
  /-- More bytes only append payloads. -/
  readPrefix : ∀ strict mats ignored wire more,
    impl.payloads strict mats ignored wire <+: impl.payloads strict mats ignored (wire ++ more)

  /-- RFC 4253 sections 4.2, 6: outputs that some bytes carry are written as
  such bytes. -/
  write : ∀ outs, (∃ wire, Transmits P peer outs wire) → Transmits P peer outs (impl.write outs)
  /-- More outputs only append bytes. -/
  writePrefix : ∀ outs more, impl.write outs <+: impl.write (outs ++ more)

end Interface

end SshSpec
