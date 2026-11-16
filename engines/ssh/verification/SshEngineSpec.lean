module
public import Mathlib.Tactic
public import SshProtoSpec
@[expose] public section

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
| 4253 6.5, 8.1, 8.2 | Support group1-sha1 and group14-sha1 | `Algorithms.Valid`, `groupPrime` |
| 4253 6.6 | Support ssh-dss; know key type and use the matching signature identifier | `Algorithms.Valid`, `Config.hostKey`, `Crypto.sign`, `Ssh.SignatureVerifies` |
| 4253 7, 7.1 | Process the correct optimistic guess; silently discard exactly the next packet for a wrong guess | `wrongGuess`, `receiveKexinit`, `receive` |
| 4253 7, 7.1 | Run the correct exchange after a discarded guess | `receiveDh`, `EngineStep.flushTransport`, `ConformingRun` |
| 4253 7.1 | Nonempty algorithm lists contain valid names in preference order; first is the guess | `offerValid`, `Codec.messageSendValid`, `Ssh.KexInit.SendValid`, `negotiate` |
| 4253 7.1 | Generate a random cookie | `Crypto.cookie`, `Config.Valid`, `freshOffer` |
| 4253 7.1 | Choose the first suitable common client key exchange and host key; disconnect on failure | `negotiate`, `receiveKexinit`, `offerValid` |
| 4253 7.1 | Choose first common client cipher, MAC and compression separately for both directions; disconnect on failure | `firstCommon`, `negotiate`, `receiveKexinit` |
| 4253 7.1 | first_kex_packet_follows states whether a guessed packet follows | `freshOffer`, `wrongGuess`, `receiveKexinit` |
| 4253 7.1 | From own KEXINIT to NEWKEYS send only allowed transport, negotiation and exchange messages | `duringKex`, `transportSendAllowed`, `EngineStep.flushTransport`, `maySendService` |
| 4253 7.1 | Do not send service request/accept or another KEXINIT in that interval | `duringKex`, `transportSendAllowed` |
| 4253 7.1 | Continue receiving in-flight service messages before the peer KEXINIT during rekey | `mayReceiveService`, `receive`, `process` |
| 4253 7.2 | Use the exchange hash for the specified K/H/letter/session-id key derivation | `Crypto.sha1`, `deriveKey`, `deriveMaterial` |
| 4253 7.2 | Take key bytes from hash beginning; extend long keys | `deriveKey`, `extendKey` |
| 4253 7.3 | Switch send keys after sending NEWKEYS, receive keys after receiving it | `emit`, `sentEffects`, `receiveNewkeys` |
| 4253 8 | Do not send or accept DH values outside 1 through p-1 | `receiveDh`, `Crypto.exponent`, `Config.Valid` |
| 4253 8 | Apply the signature to H, not its unhashed input | `receiveDh`, `exchangeFields`, `Crypto.sign` |
| 4253 9 | Respond to a new KEXINIT, preserve the server role | `receiveKexinit`, `beginExchange`, `ConformingRun` |
| 4253 10 | Reject unsupported/forbidden services by disconnecting; otherwise send SERVICE_ACCEPT | `process`, `flushService`, `ConformingRun` |
| 4253 11.1 | Process DISCONNECT and accept/send no further protocol data | `receive`, `stop`, `disconnect`, `EngineStep` |
| 4253 11.2 | Understand and ignore IGNORE after identification | `receive` |
| 4253 11.3 | Understand DEBUG | `receive` |
| 4253 11.4 | Unrecognized messages receive FIFO UNIMPLEMENTED replies and are otherwise ignored | `process`, `receive`, `flushTransport`, `ConformingRun` |
| 4252 4, 5.2 | Never advertise none; accept it exactly when no authentication is needed | `canContinue`, `authenticate`, `authComplete` |
| 4252 5 | Requests use the prescribed fields | `Message.userauthRequest`, `Ssh.decodeMsg`, `Ssh.encodeMsg` |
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
| 4254 5.1 | Unknown channel type fails with reason three | `receiveOpen` |
| 4254 5.2 | Support windows through 2^32-1, never increase above it | `windowLimit`, `receiveChannel`, `EngineStep.grantWindow` |
| 4254 5.2 | Advertised maximum fits receive transport; generated data fits send transport | `Config.Valid`, `Codec.channelAdvertisementFits`, `EngineStep.sendData`, `EngineStep.splitData` |
| 4254 5.3 | Return CLOSE on receiving CLOSE unless already sent | `receiveClose`, `closeChannel`, `flushService`, `ConformingRun` |
| 4254 6.2 | Ignore zero terminal dimensions | `dimension`, `applyRequest`, `Notice.terminal` |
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
-/

namespace SshSpec

/-! # SSH server engine

INTERFACE

One instance is one SSH transport server on an ordered, reliable, full duplex byte
stream. Inputs are the peer identification, authenticated and decoded protocol messages,
transport errors, application commands, and ticks measured in elapsed milliseconds.
Outputs are FIFO queues of identification/messages for the transport adapter and
notifications for the application. `Transition` is the complete engine relation;
`ConformingRun` also requires internal work to progress. A disabled application command
returns `refused`, not a peer protocol error. Queue insertion commits a send; the
adapter drains in order.

The protocol adapter implements SshProtoSpec: Ssh.Ident,
Ssh.KexInit, Ssh.Msg, Ssh.AuthMethod, Ssh.GlobalReq, Ssh.ChanType and Ssh.ChanReq
correspond to the local types documented below. All message fields are retained.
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
authorizes rejecting an otherwise valid received packet. -/

/-- RFC 4251 section 5, through all three assigned RFCs. -/
abbrev Bytes := List UInt8

/-- ASCII constants in RFC 4253 sections 7 and 10, RFC 4252 sections 4-9. -/
def name (s : String) : Bytes := s.toUTF8.data.toList

/-- RFC 4253 section 4.2. Duplicates protocol type `Ssh.Ident`, with the same fields; retain
this local name until the protocol-type deduplication. -/
structure Identification where
  proto : Bytes
  software : Bytes
  comments : Option Bytes
  deriving DecidableEq, Repr

/-- RFC 4253 section 7.1. Duplicates protocol type `Ssh.KexInit`, field for field. The
adapter validates sender syntax and preserves received reserved. -/
structure KexInit where
  cookie : Bytes
  kexAlgs : List Bytes
  hostKeyAlgs : List Bytes
  encC2S : List Bytes
  encS2C : List Bytes
  macC2S : List Bytes
  macS2C : List Bytes
  compC2S : List Bytes
  compS2C : List Bytes
  langC2S : List Bytes
  langS2C : List Bytes
  firstKexFollows : Bool
  reserved : UInt32
  deriving DecidableEq, Repr

/-- RFC 4252 sections 5, 7-9. Duplicates `Ssh.AuthMethod`. -/
inductive AuthMethod where
  | methodNone
  | publickeyQuery (alg blob : Bytes)
  | publickeySigned (alg key sig : Bytes)
  | password (pw : Bytes)
  | passwordChange (old new : Bytes)
  | hostbased (alg hostKey hostName clientUser sig : Bytes)
  | other (name fields : Bytes)
  deriving DecidableEq, Repr

/-- RFC 4254 sections 4, 7.1. Duplicates `Ssh.GlobalReq`. -/
inductive GlobalReq where
  | tcpipForward (addr : Bytes) (port : UInt32)
  | cancelTcpipForward (addr : Bytes) (port : UInt32)
  | other (name data : Bytes)
  deriving DecidableEq, Repr

/-- RFC 4254 sections 5.1, 6.1, 6.3.2, 7.2. Duplicates `Ssh.ChanType`. -/
inductive ChanType where
  | session
  | x11 (origAddr : Bytes) (origPort : UInt32)
  | forwardedTcpip (connAddr : Bytes) (connPort : UInt32) (origAddr : Bytes) (origPort : UInt32)
  | directTcpip (host : Bytes) (port : UInt32) (origAddr : Bytes) (origPort : UInt32)
  | other (name data : Bytes)
  deriving DecidableEq, Repr

/-- RFC 4254 sections 5.4, 6.2-6.10. Duplicates `Ssh.ChanReq`. -/
inductive ChanReq where
  | ptyReq (term : Bytes) (cols rows widthPx heightPx : UInt32) (modes : Bytes)
  | x11Req (single : Bool) (authProto authCookie : Bytes) (screen : UInt32)
  | env (name value : Bytes)
  | shell
  | exec (command : Bytes)
  | subsystem (name : Bytes)
  | windowChange (cols rows widthPx heightPx : UInt32)
  | xonXoff (clientCanDo : Bool)
  | signal (name : Bytes)
  | exitStatus (status : UInt32)
  | exitSignal (name : Bytes) (coreDumped : Bool) (msg lang : Bytes)
  | other (name data : Bytes)
  deriving DecidableEq, Repr

/-- RFC 4253 sections 7-11, RFC 4252 sections 5-9, RFC 4254 sections 4-7. Duplicates
protocol type `Ssh.Msg`, with matching constructor names and fields. Identification is
separate, since it is not a binary protocol message. -/
inductive Message where
  | disconnect (reason : UInt32) (desc lang : Bytes)
  | ignore (data : Bytes)
  | unimplemented (seq : UInt32)
  | debug (alwaysDisplay : Bool) (msg lang : Bytes)
  | serviceRequest (name : Bytes)
  | serviceAccept (name : Bytes)
  | kexinit (k : KexInit)
  | newkeys
  | kexdhInit (e : Int)
  | kexdhReply (hostKey : Bytes) (f : Int) (sig : Bytes)
  | userauthRequest (user service : Bytes) (method : AuthMethod)
  | userauthFailure (canContinue : List Bytes) (partialSuccess : Bool)
  | userauthSuccess
  | userauthBanner (msg lang : Bytes)
  | userauthPkOk (alg blob : Bytes)
  | userauthPasswdChangereq (prompt lang : Bytes)
  | globalRequest (wantReply : Bool) (req : GlobalReq)
  | requestSuccess (data : Bytes)
  | requestFailure
  | channelOpen (sender window maxPacket : UInt32) (t : ChanType)
  | channelOpenConfirmation (recipient sender window maxPacket : UInt32) (data : Bytes)
  | channelOpenFailure (recipient reason : UInt32) (desc lang : Bytes)
  | channelWindowAdjust (recipient bytesToAdd : UInt32)
  | channelData (recipient : UInt32) (data : Bytes)
  | channelExtendedData (recipient code : UInt32) (data : Bytes)
  | channelEof (recipient : UInt32)
  | channelClose (recipient : UInt32)
  | channelRequest (recipient : UInt32) (wantReply : Bool) (req : ChanReq)
  | channelSuccess (recipient : UInt32)
  | channelFailure (recipient : UInt32)
  | unrecognized (n : UInt8) (body : Bytes)
  deriving DecidableEq, Repr

/-- RFC 4253 sections 7.1, 12; RFC 4252 section 6; RFC 4254 section 9. Message numbers are
used here only for state-dependent dispatch. -/
def Message.number : Message → Nat
  | .disconnect .. => 1 | .ignore .. => 2 | .unimplemented .. => 3 | .debug .. => 4
  | .serviceRequest .. => 5 | .serviceAccept .. => 6 | .kexinit .. => 20 | .newkeys => 21
  | .kexdhInit .. => 30 | .kexdhReply .. => 31
  | .userauthRequest .. => 50 | .userauthFailure .. => 51 | .userauthSuccess => 52
  | .userauthBanner .. => 53 | .userauthPkOk .. => 60 | .userauthPasswdChangereq .. => 60
  | .globalRequest .. => 80 | .requestSuccess .. => 81 | .requestFailure => 82
  | .channelOpen .. => 90 | .channelOpenConfirmation .. => 91 | .channelOpenFailure .. => 92
  | .channelWindowAdjust .. => 93 | .channelData .. => 94 | .channelExtendedData .. => 95
  | .channelEof .. => 96 | .channelClose .. => 97 | .channelRequest .. => 98
  | .channelSuccess .. => 99 | .channelFailure .. => 100 | .unrecognized n _ => n.toNat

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

/-- RFC 4253 required and recommended capabilities; SHOULD is required here. Offers may omit
disabled algorithms: section 7.1 lists supported (allowed). -/
def Algorithms.Valid (a : Algorithms) : Prop :=
  name "diffie-hellman-group1-sha1" ∈ a.kex ∧
  name "diffie-hellman-group14-sha1" ∈ a.kex ∧
  name "ssh-dss" ∈ a.host ∧ name "ssh-rsa" ∈ a.host ∧
  name "3des-cbc" ∈ a.cipher ∧ name "aes128-cbc" ∈ a.cipher ∧
  name "hmac-sha1" ∈ a.mac ∧ name "hmac-sha1-96" ∈ a.mac ∧
  name "none" ∈ a.compression

/-- RFC 4253 sections 7.1, 8: both assigned DH methods require signatures, so a usable host
key must exist for the first common DH method selected. -/
structure Negotiated where
  kex : Bytes
  host : Bytes
  encC2S : Bytes
  encS2C : Bytes
  macC2S : Bytes
  macS2C : Bytes
  compC2S : Bytes
  compS2C : Bytes
  deriving DecidableEq, Repr

/-- RFC 4253 section 7.1: client preference wins independently per direction. -/
def firstCommon (client server : List Bytes) : Option Bytes :=
  client.find? (fun a => a ∈ server)

/-- RFC 4253 section 8: only methods defined by the assigned RFCs run here. -/
def dhMethod (a : Bytes) : Bool :=
  a == name "diffie-hellman-group1-sha1" || a == name "diffie-hellman-group14-sha1"

/-- RFC 4253 section 6.6: all host-key algorithms defined there can sign. -/
def signingHost (a : Bytes) : Bool :=
  ["ssh-dss", "ssh-rsa", "pgp-sign-rsa", "pgp-sign-dss"].any (fun s => a == name s)

/-- RFC 4253 section 6.3: initial IV length and encryption key length in octets, including
the twofish alias. None and stream ciphers have no IV. An unrecognized algorithm needs
its companion specification, not zero keys. -/
def cipherLengths (a : Bytes) : Option (Nat × Nat) :=
  if a = name "none" then some (0, 0)
  else if a = name "3des-cbc" then some (8, 24)
  else if a = name "arcfour" then some (0, 16)
  else if ["blowfish-cbc", "idea-cbc", "cast128-cbc"].any (fun n => a == name n) then some (8, 16)
  else if ["twofish256-cbc", "twofish-cbc", "aes256-cbc", "serpent256-cbc"].any
      (fun n => a == name n) then some (16, 32)
  else if ["twofish192-cbc", "aes192-cbc", "serpent192-cbc"].any
      (fun n => a == name n) then some (16, 24)
  else if ["twofish128-cbc", "aes128-cbc", "serpent128-cbc"].any
      (fun n => a == name n) then some (16, 16)
  else none

/-- RFC 4253 section 6.4: truncation changes the MAC digest size, not its key length.
Integrity keys E and F are required in addition to A-D. -/
def macKeyLength (a : Bytes) : Option Nat :=
  if a = name "none" then some 0
  else if a = name "hmac-sha1" || a = name "hmac-sha1-96" then some 20
  else if a = name "hmac-md5" || a = name "hmac-md5-96" then some 16
  else none

/-- RFC 4253 section 7.1: fail if any category lacks a common permitted algorithm. Language
lists are preferences that either side may ignore. -/
def negotiate (c s : KexInit) : Option Negotiated := do
  let host ← firstCommon (c.hostKeyAlgs.filter signingHost) s.hostKeyAlgs
  let kex ← firstCommon (c.kexAlgs.filter dhMethod) s.kexAlgs
  let ec ← firstCommon c.encC2S s.encC2S
  let es ← firstCommon c.encS2C s.encS2C
  let mc ← firstCommon c.macC2S s.macC2S
  let ms ← firstCommon c.macS2C s.macS2C
  let cc ← firstCommon c.compC2S s.compC2S
  let cs ← firstCommon c.compS2C s.compS2C
  return ⟨kex, host, ec, es, mc, ms, cc, cs⟩

/-- RFC 4253 section 7.1: discard exactly the packet after a wrong guess. -/
def wrongGuess (c s : KexInit) : Bool :=
  c.firstKexFollows && match negotiate c s with
    | none => true
    | some n => c.kexAlgs.head? != some n.kex || c.hostKeyAlgs.head? != some n.host

/-- RFC 4253 sections 8.1-8.2: the actual fixed groups, not caller-chosen primes. Group one
is Oakley group two despite its SSH name. -/
def groupPrime (method : Bytes) : Nat :=
  if method = name "diffie-hellman-group1-sha1" then
    0xFFFFFFFFFFFFFFFFC90FDAA22168C234C4C6628B80DC1CD129024E088A67CC74020BBEA63B139B22514A08798E3404DDEF9519B3CD3A431B302B0A6DF25F14374FE1356D6D51C245E485B576625E7EC6F44C42E9A637ED6B0BFF5CB6F406B7EDEE386BFB5A899FA5AE9F24117C4B1FE649286651ECE65381FFFFFFFFFFFFFFFF
  else
    0xFFFFFFFFFFFFFFFFC90FDAA22168C234C4C6628B80DC1CD129024E088A67CC74020BBEA63B139B22514A08798E3404DDEF9519B3CD3A431B302B0A6DF25F14374FE1356D6D51C245E485B576625E7EC6F44C42E9A637ED6B0BFF5CB6F406B7EDEE386BFB5A899FA5AE9F24117C4B1FE649286651ECE45B3DC2007CB8A163BF0598DA48361C55D39A69163FA8FD24CF5F83655D23DCA3AD961C62F356208552BB9ED529077096966D670C354E4ABC9804F1746C08CA18217C32905E462E36CE3BE39E772C180E86039B2783A2EC07A28FB5C55DF06F4C52C9DE2BCBF6955817183995497CEA956AE515D2261898FA051015728E5A8AACAA68FFFFFFFFFFFFFFFF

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
hash is SHA-1 in both assigned methods. -/
structure Crypto where
  sha1 : List Field → Bytes
  sign : Bytes → Bytes → Bytes → Bytes
  verify : Bytes → Bytes → List Field → Bytes → Bool
  cookie : Nat → Bytes
  /-- RFC 4254 section 6.3.1: fresh random fake cookie, already hex encoded. -/
  fakeX11Cookie : Nat → Bytes
  exponent : Nat → Nat → Nat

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
  parseBoundPort : Bytes → Option UInt32
  terminalModes : Bytes → List (UInt8 × UInt32)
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
def extendKey (crypto : Crypto) (k : Int) (h : Bytes) : Nat → Bytes → Bytes
  | 0, acc => acc
  | n + 1, acc => extendKey crypto k h n
      (acc ++ crypto.sha1 [.mpint k, .raw h, .raw acc])

/-- RFC 4253 section 7.2: start with HASH(K || H || X || session_id), take the required
prefix, extending with the same SHA-1 used for the exchange. -/
def deriveKey (crypto : Crypto) (k : Int) (h sid : Bytes) (letter : UInt8) (n : Nat) : Bytes :=
  (extendKey crypto k h n (crypto.sha1 [.mpint k, .raw h, .byte letter, .raw sid])).take n

/-- RFC 4253 section 7.2: A/C/E client to server; B/D/F server to client. -/
def deriveMaterial (c : Crypto) (n : Negotiated) (k : Int) (h sid : Bytes) : Material :=
  let cs := (cipherLengths n.encC2S).getD (0, 0)
  let sc := (cipherLengths n.encS2C).getD (0, 0)
  ⟨n, ⟨deriveKey c k h sid 65 cs.1, deriveKey c k h sid 67 cs.2, deriveKey c k h sid 69 ((macKeyLength n.macC2S).getD 0)⟩, ⟨deriveKey c k h sid 66 sc.1, deriveKey c k h sid 68 sc.2, deriveKey c k h sid 70 ((macKeyLength n.macS2C).getD 0)⟩⟩

/-- RFC 4252 sections 5, 7-9. Account facts are application storage, not peer claims.
Passwords here are mathematical normalized records, not a required plaintext storage
implementation. -/
structure Account where
  password : Option Bytes
  expired : Bool
  publicKeys : List (Bytes × Bytes)
  privileged : Bool

/-- RFC 4254 section 7.1: special bind-address scopes passed to the listener service;
domain-name resolution and local interface knowledge belong there. -/
inductive BindScope where
  | allFamilies | allV4 | allV6 | loopbackFamilies | loopbackV4 | loopbackV6
  | address (value : Bytes)
  deriving DecidableEq, Repr

/-- RFC 4254 section 7.1: preserve the distinct wildcard/loopback meanings. -/
def bindScope (addr : Bytes) : BindScope :=
  if addr = [] then .allFamilies
  else if addr = name "0.0.0.0" then .allV4
  else if addr = name "::" then .allV6
  else if addr = name "localhost" then .loopbackFamilies
  else if addr = name "127.0.0.1" then .loopbackV4
  else if addr = name "::1" then .loopbackV6 else .address addr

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
  authorizeForward : Bytes → BindScope → UInt32 → Bool
  listenerMatches : BindScope → Bytes → Bool
  portAvailable : List (BindScope × UInt32) → BindScope → UInt32 → Bool
  receiveWindow : UInt32
  receiveMaxPacket : UInt32

/-- RFC 4253 sections 6.2-6.6, 7.1, 8 and RFC 4252 sections 4, 7-8. Fresh random cookies are
16 bytes; random y is in (0,q). The SHA-1 output length is fixed. The source of entropy
must provide independent unpredictable draws. This length/range contract does not
purport to prove randomness. -/
def offerValid (c : Config) (epoch : Nat) : Prop :=
  let k := c.offer epoch
  k.kexAlgs ≠ [] ∧ k.hostKeyAlgs ≠ [] ∧
  k.encC2S ≠ [] ∧ k.encS2C ≠ [] ∧
  k.macC2S ≠ [] ∧ k.macS2C ≠ [] ∧
  k.compC2S ≠ [] ∧ k.compS2C ≠ [] ∧
  (∀ a ∈ k.kexAlgs, a ∈ c.algorithms.kex ∧ dhMethod a = true) ∧
  (∀ a ∈ k.hostKeyAlgs, a ∈ c.algorithms.host ∧ signingHost a = true ∧ c.hostKey epoch a ≠ []) ∧
  (∀ a ∈ k.encC2S ++ k.encS2C, a ∈ c.algorithms.cipher ∧ (cipherLengths a).isSome = true) ∧
  (∀ a ∈ k.macC2S ++ k.macS2C, a ∈ c.algorithms.mac ∧ (macKeyLength a).isSome = true) ∧
  (∀ a ∈ k.compC2S ++ k.compS2C, a ∈ c.algorithms.compression ∧ (a = name "none" ∨ a = name "zlib"))

/-- RFC 4253 sections 4.2, 6-9, RFC 4252 sections 4-9, RFC 4254 section 5.2: every epoch has
a valid allowed offer; algorithms and host keys may change at rekey, while receive
advertisements remain valid for live channels. The normalization functions implement RFC
4252 section 8's conversion to the local password encoding and RFC 4013 normalization at
the storage boundary. -/
def Config.Valid (c : Config) : Prop :=
  c.algorithms.Valid ∧ c.codec.identificationValid c.identification = true ∧
  c.identification.proto = name "2.0" ∧ (∀ epoch, offerValid c epoch) ∧
  (∀ i, (c.crypto.cookie i).length = 16) ∧
  (∀ i q, 1 < q → 0 < c.crypto.exponent i q ∧ c.crypto.exponent i q < q) ∧
  (∀ fields, (c.crypto.sha1 fields).length = 20) ∧
  (∀ material, 32768 ≤ c.codec.sendPayloadLimit material) ∧
  (∀ epoch i, c.codec.messageSendValid (.kexinit
    { c.offer epoch with cookie := c.crypto.cookie i, firstKexFollows := false, reserved := 0 }) = true) ∧
  c.codec.messageSendValid (.userauthPasswdChangereq c.changePrompt []) = true ∧
  c.codec.encodedSize (.userauthPasswdChangereq c.changePrompt []) ≤ 32768 ∧
  c.codec.channelAdvertisementFits c.receiveMaxPacket = true ∧
  (∀ user account, c.accounts user = some account → account.expired = true →
    c.passwordChangeSupported = true) ∧
  (∀ u s plan, plan ∈ c.plans u s → name "none" ∉ plan ∧
    ∀ m ∈ plan, m = name "publickey" ∨ m = name "password" ∨
      (m = name "hostbased" ∧ c.hostbasedSupported = true))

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
  | terminal (localId : UInt32) (width height : Option (Bool × UInt32))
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

/-- RFC 4253 sections 7.1, 7.3: remember whether service traffic was legal when received;
buffering during a local rekey cannot turn it into an error. -/
structure Inbound where
  packet : Received
  sequence : UInt32
  serviceAllowed : Bool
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
  { c.offer s.sendEpoch with cookie := c.crypto.cookie s.randomIndex, firstKexFollows := false, reserved := 0 }

/-- RFC 4253 sections 7.1, 9: either initial exchange or local rekey. -/
def beginExchange (c : Config) (s : State) : State :=
  let k := freshOffer c s
  { s with
    exchange := some { own := k },
    randomIndex := s.randomIndex + 1,
    transportReady := s.transportReady ++ [.kexinit k]
  }

/-- RFC 4253 section 9: after a gigabyte or hour, initiate as soon as there is no active
exchange. Rekeying does not clear channels or authentication. -/
def rekeyDue (s : State) : Bool :=
  s.sendMaterial.isSome && (1073741824 ≤ s.transmitted || 3600000 ≤ s.now - s.keySince)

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
  else if s.service = some (name "ssh-userauth") then none else s.service

/-- RFC 4254 section 4: this endpoint may use the connection protocol only after it has
actually started, whether authentication is required or waived by the service's
configured authorization policy. -/
def connectionActive (s : State) : Bool := activeService s == some (name "ssh-connection")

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
wraps exactly after 2^32 packets; rekey never resets it. -/
def emit (s : State) (m : Message) : State :=
  { s with
    sendSequence := s.sendSequence + 1,
    unaccounted := some s.sendEpoch,
    output := s.output ++ [.packet ⟨m, s.sendSequence, s.sendEpoch, s.sendMaterial⟩]
  }

/-- RFC 4253 sections 10, 11.1: an explicit farewell is supported. -/
def disconnect (s : State) (reason : UInt32) : State :=
  stop (if s.identificationSent then emit s (.disconnect reason [] []) else s) reason

/-- RFC 4253 sections 7.1, 9: preserve our outstanding offer on crossed KEXINIT; send a
reply only if we have not already started this exchange. -/
def receiveKexinit (c : Config) (s : State) (k : KexInit) (payload : Bytes) : State :=
  let s := if s.exchange.isNone then beginExchange c s else s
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

/-- RFC 4253 section 8: reject out-of-range e; compute f and K, sign H, keep the first H as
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
      else
        let p := groupPrime n.kex
        let q := (p - 1) / 2
        let y := c.crypto.exponent s.randomIndex q
        let f := (2 ^ y % p : Nat)
        let k := (e.toNat ^ y % p : Nat)
        if e < 1 || (p : Int) ≤ e || f < 1 || p ≤ f then disconnect s 3
        else
          let host := c.hostKey s.sendEpoch n.host
          let h := c.crypto.sha1 (exchangeFields c s x host e f k)
          let sid := s.sessionId.getD h
          { s with sessionId := some sid, randomIndex := s.randomIndex + 1, exchange := some { x with material := some (deriveMaterial c.crypto n k h sid) }, transportReady := s.transportReady ++
              [.kexdhReply host f (c.crypto.sign n.host host h), .newkeys] }

/-- RFC 4253 sections 7.3, 9: end bookkeeping only after both independent switches.
Authentication and higher protocol state survive unchanged. -/
def finishExchange (s : State) : State :=
  match s.exchange with
  | some x => if x.sentNewkeys && x.receivedNewkeys then { s with exchange := none } else s
  | none => s

/-- RFC 4253 section 7.3: the received NEWKEYS uses the old receive epoch; subsequent
packets use the new one even while our NEWKEYS is unsent. -/
def receiveNewkeys (s : State) : State :=
  match s.exchange with
  | none => disconnect s 2
  | some x => match x.material with
    | none => disconnect s 2
    | some keys =>
      if x.receivedNewkeys || !x.replySent then disconnect s 2
      else finishExchange { s with
        receiveEpoch := s.receiveEpoch + 1,
        receiveMaterial := some keys,
        exchange := some { x with receivedNewkeys := true }
      }

/-- RFC 4253 sections 6.4, 7.1, 11: every integrity-checked packet advances the sequence.
Wrong guesses precede decoding/dispatch and are silent. The adapter supplies a
placeholder unrecognized message if that payload has no decode; the guessed packet's
payload is never interpreted. -/
def receive (c : Config) (s : State) (p : Received) : State :=
  let seq := s.receiveSequence
  let s := { s with receiveSequence := s.receiveSequence + 1 }
  match s.exchange with
  | some x =>
    if x.skipNext then { s with exchange := some { x with skipNext := false } }
    else match p.message with
      | .disconnect reason _ _ => stop s reason
      | .ignore _ | .unimplemented _ => s
      | .debug always text _ =>
          if always then { s with notices := s.notices ++ [.display (c.codec.filterDisplay text)] }
          else s
      | .kexinit k => receiveKexinit c s k p.payload
      | .kexdhInit e => receiveDh c s e
      | .newkeys => receiveNewkeys s
      | _ => { s with inbox := s.inbox ++ [⟨p, seq, mayReceiveService s⟩] }
  | none => match p.message with
    | .disconnect reason _ _ => stop s reason
    | .ignore _ | .unimplemented _ => s
    | .debug always text _ =>
        if always then { s with notices := s.notices ++ [.display (c.codec.filterDisplay text)] }
        else s
    | .kexinit k => receiveKexinit c s k p.payload
    | .kexdhInit e => receiveDh c s e
    | .newkeys => receiveNewkeys s
    | _ => { s with inbox := s.inbox ++ [⟨p, seq, mayReceiveService s⟩] }

/-- RFC 4252 sections 5, 7-9: the exact method name, independent of variants. -/
def methodName : AuthMethod → Bytes
  | .methodNone => name "none"
  | .publickeyQuery .. | .publickeySigned .. => name "publickey"
  | .password .. | .passwordChange .. => name "password"
  | .hostbased .. => name "hostbased"
  | .other n _ => n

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
    (fun m => m != name "none")).eraseDups

/-- RFC 4252 sections 5, 5.1: only one request's response is committed before the next
request is processed. A continuation is abandoned by the next request with no extra
failure for the abandoned method. -/
def authReply (s : State) (m : Message) (continuation : Bool := false) : State :=
  { s with auth := { s.auth with busy := true, continuation }, ready := s.ready ++ [m] }

/-- RFC 4252 sections 5.1, 7-9: successful method versus complete login. Partial success is
true exactly when this method succeeded. -/
def authResult (c : Config) (s : State) (method : Bytes) (ok : Bool) : State :=
  let s := if ok then { s with auth := { s.auth with completed := s.auth.completed ++ [method] } } else s
  if ok && authComplete c s.auth then authReply s .userauthSuccess
  else authReply s (.userauthFailure (canContinue c s.auth) ok)

/-- RFC 4252 section 8: disable passwords without confidentiality and disable password
changing without confidentiality and integrity in both directions. -/
def passwordProtected (s : State) (change : Bool) : Bool :=
  match s.sendMaterial, s.receiveMaterial with
  | some a, some b =>
      a.negotiated.encS2C != name "none" && b.negotiated.encC2S != name "none" &&
      (!change || (a.negotiated.macS2C != name "none" && b.negotiated.macC2S != name "none"))
  | _, _ => false

/-- RFC 4252 section 7: a signature is bound to the immutable session id, the exact user and
service of this request, its key and its algorithm. -/
def publickeySignedData (sid user service alg key : Bytes) : List Field :=
  [.string sid, .byte 50, .string user, .string service, .string (name "publickey"), .byte 1, .string alg, .string key]

/-- RFC 4252 section 9: hostbased additionally signs the claimed client hostname and client
username, not merely the host key. -/
def hostbasedSignedData (sid user service alg key host clientUser : Bytes) : List Field :=
  [.string sid, .byte 50, .string user, .string service, .string (name "hostbased"), .string alg, .string key, .string host, .string clientUser]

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
        else authResult c s (name "none") false
    | .publickeyQuery alg key =>
        if alg ∈ c.authAlgorithms && (alg, key) ∈ account.publicKeys then
          authReply s (.userauthPkOk alg key) true
        else authResult c s (name "publickey") false
    | .publickeySigned alg key sig =>
        let ok := alg ∈ c.authAlgorithms && (alg, key) ∈ account.publicKeys &&
          c.crypto.verify alg key (publickeySignedData (s.sessionId.getD []) user service alg key) sig
        authResult c s (name "publickey") ok
    | .password pw =>
        if !passwordProtected s false || account.password != some (c.normalizePassword pw) then
          authResult c s (name "password") false
        else if account.expired then
          authReply s (.userauthPasswdChangereq c.changePrompt []) true
        else authResult c s (name "password") true
    | .passwordChange old new =>
        if !c.passwordChangeSupported || !passwordProtected s true ||
            account.password != some (c.normalizePassword old) then
          authResult c s (name "password") false
        else if !c.passwordAcceptable (c.normalizePassword new) then
          authReply s (.userauthPasswdChangereq c.changePrompt []) true
        else
          let who := c.normalizeUser user
          let s := { s with accounts := (fun u =>
            if u = who then some { account with password := some (c.normalizePassword new), expired := false }
            else s.accounts u) }
          authResult c s (name "password") true
    | .hostbased alg key host clientUser sig =>
        let ok := c.hostbasedSupported && (alg ∈ c.authAlgorithms) &&
          c.hostKeyBelongs alg key host && c.hostLoginAllowed user host clientUser &&
          (!c.hostAddressCheckPossible || c.hostAddressMatches host) &&
          c.crypto.verify alg key
            (hostbasedSignedData (s.sessionId.getD []) user service alg key host clientUser) sig
        authResult c s (name "hostbased") ok
    | .other .. => authResult c s (methodName m) false

/-- RFC 4254 sections 5.1, 5.3: allocate any free number; this deterministic choice searches
a prefix with one more entry than the number of reservations. It permits reuse after
retirement and never wraps a live identifier. -/
def allocate (s : State) : Option UInt32 :=
  ((List.range (s.channels.length + s.openings.length + 1)).find? (fun n =>
    n < 2 ^ 32 && !s.channels.any (fun c => c.localId.toNat == n) &&
      !s.openings.any (fun o => o.localId.toNat == n))).map UInt32.ofNat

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
unauthorized type fails with 1; exhaustion fails with 4. -/
def receiveOpen (c : Config) (s : State) (peer window maxPacket : UInt32) (kind : ChanType) : State :=
  if !peerFree s peer then disconnect s 2
  else if !c.supportedChannel kind then
    { s with ready := s.ready ++ [.channelOpenFailure peer 3 [] []] }
  else if !incomingOpenAllowed s kind || !c.authorizeOpen s.auth.user kind then
    { s with ready := s.ready ++ [.channelOpenFailure peer 1 [] []] }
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

/-- RFC 4254 section 6.5: shell, exec and subsystem share a success budget. -/
def startsProgram : ChanReq → Bool
  | .shell | .exec .. | .subsystem .. => true
  | _ => false

/-- RFC 4254 sections 6.2, 6.7: zero means leave this axis unchanged; nonzero character
dimensions override pixels without mixing their units. -/
def dimension (characters pixels : UInt32) : Option (Bool × UInt32) :=
  if characters ≠ 0 then some (true, characters)
  else if pixels ≠ 0 then some (false, pixels) else none

/-- RFC 4254 sections 6.2-6.10: supported request directions for a session. Application
authorization is required for commands, subsystems and resources. Only environment
variables safe for the current privilege state may succeed. -/
def requestAllowed (c : Config) (ch : Channel) (r : ChanReq) : Bool :=
  if ch.kind != .session || ch.closing || ch.receivedClose then false
  else match r with
  | .ptyReq .. | .x11Req .. | .env .. | .shell | .exec .. | .subsystem .. =>
      !ch.localSession && !(startsProgram r && ch.started) &&
        (match r with
         | .env n _ => c.privilegesDropped || c.environmentAllowed n
         | _ => true)
  | .windowChange .. | .signal .. => !ch.localSession
  | .xonXoff .. | .exitStatus .. | .exitSignal .. => ch.localSession
  | .other .. => false

/-- RFC 4254 sections 6.2-6.10: applying an accepted request updates only the session's
state. Unknown terminal modes are ignored; specified known modes are passed to the
terminal service, which retains all other defaults. -/
def applyRequest (c : Config) (s : State) (ch : Channel) (r : ChanReq) : State :=
  let ch := { ch with started := ch.started || startsProgram r }
  let s := putChannel s ch
  match r with
  | .ptyReq _ cols rows px py modes =>
      { s with notices := s.notices ++ [.terminal ch.localId (dimension cols px) (dimension rows py)
        ((c.codec.terminalModes modes).filter (fun m => c.knownTerminalMode m.1))] }
  | .windowChange cols rows px py =>
      { s with notices := s.notices ++ [.terminal ch.localId (dimension cols px) (dimension rows py) []] }
  | .x11Req single _ _ _ => putChannel s { ch with x11 := some single, x11Used := false }
  | .xonXoff canDo => putChannel s { ch with localFlow := canDo }
  | _ => s

/-- RFC 4254 sections 5.2-5.3: release no more than the uint32 window permits. -/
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
def Message.recipient : Message → Option UInt32
  | .channelOpenConfirmation r .. | .channelOpenFailure r .. | .channelWindowAdjust r ..
  | .channelData r .. | .channelExtendedData r .. | .channelEof r | .channelClose r
  | .channelRequest r .. | .channelSuccess r | .channelFailure r => some r
  | _ => none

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
    c.authorizeForward s.auth.user (bindScope addr) port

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
          !c.portAvailable (s.localForwards.map (fun f => (bindScope f.address, f.port))) (bindScope addr) actual ||
          (⟨addr, actual⟩ : Forward) ∈ s.localForwards then (s, false, [])
      else ({ s with localForwards := s.localForwards ++ [⟨addr, actual⟩] }, true, if port = 0 && q.wantReply then c.codec.boundPortData actual else [])
  | .cancelTcpipForward addr port =>
      if (⟨addr, port⟩ : Forward) ∈ s.localForwards then
        ({ s with localForwards := s.localForwards.filter (fun f => f != ⟨addr, port⟩) }, true, [])
      else (s, false, [])
  | .other .. => (s, false, [])

/-- RFC 4254 sections 4, 7.1: match replies to the oldest reply-wanted request. Cancel
permissions only after its reply, allowing in-flight opens. An allocated port is learned
from the response to a zero-port request. -/
def receiveGlobalReply (c : Config) (s : State) (success : Bool) (data : Bytes) : State :=
  match s.globalOut with
  | [] => disconnect s 2
  | q :: tail =>
    let s := { s with globalOut := tail, notices := s.notices ++ [.globalResult q.request success data] }
    match q.request with
    | .tcpipForward addr port =>
      let previous := s.remoteForwards.filter (fun f => f != ⟨addr, port⟩)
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
peer cannot successfully start a second program. -/
def receiveRequestReply (c : Config) (s : State) (ch : Channel) (accepted : Bool) : State :=
  match s.requestsOut ch.localId with
  | [] => disconnect s 2
  | q :: tail =>
    if accepted && startsProgram q.request && ch.started then disconnect s 2
    else
      let s := { s with
        requestsOut := fun id => if id = ch.localId then tail else s.requestsOut id,
        notices := s.notices ++ [.requestResult ch.localId q.request accepted]
      }
      if accepted then applyRequest c s ch q.request
      else match q.request with
        | .x11Req .. => putChannel s { ch with x11 := none }
        | _ => s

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
      if ch.sendWindow + n.toNat > windowLimit then disconnect s 2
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
      else { s with requestsIn := fun id => if id = ch.localId then
          s.requestsIn id ++ [⟨reply, request⟩] else s.requestsIn id, notices := s.notices ++ [.request ch.localId request] }
  | .channelSuccess _ => receiveRequestReply c s ch true
  | .channelFailure _ => receiveRequestReply c s ch false
  | _ => disconnect s 2

/-- RFC 4254 sections 4-7: all higher service messages handled by this engine. Unknown
requests are queued for an ordered failure, never answered with UNIMPLEMENTED. Other
services receive their messages unchanged. -/
def connectionMessage (c : Config) (s : State) (m : Message) : State :=
  match m with
  | .globalRequest reply request =>
      { s with globalIn := s.globalIn ++ [⟨reply, request⟩], notices := s.notices ++ [.global request] }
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
        if 80 ≤ m.number && activeService s != some (name "ssh-connection") then
          { s with notices := s.notices ++ [.serviceMessage ((activeService s).getD []) p.packet.payload] }
        else { s with transportReady := s.transportReady ++ [.unimplemented p.sequence] }
    | .serviceRequest n =>
        if !p.serviceAllowed || s.service.isSome then disconnect s 2
        else if c.transportServicePermitted n then
          { s with
            service := some n,
            ready := s.ready ++ [.serviceAccept n],
            notices := if n = name "ssh-userauth" then s.notices else s.notices ++ [.serviceStarted n]
          }
        else disconnect s 7
    | .userauthRequest user service method =>
        if !p.serviceAllowed || s.service != some (name "ssh-userauth") then disconnect s 2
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
      sendMaterial := x.material,
      keySince := s.now,
      transmitted := 0,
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
      s.localForwards.any (fun f => f.port == port && c.listenerMatches (bindScope f.address) addr)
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
      .x11Req single protocol (c.crypto.fakeX11Cookie s.randomIndex) screen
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
        notices := s.notices ++ [.x11Cookie ch.localId protocol (c.crypto.fakeX11Cookie s.randomIndex) real]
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

/-- RFC 4253 section 7.1: first exchange follows identification; a server may send KEXINIT
before receiving the client's line. No method is run until both identifications and
KEXINITs are known. -/
inductive EngineStep (c : Config) : State → Input → State → Prop where
  | identify (s) (live : s.closed = false) (once : s.identificationSent = false) :
      EngineStep c s .identify { s with
        identificationSent := true,
        output := s.output ++ [.identification c.identification]
      }
  | preamble (s text) (live : s.closed = false) (before : s.identificationSent = false)
      (notSshPrefix : text.take 4 ≠ name "SSH-")
      (utf8 : (String.fromUTF8? (ByteArray.mk text.toArray)).isSome = true)
      (line : 10 ∉ text ∧ 13 ∉ text) :
      EngineStep c s (.preamble text) { s with output := s.output ++ [.preamble text] }
  | peerIdentification (s v) (live : s.closed = false) (once : s.peerIdentification = none)
      (valid : c.codec.identificationValid v = true) (version : v.proto = name "2.0") :
      EngineStep c s (.peerIdentification v) { s with peerIdentification := some v }
  | invalidIdentification (s) (live : s.closed = false) :
      EngineStep c s .invalidIdentification (disconnect s 8)
  | receive (s p) (live : s.closed = false) (identified : s.peerIdentification.isSome = true)
      (ours : s.identificationSent = true) :
      EngineStep c s (.receive p) (receive c s p)
  | transportError (s reason) (live : s.closed = false) :
      EngineStep c s (.transportError reason) (disconnect s reason)
  | process (s) (live : s.closed = false) (enabled : processEnabled s = true) :
      EngineStep c s .process (process c s)
  | rekey (s) (live : s.closed = false) (ours : s.identificationSent = true)
      (idle : s.exchange = none) :
      EngineStep c s .rekey (beginExchange c s)
  | flushTransport (s m tail) (live : s.closed = false)
      (accounted : s.unaccounted = none)
      (head : s.transportReady = m :: tail)
      (allowed : transportSendAllowed s m = true)
      (valid : c.codec.messageSendValid m = true)
      (fits : c.codec.sendFits s.sendMaterial m = true) :
      EngineStep c s .flushTransport (flushTransport c s)
  | flushService (s m tail) (live : s.closed = false)
      (accounted : s.unaccounted = none)
      (head : s.ready = m :: tail) (allowed : maySendService s = true)
      (valid : c.codec.messageSendValid m = true)
      (fits : c.codec.sendFits s.sendMaterial m = true) :
      EngineStep c s .flushService (flushService c s)
  | transmitted (s epoch bytes) (live : s.closed = false) (pending : s.unaccounted = some epoch) :
      EngineStep c s (.transmitted epoch bytes) (transmitted c s epoch bytes)
  | tick (s elapsed) (live : s.closed = false) :
      EngineStep c s (.tick elapsed) (tick c s elapsed)
  | banner (s text language) (live : s.closed = false)
      (started : s.service = some (name "ssh-userauth")) (before : s.auth.accepted = false)
      (noSuccess : Message.userauthSuccess ∉ s.ready)
      (valid : c.codec.messageSendValid (.userauthBanner text language) = true)
      (fits : c.codec.sendFits s.sendMaterial (.userauthBanner text language) = true) :
      EngineStep c s (.banner text language)
        { s with ready := s.ready ++ [.userauthBanner text language] }
  | sendGeneric (s m) (live : s.closed = false) (identified : s.identificationSent = true)
      (kind : genericSend m = true) (valid : c.codec.messageSendValid m = true)
      (fits : c.codec.sendFits s.sendMaterial m = true) :
      EngineStep c s (.sendGeneric m) { s with transportReady := s.transportReady ++ [m] }
  | answerOpen (s o accepted reason) (live : s.closed = false)
      (pending : o ∈ s.openings) (remote : o.peer.isSome = true)
      (reasonValid : 1 ≤ reason.toNat ∧ reason.toNat ≤ 4 ∨ 0xFE000000 ≤ reason.toNat) :
      EngineStep c s (.answerOpen o.localId accepted reason) (answerOpen c s o accepted reason)
  | answerGlobal (s accepted allocated) (live : s.closed = false) (pending : s.globalIn ≠ []) :
      EngineStep c s (.answerGlobal accepted allocated) (answerGlobal c s accepted allocated)
  | answerRequest (s ch accepted) (live : s.closed = false) (known : channel s ch.localId = some ch)
      (notClosing : ch.closing = false) (pending : s.requestsIn ch.localId ≠ []) :
      EngineStep c s (.answerRequest ch.localId accepted) (answerRequest c s ch accepted)
  | openLocal (s kind id) (live : s.closed = false) (service : connectionActive s = true)
      (number : allocate s = some id)
      (permitted : outgoingOpenAllowed c s kind = true)
      (authorized : c.authorizeOpen s.auth.user kind = true)
      (valid : c.codec.messageSendValid (.channelOpen id c.receiveWindow c.receiveMaxPacket kind) = true)
      (fits : c.codec.sendFits s.sendMaterial (.channelOpen id c.receiveWindow c.receiveMaxPacket kind) = true) :
      EngineStep c s (.openLocal kind) (openLocal c s id kind)
  | globalRequest (s reply request) (live : s.closed = false) (service : connectionActive s = true)
      (valid : c.codec.messageSendValid (.globalRequest reply request) = true)
      (fits : c.codec.sendFits s.sendMaterial (.globalRequest reply request) = true) :
      EngineStep c s (.globalRequest reply request)
        { s with ready := s.ready ++ [.globalRequest reply request] }
  | channelRequest (s ch reply request) (live : s.closed = false)
      (known : channel s ch.localId = some ch) (allowed : outgoingRequestAllowed ch request = true)
      (confirmed : ch.confirmed = true)
      (noReply : isNotice request = true → reply = false)
      (startReply : startsProgram request = true → reply = true)
      (valid : c.codec.messageSendValid (.channelRequest ch.peer reply (localRequestValue c s request)) = true)
      (fits : c.codec.sendFits s.sendMaterial (.channelRequest ch.peer reply (localRequestValue c s request)) = true) :
      EngineStep c s (.channelRequest ch.localId reply request)
        (localRequest c s ch reply request)
  | sendData (s ch kind bytes) (live : s.closed = false) (known : channel s ch.localId = some ch)
      (confirmed : ch.confirmed = true)
      (notClosing : ch.closing = false ∧ ch.receivedClose = false ∧ ch.sentEof = false)
      (window : bytes.length ≤ ch.sendWindow) (packet : bytes.length ≤ ch.peerMax.toNat)
      (valid : c.codec.messageSendValid (match kind with
        | none => .channelData ch.peer bytes | some k => .channelExtendedData ch.peer k bytes) = true)
      (fits : c.codec.sendFits s.sendMaterial (match kind with
        | none => .channelData ch.peer bytes | some k => .channelExtendedData ch.peer k bytes) = true) :
      EngineStep c s (.sendData ch.localId kind bytes) (sendData s ch kind bytes)
  | endOutput (s ch) (live : s.closed = false) (known : channel s ch.localId = some ch)
      (notClosing : ch.closing = false ∧ ch.receivedClose = false ∧ ch.sentEof = false) :
      EngineStep c s (.endOutput ch.localId)
        { putChannel s { ch with sentEof := true } with ready := s.ready ++ [.channelEof ch.peer] }
  | closeChannel (s ch) (live : s.closed = false) (known : channel s ch.localId = some ch)
      (notClosing : ch.closing = false) :
      EngineStep c s (.closeChannel ch.localId) (closeChannel s ch)
  | grantWindow (s ch bytes) (live : s.closed = false) (known : channel s ch.localId = some ch)
      (notClosing : ch.closing = false ∧ ch.receivedClose = false)
      (bounded : ch.receiveWindow + bytes.toNat ≤ windowLimit) :
      EngineStep c s (.grantWindow ch.localId bytes)
        { putChannel s { ch with receiveWindow := ch.receiveWindow + bytes.toNat } with
          ready := s.ready ++ [.channelWindowAdjust ch.peer bytes] }
  | read (s ch n kind bytes tail) (known : channel s ch.localId = some ch)
      (head : ch.buffered = (kind, bytes) :: tail) (length : 0 < n ∧ n ≤ bytes.length) :
      EngineStep c s (.read ch.localId n) (readData s ch n)
  | deliverEof (s ch) (known : channel s ch.localId = some ch)
      (eof : ch.receivedEof = true) (once : ch.eofDelivered = false) (empty : ch.buffered = []) :
      EngineStep c s (.deliverEof ch.localId)
        { putChannel s { ch with eofDelivered := true } with notices := s.notices ++ [.eof ch.localId] }
  | programExit (s ch r) (live : s.closed = false) (known : channel s ch.localId = some ch)
      (execution : ch.kind = .session ∧ ch.localSession = false)
      (notClosing : ch.closing = false) (once : ch.exitReported = false)
      (kind : (∃ n, r = .exitStatus n) ∨ (∃ n d m l, r = .exitSignal n d m l))
      (valid : c.codec.messageSendValid (.channelRequest ch.peer false r) = true)
      (fits : c.codec.sendFits s.sendMaterial (.channelRequest ch.peer false r) = true) :
      EngineStep c s (.programExit ch.localId r) (reportExit s ch r)
  | closeAfterExit (s ch) (live : s.closed = false) (known : channel s ch.localId = some ch)
      (owed : ch.exitReported = true) (notClosing : ch.closing = false) :
      EngineStep c s (.closeAfterExit ch.localId) (closeChannel s ch)
  | retire (s ch) (known : channel s ch.localId = some ch)
      (closed : ch.sentClose = true ∧ ch.receivedClose = true) (drained : ch.buffered = [])
      (eofFirst : ch.receivedEof = true → ch.eofDelivered = true) :
      EngineStep c s (.retire ch.localId) { s with
        channels := s.channels.filter (fun old => old.localId != ch.localId), requestsIn := fun id => if id = ch.localId then [] else s.requestsIn id, requestsOut := fun id => if id = ch.localId then [] else s.requestsOut id, notices := s.notices ++ [.closed ch.localId] }
  | disconnect (s reason) (live : s.closed = false) :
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

  /-- RFC 4254 section 5.2: re-segment data reserved before a rekey if the   new framing
cannot carry that whole data packet. Window reservations and   byte order are preserved;
this is not a second reservation. -/
  | splitData (s peer) (bytes : Bytes) (n : Nat) (tail : List Message) (kind : Option UInt32)
      (live : s.closed = false) (positive : 0 < n ∧ n < bytes.length)
      (head : s.ready = (match kind with
        | none => .channelData peer bytes | some code => .channelExtendedData peer code bytes) :: tail)
      (fits : c.codec.sendFits s.sendMaterial (match kind with
        | none => .channelData peer (bytes.take n)
        | some code => .channelExtendedData peer code (bytes.take n)) = true) :
      EngineStep c s .flushService { s with ready :=
        (match kind with
         | none => .channelData peer (bytes.take n)
         | some code => .channelExtendedData peer code (bytes.take n)) ::
        (match kind with
         | none => .channelData peer (bytes.drop n)
         | some code => .channelExtendedData peer code (bytes.drop n)) :: tail }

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

/-- RFC 4253 sections 4.2, 7.1, 11.4, RFC 4254 sections 4, 5.1, 5.3-5.4: classes of
mandatory local work. Application acceptance versus refusal is a choice within a class,
not a fairness demand to make both decisions. -/
inductive Work where
  | identify | initialExchange | process | transport | service | global
  | openReply (id : UInt32)
  | requestReply (id : UInt32)
  | eof (id : UInt32)
  | exitClose (id : UInt32)
  | retire (id : UInt32)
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
sends/rekeys starving required replies. Waiting for a peer to finish an exchange is not
a local enabled action; clock advancement and draining outputs are environment duties. -/
def ConformingRun (c : Config) (states : Nat → State) (inputs : Nat → Input)
    (observations : Nat → Observation) : Prop :=
  Run c states inputs observations ∧
  ∀ w start, (∀ after, ∃ n, start ≤ n ∧ after ≤ n ∧ workEnabled c (states n) w) →
    ∃ n, start ≤ n ∧ workOf (inputs n) = some w

/-! ## RFC examples and rejection checks

Wire examples are checked by the imported `SshProtoSpec`. These checks
exercise their engine-facing values and the state rules that accompany them.
-/

example : dimension 0 0 = none ∧ dimension 80 640 = some (true, 80) ∧
    dimension 0 640 = some (false, 640) := by decide
example : firstCommon [name "3des-cbc", name "aes128-cbc"]
      [name "aes128-cbc", name "3des-cbc"] = some (name "3des-cbc") ∧
    firstCommon [name "3des-cbc"] [name "aes128-cbc"] = none := by decide

namespace RfcExamples

/-- RFCs 4252, 4253 and 4254 section 3 supply foo and bar as channel data.
The channel numbers and windows are fixtures, not RFC example values. -/
private def dataChannel : Channel :=
  { localId := 4, peer := 7, kind := .session, localSession := false,
    confirmed := true, sendWindow := 6, receiveWindow := 6, peerMax := 3, ownMax := 3 }

private def dataState : State :=
  { accounts := fun _ => none, channels := [dataChannel] }

example : (sendData dataState dataChannel none (name "foo")).ready =
      [.channelData 7 (name "foo")] ∧
    (sendData dataState dataChannel none (name "bar")).ready =
      [.channelData 7 (name "bar")] := by decide

example : (receiveData dataState dataChannel none (name "foo")).channels.map
      (fun ch => (ch.receiveWindow, ch.buffered)) = [(3, [(none, name "foo")])] ∧
    (receiveData dataState dataChannel (some 1) (name "bar")).channels.map
      (fun ch => (ch.receiveWindow, ch.buffered)) = [(3, [(some 1, name "bar")])] := by decide

/-- Oversized channel data closes the connection; zero window never grows
because received bytes arrived. -/
example : (receiveData dataState dataChannel none (name "four")).closed = true ∧
    (receiveData { dataState with channels := [{ dataChannel with receiveWindow := 0 }] }
      { dataChannel with receiveWindow := 0 }
      none (name "foo")).channels.map (fun ch => (ch.receiveWindow, ch.buffered)) =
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

end SshSpec
