import SshEngineSpec.Connection
import SshStrictKex
import SshExtInfo

/-!
# SSH server engine: its choices and limits

There is one copy of the SSH rules: the protocol spec. Its wire formats,
message rules and key schedule are `SshProtoSpec` (with the companions
`SshStrictKex` and `SshExtInfo`); its trace and connection rules are
`SshEngineSpec.Connection`, which the protocol spec's requirements table
names as their home and which imports only the protocol package. The whole
safety statement for one connection is `Ssh.ConnOk`, and every "MUST
respond" is in `Ssh.PartyLive`.

This file holds only what the engine itself chooses: which algorithms it
implements and offers, which MAY and SHOULD options it takes, its policy
hooks, its sizes and limits, and its interface. Each choice cites the RFC
section that permits it. It states no message, sequencing, timer, receive or
send rule of its own. The engine's top theorem is to be stated against
`Ssh.ConnOk` and `Ssh.PartyLive`, with the choices below as the parameters
of `Ssh.Env`; it is not stated yet.

The engine is the server role of RFC 4253 sections 4 and 6-11, RFC 4252
sections 4-9, and either direction of RFC 4254 sections 4-8.
-/

namespace SshSpec

open Ssh

/-! ## Algorithms -/

/-- RFC 8308 section 2.1 and strict KEX section 3.1: the names this server
lists in kex_algorithms that are not key exchange methods. RFC 8308 section
2.1: a server that implements extension negotiation "MUST add" "ext-info-s";
strict KEX section 3.1: a server "SHOULD offer both the standard and
pre-standard names". Implementing both is the engine's choice (RFC 8308 and
strict KEX are optional extensions). -/
def serverMarkers : List Bytes := [extInfoServer, strictServer, strictServerV00]

/-- The key exchange methods the engine implements: the Diffie-Hellman
methods of RFC 4253 section 8 and RFC 9142 section 3.2.2 (`Ssh.dhGroupOf`),
and its markers. RFC 4253 section 7.1 lets each party list the algorithms it
supports, so implementing only these is permitted. -/
def kexImplemented (n : Bytes) : Bool := (dhGroupOf n).isSome || n ∈ serverMarkers

/-- The engine's choices of algorithms, over the implementation's
capabilities `a` (the `Ssh.Env.capabilities` parameter). What every
implementation MUST support is the protocol's `Ssh.CapabilitiesOk`; this adds
only the engine's own choices:
* it implements the RECOMMENDED "ssh-rsa" (RFC 4253 section 6.6),
  "aes128-cbc" (section 6.3) and "hmac-sha1-96" (section 6.4), and the
  password method, which RFC 4252 section 8 says SHOULD be supported;
* it implements only the key exchange methods of `kexImplemented`, only host
  key algorithms that sign (`Ssh.signingKeyAlgs`: both DH methods need a
  signature-capable key, RFC 4253 section 8), only the ciphers and MACs of RFC
  4253 sections 6.3 and 6.4 (`Ssh.cipherAlgOf`, `Ssh.macAlgOf`), only "none"
  and "zlib" compression (section 6.2), and only the authentication methods
  "publickey", "password" and "hostbased" (RFC 4252 sections 7-9). RFC 4253
  section 7.1 and RFC 4252 section 5 let a party support a subset. -/
def AlgorithmsChosen (a : Capabilities) : Prop :=
  a.publicKey (nm "ssh-rsa") = true ∧ a.cipher (nm "aes128-cbc") = true ∧
  a.mac (nm "hmac-sha1-96") = true ∧ a.authMethod (nm "password") = true ∧
  (∀ n, a.kex n = true → kexImplemented n = true) ∧
  (∀ n, a.publicKey n = true → n ∈ signingKeyAlgs) ∧
  (∀ n, a.cipher n = true → (cipherAlgOf n).isSome = true) ∧
  (∀ n, a.mac n = true → (macAlgOf n).isSome = true) ∧
  (∀ n, a.compression n = true → n = nm "none" ∨ n = nm "zlib") ∧
  (∀ n, a.authMethod n = true → n = nm "publickey" ∨ n = nm "password" ∨ n = nm "hostbased")

/-! ## Rekeying -/

/-- RFC 4253 section 9: "It is RECOMMENDED that the keys be changed after
each gigabyte of transmitted data". RFC 4253 section 9 lets either party
start a re-exchange at any time outside one. -/
def rekeyBytes : Nat := 2 ^ 30

/-- RFC 4253 section 9: "or after each hour of connection time", in
milliseconds (the engine's clock unit). -/
def rekeyMillis : Nat := 3600000

/-- RFC 4251 section 9.3.2: "rekeying SHOULD happen after 2**28 packets at
the very most". -/
def rekeyPackets : Nat := 2 ^ 28

/-- RFC 4344 section 3.1: "the preferred way to do this is to rekey after
receiving more than 2**31 packets since the last rekey operation". -/
def rekeyReceived : Nat := 2 ^ 31

/-- When the engine starts a re-exchange: under one set of keys, after
`rekeyBytes` octets or `rekeyPackets` packets sent, more than
`rekeyReceived` packets received, or `rekeyMillis` elapsed. Whatever this
says, the protocol's `Ssh.SeqNoWrapOk` (RFC 4251 section 9.3.3) still bounds
the packets under one set of keys. -/
def rekeyDue (sentBytes sentPackets receivedPackets elapsed : Nat) : Bool :=
  rekeyBytes ≤ sentBytes || rekeyPackets ≤ sentPackets || rekeyReceived < receivedPackets ||
    rekeyMillis ≤ elapsed

/-! ## Accounts -/

/-- RFC 4252 sections 5 and 7-9: one account of the server's account store.
The store is the engine's policy input; the protocol reads it through
`Ssh.AuthPolicy` (`userExists`, `keyAuthorized`, `passwordCorrect`,
`passwordExpired`). Passwords are normalized records (RFC 4252 section 8:
the server converts the password to its local encoding). -/
structure Account where
  password : Option Bytes
  expired : Bool
  publicKeys : List (Bytes × Bytes)
  privileged : Bool

/-- RFC 4252 section 8: "If no confidentiality is provided ("none" cipher),
password authentication SHOULD be disabled. If there is no confidentiality
or no MAC, password change SHOULD be disabled." The engine takes both, over
the algorithms of its send and receive keys. -/
def passwordAllowed (send receive : Option Negotiated) (change : Bool) : Bool :=
  match send, receive with
  | some a, some b =>
      a.encS2C != nm "none" && b.encC2S != nm "none" &&
      (!change || (a.macS2C != nm "none" && b.macC2S != nm "none"))
  | _, _ => false

/-! ## Interface: key material handed to the transport adapter -/

/-- One direction's IV, encryption key and integrity key (RFC 4253 sections
6.3, 6.4, 7.2), as the engine hands them to its transport adapter. The
protocol's per-epoch state is `Ssh.EpochState`. -/
structure Keys where
  iv : Bytes
  encryption : Bytes
  integrity : Bytes
  deriving DecidableEq, Repr

/-- The keys of one exchange in both directions (RFC 4253 section 7.2). -/
structure Material where
  negotiated : Negotiated
  clientToServer : Keys
  serverToClient : Keys
  deriving DecidableEq, Repr

/-! ## Configuration -/

/-- The engine's configuration: every choice it makes, and the policy hooks
the application supplies. Each field says which RFC section leaves it to the
implementation, and which `Ssh.Env` or `Ssh.Conn` parameter it fills. -/
structure Config where
  /-- RFC 4253 section 4.2: softwareversion and comments are the sender's
  (`Ssh.Conn.ownIdent`). -/
  identification : Ident
  /-- What the implementation supports (`Ssh.Env.capabilities`). -/
  capabilities : Capabilities
  /-- RFC 4253 section 7.1: the algorithm lists of the KEXINIT sent in each
  exchange, in the server's order of preference. The cookie of the sent
  KEXINIT is a random draw (`Ssh.RandomnessOk`), not this field's. -/
  offer : Nat → KexInit
  /-- This connection's index among the server's connections for its random
  draws (`Ssh.Conn.randomness`). -/
  connection : Nat
  /-- RFC 4253 sections 6.6 and 8: the server's host key blob for each
  algorithm in each exchange (`Ssh.Conn.hostKeys`); empty when it has none. -/
  hostKey : Nat → Bytes → Bytes
  /-- RFC 4253 section 8: the host signs H with the private key of a host
  key. The signature algorithm itself is outside the SSH RFCs (RFC 4253
  section 6.6 names its standards); `Interface.SignsAsProtocol` is what the
  engine assumes of it. Arguments: algorithm, key blob, H. -/
  sign : Bytes → Bytes → Bytes → Bytes
  /-- RFC 4254 section 6.3.1: a fresh fake X11 cookie, already hex encoded,
  for draw `index` of connection `connection`: "It is RECOMMENDED that the
  'x11 authentication cookie' that is sent be a fake, random cookie, and that
  the cookie be checked and replaced by the real cookie when a connection
  request is received." -/
  fakeX11Cookie : Nat → Nat → Bytes
  /-- RFC 4253 section 6.1: the engine's receive limits (`Ssh.Env.ownLimits`).
  Section 6.1 requires at least 32768 and 35000 (`Ssh.RecvLimits`) and sets no
  upper bound. -/
  receiveLimits : Limits
  /-- RFC 4253 section 6.1, RFC 4254 section 5.2: the largest packets the
  engine's transport sends (`Ssh.Env.ownSendLimits`). -/
  sendLimits : Limits
  /-- RFC 4253 section 11.3: "If 'always_display' is TRUE, the message SHOULD
  be displayed"; RFC 4251 section 9.2: control characters "SHOULD" be replaced
  "with safe sequences". The text of such a DEBUG message as the engine hands
  it to the application. -/
  filterDisplay : Bytes → Bytes
  /-- RFC 4252 sections 5 and 7-9: the account store, by normalized user
  name (`Ssh.AuthPolicy`). -/
  accounts : Bytes → Option Account
  /-- RFC 4253 section 10 and RFC 4252 section 5: the services the server
  supports (`Ssh.Env.services`, `Ssh.AuthPolicy.serviceExists`). -/
  serviceAvailable : Bytes → Bool
  /-- RFC 4253 section 10: the services the server permits to be requested
  directly on the transport (`Ssh.Env.services`). -/
  transportServicePermitted : Bytes → Bool
  /-- RFC 4252 section 5.1: the authentication plans for a user and service,
  each a multiset of methods that together complete the authentication
  (`Ssh.AuthPolicy.enough`). An empty plan means no authentication is needed
  (RFC 4252 section 5.2). -/
  plans : Bytes → Bytes → List (List Bytes)
  /-- RFC 4252 section 5: the user name as the account store keys it. -/
  normalizeUser : Bytes → Bytes
  /-- RFC 4252 section 8: "the server converts the password to its local
  encoding". -/
  normalizePassword : Bytes → Bytes
  /-- RFC 4252 section 8: whether a new password is acceptable
  (`Ssh.AuthPolicy.newPasswordAcceptable`). -/
  passwordAcceptable : Bytes → Bool
  /-- RFC 4252 section 8: password change is optional
  (`Ssh.AuthPolicy.supportsPasswordChange`). -/
  passwordChangeSupported : Bool
  /-- RFC 4252 section 9: hostbased authentication is optional
  (`Ssh.AuthPolicy.supportsHostbased`). -/
  hostbasedSupported : Bool
  /-- RFC 4252 section 9: whether a host key belongs to the named client host
  (`Ssh.AuthPolicy.hostbasedAuthorized`). Arguments: algorithm, key, host. -/
  hostKeyBelongs : Bytes → Bytes → Bytes → Bool
  /-- RFC 4252 section 9: whether the user on that host may log in as the
  named user (`Ssh.AuthPolicy.hostbasedAuthorized`). -/
  hostLoginAllowed : Bytes → Bytes → Bytes → Bool
  /-- RFC 4252 section 9: "Whenever possible, it is RECOMMENDED that the
  server perform additional checks to verify that the network address
  obtained from the (untrusted) network matches the given client host name";
  `hostAddressCheckPossible` says whether it can, `hostAddressMatches`
  whether the address matches. -/
  hostAddressMatches : Bytes → Bool
  hostAddressCheckPossible : Bool
  /-- RFC 4252 section 7: the public key algorithms supported for
  authentication (`Ssh.AuthPolicy.supportsPkAlg`). -/
  authAlgorithms : List Bytes
  /-- RFC 4252 section 4: "The server SHOULD have a timeout for
  authentication and disconnect if the authentication has not been accepted
  within the timeout period. The RECOMMENDED timeout period is 10 minutes."
  In milliseconds. -/
  authTimeout : Nat := 600000
  /-- RFC 4252 section 4: "the server SHOULD limit the number of failed
  authentication attempts a client may perform in a single session (the
  RECOMMENDED limit is 20 attempts)". -/
  maxFailures : Nat := 20
  /-- RFC 4252 section 8: the prompt of the PASSWD_CHANGEREQ the server
  sends. -/
  changePrompt : Bytes
  /-- RFC 4254 sections 5.1 and 5.4: the channel types the server supports
  (`Ssh.Env.knownChanType`). -/
  supportedChannel : ChanType → Bool
  /-- RFC 4254 section 5.1: whether an authenticated user may open a channel
  of a type; otherwise SSH_OPEN_ADMINISTRATIVELY_PROHIBITED. -/
  authorizeOpen : Bytes → ChanType → Bool
  /-- RFC 4254 section 6.5: "Normal precautions MUST be taken to prevent the
  execution of unauthorized commands." The policy of which commands are
  authorized (`Ssh.Env.commandAuthorized`); the rule is the protocol's
  (`Ssh.ChannelOutcomesOk`). -/
  authorizeRequest : Bytes → ChanReq → Bool
  /-- RFC 4254 section 6.4: "It is recommended that implementations either
  maintain a list of allowable variable names or only set environment
  variables after the server process has dropped sufficient privileges."
  `environmentAllowed` is the list; `privilegesDropped` says the server has
  dropped them, so any variable may be set. -/
  environmentAllowed : Bytes → Bool
  privilegesDropped : Bool
  /-- RFC 4254 section 8: the terminal modes the server applies; "the server
  MAY ignore any modes it does not know about". -/
  knownTerminalMode : UInt8 → Bool
  /-- RFC 4254 section 6.9: "Some systems may not implement signals, in which
  case they SHOULD ignore this message." -/
  signalsSupported : Bool
  /-- RFC 4254 section 7.1: whether a user may forward a port on an address
  scope: "Implementations should only allow forwarding privileged ports if the
  user has been authenticated as a privileged user." -/
  authorizeForward : Bytes → BindScope → UInt32 → Bool
  /-- RFC 4254 section 7.1: whether a listener for a scope serves an address
  (`Ssh.Env.resolveHost`). -/
  listenerMatches : BindScope → Bytes → Bool
  /-- RFC 4254 section 7.1: whether a port can be bound in a scope, given the
  bound ones (`Ssh.Env.portAvailable`). -/
  portAvailable : List (BindScope × UInt32) → BindScope → UInt32 → Bool
  /-- RFC 4254 section 5.1: the initial window size the engine advertises. -/
  receiveWindow : UInt32
  /-- RFC 4254 section 5.1: the maximum packet size the engine advertises;
  the protocol requires it to fit the receive transport
  (`Ssh.MaxPacketAdvertOk`). -/
  receiveMaxPacket : UInt32
  /-- Notices waiting for the application. While it is full the engine reads
  no more of the byte stream until the application drains a notice. RFC 4253
  sections 4 and 6 run the protocol over an ordered byte stream and set no
  rate at which a receiver reads it. -/
  noticeLimit : Nat := 32
  /-- Transport replies waiting to be sent. While it is full the engine
  processes no further received message until one leaves; transport replies
  may be sent during a key exchange (RFC 4253 section 7.1), so they always
  leave. -/
  transportLimit : Nat := 32
  /-- Committed outputs waiting for the byte-stream writer; the writer drains
  them (RFC 4253 sections 4, 6). -/
  outputLimit : Nat := 32
  /-- The application's own queued messages that carry byte strings (its data,
  requests and opens). At the bound the engine refuses the application's next
  such command: RFC 4254 sections 4, 5.1, 5.2 and 5.4 leave it to a party when
  it sends its own requests, opens and data. -/
  heldLimit : Nat := 64
  /-- The peer's global requests waiting for the application's decision, and
  the engine's own global requests waiting for the peer's reply. RFC 4254
  section 4 sets no time for a reply; replies keep request order
  (`Ssh.GlobalRepliesTraceOk`). -/
  globalLimit : Nat := 32
  /-- The same per channel, for channel requests (RFC 4254 sections 4, 5.4). -/
  requestLimit : Nat := 32
  /-- RFC 4254 section 5.1: channels and pending opens held together. A peer
  CHANNEL_OPEN beyond it fails with SSH_OPEN_RESOURCE_SHORTAGE (4), which
  section 5.1 defines for this. -/
  channelLimit : Nat := 32
  /-- Received data segments held per channel until the application reads
  them. RFC 4254 section 5.2: the receiver's window bounds what the peer may
  send, and the receiver chooses when to adjust it. -/
  bufferLimit : Nat := 32

/-- RFC 4253 section 7.1: the server sends no guessed key exchange packet.
first_kex_packet_follows "Indicates whether a guessed key exchange packet
follows"; sending one is the sender's option, and a server needs the
client's e before it can send KEXDH_REPLY (section 8). -/
def Config.NoGuess (c : Config) : Prop := ∀ epoch, (c.offer epoch).firstKexFollows = false

/-- The documented maximum of every table limit, 2^20 entries: each limit
sizes a table laid out once, one slot per entry. -/
def Config.TableBounds (c : Config) : Prop :=
  c.noticeLimit ≤ 1048576 ∧ c.transportLimit ≤ 1048576 ∧ c.outputLimit ≤ 1048576 ∧
  c.heldLimit ≤ 1048576 ∧ c.globalLimit ≤ 1048576 ∧ c.requestLimit ≤ 1048576 ∧
  c.channelLimit ≤ 1048576 ∧ c.bufferLimit ≤ 1048576

/-- The engine's choices, stated over the configuration. Protocol duties of a
configuration (a valid identification line, every offered name supported,
the required algorithms, the receive limits) are the protocol's own
definitions, referred to here, not restated:
* RFC 4253 sections 4.2 and 5.1: the engine identifies as "2.0", not the
  compatibility "1.99";
* the offers name only what the implementation supports, and it supports what
  the protocol requires (`Ssh.CapabilitiesOk` of the KEXINIT the engine
  sends), and its algorithm choices (`AlgorithmsChosen`);
* it never guesses (`Config.NoGuess`);
* RFC 4252 section 8: an expired password is answered with PASSWD_CHANGEREQ
  ("the server SHOULD" do so), so the engine supports password change when an
  account is expired;
* every plan uses methods the engine implements (`AlgorithmsChosen`), and
  hostbased only when it is enabled;
* every table has room for at least one entry, and none exceeds its
  documented maximum. -/
def Config.Valid (c : Config) : Prop :=
  Ident.SendValid c.identification ∧ c.identification.proto = nm "2.0" ∧
  (∀ epoch, CapabilitiesOk c.capabilities [.send (.kexinit (c.offer epoch))]) ∧
  AlgorithmsChosen c.capabilities ∧ c.NoGuess ∧ RecvLimits c.receiveLimits ∧
  (∀ user account, c.accounts user = some account → account.expired = true →
    c.passwordChangeSupported = true) ∧
  (∀ u s plan, plan ∈ c.plans u s → ∀ m ∈ plan, c.capabilities.authMethod m = true ∧
    (m = nm "hostbased" → c.hostbasedSupported = true)) ∧
  0 < c.noticeLimit ∧ 0 < c.transportLimit ∧ 0 < c.outputLimit ∧ 0 < c.heldLimit ∧
  0 < c.globalLimit ∧ 0 < c.requestLimit ∧ 0 < c.channelLimit ∧ 0 < c.bufferLimit ∧
  c.TableBounds

/-- RFC 4254 section 5.2, RFC 4253 section 6.1 (owner decision 7): where the
engine cuts data that does not fit one packet. CHANNEL_EXTENDED_DATA encodes
in its data length plus 13 octets (`Ssh.encodeMsg`), so this prefix fits the
send payload limit. RFC 4254 section 5.2 leaves the message boundaries of a
data stream to the sender; the peer's window and maximum packet size still
bound each message (`Ssh.ChanSendOk`). -/
def dataCut (c : Config) : Nat := c.sendLimits.payload - 13

/-! ## Interface -/

/-- RFC 4253 sections 4.2 and 6-11, RFC 4252 sections 4-9, RFC 4254 sections
4-8: what the transport adapter and the application give the engine. -/
structure Received where
  message : Msg
  payload : Bytes
  deriving Repr

/-- RFC 4253 sections 6.4 and 7.3: one packet as the engine hands it to the
adapter, with the sequence number, key epoch and keys it is sent under. -/
structure Packet where
  message : Msg
  sequence : UInt32
  epoch : Nat
  material : Option Material
  deriving Repr

/-- What the engine gives its transport adapter. -/
inductive TransportOutput where
  | identification (value : Ident)
  | preamble (text : Bytes)
  | packet (value : Packet)
  | close
  deriving Repr

/-- What the engine tells the application. -/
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
  | terminal (localId : UInt32) (width height : Option TerminalDimension)
      (modes : List (UInt8 × UInt32))
  | display (text : Bytes)
  | disconnected (reason : UInt32)
  | refused
  deriving Repr

/-- The engine's inputs: the adapter's events, the application's commands,
the clock (`tick`, in milliseconds), and the drains of its output queues. -/
inductive Input where
  | identify
  | preamble (text : Bytes)
  | peerIdentification (identification : Ident)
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
  | sendGeneric (message : Msg)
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

/-- The inputs that are the application's commands. -/
def applicationCommand : Input → Bool
  | .banner .. | .sendGeneric .. | .answerOpen .. | .answerGlobal .. |
    .answerRequest .. | .openLocal .. | .globalRequest .. | .channelRequest .. |
    .sendData .. | .endOutput .. | .closeChannel .. | .grantWindow .. |
    .read .. | .programExit .. | .disconnect .. | .preamble .. => true
  | _ => false

namespace Interface

/-- What the engine assumes of its signing service, in the protocol's terms:
for each host key it holds, the signature on H verifies under that key
(`Ssh.SignatureVerifies`, RFC 4253 sections 6.6 and 8) and has the length
RFC 8332 section 3 requires (`Ssh.SignatureSendValid`). -/
def SignsAsProtocol (P : Prims) (c : Config) : Prop :=
  ∀ epoch alg h, alg ∈ signingKeyAlgs → c.hostKey epoch alg ≠ [] →
    SignatureVerifies P alg (c.hostKey epoch alg) (c.sign alg (c.hostKey epoch alg) h) h ∧
    SignatureSendValid alg (c.hostKey epoch alg) (c.sign alg (c.hostKey epoch alg) h)

end Interface

end SshSpec
