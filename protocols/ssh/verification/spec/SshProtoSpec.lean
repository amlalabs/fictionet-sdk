module
@[expose] public section

/-!
## Mandatory requirements

The table covers RFC 4251 sections 5-7 and the endpoint requirements of
RFCs 4253, 4252 and 4254 in the scope below. Names are in namespace `Ssh`.
Sender duties and receiver duties are distinct. State rules remain here
until a separate move proves equivalence with the engine specification.
Registration procedures and domain ownership are administrative duties, not
endpoint predicates; the existing scope discussion below excludes them.

| RFC section | Mandatory requirement | Existing definition |
| --- | --- | --- |
| 4251 5 | Interpret every nonzero boolean as true; emit only zero or one | `pBool`, `encBool` |
| 4251 5 | Prefix a positive mpint with zero when its sign bit would be set | `mpintBytes`, `mpintMinimal`, `MpintRep` |
| 4251 5 | Omit unnecessary leading zero and all-one bytes; represent zero with no data | `mpintMinimal`, `pMpint`, `encMpint` |
| 4251 5 | Name-list elements are nonempty US-ASCII names without commas | `validListName`, `splitNameList`, `pNameList` |
| 4251 5 | No terminating null in a list or its individual names | `validListName`, `splitNameList` |
| 4251 6 | Support required algorithms, independently of connection policy | `CapabilitiesOk` |
| 4251 6 | Algorithm and method names are nonempty printable US-ASCII, at most 64 bytes, case sensitive | `validAlgName`, `chooseFirst`, `chooseKex` |
| 4251 6 | Registered names have no at-sign, comma, whitespace, control or DEL | `validAlgName` |
| 4251 6 | Private names have exactly one at-sign, valid FQDN suffix, no comma, whitespace, control or DEL, at most 64 bytes | `validAlgName`, `validFqdn` |
| 4253 4.2 | Both parties send the identification in the prescribed form | `GreetingSendValid`, `ConnOk` |
| 4253 4.2 | Version is 2.0; separate optional comments with space; terminate with CR LF | `Ident.SendValid`, `identBody`, `identLine` |
| 4253 4.2 | Do not send null; version and software are printable US-ASCII excluding whitespace and minus | `Ident.SendValid`, `versionChar` |
| 4253 4.2 | Server preamble lines do not begin SSH-; clients can process them | `ServerGreetingSendValid`, `recvServerIdent`, `PeerIdentOk` |
| 4253 5.1 | Clients recognize 1.99 as 2.0; compatibility servers send no preceding lines | `clientAccepts`, `ServerGreetingSendValid` |
| 4253 6 | Initial compression and MAC are none | `EpochState.initial`, `epochAt` |
| 4253 6 | Send at least four padding bytes | `SendPacket` |
| 4253 6 | Enforce alignment to the larger of cipher block size and eight, including stream ciphers | `Framing.align`, `SendPacket`, `RecvPacketForm` |
| 4253 6.1 | Process uncompressed payloads through 32768 bytes and total packets through 35000 bytes | `RecvLimits`, `RecvDirectionComplete`, `ConnOk` |
| 4253 6.2 | Compression state and algorithm selection are independent in each direction | `negotiate`, `dirAlgNames`, `DirectionWire`, `CompressOk` |
| 4253 6.2 | Support none compression | `CapabilitiesOk` |
| 4253 6.3 | Encrypt packet length, padding length, payload and padding | `unencryptedPacket`, `DirectionWire`, `CipherAlg.cipher` |
| 4253 6.3 | Cipher states and algorithm selection are independent in each direction | `negotiate`, `dirAlgNames`, `DirectionWire` |
| 4253 6.3 | Support three-key 3des-cbc and use outer CBC chaining with one IV | `CapabilitiesOk`, `des3Enc`, `CipherAlg.cipher` |
| 4253 6.4 | Initial MAC length is zero | `EpochState.initial`, `MacAlg.len` |
| 4253 6.4 | MAC states and selection are independent in each direction | `negotiate`, `dirAlgNames`, `DirectionWire` |
| 4253 6.4 | Send MAC unencrypted at packet end | `DirectionWire`, `wireOf` |
| 4253 6.4 | Support hmac-sha1 | `CapabilitiesOk` |
| 4253 6.5, 8.1, 8.2 | Support both group1-sha1 and group14-sha1 | `CapabilitiesOk` |
| 4253 6.6 | Support ssh-dss; key type is explicitly known | `CapabilitiesOk`, `PublicKeyBlobOk`, `SignatureVerifies` |
| 4253 6.6 | Default signature identifier is the public-key format identifier | `signatureFormatMatches`, `SignatureVerifies` |
| 4253 7 | Process a correct optimistic guess as the first exchange packet | `PeerGuessOk`, `OwnGuessOk`, `HandlingOk` |
| 4253 7 | Ignore a wrong optimistic packet and send the correct initial packet | `PeerGuessOk`, `OwnGuessOk`, `MustNotProcess`, `dhInitObligation`, `dhReplyObligation` |
| 4253 7.1 | Algorithm lists contain at least one valid name, ordered from most to least preferred with the guess first | `KexInit.SendValid`, `chooseKex`, `chooseHostKey`, `chooseFirst`, `GuessPacketOk` |
| 4253 7.1 | Sender generates a random cookie | `RandomnessOk` |
| 4253 7.1 | Use the common preferred key exchange, otherwise the first client candidate meeting host-key constraints | `kexCandidate`, `chooseKex`, `negotiate` |
| 4253 7.1 | Disconnect if no suitable key exchange or host key exists | `NegotiationFailOk`, `negotiationObligation` |
| 4253 7.1 | Determine host-key capabilities from its algorithm name and select the first suitable client choice | `AlgCaps`, `chooseHostKey`, `negotiate` |
| 4253 7.1 | For each direction choose first common client cipher, MAC and compression; disconnect if any absent | `chooseFirst`, `negotiate`, `NegotiationFailOk`, `negotiationObligation` |
| 4253 7.1 | first_kex_packet_follows exactly indicates an optimistic packet | `OwnGuessOk`, `PeerGuessOk`, `guessedPacketObligation` |
| 4253 7.1 | Silently discard the next packet on a wrong guess, otherwise continue with it | `wrongGuessAt`, `PeerGuessOk`, `HandlingOk` |
| 4253 7.1 | Between own KEXINIT and NEWKEYS send only allowed transport, negotiation and method messages | `KexWindowOk` |
| 4253 7.1 | No SERVICE_REQUEST, SERVICE_ACCEPT or additional KEXINIT inside that interval | `kexAllowed`, `kexWindowOk` |
| 4253 7.1 | During rekey, process in-flight messages before peer KEXINIT | `peerInKexWindow`, `HandlingOk`, `RecvMatches` |
| 4253 7.2 | Derive keys with the exchange hash algorithm and the prescribed K, H, letters and session identifier | `kexHashOf`, `deriveKey`, `dirLetters`, `epochFromKex` |
| 4253 7.2 | Take key bytes from the start of hash output and extend when necessary | `deriveKey`, `extendKey` |
| 4253 7.3 | After sending NEWKEYS use new send keys; after receiving it use new receive keys | `epochIdxExcept`, `epochAt`, `DirectionWire` |
| 4253 8 | Neither send nor accept e or f outside 1 through p-1 | `dhValueOk`, `DhExchangeOk`, `DhValueBad`, `MustNotProcess` |
| 4253 8 | Sign H rather than its unhashed input | `ServerKexdhReplyOk`, `ClientAcceptsReply`, `exchangeHash` |
| 4253 9 | Respond to a new peer KEXINIT; do not change client/server roles | `KexOrderOk`, `kexinitObligation`, `Conn.side` |
| 4253 10 | Disconnect on service rejection; accept a supported permitted service with SERVICE_ACCEPT | `ServiceTraceOk`, `serviceObligation` |
| 4253 11.1 | Understand DISCONNECT, stop sending/receiving after sending it and accepting data after receiving it | `DisconnectRule`, `RecvStopped`, `HandlingOk` |
| 4253 11.2 | Understand and ignore IGNORE after identification | `decodeMsg`, `Ignorable`, `MustNotProcess`, `HandlingOk` |
| 4253 11.3 | Understand DEBUG | `decodeMsg`, `Ignorable`, `HandlingOk` |
| 4253 11.4 | Reply to every unrecognized message with UNIMPLEMENTED in receipt order and otherwise ignore it | `UnimplementedTraceOk`, `unimplementedObligation`, `MustNotProcess` |
| 4252 4, 5.2 | Do not list none as supported; accept it exactly when no authentication is needed, otherwise fail | `Msg.SendValid`, `MethodReplyAllowed`, `AuthStepsOk`, `authObligation` |
| 4252 5 | All authentication requests use the defined format | `encodeMsg`, `decodeMsg` |
| 4252 5 | Check user/service every request; flush prior authentication state on changes or disconnect | `ServerAuthStep`, `AuthStepsOk` |
| 4252 5 | Never accept nonexistent services or users | `MethodReplyAllowed`, `ServerAuthStep` |
| 4252 5 | A new authentication request abandons a previous continuing attempt | `ServerAuthStep`, `AuthStepsOk`, `ServerAuthTraceOk` |
| 4252 5.1 | Rejected authentication returns FAILURE; acceptance returns SUCCESS | `MethodReplyAllowed`, `ServerAuthTraceOk`, `authObligation` |
| 4252 5.1 | Partial success is true exactly when the attempted method succeeded | `MethodReplyAllowed`, `isFailure` |
| 4252 5.1 | Fully process and acknowledge failed requests before processing the next | `ServerAuthTraceOk` |
| 4252 5.1 | Client waits for an earlier reply before a subsequent request; no FAILURE for an aborted method | `ClientAuthTraceOk`, `ServerAuthTraceOk` |
| 4252 5.1 | Send SUCCESS only once; pass subsequent service messages to the service | `AuthStepsOk`, `ServerAuthTraceOk`, `ServerAuthGateOk`, `HandlingOk` |
| 4252 6 | Disconnect on messages numbered 80 or higher before authentication completes | `ServerAuthGateOk`, `authGateObligation` |
| 4252 7 | Every implementation supports publickey | `CapabilitiesOk` |
| 4252 7 | Check key authorization and signature; succeed exactly when both pass | `MethodReplyAllowed`, `AuthSigVerifies` |
| 4252 7 | Reject unsupported public-key algorithms; answer probes with FAILURE or matching PK_OK | `MethodReplyAllowed` |
| 4252 7 | Signed requests return SUCCESS if complete, otherwise FAILURE with the correct partial flag | `MethodReplyAllowed`, `ServerAuthTraceOk`, `authObligation` |
| 4252 8 | Client converts passwords to UTF-8; server converts to local password encoding | `AuthMethod.SendValid`, `AuthPolicy.passwordCorrect` |
| 4252 8 | Never authenticate using an expired password | `MethodReplyAllowed` |
| 4252 9 | Verify host-key ownership, claimed user's login permission and the signature | `AuthPolicy.hostbasedAuthorized`, `MethodReplyAllowed`, `AuthSigVerifies` |
| 4254 4 | Respond appropriately to global requests | `GlobalRepliesTraceOk`, `globalObligation` |
| 4254 4 | Global replies follow request order; channel replies follow order within each channel | `GlobalRepliesTraceOk`, `ChanRepliesTraceOk`, `chanRequestObligation` |
| 4254 5.1 | Reject an unknown channel type with reason three when sending a reason | `OpenReplyOk`, `OpenRepliesTraceOk` |
| 4254 5.2 | Support windows through 2^32-1; never increase above it | `ChanSendOk` |
| 4254 5.2 | Receive transport limit is at least 32768 payload bytes | `RecvLimits` |
| 4254 5.2 | Advertised channel maximum fits the receive transport, and generated data fits the send transport | `MaxPacketAdvertOk`, `MaxPacketAdvertTraceOk`, `SendDirectionOk` |
| 4254 5.3 | On CLOSE return CLOSE unless already sent | `ChanSendOk`, `closeObligation` |
| 4254 6.2 | Ignore zero terminal dimensions | `terminalDimension`, `TerminalTraceOk` |
| 4254 6.3.1 | X11 authentication cookie is hexadecimal | `ChanReq.SendValid` |
| 4254 6.3.2 | Reject X11 opens unless forwarding was requested | `OpenReplyOk`, `OpenRepliesTraceOk` |
| 4254 6.5 | Prevent unauthorized command execution | `ChannelOutcomesOk`, `ProgramOutcomesOk` |
| 4254 7.2 | Reject forwarded-tcpip opens without a previous forwarding request for that port | `OpenReplyOk`, `OpenRepliesTraceOk` |

The name-list order is the sender's declared preference; no external ranking
is assumed. Both assigned DH methods use explicit server authentication;
RFC 4253 sections 7 and 10's client wait after implicit authentication is a
companion-method duty outside the defined wire epochs. `AuthPolicy.passwordCorrect`
and `hostbasedAuthorized` are policy boundaries, not proofs about the external
account store or its encoding conversion. RFC 4251 section 7
contains allocation ranges but no additional endpoint MUST. RFC 4254 section 8
contains terminal-mode format rules, checked by `decodeModes` and
`ModesSendValid`, but no uppercase MUST or MUST NOT.
-/

/-
# SSH protocol specification (RFC 4251 §5-7, RFC 4253, RFC 4252, RFC 4254)

This file states the SSH wire format and its rules in Lean, written from the
RFC text alone. It imports no implementation and no translation. It is meant
to judge an implementation afterwards.

How the spec is organised

* Every message has a decoder (`decodeMsg`): exactly which payloads are valid
  messages, what each one means (a typed `Msg` value, every field), and which
  payloads are rejected and with which `DecodeError`.
* Every message has an encoder (`encodeMsg`) and a sender rule
  (`Msg.SendValid`): every MUST / MUST NOT the RFCs place on a sender. A
  sender's output must be `encodeMsg m` for an `m` that satisfies the rule.
* Where the RFC leaves a choice, the spec states the set of allowed choices as
  a relation: packet padding (`SendPacket`), whether a receiver enforces the
  sender's packet rules (`RecvPacketForm` versus `SendPacket`), the
  receiver's packet-size limit (`RecvLimits`), whether a receiver rejects
  content that breaks a sender rule (`RecvAllowed`, `RefusalJustified`), how
  identification lines end (`IdentMode`), the lines a server sends before its
  identification (`ServerGreetingSendValid`), zlib output (`Prims.zlibOk`),
  and the server's replies to authentication requests (`MethodReplyAllowed`,
  `ServerAuthStep`).
* Each direction's wire bytes are stated in full (`DirectionWire`): packets,
  compression, MAC and encryption per key epoch, with the algorithms and keys
  that each key exchange produces (`epochAt`, §6.2-§6.4, §7.2, §7.3).
* One connection, seen from one party, is a `Conn`: its identification
  lines, its DH secrets, its local trace (`Trace`: what it sent and received,
  in its own order, and how it handled each received message) and the raw
  payloads it received. `ConnOk` is the whole safety statement over it,
  together with the raw bytes it sent and read: the identification lines on
  both sides follow §4.2 and the peer's is the one actually read
  (`GreetingSendValid`, `PeerIdentOk`), the receiver delivers every packet a
  conforming sender can send within its limits (`RecvDirectionComplete`), every
  sent message is allowed in its context, every received payload decodes to
  what the trace says unless discarded after a wrong guess, every handling
  of a received message is one the RFCs
  allow (`HandlingOk`), the key exchange rules hold per exchange (guessed
  packets, negotiation failure, the DH steps, NEWKEYS only after them), the
  keys and algorithms used on the wire are exactly the ones that the
  exchanges in the trace produced (`Conn.kexOutputs`), and the
  authentication, service and connection rules hold over the trace.
* Rules that say a party "MUST respond" or "will respond" are obligations
  (`Obliged`, collected in `PartyLive`), stated over the set of traces a
  party can produce (`Party`): at every point where the party stops to wait
  for input, and in every infinite run, every owed reply is eventually sent
  (unless the connection is closed). Sending IGNORE or anything else forever
  does not discharge an obligation.

Scope: what a stock SSH client or server uses from the assigned RFCs.

* RFC 4251 §5 data types (byte, boolean, uint32, uint64, string, mpint,
  name-list), §6 algorithm and method naming, §7 message number ranges.
* RFC 4253 §4.2 version exchange, §5.1 "1.99", §6 binary packet protocol,
  §6.1 size limits, §6.4 sequence numbers and MAC input, §6.6 ssh-dss /
  ssh-rsa key and signature blobs, §7 key exchange (KEXINIT, negotiation,
  guessed packets, messages allowed during kex), §7.2 key derivation, §7.3
  NEWKEYS, §8 Diffie-Hellman (KEXDH_INIT, KEXDH_REPLY, exchange hash, value
  ranges, groups 1 and 14), §9 re-exchange, §10 service request, §11
  DISCONNECT / IGNORE / DEBUG / UNIMPLEMENTED, §12 numbers.
* RFC 4252 §4-9: USERAUTH_REQUEST with "none", "publickey", "password",
  "hostbased" and unknown methods, FAILURE, SUCCESS, BANNER, PK_OK,
  PASSWD_CHANGEREQ, signed data, server reply rules, message number rules.
* RFC 4254 §4-9: global requests (tcpip-forward, cancel-tcpip-forward),
  replies and their order, channel open (session, x11, forwarded-tcpip,
  direct-tcpip) / confirmation / failure with reason codes, window adjust,
  data, extended data, EOF, CLOSE, channel requests (pty-req, x11-req, env,
  shell, exec, subsystem, window-change, xon-xoff, signal, exit-status,
  exit-signal), terminal-mode encoding, window and close rules.

Left out, each with its reason

* The physical entropy source and random sampling implementation. These are
  external primitives, as are the cryptographic functions below.
  `RandomnessOk` binds every KEXINIT cookie and DH secret, including guessed
  DH packets, to actual indexed draws from those sources. Randomness is a
  property of the generator, not of one sample's bytes. `CapabilitiesOk`
  separately records required implementation support, which may differ from
  the algorithms enabled by local policy for this connection.

* The block functions of DES, Blowfish, Twofish, AES, Serpent, IDEA and
  CAST-128, the ARCFOUR key stream, SHA-1 and MD5, and the DEFLATE / zlib
  stream format. They are defined by FIPS 46-3, FIPS 197, RFC 2144, FIPS
  180-2, RFC 1321 and RFC 1950/1951 (and the cipher papers RFC 4253 cites),
  not by the SSH RFCs, and are parameters (`Prims`). Every rule that RFC 4253
  itself states about them is in the spec: key lengths, block sizes and IV
  lengths (§6.3), the three-key EDE split of 3des-cbc with outer CBC chaining,
  CBC chaining across packets, the HMAC construction of RFC 2104 that §6.4
  names, digest and key lengths and the "-96" truncation (§6.4), which derived
  key (A-F) feeds which direction's IV, cipher and MAC (§7.2), the epoch
  switch at NEWKEYS (§7.3), and the zlib framing rules (§6.2: payload only,
  per direction, fresh context after each key exchange, partial flush at the
  end of each packet; §6.1: the 32768-byte limit is on the uncompressed
  payload).
* The signature mathematics (RSASSA-PKCS1-v1_5, DSS). They are defined by
  RFC 3447 / FIPS 186-2 and are parameters (`Prims.rsaVerify`,
  `Prims.dssVerify`). What is signed (H), with which key (K_S), in which blob
  format (§6.6), and the exact bytes hashed, are stated.
* pgp-sign-rsa / pgp-sign-dss key and signature contents (RFC 4253 §6.6): the
  OpenPGP format of RFC 2440, outside the assigned RFCs. The outer format
  identifier is stated; the contents and their verification are a parameter
  (`Prims.pgpVerify`).
* The undocumented SSH-1 packet protocol used after a legacy peer selects
  version 1.x (RFC 4253 §5). The specified compatibility greeting "1.99",
  including the server's prohibition on preceding lines, is included for
  connections that continue using SSH-2.
* IANA registration of names and ownership of vendor domains (RFC 4251 §6)
  are administrative facts, outside the assigned RFC 4251 §5 wire scope.
  Name syntax and case-sensitive negotiation are specified; equality of two
  names does not establish their registration or domain ownership.
* Timeouts and attempt limits (RFC 4252 §4) and re-keying intervals (RFC 4253
  §9): SHOULD-level and time-based, not message rules.
* Algorithms and extensions from other RFCs that stock clients also use
  (aes*-ctr RFC 4344, hmac-sha2-* RFC 6668, curve25519-sha256 RFC 8731,
  ssh-ed25519 RFC 8709, rsa-sha2-* RFC 8332, ext-info RFC 8308,
  keyboard-interactive RFC 4256, OpenSSH vendor extensions): outside the
  assigned RFC set. Interoperating with a current stock client needs these
  companion specs: such clients do not offer ssh-rsa (SHA-1) signatures, CBC
  ciphers or diffie-hellman-group1-sha1 by default, so no stock client
  completes a key exchange using only RFC 4253 algorithms. They pass through
  this spec's generic layer and each needs its own spec: algorithm names in
  KEXINIT,
  unknown auth methods (`AuthMethod.other`, with method-specific replies
  60-79), unknown global and channel requests and channel types, and
  extension messages (`Msg.unrecognized`: a number with no meaning in the
  current context, such as 30-49 outside a DH exchange or 7 for ext-info).
  This spec allows such messages to be sent (`Msg.SendValid`) and fixes only
  their framing; their content is the extension's. Packets under algorithms
  not defined in RFC 4253 have no wire form in this spec (`epochAt` is
  `none`). Signatures in "publickey" and "hostbased" authentication under a
  public key algorithm defined outside RFC 4253 §6.6 are checked by
  `Prims.otherSigVerify`, the verification function of that algorithm's own
  spec.

Readings of the RFC text that the spec fixes (each is cited where it is used)

* A fixed-format message is exactly its listed fields: bytes after the last
  field are `DecodeError.trailing`. Messages whose format ends in "...."
  (type-specific data) keep those bytes as data.
* The KEXINIT reserved uint32 is "0 (reserved for future extension)": a sender
  MUST send 0; a receiver accepts any value and keeps it.
* Message number 0 lies outside the allocated range 1-255 (RFC 4251 §7); it is
  treated like any unrecognized number (RFC 4253 §11.4: UNIMPLEMENTED).
* The empty language tag is allowed in language-tag fields: RFC 4253 §7.1 and
  RFC 4251 §5 use the empty name-list for "no language preference".
* A receiver delivers a packet only if its MAC matches (RFC 4253 §6.4: "Data
  integrity is protected by including with each packet a MAC") and its
  alignment satisfies §6 ("This constraint MUST be enforced"). Other sender
  padding and minimum-size rules may also be checked by the receiver.
* Key exchange method messages (30-49) and the packet after a guessing
  KEXINIT are processed only after this party has sent its own KEXINIT for
  that exchange (RFC 4253 §7.1: "After the SSH_MSG_KEXINIT message exchange,
  the key exchange algorithm is run"; the method and whether a guess was
  right are known only then).
* A party sends no channel data after it sent EOF or CLOSE on the channel
  (RFC 4254 §5.3: EOF is sent when "a party will no longer send more data to
  a channel"; CLOSE terminates the channel).
* A party continues past the version exchange only with a peer whose
  identification line follows §4.2 (form, characters, no null, at most 255
  characters, protoversion "2.0", or "1.99" at a client, §5.1): a line that
  breaks one of these rules is not "2.0" of this protocol, so the party reads
  no binary packet after it (`PeerIdentOk`).
* "MUST be able to process packets with an uncompressed payload length of
  32768 bytes or less and a total packet size of 35000 bytes or less" (RFC
  4253 §6.1) means the receiver delivers every packet a conforming sender
  produces within the receiver's limits, until it stops reading the
  connection: after it sends or receives DISCONNECT, after it refuses a
  received message for a reason `RefusalJustified` allows, or after a payload
  that does not decode (`RecvDirectionComplete`, `RecvStopped`).
* RFC 4254 §5.2 channel maxima must be representable within the transport's
  receive limits. This is checked with the actual compression relation,
  over valid compression histories, rather than a chosen compressed-size
  estimate, and under every receive key epoch while the channel is open.
* An "unprivileged port" (RFC 4254 §7.1) is 1024-65535: TCP ports are 16
  bits and ports below 1024 are the privileged (system) range.
* RFC 4252 §5.1 "A client MUST NOT send a subsequent request if it has not
  received a response from the server for a previous request" applies to a
  request that "requires further messages to be exchanged" (the sentence
  before it); the same paragraph says "The client MAY send several
  authentication requests without waiting for responses".
-/

namespace Ssh

/-! ## Bytes -/

/-- RFC 4251 §5 "byte": an arbitrary 8-bit value. -/
abbrev Bytes := List UInt8

/-- The US-ASCII bytes of a string literal (used for names and fixed strings;
every literal passed is US-ASCII, where each character is one byte). -/
def nm (s : String) : Bytes := s.toList.map (fun c => UInt8.ofNat c.toNat)

/-- Big-endian, `k` bytes, of `n mod 256^k` ("network byte order", RFC 4251 §5). -/
def beNat : Nat → Nat → Bytes
  | 0, _ => []
  | k + 1, n => UInt8.ofNat (n / 256 ^ k % 256) :: beNat k n

/-- The value of a big-endian byte string. -/
def beVal (d : Bytes) : Nat := d.foldl (fun a b => a * 256 + b.toNat) 0

/-- Split at every occurrence of `sep`. -/
def splitOnByte (sep : UInt8) : Bytes → List Bytes
  | [] => [[]]
  | b :: r =>
    if b = sep then [] :: splitOnByte sep r
    else match splitOnByte sep r with
      | [] => [[b]]
      | x :: xs => (b :: x) :: xs

/-- Join with a separator byte. -/
def joinWith (sep : UInt8) : List Bytes → Bytes
  | [] => []
  | [x] => x
  | x :: xs => x ++ [sep] ++ joinWith sep xs

/-! ## Character classes -/

/-- US-ASCII: bytes 0-127 (RFC 4251 §5 name-list, RFC 4252 §5 names). -/
def isAscii (b : UInt8) : Bool := b < 128

/-- Printable US-ASCII with no whitespace and no control characters:
bytes 33-126. RFC 4251 §6 forbids "whitespace, control characters (ASCII codes
32 or less), or the ASCII code 127 (DEL)". RFC 4253 §4.2 uses "printable
US-ASCII characters, with the exception of whitespace characters" for the
version strings. -/
def isVisible (b : UInt8) : Bool := 33 ≤ b && b ≤ 126

def isAlpha (b : UInt8) : Bool := (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122)
def isDigit (b : UInt8) : Bool := 48 ≤ b && b ≤ 57
def isHexDigit (b : UInt8) : Bool :=
  isDigit b || (65 ≤ b && b ≤ 70) || (97 ≤ b && b ≤ 102)

/-- ISO-10646 UTF-8 as defined by RFC 3629 §4 (the ABNF `UTF8-octets`). The
SSH RFCs require UTF-8 for every human-readable string. -/
def utf8Tail (b : UInt8) : Bool := 0x80 ≤ b && b ≤ 0xBF

def validUtf8 : Bytes → Bool
  | [] => true
  | b :: r =>
    if b ≤ 0x7F then validUtf8 r
    else if 0xC2 ≤ b && b ≤ 0xDF then
      match r with
      | c :: r' => utf8Tail c && validUtf8 r'
      | _ => false
    else if b = 0xE0 then
      match r with
      | c :: d :: r' => (0xA0 ≤ c && c ≤ 0xBF) && utf8Tail d && validUtf8 r'
      | _ => false
    else if (0xE1 ≤ b && b ≤ 0xEC) || (0xEE ≤ b && b ≤ 0xEF) then
      match r with
      | c :: d :: r' => utf8Tail c && utf8Tail d && validUtf8 r'
      | _ => false
    else if b = 0xED then
      match r with
      | c :: d :: r' => (0x80 ≤ c && c ≤ 0x9F) && utf8Tail d && validUtf8 r'
      | _ => false
    else if b = 0xF0 then
      match r with
      | c :: d :: e :: r' =>
        (0x90 ≤ c && c ≤ 0xBF) && utf8Tail d && utf8Tail e && validUtf8 r'
      | _ => false
    else if 0xF1 ≤ b && b ≤ 0xF3 then
      match r with
      | c :: d :: e :: r' => utf8Tail c && utf8Tail d && utf8Tail e && validUtf8 r'
      | _ => false
    else if b = 0xF4 then
      match r with
      | c :: d :: e :: r' =>
        (0x80 ≤ c && c ≤ 0x8F) && utf8Tail d && utf8Tail e && validUtf8 r'
      | _ => false
    else false

/-- A language tag, RFC 3066 §2.1:
`Language-Tag = Primary-subtag *( "-" Subtag )`,
`Primary-subtag = 1*8ALPHA`, `Subtag = 1*8(ALPHA / DIGIT)`.
The empty string (no language) is also accepted; see the header. -/
def validLangTag (t : Bytes) : Bool :=
  t.isEmpty ||
  match splitOnByte 45 t with
  | [] => false
  | p :: subs =>
    (1 ≤ p.length && p.length ≤ 8 && p.all isAlpha) &&
    subs.all (fun s => 1 ≤ s.length && s.length ≤ 8 && s.all (fun b => isAlpha b || isDigit b))

/-- A fully qualified domain name in the preferred syntax of RFC 1034 §3.5:
labels of 1-63 letters, digits and hyphens, starting with a letter and ending
with a letter or digit, separated by dots. Used for the part after "@" in
RFC 4251 §6 names. -/
def validLabel (l : Bytes) : Bool :=
  1 ≤ l.length && l.length ≤ 63 &&
  (match l.head? with | some c => isAlpha c | none => false) &&
  (match l.getLast? with | some c => isAlpha c || isDigit c | none => false) &&
  l.all (fun b => isAlpha b || isDigit b || b = 45)

/-- A host name label, RFC 1123 §2.1: as RFC 1034 §3.5, except that "the
restriction on the first character is relaxed to allow either a letter or a
digit". -/
def validHostLabel (l : Bytes) : Bool :=
  1 ≤ l.length && l.length ≤ 63 &&
  (match l.head? with | some c => isAlpha c || isDigit c | none => false) &&
  (match l.getLast? with | some c => isAlpha c || isDigit c | none => false) &&
  l.all (fun b => isAlpha b || isDigit b || b = 45)

/-- RFC 4251 §6 domain syntax, RFC 1034 §3.1 and RFC 1123 §2.1:
absolute names may end with a dot, and a label may begin with a digit. -/
def validFqdn (d : Bytes) : Bool :=
  let body := if d.getLast? = some 46 then d.dropLast else d
  let labels := splitOnByte 46 body
  !body.isEmpty && labels.all validHostLabel &&
    (labels.map (fun l => l.length + 1)).sum + 1 ≤ 255

/-- RFC 4252 §9 "client host name expressed as the FQDN in US-ASCII": a fully
qualified host name, labels per RFC 1123 §2.1 separated by dots, optionally
written in absolute form with one final dot (RFC 1034 §3.1: a name "which
ends with a dot" is absolute), and at most 255 octets in DNS wire form
(RFC 1034 §3.1: one length octet per label plus the root octet). -/
def validHostFqdn (d : Bytes) : Bool :=
  let body := if d.getLast? = some 46 then d.dropLast else d
  let labels := splitOnByte 46 body
  !body.isEmpty && labels.all validHostLabel &&
  (labels.map (fun l => l.length + 1)).sum + 1 ≤ 255

example : validHostFqdn (nm "client.example.com") = true ∧
    validHostFqdn (nm "client.example.com.") = true ∧
    validHostFqdn (nm "3com.example") = true ∧
    validHostFqdn [] = false ∧ validHostFqdn (nm "foo bar") = false ∧
    validHostFqdn (nm "a..b") = false := by decide

/-- RFC 4251 §6: algorithm and method names. Non-empty, at most 64
characters, printable US-ASCII with no comma, whitespace, control characters or
DEL; names are case-sensitive (byte equality). A name either has no "@" or
exactly one "@" followed by a fully qualified domain name. The same rules
apply to service names (RFC 4253 §10), authentication method names
(RFC 4252 §4), and request, channel and subsystem names (RFC 4254 §4, §5.1,
§5.4, §6.5: "the DNS extensibility naming convention outlined in [SSH-ARCH]"). -/
def validAlgName (n : Bytes) : Bool :=
  1 ≤ n.length && n.length ≤ 64 && n.all isVisible && !n.contains 44 &&
  match splitOnByte 64 n with
  | [_] => true
  | [_, dom] => validFqdn dom
  | _ => false

/-- RFC 4251 §6 examples and counter-examples, checked. -/
example : validAlgName (nm "3des-cbc") = true := by decide
example : validAlgName (nm "ourcipher-cbc@example.com") = true := by decide
example : validAlgName (nm "a@b@example.com") = false := by decide
example : validAlgName (nm "aes,cbc") = false := by decide
example : validAlgName (nm "aes cbc") = false := by decide
example : validLangTag (nm "en-US") = true ∧ validLangTag [] = true ∧
    validLangTag (nm "toolongtag") = false := by decide

/-! ## RFC 4251 §5 data types: decoding -/

/-- Why a payload is not a valid message. -/
inductive DecodeError where
  /-- A field runs past the end of the payload. -/
  | truncated
  /-- Bytes are left after the last field of a fixed-format message. -/
  | trailing
  /-- RFC 4251 §5 mpint: an unnecessary leading 0x00 or 0xFF byte, or the
  value zero not stored as the empty string. -/
  | mpintNotMinimal
  /-- RFC 4251 §5 name-list: an empty name, a non-US-ASCII byte, or a
  terminating null character. -/
  | badNameList
  /-- The payload has no message number byte. -/
  | emptyPayload
  deriving DecidableEq, Repr

/-- Decoders read a payload left to right. -/
abbrev Parser := StateT Bytes (Except DecodeError)

def pByte : Parser UInt8 := fun s =>
  match s with
  | [] => .error .truncated
  | b :: r => .ok (b, r)

def pTake (n : Nat) : Parser Bytes := fun s =>
  if s.length < n then .error .truncated else .ok (s.take n, s.drop n)

/-- The rest of the payload ("...." type-specific data). -/
def pRest : Parser Bytes := fun s => .ok (s, [])

/-- The payload must be fully consumed. -/
def pEnd : Parser Unit := fun s =>
  if s.isEmpty then .ok ((), []) else .error .trailing

/-- RFC 4251 §5 uint32: four bytes, most significant first. -/
def pU32 : Parser UInt32 := do
  let b ← pTake 4
  pure (UInt32.ofNat (beVal b))

/-- RFC 4251 §5 uint64: eight bytes, most significant first. -/
def pU64 : Parser UInt64 := do
  let b ← pTake 8
  pure (UInt64.ofNat (beVal b))

/-- RFC 4251 §5 boolean: one byte; 0 is FALSE and "All non-zero values MUST be
interpreted as TRUE". A receiver never rejects a boolean. -/
def pBool : Parser Bool := do
  let b ← pByte
  pure (b != 0)

/-- RFC 4251 §5 string: uint32 length, then exactly that many bytes. -/
def pStr : Parser Bytes := do
  let n ← pU32
  pTake n.toNat

/-- RFC 4251 §5 mpint, minimality: "Unnecessary leading bytes with the value 0
or 255 MUST NOT be included. The value zero MUST be stored as a string with
zero bytes of data." A leading 0x00 is necessary only when the next byte has
its top bit set; a leading 0xFF only when the next byte has its top bit
clear. -/
def mpintMinimal : Bytes → Bool
  | [] => true
  | [0] => false
  | 0 :: b :: _ => 128 ≤ b
  | 255 :: b :: _ => b < 128
  | _ => true

/-- RFC 4251 §5 mpint, value: two's complement, most significant byte first;
"Negative numbers have the value 1 as the most significant bit of the first
byte". -/
def twosVal (d : Bytes) : Int :=
  match d with
  | [] => 0
  | b :: _ =>
    if 128 ≤ b then (beVal d : Int) - (2 ^ (8 * d.length) : Nat)
    else (beVal d : Int)

/-- RFC 4251 §5 mpint: a string holding the minimal two's complement form.
Non-minimal forms are not mpints and are rejected. -/
def pMpint : Parser Int := do
  let d ← pStr
  if mpintMinimal d then pure (twosVal d) else throw .mpintNotMinimal

/-- RFC 4251 §5 name: "A name MUST have a non-zero length, and it MUST NOT
contain a comma", "MUST be in US-ASCII", and "Terminating null characters MUST
NOT be used ... for the individual names". The comma rule holds by
construction since names are split at commas. -/
def validListName (n : Bytes) : Bool :=
  !n.isEmpty && n.all isAscii && n.getLast? != some 0

/-- RFC 4251 §5 name-list contents: the empty string is the empty list;
otherwise the comma-separated names, each a valid name. -/
def splitNameList (d : Bytes) : Option (List Bytes) :=
  if d.isEmpty then some []
  else
    let parts := splitOnByte 44 d
    if parts.all validListName then some parts else none

/-- RFC 4251 §5 name-list. -/
def pNameList : Parser (List Bytes) := do
  let d ← pStr
  match splitNameList d with
  | some l => pure l
  | none => throw .badNameList

/-! ## RFC 4251 §5 data types: encoding -/

def encU32 (x : UInt32) : Bytes := beNat 4 x.toNat
def encU64 (x : UInt64) : Bytes := beNat 8 x.toNat

/-- "applications MUST NOT store values other than 0 and 1". -/
def encBool (b : Bool) : Bytes := [if b then 1 else 0]

/-- A string is its uint32 length and its bytes. The length must fit in a
uint32 (`FitsU32`); the packet-length limit (`SendPacket`) implies it. -/
def encStr (s : Bytes) : Bytes := beNat 4 s.length ++ s

def FitsU32 (s : Bytes) : Prop := s.length < 2 ^ 32

/-- Bit length of a natural number (0 for 0). Structural on a fuel bound. -/
def bitLenAux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, x => if x = 0 then 0 else 1 + bitLenAux fuel (x / 2)

def bitLen (x : Nat) : Nat := bitLenAux x x

/-- The minimal two's complement bytes of `v`: zero is empty; a positive value
needs room for a clear sign bit; a negative value `-m` needs the fewest `k`
bytes with `m ≤ 2^(8k-1)`. -/
def mpintBytes (v : Int) : Bytes :=
  if v = 0 then []
  else if 0 < v then
    let n := v.toNat
    beNat ((bitLen n + 8) / 8) n
  else
    let m := (-v).toNat
    let k := (bitLen (m - 1) + 8) / 8
    beNat k (2 ^ (8 * k) - m)

/-- The mpint encoding relation of RFC 4251 §5: `d` represents `v` iff it is
minimal and its two's complement value is `v`. `mpintBytes` computes it. -/
def MpintRep (v : Int) (d : Bytes) : Prop := mpintMinimal d = true ∧ twosVal d = v

def encMpint (v : Int) : Bytes := encStr (mpintBytes v)

/-- A name-list is a string of the names joined by commas. -/
def encNameList (l : List Bytes) : Bytes := encStr (joinWith 44 l)

/-- RFC 4251 §5 examples, checked. -/
example : encU32 699921578 = [0x29, 0xb7, 0xf4, 0xaa] := by decide
example : mpintBytes 0 = [] := by decide
example : mpintBytes 0x9a378f9b2e332a7 = [0x09, 0xa3, 0x78, 0xf9, 0xb2, 0xe3, 0x32, 0xa7] := by
  decide
example : mpintBytes 0x80 = [0x00, 0x80] := by decide
example : mpintBytes (-0x1234) = [0xed, 0xcc] := by decide
example : mpintBytes (-0xdeadbeef) = [0xff, 0x21, 0x52, 0x41, 0x11] := by decide
example : twosVal [0xff, 0x21, 0x52, 0x41, 0x11] = -0xdeadbeef := by decide
example : mpintMinimal [0x00, 0x80] = true ∧ mpintMinimal [0x00, 0x7f] = false ∧
    mpintMinimal [0xff, 0x80] = false ∧ mpintMinimal [0xff] = true := by decide
example : splitNameList [] = some [] := by decide
example : splitNameList [0x7a, 0x6c, 0x69, 0x62, 0x2c, 0x6e, 0x6f, 0x6e, 0x65] =
    some [[0x7a, 0x6c, 0x69, 0x62], [0x6e, 0x6f, 0x6e, 0x65]] := by decide
example : splitNameList [0x7a, 0x2c] = none := by decide

/-! ## RFC 4251 §7, RFC 4253 §12, RFC 4252 §6, RFC 4254 §9: message numbers -/

def SSH_MSG_DISCONNECT : UInt8 := 1
def SSH_MSG_IGNORE : UInt8 := 2
def SSH_MSG_UNIMPLEMENTED : UInt8 := 3
def SSH_MSG_DEBUG : UInt8 := 4
def SSH_MSG_SERVICE_REQUEST : UInt8 := 5
def SSH_MSG_SERVICE_ACCEPT : UInt8 := 6
def SSH_MSG_KEXINIT : UInt8 := 20
def SSH_MSG_NEWKEYS : UInt8 := 21
def SSH_MSG_KEXDH_INIT : UInt8 := 30
def SSH_MSG_KEXDH_REPLY : UInt8 := 31
def SSH_MSG_USERAUTH_REQUEST : UInt8 := 50
def SSH_MSG_USERAUTH_FAILURE : UInt8 := 51
def SSH_MSG_USERAUTH_SUCCESS : UInt8 := 52
def SSH_MSG_USERAUTH_BANNER : UInt8 := 53
def SSH_MSG_USERAUTH_PK_OK : UInt8 := 60
def SSH_MSG_USERAUTH_PASSWD_CHANGEREQ : UInt8 := 60
def SSH_MSG_GLOBAL_REQUEST : UInt8 := 80
def SSH_MSG_REQUEST_SUCCESS : UInt8 := 81
def SSH_MSG_REQUEST_FAILURE : UInt8 := 82
def SSH_MSG_CHANNEL_OPEN : UInt8 := 90
def SSH_MSG_CHANNEL_OPEN_CONFIRMATION : UInt8 := 91
def SSH_MSG_CHANNEL_OPEN_FAILURE : UInt8 := 92
def SSH_MSG_CHANNEL_WINDOW_ADJUST : UInt8 := 93
def SSH_MSG_CHANNEL_DATA : UInt8 := 94
def SSH_MSG_CHANNEL_EXTENDED_DATA : UInt8 := 95
def SSH_MSG_CHANNEL_EOF : UInt8 := 96
def SSH_MSG_CHANNEL_CLOSE : UInt8 := 97
def SSH_MSG_CHANNEL_REQUEST : UInt8 := 98
def SSH_MSG_CHANNEL_SUCCESS : UInt8 := 99
def SSH_MSG_CHANNEL_FAILURE : UInt8 := 100

/-- RFC 4251 §7 ranges. -/
def isTransportGeneric (n : Nat) : Bool := 1 ≤ n && n ≤ 19
def isAlgNegotiation (n : Nat) : Bool := 20 ≤ n && n ≤ 29
def isKexMethodSpecific (n : Nat) : Bool := 30 ≤ n && n ≤ 49
def isUserauthGeneric (n : Nat) : Bool := 50 ≤ n && n ≤ 59
def isUserauthMethodSpecific (n : Nat) : Bool := 60 ≤ n && n ≤ 79
def isConnectionRange (n : Nat) : Bool := 80 ≤ n && n ≤ 127

/-- The numbers whose meaning the assigned RFCs fix independently of the
method in progress (RFC 4253 §12, RFC 4252 §6, RFC 4254 §9). -/
def fixedNumbers : List Nat :=
  [1, 2, 3, 4, 5, 6, 20, 21, 50, 51, 52, 53, 80, 81, 82] ++ (List.range 11).map (· + 90)

/-! ## RFC 4253 §11.1 and RFC 4254 §5.1, §5.2: code tables -/

/-- RFC 4253 §11.1 disconnect reason codes. -/
def SSH_DISCONNECT_HOST_NOT_ALLOWED_TO_CONNECT : UInt32 := 1
def SSH_DISCONNECT_PROTOCOL_ERROR : UInt32 := 2
def SSH_DISCONNECT_KEY_EXCHANGE_FAILED : UInt32 := 3
def SSH_DISCONNECT_RESERVED : UInt32 := 4
def SSH_DISCONNECT_MAC_ERROR : UInt32 := 5
def SSH_DISCONNECT_COMPRESSION_ERROR : UInt32 := 6
def SSH_DISCONNECT_SERVICE_NOT_AVAILABLE : UInt32 := 7
def SSH_DISCONNECT_PROTOCOL_VERSION_NOT_SUPPORTED : UInt32 := 8
def SSH_DISCONNECT_HOST_KEY_NOT_VERIFIABLE : UInt32 := 9
def SSH_DISCONNECT_CONNECTION_LOST : UInt32 := 10
def SSH_DISCONNECT_BY_APPLICATION : UInt32 := 11
def SSH_DISCONNECT_TOO_MANY_CONNECTIONS : UInt32 := 12
def SSH_DISCONNECT_AUTH_CANCELLED_BY_USER : UInt32 := 13
def SSH_DISCONNECT_NO_MORE_AUTH_METHODS_AVAILABLE : UInt32 := 14
def SSH_DISCONNECT_ILLEGAL_USER_NAME : UInt32 := 15

/-- RFC 4253 §11.1: a sender uses a code from the table (1-15) or the PRIVATE
USE range 0xFE000000-0xFFFFFFFF. Codes 0x10-0xFDFFFFFF are reserved for IETF
CONSENSUS assignment and none is assigned by the assigned RFCs. A receiver
accepts any uint32 ("All implementations MUST be able to process this
message"). -/
def disconnectReasonSendable (c : UInt32) : Bool :=
  (1 ≤ c && c ≤ 15) || 0xFE000000 ≤ c

/-- RFC 4254 §5.1 channel open failure reason codes. -/
def SSH_OPEN_ADMINISTRATIVELY_PROHIBITED : UInt32 := 1
def SSH_OPEN_CONNECT_FAILED : UInt32 := 2
def SSH_OPEN_UNKNOWN_CHANNEL_TYPE : UInt32 := 3
def SSH_OPEN_RESOURCE_SHORTAGE : UInt32 := 4

/-- RFC 4254 §5.1: table codes 1-4 or PRIVATE USE 0xFE000000-0xFFFFFFFF. -/
def openFailureReasonSendable (c : UInt32) : Bool :=
  (1 ≤ c && c ≤ 4) || 0xFE000000 ≤ c

/-- RFC 4254 §5.2 extended data type codes. -/
def SSH_EXTENDED_DATA_STDERR : UInt32 := 1

/-- RFC 4254 §5.2: code 1 or PRIVATE USE 0xFE000000-0xFFFFFFFF. -/
def extendedDataCodeSendable (c : UInt32) : Bool := c = 1 || 0xFE000000 ≤ c

/-! ## Message values -/

/-- RFC 4253 §7.1 SSH_MSG_KEXINIT fields. -/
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

/-- RFC 4252 §5, §5.2, §7, §8, §9: the method-specific part of
SSH_MSG_USERAUTH_REQUEST. -/
inductive AuthMethod where
  /-- "none" (§5.2): no further fields. -/
  | methodNone
  /-- "publickey" with boolean FALSE (§7): algorithm name and key blob. -/
  | publickeyQuery (alg blob : Bytes)
  /-- "publickey" with boolean TRUE (§7): algorithm, key and signature. -/
  | publickeySigned (alg key sig : Bytes)
  /-- "password" with boolean FALSE (§8): the password. -/
  | password (pw : Bytes)
  /-- "password" with boolean TRUE (§8): old and new password. -/
  | passwordChange (old new : Bytes)
  /-- "hostbased" (§9). -/
  | hostbased (alg hostKey hostName clientUser sig : Bytes)
  /-- Any other method name, with its method-specific fields as raw bytes. -/
  | other (name fields : Bytes)
  deriving DecidableEq, Repr

/-- RFC 4254 §4, §7.1: global request kinds. -/
inductive GlobalReq where
  | tcpipForward (addr : Bytes) (port : UInt32)
  | cancelTcpipForward (addr : Bytes) (port : UInt32)
  | other (name data : Bytes)
  deriving DecidableEq, Repr

/-- RFC 4254 §5.1, §6.1, §6.3.2, §7.2: channel types and their open data. -/
inductive ChanType where
  | session
  | x11 (origAddr : Bytes) (origPort : UInt32)
  | forwardedTcpip (connAddr : Bytes) (connPort : UInt32) (origAddr : Bytes) (origPort : UInt32)
  | directTcpip (host : Bytes) (port : UInt32) (origAddr : Bytes) (origPort : UInt32)
  | other (name data : Bytes)
  deriving DecidableEq, Repr

/-- RFC 4254 §5.4, §6.2-§6.10: channel request kinds. -/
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

/-- Every message of the scope. `unrecognized` is a payload whose number has
no meaning in the current context (RFC 4253 §11.4). -/
inductive Msg where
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

/-! ## Decoding context

Numbers 30-49 are reused by key exchange methods (RFC 4253 §12) and 60-79 by
authentication methods (RFC 4252 §6), so their meaning depends on the
exchange in progress. -/

inductive KexMethodCtx where
  /-- diffie-hellman-group1-sha1 or diffie-hellman-group14-sha1 (§8). -/
  | dh
  /-- Any other key exchange method: its messages are outside this spec. -/
  | other
  deriving DecidableEq, Repr

inductive AuthCtx where
  /-- The last request sent was "publickey": 60 is SSH_MSG_USERAUTH_PK_OK. -/
  | publickey
  /-- The last request sent was "password": 60 is
  SSH_MSG_USERAUTH_PASSWD_CHANGEREQ. -/
  | password
  /-- Another method, or none: 60-79 have no meaning here. -/
  | other
  deriving DecidableEq, Repr

structure Ctx where
  kex : Option KexMethodCtx
  auth : AuthCtx
  /-- RFC 4254 §5.4: request names are local to the channel type. -/
  channelType : Option ChanType := none
  deriving DecidableEq, Repr

/-! ## Message decoding -/

/-- RFC 4252 §5, §5.2, §7, §8, §9: the method-specific fields. The boolean of
"publickey" and "password" picks the format; any non-zero byte is TRUE. -/
def pAuthMethod (meth : Bytes) : Parser AuthMethod :=
  if meth = nm "none" then do
    pEnd; pure .methodNone
  else if meth = nm "publickey" then do
    let signed ← pBool
    let alg ← pStr
    let key ← pStr
    if signed then do
      let sig ← pStr
      pEnd; pure (.publickeySigned alg key sig)
    else do
      pEnd; pure (.publickeyQuery alg key)
  else if meth = nm "password" then do
    let change ← pBool
    let a ← pStr
    if change then do
      let b ← pStr
      pEnd; pure (.passwordChange a b)
    else do
      pEnd; pure (.password a)
  else if meth = nm "hostbased" then do
    let alg ← pStr
    let key ← pStr
    let host ← pStr
    let cuser ← pStr
    let sig ← pStr
    pEnd; pure (.hostbased alg key host cuser sig)
  else do
    let r ← pRest
    pure (.other meth r)

/-- RFC 4254 §4, §7.1. -/
def pGlobalReq (name : Bytes) : Parser GlobalReq :=
  if name = nm "tcpip-forward" then do
    let a ← pStr; let p ← pU32; pEnd; pure (.tcpipForward a p)
  else if name = nm "cancel-tcpip-forward" then do
    let a ← pStr; let p ← pU32; pEnd; pure (.cancelTcpipForward a p)
  else do
    let r ← pRest; pure (.other name r)

/-- RFC 4254 §6.1, §6.3.2, §7.2. -/
def pChanType (name : Bytes) : Parser ChanType :=
  if name = nm "session" then do
    pEnd; pure .session
  else if name = nm "x11" then do
    let a ← pStr; let p ← pU32; pEnd; pure (.x11 a p)
  else if name = nm "forwarded-tcpip" then do
    let a ← pStr; let p ← pU32; let oa ← pStr; let op ← pU32; pEnd
    pure (.forwardedTcpip a p oa op)
  else if name = nm "direct-tcpip" then do
    let a ← pStr; let p ← pU32; let oa ← pStr; let op ← pU32; pEnd
    pure (.directTcpip a p oa op)
  else do
    let r ← pRest; pure (.other name r)

/-- RFC 4254 §6.2-§6.10. -/
def pChanReq (name : Bytes) : Parser ChanReq :=
  if name = nm "pty-req" then do
    let t ← pStr; let c ← pU32; let r ← pU32; let w ← pU32; let h ← pU32
    let m ← pStr; pEnd; pure (.ptyReq t c r w h m)
  else if name = nm "x11-req" then do
    let s ← pBool; let p ← pStr; let ck ← pStr; let n ← pU32; pEnd
    pure (.x11Req s p ck n)
  else if name = nm "env" then do
    let a ← pStr; let b ← pStr; pEnd; pure (.env a b)
  else if name = nm "shell" then do
    pEnd; pure .shell
  else if name = nm "exec" then do
    let c ← pStr; pEnd; pure (.exec c)
  else if name = nm "subsystem" then do
    let s ← pStr; pEnd; pure (.subsystem s)
  else if name = nm "window-change" then do
    let c ← pU32; let r ← pU32; let w ← pU32; let h ← pU32; pEnd
    pure (.windowChange c r w h)
  else if name = nm "xon-xoff" then do
    let b ← pBool; pEnd; pure (.xonXoff b)
  else if name = nm "signal" then do
    let s ← pStr; pEnd; pure (.signal s)
  else if name = nm "exit-status" then do
    let s ← pU32; pEnd; pure (.exitStatus s)
  else if name = nm "exit-signal" then do
    let s ← pStr; let c ← pBool; let m ← pStr; let l ← pStr; pEnd
    pure (.exitSignal s c m l)
  else do
    let r ← pRest; pure (.other name r)

/-- The body after the message number. -/
def pBody (ctx : Ctx) (n : UInt8) : Parser Msg :=
  match n.toNat with
  -- RFC 4253 §11.1
  | 1 => do let r ← pU32; let d ← pStr; let l ← pStr; pEnd; pure (.disconnect r d l)
  -- RFC 4253 §11.2
  | 2 => do let d ← pStr; pEnd; pure (.ignore d)
  -- RFC 4253 §11.4
  | 3 => do let s ← pU32; pEnd; pure (.unimplemented s)
  -- RFC 4253 §11.3
  | 4 => do let a ← pBool; let m ← pStr; let l ← pStr; pEnd; pure (.debug a m l)
  -- RFC 4253 §10
  | 5 => do let s ← pStr; pEnd; pure (.serviceRequest s)
  | 6 => do let s ← pStr; pEnd; pure (.serviceAccept s)
  -- RFC 4253 §7.1
  | 20 => do
    let cookie ← pTake 16
    let kex ← pNameList; let hk ← pNameList
    let ec ← pNameList; let es ← pNameList
    let mc ← pNameList; let ms ← pNameList
    let cc ← pNameList; let cs ← pNameList
    let lc ← pNameList; let ls ← pNameList
    let f ← pBool; let r ← pU32; pEnd
    pure (.kexinit ⟨cookie, kex, hk, ec, es, mc, ms, cc, cs, lc, ls, f, r⟩)
  -- RFC 4253 §7.3
  | 21 => do pEnd; pure .newkeys
  -- RFC 4253 §8, only inside a DH exchange
  | 30 =>
    if ctx.kex = some .dh then do let e ← pMpint; pEnd; pure (.kexdhInit e)
    else do let r ← pRest; pure (.unrecognized n r)
  | 31 =>
    if ctx.kex = some .dh then do
      let k ← pStr; let f ← pMpint; let s ← pStr; pEnd; pure (.kexdhReply k f s)
    else do let r ← pRest; pure (.unrecognized n r)
  -- RFC 4252 §5
  | 50 => do
    let u ← pStr; let s ← pStr; let m ← pStr
    let meth ← pAuthMethod m
    pure (.userauthRequest u s meth)
  -- RFC 4252 §5.1
  | 51 => do let l ← pNameList; let p ← pBool; pEnd; pure (.userauthFailure l p)
  | 52 => do pEnd; pure .userauthSuccess
  -- RFC 4252 §5.4
  | 53 => do let m ← pStr; let l ← pStr; pEnd; pure (.userauthBanner m l)
  -- RFC 4252 §7 and §8: 60 depends on the method in progress
  | 60 =>
    match ctx.auth with
    | .publickey => do let a ← pStr; let b ← pStr; pEnd; pure (.userauthPkOk a b)
    | .password => do let p ← pStr; let l ← pStr; pEnd; pure (.userauthPasswdChangereq p l)
    | .other => do let r ← pRest; pure (.unrecognized n r)
  -- RFC 4254 §4
  | 80 => do
    let name ← pStr; let w ← pBool
    let req ← pGlobalReq name
    pure (.globalRequest w req)
  | 81 => do let r ← pRest; pure (.requestSuccess r)
  | 82 => do pEnd; pure .requestFailure
  -- RFC 4254 §5.1
  | 90 => do
    let t ← pStr; let s ← pU32; let w ← pU32; let m ← pU32
    let ct ← pChanType t
    pure (.channelOpen s w m ct)
  | 91 => do
    let r ← pU32; let s ← pU32; let w ← pU32; let m ← pU32; let d ← pRest
    pure (.channelOpenConfirmation r s w m d)
  | 92 => do
    let r ← pU32; let c ← pU32; let d ← pStr; let l ← pStr; pEnd
    pure (.channelOpenFailure r c d l)
  -- RFC 4254 §5.2
  | 93 => do let r ← pU32; let b ← pU32; pEnd; pure (.channelWindowAdjust r b)
  | 94 => do let r ← pU32; let d ← pStr; pEnd; pure (.channelData r d)
  | 95 => do let r ← pU32; let c ← pU32; let d ← pStr; pEnd; pure (.channelExtendedData r c d)
  -- RFC 4254 §5.3
  | 96 => do let r ← pU32; pEnd; pure (.channelEof r)
  | 97 => do let r ← pU32; pEnd; pure (.channelClose r)
  -- RFC 4254 §5.4
  | 98 => do
    let r ← pU32; let t ← pStr; let w ← pBool
    let req ← match ctx.channelType with
      | some .session | none => pChanReq t
      | some _ => do let data ← pRest; pure (.other t data)
    pure (.channelRequest r w req)
  | 99 => do let r ← pU32; pEnd; pure (.channelSuccess r)
  | 100 => do let r ← pU32; pEnd; pure (.channelFailure r)
  -- RFC 4253 §11.4: every other number is unrecognized
  | _ => do let r ← pRest; pure (.unrecognized n r)

/-- The meaning of a (decrypted, decompressed) payload. The first byte is the
message number (RFC 4251 §7). -/
def decodeMsg (ctx : Ctx) (payload : Bytes) : Except DecodeError Msg :=
  match payload with
  | [] => .error .emptyPayload
  | n :: body => (pBody ctx n).run' body

/-! ## Message encoding -/

def encAuthMethod : AuthMethod → Bytes
  | .methodNone => encStr (nm "none")
  | .publickeyQuery a b => encStr (nm "publickey") ++ encBool false ++ encStr a ++ encStr b
  | .publickeySigned a k s =>
    encStr (nm "publickey") ++ encBool true ++ encStr a ++ encStr k ++ encStr s
  | .password p => encStr (nm "password") ++ encBool false ++ encStr p
  | .passwordChange o n => encStr (nm "password") ++ encBool true ++ encStr o ++ encStr n
  | .hostbased a k h u s =>
    encStr (nm "hostbased") ++ encStr a ++ encStr k ++ encStr h ++ encStr u ++ encStr s
  | .other name f => encStr name ++ f

def encGlobalReq (w : Bool) : GlobalReq → Bytes
  | .tcpipForward a p => encStr (nm "tcpip-forward") ++ encBool w ++ encStr a ++ encU32 p
  | .cancelTcpipForward a p =>
    encStr (nm "cancel-tcpip-forward") ++ encBool w ++ encStr a ++ encU32 p
  | .other name d => encStr name ++ encBool w ++ d

def chanTypeName : ChanType → Bytes
  | .session => nm "session"
  | .x11 .. => nm "x11"
  | .forwardedTcpip .. => nm "forwarded-tcpip"
  | .directTcpip .. => nm "direct-tcpip"
  | .other name _ => name

def chanTypeData : ChanType → Bytes
  | .session => []
  | .x11 a p => encStr a ++ encU32 p
  | .forwardedTcpip a p oa op => encStr a ++ encU32 p ++ encStr oa ++ encU32 op
  | .directTcpip a p oa op => encStr a ++ encU32 p ++ encStr oa ++ encU32 op
  | .other _ d => d

def chanReqName : ChanReq → Bytes
  | .ptyReq .. => nm "pty-req"
  | .x11Req .. => nm "x11-req"
  | .env .. => nm "env"
  | .shell => nm "shell"
  | .exec .. => nm "exec"
  | .subsystem .. => nm "subsystem"
  | .windowChange .. => nm "window-change"
  | .xonXoff .. => nm "xon-xoff"
  | .signal .. => nm "signal"
  | .exitStatus .. => nm "exit-status"
  | .exitSignal .. => nm "exit-signal"
  | .other name _ => name

def chanReqData : ChanReq → Bytes
  | .ptyReq t c r w h m => encStr t ++ encU32 c ++ encU32 r ++ encU32 w ++ encU32 h ++ encStr m
  | .x11Req s p ck n => encBool s ++ encStr p ++ encStr ck ++ encU32 n
  | .env a b => encStr a ++ encStr b
  | .shell => []
  | .exec c => encStr c
  | .subsystem s => encStr s
  | .windowChange c r w h => encU32 c ++ encU32 r ++ encU32 w ++ encU32 h
  | .xonXoff b => encBool b
  | .signal s => encStr s
  | .exitStatus s => encU32 s
  | .exitSignal s c m l => encStr s ++ encBool c ++ encStr m ++ encStr l
  | .other _ d => d

def encKexInit (k : KexInit) : Bytes :=
  k.cookie ++ encNameList k.kexAlgs ++ encNameList k.hostKeyAlgs ++
  encNameList k.encC2S ++ encNameList k.encS2C ++
  encNameList k.macC2S ++ encNameList k.macS2C ++
  encNameList k.compC2S ++ encNameList k.compS2C ++
  encNameList k.langC2S ++ encNameList k.langS2C ++
  encBool k.firstKexFollows ++ encU32 k.reserved

/-- The payload of a message: its number, then its fields in order. -/
def encodeMsg : Msg → Bytes
  | .disconnect r d l => [1] ++ encU32 r ++ encStr d ++ encStr l
  | .ignore d => [2] ++ encStr d
  | .unimplemented s => [3] ++ encU32 s
  | .debug a m l => [4] ++ encBool a ++ encStr m ++ encStr l
  | .serviceRequest s => [5] ++ encStr s
  | .serviceAccept s => [6] ++ encStr s
  | .kexinit k => [20] ++ encKexInit k
  | .newkeys => [21]
  | .kexdhInit e => [30] ++ encMpint e
  | .kexdhReply k f s => [31] ++ encStr k ++ encMpint f ++ encStr s
  | .userauthRequest u s m => [50] ++ encStr u ++ encStr s ++ encAuthMethod m
  | .userauthFailure l p => [51] ++ encNameList l ++ encBool p
  | .userauthSuccess => [52]
  | .userauthBanner m l => [53] ++ encStr m ++ encStr l
  | .userauthPkOk a b => [60] ++ encStr a ++ encStr b
  | .userauthPasswdChangereq p l => [60] ++ encStr p ++ encStr l
  | .globalRequest w r => [80] ++ encGlobalReq w r
  | .requestSuccess d => [81] ++ d
  | .requestFailure => [82]
  | .channelOpen s w m t => [90] ++ encStr (chanTypeName t) ++ encU32 s ++ encU32 w ++ encU32 m ++ chanTypeData t
  | .channelOpenConfirmation r s w m d => [91] ++ encU32 r ++ encU32 s ++ encU32 w ++ encU32 m ++ d
  | .channelOpenFailure r c d l => [92] ++ encU32 r ++ encU32 c ++ encStr d ++ encStr l
  | .channelWindowAdjust r b => [93] ++ encU32 r ++ encU32 b
  | .channelData r d => [94] ++ encU32 r ++ encStr d
  | .channelExtendedData r c d => [95] ++ encU32 r ++ encU32 c ++ encStr d
  | .channelEof r => [96] ++ encU32 r
  | .channelClose r => [97] ++ encU32 r
  | .channelRequest r w q => [98] ++ encU32 r ++ encStr (chanReqName q) ++ encBool w ++ chanReqData q
  | .channelSuccess r => [99] ++ encU32 r
  | .channelFailure r => [100] ++ encU32 r
  | .unrecognized n b => [n] ++ b

/-- The message number of a message. -/
def msgNum (m : Msg) : Nat := ((encodeMsg m).headD 0).toNat

/-! ## Sender rules for message contents -/

inductive Side where
  | client
  | server
  deriving DecidableEq, Repr

/-- Which side may send a message. `none` means either side.
RFC 4253 §8 (KEXDH_INIT from C, KEXDH_REPLY from S), §10 (service request
from the client, accept from the server), RFC 4252 §5-§6 (the client sends
only SSH_MSG_USERAUTH_REQUEST; FAILURE, SUCCESS, BANNER and 60-79 are sent
only by the server). -/
def senderOf : Msg → Option Side
  | .serviceRequest _ => some .client
  | .serviceAccept _ => some .server
  | .kexdhInit _ => some .client
  | .kexdhReply .. => some .server
  | .userauthRequest .. => some .client
  | .userauthFailure .. => some .server
  | .userauthSuccess => some .server
  | .userauthBanner .. => some .server
  | .userauthPkOk .. => some .server
  | .userauthPasswdChangereq .. => some .server
  -- RFC 4252 §6 assigns every method-specific authentication message to servers.
  | .unrecognized n _ => if isUserauthMethodSpecific n.toNat then some .server else none
  | _ => none

/-- Names that have their own constructor; `other` must not use them, so each
byte string has one meaning. -/
def authMethodKnown : List Bytes := [nm "none", nm "publickey", nm "password", nm "hostbased"]
def globalReqKnown : List Bytes := [nm "tcpip-forward", nm "cancel-tcpip-forward"]
def chanTypeKnown : List Bytes := [nm "session", nm "x11", nm "forwarded-tcpip", nm "direct-tcpip"]
def chanReqKnown : List Bytes :=
  [nm "pty-req", nm "x11-req", nm "env", nm "shell", nm "exec", nm "subsystem",
   nm "window-change", nm "xon-xoff", nm "signal", nm "exit-status", nm "exit-signal"]

/-- RFC 4254 §6.10 signal names: the 13 POSIX names, or "sig-name@xyz" where
neither part contains "@". -/
def stdSignals : List Bytes :=
  [nm "ABRT", nm "ALRM", nm "FPE", nm "HUP", nm "ILL", nm "INT", nm "KILL",
   nm "PIPE", nm "QUIT", nm "SEGV", nm "TERM", nm "USR1", nm "USR2"]

def validSignalName (s : Bytes) : Bool :=
  stdSignals.contains s || (splitOnByte 64 s).length = 2

/-! ### RFC 4254 §8 terminal modes -/

/-- How an encoded terminal-mode stream ends. -/
inductive ModesEnd where
  /-- TTY_OP_END (0), with any bytes that follow it. -/
  | ttyOpEnd (after : Bytes)
  /-- An opcode 160-255: "not yet defined, and cause parsing to stop"; the
  remaining bytes are not parsed. -/
  | undefinedOpcode (op : UInt8) (after : Bytes)
  deriving DecidableEq, Repr

/-- RFC 4254 §8: opcode-argument pairs; opcodes 1-159 take a uint32
argument; the stream is terminated by TTY_OP_END (0x00). A stream that runs
out before a terminator, or inside an argument, is truncated. -/
def decodeModes : Bytes → Except DecodeError (List (UInt8 × UInt32) × ModesEnd)
  | [] => .error .truncated
  | op :: r =>
    if op = 0 then .ok ([], .ttyOpEnd r)
    else if 160 ≤ op then .ok ([], .undefinedOpcode op r)
    else
      match r with
      | a :: b :: c :: d :: r' =>
        match decodeModes r' with
        | .ok (l, e) => .ok ((op, UInt32.ofNat (beVal [a, b, c, d])) :: l, e)
        | .error err => .error err
      | _ => .error .truncated

/-- RFC 4254 §8 opcode table. -/
def definedModeOpcodes : List Nat :=
  (List.range 18).map (· + 1) ++ (List.range 12).map (· + 30) ++
  (List.range 13).map (· + 50) ++ (List.range 6).map (· + 70) ++
  (List.range 4).map (· + 90) ++ [128, 129]

/-- Opcode-argument pairs, each opcode followed by its uint32 argument. -/
def encModePairs (l : List (UInt8 × UInt32)) : Bytes :=
  (l.map (fun (op, a) => op :: encU32 a)).flatten

/-- A sender's mode stream ending in TTY_OP_END: "The stream is terminated by
opcode TTY_OP_END (0x00)". -/
def encModes (l : List (UInt8 × UInt32)) : Bytes := encModePairs l ++ [0]

/-- RFC 4254 §8 sender rule: pairs with opcodes 1-159, then either
TTY_OP_END and nothing after it, or one opcode 160-255 followed by any bytes:
"Opcodes 160 to 255 are not yet defined, and cause parsing to stop (they
should only be used after any other data)". -/
def ModesSendValid (m : Bytes) : Prop :=
  ∃ l : List (UInt8 × UInt32), (∀ p ∈ l, 1 ≤ p.1 ∧ p.1 ≤ 159) ∧
    (m = encModes l ∨ ∃ op rest, 160 ≤ op ∧ m = encModePairs l ++ op :: rest)

/-- Every string field of a message fits a uint32 length. Implied by the
packet-length limit, stated for completeness. -/
def AuthMethod.SendValid : AuthMethod → Prop
  | .methodNone => True
  | .publickeyQuery a _ => validAlgName a
  | .publickeySigned a _ _ => validAlgName a
  -- RFC 4252 §8: passwords are ISO-10646 UTF-8
  | .password p => validUtf8 p
  | .passwordChange o n => validUtf8 o ∧ validUtf8 n
  -- RFC 4252 §9: host name "expressed as the FQDN in US-ASCII", user name UTF-8
  | .hostbased a _ h u _ => validAlgName a ∧ validHostFqdn h ∧ validUtf8 u
  -- RFC 4252 §4: method names follow RFC 4251 §6
  | .other name _ => validAlgName name ∧ name ∉ authMethodKnown

/-- RFC 4254 §7.2: a numeric IPv4 originator address consists of four
decimal octets. Decimal leading zeros are not prohibited by SSH. -/
def numericIpv4 (a : Bytes) : Bool :=
  let parts := splitOnByte 46 a
  parts.length = 4 && parts.all (fun p =>
    1 ≤ p.length && p.length ≤ 3 && p.all isDigit &&
    p.foldl (fun n b => 10 * n + (b.toNat - 48)) 0 ≤ 255)

/-- RFC 4254 §7.2 numeric addresses, using the IPv6 representations of
RFC 4291 §2.2, including a final dotted IPv4 address and one double colon. -/
def numericIpv6 (a : Bytes) : Bool :=
  let parts := splitOnByte 58 a
  let leading := a.head? = some 58
  let trailing := a.getLast? = some 58
  let inner := if leading then parts.drop 1 else parts
  let inner := if trailing then inner.dropLast else inner
  let validPart := fun (i : Nat) (p : Bytes) =>
    p.isEmpty || (p.length ≤ 4 && p.all isHexDigit) ||
      (i + 1 = inner.length && numericIpv4 p)
  let units := (inner.map (fun p =>
    if p.isEmpty then 0 else if numericIpv4 p then 2 else 1)).sum
  a.contains 58 &&
  (!leading || a.take 2 = [58, 58]) &&
  (!trailing || (a.reverse.take 2) = [58, 58]) &&
  ((List.range inner.length).all (fun i => validPart i (inner.getD i []))) &&
  (if inner.any List.isEmpty then
    (inner.filter List.isEmpty).length = 1 && units < 8
   else units = 8)

/-- RFC 4254 §7.1-§7.2: an IP address or domain name, rather than opaque
binary data. Host name resolution itself belongs to the network layer. -/
def networkHost (a : Bytes) : Bool := numericIpv4 a || numericIpv6 a || validHostFqdn a

/-- RFC 4254 §7.2 numeric address boundaries and RFC 4291 §2.2 examples. -/
example : numericIpv4 (nm "192.168.7.38") = true ∧
    numericIpv4 (nm "256.0.0.1") = false ∧
    numericIpv6 (nm "::") = true ∧ numericIpv6 (nm "2001:db8::1") = true ∧
    numericIpv6 (nm "::ffff:192.0.2.1") = true ∧
    numericIpv6 (nm "1::2::3") = false ∧ numericIpv6 (nm ":1:2:3:4:5:6:7:8") = false := by decide

/-- RFC 4254 §7.1: forwarding binds TCP ports, with zero requesting
allocation. The empty address selects all supported protocol families. -/
def GlobalReq.SendValid : GlobalReq → Prop
  | .tcpipForward a p | .cancelTcpipForward a p =>
    (a = [] ∨ networkHost a = true) ∧ p.toNat ≤ 65535
  | .other name _ => validAlgName name ∧ name ∉ globalReqKnown

def ChanType.SendValid : ChanType → Prop
  | .other name _ => validAlgName name ∧ name ∉ chanTypeKnown
  -- RFC 4254 §7.2: originator addresses are numeric and TCP ports are 16 bits.
  | .forwardedTcpip a p oa op =>
    networkHost a = true ∧ p.toNat ≤ 65535 ∧
      (numericIpv4 oa = true ∨ numericIpv6 oa = true) ∧ op.toNat ≤ 65535
  | .directTcpip a p oa op =>
    networkHost a = true ∧ p.toNat ≤ 65535 ∧
      (numericIpv4 oa = true ∨ numericIpv6 oa = true) ∧ op.toNat ≤ 65535
  | _ => True

/-- RFC 4254 §6: rules on channel request contents. -/
def ChanReq.SendValid (wantReply : Bool) : ChanReq → Prop
  | .ptyReq _ _ _ _ _ m => ModesSendValid m
  -- §6.3.1 "The 'x11 authentication cookie' MUST be hexadecimal encoded."
  | .x11Req _ _ ck _ => ck.all isHexDigit = true ∧ ck.length % 2 = 0
  | .subsystem s => validAlgName s
  -- §6.7-§6.10: these formats carry the literal boolean FALSE
  | .windowChange .. => wantReply = false
  | .xonXoff _ => wantReply = false
  | .signal s => wantReply = false ∧ validSignalName s
  | .exitStatus _ => wantReply = false
  | .exitSignal s _ m l => wantReply = false ∧ validSignalName s ∧ validUtf8 m ∧ validLangTag l
  | .other name _ => validAlgName name
  | _ => True

/-- RFC 4253 §7.1 KEXINIT sender rules: a 16-byte cookie; each of the eight
algorithm name-lists contains at least one algorithm name and every name is a
valid algorithm name (RFC 4251 §6); the language lists hold RFC 3066 tags; the
reserved field is 0. The cookie's random-source provenance is required by
`RandomnessOk`, separately from these byte-content checks. -/
def KexInit.SendValid (k : KexInit) : Prop :=
  k.cookie.length = 16 ∧
  (∀ l ∈ [k.kexAlgs, k.hostKeyAlgs, k.encC2S, k.encS2C, k.macC2S, k.macS2C,
          k.compC2S, k.compS2C], l ≠ [] ∧ ∀ n ∈ l, validAlgName n = true) ∧
  (∀ l ∈ [k.langC2S, k.langS2C], ∀ n ∈ l, validLangTag n = true ∧ n ≠ []) ∧
  k.reserved = 0

/-- Every MUST the RFCs place on the content of a message a sender emits. -/
def Msg.SendValid : Msg → Prop
  | .disconnect r d l => disconnectReasonSendable r ∧ validUtf8 d ∧ validLangTag l
  | .ignore _ => True
  | .unimplemented _ => True
  | .debug _ m l => validUtf8 m ∧ validLangTag l
  | .serviceRequest s => validAlgName s
  | .serviceAccept s => validAlgName s
  | .kexinit k => k.SendValid
  | .newkeys => True
  | .kexdhInit _ => True      -- the DH rules are per exchange, in `DhExchangeOk`
  | .kexdhReply _ _ _ => True  -- the DH rules are per exchange, in `DhExchangeOk`
  -- RFC 4252 §5: user name UTF-8, service and method names US-ASCII
  | .userauthRequest u s m => validUtf8 u ∧ validAlgName s ∧ m.SendValid
  -- RFC 4252 §4, §5.2: "none" MUST NOT be listed as supported
  | .userauthFailure l _ => (∀ n ∈ l, validAlgName n = true) ∧ nm "none" ∉ l
  | .userauthSuccess => True
  | .userauthBanner m l => validUtf8 m ∧ validLangTag l
  | .userauthPkOk _ _ => True
  | .userauthPasswdChangereq p l => validUtf8 p ∧ validLangTag l
  | .globalRequest _ r => r.SendValid
  | .requestSuccess _ => True
  | .requestFailure => True
  | .channelOpen _ _ _ t => t.SendValid
  | .channelOpenConfirmation .. => True
  | .channelOpenFailure _ c d l => openFailureReasonSendable c ∧ validUtf8 d ∧ validLangTag l
  | .channelWindowAdjust .. => True
  | .channelData .. => True
  | .channelExtendedData _ c _ => extendedDataCodeSendable c
  | .channelEof _ => True
  | .channelClose _ => True
  | .channelRequest _ w q => q.SendValid w
  | .channelSuccess _ => True
  | .channelFailure _ => True
  -- An extension message (RFC 4251 §7: numbers 1-255; 30-49 and 60-79 "can be
  -- reused" by methods; 192-255 local extensions). Its content is the
  -- extension's. It must not carry a number whose meaning this spec fixes in
  -- every context; `MaySendIn` adds the context-dependent numbers.
  | .unrecognized n _ => n ≠ 0 ∧ n.toNat ∉ fixedNumbers

/-- A side may send `m`: its role allows it and its content follows the rules. -/
def MaySend (side : Side) (m : Msg) : Prop :=
  (senderOf m = none ∨ senderOf m = some side) ∧ m.SendValid

/-- In context `ctx`, what the receiver decodes is what was sent: each message
has one meaning (RFC 4251 §7, RFC 4253 §12, RFC 4252 §6: 30-49 and 60-79 mean
what the method in progress defines). -/
def MaySendIn (ctx : Ctx) (side : Side) (m : Msg) : Prop :=
  MaySend side m ∧ decodeMsg ctx (encodeMsg m) = .ok m

/-! ## Receiving a payload

A receiver must accept every payload that decodes, except where the RFC
itself requires a rejection. Content rules in `Msg.SendValid` bind the
sender; the RFCs do not say whether a receiver rejects a message that breaks
one, so a receiver may accept it or treat it as a protocol error. Over a
trace, `HandlingOk` states exactly when a received message may be processed,
ignored or refused. -/

inductive RecvResult where
  | accept (m : Msg)
  | reject (e : DecodeError)
  | rejectContent (m : Msg)
  deriving DecidableEq, Repr

def RecvAllowed (ctx : Ctx) (payload : Bytes) : RecvResult → Prop
  | .accept m => decodeMsg ctx payload = .ok m
  | .reject e => decodeMsg ctx payload = .error e
  | .rejectContent m => decodeMsg ctx payload = .ok m ∧ ¬ m.SendValid

/-! ## A party's local trace

Rules that relate what a party receives to what it does are stated over its
local trace: the messages it sent and received, in its own order. A `recv`
event is the point where the party processes the message (messages are
processed in the order received); it records the packet's sequence number
(RFC 4253 §6.4) and how the party handled it. -/

/-- Why a party treated a received message as an error. Each reason is
allowed only where `RefusalJustified` says. -/
inductive Refusal where
  /-- RFC 4253 §7.1: the peer sent, inside its key exchange window, a message
  that the window does not allow. -/
  | kexWindow
  /-- RFC 4252 §6: the server received number 80 or higher before
  authentication is complete. -/
  | beforeAuth
  /-- The content breaks a sender rule (`RecvAllowed.rejectContent`). -/
  | content
  /-- RFC 4253 §8: a DH value outside [1, p-1]. -/
  | dhValue
  /-- RFC 4253 §8 step 3: the client does not accept K_S or the signature on
  H, so the key exchange fails. -/
  | kexFailed
  /-- The peer could not have sent this message here under the rules of this
  spec (`PeerConsistent`): wrong role, no matching request, no such
  channel, beyond the window. -/
  | outOfState
  deriving DecidableEq, Repr

inductive Handling where
  /-- Acted on, or passed to the layer above. -/
  | processed
  /-- Dropped without effect. -/
  | ignored
  /-- Treated as an error. -/
  | refused (r : Refusal)
  deriving DecidableEq, Repr

inductive Ev where
  | send (m : Msg)
  | recv (seq : Nat) (m : Msg) (h : Handling)
  /-- The underlying connection is closed without another SSH packet. -/
  | closed
  deriving DecidableEq, Repr

abbrev Trace := List Ev

def sentMsgs (t : Trace) : List Msg :=
  t.filterMap (fun e => match e with | .send m => some m | _ => none)

def recvMsgs (t : Trace) : List Msg :=
  t.filterMap (fun e => match e with | .recv _ m _ => some m | _ => none)

def recvSeqMsgs (t : Trace) : List (Nat × Msg) :=
  t.filterMap (fun e => match e with | .recv s m _ => some (s, m) | _ => none)

/-- The received messages the party processed (not ignored, not refused). -/
def processedMsgs (t : Trace) : List Msg :=
  t.filterMap (fun e => match e with | .recv _ m .processed => some m | _ => none)

def isRecvEv : Ev → Bool
  | .recv .. => true
  | _ => false

def isDisconnectMsg : Msg → Bool
  | .disconnect .. => true
  | _ => false

def isDisconnectSendAt (t : Trace) (j : Nat) : Bool :=
  match t[j]? with
  | some (Ev.send m) => isDisconnectMsg m
  | _ => false

/-- RFC 4253 §10-§11: closure may use DISCONNECT or close the transport. -/
def isClosingAt (t : Trace) (j : Nat) : Bool :=
  isDisconnectSendAt t j || t[j]? == some Ev.closed

/-- RFC 4253 §11.1: neither a DISCONNECT nor transport closure has occurred. -/
def NoDisconnect (t : Trace) : Prop :=
  ∀ e ∈ t, match e with
    | .send m => isDisconnectMsg m = false
    | .recv _ m _ => isDisconnectMsg m = false
    | .closed => False

/-- A party: the local traces it can produce (`traces`), and the traces at
which it may stop with nothing more to send and wait for input (`blocks`).
The second is part of the description because a party that may send
optional messages (IGNORE "at any time", RFC 4253 §11.2) can always produce
a send, so where it actually waits cannot be read off `traces`. -/
structure Party where
  traces : Trace → Prop
  blocks : Trace → Prop

/-- RFC 4253 §10-§11: a party blocks only where it can still receive;
at every open trace it can block, send, or close the underlying transport. -/
def Party.Wf (T : Party) : Prop :=
  (∀ t, T.blocks t → T.traces t ∧ ∃ s m h, T.traces (t ++ [.recv s m h])) ∧
  (∀ t, T.traces t → NoDisconnect t →
    T.blocks t ∨ (∃ m, T.traces (t ++ [.send m])) ∨ T.traces (t ++ [.closed]))

/-- The party waits for input on an open connection. -/
def Idle (T : Party) (t : Trace) : Prop := T.blocks t ∧ NoDisconnect t

/-- The first `n` events of an infinite run. -/
def runPrefix (r : Nat → Ev) (n : Nat) : Trace := (List.range n).map r

/-- An infinite run of the party: every prefix is one of its traces. -/
def Run (T : Party) (r : Nat → Ev) : Prop := ∀ n, T.traces (runPrefix r n)

/-- A reply rule: event `i` of trace `t` creates an obligation (`owed t i`),
and in `t` it has been discharged (`met t i`). -/
structure Obligation where
  owed : Trace → Nat → Prop
  met : Trace → Nat → Prop

/-- "MUST respond" / "will respond": every obligation is discharged before
the party waits for input, and in every infinite run it is discharged at
some later point, unless the connection has been closed (a DISCONNECT). So
a party that keeps sending IGNORE, or keeps receiving, never escapes it. -/
def Obliged (T : Party) (o : Obligation) : Prop :=
  (∀ t, Idle T t → ∀ i, o.owed t i → o.met t i) ∧
  (∀ r, Run T r → ∀ n i, o.owed (runPrefix r n) i →
    ∃ k, n ≤ k ∧ (o.met (runPrefix r k) i ∨ ¬ NoDisconnect (runPrefix r k)))

/-- Number the elements of a list from 0. -/
def indexedFrom {α : Type} : Nat → List α → List (Nat × α)
  | _, [] => []
  | i, x :: xs => (i, x) :: indexedFrom (i + 1) xs

def indexed {α : Type} (l : List α) : List (Nat × α) := indexedFrom 0 l

/-! ## Primitives defined outside the SSH RFCs

These are parameters (see the header). Everything the SSH RFCs say about how
they are used is stated where they are used. -/

/-- The block algorithms of the CBC ciphers named in RFC 4253 §6.3. -/
inductive BlockAlg where
  | des | blowfish | twofish | aes | serpent | idea | cast128
  deriving DecidableEq, Repr

/-- Block length in bytes. RFC 4253 §6.3 states 8 for 3DES ("a block cipher
with 8-byte blocks") and Blowfish, and 16 for Twofish. The others come from
their own definitions: AES 16 (FIPS 197 §3.1, "128 bits"), Serpent 16
(128-bit blocks), IDEA 8 (64-bit blocks) and CAST-128 8 (RFC 2144 §2,
"64-bit plaintext"). -/
def BlockAlg.blockLen : BlockAlg → Nat
  | .des => 8
  | .blowfish => 8
  | .twofish => 16
  | .aes => 16
  | .serpent => 16
  | .idea => 8
  | .cast128 => 8

structure Prims where
  /-- The actual random source's independent sixteen-byte cookie draws,
  indexed by connection and exchange (§7.1). Randomness is a contract of
  this external generator, like correctness of SHA-1 below, not a property
  that can be established by inspecting one generated value. -/
  randomCookie : (connection exchange : Nat) → Bytes
  /-- Independent random draws in [0, bound), for positive bound (§8).
  The indices identify actual draws from the external random source. -/
  randomBelow : (connection exchange draw bound : Nat) → Nat
  /-- The forward block function `E_key(block)` of a block algorithm. For
  `des` it is single DES (FIPS 46-3); 3des-cbc composes it (`des3Enc`). -/
  blockEnc : BlockAlg → (key block : Bytes) → Bytes
  /-- The inverse block function `D_key(block)`. -/
  blockDec : BlockAlg → (key block : Bytes) → Bytes
  /-- The first `n` bytes of the ARCFOUR key stream for `key`. -/
  arcfourStream : (key : Bytes) → (n : Nat) → Bytes
  /-- SHA-1 (FIPS 180-2), 20-byte output. -/
  sha1 : Bytes → Bytes
  /-- MD5 (RFC 1321), 16-byte output. -/
  md5 : Bytes → Bytes
  /-- `zlibOk prevIn prevOut input out`: `out` is a valid continuation of a
  zlib stream (RFC 1950/1951) whose earlier packets carried `prevOut` as the
  compression of `prevIn`, decompressing to exactly `input`, and ending with
  the partial flush of RFC 4253 §6.2 ("the current compressed block is ended
  and all data will be output. If the current block is not a stored block,
  one or more empty blocks are added after the current block to ensure that
  there are at least 8 bits, counting from the start of the end-of-block code
  of the current block to the end of the packet payload"). DEFLATE allows
  many encodings of the same data, so this is a relation. -/
  zlibOk : (prevIn prevOut : List Bytes) → (input out : Bytes) → Prop
  /-- DSS verification with SHA-1 (FIPS 186-2): key p q g y, signature r s,
  signed data. -/
  dssVerify : (p q g y : Int) → (r s : Nat) → (data : Bytes) → Bool
  /-- RSASSA-PKCS1-v1_5 verification with SHA-1 (RFC 3447): key e n,
  signature s, signed data. -/
  rsaVerify : (e n : Int) → (s : Nat) → (data : Bytes) → Bool
  /-- OpenPGP verification (RFC 2440) for "pgp-sign-rsa" / "pgp-sign-dss":
  algorithm name, key blob, signature blob, signed data. -/
  pgpVerify : (alg keyBlob sigBlob data : Bytes) → Bool
  /-- Signature verification for a public key algorithm defined outside RFC
  4253 §6.6 (its own spec defines the key and signature formats and the
  mathematics): algorithm name, key blob, signature, signed data. Used only
  for "publickey" and "hostbased" authentication (RFC 4252 §7: "Any public
  key algorithm may be offered for use in authentication"). -/
  otherSigVerify : (alg key sig data : Bytes) → Bool

/-! ## RFC 4253 §6.6 host key and signature blobs -/

/-- "ssh-dss" public key: string "ssh-dss", mpint p, q, g, y. -/
def encDssKey (p q g y : Int) : Bytes :=
  encStr (nm "ssh-dss") ++ encMpint p ++ encMpint q ++ encMpint g ++ encMpint y

/-- "ssh-rsa" public key: string "ssh-rsa", mpint e, mpint n. -/
def encRsaKey (e n : Int) : Bytes := encStr (nm "ssh-rsa") ++ encMpint e ++ encMpint n

inductive HostKey where
  | dss (p q g y : Int)
  | rsa (e n : Int)
  deriving DecidableEq, Repr

def decodeHostKey (blob : Bytes) : Except DecodeError (Option HostKey) :=
  (do
    let id ← pStr
    if id = nm "ssh-dss" then do
      let p ← pMpint; let q ← pMpint; let g ← pMpint; let y ← pMpint; pEnd
      pure (some (HostKey.dss p q g y))
    else if id = nm "ssh-rsa" then do
      let e ← pMpint; let n ← pMpint; pEnd
      pure (some (HostKey.rsa e n))
    else pure none : Parser (Option HostKey)).run' blob

/-- RFC 4253 §6.6 defines the complete DSS and RSA public-key blobs and
the format identifier of the OpenPGP blobs. A publickey probe still carries
a public key in its advertised algorithm's format, even without a signature
(RFC 4252 §7). Extension key formats belong to their defining specifications. -/
def PublicKeyBlobOk (alg blob : Bytes) : Prop :=
  if alg = nm "ssh-dss" then
    ∃ p q g y, decodeHostKey blob = .ok (some (.dss p q g y))
  else if alg = nm "ssh-rsa" then
    ∃ e n, decodeHostKey blob = .ok (some (.rsa e n))
  else if alg = nm "pgp-sign-rsa" ∨ alg = nm "pgp-sign-dss" then
    ∃ data, blob = encStr alg ++ data
  else True

/-- RFC 4252 §7, §9 and RFC 4253 §6.6: keys in sent authentication
requests and echoed probes have the format of the named algorithm. -/
def AuthKeyBlobsSendOk (t : Trace) : Prop :=
  ∀ m ∈ sentMsgs t, match m with
    | .userauthRequest _ _ (.publickeyQuery alg key) |
      .userauthRequest _ _ (.publickeySigned alg key _) |
      .userauthRequest _ _ (.hostbased alg key _ _ _) |
      .userauthPkOk alg key => PublicKeyBlobOk alg key
    | _ => True

/-- A signature: string format identifier, string blob. "ssh-dss": the blob is
r then s, each a 160-bit unsigned integer "without lengths or padding", so
exactly 40 bytes. "ssh-rsa": the blob is s, unsigned, without lengths or
padding. -/
structure Signature where
  format : Bytes
  blob : Bytes
  deriving DecidableEq, Repr

def encSignature (s : Signature) : Bytes := encStr s.format ++ encStr s.blob

def decodeSignature (b : Bytes) : Except DecodeError Signature :=
  (do let f ← pStr; let s ← pStr; pEnd; pure (Signature.mk f s) : Parser Signature).run' b

/-- "Public key/certificate formats that do not explicitly specify a signature
format identifier MUST use the public key/certificate format identifier as
the signature identifier." -/
def signatureFormatMatches (keyFormat : Bytes) (s : Signature) : Prop := s.format = keyFormat

/-- §6.6: `sig` is a signature on `data` by the key `kS` of host key
algorithm `alg`, in the format that algorithm defines.
* "ssh-dss": K_S is the "ssh-dss" key encoding (string "ssh-dss", mpint p, q,
  g, y); the signature is string "ssh-dss", string dss_signature_blob with r
  then s as 160-bit unsigned integers (40 bytes); DSS with SHA-1.
* "ssh-rsa": K_S is string "ssh-rsa", mpint e, mpint n; the signature is
  string "ssh-rsa", string rsa_signature_blob holding s unsigned in network
  byte order; RSASSA-PKCS1-v1_5 with SHA-1.
* "pgp-sign-rsa" / "pgp-sign-dss": "Certificates and public keys are encoded
  as: string certificate or public key format identifier, byte[n]
  key/certificate data", signatures as "string signature format identifier,
  byte[n] signature blob"; the identifier is the key format identifier
  ("MUST use the public key/certificate format identifier as the signature
  identifier"); the contents are OpenPGP.
Other host key algorithms are outside the assigned RFCs. -/
def SignatureVerifies (P : Prims) (alg kS sig data : Bytes) : Prop :=
  if alg = nm "ssh-dss" then
    ∃ p q g y s, decodeHostKey kS = .ok (some (HostKey.dss p q g y)) ∧
      decodeSignature sig = .ok s ∧ signatureFormatMatches alg s ∧ s.blob.length = 40 ∧
      P.dssVerify p q g y (beVal (s.blob.take 20)) (beVal (s.blob.drop 20)) data = true
  else if alg = nm "ssh-rsa" then
    ∃ e n s, decodeHostKey kS = .ok (some (HostKey.rsa e n)) ∧
      decodeSignature sig = .ok s ∧ signatureFormatMatches alg s ∧
      P.rsaVerify e n (beVal s.blob) data = true
  else if alg = nm "pgp-sign-rsa" ∨ alg = nm "pgp-sign-dss" then
    ∃ keyData sigData, kS = encStr alg ++ keyData ∧ sig = encStr alg ++ sigData ∧
      P.pgpVerify alg kS sigData data = true
  else False

/-- The public key algorithms whose key and signature formats RFC 4253 §6.6
defines. -/
def rfc4253KeyAlgs : List Bytes := [nm "ssh-dss", nm "ssh-rsa", nm "pgp-sign-rsa", nm "pgp-sign-dss"]

/-- A signature in authentication (RFC 4252 §7 "a signature by the
corresponding private key", §9 "a valid signature on the appropriate value by
the given host key"): for the algorithms of RFC 4253 §6.6 it is exactly
`SignatureVerifies`; for any other algorithm, its own spec's verification
(`Prims.otherSigVerify`). -/
def AuthSigVerifies (P : Prims) (alg key sig data : Bytes) : Prop :=
  if alg ∈ rfc4253KeyAlgs then SignatureVerifies P alg key sig data
  else P.otherSigVerify alg key sig data = true

/-! ## RFC 4253 §4.2, §5.1 version exchange -/

/-- An identification line `SSH-protoversion-softwareversion SP comments`. -/
structure Ident where
  proto : Bytes
  software : Bytes
  comments : Option Bytes
  deriving DecidableEq, Repr

/-- The line without CR LF (the part that goes into the exchange hash). -/
def identBody (i : Ident) : Bytes :=
  nm "SSH-" ++ i.proto ++ [45] ++ i.software ++
  (match i.comments with
   | none => []
   | some c => 32 :: c)

def identLine (i : Ident) : Bytes := identBody i ++ [13, 10]

/-- "Both the 'protoversion' and 'softwareversion' strings MUST consist of
printable US-ASCII characters, with the exception of whitespace characters
and the minus sign (-)." -/
def versionChar (b : UInt8) : Bool := isVisible b && b != 45

/-- RFC 4253 §4.2 sender rules: protoversion "2.0"; version strings of version
characters; the null character MUST NOT be sent; at most 255 characters
including CR LF. A LF ends the line. An interior CR in comments is data;
the RFC specifies the ending CR LF but does not prohibit interior CR. -/
def Ident.SendValid (i : Ident) : Prop :=
  i.proto = nm "2.0" ∧ i.software.all versionChar ∧
  (∀ c, i.comments = some c → ¬ c.contains 0 ∧ ¬ c.contains 10) ∧
  (identLine i).length ≤ 255

/-- Why an identification exchange fails. -/
inductive IdentError where
  /-- No line terminator yet: more input is needed. -/
  | incomplete
  /-- The identification line is longer than 255 characters with CR LF. -/
  | tooLong
  /-- The line ends in LF without CR and the receiver requires CR LF. -/
  | missingCR
  /-- The client's first line does not begin with "SSH-" (only the server may
  send other lines first). -/
  | notIdent
  /-- No "-" after the protoversion. -/
  | malformed
  /-- protoversion or softwareversion holds a character outside
  `versionChar`. -/
  | badChar
  /-- The line holds a null character. -/
  | nullChar
  /-- The protoversion is not one this side accepts. -/
  | versionNotSupported (proto : Bytes)
  deriving DecidableEq, Repr

/-- RFC 4253 §4.2, §5: whether a receiver requires CR before LF. The RFC
allows both: the line MUST end in CR LF, and implementers "may want to
process the identification string without expecting the presence of the
carriage return character". -/
inductive IdentMode where
  | strict
  | lenient
  deriving DecidableEq, Repr

/-- The first line: its content up to the first LF, and the rest. -/
def splitLine : Bytes → Option (Bytes × Bytes)
  | [] => none
  | b :: r =>
    if b = 10 then some ([], r)
    else match splitLine r with
      | none => none
      | some (l, rest) => some (b :: l, rest)

/-- Strip the CR before LF. -/
def stripCR (mode : IdentMode) (l : Bytes) : Except IdentError Bytes :=
  match l.getLast? with
  | some 13 => .ok l.dropLast
  | _ => if mode = .lenient then .ok l else .error .missingCR

def startsWithSSH (l : Bytes) : Bool := l.take 4 == nm "SSH-"

/-- Parse an identification line body (no CR LF). `accepted` is the set of
protoversions this side accepts. -/
def parseIdentBody (accepted : List Bytes) (l : Bytes) : Except IdentError Ident :=
  if l.contains 0 then .error .nullChar
  else
    let r := l.drop 4
    match splitOnByte 45 r with
    | [] => .error .malformed
    | [_] => .error .malformed
    | proto :: _ =>
      let afterProto := r.drop (proto.length + 1)
      let software := afterProto.takeWhile (· != 32)
      let tail := afterProto.drop software.length
      let comments := match tail with
        | [] => none
        | _ :: c => some c
      if !(proto.all versionChar && software.all versionChar) then .error .badChar
      else if !(accepted.contains proto) then .error (.versionNotSupported proto)
      else .ok ⟨proto, software, comments⟩

/-- Protoversions a client accepts: "2.0", and "1.99" which "Clients using
protocol 2.0 MUST be able to identify ... as identical to '2.0'" (§5.1). -/
def clientAccepts : List Bytes := [nm "2.0", nm "1.99"]

/-- Protoversions a server accepts (compatibility mode is out of scope). -/
def serverAccepts : List Bytes := [nm "2.0"]

/-- One identification line from the front of the stream: body and the rest
of the stream. "The maximum length of the string is 255 characters, including
the Carriage Return and Line Feed": a line is too long once 255 bytes have
arrived without its LF, or when its LF is past byte 255. -/
def takeIdentLine (mode : IdentMode) (s : Bytes) : Except IdentError (Bytes × Bytes) :=
  match splitLine s with
  | none => if 255 ≤ s.length then .error .tooLong else .error .incomplete
  | some (l, rest) =>
    if l.length + 1 > 255 then .error .tooLong
    else match stripCR mode l with
      | .ok body => .ok (body, rest)
      | .error e => .error e

/-- What a server receives from a client: the identification line first
(only the server may send other lines), then binary packets. -/
def recvClientIdent (mode : IdentMode) (s : Bytes) : Except IdentError (Ident × Bytes) :=
  match takeIdentLine mode s with
  | .error e => .error e
  | .ok (body, rest) =>
    if !startsWithSSH body then .error .notIdent
    else match parseIdentBody serverAccepts body with
      | .ok i => .ok (i, rest)
      | .error e => .error e

/-- What a client receives from a server: zero or more lines that do not
begin with "SSH-" ("Clients MUST be able to process such lines"; they end at
LF since CR LF is only a SHOULD for them, and no length limit is set for
them), then the identification line, then binary packets. Returns the other
lines (without their CR LF or LF), the identification and the rest. -/
def recvServerIdentAux (mode : IdentMode) : Nat → Bytes → Except IdentError (List Bytes × Ident × Bytes)
  | 0, _ => .error .incomplete
  | fuel + 1, s =>
    if startsWithSSH s then
      match takeIdentLine mode s with
      | .error e => .error e
      | .ok (body, rest') =>
        match parseIdentBody clientAccepts body with
        | .ok i => .ok ([], i, rest')
        | .error e => .error e
    else
      match splitLine s with
      | none => .error .incomplete
      | some (l, rest) =>
        match recvServerIdentAux mode fuel rest with
        | .ok (ls, i, r) => .ok ((if l.getLast? = some 13 then l.dropLast else l) :: ls, i, r)
        | .error e => .error e

def recvServerIdent (mode : IdentMode) (s : Bytes) : Except IdentError (List Bytes × Ident × Bytes) :=
  recvServerIdentAux mode (s.length + 1) s

/-- What a server sends: lines that "MUST NOT begin with 'SSH-'", each
ending in CR LF or LF (CR LF is a SHOULD; the flag says which), then its
identification line. A client sends only its identification line. Binary
packets follow (§4.2: "All packets following the identification string SHALL
use the binary packet protocol"). -/
def ServerGreetingSendValid (pre : List (Bytes × Bool)) (i : Ident) (wire : Bytes) : Prop :=
  (i.SendValid ∧ (∀ l ∈ pre, ¬ startsWithSSH l.1 ∧ ¬ l.1.contains 10) ∧
    wire = (pre.map (fun (l, crlf) => l ++ (if crlf then [13, 10] else [10]))).flatten ++ identLine i) ∨
  -- RFC 4253 §5.1: compatibility servers may announce 1.99, omit CR,
  -- and MUST NOT send any lines before their identification string.
  (i.proto = nm "1.99" ∧ i.software.all versionChar = true ∧
    (∀ c, i.comments = some c → ¬ c.contains 0 ∧ ¬ c.contains 10) ∧
    pre = [] ∧ (wire = identLine i ∨ wire = identBody i ++ [10]) ∧ wire.length ≤ 255)

def ClientGreetingSendValid (i : Ident) (wire : Bytes) : Prop :=
  i.SendValid ∧ wire = identLine i

/-- The bytes a party sends before its first binary packet: its greeting
for its role, with identification `i`. -/
def GreetingSendValid (side : Side) (i : Ident) (greeting : Bytes) : Prop :=
  match side with
  | .server => ∃ pre, ServerGreetingSendValid pre i greeting
  | .client => ClientGreetingSendValid i greeting

/-- §4.2 on the bytes a party has read (`recvBytes`, from the start of the
connection), with receive mode `mode`: when the peer's identification has
been read and is valid for this side (`recvClientIdent` at a server,
`recvServerIdent` at a client), `peer` is exactly that identification (the
V_C or V_S of the exchange hash, §8) and the binary packets are the bytes
after it (`recvWire`); otherwise (the line is incomplete, or is rejected for
any `IdentError`) the party reads no binary packet. -/
def PeerIdentOk (side : Side) (mode : IdentMode) (recvBytes : Bytes) (peer : Ident)
    (recvWire : Bytes) : Prop :=
  match side with
  | .server =>
    match recvClientIdent mode recvBytes with
    | .ok (i, rest) => peer = i ∧ recvWire = rest
    | .error _ => recvWire = []
  | .client =>
    match recvServerIdent mode recvBytes with
    | .ok (_, i, rest) => peer = i ∧ recvWire = rest
    | .error _ => recvWire = []

/-- RFC 4253 §4.2 example, checked. -/
example :
    (match recvClientIdent .strict
      [83, 83, 72, 45, 50, 46, 48, 45, 98, 105, 108, 108, 115, 83, 83, 72, 95, 51, 46, 54,
       46, 51, 113, 51, 13, 10] with
     | .ok (i, rest) =>
       decide (i = ⟨[50, 46, 48], [98, 105, 108, 108, 115, 83, 83, 72, 95, 51, 46, 54, 46,
         51, 113, 51], none⟩ ∧ rest = [])
     | .error _ => false) = true := by decide

/-- A bare LF ends the line only for a lenient receiver. -/
example : (match recvClientIdent .strict (nm "SSH-2.0-x\n") with
    | .error .missingCR => true | _ => false) = true := by decide
example : (match recvClientIdent .lenient (nm "SSH-2.0-x\n") with
    | .ok (i, _) => decide (i = ⟨nm "2.0", nm "x", none⟩) | _ => false) = true := by decide
example : (match recvClientIdent .strict (nm "SSH-1.5-x\r\n") with
    | .error (.versionNotSupported _) => true | _ => false) = true := by decide
/-- A client skips the server's other lines and accepts "1.99" (§5.1). -/
example : (match recvServerIdent .strict (nm "hi\r\nSSH-1.99-x\r\n") with
    | .ok (ls, i, rest) => decide (ls = [nm "hi"] ∧ i = ⟨nm "1.99", nm "x", none⟩ ∧ rest = [])
    | _ => false) = true := by decide
-- 255 bytes without LF are already too long.
set_option maxRecDepth 20000 in
example : (match recvClientIdent .lenient (nm "SSH-2.0-" ++ List.replicate 247 120) with
    | .error .tooLong => true | _ => false) = true := by decide

/-! ## RFC 4253 §6 binary packet protocol -/

/-- The packet framing in one direction under the current algorithms.
`blockSize` is the cipher block size (§6: "a multiple of the cipher block size
or 8, whichever is larger"); `mac seq unencrypted` is the MAC bytes for the
negotiated MAC algorithm, of length `macLen`. Before the first NEWKEYS: no
encryption, MAC "none" with length zero (§6.4). -/
structure Framing where
  blockSize : Nat
  macLen : Nat
  mac : Nat → Bytes → Bytes

def Framing.align (f : Framing) : Nat := max f.blockSize 8

/-- The initial framing: cipher "none", MAC "none" (§6, §6.4). -/
def Framing.initial : Framing := ⟨8, 0, fun _ _ => []⟩

/-- The unencrypted packet: packet_length, padding_length, payload, padding.
"packet_length: The length of the packet in bytes, not including 'mac' or the
'packet_length' field itself." -/
def unencryptedPacket (payload padding : Bytes) : Bytes :=
  beNat 4 (1 + payload.length + padding.length) ++ [UInt8.ofNat padding.length] ++ payload ++ padding

/-- §6.4: "The sequence_number is initialized to zero for the first packet,
and is incremented after every packet ... It is never reset ... It wraps
around to zero after every 2^32 packets." The i-th packet (from 0) of a
direction has sequence number i mod 2^32. -/
def seqNo (i : Nat) : Nat := i % 2 ^ 32

/-- §6.4: "mac = MAC(key, sequence_number || unencrypted_packet)", with the
sequence number as uint32. `Framing.mac` receives the number and the packet;
this is the MAC input, for MAC algorithms parametrised over the bytes. -/
def macInput (seq : Nat) (unenc : Bytes) : Bytes := beNat 4 seq ++ unenc

/-- A sender's packet. The RFC's choices are the padding length and the
padding bytes ("Arbitrary-length padding"; "SHOULD consist of random bytes").
Rules: at least four bytes of padding and at most 255; the concatenation of
packet_length, padding_length, payload and padding is a multiple of the
alignment ("MUST be enforced, even when using stream ciphers"); the packet is
at least 16 bytes or the block size; packet_length fits a uint32; the MAC is computed over the sequence number and
the unencrypted packet. `peerMax` is the size the peer is known to process:
35000, unless "the identification string indicates that the other party is
able to process" more (§6.1). The sending direction additionally requires
an uncompressed message number; framing alone can carry an empty payload. -/
def SendPacket (f : Framing) (peerMax seq : Nat) (payload : Bytes) (unenc mac : Bytes) : Prop :=
  ∃ padding : Bytes,
    4 ≤ padding.length ∧ padding.length ≤ 255 ∧
    (5 + payload.length + padding.length) % f.align = 0 ∧
    max 16 f.blockSize ≤ 5 + payload.length + padding.length ∧
    1 + payload.length + padding.length < 2 ^ 32 ∧
    unenc = unencryptedPacket payload padding ∧
    mac = f.mac seq unenc ∧ mac.length = f.macLen ∧
    unenc.length + mac.length ≤ peerMax

/-- The packets a receiver may accept, as a relation like `SendPacket`: a
payload, padding of at most 255 bytes (one length
byte), a packet_length that fits a uint32, a matching MAC, and a total size
within the receiver's limit. A packet over the receiver's own limit or whose MAC
does not match (§6.4, see the header) is never accepted. An empty payload is
a message-decoding error unless the whole packet must be discarded after a
wrong guess. Alignment is checked
because §6 says "This constraint MUST be enforced". The padding and minimum
size constraints bind senders; a receiver may additionally check them. That the receiver
accepts every packet a conforming sender produces is
`RecvDirectionComplete`. -/
def RecvPacketForm (f : Framing) (limit seq : Nat) (payload : Bytes) (unenc mac : Bytes) : Prop :=
  ∃ padding : Bytes,
    padding.length ≤ 255 ∧
    (5 + payload.length + padding.length) % f.align = 0 ∧
    1 + payload.length + padding.length < 2 ^ 32 ∧
    unenc = unencryptedPacket payload padding ∧
    mac = f.mac seq unenc ∧ mac.length = f.macLen ∧
    unenc.length + mac.length ≤ limit

/-- §6.3, §6.4 on the wire: the packet_length, padding_length, payload and
padding of all packets in one direction are encrypted as one stream ("The
encrypted data in all packets sent in one direction SHOULD be considered a
single data stream"); the MAC follows each packet unencrypted ("MUST be
transmitted without encryption as the last part of the packet"). Each key
epoch starts a fresh stream with its own key and IV (§7.3); `CipherAlg.cipher`
gives the cipher of each algorithm. -/
structure Cipher where
  encrypt : Bytes → Bytes
  decrypt : Bytes → Bytes

/-- The cipher "none". -/
def Cipher.none : Cipher := ⟨id, id⟩

/-- Interleave the encrypted stream, cut at the packet lengths, with the MACs. -/
def interleave : List Nat → List Bytes → Bytes → Bytes
  | n :: ns, m :: ms, c => c.take n ++ m ++ interleave ns ms (c.drop n)
  | _, _, _ => []

/-- The wire bytes of a direction's packets (unencrypted packets `pkts` with
their MACs `macs`) under one cipher. -/
def wireOf (c : Cipher) (pkts macs : List Bytes) : Bytes :=
  interleave (pkts.map List.length) macs (c.encrypt pkts.flatten)

/-- §7.3: "This message is sent with the old keys and algorithms. All messages
sent after this message MUST use the new keys and algorithms. When this
message is received, the new keys and algorithms MUST be used for receiving."
The i-th packet of a direction, whose uncompressed payloads are `payloads`,
belongs to key epoch `epochIdx payloads i`: the number of NEWKEYS payloads
(exactly `[21]`, §7.3) before it. Epoch 0 is the initial state; epoch n+1
uses the output of the (n+1)-th key exchange (`epochAt`). The same function
serves the sender and the receiver of the direction. -/
def epochIdx (payloads : List Bytes) (i : Nat) : Nat :=
  ((payloads.take i).filter (· == [21])).length

/-- A wrongly guessed packet is discarded before its message number is
interpreted (§7.1), so even a discarded byte 21 does not install keys. -/
def epochIdxExcept (ignored : List Nat) (payloads : List Bytes) (i : Nat) : Nat :=
  ((List.range (min i payloads.length)).filter
    (fun j => !ignored.contains j && payloads[j]? == some [21])).length

/-- Discarding a wrong guess whose byte happens to be NEWKEYS must not
install keys; the next genuine NEWKEYS does. -/
example : epochIdxExcept [0] [[21], [21]] 1 = 0 ∧
    epochIdxExcept [0] [[21], [21]] 2 = 1 := by decide


/-! ## RFC 4253 §7.1 algorithm negotiation -/

/-- Whether a key exchange method needs an encryption-capable or a
signature-capable host key, and what each host key algorithm can do. "It MUST
be possible to determine this from the public key algorithm name." -/
structure AlgCaps where
  kexNeedsEnc : Bytes → Bool
  kexNeedsSig : Bytes → Bool
  hostKeyEnc : Bytes → Bool
  hostKeySig : Bytes → Bool

/-- The capabilities of the names defined in RFC 4253 §6.5, §6.6: both DH
methods need a signature-capable host key; ssh-dss, ssh-rsa, pgp-sign-rsa
and pgp-sign-dss sign. -/
def rfcCaps : AlgCaps where
  kexNeedsEnc := fun _ => false
  kexNeedsSig := fun n => n = nm "diffie-hellman-group1-sha1" || n = nm "diffie-hellman-group14-sha1"
  hostKeyEnc := fun _ => false
  hostKeySig := fun n =>
    n = nm "ssh-dss" || n = nm "ssh-rsa" || n = nm "pgp-sign-rsa" || n = nm "pgp-sign-dss"

/-- "Iterate over client's kex algorithms, one at a time. Choose the first
algorithm that satisfies the following conditions: the server also supports
the algorithm, if the algorithm requires an encryption-capable host key,
there is an encryption-capable algorithm on the server's
server_host_key_algorithms that is also supported by the client, and [the
same for signature-capable]." -/
def kexCandidate (caps : AlgCaps) (c s : KexInit) (a : Bytes) : Bool :=
  s.kexAlgs.contains a &&
  (!caps.kexNeedsEnc a || s.hostKeyAlgs.any (fun h => caps.hostKeyEnc h && c.hostKeyAlgs.contains h)) &&
  (!caps.kexNeedsSig a || s.hostKeyAlgs.any (fun h => caps.hostKeySig h && c.hostKeyAlgs.contains h))

/-- "If both sides make the same guess, that algorithm MUST be used.
Otherwise" the iteration above. -/
def chooseKex (caps : AlgCaps) (c s : KexInit) : Option Bytes :=
  match c.kexAlgs.head?, s.kexAlgs.head? with
  | some a, some b => if a = b then some a else c.kexAlgs.find? (kexCandidate caps c s)
  | _, _ => c.kexAlgs.find? (kexCandidate caps c s)

/-- "The first algorithm on the client's name-list that satisfies the
requirements and is also supported by the server MUST be chosen." -/
def chooseHostKey (caps : AlgCaps) (kex : Bytes) (c s : KexInit) : Option Bytes :=
  c.hostKeyAlgs.find? (fun h =>
    s.hostKeyAlgs.contains h &&
    (!caps.kexNeedsEnc kex || caps.hostKeyEnc h) &&
    (!caps.kexNeedsSig kex || caps.hostKeySig h))

/-- Encryption, MAC and compression: "the first algorithm on the client's
name-list that is also on the server's name-list". -/
def chooseFirst (client server : List Bytes) : Option Bytes :=
  client.find? (server.contains ·)

/-- Which category had no common algorithm. -/
inductive NegotiationFailure where
  | kex | hostKey | encC2S | encS2C | macC2S | macS2C | compC2S | compS2C
  deriving DecidableEq, Repr

structure Negotiated where
  kex : Bytes
  hostKey : Bytes
  encC2S : Bytes
  encS2C : Bytes
  macC2S : Bytes
  macS2C : Bytes
  compC2S : Bytes
  compS2C : Bytes
  deriving DecidableEq, Repr

/-- The negotiated algorithms, from the client's KEXINIT `c` and the server's
`s`. Languages: "Both parties MAY ignore this name-list." On failure "both
sides MUST disconnect". -/
def negotiate (caps : AlgCaps) (c s : KexInit) : Except NegotiationFailure Negotiated := do
  let kex ← (chooseKex caps c s).elim (.error .kex) .ok
  let hk ← (chooseHostKey caps kex c s).elim (.error .hostKey) .ok
  let ec ← (chooseFirst c.encC2S s.encC2S).elim (.error .encC2S) .ok
  let es ← (chooseFirst c.encS2C s.encS2C).elim (.error .encS2C) .ok
  let mc ← (chooseFirst c.macC2S s.macC2S).elim (.error .macC2S) .ok
  let ms ← (chooseFirst c.macS2C s.macS2C).elim (.error .macS2C) .ok
  let cc ← (chooseFirst c.compC2S s.compC2S).elim (.error .compC2S) .ok
  let cs ← (chooseFirst c.compS2C s.compS2C).elim (.error .compS2C) .ok
  pure ⟨kex, hk, ec, es, mc, ms, cc, cs⟩

/-- "The guess is considered wrong if: the kex algorithm and/or the host key
algorithm is guessed wrong (server and client have different preferred
algorithm), or if any of the other algorithms cannot be agreed upon." -/
def guessWrong (caps : AlgCaps) (c s : KexInit) : Bool :=
  c.kexAlgs.head? != s.kexAlgs.head? || c.hostKeyAlgs.head? != s.hostKeyAlgs.head? ||
  (match negotiate caps c s with | .ok _ => false | .error _ => true)

/-! ## RFC 4253 §7.1, §9, §11: rules over a direction's messages -/

/-- "Once a party has sent a SSH_MSG_KEXINIT message for key exchange or
re-exchange, until it has sent a SSH_MSG_NEWKEYS message, it MUST NOT send any
messages other than: Transport layer generic messages (1 to 19) (but
SSH_MSG_SERVICE_REQUEST and SSH_MSG_SERVICE_ACCEPT MUST NOT be sent);
Algorithm negotiation messages (20 to 29) (but further SSH_MSG_KEXINIT
messages MUST NOT be sent); Specific key exchange method messages (30 to
49)." -/
def kexAllowed (n : Nat) : Bool :=
  (isTransportGeneric n && n != 5 && n != 6) || (isAlgNegotiation n && n != 20) ||
  isKexMethodSpecific n

/-- The messages a party sends, in order, respect the kex window. NEWKEYS
ends a key exchange (§7.3: "Key exchange ends by each side sending an
SSH_MSG_NEWKEYS message"), so it is sent only inside a window. -/
def kexWindowOk : Bool → List Msg → Bool
  | _, [] => true
  | false, m :: r =>
    if msgNum m = 20 then kexWindowOk true r else msgNum m != 21 && kexWindowOk false r
  | true, m :: r => if msgNum m = 21 then kexWindowOk false r else kexAllowed (msgNum m) && kexWindowOk true r

def KexWindowOk (sent : List Msg) : Prop := kexWindowOk false sent = true

/-- §4.2 "Key exchange will begin immediately after sending this identifier"
and §10 "After the key exchange, the client requests a service": before a
party's first NEWKEYS it sends only KEXINIT and the messages allowed during a
key exchange. -/
def beforeFirstKexOk : List Msg → Bool
  | [] => true
  | m :: r => if msgNum m = 21 then true else (msgNum m = 20 || kexAllowed (msgNum m)) && beforeFirstKexOk r

def BeforeFirstKexOk (sent : List Msg) : Prop := beforeFirstKexOk sent = true

/-- §11.1: "The sender MUST NOT send or receive any data after this message,
and the recipient MUST NOT accept any data after receiving this message." A
sent DISCONNECT is the last event of the sender's trace; after a received
DISCONNECT the recipient processes no further message. -/
def DisconnectRule (t : Trace) : Prop :=
  (∀ i, isClosingAt t i = true → i + 1 = t.length) ∧
  (∀ i s m h, t[i]? = some (Ev.recv s m h) → isDisconnectMsg m = true →
    ∀ j, i < j → j < t.length → ∀ s' m' h', t[j]? ≠ some (Ev.recv s' m' h'))

/-- The sequence numbers carried by the UNIMPLEMENTED messages sent (§11.4). -/
def unimplementedSent (sent : List Msg) : List UInt32 :=
  sent.filterMap (fun m => match m with | .unimplemented s => some s | _ => none)

/-- In receive order, the peer is inside its key exchange window: the last
KEXINIT received came after the last NEWKEYS received. -/
def recvKexState : Bool → List Ev → Bool
  | st, [] => st
  | st, .recv _ m _ :: r =>
    recvKexState (match m with | .kexinit _ => true | .newkeys => false | _ => st) r
  | st, _ :: r => recvKexState st r

def peerInKexWindow (t : Trace) (i : Nat) : Bool := recvKexState false (t.take i)

/-- §7.2: the session identifier is the exchange hash of the first key
exchange and "is not changed, even if keys are later re-exchanged". -/
def sessionId (hashes : List Bytes) : Option Bytes := hashes.head?

/-! ## RFC 4253 §8 Diffie-Hellman -/

/-- Oakley Group 2 (RFC 2409 §6.2), used by "diffie-hellman-group1-sha1". -/
def oakleyGroup2Prime : Nat :=
  0xFFFFFFFFFFFFFFFFC90FDAA22168C234C4C6628B80DC1CD129024E088A67CC74020BBEA63B139B22514A08798E3404DDEF9519B3CD3A431B302B0A6DF25F14374FE1356D6D51C245E485B576625E7EC6F44C42E9A637ED6B0BFF5CB6F406B7EDEE386BFB5A899FA5AE9F24117C4B1FE649286651ECE65381FFFFFFFFFFFFFFFF

/-- Oakley Group 14 (RFC 3526 §3), used by "diffie-hellman-group14-sha1". -/
def oakleyGroup14Prime : Nat :=
  0xFFFFFFFFFFFFFFFFC90FDAA22168C234C4C6628B80DC1CD129024E088A67CC74020BBEA63B139B22514A08798E3404DDEF9519B3CD3A431B302B0A6DF25F14374FE1356D6D51C245E485B576625E7EC6F44C42E9A637ED6B0BFF5CB6F406B7EDEE386BFB5A899FA5AE9F24117C4B1FE649286651ECE45B3DC2007CB8A163BF0598DA48361C55D39A69163FA8FD24CF5F83655D23DCA3AD961C62F356208552BB9ED529077096966D670C354E4ABC9804F1746C08CA18217C32905E462E36CE3BE39E772C180E86039B2783A2EC07A28FB5C55DF06F4C52C9DE2BCBF6955817183995497CEA956AE515D2261898FA051015728E5A8AACAA68FFFFFFFFFFFFFFFF

/-- A DH group: prime p, generator g, subgroup order q. Both groups have
generator 2 and p a safe prime, so q = (p-1)/2. -/
structure DhGroup where
  p : Nat
  g : Nat
  q : Nat

def group1 : DhGroup := ⟨oakleyGroup2Prime, 2, (oakleyGroup2Prime - 1) / 2⟩
def group14 : DhGroup := ⟨oakleyGroup14Prime, 2, (oakleyGroup14Prime - 1) / 2⟩

def dhGroupOf (kex : Bytes) : Option DhGroup :=
  if kex = nm "diffie-hellman-group1-sha1" then some group1
  else if kex = nm "diffie-hellman-group14-sha1" then some group14
  else none

/-- "Values of 'e' or 'f' that are not in the range [1, p-1] MUST NOT be sent
or accepted by either side. If this condition is violated, the key exchange
fails." -/
def dhValueOk (G : DhGroup) (v : Int) : Bool := 1 ≤ v && v ≤ (G.p : Int) - 1

/-- Step 1: "C generates a random number x (1 < x < q) and computes
e = g^x mod p." Step 2: "S generates a random number y (0 < y < q) and
computes f = g^y mod p ... K = e^y mod p". Step 3: "C then computes
K = f^x mod p". -/
def ClientDhOk (G : DhGroup) (x : Nat) (e : Int) : Prop :=
  1 < x ∧ x < G.q ∧ e = ((G.g ^ x % G.p : Nat) : Int) ∧ dhValueOk G e

def ServerDhOk (G : DhGroup) (y : Nat) (e f : Int) (K : Int) : Prop :=
  0 < y ∧ y < G.q ∧ dhValueOk G e ∧ f = ((G.g ^ y % G.p : Nat) : Int) ∧ dhValueOk G f ∧
  K = ((e.toNat ^ y % G.p : Nat) : Int)

def ClientSharedSecret (G : DhGroup) (x : Nat) (f : Int) : Int := ((f.toNat ^ x % G.p : Nat) : Int)

/-- The exchange hash input: "string V_C, the client's identification string
(CR and LF excluded); string V_S; string I_C, the payload of the client's
SSH_MSG_KEXINIT; string I_S; string K_S, the host key; mpint e; mpint f;
mpint K". -/
def exchangeHashInput (vC vS iC iS kS : Bytes) (e f K : Int) : Bytes :=
  encStr vC ++ encStr vS ++ encStr iC ++ encStr iS ++ encStr kS ++
  encMpint e ++ encMpint f ++ encMpint K

/-- H = HASH(...), HASH being SHA-1 for both methods (§8.1, §8.2). -/
def exchangeHash (hash : Bytes → Bytes) (vC vS : Ident) (iC iS kS : Bytes) (e f K : Int) : Bytes :=
  hash (exchangeHashInput (identBody vC) (identBody vS) iC iS kS e f K)

/-- Step 2 and the KEXDH_REPLY format: S "computes K = e^y mod p, H =
hash(V_C || V_S || I_C || I_S || K_S || e || f || K) ..., and signature s on
H with its private host key. S sends (K_S || f || s)". K_S is "S's public
host key", here `ownHostKey`, in the format of the negotiated host key
algorithm `hostKeyAlg`, and s is a §6.6 signature in that algorithm's format
which verifies under K_S ("The signature algorithm MUST be applied over H,
not the original data"). HASH is SHA-1 for both DH methods (§8.1, §8.2).
`iC` and `iS` are the KEXINIT payloads exactly as exchanged, message number
byte included ("I_C, the payload of the client's SSH_MSG_KEXINIT"). `e` is
the received value and `y` the server's secret exponent. -/
def ServerKexdhReplyOk (P : Prims) (G : DhGroup) (vC vS : Ident) (iC iS : Bytes)
    (hostKeyAlg ownHostKey : Bytes) (e : Int) (y : Nat) : Msg → Prop
  | .kexdhReply kS f sig =>
    kS = ownHostKey ∧
    ∃ K, ServerDhOk G y e f K ∧
      SignatureVerifies P hostKeyAlg kS sig (exchangeHash P.sha1 vC vS iC iS kS e f K)
  | _ => False

/-- Step 3: "C verifies that K_S really is the host key for S (e.g., using
certificates or a local database). C is also allowed to accept the key
without verification" (`hostKeyTrusted` is the client's choice, possibly
constant TRUE); "C then computes K = f^x mod p, H = hash(V_C || V_S || I_C ||
I_S || K_S || e || f || K), and verifies the signature s on H", where `x`
and `e` are the client's own values. The client takes the keys into use
(sends NEWKEYS) only if this holds; otherwise the key exchange fails. -/
def ClientAcceptsReply (P : Prims) (hostKeyTrusted : Bytes → Bool) (G : DhGroup)
    (vC vS : Ident) (iC iS hostKeyAlg : Bytes) (x : Nat) (e : Int)
    (kS : Bytes) (f : Int) (sig : Bytes) : Prop :=
  dhValueOk G f ∧ hostKeyTrusted kS = true ∧
  SignatureVerifies P hostKeyAlg kS sig
    (exchangeHash P.sha1 vC vS iC iS kS e f (ClientSharedSecret G x f))

/-! ## RFC 4253 §7.2 key derivation -/

/-- Kn+1 = HASH(K || H || K1 || ... || Kn), "K is encoded as mpint". -/
def extendKey (hash : Bytes → Bytes) (K : Int) (H : Bytes) (need : Nat) : Nat → Bytes → Bytes
  | 0, acc => acc
  | fuel + 1, acc =>
    if need ≤ acc.length then acc
    else extendKey hash K H need fuel (acc ++ hash (encMpint K ++ H ++ acc))

/-- K1 = HASH(K || H || X || session_id), "K is encoded as mpint and 'A' as
byte and session_id as raw data"; "Key data MUST be taken from the beginning
of the hash output." -/
def deriveKey (hash : Bytes → Bytes) (K : Int) (H : Bytes) (X : UInt8) (sid : Bytes) (need : Nat) : Bytes :=
  (extendKey hash K H need need (hash (encMpint K ++ H ++ [X] ++ sid))).take need

/-- The six keys: "A" IV c→s, "B" IV s→c, "C" key c→s, "D" key s→c, "E"
integrity c→s, "F" integrity s→c. -/
def ivC2S := (65 : UInt8)
def ivS2C := (66 : UInt8)
def encKeyC2S := (67 : UInt8)
def encKeyS2C := (68 : UInt8)
def macKeyC2S := (69 : UInt8)
def macKeyS2C := (70 : UInt8)

/-! ## RFC 4253 §6.2-§6.4, §7.2, §7.3: algorithms, keys and key epochs -/

/-- §6.3 ciphers. `cbc b keyLen` is block algorithm `b` in CBC mode with a
`keyLen`-byte key. -/
inductive CipherAlg where
  | none
  | des3Cbc
  | cbc (b : BlockAlg) (keyLen : Nat)
  | arcfour
  deriving DecidableEq, Repr

/-- §6.3 cipher names. Key lengths: "This requires 24 bytes of key data"
(3des-cbc); "Blowfish in CBC mode, with 128-bit keys"; twofish256-cbc /
"twofish-cbc" ("alias for twofish256-cbc"), twofish192-cbc, twofish128-cbc;
aes256-cbc, aes192-cbc, aes128-cbc; serpent256-cbc, serpent192-cbc,
serpent128-cbc; "arcfour ... with 128-bit keys"; "cast128-cbc ... with a
128-bit key"; idea-cbc (IDEA's key is 128 bits by its definition). -/
def cipherAlgOf (n : Bytes) : Option CipherAlg :=
  if n = nm "3des-cbc" then some .des3Cbc
  else if n = nm "blowfish-cbc" then some (.cbc .blowfish 16)
  else if n = nm "twofish256-cbc" ∨ n = nm "twofish-cbc" then some (.cbc .twofish 32)
  else if n = nm "twofish192-cbc" then some (.cbc .twofish 24)
  else if n = nm "twofish128-cbc" then some (.cbc .twofish 16)
  else if n = nm "aes256-cbc" then some (.cbc .aes 32)
  else if n = nm "aes192-cbc" then some (.cbc .aes 24)
  else if n = nm "aes128-cbc" then some (.cbc .aes 16)
  else if n = nm "serpent256-cbc" then some (.cbc .serpent 32)
  else if n = nm "serpent192-cbc" then some (.cbc .serpent 24)
  else if n = nm "serpent128-cbc" then some (.cbc .serpent 16)
  else if n = nm "arcfour" then some .arcfour
  else if n = nm "idea-cbc" then some (.cbc .idea 16)
  else if n = nm "cast128-cbc" then some (.cbc .cast128 16)
  else if n = nm "none" then some .none
  else none

/-- The block size used for packet alignment (§6: "a multiple of the cipher
block size or 8, whichever is larger"); a stream cipher and "none" have no
block size above 8. -/
def CipherAlg.framingBlock : CipherAlg → Nat
  | .none => 8
  | .des3Cbc => 8
  | .cbc b _ => b.blockLen
  | .arcfour => 8

/-- Encryption key length in bytes (`deriveKey` takes this many). -/
def CipherAlg.keyLen : CipherAlg → Nat
  | .none => 0
  | .des3Cbc => 24
  | .cbc _ k => k
  | .arcfour => 16

/-- IV length in bytes: one block for CBC ("there is only one initialization
vector" for 3des-cbc, of its 8-byte block); none for a stream cipher. -/
def CipherAlg.ivLen : CipherAlg → Nat
  | .none => 0
  | .des3Cbc => 8
  | .cbc b _ => b.blockLen
  | .arcfour => 0

def xorBytes (a b : Bytes) : Bytes := List.zipWith (· ^^^ ·) a b

/-- Cut into `n`-byte blocks (structural on a fuel bound). -/
def chunks (n : Nat) : Nat → Bytes → List Bytes
  | 0, _ => []
  | fuel + 1, d => if d.isEmpty then [] else d.take n :: chunks n fuel (d.drop n)

def blocksOf (n : Nat) (d : Bytes) : List Bytes := chunks n d.length d

/-- CBC: C_i = E(P_i xor C_(i-1)), C_0 = IV. -/
def cbcEncBlocks (E : Bytes → Bytes) : Bytes → List Bytes → Bytes
  | _, [] => []
  | prev, p :: ps => let c := E (xorBytes p prev); c ++ cbcEncBlocks E c ps

/-- CBC decryption: P_i = D(C_i) xor C_(i-1). -/
def cbcDecBlocks (D : Bytes → Bytes) : Bytes → List Bytes → Bytes
  | _, [] => []
  | prev, c :: cs => xorBytes (D c) prev ++ cbcDecBlocks D c cs

/-- 3des-cbc: "three-key triple-DES (encrypt-decrypt-encrypt), where the first
8 bytes of the key are used for the first encryption, the next 8 bytes for the
decryption, and the following 8 bytes for the final encryption". -/
def des3Enc (P : Prims) (key block : Bytes) : Bytes :=
  P.blockEnc .des ((key.drop 16).take 8)
    (P.blockDec .des ((key.drop 8).take 8) (P.blockEnc .des (key.take 8) block))

def des3Dec (P : Prims) (key block : Bytes) : Bytes :=
  P.blockDec .des (key.take 8)
    (P.blockEnc .des ((key.drop 8).take 8) (P.blockDec .des ((key.drop 16).take 8) block))

/-- The cipher of one epoch and direction, over its whole stream ("The
encrypted data in all packets sent in one direction SHOULD be considered a
single data stream. For example, initialization vectors SHOULD be passed from
the end of one packet to the beginning of the next packet"). 3des-cbc uses
outer chaining: CBC around the EDE block function, one IV ("To implement CBC
mode, outer chaining MUST be used"). ARCFOUR XORs the key stream. -/
def CipherAlg.cipher (P : Prims) (key iv : Bytes) : CipherAlg → Cipher
  | .none => Cipher.none
  | .des3Cbc =>
    ⟨fun d => cbcEncBlocks (des3Enc P key) iv (blocksOf 8 d),
     fun d => cbcDecBlocks (des3Dec P key) iv (blocksOf 8 d)⟩
  | .cbc b _ =>
    ⟨fun d => cbcEncBlocks (P.blockEnc b key) iv (blocksOf b.blockLen d),
     fun d => cbcDecBlocks (P.blockDec b key) iv (blocksOf b.blockLen d)⟩
  | .arcfour =>
    ⟨fun d => xorBytes d (P.arcfourStream key d.length),
     fun d => xorBytes d (P.arcfourStream key d.length)⟩

/-- §6.4 MAC algorithms. -/
inductive MacAlg where
  | none | hmacSha1 | hmacSha1_96 | hmacMd5 | hmacMd5_96
  deriving DecidableEq, Repr

def macAlgOf (n : Bytes) : Option MacAlg :=
  if n = nm "hmac-sha1" then some .hmacSha1
  else if n = nm "hmac-sha1-96" then some .hmacSha1_96
  else if n = nm "hmac-md5" then some .hmacMd5
  else if n = nm "hmac-md5-96" then some .hmacMd5_96
  else if n = nm "none" then some .none
  else none

/-- Digest length: "hmac-sha1 (digest length = key length = 20)",
"hmac-sha1-96 (digest length = 12, key length = 20)", "hmac-md5 (digest
length = key length = 16)", "hmac-md5-96 (digest length = 12, key length =
16)"; "Initially, no MAC will be in effect, and its length MUST be zero". -/
def MacAlg.len : MacAlg → Nat
  | .none => 0
  | .hmacSha1 => 20
  | .hmacSha1_96 => 12
  | .hmacMd5 => 16
  | .hmacMd5_96 => 12

def MacAlg.keyLen : MacAlg → Nat
  | .none => 0
  | .hmacSha1 => 20
  | .hmacSha1_96 => 20
  | .hmacMd5 => 16
  | .hmacMd5_96 => 16

/-- HMAC as RFC 2104 §2 defines it, which RFC 4253 §6.4 names: with block
length B (64 bytes for SHA-1 and MD5), a key longer than B is first hashed,
then padded with zeros to B bytes; HMAC = H(K xor opad, H(K xor ipad, text))
with ipad = 0x36 and opad = 0x5C repeated B times. -/
def hmac (H : Bytes → Bytes) (B : Nat) (key text : Bytes) : Bytes :=
  let k := if B < key.length then H key else key
  let k0 := k ++ List.replicate (B - k.length) 0
  H (xorBytes k0 (List.replicate B 0x5C) ++ H (xorBytes k0 (List.replicate B 0x36) ++ text))

/-- "mac = MAC(key, sequence_number || unencrypted_packet)"; "The '*-n' MACs
use only the first n bits of the resulting value." -/
def MacAlg.compute (P : Prims) (key : Bytes) (seq : Nat) (unenc : Bytes) : MacAlg → Bytes
  | .none => []
  | .hmacSha1 => hmac P.sha1 64 key (macInput seq unenc)
  | .hmacSha1_96 => (hmac P.sha1 64 key (macInput seq unenc)).take 12
  | .hmacMd5 => hmac P.md5 64 key (macInput seq unenc)
  | .hmacMd5_96 => (hmac P.md5 64 key (macInput seq unenc)).take 12

/-- §6.2 compression methods. -/
inductive CompAlg where
  | none | zlib
  deriving DecidableEq, Repr

def compAlgOf (n : Bytes) : Option CompAlg :=
  if n = nm "none" then some .none else if n = nm "zlib" then some .zlib else none

/-- §6.2: "the 'payload' field (and only it) will be compressed"; "The
compression context is initialized after each key exchange, and is passed
from one packet to the next". `prevIn` / `prevOut` are the earlier payloads
of the same direction and key epoch and their compressed forms. -/
def CompressOk (P : Prims) : CompAlg → (prevIn prevOut : List Bytes) → (input out : Bytes) → Prop
  | .none, _, _, i, o => o = i
  | .zlib, pi, po, i, o => P.zlibOk pi po i o

inductive Dir where
  | c2s
  | s2c
  deriving DecidableEq, Repr

/-- What one key exchange produced (§7.2: "a shared secret K, and an exchange
hash H"), with the algorithms it negotiated. -/
structure KexOutput where
  neg : Negotiated
  K : Int
  H : Bytes

/-- §7.2 "Each key exchange method specifies a hash function ... The same hash
algorithm MUST be used in key derivation": SHA-1 for both DH methods (§8.1,
§8.2). -/
def kexHashOf (P : Prims) (kex : Bytes) : Option (Bytes → Bytes) :=
  match dhGroupOf kex with
  | some _ => some P.sha1
  | none => none

/-- The algorithms and keys a direction uses in one key epoch. -/
structure EpochState where
  cipher : CipherAlg
  mac : MacAlg
  comp : CompAlg
  iv : Bytes
  encKey : Bytes
  macKey : Bytes

/-- Epoch 0: cipher, MAC and compression "none" (§6: "Initially, no MAC will
be in effect"; §6.2, §6.3; the first key exchange starts in the clear). -/
def EpochState.initial : EpochState := ⟨.none, .none, .none, [], [], []⟩

def dirAlgNames (n : Negotiated) : Dir → Bytes × Bytes × Bytes
  | .c2s => (n.encC2S, n.macC2S, n.compC2S)
  | .s2c => (n.encS2C, n.macS2C, n.compS2C)

/-- §7.2: client to server uses "A" (initial IV), "C" (encryption key) and
"E" (integrity key); server to client uses "B", "D" and "F". -/
def dirLetters : Dir → UInt8 × UInt8 × UInt8
  | .c2s => (ivC2S, encKeyC2S, macKeyC2S)
  | .s2c => (ivS2C, encKeyS2C, macKeyS2C)

/-- The epoch after key exchange `k`, for direction `dir`, with session
identifier `sid`: the direction's negotiated cipher, MAC and compression, and
keys of exactly the lengths they need ("As many bytes as needed are taken from
the beginning of the hash value"). `none` for an algorithm outside RFC 4253. -/
def epochFromKex (P : Prims) (sid : Bytes) (dir : Dir) (k : KexOutput) : Option EpochState := do
  let hash ← kexHashOf P k.neg.kex
  let (cn, mn, zn) := dirAlgNames k.neg dir
  let c ← cipherAlgOf cn
  let m ← macAlgOf mn
  let z ← compAlgOf zn
  let (li, lk, lm) := dirLetters dir
  pure ⟨c, m, z, deriveKey hash k.K k.H li sid c.ivLen,
    deriveKey hash k.K k.H lk sid c.keyLen, deriveKey hash k.K k.H lm sid m.keyLen⟩

/-- Epoch n of a direction, given the outputs of the key exchanges so far in
order: epoch 0 is the initial state, epoch n+1 uses the n-th output (from 0).
The session identifier is H of the first exchange (§7.2: "Once computed, the
session identifier is not changed, even if keys are later re-exchanged"). -/
def epochAt (P : Prims) (dir : Dir) (kexes : List KexOutput) : Nat → Option EpochState
  | 0 => some EpochState.initial
  | n + 1 =>
    match kexes[n]?, kexes.head? with
    | some k, some k0 => epochFromKex P k0.H dir k
    | _, _ => none

def EpochState.framing (P : Prims) (s : EpochState) : Framing :=
  ⟨s.cipher.framingBlock, s.mac.len, fun seq unenc => s.mac.compute P s.macKey seq unenc⟩

def EpochState.cipherOf (P : Prims) (s : EpochState) : Cipher := s.cipher.cipher P s.encKey s.iv

/-- RFC 4253 §6.3, §6.4 table entries, checked. -/
example : cipherAlgOf (nm "3des-cbc") = some .des3Cbc ∧ CipherAlg.des3Cbc.keyLen = 24 ∧
    CipherAlg.des3Cbc.ivLen = 8 ∧ cipherAlgOf (nm "twofish-cbc") = some (.cbc .twofish 32) ∧
    cipherAlgOf (nm "aes128-cbc") = some (.cbc .aes 16) ∧
    (CipherAlg.cbc .aes 16).framingBlock = 16 ∧ cipherAlgOf (nm "aes128-ctr") = none := by decide
example : macAlgOf (nm "hmac-sha1-96") = some .hmacSha1_96 ∧ MacAlg.hmacSha1_96.len = 12 ∧
    MacAlg.hmacSha1_96.keyLen = 20 ∧ MacAlg.hmacMd5.len = 16 ∧ MacAlg.none.len = 0 := by decide
/-- The initial epoch frames as `Framing.initial`: block 8, no MAC. -/
example (P : Prims) : (EpochState.initial.framing P).blockSize = Framing.initial.blockSize ∧
    (EpochState.initial.framing P).macLen = Framing.initial.macLen := ⟨rfl, rfl⟩

/-- The packet-size limits of a receiver: largest uncompressed payload and
largest total packet. -/
structure Limits where
  payload : Nat
  total : Nat

/-- §6.1: "All implementations MUST be able to process packets with an
uncompressed payload length of 32768 bytes or less and a total packet size of
35000 bytes or less (including 'packet_length', 'padding_length', 'payload',
'random padding', and 'mac')". -/
def RecvLimits (L : Limits) : Prop := 32768 ≤ L.payload ∧ 35000 ≤ L.total

/-- What a sender may assume of its peer, unless "the identification string
indicates that the other party is able to process" more (§6.1). -/
def defaultPeerLimits : Limits := ⟨32768, 35000⟩

/-- The indices of the packets of epoch `e`. -/
def epochIdxs (payloads : List Bytes) (e : Nat) : List Nat :=
  (List.range payloads.length).filter (fun i => epochIdx payloads i = e)

/-- RFC 4253 §7.1, §7.3: epoch membership excludes discarded guesses. -/
def epochIdxsExcept (ignored : List Nat) (payloads : List Bytes) (e : Nat) : List Nat :=
  (List.range payloads.length).filter (fun i => epochIdxExcept ignored payloads i = e)

def pick (l : List Bytes) (is : List Nat) : List Bytes := is.filterMap (l[·]?)

/-- A packet rule: `SendPacket` for what a sender may emit, `RecvPacketForm`
for what a receiver may accept. -/
abbrev PacketRule := Framing → (limit seq : Nat) → (payload unenc mac : Bytes) → Prop

/-- The wire bytes `wire` of one direction carrying the uncompressed payloads
`payloads`, given the outputs `kexes` of the key exchanges, the limits `L`
of the receiver and the packet rule `pkt`. For every packet i, in key epoch
e = `epochIdx payloads i`:
* the epoch's algorithms and keys are `epochAt P dir kexes e` (§7.3);
* the payload is compressed with the epoch's method, its context starting
  fresh at the epoch (§6.2); the uncompressed payload is at most `L.payload`
  bytes (§6.1). Sending requires a message number; receiving can deliver an
  empty payload to the decoder or the unconditional wrong-guess discard;
* the packet is framed by `pkt` with the epoch's block size, MAC and
  MAC key over the compressed payload ("The 'packet_length' field and 'mac'
  will be computed from the compressed payload"), sequence number i mod 2^32
  (§6.4: "never reset"), and total size at most `L.total`;
and the wire is, epoch by epoch, the packets encrypted as one stream with the
epoch's cipher, key and IV, each followed by its unencrypted MAC ("Encryption
will be done after compression"). -/
def DirectionWire (pkt : PacketRule) (P : Prims) (dir : Dir) (kexes : List KexOutput) (L : Limits)
    (payloads : List Bytes) (wire : Bytes) (ignored : List Nat := []) (allowEmpty : Bool := false) : Prop :=
  ∃ comp unencs macs : List Bytes,
    comp.length = payloads.length ∧ unencs.length = payloads.length ∧
    macs.length = payloads.length ∧
    (∀ i, i < payloads.length →
      ∃ s, epochAt P dir kexes (epochIdxExcept ignored payloads i) = some s ∧
        (let same := (List.range i).filter (fun j => epochIdxExcept ignored payloads j = epochIdxExcept ignored payloads i)
         CompressOk P s.comp (pick payloads same) (pick comp same)
           (payloads.getD i []) (comp.getD i [])) ∧
        (allowEmpty = true ∨ payloads.getD i [] ≠ []) ∧ (payloads.getD i []).length ≤ L.payload ∧
        pkt (s.framing P) L.total (seqNo i) (comp.getD i []) (unencs.getD i [])
          (macs.getD i [])) ∧
    wire = ((List.range (epochIdxExcept ignored payloads payloads.length + 1)).map (fun e =>
      match epochAt P dir kexes e with
      | some s => wireOf (s.cipherOf P) (pick unencs (epochIdxsExcept ignored payloads e))
                    (pick macs (epochIdxsExcept ignored payloads e))
      | none => [])).flatten

/-- A sender's direction: its wire is a `DirectionWire` of the payloads it
sends, for the limits it may assume of the peer (`defaultPeerLimits` unless
it knows more). -/
def SendDirectionOk (P : Prims) (dir : Dir) (kexes : List KexOutput) (peer : Limits)
    (payloads : List Bytes) (wire : Bytes) : Prop :=
  DirectionWire SendPacket P dir kexes peer payloads wire

/-- A receiver with limits `L` (`RecvLimits L`) that has read `wire` delivers
payloads `delivered` only if some prefix of the wire carries them in packets
it may accept (`RecvPacketForm`: the MAC matches, the fields parse, the size
is within `L`); it switches keys on receiving NEWKEYS, since `epochIdx` counts
the received NEWKEYS payloads. Whether it also enforces the sender's padding
and alignment rules is its choice. -/
def RecvDirectionSound (P : Prims) (dir : Dir) (kexes : List KexOutput) (L : Limits)
    (wire : Bytes) (delivered : List Bytes) (ignored : List Nat := []) : Prop :=
  ∃ used rest, wire = used ++ rest ∧ DirectionWire RecvPacketForm P dir kexes L delivered used ignored true

/-- And it delivers every payload of every prefix of the wire that a
conforming sender could have produced within the receiver's limits (§6.1:
"All implementations MUST be able to process packets with an uncompressed
payload length of 32768 bytes or less and a total packet size of 35000 bytes
or less"; `RecvLimits L` makes `L` at least that). `ConnOk` requires this
until the party stops reading (`RecvStopped`). -/
def RecvDirectionComplete (P : Prims) (dir : Dir) (kexes : List KexOutput) (L : Limits)
    (wire : Bytes) (delivered : List Bytes) (ignored : List Nat := []) : Prop :=
  ∀ payloads used rest, wire = used ++ rest → DirectionWire SendPacket P dir kexes L payloads used ignored true →
    payloads <+: delivered

/-! ## RFC 4253 §10 service names (the rules are in `ServiceTraceOk`) -/

def serviceUserauth : Bytes := nm "ssh-userauth"
def serviceConnection : Bytes := nm "ssh-connection"

/-! ## RFC 4252 authentication -/

/-- RFC 4252 §7: the data signed for "publickey": "string session identifier,
byte SSH_MSG_USERAUTH_REQUEST, string user name, string service name,
string 'publickey', boolean TRUE, string public key algorithm name, string
public key to be used for authentication". -/
def publickeySignedData (sid user service alg key : Bytes) : Bytes :=
  encStr sid ++ [50] ++ encStr user ++ encStr service ++ encStr (nm "publickey") ++
  encBool true ++ encStr alg ++ encStr key

/-- RFC 4252 §9: the data signed for "hostbased". -/
def hostbasedSignedData (sid user service alg hostKey hostName clientUser : Bytes) : Bytes :=
  encStr sid ++ [50] ++ encStr user ++ encStr service ++ encStr (nm "hostbased") ++
  encStr alg ++ encStr hostKey ++ encStr hostName ++ encStr clientUser

/-- The server's knowledge about users, keys and passwords. -/
structure AuthPolicy where
  userExists : Bytes → Bool
  serviceExists : Bytes → Bool
  /-- Whether the methods that have succeeded, in order, for this user and
  service complete the authentication (RFC 4252 §5.1: SUCCESS "is not sent
  after each step in a multi-method authentication sequence, but only when
  the authentication is complete"). `enough user service []` means "no
  authentication is needed for the user" (§5.2). -/
  enough : (user service : Bytes) → List Bytes → Bool
  /-- "the key is a valid authenticator for the user". -/
  keyAuthorized : (user alg key : Bytes) → Bool
  /-- Whether the server supports a public key algorithm (RFC 4252 §7: "If
  the server does not support some algorithm, it MUST simply reject the
  request"). -/
  supportsPkAlg : Bytes → Bool
  passwordCorrect : (user pw : Bytes) → Bool
  passwordExpired : (user : Bytes) → Bool
  /-- whether the server accepts a new password (§8 change). -/
  newPasswordAcceptable : (user new : Bytes) → Bool
  /-- "the host key actually belongs to the client host named in the message,
  that the given user on that host is allowed to log in". -/
  hostbasedAuthorized : (user alg hostKey hostName clientUser : Bytes) → Bool
  /-- Whether the server implements a method outside this spec (`.other`). -/
  supportsOther : Bytes → Bool
  /-- Whether the server can flush accumulated authentication state (§5). -/
  canFlush : Bool
  /-- Password and hostbased authentication are optional (§5, §8, §9). -/
  supportsPassword : Bool := true
  supportsHostbased : Bool := true
  /-- A server advertising password changes must implement them (§8). -/
  supportsPasswordChange : Bool := true

/-- RFC 4252 §5.1 FAILURE: "The value of 'partial success' MUST be TRUE if
the authentication request to which this is a response was successful. It
MUST be FALSE if the request was not successfully processed." §5.2: "none"
"MUST NOT be listed as supported by the server". -/
def isFailure (partialSuccess : Bool) : Msg → Prop
  | .userauthFailure l p => p = partialSuccess ∧ nm "none" ∉ l
  | _ => False

def isPartial : Msg → Bool
  | .userauthFailure _ true => true
  | _ => false

def methodName : AuthMethod → Bytes
  | .methodNone => nm "none"
  | .publickeyQuery .. | .publickeySigned .. => nm "publickey"
  | .password _ | .passwordChange .. => nm "password"
  | .hostbased .. => nm "hostbased"
  | .other n _ => n

/-- The reply message a server may give to one USERAUTH_REQUEST (RFC 4252
§5-§9), given the methods `acc` that have already succeeded for this user and
service. `sid` is the session identifier. In every case: "if the service does
not exist, authentication MUST NOT be accepted" and "if the 'user name' does
not exist, the authentication request MUST NOT be accepted" (neither SUCCESS
nor a partial success; the server "MAY send a bogus list of acceptable
authentication 'method name' values"). A method that succeeds is answered
with SUCCESS if that completes the authentication and with FAILURE with
partial success TRUE otherwise (§5.1). Signatures are checked with
`AuthSigVerifies` under the primitives `Pr`. -/
def MethodReplyAllowed (Pr : Prims) (P : AuthPolicy) (sid : Bytes) (acc : List Bytes)
    (user service : Bytes) (m : AuthMethod) (reply : Msg) : Prop :=
  let known := P.userExists user = true ∧ P.serviceExists service = true
  let succeeded :=
    if P.enough user service (acc ++ [methodName m]) then reply = .userauthSuccess
    else isFailure true reply
  ((reply = .userauthSuccess ∨ isPartial reply = true) → known) ∧
  match m with
  -- §5.2: "If no authentication is needed for the user, the server MUST
  -- return SSH_MSG_USERAUTH_SUCCESS. Otherwise, the server MUST return
  -- SSH_MSG_USERAUTH_FAILURE".
  | .methodNone =>
    if known ∧ P.enough user service acc = true then reply = .userauthSuccess
    else isFailure false reply
  -- §7: the query asks "whether authentication using the 'publickey' method
  -- would be acceptable"; "If the server does not support some algorithm, it
  -- MUST simply reject the request"; "The server MUST respond to this
  -- message with either SSH_MSG_USERAUTH_FAILURE or with" PK_OK echoing the
  -- algorithm and blob. PK_OK says the key would be acceptable, so it is
  -- allowed only for a supported algorithm and a key that is a valid
  -- authenticator for an existing user and service.
  | .publickeyQuery alg blob =>
    if known ∧ P.supportsPkAlg alg = true ∧ P.keyAuthorized user alg blob = true
    then isFailure false reply ∨ reply = .userauthPkOk alg blob
    else isFailure false reply
  -- §7: "it MUST check whether the supplied key is acceptable for
  -- authentication, and if so, it MUST check whether the signature is
  -- correct. If both checks succeed, this method is successful"; an
  -- unsupported algorithm is rejected.
  | .publickeySigned alg key sig =>
    let ok := known ∧ P.supportsPkAlg alg = true ∧ P.keyAuthorized user alg key = true ∧
      AuthSigVerifies Pr alg key sig (publickeySignedData sid user service alg key)
    (ok → succeeded) ∧ (¬ ok → isFailure false reply)
  -- §8: "the server MUST NOT allow an expired password to be used for
  -- authentication"; it SHOULD answer an expired password with
  -- PASSWD_CHANGEREQ.
  | .password pw =>
    if !P.supportsPassword then isFailure false reply
    else if P.passwordExpired user then
      isFailure false reply ∨ (P.supportsPasswordChange = true ∧ ∃ p l, reply = .userauthPasswdChangereq p l)
    else if known ∧ P.passwordCorrect user pw = true then succeeded
    else isFailure false reply
  -- §8 change: changed (the method succeeded), FAILURE without partial
  -- success ("Either password changing was not supported, or the old password
  -- was bad"), or PASSWD_CHANGEREQ ("the new password was not acceptable").
  | .passwordChange old new =>
    if known ∧ P.supportsPassword = true ∧ P.supportsPasswordChange = true ∧ P.passwordCorrect user old = true then
      if P.newPasswordAcceptable user new then succeeded
      else ∃ p l, reply = .userauthPasswdChangereq p l
    else isFailure false reply
  -- §9: host key ownership, user permission and signature.
  | .hostbased alg key host cuser sig =>
    let ok := known ∧ P.supportsHostbased = true ∧ P.hostbasedAuthorized user alg key host cuser = true ∧
      AuthSigVerifies Pr alg key sig (hostbasedSignedData sid user service alg key host cuser)
    (ok → succeeded) ∧ (¬ ok → isFailure false reply)
  -- §5: "the server SHOULD simply reject requests that it does not
  -- recognize", and §5.1 "If the server rejects the authentication request,
  -- it MUST respond with SSH_MSG_USERAUTH_FAILURE". A method the server
  -- implements outside this spec ends with SUCCESS (only if that completes
  -- the authentication) or FAILURE; its method-specific messages 60-79 are
  -- not final replies.
  | .other n _ =>
    if P.supportsOther n then
      (reply = .userauthSuccess → P.enough user service (acc ++ [n]) = true) ∧
      (reply = .userauthSuccess ∨ isFailure true reply ∨ isFailure false reply)
    else isFailure false reply

/-- What the server did with one received USERAUTH_REQUEST. -/
inductive AuthOutcome where
  /-- Its final reply (FAILURE, SUCCESS, PK_OK or PASSWD_CHANGEREQ), sent at
  trace position `pos`. -/
  | reply (pos : Nat) (m : Msg)
  /-- "A request that requires further messages to be exchanged will be
  aborted by a subsequent request"; "A SSH_MSG_USERAUTH_FAILURE message MUST
  NOT be sent for an aborted method". -/
  | aborted
  /-- The server disconnected. -/
  | disconnected
  /-- Received after SUCCESS was sent: "any further authentication requests
  received after that SHOULD be silently ignored". -/
  | ignored
  deriving DecidableEq, Repr

def AuthOutcome.replyAt : AuthOutcome → Option (Nat × Msg)
  | .reply p m => some (p, m)
  | _ => none

/-- The server's authentication state: the user and service of the previous
request, the methods that have succeeded since the state was last flushed,
and whether SUCCESS has been sent. -/
structure AuthState where
  prev : Option (Bytes × Bytes)
  acc : List Bytes
  done : Bool

def AuthState.start : AuthState := ⟨none, [], false⟩

/-- One request in the server's authentication sequence (RFC 4252 §5, §5.1):
* "The 'user name' and 'service name' are repeated in every new
  authentication attempt, and MAY change. The server implementation ... MUST
  flush any accumulated authentication states if they change. If it is unable
  to flush an authentication state, it MUST disconnect if the 'user name' or
  'service name' changes";
* a DISCONNECT is allowed at any request (RFC 4253 §11: "Either party may
  send any of the following messages at any time"; RFC 4252 §5 "If the
  requested service is not available, the server MAY disconnect immediately
  or at any later time", "If the requested 'user name' does not exist, the
  server MAY disconnect");
* "SSH_MSG_USERAUTH_SUCCESS MUST be sent only once": after it, a request is
  ignored or rejected with FAILURE, partial success FALSE ("MUST be FALSE if
  the request was not successfully processed") and without "none" (§5.2);
* otherwise the reply follows `MethodReplyAllowed`. -/
def ServerAuthStep (Pr : Prims) (P : AuthPolicy) (sid : Bytes) (st : AuthState) (user service : Bytes)
    (m : AuthMethod) (o : AuthOutcome) (st' : AuthState) : Prop :=
  let changed : Bool := st.prev.isSome && st.prev != some (user, service)
  let mustDisconnect : Bool := changed && !P.canFlush
  let acc := if changed then [] else st.acc
  match o with
  | .disconnected => st' = st
  | .ignored => st.done = true ∧ st' = st
  | .aborted =>
    mustDisconnect = false ∧ st.done = false ∧ st' = ⟨some (user, service), acc, false⟩
  | .reply _ r =>
    mustDisconnect = false ∧
    if st.done then isFailure false r ∧ st' = st
    else
      MethodReplyAllowed Pr P sid acc user service m r ∧
      st' = ⟨some (user, service),
        (if r = .userauthSuccess ∨ isPartial r = true then acc ++ [methodName m] else acc),
        decide (r = .userauthSuccess)⟩

def AuthStepsOk (Pr : Prims) (P : AuthPolicy) (sid : Bytes) :
    AuthState → List (Bytes × Bytes × AuthMethod) → List AuthOutcome → Prop
  | _, _, [] => True
  | _, [], _ :: _ => False
  | st, (u, s, m) :: rs, o :: os =>
    ∃ st', ServerAuthStep Pr P sid st u s m o st' ∧ AuthStepsOk Pr P sid st' rs os

/-- The USERAUTH_REQUESTs in a server's trace, with their positions: those it
processed or ignored. A request it refused as an error (`HandlingOk`) has no
authentication outcome. -/
def authRequestsRecv (t : Trace) : List (Nat × Bytes × Bytes × AuthMethod) :=
  (indexed t).filterMap (fun (i, e) => match e with
    | .recv _ (.userauthRequest _ _ _) (.refused _) => none
    | .recv _ (.userauthRequest u s m) _ => some (i, u, s, m)
    | _ => none)

def isAuthFinal : Msg → Bool
  | .userauthFailure .. | .userauthSuccess | .userauthPkOk .. | .userauthPasswdChangereq .. => true
  | _ => false

/-- The final authentication replies a server sent, with their positions. -/
def authFinalsSent (t : Trace) : List (Nat × Msg) :=
  (indexed t).filterMap (fun (i, e) => match e with
    | .send m => if isAuthFinal m then some (i, m) else none
    | _ => none)

/-- A method-specific message (60-79, RFC 4252 §6) sent at position j. -/
def isMethodSpecificSendAt (t : Trace) (j : Nat) : Bool :=
  match t[j]? with
  | some (.send m) => 60 ≤ msgNum m && msgNum m ≤ 79
  | _ => false

/-- The server's authentication sequence with outcomes `outs` for its first
requests (RFC 4252 §5, §5.1):
* the final replies in the trace are exactly the outcomes' replies, in
  request order: one per request, no FAILURE for an aborted method;
* "The server MUST process each request completely and acknowledge any failed
  requests with a SSH_MSG_USERAUTH_FAILURE message before processing the next
  request": a request's reply comes after it and before the next request is
  processed;
* a request is aborted only if it "requires further messages to be
  exchanged" (a method outside this spec that the server implements, which
  has sent method-specific messages) and a later request arrives, in which
  case "the server MUST abandon the previous authentication attempt and
  continue with the new one";
* a disconnect is the last outcome and the server sends nothing after it but
  a DISCONNECT;
* each step follows `ServerAuthStep` from the start state. -/
def ServerAuthTraceWith (Pr : Prims) (P : AuthPolicy) (sid : Bytes) (t : Trace)
    (outs : List AuthOutcome) : Prop :=
  let reqs := authRequestsRecv t
  outs.length ≤ reqs.length ∧
  outs.filterMap AuthOutcome.replyAt = authFinalsSent t ∧
  (∀ (k : Nat) p m, outs[k]? = some (.reply p m) →
    ∃ q u s a, reqs[k]? = some (q, u, s, a) ∧ q < p ∧
      ∀ q' u' s' a', reqs[k + 1]? = some (q', u', s', a') → p < q') ∧
  (∀ (k : Nat), outs[k]? = some .aborted →
    ∃ q u s n f q' u' s' a', reqs[k]? = some (q, u, s, .other n f) ∧ P.supportsOther n = true ∧
      reqs[k + 1]? = some (q', u', s', a') ∧
      ∃ j, q < j ∧ j < q' ∧ isMethodSpecificSendAt t j = true) ∧
  (∀ (k : Nat), outs[k]? = some .disconnected →
    k + 1 = outs.length ∧ ∃ q u s a, reqs[k]? = some (q, u, s, a) ∧
      (∃ j, q < j ∧ isClosingAt t j = true) ∧
      ∀ j, q < j → j < t.length → isClosingAt t j = true) ∧
  AuthStepsOk Pr P sid AuthState.start (reqs.map (fun (_, u, s, a) => (u, s, a))) outs

def ServerAuthTraceOk (Pr : Prims) (P : AuthPolicy) (sid : Bytes) (t : Trace) : Prop :=
  ∃ outs, ServerAuthTraceWith Pr P sid t outs

/-- A server authentication message (51, 52, or method-specific 60-79). -/
def isAuthResponse (m : Msg) : Bool :=
  msgNum m = 51 || msgNum m = 52 || (60 ≤ msgNum m && msgNum m ≤ 79)

def authRequestSendPositions (t : Trace) : List Nat :=
  (indexed t).filterMap (fun (i, e) => match e with
    | .send (.userauthRequest ..) => some i
    | _ => none)

/-- RFC 4252 §5.1: "The client MAY send several authentication requests
without waiting for responses from previous requests." ... "A request that
requires further messages to be exchanged will be aborted by a subsequent
request. A client MUST NOT send a subsequent request if it has not received a
response from the server for a previous request." (see the header). The
requests of the methods in this spec need no further messages (each is
answered by one FAILURE, SUCCESS, PK_OK or PASSWD_CHANGEREQ), so a client may
pipeline them. For a method outside this spec that exchanges further
messages (`multiStep`: the client knows which of its methods do), the client
has received an authentication message from the server before its next
request. -/
def ClientAuthTraceOk (multiStep : Bytes → Bool) (t : Trace) : Prop :=
  ∀ (k : Nat) i j, (authRequestSendPositions t)[k]? = some i →
    (authRequestSendPositions t)[k + 1]? = some j →
    (∃ u s n f, t[i]? = some (Ev.send (.userauthRequest u s (.other n f))) ∧ multiStep n = true) →
    ∃ p s m h, i < p ∧ p < j ∧ t[p]? = some (Ev.recv s m h) ∧ isAuthResponse m = true

/-- RFC 4252 §7: "The value of 'signature' is a signature by the corresponding
private key over the following data" (`publickeySignedData`, with this
connection's session identifier `sid`); §9: "The value of 'signature' is a
signature with the private host key of the following data"
(`hostbasedSignedData`). Every signed request a client sends carries a
signature that verifies, under the key it names, over exactly that data. -/
def ClientAuthSigOk (Pr : Prims) (sid : Bytes) (t : Trace) : Prop :=
  ∀ m ∈ sentMsgs t, match m with
    | .userauthRequest u s (.publickeySigned alg key sig) =>
      AuthSigVerifies Pr alg key sig (publickeySignedData sid u s alg key)
    | .userauthRequest u s (.hostbased alg key host cuser sig) =>
      AuthSigVerifies Pr alg key sig (hostbasedSignedData sid u s alg key host cuser)
    | _ => True

/-- The position of the request that resulted in SUCCESS: the last request
the server processed before it sent SUCCESS (it processes each request
completely before the next). -/
def successRequestPos (t : Trace) : Option Nat :=
  match (authFinalsSent t).find? (fun (_, m) => m == .userauthSuccess) with
  | some (p, _) => ((authRequestsRecv t).filter (fun r => r.1 < p)).getLast?.map (·.1)
  | none => none

/-- Position `i` is before the request that resulted in SUCCESS was
processed (or no SUCCESS has been sent). -/
def beforeSuccessAt (t : Trace) (i : Nat) : Prop :=
  Msg.serviceAccept serviceConnection ∉ sentMsgs (t.take i) ∧
  match successRequestPos t with
  | some q => ¬ q < i
  | none => True

/-- RFC 4252 §6: "Message numbers of 80 and higher are reserved for protocols
running after this authentication protocol, so receiving one of them before
authentication is complete is an error, to which the server MUST respond by
disconnecting"; §5.1: "Any non-authentication messages sent by the client
after the request that resulted in SSH_MSG_USERAUTH_SUCCESS being sent MUST
be passed to the service being run on top of this protocol. Such messages
can be identified by their message numbers". A message the service does not
recognize is answered with UNIMPLEMENTED (RFC 4253 §11.4). -/
def ServerAuthGateOk (t : Trace) (discarded : Nat → Bool := fun _ => false) : Prop :=
  ∀ (i : Nat) s m h, t[i]? = some (Ev.recv s m h) → discarded i = false → 80 ≤ msgNum m →
    let afterSuccess := (sentMsgs (t.take i)).contains (.serviceAccept serviceConnection) ||
      (match successRequestPos t with | some q => q < i | none => false)
    if afterSuccess then
      True
    else
      h = Handling.refused .beforeAuth ∧
      ∀ j, i < j → j < t.length → (∃ m', t[j]? = some (Ev.send m')) → isDisconnectSendAt t j = true

/-- RFC 4252 §5.4: "The SSH server may send an SSH_MSG_USERAUTH_BANNER message
at any time after this authentication protocol starts and before
authentication is successful." The protocol starts when the server accepts
the "ssh-userauth" service (RFC 4253 §10). -/
def BannerTraceOk (t : Trace) : Prop :=
  ∀ (j : Nat) ms l, t[j]? = some (Ev.send (.userauthBanner ms l)) →
    (∃ i : Nat, i < j ∧ t[i]? = some (Ev.send (.serviceAccept serviceUserauth))) ∧
    ∀ i : Nat, t[i]? = some (Ev.send .userauthSuccess) → j < i

/-! ## RFC 4253 §10 service requests over the server's trace -/

def serviceRequestsOf (ms : List Msg) : List Bytes :=
  ms.filterMap (fun m => match m with | .serviceRequest n => some n | _ => none)

def serviceAcceptsOf (ms : List Msg) : List Bytes :=
  ms.filterMap (fun m => match m with | .serviceAccept n => some n | _ => none)

/-- The SERVICE_REQUESTs the server processed, with their positions. -/
def serviceRequestsRecv (t : Trace) : List (Nat × Bytes) :=
  (indexed t).filterMap (fun (i, e) => match e with
    | .recv _ (.serviceRequest n) .processed => some (i, n)
    | _ => none)

/-- RFC 4253 §10: "If the server rejects the service request, it SHOULD send
an appropriate SSH_MSG_DISCONNECT message and MUST disconnect. ... If the
server supports the service (and permits the client to use it), it MUST
respond with" SERVICE_ACCEPT carrying the same service name. `supported` is
"supports the service (and permits the client to use it)". The k-th
SERVICE_ACCEPT the server sends answers the k-th request it processed, comes
after it, and names that same, supported service; after a request it
rejects, the server sends nothing but DISCONNECT. That the reply (or the
disconnect) is sent at all is an obligation (`serviceObligation`). -/
def ServiceTraceOk (supported : Bytes → Bool) (t : Trace) : Prop :=
  (∀ (j : Nat) name, t[j]? = some (Ev.send (.serviceAccept name)) →
    ∃ i, (serviceRequestsRecv t)[(serviceAcceptsOf (sentMsgs (t.take j))).length]? = some (i, name) ∧
      i < j ∧ supported name = true) ∧
  (∀ i name, (i, name) ∈ serviceRequestsRecv t → supported name = false →
    ∀ (j : Nat) m, i < j → t[j]? = some (Ev.send m) → isDisconnectMsg m = true)

/-- RFC 4253 §10 and RFC 4252 §5.3: application messages belong to the
service requested on this connection. The client may pipeline after its
request with explicit server authentication (§7); connection messages may
follow the authentication request that will succeed (§5.1), without waiting
to receive SUCCESS. The server starts the selected service only on acceptance. -/
def ServiceUseTraceOk (side : Side) (t : Trace) : Prop :=
  ∀ i m, t[i]? = some (Ev.send m) →
    let pre := t.take i
    (50 ≤ msgNum m ∧ msgNum m ≤ 79 →
      if side = .client then Msg.serviceRequest serviceUserauth ∈ sentMsgs pre
      else Msg.serviceAccept serviceUserauth ∈ sentMsgs pre) ∧
    (80 ≤ msgNum m ∧ msgNum m ≤ 127 →
      if side = .client then
        Msg.serviceRequest serviceConnection ∈ sentMsgs pre ∨
        ∃ u a, Msg.userauthRequest u serviceConnection a ∈ sentMsgs pre
      else
        Msg.serviceAccept serviceConnection ∈ sentMsgs pre ∨
        ∃ p s u a h, successRequestPos pre = some p ∧
          pre[p]? = some (Ev.recv s (.userauthRequest u serviceConnection a) h))

/-! ## RFC 4254 connection protocol rules -/

/-- RFC 4254 §4: "The recipient will respond to this message with
SSH_MSG_REQUEST_SUCCESS or SSH_MSG_REQUEST_FAILURE if 'want reply' is TRUE";
"If the recipient does not recognize or support the request, it simply
responds with SSH_MSG_REQUEST_FAILURE"; "replies to SSH_MSG_GLOBAL_REQUESTS
MUST be sent in the same order as the corresponding request messages". The
k-th reply sent answers the k-th processed request with want reply TRUE. -/
def wantReplyGlobals (received : List Msg) : List GlobalReq :=
  received.filterMap (fun m => match m with
    | .globalRequest true r => some r
    | _ => none)

def globalReplies (sent : List Msg) : List Msg :=
  sent.filter (fun m => match m with | .requestSuccess _ | .requestFailure => true | _ => false)

/-- The reply's content: tcpip-forward with port 0 is answered on success with
"uint32 port that was bound on the server", where "the server allocates the
next available unprivileged port number" (1024-65535, see the header);
otherwise "there is no response-specific data" for the two forwarding
requests. -/
def GlobalReplyContentOk (supported : GlobalReq → Bool) (r : GlobalReq) : Msg → Prop
  | .requestFailure => True
  | .requestSuccess d =>
    supported r ∧
    match r with
    | .tcpipForward _ 0 => ∃ p : UInt32, d = encU32 p ∧ 1024 ≤ p.toNat ∧ p.toNat ≤ 65535
    | .tcpipForward _ _ => d = []
    | .cancelTcpipForward _ _ => d = []
    | .other _ _ => True
  | _ => False

def GlobalRepliesOk (supported : GlobalReq → Bool) (received sent : List Msg) : Prop :=
  (globalReplies sent).length ≤ (wantReplyGlobals received).length ∧
  ∀ (i : Nat) r m, (wantReplyGlobals received)[i]? = some r → (globalReplies sent)[i]? = some m →
    GlobalReplyContentOk supported r m

/-- Over a party's trace: at every point the replies sent so far follow
`GlobalRepliesOk` for the requests processed so far, so a reply never
precedes its request. That each is sent is `globalObligation`. -/
def GlobalRepliesTraceOk (supported : GlobalReq → Bool) (t : Trace) : Prop :=
  ∀ n, n ≤ t.length → GlobalRepliesOk supported (processedMsgs (t.take n)) (sentMsgs (t.take n))

/-- The recipient channel a message names. -/
def chanRecipient : Msg → Option UInt32
  | .channelOpenConfirmation r .. => some r
  | .channelOpenFailure r .. => some r
  | .channelWindowAdjust r _ => some r
  | .channelData r _ => some r
  | .channelExtendedData r .. => some r
  | .channelEof r => some r
  | .channelClose r => some r
  | .channelRequest r .. => some r
  | .channelSuccess r => some r
  | .channelFailure r => some r
  | _ => none

def isOpenReply : Msg → Bool
  | .channelOpenConfirmation .. => true
  | .channelOpenFailure .. => true
  | _ => false

def isDataMsg : Msg → Bool
  | .channelData .. => true
  | .channelExtendedData .. => true
  | _ => false

/-- Bytes of channel data a message carries (§5.2: extended data "consumes
the same window as ordinary data"). -/
def dataLen : Msg → Nat
  | .channelData _ d => d.length
  | .channelExtendedData _ _ d => d.length
  | _ => 0

/-- What this party's trace says about forwarding it asked for (RFC 4254
§6.3.2, §7.2): whether it sent an x11-req, and the ports of the tcpip-forward
requests it sent (a nonzero port, or for port 0 the port bound in the
server's success reply, §7.1). -/
structure ForwardState where
  x11Requested : Bool
  forwardedPorts : List UInt32

def boundPorts (t : Trace) : List UInt32 :=
  ((wantReplyGlobals (sentMsgs t)).zip (globalReplies (processedMsgs t))).filterMap (fun (r, m) =>
    match r, m with
    | .tcpipForward _ 0, .requestSuccess d => if d.length = 4 then some (UInt32.ofNat (beVal d)) else none
    | _, _ => none)

def forwardStateOf (t : Trace) : ForwardState where
  x11Requested := (sentMsgs t).any (fun m => match m with
    | .channelRequest _ _ (.x11Req ..) => true
    | _ => false)
  forwardedPorts := (sentMsgs t).filterMap (fun m => match m with
      | .globalRequest _ (.tcpipForward _ p) => if p = 0 then none else some p
      | _ => none) ++ boundPorts t

/-- RFC 4254 §5.1, §6.3.2, §7.2 rules on the reply to a CHANNEL_OPEN with
sender channel `sender`:
* "The remote side then decides whether it can open the channel, and responds
  with either SSH_MSG_CHANNEL_OPEN_CONFIRMATION or
  SSH_MSG_CHANNEL_OPEN_FAILURE";
* the confirmation's 'recipient channel' "is the channel number given in the
  original open request", and so is the failure's;
* standard channel types define no type-specific confirmation data;
* "Implementations MUST reject any X11 channel open requests if they have
  not requested X11 forwarding";
* forwarded-tcpip: "Implementations MUST reject these messages unless they
  have previously requested a remote TCP/IP port forwarding with the given
  port number";
* a channel type the recipient does not understand: "the 'reason code' MUST
  be 0x00000003". -/
def OpenReplyOk (known : Bytes → Bool) (fs : ForwardState) (sender : UInt32) (t : ChanType) : Msg → Prop
  | .channelOpenConfirmation r _ _ _ d =>
    r = sender ∧ (match t with | .other _ _ => True | _ => d = []) ∧
    (match t with
     | .x11 .. => fs.x11Requested = true
     | .forwardedTcpip _ p _ _ => p ∈ fs.forwardedPorts
     | .other name _ => known name = true
     | _ => True)
  | .channelOpenFailure r c _ _ =>
    r = sender ∧
    (0xFE000000 ≤ c ∧ c < 0xFF000000 → (chanTypeName t).contains 64 = true) ∧
    (match t with
     | .other name _ => known name = false → c = SSH_OPEN_UNKNOWN_CHANNEL_TYPE
     | _ => True)
  | _ => False

/-- Over a party's trace: each OPEN_CONFIRMATION or OPEN_FAILURE it sends
answers a CHANNEL_OPEN it processed earlier with that sender channel and not
yet answered, and follows `OpenReplyOk` for what this party had requested by
then. That each open is answered is `openObligation`. -/
def OpenRepliesTraceOk (known : Bytes → Bool) (t : Trace) : Prop :=
  ∀ (j : Nat) m r, t[j]? = some (Ev.send m) → isOpenReply m = true → chanRecipient m = some r →
    ∃ i s w mp ty, i < j ∧ t[i]? = some (Ev.recv s (.channelOpen r w mp ty) .processed) ∧
      (∀ k m', i < k → k < j → t[k]? = some (Ev.send m') → isOpenReply m' = true →
        chanRecipient m' ≠ some r) ∧
      OpenReplyOk known (forwardStateOf (t.take i)) r ty m

/-- One channel from one party's view: its local number `c`, the peer's
number `pc`, the trace position `b` at which it became open, and the window
and maximum packet size each side advertised (RFC 4254 §5.1). -/
structure ChanInfo where
  c : UInt32
  pc : UInt32
  b : Nat
  sendWin0 : UInt32
  peerMax : UInt32
  ownWin0 : UInt32
  ownMax : UInt32
  deriving DecidableEq, Repr

/-- RFC 4254 §5.1: the channel became open at `b`: this party sent
CHANNEL_OPEN with sender channel c (its latest open with that number) and at
`b` processed the confirmation with recipient c and sender pc; or it
processed CHANNEL_OPEN with sender channel pc (the latest with that number)
and at `b` sent the confirmation with recipient pc and sender c. The
'initial window size' and 'maximum packet size' of each message are the
advertising side's. -/
def ChannelAt (t : Trace) (ci : ChanInfo) : Prop :=
  (∃ i ty s h d, i < ci.b ∧
    t[i]? = some (Ev.send (.channelOpen ci.c ci.ownWin0 ci.ownMax ty)) ∧
    (∀ i' w' m' ty', i < i' → i' < ci.b → t[i']? ≠ some (Ev.send (.channelOpen ci.c w' m' ty'))) ∧
    t[ci.b]? = some (Ev.recv s (.channelOpenConfirmation ci.c ci.pc ci.sendWin0 ci.peerMax d) h) ∧
    h = Handling.processed) ∨
  (∃ i ty s h d, i < ci.b ∧
    t[i]? = some (Ev.recv s (.channelOpen ci.pc ci.sendWin0 ci.peerMax ty) h) ∧ h = Handling.processed ∧
    (∀ i' s' w' m' ty' h', i < i' → i' < ci.b →
      t[i']? ≠ some (Ev.recv s' (.channelOpen ci.pc w' m' ty') h')) ∧
    t[ci.b]? = some (Ev.send (.channelOpenConfirmation ci.pc ci.c ci.ownWin0 ci.ownMax d)))

/-- The events of a channel's life: up to and including the point where this
party has both sent and received CHANNEL_CLOSE (§5.3: then "the party may
reuse the channel number"). -/
def untilClosed (c pc : UInt32) : Bool → Bool → List Ev → List Ev
  | _, _, [] => []
  | sent, recvd, e :: r =>
    let sent' := sent || e == Ev.send (.channelClose pc)
    let recvd' := recvd || (match e with | .recv _ (.channelClose x) _ => x == c | _ => false)
    if sent' && recvd' then [e] else e :: untilClosed c pc sent' recvd' r

def chanLife (t : Trace) (c pc : UInt32) (b : Nat) : List Ev := untilClosed c pc false false (t.drop (b + 1))

/-- The position just after a channel's life. -/
def lifeEnd (t : Trace) (ci : ChanInfo) : Nat := ci.b + 1 + (chanLife t ci.c ci.pc ci.b).length

/-- The channel is open for this party at position j. -/
def ChanOpenAt (t : Trace) (ci : ChanInfo) (j : Nat) : Prop :=
  ChannelAt t ci ∧ ci.b < j ∧ j < lifeEnd t ci

/-- The channel's events before position j. -/
def lifeBefore (t : Trace) (ci : ChanInfo) (j : Nat) : List Ev := (t.take j).drop (ci.b + 1)

/-- RFC 4254 §5.2, the peer's window as this party sees it before position
j: the window the peer advertised, "incremented" by every WINDOW_ADJUST this
party processed, and "decremented by the amount of data sent". -/
def sendWindowAt (t : Trace) (ci : ChanInfo) (j : Nat) : Int :=
  Int.ofNat ci.sendWin0.toNat +
  Int.ofNat ((lifeBefore t ci j).filterMap (fun e => match e with
      | .recv _ (.channelWindowAdjust r k) .processed => if r = ci.c then some k.toNat else none
      | _ => none)).sum -
  Int.ofNat ((lifeBefore t ci j).filterMap (fun e => match e with
      | .send m => if chanRecipient m = some ci.pc then some (dataLen m) else none
      | _ => none)).sum

/-- This party's own window before position j: what it advertised, plus the
WINDOW_ADJUSTs it sent, minus the data it received. -/
def recvWindowAt (t : Trace) (ci : ChanInfo) (j : Nat) : Int :=
  Int.ofNat ci.ownWin0.toNat +
  Int.ofNat ((lifeBefore t ci j).filterMap (fun e => match e with
      | .send (.channelWindowAdjust r k) => if r = ci.pc then some k.toNat else none
      | _ => none)).sum -
  Int.ofNat ((lifeBefore t ci j).filterMap (fun e => match e with
      | .recv _ m _ => if chanRecipient m = some ci.c then some (dataLen m) else none
      | _ => none)).sum

/-- RFC 4254 §5.1-§5.3, what a party sends on a channel. Every message that
names a recipient channel, other than the replies to CHANNEL_OPEN
(`OpenRepliesTraceOk`), goes to a channel that is open for this party.
"No data may be sent to a channel until a message is received to indicate
that window space is available"; "The maximum amount of data allowed is
determined by the maximum packet size for the channel, and the current window
size, whichever is smaller"; no data after this party's EOF or CLOSE on the
channel (see the header); "The window MUST NOT be increased above 2^32 - 1
bytes". -/
def ChanSendOk (t : Trace) : Prop :=
  ∀ (j : Nat) m r, t[j]? = some (Ev.send m) → chanRecipient m = some r → isOpenReply m = false →
    ∃ ci, ChanOpenAt t ci j ∧ ci.pc = r ∧
      (isDataMsg m = true →
        (dataLen m : Int) ≤ sendWindowAt t ci j ∧ dataLen m ≤ ci.peerMax.toNat ∧
        ∀ e ∈ lifeBefore t ci j, e ≠ Ev.send (.channelEof ci.pc) ∧ e ≠ Ev.send (.channelClose ci.pc)) ∧
      (∀ k, m = .channelWindowAdjust r k → recvWindowAt t ci j + k.toNat ≤ 2 ^ 32 - 1)

/-- An open this party sent with sender channel c is still awaiting its
reply at position j. -/
def openPendingSent (t : Trace) (c : UInt32) (j : Nat) : Prop :=
  ∃ i w mp ty, i < j ∧ t[i]? = some (Ev.send (.channelOpen c w mp ty)) ∧
    ∀ k s m h, i < k → k < j → t[k]? = some (Ev.recv s m h) → chanRecipient m = some c →
      isOpenReply m = false

/-- The local channel number a message allocates. -/
def localNumberOf : Msg → Option UInt32
  | .channelOpen c .. => some c
  | .channelOpenConfirmation _ c .. => some c
  | _ => none

/-- RFC 4254 §5.1: "it allocates a local number for the channel"; §5.3: "The
channel is considered closed for a party when it has both sent and received
SSH_MSG_CHANNEL_CLOSE, and the party may then reuse the channel number". A
number is not reused while a channel with it is open for this party, or
while an open with it awaits its reply. -/
def ChanNumberOk (t : Trace) : Prop :=
  ∀ (j : Nat) m c, t[j]? = some (Ev.send m) → localNumberOf m = some c →
    (∀ ci, ChanOpenAt t ci j → ci.c ≠ c) ∧ ¬ openPendingSent t c j

/-- RFC 4254 §5.4: replies to channel requests on one channel. "If 'want
reply' is FALSE, no response will be sent"; otherwise SUCCESS, FAILURE or a
request-specific continuation; "If the request is not recognized or is not
supported for the channel, SSH_MSG_CHANNEL_FAILURE is returned"; replies on
one channel come in request order. -/
def wantReplyChanReqs (received : List Msg) : List ChanReq :=
  received.filterMap (fun m => match m with
    | .channelRequest _ true q => some q
    | _ => none)

def chanReplies (sent : List Msg) : List Msg :=
  sent.filter (fun m => match m with | .channelSuccess _ | .channelFailure _ => true | _ => false)

def ChanRepliesOk (supported : ChanReq → Bool) (received sent : List Msg) : Prop :=
  (chanReplies sent).length ≤ (wantReplyChanReqs received).length ∧
  ∀ (i : Nat) q m, (wantReplyChanReqs received)[i]? = some q → (chanReplies sent)[i]? = some m →
    (∀ r, m = Msg.channelSuccess r → supported q)

/-- The requests processed on the channel and the SUCCESS / FAILURE replies
sent on it, among some of its events. -/
def chanRequestsIn (es : List Ev) (c : UInt32) : List Msg :=
  (processedMsgs es).filter (fun m => match m with | .channelRequest r _ _ => r == c | _ => false)

def chanRepliesIn (es : List Ev) (pc : UInt32) : List Msg :=
  (sentMsgs es).filter (fun m => match m with
    | .channelSuccess r | .channelFailure r => r == pc
    | _ => false)

def chanCloseIn (es : List Ev) (c pc : UInt32) : Bool :=
  es.any (fun e => match e with
    | .send (.channelClose r) => r == pc
    | .recv _ (.channelClose r) _ => r == c
    | _ => false)

/-- Over a party's trace, for every channel: at every point the replies sent
on it so far follow `ChanRepliesOk` for the requests processed on it so far.
That each is sent is `chanRequestObligation`. -/
def ChanRepliesTraceOk (supported : ChanReq → Bool) (t : Trace) : Prop :=
  ∀ ci, ChannelAt t ci → ∀ n, ci.b < n → n ≤ t.length →
    ChanRepliesOk supported (chanRequestsIn (chanLife (t.take n) ci.c ci.pc ci.b) ci.c)
      (chanRepliesIn (chanLife (t.take n) ci.c ci.pc ci.b) ci.pc)

/-- RFC 4254 §6.5: the three program-start requests. -/
def isProgramReq : ChanReq → Bool
  | .shell | .exec _ | .subsystem _ => true
  | _ => false

def AtMostOneProgram (received sent : List Msg) : Prop :=
  (((wantReplyChanReqs received).zip (chanReplies sent)).filter (fun (q, m) =>
    isProgramReq q && match m with | .channelSuccess _ => true | _ => false)).length ≤ 1

/-- RFC 4254 §6.5 projected onto wire acknowledgements. The full rule,
including silent starts, is `ProgramOutcomesOk`. Kept as a wire-level helper. -/
def AtMostOneProgramTraceOk (t : Trace) : Prop :=
  ∀ ci, ChannelAt t ci →
    AtMostOneProgram (chanRequestsIn (chanLife t ci.c ci.pc ci.b) ci.c)
      (chanRepliesIn (chanLife t ci.c ci.pc ci.b) ci.pc)

/-- RFC 4254 §5.1, §5.4: the type belongs to the channel incarnation,
including when a number has been reused after both CLOSE messages. -/
def channelTypeAt (t : Trace) (ci : ChanInfo) : Option ChanType :=
  match t[ci.b]? with
  | some (.recv _ (.channelOpenConfirmation ..) .processed) =>
    ((sentMsgs (t.take ci.b)).filterMap (fun m => match m with
      | .channelOpen c _ _ ty => if c = ci.c then some ty else none
      | _ => none)).getLast?
  | some (.send (.channelOpenConfirmation ..)) =>
    ((processedMsgs (t.take ci.b)).filterMap (fun m => match m with
      | .channelOpen pc _ _ ty => if pc = ci.pc then some ty else none
      | _ => none)).getLast?
  | _ => none

/-- RFC 4254 §6.8: client and server in the session rules mean the session
originator and its peer, independently of their transport roles. -/
def originatedSession (t : Trace) (ci : ChanInfo) : Bool :=
  match t[ci.b]? with
  | some (.recv _ (.channelOpenConfirmation ..) .processed) => true
  | _ => false

/-- RFC 4254 §6.2, §6.7: an effective terminal dimension records its unit,
so a character dimension cannot accidentally be interpreted as pixels. -/
inductive TerminalDimension where
  | characters (value : UInt32)
  | pixels (value : UInt32)
  deriving DecidableEq, Repr

/-- RFC 4254 §6.2: zero dimensions do not change the previous value;
nonzero character dimensions take precedence over pixel dimensions. -/
def terminalDimension (old : Option TerminalDimension) (cells pixels : UInt32) : Option TerminalDimension :=
  if cells != 0 then some (.characters cells)
  else if pixels != 0 then some (.pixels pixels)
  else old

/-- RFC 4254 §6.2, §6.7: terminal width and height, initially unspecified. -/
abbrev TerminalSize := Option TerminalDimension × Option TerminalDimension

/-- RFC 4254 §6.2, §6.7: the informational size after accepting a size request. -/
def terminalSizeAfter (old : TerminalSize) : ChanReq → TerminalSize
  | .ptyReq _ c r w h _ | .windowChange c r w h =>
    (terminalDimension old.1 c w, terminalDimension old.2 r h)
  | _ => old

/-- RFC 4254 §6.2: zero is ignored and character dimensions override pixels. -/
example : terminalDimension (some (.pixels 640)) 0 0 = some (.pixels 640) ∧
    terminalDimension (some (.pixels 640)) 80 1024 = some (.characters 80) := by decide

/-- RFC 4254 §5.4, §6.5: actual request outcomes, including requests with no
reply. They describe whether the requested action succeeded, not merely
whether a reply packet was emitted. Every processed request has one outcome. -/
def ChannelOutcomesOk (supported : ChanReq → Bool) (authorized : ChanReq → Bool)
    (t : Trace) (outcomes : List (Nat × Bool)) : Prop :=
  outcomes.map Prod.fst = (indexed t).filterMap (fun (i, e) => match e with
    | .recv _ (.channelRequest ..) .processed => some i
    | _ => none) ∧
  (∀ i ok, (i, ok) ∈ outcomes → ∀ s c w q,
    t[i]? = some (Ev.recv s (.channelRequest c w q) .processed) →
    (ok = true → supported q = true ∧
      (isProgramReq q = true → authorized q = true)) ∧
    ∀ ci, ChanOpenAt t ci i → ci.c = c →
      ∀ j reply, (chanRepliesIn (chanLife t ci.c ci.pc ci.b) ci.pc)[j]? = some reply →
        j = (wantReplyChanReqs (chanRequestsIn ((t.take i).drop (ci.b + 1)) ci.c)).length →
        w = true → (reply = .channelSuccess ci.pc ↔ ok = true))

/-- RFC 4254 §6.5: at most one actual shell, exec or subsystem start,
whether or not the originator requested acknowledgement. -/
def ProgramOutcomesOk (t : Trace) (outcomes : List (Nat × Bool)) : Prop :=
  ∀ ci, ChannelAt t ci →
    (outcomes.filter (fun (i, ok) => ok && ci.b < i && i < lifeEnd t ci &&
      match t[i]? with
      | some (.recv _ (.channelRequest c _ q) .processed) => c == ci.c && isProgramReq q
      | _ => false)).length ≤ 1

/-- RFC 4254 §6.2, §6.7: the observed terminal metadata at each trace
boundary changes only for a successful size request on that channel. -/
def TerminalTraceOk (t : Trace) (outcomes : List (Nat × Bool))
    (sizes : Nat → UInt32 → TerminalSize) : Prop :=
  ∀ ci, ChannelAt t ci → ∀ i, ci.b < i → i < lifeEnd t ci →
    sizes (i + 1) ci.c =
      match t[i]? with
      | some (.recv _ (.channelRequest c _ q) .processed) =>
        if c = ci.c ∧ (i, true) ∈ outcomes then terminalSizeAfter (sizes i ci.c) q
        else sizes i ci.c
      | _ => sizes i ci.c

/-- RFC 4254 §6.2, §6.5, §6.8-§6.10: permitted ignoring of session
requests and notifications. The role here is the session role, not the
transport role. A signal can be ignored by a system without signals. -/
def SessionIgnorable (t : Trace) (i : Nat) (m : Msg) : Prop :=
  ∃ ci r w q, ChanOpenAt t ci i ∧ ci.c = r ∧ channelTypeAt t ci = some .session ∧
    m = .channelRequest r w q ∧ w = false ∧
    ((match q with | .signal _ => True | _ => False) ∨
      (originatedSession t ci = true ∧
        (match q with
         | .ptyReq .. | .shell | .exec _ | .subsystem _ | .xonXoff _ |
           .exitStatus _ | .exitSignal .. => True
         | _ => False)))

/-- RFC 4254 §7.1: bind addresses carry these distinct listener scopes.
An ordinary address or domain name is resolved by the host network layer. -/
inductive BindScope where
  | allFamilies | allIpv4 | allIpv6 | loopbackFamilies | loopbackIpv4 | loopbackIpv6
  | host (address : Bytes)
  deriving DecidableEq, Repr

/-- RFC 4254 §7.1: the special bind address strings and their meanings. -/
def bindScope (address : Bytes) : BindScope :=
  if address = [] then .allFamilies
  else if address = nm "0.0.0.0" then .allIpv4
  else if address = nm "::" then .allIpv6
  else if address = nm "localhost" then .loopbackFamilies
  else if address = nm "127.0.0.1" then .loopbackIpv4
  else if address = nm "::1" then .loopbackIpv6
  else .host address

/-- RFC 4254 §4, §7.1: the observed result of each global request, and
the actual bound port for successful forwarding. A no-reply request still
has an outcome and changes listener state when it succeeds. -/
structure GlobalOutcome where
  pos : Nat
  succeeded : Bool
  boundPort : UInt32
  /-- RFC 4254 §7.1: actual listener scope installed by the request. -/
  scope : BindScope := .allFamilies
  deriving DecidableEq, Repr

/-- RFC 4254 §4, §7.1: every processed request has one actual outcome;
acknowledgements agree with those outcomes and with the actual bound port.
Dynamic allocation uses an available unprivileged TCP port. Availability is
an observation of the host network at the time the request is handled. -/
def GlobalOutcomesOk (supported : GlobalReq → Bool) (portAvailable : Nat → Bytes → UInt32 → Bool)
    (t : Trace) (outcomes : List GlobalOutcome) : Prop :=
  outcomes.map GlobalOutcome.pos = (indexed t).filterMap (fun (i, e) => match e with
    | .recv _ (.globalRequest ..) .processed => some i
    | _ => none) ∧
  ∀ o ∈ outcomes, ∀ s w req, t[o.pos]? = some (Ev.recv s (.globalRequest w req) .processed) →
    (o.succeeded = true → supported req = true ∧
      match req with
      | .tcpipForward a p =>
        o.scope = bindScope a ∧
        portAvailable o.pos a o.boundPort = true ∧ o.boundPort.toNat ≤ 65535 ∧
        (if p = 0 then w = true → 1024 ≤ o.boundPort.toNat else o.boundPort = p)
      | _ => True) ∧
    (w = true → ∀ reply,
      (globalReplies (sentMsgs t))[(wantReplyGlobals (processedMsgs (t.take o.pos))).length]? = some reply →
      ((∃ data, reply = .requestSuccess data) ↔ o.succeeded = true) ∧
      (req = .tcpipForward (match req with | .tcpipForward a _ => a | _ => []) 0 →
        o.succeeded = true → reply = .requestSuccess (encU32 o.boundPort)))

/-- RFC 4254 §7.2: the numeric IPv4 value for comparing address spellings. -/
def ipv4Value (a : Bytes) : List Nat :=
  (splitOnByte 46 a).map (fun part => part.foldl (fun n b => 10 * n + (b.toNat - 48)) 0)

/-- RFC 4291 §2.2, used by RFC 4254 §7.1-§7.2: expand a validated IPv6
address to its eight sixteen-bit words, including an embedded IPv4 tail. -/
def ipv6Value (a : Bytes) : List Nat :=
  let parts := splitOnByte 58 a
  let parts := if a.head? = some 58 then parts.drop 1 else parts
  let parts := if a.getLast? = some 58 then parts.dropLast else parts
  let words := fun p =>
    if numericIpv4 p then
      let octets := ipv4Value p
      [256 * octets.getD 0 0 + octets.getD 1 0, 256 * octets.getD 2 0 + octets.getD 3 0]
    else if p.isEmpty then []
    else [p.foldl (fun n b => 16 * n +
      (if isDigit b then b.toNat - 48 else if b < 97 then b.toNat - 55 else b.toNat - 87)) 0]
  let count := ((parts.map words).map List.length).sum
  (parts.map (fun p => if p.isEmpty then List.replicate (8 - count) 0 else words p)).flatten

/-- RFC 4254 §7.1: semantic equality of numeric IP address spellings. -/
def sameAddress (a b : Bytes) : Bool :=
  (numericIpv4 a && numericIpv4 b && ipv4Value a == ipv4Value b) ||
  (numericIpv6 a && numericIpv6 b && ipv6Value a == ipv6Value b)

/-- RFC 4254 §7.1 and RFC 1034 §3.1: bind targets compare numeric addresses
by value and DNS names without
case or the optional final root dot. Distinct DNS aliases need not identify
the same listener, even if they currently resolve to the same address. -/
def sameBindAddress (a b : Bytes) : Bool :=
  let dnsName := fun (name : Bytes) =>
    (if name.getLast? = some 46 then name.dropLast else name).map
      (fun c => if 65 ≤ c && c ≤ 90 then c + 32 else c)
  a == b || sameAddress a b ||
    (validHostFqdn a && validHostFqdn b && dnsName a == dnsName b)

/-- RFC 4254 §7.1-§7.2: a successful forwarding remains active until a
successful cancellation for the same address and bound port. -/
def ActiveForward (t : Trace) (outcomes : List GlobalOutcome) (j : Nat) (port : UInt32)
    (scope : BindScope) : Prop :=
  ∃ o ∈ outcomes, ∃ s w a p, o.pos < j ∧ o.succeeded = true ∧ o.boundPort = port ∧
    o.scope = scope ∧
    t[o.pos]? = some (Ev.recv s (.globalRequest w (.tcpipForward a p)) .processed) ∧
    ¬ ∃ cancel ∈ outcomes, ∃ s' w' cancelAddress,
      o.pos < cancel.pos ∧ cancel.pos < j ∧ cancel.succeeded = true ∧
      sameBindAddress a cancelAddress = true ∧
      t[cancel.pos]? = some (Ev.recv s' (.globalRequest w' (.cancelTcpipForward cancelAddress port)) .processed)

/-- RFC 4291 §2.2 equivalent IPv6 spellings used by RFC 4254 §7.1. -/
example : sameAddress (nm "::1") (nm "0:0:0:0:0:0:0:1") = true ∧
    sameAddress (nm "::ffff:192.0.2.1") (nm "0:0:0:0:0:ffff:c000:201") = true := by decide

/-- RFC 4254 §7.1: the connected address belongs to the actual listener
scope. Only ordinary domain resolution is external; wildcard and loopback
semantics cannot be overridden by that resolver. -/
def BindScope.accepts (resolve : Bytes → List Bytes) (address : Bytes) : BindScope → Bool
  | .allFamilies => numericIpv4 address || numericIpv6 address
  | .allIpv4 => numericIpv4 address
  | .allIpv6 => numericIpv6 address
  | .loopbackFamilies =>
    (numericIpv4 address && (ipv4Value address).head? == some 127) ||
    sameAddress address (nm "::1")
  | .loopbackIpv4 => sameAddress address (nm "127.0.0.1")
  | .loopbackIpv6 => sameAddress address (nm "::1")
  | .host name =>
    if numericIpv4 name || numericIpv6 name then sameAddress address name
    else (resolve name).any (sameAddress address)

/-- RFC 4254 §7.2: outgoing forwarded channels originate from an active
remote forwarding at the connected address and port. Session closure does
not enter this condition. -/
def ForwardSendOk (resolve : Bytes → List Bytes) (t : Trace) (outcomes : List GlobalOutcome) : Prop :=
  ∀ j c w mp a p oa op, t[j]? = some (Ev.send (.channelOpen c w mp (.forwardedTcpip a p oa op))) →
    ∃ scope, ActiveForward t outcomes j p scope ∧ scope.accepts resolve a = true

/-- RFC 4254 §6.3: every outgoing X11 channel identifies the successful
request whose forwarding it uses. A single-connection grant is consumed
once; closing the session stops new opens but does not close existing X11
channels. These are actual source associations, not a fresh choice per rule. -/
def X11SendOk (t : Trace) (outcomes : List (Nat × Bool)) (origins : List (Nat × Nat)) : Prop :=
  origins.map Prod.fst = (indexed t).filterMap (fun (i, e) => match e with
    | .send (.channelOpen _ _ _ (.x11 ..)) => some i
    | _ => none) ∧
  ∀ j i, (j, i) ∈ origins → ∃ ci s w single proto cookie screen,
    i < j ∧ (i, true) ∈ outcomes ∧ ChanOpenAt t ci i ∧
    channelTypeAt t ci = some .session ∧
    t[i]? = some (Ev.recv s (.channelRequest ci.c w (.x11Req single proto cookie screen)) .processed) ∧
    ChanOpenAt t ci j ∧
    (single = true → (origins.filter (fun pair => pair.2 = i)).length ≤ 1)

/-- The smallest transport packet (RFC 4253 §6) for a payload of
`payloadLen` bytes under framing `f`: at least four bytes of padding, total
a multiple of the alignment and at least 16 or the block size, plus the MAC. -/
def minPacketTotal (f : Framing) (payloadLen : Nat) : Nat :=
  let base := max (5 + payloadLen + 4) (max 16 f.blockSize)
  (base + f.align - 1) / f.align * f.align + f.macLen

/-- RFC 4253 §6.2: a valid compression history starts with a fresh context
and each compressed payload continues the preceding history. -/
def CompressionHistoryOk (P : Prims) (z : CompAlg) (inputs outputs : List Bytes) : Prop :=
  inputs.length = outputs.length ∧ ∀ i input output,
    inputs[i]? = some input → outputs[i]? = some output →
    CompressOk P z (inputs.take i) (outputs.take i) input output

/-- RFC 4254 §5.2 and RFC 4253 §6-§6.2: every data message allowed by the
advertised maximum can be carried within the receive transport's limits,
under every valid prior compression context. Padding and compressed bytes
are RFC-allowed choices; no particular compressor or guessed expansion
bound is imposed. Both ordinary and extended data include their SSH field
overhead. The sender's actual encoding must separately fit its own and its
peer's transport limits in `ConnOk`. -/
def MaxPacketAdvertOk (P : Prims) (L : Limits) (s : EpochState) (maxPacket : Nat) : Prop :=
  13 + maxPacket ≤ L.payload ∧
  ∀ inputs outputs, CompressionHistoryOk P s.comp inputs outputs →
    ∀ (recipient code : UInt32) data, data.length ≤ maxPacket →
      ∀ m ∈ [Msg.channelData recipient data, Msg.channelExtendedData recipient code data],
        ∃ compressed unenc mac,
          CompressOk P s.comp inputs outputs (encodeMsg m) compressed ∧
          SendPacket (s.framing P) L.total (seqNo inputs.length) compressed unenc mac

def advertisedMax : Msg → Option UInt32
  | .channelOpen _ _ mp _ => some mp
  | .channelOpenConfirmation _ _ _ mp _ => some mp
  | _ => none

/-! ## RFC 4253 §7-§9 over a party's trace: key exchanges -/

def isKexinitMsg : Msg → Bool
  | .kexinit _ => true
  | _ => false

def isNewkeysMsg : Msg → Bool
  | .newkeys => true
  | _ => false

def kexinitOf : Msg → Option KexInit
  | .kexinit k => some k
  | _ => none

def sendPositions (t : Trace) (p : Msg → Bool) : List Nat :=
  (indexed t).filterMap (fun (i, e) => match e with
    | .send m => if p m then some i else none
    | _ => none)

def recvPositions (t : Trace) (p : Msg → Bool) : List Nat :=
  (indexed t).filterMap (fun (i, e) => match e with
    | .recv _ m _ => if p m then some i else none
    | _ => none)

/-- Key exchange k (from 0) pairs this party's k-th KEXINIT with the peer's
k-th KEXINIT: each side sends one KEXINIT per exchange (§7.1: "further
SSH_MSG_KEXINIT messages MUST NOT be sent"), and "roles MUST NOT be changed"
(§9), so the client's KEXINIT is always I_C. -/
def ownKexinit (t : Trace) (k : Nat) : Option KexInit := ((sentMsgs t).filterMap kexinitOf)[k]?

def peerKexinit (t : Trace) (k : Nat) : Option (Nat × KexInit) :=
  ((recvSeqMsgs t).filterMap (fun (s, m) => (kexinitOf m).map (fun ki => (s, ki))))[k]?

/-- This party's window in exchange k: from its k-th KEXINIT to its k-th
NEWKEYS, or the end of the trace. -/
def ownWindow (t : Trace) (k : Nat) : Option (Nat × Nat) :=
  ((sendPositions t isKexinitMsg)[k]?).map (fun s => (s, ((sendPositions t isNewkeysMsg)[k]?).getD t.length))

/-- The peer's window in exchange k, in receive order. -/
def peerWindow (t : Trace) (k : Nat) : Option (Nat × Nat) :=
  ((recvPositions t isKexinitMsg)[k]?).map (fun s => (s, ((recvPositions t isNewkeysMsg)[k]?).getD t.length))

/-- The client's and the server's KEXINIT of exchange k. -/
def kexPairMsgs (side : Side) (t : Trace) (k : Nat) : Option (KexInit × KexInit) := do
  let o ← ownKexinit t k
  let (_, p) ← peerKexinit t k
  pure (if side = .client then (o, p) else (p, o))

def negAt (side : Side) (t : Trace) (k : Nat) : Option (Except NegotiationFailure Negotiated) :=
  (kexPairMsgs side t k).map (fun (c, s) => negotiate rfcCaps c s)

/-- The position at which both KEXINITs of exchange k are in the trace. -/
def pairKnownAt (t : Trace) (k : Nat) : Option Nat := do
  let (a, _) ← ownWindow t k
  let (b, _) ← peerWindow t k
  pure (max a b)

def nextSend (t : Trace) (j : Nat) : Option (Nat × Msg) :=
  (indexed t).findSome? (fun (i, e) => match e with
    | .send m => if j < i then some (i, m) else none
    | _ => none)

def nextRecv (t : Trace) (j : Nat) : Option (Nat × Msg × Handling) :=
  (indexed t).findSome? (fun (i, e) => match e with
    | .recv _ m h => if j < i then some (i, m, h) else none
    | _ => none)

def kexKind (kex : Bytes) : KexMethodCtx := if (dhGroupOf kex).isSome then .dh else .other

/-- §7.1 "The first algorithm in each name-list MUST be the preferred
(guessed) algorithm"; a guessed packet is the first message of that
algorithm that this side sends. Under the DH methods that is the client's
KEXDH_INIT with e = g^x mod p (§8 step 1); the server sends nothing first,
so it has no guessed packet. The first messages of other methods are
outside this spec. -/
def GuessPacketOk (side : Side) (preferred : Option Bytes) (m : Msg) : Prop :=
  match preferred.bind dhGroupOf with
  | some G => side = .client ∧ ∃ x e, m = .kexdhInit e ∧ ClientDhOk G x e
  | none => isKexMethodSpecific (msgNum m) = true

/-- §7.1 first_kex_packet_follows: "If a guessed packet will be sent, this
MUST be TRUE. If no guessed packet will be sent, this MUST be FALSE." TRUE:
the next message this party sends after its KEXINIT is the guessed packet.
FALSE: in this exchange it sends no key exchange method message (30-49)
before it has received the peer's KEXINIT, so nothing it sends is a guess. -/
def OwnGuessOk (side : Side) (t : Trace) (k : Nat) : Prop :=
  ∀ w ko, ownWindow t k = some w → ownKexinit t k = some ko →
    if ko.firstKexFollows then
      ∀ j m, nextSend t w.1 = some (j, m) →
        isDisconnectMsg m = true ∨ GuessPacketOk side ko.kexAlgs.head? m
    else
      ∀ j m, w.1 < j → j < w.2 → t[j]? = some (Ev.send m) → isKexMethodSpecific (msgNum m) = true →
        ∃ p, ((peerWindow t k).map Prod.fst) = some p ∧ p < j

/-- §7.1: "If the other party's guess was wrong, and this field was TRUE, the
next packet MUST be silently ignored, and both sides MUST then act as
determined by the negotiated key exchange method. If the guess was right, key
exchange MUST continue using the guessed packet." The next packet is the
next message this party receives after the peer's KEXINIT. -/
def PeerGuessOk (side : Side) (t : Trace) (k : Nat) : Prop :=
  ∀ w sq kp cs i m h, peerWindow t k = some w → peerKexinit t k = some (sq, kp) →
    kexPairMsgs side t k = some cs → kp.firstKexFollows = true →
    nextRecv t w.1 = some (i, m, h) →
    (guessWrong rfcCaps cs.1 cs.2 = true → h = Handling.ignored) ∧
    (guessWrong rfcCaps cs.1 cs.2 = false → h ≠ Handling.ignored)

/-- Position i holds the packet that follows a wrong guess. -/
def wrongGuessAt (side : Side) (t : Trace) (i : Nat) : Bool :=
  (List.range t.length).any (fun k =>
    match peerWindow t k, peerKexinit t k, kexPairMsgs side t k with
    | some w, some (_, kp), some (c, s) =>
      kp.firstKexFollows && guessWrong rfcCaps c s && ((nextRecv t w.1).map (·.1) == some i)
    | _, _, _ => false)

/-- Whether the next incoming packet is owed unconditional discard. -/
def wrongGuessPending (side : Side) (t : Trace) : Bool :=
  (List.range t.length).any (fun k =>
    match peerWindow t k, peerKexinit t k, kexPairMsgs side t k with
    | some w, some (_, kp), some (c, s) =>
      kp.firstKexFollows && guessWrong rfcCaps c s && (nextRecv t w.1).isNone
    | _, _, _ => false)

/-- See the header: key exchange method messages in the peer's window, and
the packet after a guessing KEXINIT, are processed only after this party has
sent its own KEXINIT of that exchange. -/
def KexOrderOk (t : Trace) : Prop :=
  ∀ k w i s m h, peerWindow t k = some w → w.1 < i → i < w.2 → t[i]? = some (Ev.recv s m h) →
    (isKexMethodSpecific (msgNum m) = true ∨
      ((nextRecv t w.1).map (·.1) = some i ∧
        ∃ sq kp, peerKexinit t k = some (sq, kp) ∧ kp.firstKexFollows = true)) →
    ∃ a b, ownWindow t k = some (a, b) ∧ a < i

/-- §7.1: "If no algorithm satisfying all these conditions can be found, the
connection fails, and both sides MUST disconnect", and for every other
category "If there is no such algorithm, both sides MUST disconnect". Once
both KEXINITs are known and negotiation fails, this party processes nothing
more and sends nothing but DISCONNECT. The DISCONNECT itself is owed
(`negotiationObligation`). -/
def NegotiationFailOk (side : Side) (t : Trace) (k : Nat) : Prop :=
  ∀ p f, pairKnownAt t k = some p → negAt side t k = some (.error f) →
    ∀ j, p < j → j < t.length → isClosingAt t j = true

def kexdhInitsOf (l : List (Nat × Msg)) : List (Nat × Int) :=
  l.filterMap (fun (i, m) => match m with | .kexdhInit e => some (i, e) | _ => none)

/-- The messages this party sent strictly inside window `w`. -/
def sentIn (t : Trace) (w : Nat × Nat) : List (Nat × Msg) :=
  (indexed t).filterMap (fun (i, e) => match e with
    | .send m => if w.1 < i ∧ i < w.2 then some (i, m) else none
    | _ => none)

def processedInitsIn (t : Trace) (w : Nat × Nat) : List (Nat × Int) :=
  (indexed t).filterMap (fun (i, e) => match e with
    | .recv _ (.kexdhInit x) .processed => if w.1 < i ∧ i < w.2 then some (i, x) else none
    | _ => none)

def processedRepliesIn (t : Trace) (w : Nat × Nat) : List (Nat × Bytes × Int × Bytes) :=
  (indexed t).filterMap (fun (i, e) => match e with
    | .recv _ (.kexdhReply ks f sg) .processed => if w.1 < i ∧ i < w.2 then some (i, ks, f, sg) else none
    | _ => none)

def sentRepliesIn (t : Trace) (w : Nat × Nat) : List (Nat × Bytes × Int × Bytes) :=
  (sentIn t w).filterMap (fun (i, m) => match m with
    | .kexdhReply ks f sg => some (i, ks, f, sg)
    | _ => none)

def ownGuessWrong (side : Side) (t : Trace) (k : Nat) : Bool :=
  match ownKexinit t k, kexPairMsgs side t k with
  | some ko, some (c, s) => ko.firstKexFollows && guessWrong rfcCaps c s
  | _, _ => false

/-- The client's KEXDH_INITs of exchange k that count: those it sent in its
window, without the guessed packet when the guess was wrong (§7.1: after a
wrong guess "both sides MUST then act as determined by the negotiated key
exchange method"). The guessed packet is the first message sent after the
KEXINIT (`OwnGuessOk`). -/
def effectiveInits (side : Side) (t : Trace) (k : Nat) : List (Nat × Int) :=
  match ownWindow t k with
  | some w =>
    let l := kexdhInitsOf (sentIn t w)
    if ownGuessWrong side t k then l.filter (fun p => some p.1 != (nextSend t w.1).map (·.1)) else l
  | none => []

/-- e, K_S, f and the signature of DH exchange k, from this party's trace:
the client's own KEXDH_INIT and the KEXDH_REPLY it processed; the
KEXDH_INIT the server processed and the KEXDH_REPLY it sent. -/
def dhValuesAt (side : Side) (t : Trace) (k : Nat) : Option (Int × Bytes × Int × Bytes) := do
  let ow ← ownWindow t k
  let pw ← peerWindow t k
  match side with
  | .client => do
    let (_, e) ← (effectiveInits side t k).head?
    let (_, ks, f, sg) ← (processedRepliesIn t pw).head?
    pure (e, ks, f, sg)
  | .server => do
    let (_, e) ← (processedInitsIn t pw).head?
    let (_, ks, f, sg) ← (sentRepliesIn t ow).head?
    pure (e, ks, f, sg)

/-! ## One connection, seen from one party -/

/-- A connection from one party's view: its side, its own and the peer's
identification lines (§4.2), the server's host keys (K_S for each host key
algorithm it offers), the client's choice of trusted host keys (§8 step 3:
"C is also allowed to accept the key without verification"), the party's DH
exponent in each key exchange (x for the client, y for the server), its local
trace, and the raw payloads it received in order (the recv event with
sequence number s carries payload s). -/
structure Conn where
  side : Side
  ownIdent : Ident
  peerIdent : Ident
  hostKeys : Bytes → Option Bytes
  hostKeyTrusted : Bytes → Bool
  secrets : List Nat
  trace : Trace
  recvPayloads : List Bytes
  /-- Identifies this connection's draws from the external random source. -/
  randomness : Nat := 0
  /-- RFC 4254 §5.4, §6.5: observed action outcomes, including no-reply requests. -/
  chanOutcomes : List (Nat × Bool) := []
  /-- RFC 4254 §6.2, §6.7: terminal metadata at each trace boundary. -/
  terminalSizes : Nat → UInt32 → TerminalSize := fun _ _ => (none, none)
  /-- RFC 4254 §4, §7.1: actual global request outcomes and bound ports. -/
  globalOutcomes : List GlobalOutcome := []
  /-- RFC 4254 §6.3: which forwarding request produced each X11 open. -/
  x11Origins : List (Nat × Nat) := []

def Conn.vC (c : Conn) : Ident := if c.side = .client then c.ownIdent else c.peerIdent
def Conn.vS (c : Conn) : Ident := if c.side = .client then c.peerIdent else c.ownIdent

/-- The two directions: the one this party sends on, and the one it receives
on. -/
def Conn.dirs (c : Conn) : Dir × Dir := if c.side = .client then (.c2s, .s2c) else (.s2c, .c2s)

/-- RFC 4253 §7.1: a server lists only algorithms for which it actually
has a host key; RFC 4253 §6.6 supplies each known key's wire format. -/
def HostKeyOffersOk (c : Conn) : Prop :=
  c.side = .server → ∀ ki, Msg.kexinit ki ∈ sentMsgs c.trace →
    ∀ alg ∈ ki.hostKeyAlgs, ∃ key, c.hostKeys alg = some key ∧ PublicKeyBlobOk alg key

/-- I_C and I_S of exchange k (§8: "the payload of the client's
SSH_MSG_KEXINIT"): this party's own KEXINIT payload as sent, and the peer's
exactly as received. -/
def Conn.kexPayloads (c : Conn) (k : Nat) : Option (Bytes × Bytes) := do
  let o ← ownKexinit c.trace k
  let (sq, _) ← peerKexinit c.trace k
  let p ← c.recvPayloads[sq]?
  pure (if c.side = .client then (encodeMsg (.kexinit o), p) else (p, encodeMsg (.kexinit o)))

/-- What DH exchange k of this connection produced (§7.1, §7.2, §8): the
algorithms negotiated from the two KEXINITs exchanged; K = f^x mod p at the
client and e^y mod p at the server, from this exchange's e and f and the
party's exponent; H = hash(V_C || V_S || I_C || I_S || K_S || e || f || K)
over this exchange's values. -/
def Conn.kexOutputAt (P : Prims) (c : Conn) (k : Nat) : Option KexOutput := do
  let (kc, ks) ← kexPairMsgs c.side c.trace k
  let neg ← (negotiate rfcCaps kc ks).toOption
  let G ← dhGroupOf neg.kex
  let (iC, iS) ← c.kexPayloads k
  let x ← c.secrets[k]?
  let (e, kS, f, _) ← dhValuesAt c.side c.trace k
  let K : Int := if c.side = .client then ClientSharedSecret G x f else ((e.toNat ^ x % G.p : Nat) : Int)
  pure ⟨neg, K, exchangeHash P.sha1 c.vC c.vS iC iS kS e f K⟩

def takeSomes {α : Type} : List (Option α) → List α
  | some a :: r => a :: takeSomes r
  | _ => []

/-- The outputs of the connection's key exchanges, in order, as far as they
are complete. These, and nothing else, feed the keys and algorithms on the
wire (`ConnOk`): §7.2 "Encryption and authentication keys are derived from
these", §7.3 "All messages sent after this message MUST use the new keys and
algorithms", §9 "All keys and initialization vectors are recomputed after the
exchange". A packet in an epoch whose exchange did not complete has no wire
form. -/
def Conn.kexOutputs (P : Prims) (c : Conn) : List KexOutput :=
  let n := max (sendPositions c.trace isNewkeysMsg).length (recvPositions c.trace isNewkeysMsg).length
  takeSomes ((List.range n).map (c.kexOutputAt P))

/-- §8 step 3 at the client for the KEXDH_REPLY it processes at position i,
in the exchange the peer is in: the values of that exchange and the client's
own e (sent before i) and x. -/
def ClientAcceptsAt (P : Prims) (c : Conn) (i : Nat) (kS : Bytes) (f : Int) (sg : Bytes) : Prop :=
  ∃ k kc ks neg G x iC iS j e,
    (recvPositions (c.trace.take i) isNewkeysMsg).length = k ∧
    kexPairMsgs c.side (c.trace.take i) k = some (kc, ks) ∧ negotiate rfcCaps kc ks = .ok neg ∧
    dhGroupOf neg.kex = some G ∧ c.secrets[k]? = some x ∧ c.kexPayloads k = some (iC, iS) ∧
    (j, e) ∈ effectiveInits .client (c.trace.take i) k ∧ j < i ∧
    ClientAcceptsReply P c.hostKeyTrusted G c.vC c.vS iC iS neg.hostKey x e kS f sg

/-- RFC 4253 §8, the DH steps of exchange k when a DH method was negotiated
with group G.
Client:
* step 1, "C generates a random number x (1 < x < q) and computes e = g^x mod
  p. C sends e to S": at most one KEXDH_INIT counts, with this exchange's x,
  sent after the peer's KEXINIT unless it is the right guess;
* step 3: the client processes at most one KEXDH_REPLY and only one it
  accepts (K_S trusted, f in range, signature on H valid,
  `ClientAcceptsAt`); otherwise "the key exchange fails";
* §7.3: it sends NEWKEYS only after that.
Server:
* step 2: it processes at most one KEXDH_INIT, only with e in range ("Values
  of 'e' or 'f' that are not in the range [1, p-1] MUST NOT be sent or
  accepted by either side"); it sends at most one KEXDH_REPLY, after that
  KEXDH_INIT, with its host key for the negotiated algorithm, f = g^y mod p
  in range, and a signature on H (`ServerKexdhReplyOk`);
* §7.3: it sends NEWKEYS only after its KEXDH_REPLY. -/
def DhExchangeOk (P : Prims) (c : Conn) (k : Nat) : Prop :=
  ∀ kc ks neg G, kexPairMsgs c.side c.trace k = some (kc, ks) → negotiate rfcCaps kc ks = .ok neg →
    dhGroupOf neg.kex = some G →
    ∃ x iC iS ow pw, c.secrets[k]? = some x ∧ c.kexPayloads k = some (iC, iS) ∧
      ownWindow c.trace k = some ow ∧ peerWindow c.trace k = some pw ∧
      match c.side with
      | .client =>
        (effectiveInits .client c.trace k).length ≤ 1 ∧
        (∀ j e, (j, e) ∈ effectiveInits .client c.trace k →
          ClientDhOk G x e ∧ (pw.1 < j ∨ ((nextSend c.trace ow.1).map (·.1)) = some j)) ∧
        (processedRepliesIn c.trace pw).length ≤ 1 ∧
        (∀ i kS' f sg, (i, kS', f, sg) ∈ processedRepliesIn c.trace pw → ClientAcceptsAt P c i kS' f sg) ∧
        (∀ j, (sendPositions c.trace isNewkeysMsg)[k]? = some j →
          ∃ r ∈ processedRepliesIn c.trace pw, r.1 < j)
      | .server =>
        (processedInitsIn c.trace pw).length ≤ 1 ∧
        (∀ i e, (i, e) ∈ processedInitsIn c.trace pw → dhValueOk G e = true) ∧
        (sentRepliesIn c.trace ow).length ≤ 1 ∧
        (∀ j kS' f sg, (j, kS', f, sg) ∈ sentRepliesIn c.trace ow →
          ∃ i e kS, (i, e) ∈ processedInitsIn c.trace pw ∧ i < j ∧ c.hostKeys neg.hostKey = some kS ∧
            ServerKexdhReplyOk P G c.vC c.vS iC iS neg.hostKey kS e x (.kexdhReply kS' f sg)) ∧
        (∀ j, (sendPositions c.trace isNewkeysMsg)[k]? = some j →
          ∃ r ∈ sentRepliesIn c.trace ow, r.1 < j)

/-- The random secret exponent for this connection and group. The client
draws from 2 through q-1; the server from 1 through q-1 (§8). -/
def randomDhExponent (P : Prims) (c : Conn) (k : Nat) (G : DhGroup) (draw : Nat := 0) : Nat :=
  if c.side = .client then 2 + P.randomBelow c.randomness k draw (G.q - 2)
  else 1 + P.randomBelow c.randomness k draw (G.q - 1)

/-- Cookies and DH secrets are the actual external generator's draws, not
arbitrary constants selected to satisfy the arithmetic afterwards. -/
def RandomnessOk (P : Prims) (c : Conn) : Prop :=
  (∀ k ki, ownKexinit c.trace k = some ki → ki.cookie = P.randomCookie c.randomness k) ∧
  (∀ k n G, negAt c.side c.trace k = some (.ok n) → dhGroupOf n.kex = some G →
    c.secrets[k]? = some (randomDhExponent P c k G) ∨
      (ownGuessWrong c.side c.trace k = true ∧
        c.secrets[k]? = some (randomDhExponent P c k G 1))) ∧
  (∀ k ki w j m G, ownKexinit c.trace k = some ki → ownWindow c.trace k = some w →
    ki.firstKexFollows = true → ki.kexAlgs.head?.bind dhGroupOf = some G →
    nextSend c.trace w.1 = some (j, m) →
    isDisconnectMsg m = true ∨
      m = .kexdhInit ((G.g ^ randomDhExponent P c k G % G.p : Nat) : Int))

/-- NEWKEYS finishes a completed exchange (§7.3); a prefix containing only
our KEXINIT does not suffice to send it. -/
def NewkeysReady (P : Prims) (c : Conn) : Prop :=
  ∀ j, c.trace[j]? = some (Ev.send .newkeys) →
    let k := (sendPositions (c.trace.take j) isNewkeysMsg).length
    ∃ neg, negAt c.side (c.trace.take j) k = some (.ok neg) ∧
      ((dhGroupOf neg.kex).isSome = true →
        ∃ output, ({ c with trace := c.trace.take j } : Conn).kexOutputAt P k = some output)

/-! ## Decoding and sending contexts over the trace -/

def kexCtxOf : Option (Except NegotiationFailure Negotiated) → Option KexMethodCtx
  | some (.ok n) => some (kexKind n.kex)
  | _ => none

def authCtxOf : AuthMethod → AuthCtx
  | .publickeyQuery .. => .publickey
  | .publickeySigned .. => .publickey
  | .password _ => .password
  | .passwordChange .. => .password
  | _ => .other

def lastAuthMethod (ms : List Msg) : Option AuthMethod :=
  (ms.filterMap (fun m => match m with | .userauthRequest _ _ a => some a | _ => none)).getLast?

/-- RFC 4252 §5.1: requests are answered in order, including pipelined requests.
An extension method that has received a method-specific response is aborted
when the client sends a new request. The boolean records that response. -/
def pendingAuth : List (AuthMethod × Bool) → Trace → List (AuthMethod × Bool)
  | pending, [] => pending
  | pending, Ev.send (.userauthRequest _ _ a) :: rest =>
    let remaining := match pending with
      | (.other _ _, true) :: more => more
      | _ => pending
    pendingAuth (remaining ++ [(a, false)]) rest
  | pending, Ev.recv _ m _ :: rest =>
    if isAuthFinal m then pendingAuth pending.tail rest
    else if isUserauthMethodSpecific (msgNum m) then
      pendingAuth (match pending with | [] => [] | (a, _) :: more => (a, true) :: more) rest
    else pendingAuth pending rest
  | pending, _ :: rest => pendingAuth pending rest

/-- RFC 4252 §5.1: the next response belongs to the oldest pending request;
RFC 4253 §7.1 discarded guesses cannot acknowledge authentication. -/
def nextAuthMethod (t : Trace) : Option AuthMethod :=
  let relevant := (indexed t).filterMap (fun (i, e) =>
    if wrongGuessAt .client t i then none else
      match e with | .recv _ _ (.refused _) => none | _ => some e)
  ((pendingAuth [] relevant).head?).map Prod.fst

/-- RFC 4254 §5.1, §5.4: the latest confirmed incarnation of a local or
peer channel number determines its request namespace. -/
def channelTypeForRecipient (t : Trace) (i : Nat) (sending : Bool) (recipient : UInt32) : Option ChanType := do
  let channels := (indexed (t.take i)).filterMap (fun (b, event) =>
    match event with
    | .recv _ (.channelOpenConfirmation c pc _ _ _) .processed =>
      let opens := (sentMsgs (t.take b)).filterMap (fun m => match m with
        | .channelOpen n ow om ty => if n = c then some (ow, om, ty) else none
        | _ => none)
      opens.getLast?.map (fun (_, _, ty) => (c, pc, ty))
    | .send (.channelOpenConfirmation pc c _ _ _) =>
      let opens := (processedMsgs (t.take b)).filterMap (fun m => match m with
        | .channelOpen n sw sm ty => if n = pc then some (sw, sm, ty) else none
        | _ => none)
      opens.getLast?.map (fun (_, _, ty) => (c, pc, ty))
    | _ => none)
  let (_, _, ty) ← (channels.filter (fun (c, pc, _) =>
    (if sending then pc else c) = recipient)).getLast?
  pure ty

/-- RFC 4254 §5.4: the request's recipient selects the channel namespace. -/
def channelRequestContext (t : Trace) (i : Nat) (sending : Bool) : Option ChanType := do
  let event ← t[i]?
  let recipient ← match event with
    | .send (.channelRequest r ..) | .recv _ (.channelRequest r ..) _ => some r
    | _ => none
  channelTypeForRecipient t i sending recipient

/-- RFC 4253 §7 and RFC 4252 §6: method and channel namespaces in receive order. -/
def recvCtxAt (side : Side) (t : Trace) (i : Nat) : Ctx where
  channelType := channelRequestContext t i false
  kex := if peerInKexWindow t i then
      kexCtxOf (negAt side (t.take i) (recvPositions (t.take i) isNewkeysMsg).length)
    else none
  auth := if side = .client then ((nextAuthMethod (t.take i)).map authCtxOf).getD .other
    else .other

/-- The context in which the peer will decode what this party sends at
position j: inside this party's window, the method negotiated in this
exchange or, before the peer's KEXINIT is known (a guessed packet), this
party's preferred method; 60 at the server after a "publickey" or "password"
request. -/
def sendCtxAt (side : Side) (t : Trace) (j : Nat) : Ctx where
  channelType := channelRequestContext t j true
  kex :=
    let pre := t.take j
    let k := (sendPositions pre isNewkeysMsg).length
    if k < (sendPositions pre isKexinitMsg).length then
      match negAt side pre k with
      | some r => kexCtxOf (some r)
      | none => ((ownKexinit pre k).bind (fun ko => ko.kexAlgs.head?)).map kexKind
    else none
  auth := if side = .server then ((lastAuthMethod (processedMsgs (t.take j))).map authCtxOf).getD .other
    else .other

/-- Pipelining a password request after a publickey query does not change
the interpretation of the query's first response. -/
example :
    let query := Msg.userauthRequest (nm "user") serviceConnection
      (.publickeyQuery (nm "ssh-rsa") (nm "key"))
    let password := Msg.userauthRequest (nm "user") serviceConnection (.password (nm "secret"))
    let reply := Msg.userauthPkOk (nm "ssh-rsa") (nm "key")
    let t := [Ev.send query, Ev.send password]
    decodeMsg (recvCtxAt .client t 2) (encodeMsg reply) = .ok reply ∧
      (recvCtxAt .client (t ++ [Ev.recv 0 reply .processed]) 3).auth = .password := by
  constructor <;> rfl

/-- Every message this party sends is allowed for its role, follows the
content rules, and decodes as itself at the peer (`MaySendIn`). -/
def MaySendTraceOk (side : Side) (t : Trace) : Prop :=
  ∀ (j : Nat) m, t[j]? = some (Ev.send m) → MaySendIn (sendCtxAt side t j) side m

/-- RFC 4254 §5.4: select the namespace from the wire recipient before
decoding the request body, including malformed payloads without a trace event. -/
def recvPayloadCtxAt (side : Side) (t : Trace) (i : Nat) (payload : Bytes) : Ctx :=
  let ctx := recvCtxAt side t i
  match payload with
  | 98 :: body =>
    match pU32.run body with
    | .ok (recipient, _) => { ctx with channelType := channelTypeForRecipient t i false recipient }
    | .error _ => ctx
  | _ => ctx

/-- RFC 4254 §5.4: a channel-local request named shell need not have the
session request's empty body on a channel of another type. -/
example :
    let payload := encodeMsg (.channelRequest 7 true (.other (nm "shell") [42]))
    decodeMsg ⟨none, .other, some (.other (nm "example@test.example") [])⟩ payload =
      .ok (.channelRequest 7 true (.other (nm "shell") [42])) ∧
    decodeMsg ⟨none, .other, some .session⟩ payload = .error .trailing := by
  constructor <;> rfl

/-- The trace's receive events are the received payloads, decoded in their
context, in order: the k-th recv event has sequence number k and its message
is the decoding of payload k. A payload that does not decode is the last one
the party reads and has no recv event. -/
def RecvMatches (c : Conn) : Prop :=
  let evs := (indexed c.trace).filterMap (fun (i, e) => match e with
    | .recv s m _ => some (i, s, m)
    | _ => none)
  (∀ (k : Nat) i s m, evs[k]? = some (i, s, m) →
    s = k ∧ ∃ p, c.recvPayloads[k]? = some p ∧
      (if wrongGuessAt c.side c.trace i then
        m = .unrecognized (p.headD 0) p.tail
       else decodeMsg (recvPayloadCtxAt c.side c.trace i p) p = .ok m)) ∧
  (c.recvPayloads.length = evs.length ∨
    (c.recvPayloads.length = evs.length + 1 ∧
      wrongGuessPending c.side c.trace = false ∧
      ∃ p e, c.recvPayloads.getLast? = some p ∧
        decodeMsg (recvPayloadCtxAt c.side c.trace c.trace.length p) p = .error e))

/-- Sequence positions discarded under the wrong-guess rule. They still
consume packet sequence numbers and compression state, but no message state. -/
def Conn.discardedPackets (c : Conn) : List Nat :=
  (indexed c.trace).filterMap (fun (i, e) => match e with
    | .recv s _ _ => if wrongGuessAt c.side c.trace i then some s else none
    | _ => none)

/-! ## How a party may handle what it receives -/

def otherSide : Side → Side
  | .client => .server
  | .server => .client

def isUnrec : Msg → Bool
  | .unrecognized .. => true
  | _ => false

/-- This party's want-reply channel requests sent on the channel, and the
replies it received on it. -/
def chanRequestsSentIn (es : List Ev) (pc : UInt32) : List Msg :=
  (sentMsgs es).filter (fun m => match m with | .channelRequest r true _ => r == pc | _ => false)

def chanRepliesRecvIn (es : List Ev) (c : UInt32) : List Msg :=
  (recvMsgs es).filter (fun m => match m with
    | .channelSuccess r | .channelFailure r => r == c
    | _ => false)

/-- Whether the peer could have sent `m`, received at position i, under the
rules of this spec as far as this party's trace shows: the role allows it
(`senderOf`); NEWKEYS and the DH messages come inside the peer's key
exchange window; SERVICE_ACCEPT answers this party's next unanswered
SERVICE_REQUEST with the same name; the server's authentication messages
come after a request and before SUCCESS (BANNER before SUCCESS); a global
request reply has an unanswered want-reply request; an open reply answers a
pending open; other channel messages name a channel open for this party,
data fits this party's window and maximum packet size and comes before the
peer's EOF and CLOSE, a WINDOW_ADJUST keeps the window at most 2^32 - 1, and
a channel request reply has an unanswered want-reply request. -/
def PeerConsistent (side : Side) (t : Trace) (i : Nat) (m : Msg) : Prop :=
  let pre := t.take i
  (senderOf m = none ∨ senderOf m = some (otherSide side)) ∧
  match m with
  | .newkeys => peerInKexWindow t i = true
  | .kexdhInit _ => peerInKexWindow t i = true
  | .kexdhReply .. => peerInKexWindow t i = true
  | .serviceAccept n => (serviceRequestsOf (sentMsgs pre))[(serviceAcceptsOf (recvMsgs pre)).length]? = some n
  | .userauthFailure _ partialSuccess =>
    (nextAuthMethod pre).isSome ∧ (Msg.userauthSuccess ∈ recvMsgs pre → partialSuccess = false)
  | .userauthSuccess | .userauthPkOk .. | .userauthPasswdChangereq .. =>
    (nextAuthMethod pre).isSome ∧ Msg.userauthSuccess ∉ recvMsgs pre
  | .userauthBanner .. => Msg.userauthSuccess ∉ recvMsgs pre
  | .requestSuccess _ | .requestFailure =>
    (globalReplies (recvMsgs pre)).length < (wantReplyGlobals (sentMsgs pre)).length
  | .channelOpenConfirmation r .. | .channelOpenFailure r .. => openPendingSent t r i
  | .channelWindowAdjust r k =>
    ∃ ci, ChanOpenAt t ci i ∧ ci.c = r ∧ sendWindowAt t ci i + k.toNat ≤ 2 ^ 32 - 1
  | .channelData r d | .channelExtendedData r _ d =>
    ∃ ci, ChanOpenAt t ci i ∧ ci.c = r ∧ d.length ≤ ci.ownMax.toNat ∧
      (d.length : Int) ≤ recvWindowAt t ci i ∧
      ∀ e ∈ lifeBefore t ci i, ∀ s h, e ≠ Ev.recv s (.channelEof r) h ∧ e ≠ Ev.recv s (.channelClose r) h
  | .channelEof r | .channelClose r | .channelRequest r .. => ∃ ci, ChanOpenAt t ci i ∧ ci.c = r
  | .channelSuccess r | .channelFailure r =>
    ∃ ci, ChanOpenAt t ci i ∧ ci.c = r ∧
      (chanRepliesRecvIn (lifeBefore t ci i) r).length < (chanRequestsSentIn (lifeBefore t ci i) ci.pc).length
  | _ => True

/-- The DH group of the exchange the peer is in at position i. -/
def recvGroupAt (side : Side) (t : Trace) (i : Nat) : Option DhGroup :=
  match negAt side (t.take i) (recvPositions (t.take i) isNewkeysMsg).length with
  | some (.ok n) => dhGroupOf n.kex
  | _ => none

/-- RFC 4253 §8: "Values of 'e' or 'f' that are not in the range [1, p-1]
MUST NOT be sent or accepted by either side. If this condition is violated,
the key exchange fails." -/
def DhValueBad (side : Side) (t : Trace) (i : Nat) : Msg → Prop
  | .kexdhInit e => ∃ G, recvGroupAt side t i = some G ∧ dhValueOk G e = false
  | .kexdhReply _ f _ => ∃ G, recvGroupAt side t i = some G ∧ dhValueOk G f = false
  | _ => False

/-- When a party may drop a received message without effect: IGNORE (RFC 4253
§11.2: "understand (and ignore)"); DEBUG ("allowed to ignore it", §11.3); an
unrecognized message (§11.4: "MUST be otherwise ignored"); the packet after
a wrong guess (§7.1); a USERAUTH_REQUEST after SUCCESS was sent (RFC 4252
§5.1: "SHOULD be silently ignored"); channel data once this party's window
is empty (RFC 4254 §5.2: "Both parties MAY ignore all extra data sent after
the allowed window is empty"). -/
def Ignorable (side : Side) (t : Trace) (i : Nat) (m : Msg) : Prop :=
  (∃ d, m = .ignore d) ∨ (∃ a ms l, m = .debug a ms l) ∨ isUnrec m = true ∨
  wrongGuessAt side t i = true ∨ SessionIgnorable t i m ∨
  (side = .server ∧ (∃ u s a, m = .userauthRequest u s a) ∧ Msg.userauthSuccess ∈ sentMsgs (t.take i)) ∨
  (isDataMsg m = true ∧ ∃ ci, ChanOpenAt t ci i ∧ chanRecipient m = some ci.c ∧ recvWindowAt t ci i ≤ 0)

/-- When a party must not act on a received message: IGNORE, an unrecognized
message and the packet after a wrong guess must be ignored (§11.2, §11.4,
§7.1); a DH value out of range "MUST NOT be ... accepted" (§8); the client
does not proceed on a KEXDH_REPLY it does not accept (§8 step 3); the server
does not pass on a message numbered 80 or higher before authentication is
complete (RFC 4252 §6). -/
def MustNotProcess (P : Prims) (c : Conn) (i : Nat) (m : Msg) : Prop :=
  (∃ d, m = .ignore d) ∨ isUnrec m = true ∨ wrongGuessAt c.side c.trace i = true ∨
  DhValueBad c.side c.trace i m ∨
  (c.side = .client ∧ ∃ ks f sg, m = .kexdhReply ks f sg ∧ ¬ ClientAcceptsAt P c i ks f sg) ∨
  (c.side = .server ∧ 80 ≤ msgNum m ∧ beforeSuccessAt c.trace i)

/-- When each reason for refusing a received message applies. An
unrecognized message is never refused for its content or state: it is
answered with UNIMPLEMENTED (§11.4). -/
def RefusalJustified (P : Prims) (c : Conn) (i : Nat) (m : Msg) : Refusal → Prop
  | .kexWindow => peerInKexWindow c.trace i = true ∧ kexAllowed (msgNum m) = false ∧ isUnrec m = false
  | .beforeAuth => c.side = .server ∧ 80 ≤ msgNum m ∧ beforeSuccessAt c.trace i
  | .content => ¬ m.SendValid ∧ isUnrec m = false
  | .dhValue => DhValueBad c.side c.trace i m
  | .kexFailed => c.side = .client ∧ ∃ ks f sg, m = .kexdhReply ks f sg ∧ ¬ ClientAcceptsAt P c i ks f sg
  | .outOfState => ¬ PeerConsistent c.side c.trace i m ∧ isUnrec m = false

/-- Every received message is handled in a way the RFCs allow: processed only
where nothing forbids it, ignored only where the RFCs allow ignoring, refused
only for a reason that applies. In particular a receiver accepts every
payload that decodes, except where the RFC requires or allows a rejection. -/
def HandlingOk (P : Prims) (c : Conn) : Prop :=
  ∀ (i : Nat) s m h, c.trace[i]? = some (Ev.recv s m h) →
    match h with
    | .processed => ¬ MustNotProcess P c i m
    | .ignored => Ignorable c.side c.trace i m
    | .refused r => RefusalJustified P c i m r

/-- §11.4: the UNIMPLEMENTED replies owed so far, in receive order: one for
each unrecognized message that was not refused (`RefusalJustified`) and is
not the packet after a wrong guess (§7.1: "silently ignored"). -/
def unimplementedOwedSeqs (side : Side) (t : Trace) : List UInt32 :=
  (indexed t).filterMap (fun (i, e) => match e with
    | .recv _ (.unrecognized _ _) (.refused _) => none
    | .recv s (.unrecognized _ _) _ => if wrongGuessAt side t i then none else some (UInt32.ofNat s)
    | _ => none)

/-- §11.4 orders UNIMPLEMENTED replies by the messages received. It does
not require replying before receiving the next message. Handling enforces
ignoring the unrecognized message; liveness supplies each owed reply. -/
def UnimplementedTraceOk (side : Side) (t : Trace) : Prop :=
  ∀ n, n ≤ t.length → unimplementedSent (sentMsgs (t.take n)) <+: unimplementedOwedSeqs side (t.take n)

/-! ## The whole connection -/

/- What a party's conformance is relative to: the primitives, its own
receive limits, the limits the peer's identification string indicates if
any (§6.1: "unless the identification string indicates that the other party
is able to process" more; the format of that indication is not defined),
whether it requires CR before LF in the peer's identification line
(`IdentMode`), and its policies: the server's authentication policy and
supported services,
the global and channel requests it supports, the channel types it
understands, and the client's multi-step authentication methods. -/
/-- Actual implementation capabilities, distinct from algorithms enabled by
local policy in a particular KEXINIT. Required support does not force an
algorithm to be advertised in every connection. -/
structure Capabilities where
  kex : Bytes → Bool
  publicKey : Bytes → Bool
  cipher : Bytes → Bool
  mac : Bytes → Bool
  compression : Bytes → Bool
  authMethod : Bytes → Bool

/-- RFC 4253 §6.2-§6.6 and §8 require these algorithms; RFC 4252 §7
requires publickey authentication. Every advertised algorithm is actually
implemented. These predicates describe the implementation, not wire data. -/
def CapabilitiesOk (a : Capabilities) (t : Trace) : Prop :=
  a.kex (nm "diffie-hellman-group1-sha1") = true ∧
  a.kex (nm "diffie-hellman-group14-sha1") = true ∧
  a.publicKey (nm "ssh-dss") = true ∧ a.cipher (nm "3des-cbc") = true ∧
  a.mac (nm "hmac-sha1") = true ∧ a.compression (nm "none") = true ∧
  a.authMethod (nm "publickey") = true ∧
  (∀ ki, Msg.kexinit ki ∈ sentMsgs t →
    (∀ n ∈ ki.kexAlgs, a.kex n = true) ∧
    (∀ n ∈ ki.hostKeyAlgs, a.publicKey n = true) ∧
    (∀ n ∈ ki.encC2S ++ ki.encS2C, a.cipher n = true) ∧
    (∀ n ∈ ki.macC2S ++ ki.macS2C, a.mac n = true) ∧
    (∀ n ∈ ki.compC2S ++ ki.compS2C, a.compression n = true))

structure Env where
  P : Prims
  capabilities : Capabilities
  ownLimits : Limits
  peerIndicated : Option Limits
  identMode : IdentMode
  auth : AuthPolicy
  services : Bytes → Bool
  globalSupported : GlobalReq → Bool
  chanSupported : ChanReq → Bool
  knownChanType : Bytes → Bool
  multiStep : Bytes → Bool
  /-- RFC 4254 §5.2: the local transport's own sending limits. -/
  ownSendLimits : Limits := defaultPeerLimits
  /-- RFC 4254 §6.5: commands authorized for this authenticated connection. -/
  commandAuthorized : ChanReq → Bool := fun _ => false
  /-- RFC 4254 §7.1: actual host port availability before handling a request. -/
  portAvailable : Nat → Bytes → UInt32 → Bool := fun _ _ _ => false
  /-- RFC 4254 §7.1: actual host name resolution for listener addresses. -/
  resolveHost : Bytes → List Bytes := fun _ => []

/-- RFC 4254 §5.2 advertising rule over the trace: each maximum packet size
this party advertises fits the receive keys and algorithms in effect when it
advertises, and, for a channel that opens, the ones in effect at every point
of the channel's life (a later key re-exchange may change the MAC length,
the block size or the compression; the advertisement still holds then). -/
def MaxPacketAdvertTraceOk (P : Prims) (kexes : List KexOutput) (L : Limits) (c : Conn) : Prop :=
  let recvEpochAt := fun (j : Nat) =>
    epochAt P c.dirs.2 kexes (recvPositions (c.trace.take j) isNewkeysMsg).length
  (∀ (j : Nat) m mp, c.trace[j]? = some (Ev.send m) → advertisedMax m = some mp →
    ∃ s, recvEpochAt j = some s ∧ MaxPacketAdvertOk P L s mp.toNat) ∧
  (∀ ci, ChannelAt c.trace ci → ∀ j s, ci.b ≤ j → j ≤ lifeEnd c.trace ci → j ≤ c.trace.length →
    recvEpochAt j = some s → MaxPacketAdvertOk P L s ci.ownMax.toNat)

/-- The party has stopped reading the connection: it sent or received
DISCONNECT (RFC 4253 §11.1: "The sender MUST NOT send or receive any data
after this message"), it refused a received message (`HandlingOk` allows a
refusal only where `RefusalJustified` does), or a payload it received did not
decode (`RecvMatches`: that payload is the last one it reads). -/
def RecvStopped (c : Conn) : Prop :=
  (∃ j, isClosingAt c.trace j = true) ∨
  (∃ s m h, Ev.recv s m h ∈ c.trace ∧ (isDisconnectMsg m = true ∨ ∃ r, h = Handling.refused r)) ∨
  (c.trace.filter isRecvEv).length < c.recvPayloads.length

/-- The safety statement for one connection seen from one party, with all the
bytes it sent (`sendBytes`) and all the bytes it has read and finished
processing (`recvBytes`), both from the start of the connection:
* what it sends is its greeting for its role (§4.2, `GreetingSendValid`)
  followed by its binary packets (`sendWire`: "All packets following the
  identification string SHALL use the binary packet protocol");
* what it reads is the peer's identification, which is the peer
  identification of `c` and valid for this side, followed by binary packets
  (`recvWire`); if the peer's line is incomplete or rejected, it reads no
  packet (`PeerIdentOk`);
* the receive direction delivers only packets it may accept
  (`RecvDirectionSound`) and, until it stops reading (`RecvStopped`), every
  packet a conforming sender produces within its limits
  (`RecvDirectionComplete`, §6.1 "MUST be able to process"). -/
def ConnOk (E : Env) (c : Conn) (sendBytes recvBytes : Bytes) : Prop :=
  let t := c.trace
  let kexes := c.kexOutputs E.P
  let sid := (sessionId (kexes.map (·.H))).getD []
  ∃ greeting sendWire recvWire,
  -- the version exchange (§4.2, §5.1)
  sendBytes = greeting ++ sendWire ∧ GreetingSendValid c.side c.ownIdent greeting ∧
  PeerIdentOk c.side E.identMode recvBytes c.peerIdent recvWire ∧
  (recvWire = [] → c.recvPayloads = []) ∧
  RecvLimits E.ownLimits ∧ RecvMatches c ∧ CapabilitiesOk E.capabilities t ∧
  -- what it sends
  MaySendTraceOk c.side t ∧ AuthKeyBlobsSendOk t ∧ KexWindowOk (sentMsgs t) ∧ BeforeFirstKexOk (sentMsgs t) ∧
  DisconnectRule t ∧
  -- how it handles what it receives
  HandlingOk E.P c ∧ UnimplementedTraceOk c.side t ∧ KexOrderOk t ∧
  -- every key exchange
  (∀ k, OwnGuessOk c.side t k ∧ PeerGuessOk c.side t k ∧ NegotiationFailOk c.side t k ∧
    DhExchangeOk E.P c k) ∧
  RandomnessOk E.P c ∧ NewkeysReady E.P c ∧ HostKeyOffersOk c ∧
  -- the wire, under exactly the keys those exchanges produced
  SendDirectionOk E.P c.dirs.1 kexes
    ⟨min E.ownSendLimits.payload (E.peerIndicated.getD defaultPeerLimits).payload,
      min E.ownSendLimits.total (E.peerIndicated.getD defaultPeerLimits).total⟩
    ((sentMsgs t).map encodeMsg) sendWire ∧
  RecvDirectionSound E.P c.dirs.2 kexes E.ownLimits recvWire c.recvPayloads c.discardedPackets ∧
  (RecvStopped c ∨ RecvDirectionComplete E.P c.dirs.2 kexes E.ownLimits recvWire c.recvPayloads c.discardedPackets) ∧
  -- authentication and services
  ServiceUseTraceOk c.side t ∧
  (c.side = .server → ServerAuthTraceOk E.P E.auth sid t ∧ ServerAuthGateOk t (wrongGuessAt c.side t) ∧ BannerTraceOk t ∧
    ServiceTraceOk E.services t) ∧
  (c.side = .client → ClientAuthTraceOk E.multiStep t ∧ ClientAuthSigOk E.P sid t) ∧
  -- connection protocol
  GlobalRepliesTraceOk E.globalSupported t ∧ ChanRepliesTraceOk E.chanSupported t ∧
  OpenRepliesTraceOk E.knownChanType t ∧ ChanSendOk t ∧ ChanNumberOk t ∧
  MaxPacketAdvertTraceOk E.P kexes E.ownLimits c ∧
  ChannelOutcomesOk E.chanSupported E.commandAuthorized t c.chanOutcomes ∧
  ProgramOutcomesOk t c.chanOutcomes ∧ TerminalTraceOk t c.chanOutcomes c.terminalSizes ∧
  GlobalOutcomesOk E.globalSupported E.portAvailable t c.globalOutcomes ∧
  ForwardSendOk E.resolveHost t c.globalOutcomes ∧ X11SendOk t c.chanOutcomes c.x11Origins

/-! ## Obligations: what a party MUST send in response -/

/-- §11.4 "An implementation MUST respond to all unrecognized messages with an
SSH_MSG_UNIMPLEMENTED message". -/
def unimplementedObligation (side : Side) : Obligation where
  owed t i := ∃ s n b, t[i]? = some (Ev.recv s (.unrecognized n b) .ignored) ∧ wrongGuessAt side t i = false
  met t i := ∃ s n b h k, t[i]? = some (Ev.recv s (.unrecognized n b) h) ∧ i < k ∧
    t[k]? = some (Ev.send (.unimplemented (UInt32.ofNat s)))

/-- §9: "When this message is received, a party MUST respond with its own
SSH_MSG_KEXINIT message, except when the received SSH_MSG_KEXINIT already was
a reply": a KEXINIT received while this party has not sent its own for that
exchange. -/
def kexinitObligation : Obligation where
  owed t i := ∃ s k, t[i]? = some (Ev.recv s (.kexinit k) .processed) ∧
    (sendPositions (t.take i) isKexinitMsg).length ≤ (recvPositions (t.take i) isKexinitMsg).length
  met t i := (recvPositions (t.take i) isKexinitMsg).length < (sendPositions t isKexinitMsg).length

/-- RFC 4253 §7.1: setting first_kex_packet_follows promises an actual
guessed packet. A party cannot set it and then wait indefinitely; connection
closure still discharges the obligation under §11. -/
def guessedPacketObligation : Obligation where
  owed t i := ∃ ki, t[i]? = some (Ev.send (.kexinit ki)) ∧ ki.firstKexFollows = true
  met t i := (nextSend t i).isSome = true

/-- §7.1 "both sides MUST disconnect" when negotiation fails. -/
def negotiationObligation (side : Side) : Obligation where
  owed t i := ∃ k f, pairKnownAt t k = some i ∧ negAt side t k = some (.error f)
  met t i := ∃ j, i < j ∧ isClosingAt t j = true

/-- RFC 4252 §6 requires closing on connection-layer messages received
before authentication completes; recording a refusal alone is insufficient. -/
def authGateObligation (side : Side) : Obligation where
  owed t i := side = .server ∧ ∃ s m,
    t[i]? = some (Ev.recv s m (.refused .beforeAuth))
  met t i := ∃ j, i < j ∧ isClosingAt t j = true

/-- §8 step 1: once a DH method is negotiated, the client sends its
KEXDH_INIT. -/
def dhInitObligation (side : Side) : Obligation where
  owed t i := side = .client ∧ ∃ k n G, pairKnownAt t k = some i ∧ negAt side t k = some (.ok n) ∧
    dhGroupOf n.kex = some G
  met t i := ∃ k, pairKnownAt t k = some i ∧ effectiveInits side t k ≠ []

/-- §8 step 2: the server answers the KEXDH_INIT it processed with its
KEXDH_REPLY. -/
def dhReplyObligation (side : Side) : Obligation where
  owed t i := side = .server ∧ ∃ k w e, peerWindow t k = some w ∧ (i, e) ∈ processedInitsIn t w
  met t i := ∃ k w e ow, peerWindow t k = some w ∧ (i, e) ∈ processedInitsIn t w ∧
    ownWindow t k = some ow ∧ sentRepliesIn t ow ≠ []

/-- The position i completes this party's part of DH exchange k: the client
processed the KEXDH_REPLY, or the server sent it. -/
def dhDoneAt (side : Side) (t : Trace) (i k : Nat) : Prop :=
  match side with
  | .client => ∃ w r, peerWindow t k = some w ∧ r ∈ processedRepliesIn t w ∧ r.1 = i
  | .server => ∃ w r, ownWindow t k = some w ∧ r ∈ sentRepliesIn t w ∧ r.1 = i

/-- §7.3: "Key exchange ends by each side sending an SSH_MSG_NEWKEYS
message." -/
def newkeysObligation (side : Side) : Obligation where
  owed t i := ∃ k, dhDoneAt side t i k
  met t i := ∀ k, dhDoneAt side t i k → k < (sendPositions t isNewkeysMsg).length

/-- RFC 4253 §10: the server answers each SERVICE_REQUEST with SERVICE_ACCEPT,
or disconnects. -/
def serviceObligation (side : Side) : Obligation where
  owed t i := side = .server ∧ ∃ n, (i, n) ∈ serviceRequestsRecv t
  met t i := ∃ k n, (serviceRequestsRecv t)[k]? = some (i, n) ∧ k < (serviceAcceptsOf (sentMsgs t)).length

/-- RFC 4252 §5: "The server MUST process each request completely": every
USERAUTH_REQUEST gets its outcome (a reply, abort by a later request, or
silence after SUCCESS). -/
def authObligation (side : Side) (Pr : Prims) (A : AuthPolicy) : Obligation where
  owed t i := side = .server ∧ ∃ u s a, (i, u, s, a) ∈ authRequestsRecv t
  met t i := ∃ sid outs k u s a, ServerAuthTraceWith Pr A sid t outs ∧
    (authRequestsRecv t)[k]? = some (i, u, s, a) ∧ k < outs.length

/-- RFC 4254 §4: a want-reply global request gets its reply. -/
def globalObligation : Obligation where
  owed t i := ∃ s r, t[i]? = some (Ev.recv s (.globalRequest true r) .processed)
  met t i := (wantReplyGlobals (processedMsgs (t.take (i + 1)))).length ≤ (globalReplies (sentMsgs t)).length

/-- RFC 4254 §5.1: a CHANNEL_OPEN gets OPEN_CONFIRMATION or OPEN_FAILURE. -/
def openObligation : Obligation where
  owed t i := ∃ s r w mp ty, t[i]? = some (Ev.recv s (.channelOpen r w mp ty) .processed)
  met t i := ∃ s r w mp ty j m, t[i]? = some (Ev.recv s (.channelOpen r w mp ty) .processed) ∧
    i < j ∧ t[j]? = some (Ev.send m) ∧ isOpenReply m = true ∧ chanRecipient m = some r

/-- RFC 4254 §5.4: a want-reply channel request gets its reply, unless the
channel is closed first. -/
def chanRequestObligation : Obligation where
  owed t i := ∃ ci s q, ChanOpenAt t ci i ∧ t[i]? = some (Ev.recv s (.channelRequest ci.c true q) .processed)
  met t i := ∀ ci, ChanOpenAt t ci i →
    chanCloseIn (chanLife t ci.c ci.pc ci.b) ci.c ci.pc = true ∨
    (wantReplyChanReqs (chanRequestsIn ((t.take (i + 1)).drop (ci.b + 1)) ci.c)).length ≤
      (chanRepliesIn (chanLife t ci.c ci.pc ci.b) ci.pc).length

/-- RFC 4254 §5.3: "Upon receiving this message, a party MUST send back an
SSH_MSG_CHANNEL_CLOSE unless it has already sent this message for the
channel." -/
def closeObligation : Obligation where
  owed t i := ∃ ci s, ChanOpenAt t ci i ∧ t[i]? = some (Ev.recv s (.channelClose ci.c) .processed)
  met t i := ∀ ci, ChanOpenAt t ci i →
    ∃ j, ci.b < j ∧ j < lifeEnd t ci ∧ t[j]? = some (Ev.send (.channelClose ci.pc))

/-- RFC 4254 §6.10: after returning an exit status the sending side closes
the channel. This applies without a reply request or a peer CLOSE. -/
def exitStatusObligation : Obligation where
  owed t i := ∃ ci status, ChanOpenAt t ci i ∧ channelTypeAt t ci = some .session ∧
    t[i]? = some (Ev.send (.channelRequest ci.pc false (.exitStatus status)))
  met t i := ∀ ci status, ChanOpenAt t ci i →
    t[i]? = some (Ev.send (.channelRequest ci.pc false (.exitStatus status))) →
    ∃ j, i < j ∧ j < lifeEnd t ci ∧ t[j]? = some (Ev.send (.channelClose ci.pc))

/-- Every "MUST respond" of the RFCs, over the set of traces a party can
produce. Together with `ConnOk` on each of its connections, this is what a
conforming party satisfies. -/
def PartyLive (side : Side) (Pr : Prims) (A : AuthPolicy) (T : Party) : Prop :=
  T.Wf ∧ Obliged T (unimplementedObligation side) ∧ Obliged T kexinitObligation ∧
  Obliged T guessedPacketObligation ∧
  Obliged T (negotiationObligation side) ∧ Obliged T (dhInitObligation side) ∧
  Obliged T (authGateObligation side) ∧
  Obliged T (dhReplyObligation side) ∧ Obliged T (newkeysObligation side) ∧
  Obliged T (serviceObligation side) ∧ Obliged T (authObligation side Pr A) ∧
  Obliged T globalObligation ∧ Obliged T openObligation ∧
  Obliged T chanRequestObligation ∧ Obliged T closeObligation ∧ Obliged T exitStatusObligation

/-! ## RFC examples and rejection checks

These checks use the literal complete encodings in RFC 4251 section 5,
including each length prefix. The earlier checks also retain the RFC 4253
section 4.2 identification and RFC 4251 section 6 naming examples.
-/

example : pU32 [0x29, 0xb7, 0xf4, 0xaa] = .ok (699921578, []) := by rfl
example : encStr (nm "testing") = [0, 0, 0, 7, 116, 101, 115, 116, 105, 110, 103] ∧
    pStr [0, 0, 0, 7, 116, 101, 115, 116, 105, 110, 103] = .ok (nm "testing", []) := ⟨by decide, rfl⟩
example : encMpint 0 = [0, 0, 0, 0] ∧
    pMpint [0, 0, 0, 0] = .ok (0, []) := ⟨by decide, rfl⟩
example : encMpint 0x9a378f9b2e332a7 =
      [0, 0, 0, 8, 0x09, 0xa3, 0x78, 0xf9, 0xb2, 0xe3, 0x32, 0xa7] ∧
    pMpint [0, 0, 0, 8, 0x09, 0xa3, 0x78, 0xf9, 0xb2, 0xe3, 0x32, 0xa7] =
      .ok (0x9a378f9b2e332a7, []) := ⟨by decide, rfl⟩
example : encMpint 0x80 = [0, 0, 0, 2, 0, 0x80] ∧
    pMpint [0, 0, 0, 2, 0, 0x80] = .ok (0x80, []) := ⟨by decide, rfl⟩
example : encMpint (-0x1234) = [0, 0, 0, 2, 0xed, 0xcc] ∧
    pMpint [0, 0, 0, 2, 0xed, 0xcc] = .ok (-0x1234, []) := ⟨by decide, rfl⟩
example : encMpint (-0xdeadbeef) = [0, 0, 0, 5, 0xff, 0x21, 0x52, 0x41, 0x11] ∧
    pMpint [0, 0, 0, 5, 0xff, 0x21, 0x52, 0x41, 0x11] = .ok (-0xdeadbeef, []) := ⟨by decide, rfl⟩
example : encNameList [] = [0, 0, 0, 0] ∧
    pNameList [0, 0, 0, 0] = .ok ([], []) := ⟨by decide, rfl⟩
example : encNameList [nm "zlib"] = [0, 0, 0, 4, 0x7a, 0x6c, 0x69, 0x62] ∧
    pNameList [0, 0, 0, 4, 0x7a, 0x6c, 0x69, 0x62] = .ok ([nm "zlib"], []) := ⟨by decide, rfl⟩
example : encNameList [nm "zlib", nm "none"] =
      [0, 0, 0, 9, 0x7a, 0x6c, 0x69, 0x62, 0x2c, 0x6e, 0x6f, 0x6e, 0x65] ∧
    pNameList [0, 0, 0, 9, 0x7a, 0x6c, 0x69, 0x62, 0x2c, 0x6e, 0x6f, 0x6e, 0x65] =
      .ok ([nm "zlib", nm "none"], []) := ⟨by decide, rfl⟩

/-- RFCs 4252, 4253 and 4254 section 3 use foo and bar as channel-data examples.
The recipient value here is a fixture; the RFC supplies no channel number. -/
example : encodeMsg (.channelData 7 (nm "foo")) =
      [94, 0, 0, 0, 7, 0, 0, 0, 3, 102, 111, 111] ∧
    decodeMsg { kex := none, auth := .other } [94, 0, 0, 0, 7, 0, 0, 0, 3, 102, 111, 111] =
      .ok (.channelData 7 (nm "foo")) ∧
    encodeMsg (.channelData 7 (nm "bar")) =
      [94, 0, 0, 0, 7, 0, 0, 0, 3, 98, 97, 114] ∧
    decodeMsg { kex := none, auth := .other } [94, 0, 0, 0, 7, 0, 0, 0, 3, 98, 97, 114] =
      .ok (.channelData 7 (nm "bar")) := ⟨by decide, rfl, by decide, rfl⟩

/-- Truncated fields, redundant mpint signs, empty/non-ASCII/null-terminated
list names, trailing fixed-message bytes and empty payloads are rejected. -/
example : pStr [0, 0, 0, 2, 65] = .error .truncated ∧
    pMpint [0, 0, 0, 1, 0] = .error .mpintNotMinimal ∧
    pMpint [0, 0, 0, 2, 0, 0x7f] = .error .mpintNotMinimal ∧
    pMpint [0, 0, 0, 2, 0xff, 0x80] = .error .mpintNotMinimal ∧
    pNameList [0, 0, 0, 2, 97, 44] = .error .badNameList ∧
    pNameList [0, 0, 0, 1, 128] = .error .badNameList ∧
    pNameList [0, 0, 0, 2, 97, 0] = .error .badNameList ∧
    decodeMsg { kex := none, auth := .other } [21, 0] = .error .trailing ∧
    decodeMsg { kex := none, auth := .other } [] = .error .emptyPayload :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

example : pBool [0] = .ok (false, []) ∧ pBool [255] = .ok (true, []) := ⟨rfl, rfl⟩

/-- RFC 4251 section 6 also illustrates these registered spellings; this
checks their syntax, not the administrative fact of registration. -/
example : validAlgName (nm "sha-1") = true ∧ validAlgName (nm "hmac-sha1") = true ∧
    validAlgName (nm "zlib") = true := by decide

/-- RFC 4254 section 5.1's private channel example permits a private failure
code, while an unknown type still requires the unknown-channel reason. -/
example : OpenReplyOk (fun _ => true) ⟨false, []⟩ 7
      (.other (nm "example_session@example.com") [])
      (.channelOpenFailure 7 0xFE000001 [] []) := by unfold OpenReplyOk; decide
example : ¬ OpenReplyOk (fun _ => false) ⟨false, []⟩ 7
      (.other (nm "example_session@example.com") [])
      (.channelOpenFailure 7 0xFE000001 [] []) := by unfold OpenReplyOk; decide

namespace RfcExamples

/-- RFC 4254 section 4: a forwarding refusal follows its request. -/
private def forwardingRun : Trace :=
  [.recv 0 (.globalRequest true (.tcpipForward (nm "localhost") 8080)) .processed,
   .send .requestFailure]

/-- Reversing the same events sends an unsolicited reply. -/
private def prematureReplyRun : Trace := forwardingRun.reverse

example : GlobalRepliesTraceOk (fun _ => false) forwardingRun := by
  intro n hn
  rcases n with _ | n
  · simp [GlobalRepliesOk, processedMsgs, sentMsgs, wantReplyGlobals, globalReplies]
  rcases n with _ | n
  · simp [forwardingRun, GlobalRepliesOk, processedMsgs, sentMsgs, wantReplyGlobals, globalReplies]
  rcases n with _ | n
  · simp [forwardingRun, GlobalRepliesOk, processedMsgs, sentMsgs, wantReplyGlobals, globalReplies]
    intro i r m hr hm
    cases i with
    | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hr hm
        subst r
        subst m
        trivial
    | succ i => simp at hr
  · simp [forwardingRun] at hn

example : ¬ GlobalRepliesTraceOk (fun _ => false) prematureReplyRun := by
  intro h
  have first := h 1 (by decide)
  simp [prematureReplyRun, forwardingRun, GlobalRepliesOk, processedMsgs,
    sentMsgs, wantReplyGlobals, globalReplies] at first

end RfcExamples

end Ssh
