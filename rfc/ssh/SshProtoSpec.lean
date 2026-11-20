import WirePrelude


/-!
## Mandatory requirements

The table covers RFC 4251 sections 5-7 and the endpoint requirements of
RFCs 4253, 4252 and 4254 in the scope below. Names are in namespace `Ssh`.
Sender duties and receiver duties are distinct. Trace and connection rules
in this table live in the engine module `SshEngineSpec.Connection`.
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
| 4253 6.5, 8.1, 8.2; 9142 4 | group1-sha1 and group14-sha1 are defined; RFC 9142 section 4 (updating RFC 4253) makes them SHOULD NOT and MAY, so neither is required | `dhGroupOf` |
| 4251 4.1 | A host with keys has a key of the required algorithm, ssh-dss | `HostKeysHeldOk` |
| 4251 9.3.3 | Rekey before a sequence number repeats under one set of keys | `SeqNoWrapOk` |
| 8332 3 | A signer sends the RSA SHA-2 signature at the length of the modulus | `SignatureSendValid` |
| 8308 2 (companion `SshExtInfo`) | Extension negotiation: indicators, SSH_MSG_EXT_INFO, its places | `ExtInfoSendOk`, `IndicatorRoleOk`, `extInfoRecvAt`, `negotiate` |
| strict KEX 3 (companion `SshStrictKex`) | Strict key exchange when both first KEXINITs carry the markers | `strictAt`, `StrictViolation`, `StrictSendOk`, `seqAt`, `strictKexObligation` |

| 9142 3.2.2, 4; 8268 3 | Support group14-sha256: group 14 with SHA-256 for H and the keys | `CapabilitiesOk`, `dhGroupOf`, `HashAlg`, `kexHashOf` |
| 8332 3; 8709 4, 6 | rsa-sha2-256 and rsa-sha2-512 sign with the ssh-rsa key; ssh-ed25519 key and signature formats | `signingKeyAlgs`, `PublicKeyBlobOk`, `SignatureVerifies` |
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
| 4253 8, 8268 4 | Neither send nor accept e or f unless 1 < e, f < p-1 | `dhValueOk`, `DhExchangeOk`, `DhValueBad`, `MustNotProcess` |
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
| 4252 5.1 | Client waits for a reply to a multi-step method before a subsequent request; ordinary requests may be pipelined; no FAILURE for an aborted method | `ClientAuthTraceOk`, `ServerAuthTraceOk` |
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

The protocol package states SSH wire formats; `SshEngineSpec.Connection`
states the trace and connection rules, written from the RFC text alone. It imports no implementation and no translation. It is meant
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
* Three updates to RFC 4253 are in: "diffie-hellman-group14-sha256" (RFC
  9142 §3.2.2 and §4, from RFC 8268 §3: group 14 with SHA-256, MUST be
  implemented; `dhGroupOf`, `HashAlg`), the RSA SHA-2 host key signatures
  "rsa-sha2-256" and "rsa-sha2-512" (RFC 8332 §3) and "ssh-ed25519" (RFC
  8709 §4, §6), in `signingKeyAlgs` and `SignatureVerifies`.
* Algorithms and extensions from other RFCs that stock clients also use
  (aes*-ctr RFC 4344, hmac-sha2-* RFC 6668, curve25519-sha256 RFC 8731,
  ext-info RFC 8308, keyboard-interactive RFC 4256, OpenSSH vendor
  extensions): outside the assigned RFC set. Interoperating with a current stock client needs these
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

/-- RFC 4251 §5 bytes, viewed as `UInt8` at the SSH boundary of `Wire.Bytes`. -/
abbrev Bytes := List UInt8

/-- The US-ASCII bytes of a string literal (used for names and fixed strings;
every literal passed is US-ASCII, where each character is one byte). -/
def nm (s : String) : Bytes := s.toList.map (fun c => UInt8.ofNat c.toNat)

/-- Big-endian, `k` bytes, of `n mod 256^k` ("network byte order", RFC 4251 §5). -/
def beNat (k n : Nat) : Bytes :=
  (Wire.beBytes k n).map (fun b => UInt8.ofBitVec b.bv)

/-- The value of a big-endian byte string. -/
def beVal (d : Bytes) : Nat := Wire.beNat (d.map (fun b => ⟨b.toBitVec⟩))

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
  | other («name» fields : Bytes)
  deriving DecidableEq, Repr

/-- RFC 4254 §4, §7.1: global request kinds. -/
inductive GlobalReq where
  | tcpipForward (addr : Bytes) (port : UInt32)
  | cancelTcpipForward (addr : Bytes) (port : UInt32)
  | other («name» data : Bytes)
  deriving DecidableEq, Repr

/-- RFC 4254 §5.1, §6.1, §6.3.2, §7.2: channel types and their open data. -/
inductive ChanType where
  | session
  | x11 (origAddr : Bytes) (origPort : UInt32)
  | forwardedTcpip (connAddr : Bytes) (connPort : UInt32) (origAddr : Bytes) (origPort : UInt32)
  | directTcpip (host : Bytes) (port : UInt32) (origAddr : Bytes) (origPort : UInt32)
  | other («name» data : Bytes)
  deriving DecidableEq, Repr

/-- RFC 4254 §5.4, §6.2-§6.10: channel request kinds. -/
inductive ChanReq where
  | ptyReq (term : Bytes) (cols rows widthPx heightPx : UInt32) (modes : Bytes)
  | x11Req (single : Bool) (authProto authCookie : Bytes) (screen : UInt32)
  | env («name» value : Bytes)
  | shell
  | exec (command : Bytes)
  | subsystem («name» : Bytes)
  | windowChange (cols rows widthPx heightPx : UInt32)
  | xonXoff (clientCanDo : Bool)
  | signal («name» : Bytes)
  | exitStatus (status : UInt32)
  | exitSignal («name» : Bytes) (coreDumped : Bool) (msg lang : Bytes)
  | other («name» data : Bytes)
  deriving DecidableEq, Repr

/-- Every message of the scope. `unrecognized` is a payload whose number has
no meaning in the current context (RFC 4253 §11.4). -/
inductive Msg where
  | disconnect (reason : UInt32) (desc lang : Bytes)
  | ignore (data : Bytes)
  | unimplemented (seq : UInt32)
  | debug (alwaysDisplay : Bool) (msg lang : Bytes)
  | serviceRequest («name» : Bytes)
  | serviceAccept («name» : Bytes)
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
  /-- diffie-hellman-group1-sha1, diffie-hellman-group14-sha1 (§8) or
  diffie-hellman-group14-sha256 (RFC 9142 §3.2.2): `dhGroupOf` is some. -/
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
def pGlobalReq («name» : Bytes) : Parser GlobalReq :=
  if «name» = nm "tcpip-forward" then do
    let a ← pStr; let p ← pU32; pEnd; pure (.tcpipForward a p)
  else if «name» = nm "cancel-tcpip-forward" then do
    let a ← pStr; let p ← pU32; pEnd; pure (.cancelTcpipForward a p)
  else do
    let r ← pRest; pure (.other «name» r)

/-- RFC 4254 §6.1, §6.3.2, §7.2. -/
def pChanType («name» : Bytes) : Parser ChanType :=
  if «name» = nm "session" then do
    pEnd; pure .session
  else if «name» = nm "x11" then do
    let a ← pStr; let p ← pU32; pEnd; pure (.x11 a p)
  else if «name» = nm "forwarded-tcpip" then do
    let a ← pStr; let p ← pU32; let oa ← pStr; let op ← pU32; pEnd
    pure (.forwardedTcpip a p oa op)
  else if «name» = nm "direct-tcpip" then do
    let a ← pStr; let p ← pU32; let oa ← pStr; let op ← pU32; pEnd
    pure (.directTcpip a p oa op)
  else do
    let r ← pRest; pure (.other «name» r)

/-- RFC 4254 §6.2-§6.10. -/
def pChanReq («name» : Bytes) : Parser ChanReq :=
  if «name» = nm "pty-req" then do
    let t ← pStr; let c ← pU32; let r ← pU32; let w ← pU32; let h ← pU32
    let m ← pStr; pEnd; pure (.ptyReq t c r w h m)
  else if «name» = nm "x11-req" then do
    let s ← pBool; let p ← pStr; let ck ← pStr; let n ← pU32; pEnd
    pure (.x11Req s p ck n)
  else if «name» = nm "env" then do
    let a ← pStr; let b ← pStr; pEnd; pure (.env a b)
  else if «name» = nm "shell" then do
    pEnd; pure .shell
  else if «name» = nm "exec" then do
    let c ← pStr; pEnd; pure (.exec c)
  else if «name» = nm "subsystem" then do
    let s ← pStr; pEnd; pure (.subsystem s)
  else if «name» = nm "window-change" then do
    let c ← pU32; let r ← pU32; let w ← pU32; let h ← pU32; pEnd
    pure (.windowChange c r w h)
  else if «name» = nm "xon-xoff" then do
    let b ← pBool; pEnd; pure (.xonXoff b)
  else if «name» = nm "signal" then do
    let s ← pStr; pEnd; pure (.signal s)
  else if «name» = nm "exit-status" then do
    let s ← pU32; pEnd; pure (.exitStatus s)
  else if «name» = nm "exit-signal" then do
    let s ← pStr; let c ← pBool; let m ← pStr; let l ← pStr; pEnd
    pure (.exitSignal s c m l)
  else do
    let r ← pRest; pure (.other «name» r)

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
    let «name» ← pStr; let w ← pBool
    let req ← pGlobalReq «name»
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
  | .other «name» f => encStr «name» ++ f

def encGlobalReq (w : Bool) : GlobalReq → Bytes
  | .tcpipForward a p => encStr (nm "tcpip-forward") ++ encBool w ++ encStr a ++ encU32 p
  | .cancelTcpipForward a p =>
    encStr (nm "cancel-tcpip-forward") ++ encBool w ++ encStr a ++ encU32 p
  | .other «name» d => encStr «name» ++ encBool w ++ d

def chanTypeName : ChanType → Bytes
  | .session => nm "session"
  | .x11 .. => nm "x11"
  | .forwardedTcpip .. => nm "forwarded-tcpip"
  | .directTcpip .. => nm "direct-tcpip"
  | .other «name» _ => «name»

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
  | .other «name» _ => «name»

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
  | .other «name» _ => validAlgName «name» ∧ «name» ∉ authMethodKnown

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
  | .other «name» _ => validAlgName «name» ∧ «name» ∉ globalReqKnown

def ChanType.SendValid : ChanType → Prop
  | .other «name» _ => validAlgName «name» ∧ «name» ∉ chanTypeKnown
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
  | .other «name» _ => validAlgName «name»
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
  /-- SHA-256 (FIPS 180-4), 32-byte output: the hash of
  "diffie-hellman-group14-sha256" (RFC 9142 §3.2.2, RFC 8268 §3). -/
  sha256 : Bytes → Bytes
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
  /-- RSASSA-PKCS1-v1_5 verification with SHA-256 (RFC 8017), for
  "rsa-sha2-256" (RFC 8332 §3): key e n, signature s, signed data. -/
  rsaSha256Verify : (e n : Int) → (s : Nat) → (data : Bytes) → Bool
  /-- RSASSA-PKCS1-v1_5 verification with SHA-512 (RFC 8017), for
  "rsa-sha2-512" (RFC 8332 §3): key e n, signature s, signed data. -/
  rsaSha512Verify : (e n : Int) → (s : Nat) → (data : Bytes) → Bool
  /-- Ed25519 verification (RFC 8032 §5.1.7), for "ssh-ed25519" (RFC 8709
  §6): the 32-octet public key, the 64-octet signature, signed data. -/
  ed25519Verify : (key sig data : Bytes) → Bool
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
  /-- RFC 8709 §4: "string "ssh-ed25519", string key", the key being the
  32-octet public key of RFC 8032 §5.1.5. -/
  | ed25519 (key : Bytes)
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
    else if id = nm "ssh-ed25519" then do
      let k ← pStr; pEnd
      pure (some (HostKey.ed25519 k))
    else pure none : Parser (Option HostKey)).run' blob

/-- RFC 4253 §6.6 defines the complete DSS and RSA public-key blobs and
the format identifier of the OpenPGP blobs. RFC 8332 §3: "rsa-sha2-256" and
"rsa-sha2-512" use the "ssh-rsa" key format. RFC 8709 §4: an "ssh-ed25519"
key is the 32-octet key of RFC 8032. A publickey probe still carries a
public key in its advertised algorithm's format, even without a signature
(RFC 4252 §7). Extension key formats belong to their defining specifications. -/
def PublicKeyBlobOk (alg blob : Bytes) : Prop :=
  if alg = nm "ssh-dss" then
    ∃ p q g y, decodeHostKey blob = .ok (some (.dss p q g y))
  else if alg = nm "ssh-rsa" ∨ alg = nm "rsa-sha2-256" ∨ alg = nm "rsa-sha2-512" then
    ∃ e n, decodeHostKey blob = .ok (some (.rsa e n))
  else if alg = nm "ssh-ed25519" then
    ∃ k, decodeHostKey blob = .ok (some (.ed25519 k)) ∧ k.length = 32
  else if alg = nm "pgp-sign-rsa" ∨ alg = nm "pgp-sign-dss" then
    ∃ data, blob = encStr alg ++ data
  else True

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
* "rsa-sha2-256" / "rsa-sha2-512" (RFC 8332 §3): K_S is the "ssh-rsa" key
  encoding; the signature is string "rsa-sha2-256" (or "rsa-sha2-512"),
  string rsa_signature_blob holding S; RSASSA-PKCS1-v1_5 with SHA-256 (or
  SHA-512).
* "ssh-ed25519" (RFC 8709 §6): K_S is string "ssh-ed25519", string key; the
  signature is string "ssh-ed25519", string signature, the 64-octet
  signature of RFC 8032 §5.1.6; verification is RFC 8032 §5.1.7.
Other host key algorithms are outside this spec. -/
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
  else if alg = nm "rsa-sha2-256" then
    ∃ e n s, decodeHostKey kS = .ok (some (HostKey.rsa e n)) ∧
      decodeSignature sig = .ok s ∧ s.format = alg ∧
      P.rsaSha256Verify e n (beVal s.blob) data = true
  else if alg = nm "rsa-sha2-512" then
    ∃ e n s, decodeHostKey kS = .ok (some (HostKey.rsa e n)) ∧
      decodeSignature sig = .ok s ∧ s.format = alg ∧
      P.rsaSha512Verify e n (beVal s.blob) data = true
  else if alg = nm "ssh-ed25519" then
    ∃ k s, decodeHostKey kS = .ok (some (HostKey.ed25519 k)) ∧ k.length = 32 ∧
      decodeSignature sig = .ok s ∧ signatureFormatMatches alg s ∧ s.blob.length = 64 ∧
      P.ed25519Verify k s.blob data = true
  else False

/-- The public key algorithms whose key and signature formats this spec
states: those of RFC 4253 §6.6, the RSA SHA-2 signatures of RFC 8332 §3
(which update RFC 4253) and Ed25519 of RFC 8709. -/
def signingKeyAlgs : List Bytes :=
  [nm "ssh-dss", nm "ssh-rsa", nm "pgp-sign-rsa", nm "pgp-sign-dss", nm "rsa-sha2-256",
    nm "rsa-sha2-512", nm "ssh-ed25519"]

/-- A signature in authentication (RFC 4252 §7 "a signature by the
corresponding private key", §9 "a valid signature on the appropriate value by
the given host key"): for the algorithms of `signingKeyAlgs` it is exactly
`SignatureVerifies`; for any other algorithm, its own spec's verification
(`Prims.otherSigVerify`). -/
def AuthSigVerifies (P : Prims) (alg key sig data : Bytes) : Prop :=
  if alg ∈ signingKeyAlgs then SignatureVerifies P alg key sig data
  else P.otherSigVerify alg key sig data = true

/-- RFC 8332 §3, the signer's rule: "The value for 'rsa_signature_blob' is
encoded as a string that contains an octet string S (which is the output of
RSASSA-PKCS1-v1_5) and that has the same length (in octets) as the RSA
modulus." A signer sends S at the full length of the modulus n. The next
sentence, "A verifier MAY accept shorter encodings of S with one or more
leading zeros omitted", is for verifiers only (`SignatureVerifies` takes the
value of S at any length). -/
def SignatureSendValid (alg kS sig : Bytes) : Prop :=
  (alg = nm "rsa-sha2-256" ∨ alg = nm "rsa-sha2-512") →
    ∀ e n s, decodeHostKey kS = .ok (some (HostKey.rsa e n)) → decodeSignature sig = .ok s →
      s.blob.length = (bitLen n.toNat + 7) / 8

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

/-! ## RFC 4253 §8 Diffie-Hellman -/

/-- Oakley Group 2 (RFC 2409 §6.2), used by "diffie-hellman-group1-sha1". -/
def oakleyGroup2Prime : Nat :=
  0xFFFFFFFFFFFFFFFFC90FDAA22168C234C4C6628B80DC1CD129024E088A67CC74020BBEA63B139B22514A08798E3404DDEF9519B3CD3A431B302B0A6DF25F14374FE1356D6D51C245E485B576625E7EC6F44C42E9A637ED6B0BFF5CB6F406B7EDEE386BFB5A899FA5AE9F24117C4B1FE649286651ECE65381FFFFFFFFFFFFFFFF

/-- Oakley Group 14 (RFC 3526 §3), used by "diffie-hellman-group14-sha1". -/
def oakleyGroup14Prime : Nat :=
  0xFFFFFFFFFFFFFFFFC90FDAA22168C234C4C6628B80DC1CD129024E088A67CC74020BBEA63B139B22514A08798E3404DDEF9519B3CD3A431B302B0A6DF25F14374FE1356D6D51C245E485B576625E7EC6F44C42E9A637ED6B0BFF5CB6F406B7EDEE386BFB5A899FA5AE9F24117C4B1FE649286651ECE45B3DC2007CB8A163BF0598DA48361C55D39A69163FA8FD24CF5F83655D23DCA3AD961C62F356208552BB9ED529077096966D670C354E4ABC9804F1746C08CA18217C32905E462E36CE3BE39E772C180E86039B2783A2EC07A28FB5C55DF06F4C52C9DE2BCBF6955817183995497CEA956AE515D2261898FA051015728E5A8AACAA68FFFFFFFFFFFFFFFF

/-- The hash a DH method names for its exchange hash H and its key
derivation (§7.2: "The same hash algorithm MUST be used in key
derivation"): SHA-1 for the two methods of §8.1 and §8.2, SHA-256 for
"diffie-hellman-group14-sha256" (RFC 9142 §3.2.2, RFC 8268 §3). -/
inductive HashAlg where
  | sha1
  | sha256
  deriving DecidableEq, Repr

def HashAlg.run (P : Prims) : HashAlg → Bytes → Bytes
  | .sha1 => P.sha1
  | .sha256 => P.sha256

/-- A DH method's group: prime p, generator g, subgroup order q, with the
hash the method names. Both groups have generator 2 and p a safe prime, so
q = (p-1)/2. -/
structure DhGroup where
  p : Nat
  g : Nat
  q : Nat
  hash : HashAlg

def group1 : DhGroup := ⟨oakleyGroup2Prime, 2, (oakleyGroup2Prime - 1) / 2, .sha1⟩
def group14 : DhGroup := ⟨oakleyGroup14Prime, 2, (oakleyGroup14Prime - 1) / 2, .sha1⟩
/-- RFC 9142 §3.2.2 (from RFC 8268 §3): Oakley group 14 with SHA-256. RFC
9142 §4 updates RFC 4253: "diffie-hellman-group14-sha256" MUST be
implemented. -/
def group14Sha256 : DhGroup := ⟨oakleyGroup14Prime, 2, (oakleyGroup14Prime - 1) / 2, .sha256⟩

def dhGroupOf (kex : Bytes) : Option DhGroup :=
  if kex = nm "diffie-hellman-group1-sha1" then some group1
  else if kex = nm "diffie-hellman-group14-sha1" then some group14
  else if kex = nm "diffie-hellman-group14-sha256" then some group14Sha256
  else none

/-- RFC 8268 section 4, which amends RFC 4253 section 8: "DH Public Key
values MUST be checked and both conditions: 1 < e < p-1, 1 < f < p-1 MUST be
true. Values not within these bounds MUST NOT be sent or accepted by either
side. If either one of these conditions is violated, then the key exchange
fails." (RFC 4253's own text, "the range [1, p-1]", included the endpoints in
error.) -/
def dhValueOk (G : DhGroup) (v : Int) : Bool := 1 < v && v < (G.p : Int) - 1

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

/-- H = HASH(...), HASH being the method's hash (`DhGroup.hash`): SHA-1 for both
methods of §8.1 and §8.2, SHA-256 for "diffie-hellman-group14-sha256". -/
def exchangeHash (hash : Bytes → Bytes) (vC vS : Ident) (iC iS kS : Bytes) (e f K : Int) : Bytes :=
  hash (exchangeHashInput (identBody vC) (identBody vS) iC iS kS e f K)

/-- Step 2 and the KEXDH_REPLY format: S "computes K = e^y mod p, H =
hash(V_C || V_S || I_C || I_S || K_S || e || f || K) ..., and signature s on
H with its private host key. S sends (K_S || f || s)". K_S is "S's public
host key", here `ownHostKey`, in the format of the negotiated host key
algorithm `hostKeyAlg`, and s is a §6.6 signature in that algorithm's format
which verifies under K_S ("The signature algorithm MUST be applied over H,
not the original data"). HASH is the method's hash (`DhGroup.hash`).
`iC` and `iS` are the KEXINIT payloads exactly as exchanged, message number
byte included ("I_C, the payload of the client's SSH_MSG_KEXINIT"). `e` is
the received value and `y` the server's secret exponent. -/
def ServerKexdhReplyOk (P : Prims) (G : DhGroup) (vC vS : Ident) (iC iS : Bytes)
    (hostKeyAlg ownHostKey : Bytes) (e : Int) (y : Nat) : Msg → Prop
  | .kexdhReply kS f sig =>
    kS = ownHostKey ∧
    SignatureSendValid hostKeyAlg kS sig ∧
    ∃ K, ServerDhOk G y e f K ∧
      SignatureVerifies P hostKeyAlg kS sig (exchangeHash (G.hash.run P) vC vS iC iS kS e f K)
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
    (exchangeHash (G.hash.run P) vC vS iC iS kS e f (ClientSharedSecret G x f))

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

def methodName : AuthMethod → Bytes
  | .methodNone => nm "none"
  | .publickeyQuery .. | .publickeySigned .. => nm "publickey"
  | .password _ | .passwordChange .. => nm "password"
  | .hostbased .. => nm "hostbased"
  | .other n _ => n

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

/-! ## Interface: the codec as the engine's adapter uses it

Below the codec is an ordered, reliable byte stream; above it is the engine
(`SshEngineSpec`), which works on `Ident`, `Msg` and the payloads it
receives. The codec's calls are the version exchange, the message
encoding, one binary packet at a time, and the per-direction cipher and
MAC. Every call is stated with the definitions above; nothing here adds a
rule. The stream-level rules (key epochs, compression, one cipher stream
per epoch) are `DirectionWire` and its uses in the engine package.

The choices the relations leave open stay open: whether a receiver
requires CR before LF (`IdentMode`), whether it rejects a decoded message
that breaks a sender rule (`RecvAllowed`), the padding length, and
whether it checks the sender-only padding and size rules. -/

namespace Interface

/-- A codec's calls. Rust: the SSH codec functions the transport adapter
calls. -/
structure Codec where
  /-- Server side: read the client's identification line from the front of
  the stream, giving the identification and the bytes after it. -/
  recvClientIdent : IdentMode → Bytes → Except IdentError (Ident × Bytes)
  /-- Client side: read the server's other lines and its identification. -/
  recvServerIdent : IdentMode → Bytes → Except IdentError (List Bytes × Ident × Bytes)
  /-- Write an identification line, CR LF included; `none` when the
  identification breaks a sender rule. -/
  identLine : Ident → Option Bytes
  /-- Receive one payload in a decoding context. -/
  receive : Ctx → Bytes → RecvResult
  /-- Write the payload of a message this side sends in the peer's decoding
  context; `none` when the side may not send it there. -/
  encode : Ctx → Side → Msg → Option Bytes
  /-- Frame one payload: framing, the size the peer processes, sequence
  number, payload and a pool of random bytes the padding is taken from.
  The result is the unencrypted packet and its MAC; `none` when no packet
  carries the payload. -/
  framePacket : Framing → (peerMax seq : Nat) → (payload pool : Bytes) → Option (Bytes × Bytes)
  /-- Open one decrypted packet with its MAC: framing, own size limit and
  sequence number; the payload, or `none` when the packet is refused. -/
  openPacket : Framing → (limit seq : Nat) → (unenc mac : Bytes) → Option Bytes
  /-- The cipher of an algorithm under a key and IV (§6.3). -/
  cipher : CipherAlg → (key iv : Bytes) → Cipher
  /-- The MAC of an algorithm under a key, over a sequence number and an
  unencrypted packet (§6.4). -/
  mac : MacAlg → (key : Bytes) → (seq : Nat) → (unenc : Bytes) → Bytes

/-- The length of a framed packet depends on the payload and on the padding
only through its length. -/
theorem unencryptedPacket_length (payload p q : Bytes) (h : p.length = q.length) :
    (unencryptedPacket payload p).length = (unencryptedPacket payload q).length := by
  simp [unencryptedPacket, h]

/-- §6: the padding of a sent packet is constrained only by its length, so
any pool of at least 255 bytes holds a padding that frames a payload some
packet carries. With a MAC of fixed length, `CodecObligations.frameComplete`
can therefore be met with padding taken from the pool. -/
theorem sendPacket_pool {f : Framing} (hmac : ∀ s u, (f.mac s u).length = f.macLen)
    {peerMax seq : Nat} {payload unenc mac : Bytes}
    (h : SendPacket f peerMax seq payload unenc mac) (pool : Bytes) (hp : 255 ≤ pool.length) :
    ∃ n, SendPacket f peerMax seq payload (unencryptedPacket payload (pool.take n))
      (f.mac seq (unencryptedPacket payload (pool.take n))) := by
  obtain ⟨padding, h4, h255, halign, hmin, hfit, hu, hm, hml, hmax⟩ := h
  have hlen : (pool.take padding.length).length = padding.length := by
    simp only [List.length_take]
    omega
  refine ⟨padding.length, pool.take padding.length, ?_, ?_, ?_, ?_, ?_, rfl, rfl, hmac _ _, ?_⟩
  · omega
  · omega
  · rw [hlen]; exact halign
  · rw [hlen]; exact hmin
  · rw [hlen]; exact hfit
  · rw [unencryptedPacket_length payload _ padding hlen, hmac, ← hml, ← hu]
    exact hmax

/-! ### Checks

RFC 4251 §5 and RFC 4254 §3: the channel data "foo" received in any
context without a channel type is accepted as that message. The recipient
is a fixture. A NEWKEYS payload framed before the first key exchange
(§6, §6.4: block 8, no MAC) with ten padding bytes is a packet a sender may
emit; the padding length is a fixture. -/

example : RecvAllowed { kex := none, auth := .other } [94, 0, 0, 0, 7, 0, 0, 0, 3, 102, 111, 111]
    (.accept (.channelData 7 (nm "foo"))) := rfl

example : SendPacket Framing.initial 35000 0 [21]
    (unencryptedPacket [21] (List.replicate 10 0)) [] :=
  ⟨List.replicate 10 0, by decide, by decide, by decide, by decide, by decide, rfl, rfl, rfl,
    by decide⟩

/-! ### Obligations -/

/-- What a codec implementation proves, for the primitives `P`. -/
structure CodecObligations (P : Prims) (c : Codec) : Prop where
  /-- §4.2: a server reads the client's line as `recvClientIdent` does. -/
  recvClientIdent : ∀ mode b, c.recvClientIdent mode b = Ssh.recvClientIdent mode b
  /-- §4.2: a client reads the server's lines as `recvServerIdent` does. -/
  recvServerIdent : ∀ mode b, c.recvServerIdent mode b = Ssh.recvServerIdent mode b
  /-- §4.2: a written identification follows the sender rules and is
  exactly its line. -/
  identLineSound : ∀ i b, c.identLine i = some b → i.SendValid ∧ b = Ssh.identLine i
  /-- An identification that follows the sender rules is written. -/
  identLineComplete : ∀ i, i.SendValid → (c.identLine i).isSome = true
  /-- RFC 4251 §5-§7, RFC 4253 §11.4: every payload gets a result the
  receiver is allowed. -/
  receive : ∀ ctx b, RecvAllowed ctx b (c.receive ctx b)
  /-- A written payload is the message's encoding, and the side may send it
  in that context (`MaySendIn`). -/
  encodeSound : ∀ ctx side m b, c.encode ctx side m = some b → MaySendIn ctx side m ∧ b = encodeMsg m
  /-- A message the side may send in that context is written. -/
  encodeComplete : ∀ ctx side m, MaySendIn ctx side m → c.encode ctx side m = some (encodeMsg m)
  /-- §6, §6.4: a framed packet is one `SendPacket` allows. -/
  frameSound : ∀ f peerMax seq payload pool u m,
    c.framePacket f peerMax seq payload pool = some (u, m) → SendPacket f peerMax seq payload u m
  /-- §6: "random padding": the padding is taken from the pool. -/
  framePadding : ∀ f peerMax seq payload pool u m,
    c.framePacket f peerMax seq payload pool = some (u, m) → ∃ n, u = unencryptedPacket payload (pool.take n)
  /-- A payload some packet carries is framed, given a MAC of fixed length
  and a pool long enough for the largest padding (`sendPacket_pool`). -/
  frameComplete : ∀ f peerMax seq payload pool, (∀ s u, (f.mac s u).length = f.macLen) →
    255 ≤ pool.length → (∃ u m, SendPacket f peerMax seq payload u m) →
    (c.framePacket f peerMax seq payload pool).isSome = true
  /-- §6, §6.4: an opened packet is one `RecvPacketForm` accepts. -/
  openSound : ∀ f limit seq unenc mac payload,
    c.openPacket f limit seq unenc mac = some payload → RecvPacketForm f limit seq payload unenc mac
  /-- A packet `RecvPacketForm` accepts is opened. -/
  openComplete : ∀ f limit seq unenc mac, (∃ payload, RecvPacketForm f limit seq payload unenc mac) →
    (c.openPacket f limit seq unenc mac).isSome = true
  /-- §6.3: the cipher of each algorithm is `CipherAlg.cipher`. -/
  encrypt : ∀ a key iv data, (c.cipher a key iv).encrypt data = (a.cipher P key iv).encrypt data
  /-- §6.3: and so is its inverse. -/
  decrypt : ∀ a key iv data, (c.cipher a key iv).decrypt data = (a.cipher P key iv).decrypt data
  /-- §6.4: the MAC of each algorithm is `MacAlg.compute`. -/
  mac : ∀ a key seq unenc, c.mac a key seq unenc = a.compute P key seq unenc

end Interface

end Ssh
