import WirePrelude
import CryptoSpec


/-!
## Mandatory requirements

The table covers RFC 4251 sections 5-7 and the endpoint requirements of
RFCs 4253, 4252 and 4254 in the scope below. Names are in namespace `Ssh`.
Sender duties and receiver duties are distinct. Trace and connection rules
in this table live in `SshConnection` (also in `rfc/ssh`).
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
| 4253 4.2, 7.1 | Key exchange begins immediately after the identification: each side sends its KEXINIT | `initialKexinitObligation`, `PartyLive` |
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
| 8332 3; 8709 4, 6 | rsa-sha2-256 and rsa-sha2-512 sign with the ssh-rsa key; ssh-ed25519 key and signature formats | `signingKeyAlgs`, `PublicKeyBlobOk`, `SignatureVerifies`, `SignatureSendOk` |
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
| 8268 3 | diffie-hellman-group15/16/17/18-sha512: RFC 3526 groups with SHA-512 | `modpGroup16Prime`, `group16Sha512`, `dhGroupOf`, `HashAlg` |
| 5656 4, 7.1; 8731 3 | ECDH exchange: KEX_ECDH_INIT/REPLY, H over Q_C and Q_S, K from the ECDH primitive | `Msg.kexEcdhInit`, `Msg.kexEcdhReply`, `ecdhExchangeHash`, `ecdhSecret`, `EcdhExchangeOk` |
| 5656 4; 8731 3 | Validate received public keys (SEC 1, or the expected length); abort on an all-zero X25519/X448 secret | `ecdhKeyValid`, `ecdhSecret`, `EcdhValueBad`, `MustNotProcess` |
| 8709 4, 6 | ssh-ed448 key (57 octets) and signature (114 octets) | `HostKey.ed448`, `PublicKeyBlobOk`, `SignatureVerifies`, `SignatureSendOk` |
| 4419 3, 4, 5 | Group exchange: request, safe-prime group, e and f in [1, p-1], K in (1, p-1), H over min, n, max, p, g | `Msg.kexGexRequest`, `ServerGexGroupOk`, `gexValueOk`, `gexSecretOk`, `gexExchangeHash`, `GexExchangeOk` |
| 4253 8 | Sign H rather than its unhashed input | `ServerKexdhReplyOk`, `ClientAcceptsReply`, `exchangeHash` |
| 4253 9 | Respond to a new peer KEXINIT; do not change client/server roles | `KexOrderOk`, `kexinitObligation`, `Conn.side` |
| 4253 10 | Disconnect on service rejection; accept a supported permitted service with SERVICE_ACCEPT | `ServiceTraceOk`, `serviceObligation` |
| 4253 11.1 | Understand DISCONNECT, stop sending/receiving after sending it and accepting data after receiving it | `DisconnectRule`, `RecvStopped`, `HandlingOk` |
| 4253 11.2 | Understand and ignore IGNORE after identification | `decodeMsg`, `Ignorable`, `MustNotProcess`, `HandlingOk` |
| 4253 11.3 | Understand DEBUG | `decodeMsg`, `Ignorable`, `HandlingOk` |
| 4253 11.4 | Reply to every unrecognized message with UNIMPLEMENTED in receipt order and otherwise ignore it | `UnimplementedTraceOk`, `unimplementedObligation`, `MustNotProcess` |
| 4253 11 | Accept DISCONNECT, IGNORE, UNIMPLEMENTED, DEBUG and unrecognized messages wherever a packet is read | `AnyTimeOk`, `PartyLive` |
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

The protocol package states SSH wire formats; `SshConnection`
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
* RFC 4344 §4: the SDCTR ciphers (aes128-ctr, aes192-ctr, aes256-ctr,
  3des-ctr and the OPTIONAL ones).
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
* The hash functions SHA-1, SHA-256, SHA-384 and SHA-512 (FIPS 180-4) and
  the signature schemes RSASSA-PKCS1-v1_5 (RFC 8017) and Ed25519 and Ed448
  (RFC 8032) are the ones the shared crypto specification states
  (`CryptoSpec`; `HashAlg.fn`, `SignatureVerifies`). DSS (FIPS 186-2), MD5,
  the block and stream ciphers, ECDH and zlib, which that specification does
  not state, are parameters (`Prims`). What is signed (H), with which key
  (K_S), in which blob format (§6.6), and the exact bytes hashed, are stated.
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
  §9): SHOULD-level and time-based; they are stated in `SshRecommended`, with
  the other SHOULD, SHOULD NOT and RECOMMENDED rules, outside `ConnOk`.
* Three updates to RFC 4253 are in: "diffie-hellman-group14-sha256" (RFC
  9142 §3.2.2 and §4, from RFC 8268 §3: group 14 with SHA-256, MUST be
  implemented; `dhGroupOf`, `HashAlg`), the RSA SHA-2 host key signatures
  "rsa-sha2-256" and "rsa-sha2-512" (RFC 8332 §3) and "ssh-ed25519" (RFC
  8709 §4, §6), in `signingKeyAlgs` and `SignatureVerifies`.
* Algorithms and extensions from other RFCs that stock clients also use
  (hmac-sha2-* RFC 6668, keyboard-interactive RFC 4256, OpenSSH vendor
  extensions): outside the assigned RFC set. The SDCTR ciphers of RFC 4344
  §4 are in this file (`ctrAlgOf`); so are the ECDH key exchange of RFC 5656
  §4 on nistp256, nistp384 and nistp521 and of RFC 8731 §3 on Curve25519 and
  Curve448 (`ecdhCurveOf`, `EcdhExchangeOk`), the MODP groups 15 to 18 of RFC
  8268 §3 (`dhGroupOf`), Diffie-Hellman group exchange of RFC 4419 with RFC
  8270 (`gexHashOf`, `GexExchangeOk`) and "ssh-ed448" (RFC 8709); RFC 8308
  extension negotiation is the companion `SshExtInfo`. Interoperating with a current stock client needs these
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
  not defined in RFC 4253 or RFC 4344 have no wire form in this spec (`epochAt` is
  `none`). Signatures in "publickey" and "hostbased" authentication under a
  public key algorithm defined outside RFC 4253 §6.6 are checked by
  `Prims.otherSigVerify`, the verification function of that algorithm's own
  spec.

Readings of the RFC text that the spec fixes (each is cited where it is used)

* A fixed-format message is exactly its listed fields: bytes after the last
  field are `DecodeError.trailing`. Messages whose format ends in "...."
  (type-specific data) keep those bytes as data.
* The KEXINIT reserved uint32 is (RFC 4253 §7.1) "0 (reserved for future
  extension)": a sender
  MUST send 0; a receiver accepts any value and keeps it.
* Message number 0 lies outside the allocated range 1-255 (RFC 4251 §7); it is
  treated like any unrecognized number (RFC 4253 §11.4: UNIMPLEMENTED).
* The empty language tag is allowed in language-tag fields: RFC 4253 §7.1,
  "If there are no language preferences, this name-list SHOULD be empty as
  defined in Section 5 of [SSH-ARCH]".
* A receiver delivers a packet only if its MAC matches (RFC 4253 §6.4: "Data
  integrity is protected by including with each packet a MAC") and its
  alignment satisfies RFC 4253 §6 ("This constraint MUST be enforced"). Other sender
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
  32768 bytes or less and a total packet size of 35000 bytes or less"
  (RFC 4253 §6.1) means the receiver delivers every packet a conforming sender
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

/- RFC text (verbatim):
RFC 4251 5:
      A byte represents an arbitrary 8-bit value (octet).  Fixed length
      data is sometimes represented as an array of bytes, written
      byte[n], where n is the number of bytes in the array.

      Arbitrary length binary string.  Strings are allowed to contain
      arbitrary binary data, including null characters and 8-bit
      characters.  They are stored as a uint32 containing its length
      (number of bytes that follow) and zero (= empty string) or more
      bytes that are the value of the string.  Terminating null
      characters are not used.

      Strings are also used to store text.  In that case, US-ASCII is
      used for internal names, and ISO-10646 UTF-8 for text that might
      be displayed to the user.  The terminating null character SHOULD
      NOT normally be stored in the string.  For example: the US-ASCII
      string "testing" is represented as 00 00 00 07 t e s t i n g.  The
      UTF-8 mapping does not alter the encoding of US-ASCII characters.
-/
/-- RFC 4251 §5 bytes, viewed as `UInt8` at the SSH boundary of `Wire.Bytes`. -/
abbrev Bytes := List UInt8

/- States no RFC rule: the US-ASCII bytes of a string literal, for names and fixed strings in this file. -/
/-- The US-ASCII bytes of a string literal (used for names and fixed strings;
every literal passed is US-ASCII, where each character is one byte). -/
def nm (s : String) : Bytes := s.toList.map (fun c => UInt8.ofNat c.toNat)

/- RFC text (verbatim):
RFC 4251 5:
      Represents a 32-bit unsigned integer.  Stored as four bytes in the
      order of decreasing significance (network byte order).  For
      example: the value 699921578 (0x29b7f4aa) is stored as 29 b7 f4
      aa.
-/
/-- Big-endian, `k` bytes, of `n mod 256^k` ("network byte order", RFC 4251 §5). -/
def beNat (k n : Nat) : Bytes :=
  (Wire.beBytes k n).map (fun b => UInt8.ofBitVec b.bv)

/- RFC text (verbatim):
RFC 4251 5:
      Represents a 32-bit unsigned integer.  Stored as four bytes in the
      order of decreasing significance (network byte order).  For
      example: the value 699921578 (0x29b7f4aa) is stored as 29 b7 f4
      aa.
-/
/-- The value of a big-endian byte string. -/
def beVal (d : Bytes) : Nat := Wire.beNat (d.map (fun b => ⟨b.toBitVec⟩))

/- States no RFC rule: a list helper that splits bytes at a separator. -/
/-- Split at every occurrence of `sep`. -/
def splitOnByte (sep : UInt8) : Bytes → List Bytes
  | [] => [[]]
  | b :: r =>
    if b = sep then [] :: splitOnByte sep r
    else match splitOnByte sep r with
      | [] => [[b]]
      | x :: xs => (b :: x) :: xs

/- States no RFC rule: a list helper that joins byte strings with a separator. -/
/-- Join with a separator byte. -/
def joinWith (sep : UInt8) : List Bytes → Bytes
  | [] => []
  | [x] => x
  | x :: xs => x ++ [sep] ++ joinWith sep xs

/-! ## Character classes -/

/- RFC text (verbatim):
RFC 4251 5:
      A string containing a comma-separated list of names.  A name-list
      is represented as a uint32 containing its length (number of bytes
      that follow) followed by a comma-separated list of zero or more
      names.  A name MUST have a non-zero length, and it MUST NOT
      contain a comma (",").  As this is a list of names, all of the
      elements contained are names and MUST be in US-ASCII.  Context may
      impose additional restrictions on the names.  For example, the
      names in a name-list may have to be a list of valid algorithm
      identifiers (see Section 6 below), or a list of [RFC3066] language
      tags.  The order of the names in a name-list may or may not be
      significant.  Again, this depends on the context in which the list
      is used.  Terminating null characters MUST NOT be used, neither
      for the individual names, nor for the list as a whole.

RFC 4252 5:
   The 'service name' specifies the service to start after
   authentication.  There may be several different authenticated
   services provided.  If the requested service is not available, the
   server MAY disconnect immediately or at any later time.  Sending a
   proper disconnect message is RECOMMENDED.  In any case, if the
   service does not exist, authentication MUST NOT be accepted.
-/
/-- US-ASCII: bytes 0-127 (RFC 4251 §5 name-list, RFC 4252 §5 names). -/
def isAscii (b : UInt8) : Bool := b < 128

/- RFC text (verbatim):
RFC 4251 6:
   In this protocol, all algorithm and method identifiers MUST be
   printable US-ASCII, non-empty strings no longer than 64 characters.
   Names MUST be case-sensitive.

   o  Names that do not contain an at-sign ("@") are reserved to be
      assigned by IETF CONSENSUS.  Examples include "3des-cbc", "sha-1",
      "hmac-sha1", and "zlib" (the doublequotes are not part of the
      name).  Names of this format are only valid if they are first
      registered with the IANA.  Registered names MUST NOT contain an
      at-sign ("@"), comma (","), whitespace, control characters (ASCII
      codes 32 or less), or the ASCII code 127 (DEL).  Names are case-
      sensitive, and MUST NOT be longer than 64 characters.

   o  Anyone can define additional algorithms or methods by using names
      in the format name@domainname, e.g., "ourcipher-cbc@example.com".
      The format of the part preceding the at-sign is not specified;
      however, these names MUST be printable US-ASCII strings, and MUST
      NOT contain the comma character (","), whitespace, control
      characters (ASCII codes 32 or less), or the ASCII code 127 (DEL).
      They MUST have only a single at-sign in them.  The part following
      the at-sign MUST be a valid, fully qualified domain name [RFC1034]
      controlled by the person or organization defining the name.  Names
      are case-sensitive, and MUST NOT be longer than 64 characters.  It
      is up to each domain how it manages its local namespace.  It
      should be noted that these names resemble STD 11 [RFC0822] email
      addresses.  This is purely coincidental and has nothing to do with
      STD 11 [RFC0822].

RFC 4253 4.2:
   Both the 'protoversion' and 'softwareversion' strings MUST consist of
   printable US-ASCII characters, with the exception of whitespace
   characters and the minus sign (-).  The 'softwareversion' string is
   primarily used to trigger compatibility extensions and to indicate
   the capabilities of an implementation.  The 'comments' string SHOULD
   contain additional information that might be useful in solving user
   problems.  As such, an example of a valid identification string is
-/
/-- Printable US-ASCII with no whitespace and no control characters:
bytes 33-126. RFC 4251 §6 forbids "whitespace, control characters (ASCII codes
32 or less), or the ASCII code 127 (DEL)". RFC 4253 §4.2 uses "printable
US-ASCII characters, with the exception of whitespace characters" for the
version strings. -/
def isVisible (b : UInt8) : Bool := 33 ≤ b && b ≤ 126

/- States no RFC rule: a character class (letters A-Z, a-z) used by the name rules below. -/
def isAlpha (b : UInt8) : Bool := (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122)
/- States no RFC rule: a character class (digits 0-9) used by the name rules below. -/
def isDigit (b : UInt8) : Bool := 48 ≤ b && b ≤ 57
/- RFC text (verbatim):
RFC 4254 6.3.1:
   The 'x11 authentication cookie' MUST be hexadecimal encoded.
-/
def isHexDigit (b : UInt8) : Bool :=
  isDigit b || (65 ≤ b && b ≤ 70) || (97 ≤ b && b ≤ 102)

/- RFC text (verbatim):
RFC 3629 4:
   UTF8-octets = *( UTF8-char )
   UTF8-char   = UTF8-1 / UTF8-2 / UTF8-3 / UTF8-4
   UTF8-1      = %x00-7F
   UTF8-2      = %xC2-DF UTF8-tail
-/
/-- ISO-10646 UTF-8 as defined by RFC 3629 §4 (the ABNF `UTF8-octets`). The
SSH RFCs require UTF-8 for every human-readable string. -/
def utf8Tail (b : UInt8) : Bool := 0x80 ≤ b && b ≤ 0xBF

/- RFC text (verbatim):
RFC 3629 4:
   UTF8-octets = *( UTF8-char )
   UTF8-char   = UTF8-1 / UTF8-2 / UTF8-3 / UTF8-4
   UTF8-1      = %x00-7F
   UTF8-2      = %xC2-DF UTF8-tail

RFC 4251 5:
      Strings are also used to store text.  In that case, US-ASCII is
      used for internal names, and ISO-10646 UTF-8 for text that might
      be displayed to the user.  The terminating null character SHOULD
      NOT normally be stored in the string.  For example: the US-ASCII
      string "testing" is represented as 00 00 00 07 t e s t i n g.  The
      UTF-8 mapping does not alter the encoding of US-ASCII characters.
-/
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

/- RFC text (verbatim):
RFC 3066 2.1:
    Language-Tag = Primary-subtag *( "-" Subtag )

RFC 4253 7.1:
      languages
         This is a name-list of language tags in order of preference
         [RFC3066].  Both parties MAY ignore this name-list.  If there
         are no language preferences, this name-list SHOULD be empty as
         defined in Section 5 of [SSH-ARCH].  Language tags SHOULD NOT
         be present unless they are known to be needed by the sending
         party.
-/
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

/- RFC text (verbatim):
RFC 1034 3.5:
  The following syntax will result in fewer problems with many
  applications that use domain names (e.g., mail, TELNET).

  <label> ::= <letter> [ [ <ldh-str> ] <let-dig> ]

  The labels must follow the rules for ARPANET host names.  They must
  start with a letter, end with a letter or digit, and have as interior
  characters only letters, digits, and hyphen.  There are also some
  restrictions on the length.  Labels must be 63 characters or less.
-/
/-- A fully qualified domain name in the preferred syntax of RFC 1034 §3.5:
labels of 1-63 letters, digits and hyphens, starting with a letter and ending
with a letter or digit, separated by dots. Used for the part after "@" in
RFC 4251 §6 names. -/
def validLabel (l : Bytes) : Bool :=
  1 ≤ l.length && l.length ≤ 63 &&
  (match l.head? with | some c => isAlpha c | none => false) &&
  (match l.getLast? with | some c => isAlpha c || isDigit c | none => false) &&
  l.all (fun b => isAlpha b || isDigit b || b = 45)

/- RFC text (verbatim):
RFC 1123 2:
      The syntax of a legal Internet host name was specified in RFC-952
      [DNS:4].  One aspect of host name syntax is hereby changed: the
      restriction on the first character is relaxed to allow either a
      letter or a digit.  Host software MUST support this more liberal
      syntax.

RFC 1034 3.5:
  <label> ::= <letter> [ [ <ldh-str> ] <let-dig> ]
-/
/-- A host name label: as RFC 1034 §3.5, changed by RFC 1123 §2.1, where "the
restriction on the first character is relaxed to allow either a letter or a
digit". -/
def validHostLabel (l : Bytes) : Bool :=
  1 ≤ l.length && l.length ≤ 63 &&
  (match l.head? with | some c => isAlpha c || isDigit c | none => false) &&
  (match l.getLast? with | some c => isAlpha c || isDigit c | none => false) &&
  l.all (fun b => isAlpha b || isDigit b || b = 45)

/- RFC text (verbatim):
RFC 4251 6:
   o  Anyone can define additional algorithms or methods by using names
      in the format name@domainname, e.g., "ourcipher-cbc@example.com".
      The format of the part preceding the at-sign is not specified;
      however, these names MUST be printable US-ASCII strings, and MUST
      NOT contain the comma character (","), whitespace, control
      characters (ASCII codes 32 or less), or the ASCII code 127 (DEL).
      They MUST have only a single at-sign in them.  The part following
      the at-sign MUST be a valid, fully qualified domain name [RFC1034]
      controlled by the person or organization defining the name.  Names
      are case-sensitive, and MUST NOT be longer than 64 characters.  It
      is up to each domain how it manages its local namespace.  It
      should be noted that these names resemble STD 11 [RFC0822] email
      addresses.  This is purely coincidental and has nothing to do with
      STD 11 [RFC0822].

RFC 1034 3.1:
  Each node has a label, which is zero to 63 octets in length.  Brother
  nodes may not have the same label, although the same label can be used
  for nodes which are not brothers.  One label is reserved, and that is
  the null (i.e., zero length) label used for the root.

  When a user needs to type a domain name, the length of each label is
  omitted and the labels are separated by dots (".").  Since a complete
  domain name ends with the root label, this leads to a printed form which
  ends in a dot.  We use this property to distinguish between:

  To simplify implementations, the total number of octets that represent a
  domain name (i.e., the sum of all label octets and label lengths) is
  limited to 255.

RFC 1123 2:
      The syntax of a legal Internet host name was specified in RFC-952
      [DNS:4].  One aspect of host name syntax is hereby changed: the
      restriction on the first character is relaxed to allow either a
      letter or a digit.  Host software MUST support this more liberal
      syntax.
-/
/-- RFC 4251 §6 domain syntax, RFC 1034 §3.1 and RFC 1123 §2.1:
absolute names may end with a dot, and a label may begin with a digit. -/
def validFqdn (d : Bytes) : Bool :=
  let body := if d.getLast? = some 46 then d.dropLast else d
  let labels := splitOnByte 46 body
  !body.isEmpty && labels.all validHostLabel &&
    (labels.map (fun l => l.length + 1)).sum + 1 ≤ 255

/- RFC text (verbatim):
RFC 4252 9:
      byte      SSH_MSG_USERAUTH_REQUEST
      string    user name
      string    service name
      string    "hostbased"
      string    public key algorithm for host key
      string    public host key and certificates for client host
      string    client host name expressed as the FQDN in US-ASCII
      string    user name on the client host in ISO-10646 UTF-8 encoding
                 [RFC3629]
      string    signature

RFC 1034 3.1:
  When a user needs to type a domain name, the length of each label is
  omitted and the labels are separated by dots (".").  Since a complete
  domain name ends with the root label, this leads to a printed form which
  ends in a dot.  We use this property to distinguish between:

  To simplify implementations, the total number of octets that represent a
  domain name (i.e., the sum of all label octets and label lengths) is
  limited to 255.

RFC 1123 2:
      The syntax of a legal Internet host name was specified in RFC-952
      [DNS:4].  One aspect of host name syntax is hereby changed: the
      restriction on the first character is relaxed to allow either a
      letter or a digit.  Host software MUST support this more liberal
      syntax.
-/
/-- RFC 4252 §9 "client host name expressed as the FQDN in US-ASCII": a fully
qualified host name, labels per RFC 1123 §2.1 separated by dots, optionally
written in absolute form with one final dot (RFC 1034 §3.1: a complete
domain name has "a printed form which ends in a dot", called absolute), and at most 255 octets in DNS wire form
(RFC 1034 §3.1: one length octet per label plus the root octet). -/
def validHostFqdn (d : Bytes) : Bool :=
  let body := if d.getLast? = some 46 then d.dropLast else d
  let labels := splitOnByte 46 body
  !body.isEmpty && labels.all validHostLabel &&
  (labels.map (fun l => l.length + 1)).sum + 1 ≤ 255

/- States no RFC rule: a check of `validHostFqdn` on fixed host names. -/
example : validHostFqdn (nm "client.example.com") = true ∧
    validHostFqdn (nm "client.example.com.") = true ∧
    validHostFqdn (nm "3com.example") = true ∧
    validHostFqdn [] = false ∧ validHostFqdn (nm "foo bar") = false ∧
    validHostFqdn (nm "a..b") = false := by decide

/- RFC text (verbatim):
RFC 4251 6:
   In this protocol, all algorithm and method identifiers MUST be
   printable US-ASCII, non-empty strings no longer than 64 characters.
   Names MUST be case-sensitive.

   o  Names that do not contain an at-sign ("@") are reserved to be
      assigned by IETF CONSENSUS.  Examples include "3des-cbc", "sha-1",
      "hmac-sha1", and "zlib" (the doublequotes are not part of the
      name).  Names of this format are only valid if they are first
      registered with the IANA.  Registered names MUST NOT contain an
      at-sign ("@"), comma (","), whitespace, control characters (ASCII
      codes 32 or less), or the ASCII code 127 (DEL).  Names are case-
      sensitive, and MUST NOT be longer than 64 characters.

   o  Anyone can define additional algorithms or methods by using names
      in the format name@domainname, e.g., "ourcipher-cbc@example.com".
      The format of the part preceding the at-sign is not specified;
      however, these names MUST be printable US-ASCII strings, and MUST
      NOT contain the comma character (","), whitespace, control
      characters (ASCII codes 32 or less), or the ASCII code 127 (DEL).
      They MUST have only a single at-sign in them.  The part following
      the at-sign MUST be a valid, fully qualified domain name [RFC1034]
      controlled by the person or organization defining the name.  Names
      are case-sensitive, and MUST NOT be longer than 64 characters.  It
      is up to each domain how it manages its local namespace.  It
      should be noted that these names resemble STD 11 [RFC0822] email
      addresses.  This is purely coincidental and has nothing to do with
      STD 11 [RFC0822].

RFC 4253 10:
   After the key exchange, the client requests a service.  The service
   is identified by a name.  The format of names and procedures for
   defining new names are defined in [SSH-ARCH] and [SSH-NUMBERS].

RFC 4254 5.4:
   'request type' names follow the DNS extensibility naming convention
   outlined in [SSH-ARCH] and [SSH-NUMBERS].

RFC 4254 6.5:
   Subsystem names follow the DNS extensibility naming convention
   outlined in [SSH-NUMBERS].
-/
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

/- RFC text (verbatim):
RFC 4251 6:
   o  Names that do not contain an at-sign ("@") are reserved to be
      assigned by IETF CONSENSUS.  Examples include "3des-cbc", "sha-1",
      "hmac-sha1", and "zlib" (the doublequotes are not part of the
      name).  Names of this format are only valid if they are first
      registered with the IANA.  Registered names MUST NOT contain an
      at-sign ("@"), comma (","), whitespace, control characters (ASCII
      codes 32 or less), or the ASCII code 127 (DEL).  Names are case-
      sensitive, and MUST NOT be longer than 64 characters.
-/
/-- RFC 4251 §6 examples and counter-examples, checked. -/
example : validAlgName (nm "3des-cbc") = true := by decide
/- RFC text (verbatim):
RFC 4251 6:
   o  Anyone can define additional algorithms or methods by using names
      in the format name@domainname, e.g., "ourcipher-cbc@example.com".
      The format of the part preceding the at-sign is not specified;
      however, these names MUST be printable US-ASCII strings, and MUST
      NOT contain the comma character (","), whitespace, control
      characters (ASCII codes 32 or less), or the ASCII code 127 (DEL).
      They MUST have only a single at-sign in them.  The part following
      the at-sign MUST be a valid, fully qualified domain name [RFC1034]
      controlled by the person or organization defining the name.  Names
      are case-sensitive, and MUST NOT be longer than 64 characters.  It
      is up to each domain how it manages its local namespace.  It
      should be noted that these names resemble STD 11 [RFC0822] email
      addresses.  This is purely coincidental and has nothing to do with
      STD 11 [RFC0822].
-/
example : validAlgName (nm "ourcipher-cbc@example.com") = true := by decide
/- RFC text (verbatim):
RFC 4251 6:
   o  Anyone can define additional algorithms or methods by using names
      in the format name@domainname, e.g., "ourcipher-cbc@example.com".
      The format of the part preceding the at-sign is not specified;
      however, these names MUST be printable US-ASCII strings, and MUST
      NOT contain the comma character (","), whitespace, control
      characters (ASCII codes 32 or less), or the ASCII code 127 (DEL).
      They MUST have only a single at-sign in them.  The part following
      the at-sign MUST be a valid, fully qualified domain name [RFC1034]
      controlled by the person or organization defining the name.  Names
      are case-sensitive, and MUST NOT be longer than 64 characters.  It
      is up to each domain how it manages its local namespace.  It
      should be noted that these names resemble STD 11 [RFC0822] email
      addresses.  This is purely coincidental and has nothing to do with
      STD 11 [RFC0822].
-/
example : validAlgName (nm "a@b@example.com") = false := by decide
/- RFC text (verbatim):
RFC 4251 6:
   o  Names that do not contain an at-sign ("@") are reserved to be
      assigned by IETF CONSENSUS.  Examples include "3des-cbc", "sha-1",
      "hmac-sha1", and "zlib" (the doublequotes are not part of the
      name).  Names of this format are only valid if they are first
      registered with the IANA.  Registered names MUST NOT contain an
      at-sign ("@"), comma (","), whitespace, control characters (ASCII
      codes 32 or less), or the ASCII code 127 (DEL).  Names are case-
      sensitive, and MUST NOT be longer than 64 characters.
-/
example : validAlgName (nm "aes,cbc") = false := by decide
/- RFC text (verbatim):
RFC 4251 6:
   o  Names that do not contain an at-sign ("@") are reserved to be
      assigned by IETF CONSENSUS.  Examples include "3des-cbc", "sha-1",
      "hmac-sha1", and "zlib" (the doublequotes are not part of the
      name).  Names of this format are only valid if they are first
      registered with the IANA.  Registered names MUST NOT contain an
      at-sign ("@"), comma (","), whitespace, control characters (ASCII
      codes 32 or less), or the ASCII code 127 (DEL).  Names are case-
      sensitive, and MUST NOT be longer than 64 characters.
-/
example : validAlgName (nm "aes cbc") = false := by decide
/- RFC text (verbatim):
RFC 3066 2.1:
    Language-Tag = Primary-subtag *( "-" Subtag )
-/
example : validLangTag (nm "en-US") = true ∧ validLangTag [] = true ∧
    validLangTag (nm "toolongtag") = false := by decide

/-! ## RFC 4251 §5 data types: decoding -/

/- States no RFC rule: the reasons a payload fails to decode; each constructor names the RFC rule it breaks. -/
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

/- States no RFC rule: the decoder's state monad over a payload. -/
/-- Decoders read a payload left to right. -/
abbrev Parser := StateT Bytes (Except DecodeError)

/- RFC text (verbatim):
RFC 4251 5:
      A byte represents an arbitrary 8-bit value (octet).  Fixed length
      data is sometimes represented as an array of bytes, written
      byte[n], where n is the number of bytes in the array.
-/
def pByte : Parser UInt8 := fun s =>
  match s with
  | [] => .error .truncated
  | b :: r => .ok (b, r)

/- RFC text (verbatim):
RFC 4251 5:
      A byte represents an arbitrary 8-bit value (octet).  Fixed length
      data is sometimes represented as an array of bytes, written
      byte[n], where n is the number of bytes in the array.
-/
def pTake (n : Nat) : Parser Bytes := fun s =>
  if s.length < n then .error .truncated else .ok (s.take n, s.drop n)

/- RFC text (verbatim):
RFC 4254 4:
      byte      SSH_MSG_GLOBAL_REQUEST
      string    request name in US-ASCII only
      boolean   want reply
      ....      request-specific data follows
-/
/-- The rest of the payload ("...." type-specific data). -/
def pRest : Parser Bytes := fun s => .ok (s, [])

/- States no RFC rule: the decoder's check that a fixed-format message has no bytes after its last field (see the header). -/
/-- The payload must be fully consumed. -/
def pEnd : Parser Unit := fun s =>
  if s.isEmpty then .ok ((), []) else .error .trailing

/- RFC text (verbatim):
RFC 4251 5:
      Represents a 32-bit unsigned integer.  Stored as four bytes in the
      order of decreasing significance (network byte order).  For
      example: the value 699921578 (0x29b7f4aa) is stored as 29 b7 f4
      aa.
-/
/-- RFC 4251 §5 uint32: four bytes, most significant first. -/
def pU32 : Parser UInt32 := do
  let b ← pTake 4
  pure (UInt32.ofNat (beVal b))

/- RFC text (verbatim):
RFC 4251 5:
      Represents a 64-bit unsigned integer.  Stored as eight bytes in
      the order of decreasing significance (network byte order).
-/
/-- RFC 4251 §5 uint64: eight bytes, most significant first. -/
def pU64 : Parser UInt64 := do
  let b ← pTake 8
  pure (UInt64.ofNat (beVal b))

/- RFC text (verbatim):
RFC 4251 5:
      A boolean value is stored as a single byte.  The value 0
      represents FALSE, and the value 1 represents TRUE.  All non-zero
      values MUST be interpreted as TRUE; however, applications MUST NOT
      store values other than 0 and 1.
-/
/-- RFC 4251 §5 boolean: one byte; 0 is FALSE and "All non-zero values MUST be
interpreted as TRUE". A receiver never rejects a boolean. -/
def pBool : Parser Bool := do
  let b ← pByte
  pure (b != 0)

/- RFC text (verbatim):
RFC 4251 5:
      Arbitrary length binary string.  Strings are allowed to contain
      arbitrary binary data, including null characters and 8-bit
      characters.  They are stored as a uint32 containing its length
      (number of bytes that follow) and zero (= empty string) or more
      bytes that are the value of the string.  Terminating null
      characters are not used.

      Strings are also used to store text.  In that case, US-ASCII is
      used for internal names, and ISO-10646 UTF-8 for text that might
      be displayed to the user.  The terminating null character SHOULD
      NOT normally be stored in the string.  For example: the US-ASCII
      string "testing" is represented as 00 00 00 07 t e s t i n g.  The
      UTF-8 mapping does not alter the encoding of US-ASCII characters.
-/
/-- RFC 4251 §5 string: uint32 length, then exactly that many bytes. -/
def pStr : Parser Bytes := do
  let n ← pU32
  pTake n.toNat

/- RFC text (verbatim):
RFC 4251 5:
      Represents multiple precision integers in two's complement format,
      stored as a string, 8 bits per byte, MSB first.  Negative numbers
      have the value 1 as the most significant bit of the first byte of
      the data partition.  If the most significant bit would be set for
      a positive number, the number MUST be preceded by a zero byte.
      Unnecessary leading bytes with the value 0 or 255 MUST NOT be
      included.  The value zero MUST be stored as a string with zero
      bytes of data.

      By convention, a number that is used in modular computations in
      Z_n SHOULD be represented in the range 0 <= x < n.
-/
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

/- RFC text (verbatim):
RFC 4251 5:
      Represents multiple precision integers in two's complement format,
      stored as a string, 8 bits per byte, MSB first.  Negative numbers
      have the value 1 as the most significant bit of the first byte of
      the data partition.  If the most significant bit would be set for
      a positive number, the number MUST be preceded by a zero byte.
      Unnecessary leading bytes with the value 0 or 255 MUST NOT be
      included.  The value zero MUST be stored as a string with zero
      bytes of data.

      By convention, a number that is used in modular computations in
      Z_n SHOULD be represented in the range 0 <= x < n.
-/
/-- RFC 4251 §5 mpint, value: two's complement, most significant byte first;
"Negative numbers have the value 1 as the most significant bit of the first
byte". -/
def twosVal (d : Bytes) : Int :=
  match d with
  | [] => 0
  | b :: _ =>
    if 128 ≤ b then (beVal d : Int) - (2 ^ (8 * d.length) : Nat)
    else (beVal d : Int)

/- RFC text (verbatim):
RFC 4251 5:
      Represents multiple precision integers in two's complement format,
      stored as a string, 8 bits per byte, MSB first.  Negative numbers
      have the value 1 as the most significant bit of the first byte of
      the data partition.  If the most significant bit would be set for
      a positive number, the number MUST be preceded by a zero byte.
      Unnecessary leading bytes with the value 0 or 255 MUST NOT be
      included.  The value zero MUST be stored as a string with zero
      bytes of data.

      By convention, a number that is used in modular computations in
      Z_n SHOULD be represented in the range 0 <= x < n.
-/
/-- RFC 4251 §5 mpint: a string holding the minimal two's complement form.
Non-minimal forms are not mpints and are rejected. -/
def pMpint : Parser Int := do
  let d ← pStr
  if mpintMinimal d then pure (twosVal d) else throw .mpintNotMinimal

/- RFC text (verbatim):
RFC 4251 5:
      A string containing a comma-separated list of names.  A name-list
      is represented as a uint32 containing its length (number of bytes
      that follow) followed by a comma-separated list of zero or more
      names.  A name MUST have a non-zero length, and it MUST NOT
      contain a comma (",").  As this is a list of names, all of the
      elements contained are names and MUST be in US-ASCII.  Context may
      impose additional restrictions on the names.  For example, the
      names in a name-list may have to be a list of valid algorithm
      identifiers (see Section 6 below), or a list of [RFC3066] language
      tags.  The order of the names in a name-list may or may not be
      significant.  Again, this depends on the context in which the list
      is used.  Terminating null characters MUST NOT be used, neither
      for the individual names, nor for the list as a whole.
-/
/-- RFC 4251 §5 name: "A name MUST have a non-zero length, and it MUST NOT
contain a comma", "MUST be in US-ASCII", and "Terminating null characters MUST
NOT be used ... for the individual names". The comma rule holds by
construction since names are split at commas. -/
def validListName (n : Bytes) : Bool :=
  !n.isEmpty && n.all isAscii && n.getLast? != some 0

/- RFC text (verbatim):
RFC 4251 5:
      A string containing a comma-separated list of names.  A name-list
      is represented as a uint32 containing its length (number of bytes
      that follow) followed by a comma-separated list of zero or more
      names.  A name MUST have a non-zero length, and it MUST NOT
      contain a comma (",").  As this is a list of names, all of the
      elements contained are names and MUST be in US-ASCII.  Context may
      impose additional restrictions on the names.  For example, the
      names in a name-list may have to be a list of valid algorithm
      identifiers (see Section 6 below), or a list of [RFC3066] language
      tags.  The order of the names in a name-list may or may not be
      significant.  Again, this depends on the context in which the list
      is used.  Terminating null characters MUST NOT be used, neither
      for the individual names, nor for the list as a whole.
-/
/-- RFC 4251 §5 name-list contents: the empty string is the empty list;
otherwise the comma-separated names, each a valid name. -/
def splitNameList (d : Bytes) : Option (List Bytes) :=
  if d.isEmpty then some []
  else
    let parts := splitOnByte 44 d
    if parts.all validListName then some parts else none

/- RFC text (verbatim):
RFC 4251 5:
      A string containing a comma-separated list of names.  A name-list
      is represented as a uint32 containing its length (number of bytes
      that follow) followed by a comma-separated list of zero or more
      names.  A name MUST have a non-zero length, and it MUST NOT
      contain a comma (",").  As this is a list of names, all of the
      elements contained are names and MUST be in US-ASCII.  Context may
      impose additional restrictions on the names.  For example, the
      names in a name-list may have to be a list of valid algorithm
      identifiers (see Section 6 below), or a list of [RFC3066] language
      tags.  The order of the names in a name-list may or may not be
      significant.  Again, this depends on the context in which the list
      is used.  Terminating null characters MUST NOT be used, neither
      for the individual names, nor for the list as a whole.
-/
/-- RFC 4251 §5 name-list. -/
def pNameList : Parser (List Bytes) := do
  let d ← pStr
  match splitNameList d with
  | some l => pure l
  | none => throw .badNameList

/-! ## RFC 4251 §5 data types: encoding -/

/- RFC text (verbatim):
RFC 4251 5:
      Represents a 32-bit unsigned integer.  Stored as four bytes in the
      order of decreasing significance (network byte order).  For
      example: the value 699921578 (0x29b7f4aa) is stored as 29 b7 f4
      aa.
-/
def encU32 (x : UInt32) : Bytes := beNat 4 x.toNat
/- RFC text (verbatim):
RFC 4251 5:
      Represents a 64-bit unsigned integer.  Stored as eight bytes in
      the order of decreasing significance (network byte order).
-/
def encU64 (x : UInt64) : Bytes := beNat 8 x.toNat

/- RFC text (verbatim):
RFC 4251 5:
      A boolean value is stored as a single byte.  The value 0
      represents FALSE, and the value 1 represents TRUE.  All non-zero
      values MUST be interpreted as TRUE; however, applications MUST NOT
      store values other than 0 and 1.
-/
/-- "applications MUST NOT store values other than 0 and 1". -/
def encBool (b : Bool) : Bytes := [if b then 1 else 0]

/- RFC text (verbatim):
RFC 4251 5:
      Arbitrary length binary string.  Strings are allowed to contain
      arbitrary binary data, including null characters and 8-bit
      characters.  They are stored as a uint32 containing its length
      (number of bytes that follow) and zero (= empty string) or more
      bytes that are the value of the string.  Terminating null
      characters are not used.

      Strings are also used to store text.  In that case, US-ASCII is
      used for internal names, and ISO-10646 UTF-8 for text that might
      be displayed to the user.  The terminating null character SHOULD
      NOT normally be stored in the string.  For example: the US-ASCII
      string "testing" is represented as 00 00 00 07 t e s t i n g.  The
      UTF-8 mapping does not alter the encoding of US-ASCII characters.
-/
/-- A string is its uint32 length and its bytes. The length must fit in a
uint32 (`FitsU32`); the packet-length limit (`SendPacket`) implies it. -/
def encStr (s : Bytes) : Bytes := beNat 4 s.length ++ s

/- RFC text (verbatim):
RFC 4251 5:
      Arbitrary length binary string.  Strings are allowed to contain
      arbitrary binary data, including null characters and 8-bit
      characters.  They are stored as a uint32 containing its length
      (number of bytes that follow) and zero (= empty string) or more
      bytes that are the value of the string.  Terminating null
      characters are not used.

      Strings are also used to store text.  In that case, US-ASCII is
      used for internal names, and ISO-10646 UTF-8 for text that might
      be displayed to the user.  The terminating null character SHOULD
      NOT normally be stored in the string.  For example: the US-ASCII
      string "testing" is represented as 00 00 00 07 t e s t i n g.  The
      UTF-8 mapping does not alter the encoding of US-ASCII characters.
-/
def FitsU32 (s : Bytes) : Prop := s.length < 2 ^ 32

/- States no RFC rule: the bit length of a natural number, used by `mpintBytes`. -/
/-- Bit length of a natural number (0 for 0). Structural on a fuel bound. -/
def bitLenAux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, x => if x = 0 then 0 else 1 + bitLenAux fuel (x / 2)

/- States no RFC rule: the bit length of a natural number, used by `mpintBytes` and `SignatureSendValid`. -/
def bitLen (x : Nat) : Nat := bitLenAux x x

/- RFC text (verbatim):
RFC 4251 5:
      Represents multiple precision integers in two's complement format,
      stored as a string, 8 bits per byte, MSB first.  Negative numbers
      have the value 1 as the most significant bit of the first byte of
      the data partition.  If the most significant bit would be set for
      a positive number, the number MUST be preceded by a zero byte.
      Unnecessary leading bytes with the value 0 or 255 MUST NOT be
      included.  The value zero MUST be stored as a string with zero
      bytes of data.

      By convention, a number that is used in modular computations in
      Z_n SHOULD be represented in the range 0 <= x < n.
-/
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

/- RFC text (verbatim):
RFC 4251 5:
      Represents multiple precision integers in two's complement format,
      stored as a string, 8 bits per byte, MSB first.  Negative numbers
      have the value 1 as the most significant bit of the first byte of
      the data partition.  If the most significant bit would be set for
      a positive number, the number MUST be preceded by a zero byte.
      Unnecessary leading bytes with the value 0 or 255 MUST NOT be
      included.  The value zero MUST be stored as a string with zero
      bytes of data.

      By convention, a number that is used in modular computations in
      Z_n SHOULD be represented in the range 0 <= x < n.
-/
/-- The mpint encoding relation of RFC 4251 §5: `d` represents `v` iff it is
minimal and its two's complement value is `v`. `mpintBytes` computes it. -/
def MpintRep (v : Int) (d : Bytes) : Prop := mpintMinimal d = true ∧ twosVal d = v

/- RFC text (verbatim):
RFC 4251 5:
      Represents multiple precision integers in two's complement format,
      stored as a string, 8 bits per byte, MSB first.  Negative numbers
      have the value 1 as the most significant bit of the first byte of
      the data partition.  If the most significant bit would be set for
      a positive number, the number MUST be preceded by a zero byte.
      Unnecessary leading bytes with the value 0 or 255 MUST NOT be
      included.  The value zero MUST be stored as a string with zero
      bytes of data.

      By convention, a number that is used in modular computations in
      Z_n SHOULD be represented in the range 0 <= x < n.
-/
def encMpint (v : Int) : Bytes := encStr (mpintBytes v)

/- RFC text (verbatim):
RFC 4251 5:
      A string containing a comma-separated list of names.  A name-list
      is represented as a uint32 containing its length (number of bytes
      that follow) followed by a comma-separated list of zero or more
      names.  A name MUST have a non-zero length, and it MUST NOT
      contain a comma (",").  As this is a list of names, all of the
      elements contained are names and MUST be in US-ASCII.  Context may
      impose additional restrictions on the names.  For example, the
      names in a name-list may have to be a list of valid algorithm
      identifiers (see Section 6 below), or a list of [RFC3066] language
      tags.  The order of the names in a name-list may or may not be
      significant.  Again, this depends on the context in which the list
      is used.  Terminating null characters MUST NOT be used, neither
      for the individual names, nor for the list as a whole.
-/
/-- A name-list is a string of the names joined by commas. -/
def encNameList (l : List Bytes) : Bytes := encStr (joinWith 44 l)

/- RFC text (verbatim):
RFC 4251 5:
      Represents a 32-bit unsigned integer.  Stored as four bytes in the
      order of decreasing significance (network byte order).  For
      example: the value 699921578 (0x29b7f4aa) is stored as 29 b7 f4
      aa.
-/
/-- RFC 4251 §5 examples, checked. -/
example : encU32 699921578 = [0x29, 0xb7, 0xf4, 0xaa] := by decide
/- RFC text (verbatim):
RFC 4251 5:
         0                  00 00 00 00
-/
example : mpintBytes 0 = [] := by decide
/- RFC text (verbatim):
RFC 4251 5:
         9a378f9b2e332a7    00 00 00 08 09 a3 78 f9 b2 e3 32 a7
-/
example : mpintBytes 0x9a378f9b2e332a7 = [0x09, 0xa3, 0x78, 0xf9, 0xb2, 0xe3, 0x32, 0xa7] := by
  decide
/- RFC text (verbatim):
RFC 4251 5:
         80                 00 00 00 02 00 80
-/
example : mpintBytes 0x80 = [0x00, 0x80] := by decide
/- RFC text (verbatim):
RFC 4251 5:
         -1234              00 00 00 02 ed cc
-/
example : mpintBytes (-0x1234) = [0xed, 0xcc] := by decide
/- RFC text (verbatim):
RFC 4251 5:
         -deadbeef          00 00 00 05 ff 21 52 41 11
-/
example : mpintBytes (-0xdeadbeef) = [0xff, 0x21, 0x52, 0x41, 0x11] := by decide
/- RFC text (verbatim):
RFC 4251 5:
         -deadbeef          00 00 00 05 ff 21 52 41 11
-/
example : twosVal [0xff, 0x21, 0x52, 0x41, 0x11] = -0xdeadbeef := by decide
/- RFC text (verbatim):
RFC 4251 5:
      Represents multiple precision integers in two's complement format,
      stored as a string, 8 bits per byte, MSB first.  Negative numbers
      have the value 1 as the most significant bit of the first byte of
      the data partition.  If the most significant bit would be set for
      a positive number, the number MUST be preceded by a zero byte.
      Unnecessary leading bytes with the value 0 or 255 MUST NOT be
      included.  The value zero MUST be stored as a string with zero
      bytes of data.
-/
example : mpintMinimal [0x00, 0x80] = true ∧ mpintMinimal [0x00, 0x7f] = false ∧
    mpintMinimal [0xff, 0x80] = false ∧ mpintMinimal [0xff] = true := by decide
/- RFC text (verbatim):
RFC 4251 5:
       (), the empty name-list    00 00 00 00
-/
example : splitNameList [] = some [] := by decide
/- RFC text (verbatim):
RFC 4251 5:
       ("zlib,none")              00 00 00 09 7a 6c 69 62 2c 6e 6f 6e 65
-/
example : splitNameList [0x7a, 0x6c, 0x69, 0x62, 0x2c, 0x6e, 0x6f, 0x6e, 0x65] =
    some [[0x7a, 0x6c, 0x69, 0x62], [0x6e, 0x6f, 0x6e, 0x65]] := by decide
/- RFC text (verbatim):
RFC 4251 5:
      A string containing a comma-separated list of names.  A name-list
      is represented as a uint32 containing its length (number of bytes
      that follow) followed by a comma-separated list of zero or more
      names.  A name MUST have a non-zero length, and it MUST NOT
      contain a comma (",").  As this is a list of names, all of the
      elements contained are names and MUST be in US-ASCII.  Context may
      impose additional restrictions on the names.  For example, the
      names in a name-list may have to be a list of valid algorithm
      identifiers (see Section 6 below), or a list of [RFC3066] language
      tags.  The order of the names in a name-list may or may not be
      significant.  Again, this depends on the context in which the list
      is used.  Terminating null characters MUST NOT be used, neither
      for the individual names, nor for the list as a whole.
-/
example : splitNameList [0x7a, 0x2c] = none := by decide

/-! ## RFC 4251 §7, RFC 4253 §12, RFC 4252 §6, RFC 4254 §9: message numbers -/

/- RFC text (verbatim):
RFC 4253 12:
         SSH_MSG_DISCONNECT             1
-/
def SSH_MSG_DISCONNECT : UInt8 := 1
/- RFC text (verbatim):
RFC 4253 12:
         SSH_MSG_IGNORE                 2
-/
def SSH_MSG_IGNORE : UInt8 := 2
/- RFC text (verbatim):
RFC 4253 12:
         SSH_MSG_UNIMPLEMENTED          3
-/
def SSH_MSG_UNIMPLEMENTED : UInt8 := 3
/- RFC text (verbatim):
RFC 4253 12:
         SSH_MSG_DEBUG                  4
-/
def SSH_MSG_DEBUG : UInt8 := 4
/- RFC text (verbatim):
RFC 4253 12:
         SSH_MSG_SERVICE_REQUEST        5
-/
def SSH_MSG_SERVICE_REQUEST : UInt8 := 5
/- RFC text (verbatim):
RFC 4253 12:
         SSH_MSG_SERVICE_ACCEPT         6
-/
def SSH_MSG_SERVICE_ACCEPT : UInt8 := 6
/- RFC text (verbatim):
RFC 4253 12:
         SSH_MSG_KEXINIT                20
-/
def SSH_MSG_KEXINIT : UInt8 := 20
/- RFC text (verbatim):
RFC 4253 12:
         SSH_MSG_NEWKEYS                21
-/
def SSH_MSG_NEWKEYS : UInt8 := 21
/- RFC text (verbatim):
RFC 4253 8:
   First, the client sends the following:

      byte      SSH_MSG_KEXDH_INIT
      mpint     e

RFC 4253 12:
   Note that numbers 30-49 are used for kex packets.  Different kex
   methods may reuse message numbers in this range.
-/
/- Note (not RFC text): RFC 4250 section 4.1.2 (the initial Message ID assignments), RFC 4253 section 8 (the message format) and RFC 4253 section 12 (the summary of numbers) give this message no number; section 12 says "numbers 30-49 are used for kex packets". 30 is the number deployed implementations use. -/
def SSH_MSG_KEXDH_INIT : UInt8 := 30
/- RFC text (verbatim):
RFC 4253 8:
   The server then responds with the following:

      byte      SSH_MSG_KEXDH_REPLY
      string    server public host key and certificates (K_S)
      mpint     f
      string    signature of H

RFC 4253 12:
   Note that numbers 30-49 are used for kex packets.  Different kex
   methods may reuse message numbers in this range.
-/
/- Note (not RFC text): RFC 4250 section 4.1.2 (the initial Message ID assignments), RFC 4253 section 8 (the message format) and RFC 4253 section 12 (the summary of numbers) give this message no number; section 12 says "numbers 30-49 are used for kex packets". 31 is the number deployed implementations use. -/
def SSH_MSG_KEXDH_REPLY : UInt8 := 31
/- RFC text (verbatim):
RFC 4252 6:
      SSH_MSG_USERAUTH_REQUEST            50
-/
def SSH_MSG_USERAUTH_REQUEST : UInt8 := 50
/- RFC text (verbatim):
RFC 4252 6:
      SSH_MSG_USERAUTH_FAILURE            51
-/
def SSH_MSG_USERAUTH_FAILURE : UInt8 := 51
/- RFC text (verbatim):
RFC 4252 6:
      SSH_MSG_USERAUTH_SUCCESS            52
-/
def SSH_MSG_USERAUTH_SUCCESS : UInt8 := 52
/- RFC text (verbatim):
RFC 4252 6:
      SSH_MSG_USERAUTH_BANNER             53
-/
def SSH_MSG_USERAUTH_BANNER : UInt8 := 53
/- RFC text (verbatim):
RFC 4252 7:
   The following method-specific message numbers are used by the
   "publickey" authentication method.

      SSH_MSG_USERAUTH_PK_OK              60
-/
def SSH_MSG_USERAUTH_PK_OK : UInt8 := 60
/- RFC text (verbatim):
RFC 4252 8:
      SSH_MSG_USERAUTH_PASSWD_CHANGEREQ   60
-/
def SSH_MSG_USERAUTH_PASSWD_CHANGEREQ : UInt8 := 60
/- RFC text (verbatim):
RFC 4254 9:
            SSH_MSG_GLOBAL_REQUEST                  80
-/
def SSH_MSG_GLOBAL_REQUEST : UInt8 := 80
/- RFC text (verbatim):
RFC 4254 9:
            SSH_MSG_REQUEST_SUCCESS                 81
-/
def SSH_MSG_REQUEST_SUCCESS : UInt8 := 81
/- RFC text (verbatim):
RFC 4254 9:
            SSH_MSG_REQUEST_FAILURE                 82
-/
def SSH_MSG_REQUEST_FAILURE : UInt8 := 82
/- RFC text (verbatim):
RFC 4254 9:
            SSH_MSG_CHANNEL_OPEN                    90
-/
def SSH_MSG_CHANNEL_OPEN : UInt8 := 90
/- RFC text (verbatim):
RFC 4254 9:
            SSH_MSG_CHANNEL_OPEN_CONFIRMATION       91
-/
def SSH_MSG_CHANNEL_OPEN_CONFIRMATION : UInt8 := 91
/- RFC text (verbatim):
RFC 4254 9:
            SSH_MSG_CHANNEL_OPEN_FAILURE            92
-/
def SSH_MSG_CHANNEL_OPEN_FAILURE : UInt8 := 92
/- RFC text (verbatim):
RFC 4254 9:
            SSH_MSG_CHANNEL_WINDOW_ADJUST           93
-/
def SSH_MSG_CHANNEL_WINDOW_ADJUST : UInt8 := 93
/- RFC text (verbatim):
RFC 4254 9:
            SSH_MSG_CHANNEL_DATA                    94
-/
def SSH_MSG_CHANNEL_DATA : UInt8 := 94
/- RFC text (verbatim):
RFC 4254 9:
            SSH_MSG_CHANNEL_EXTENDED_DATA           95
-/
def SSH_MSG_CHANNEL_EXTENDED_DATA : UInt8 := 95
/- RFC text (verbatim):
RFC 4254 9:
            SSH_MSG_CHANNEL_EOF                     96
-/
def SSH_MSG_CHANNEL_EOF : UInt8 := 96
/- RFC text (verbatim):
RFC 4254 9:
            SSH_MSG_CHANNEL_CLOSE                   97
-/
def SSH_MSG_CHANNEL_CLOSE : UInt8 := 97
/- RFC text (verbatim):
RFC 4254 9:
            SSH_MSG_CHANNEL_REQUEST                 98
-/
def SSH_MSG_CHANNEL_REQUEST : UInt8 := 98
/- RFC text (verbatim):
RFC 4254 9:
            SSH_MSG_CHANNEL_SUCCESS                 99
-/
def SSH_MSG_CHANNEL_SUCCESS : UInt8 := 99
/- RFC text (verbatim):
RFC 4254 9:
            SSH_MSG_CHANNEL_FAILURE                100
-/
def SSH_MSG_CHANNEL_FAILURE : UInt8 := 100

/- RFC text (verbatim):
RFC 4251 7:
   SSH packets have message numbers in the range 1 to 255.  These
   numbers have been allocated as follows:

      1 to 19    Transport layer generic (e.g., disconnect, ignore,
                 debug, etc.)
      20 to 29   Algorithm negotiation
      30 to 49   Key exchange method specific (numbers can be reused
                 for different authentication methods)

      50 to 59   User authentication generic
      60 to 79   User authentication method specific (numbers can be
                 reused for different authentication methods)

      80 to 89   Connection protocol generic
      90 to 127  Channel related messages

      128 to 191 Reserved

      192 to 255 Local extensions
-/
/-- RFC 4251 §7 ranges. -/
def isTransportGeneric (n : Nat) : Bool := 1 ≤ n && n ≤ 19
/- RFC text (verbatim):
RFC 4251 7:
   SSH packets have message numbers in the range 1 to 255.  These
   numbers have been allocated as follows:

      1 to 19    Transport layer generic (e.g., disconnect, ignore,
                 debug, etc.)
      20 to 29   Algorithm negotiation
      30 to 49   Key exchange method specific (numbers can be reused
                 for different authentication methods)

      50 to 59   User authentication generic
      60 to 79   User authentication method specific (numbers can be
                 reused for different authentication methods)

      80 to 89   Connection protocol generic
      90 to 127  Channel related messages

      128 to 191 Reserved

      192 to 255 Local extensions
-/
def isAlgNegotiation (n : Nat) : Bool := 20 ≤ n && n ≤ 29
/- RFC text (verbatim):
RFC 4251 7:
   SSH packets have message numbers in the range 1 to 255.  These
   numbers have been allocated as follows:

      1 to 19    Transport layer generic (e.g., disconnect, ignore,
                 debug, etc.)
      20 to 29   Algorithm negotiation
      30 to 49   Key exchange method specific (numbers can be reused
                 for different authentication methods)

      50 to 59   User authentication generic
      60 to 79   User authentication method specific (numbers can be
                 reused for different authentication methods)

      80 to 89   Connection protocol generic
      90 to 127  Channel related messages

      128 to 191 Reserved

      192 to 255 Local extensions

RFC 4253 12:
   Note that numbers 30-49 are used for kex packets.  Different kex
   methods may reuse message numbers in this range.
-/
def isKexMethodSpecific (n : Nat) : Bool := 30 ≤ n && n ≤ 49
/- RFC text (verbatim):
RFC 4251 7:
   SSH packets have message numbers in the range 1 to 255.  These
   numbers have been allocated as follows:

      1 to 19    Transport layer generic (e.g., disconnect, ignore,
                 debug, etc.)
      20 to 29   Algorithm negotiation
      30 to 49   Key exchange method specific (numbers can be reused
                 for different authentication methods)

      50 to 59   User authentication generic
      60 to 79   User authentication method specific (numbers can be
                 reused for different authentication methods)

      80 to 89   Connection protocol generic
      90 to 127  Channel related messages

      128 to 191 Reserved

      192 to 255 Local extensions
-/
def isUserauthGeneric (n : Nat) : Bool := 50 ≤ n && n ≤ 59
/- RFC text (verbatim):
RFC 4251 7:
   SSH packets have message numbers in the range 1 to 255.  These
   numbers have been allocated as follows:

      1 to 19    Transport layer generic (e.g., disconnect, ignore,
                 debug, etc.)
      20 to 29   Algorithm negotiation
      30 to 49   Key exchange method specific (numbers can be reused
                 for different authentication methods)

      50 to 59   User authentication generic
      60 to 79   User authentication method specific (numbers can be
                 reused for different authentication methods)

      80 to 89   Connection protocol generic
      90 to 127  Channel related messages

      128 to 191 Reserved

      192 to 255 Local extensions

RFC 4252 6:
   In addition to the above, there is a range of message numbers (60 to
   79) reserved for method-specific messages.  These messages are only
   sent by the server (client sends only SSH_MSG_USERAUTH_REQUEST
   messages).  Different authentication methods reuse the same message
   numbers.
-/
def isUserauthMethodSpecific (n : Nat) : Bool := 60 ≤ n && n ≤ 79
/- RFC text (verbatim):
RFC 4251 7:
   SSH packets have message numbers in the range 1 to 255.  These
   numbers have been allocated as follows:

      1 to 19    Transport layer generic (e.g., disconnect, ignore,
                 debug, etc.)
      20 to 29   Algorithm negotiation
      30 to 49   Key exchange method specific (numbers can be reused
                 for different authentication methods)

      50 to 59   User authentication generic
      60 to 79   User authentication method specific (numbers can be
                 reused for different authentication methods)

      80 to 89   Connection protocol generic
      90 to 127  Channel related messages

      128 to 191 Reserved

      192 to 255 Local extensions
-/
def isConnectionRange (n : Nat) : Bool := 80 ≤ n && n ≤ 127

/- RFC text (verbatim):
RFC 4253 12:
   The following is a summary of messages and their associated message
   number.

RFC 4252 6:
   All message numbers used by this authentication protocol are in the
   range from 50 to 79, which is part of the range reserved for
   protocols running on top of the SSH transport layer protocol.

RFC 4254 9:
   The following is a summary of messages and their associated message
   number.
-/
/-- The numbers whose meaning the assigned RFCs fix independently of the
method in progress (RFC 4253 §12, RFC 4252 §6, RFC 4254 §9). -/
def fixedNumbers : List Nat :=
  [1, 2, 3, 4, 5, 6, 20, 21, 50, 51, 52, 53, 80, 81, 82] ++ (List.range 11).map (· + 90)

/-! ## RFC 4253 §11.1 and RFC 4254 §5.1, §5.2: code tables -/

/- RFC text (verbatim):
RFC 4253 11.1:
      SSH_DISCONNECT_HOST_NOT_ALLOWED_TO_CONNECT             1
-/
/-- RFC 4253 §11.1 disconnect reason codes. -/
def SSH_DISCONNECT_HOST_NOT_ALLOWED_TO_CONNECT : UInt32 := 1
/- RFC text (verbatim):
RFC 4253 11.1:
      SSH_DISCONNECT_PROTOCOL_ERROR                          2
-/
def SSH_DISCONNECT_PROTOCOL_ERROR : UInt32 := 2
/- RFC text (verbatim):
RFC 4253 11.1:
      SSH_DISCONNECT_KEY_EXCHANGE_FAILED                     3
-/
def SSH_DISCONNECT_KEY_EXCHANGE_FAILED : UInt32 := 3
/- RFC text (verbatim):
RFC 4253 11.1:
      SSH_DISCONNECT_RESERVED                                4
-/
def SSH_DISCONNECT_RESERVED : UInt32 := 4
/- RFC text (verbatim):
RFC 4253 11.1:
      SSH_DISCONNECT_MAC_ERROR                               5
-/
def SSH_DISCONNECT_MAC_ERROR : UInt32 := 5
/- RFC text (verbatim):
RFC 4253 11.1:
      SSH_DISCONNECT_COMPRESSION_ERROR                       6
-/
def SSH_DISCONNECT_COMPRESSION_ERROR : UInt32 := 6
/- RFC text (verbatim):
RFC 4253 11.1:
      SSH_DISCONNECT_SERVICE_NOT_AVAILABLE                   7
-/
def SSH_DISCONNECT_SERVICE_NOT_AVAILABLE : UInt32 := 7
/- RFC text (verbatim):
RFC 4253 11.1:
      SSH_DISCONNECT_PROTOCOL_VERSION_NOT_SUPPORTED          8
-/
def SSH_DISCONNECT_PROTOCOL_VERSION_NOT_SUPPORTED : UInt32 := 8
/- RFC text (verbatim):
RFC 4253 11.1:
      SSH_DISCONNECT_HOST_KEY_NOT_VERIFIABLE                 9
-/
def SSH_DISCONNECT_HOST_KEY_NOT_VERIFIABLE : UInt32 := 9
/- RFC text (verbatim):
RFC 4253 11.1:
      SSH_DISCONNECT_CONNECTION_LOST                        10
-/
def SSH_DISCONNECT_CONNECTION_LOST : UInt32 := 10
/- RFC text (verbatim):
RFC 4253 11.1:
      SSH_DISCONNECT_BY_APPLICATION                         11
-/
def SSH_DISCONNECT_BY_APPLICATION : UInt32 := 11
/- RFC text (verbatim):
RFC 4253 11.1:
      SSH_DISCONNECT_TOO_MANY_CONNECTIONS                   12
-/
def SSH_DISCONNECT_TOO_MANY_CONNECTIONS : UInt32 := 12
/- RFC text (verbatim):
RFC 4253 11.1:
      SSH_DISCONNECT_AUTH_CANCELLED_BY_USER                 13
-/
def SSH_DISCONNECT_AUTH_CANCELLED_BY_USER : UInt32 := 13
/- RFC text (verbatim):
RFC 4253 11.1:
      SSH_DISCONNECT_NO_MORE_AUTH_METHODS_AVAILABLE         14
-/
def SSH_DISCONNECT_NO_MORE_AUTH_METHODS_AVAILABLE : UInt32 := 14
/- RFC text (verbatim):
RFC 4253 11.1:
      SSH_DISCONNECT_ILLEGAL_USER_NAME                      15
-/
def SSH_DISCONNECT_ILLEGAL_USER_NAME : UInt32 := 15

/- RFC text (verbatim):
RFC 4253 11.1:
      byte      SSH_MSG_DISCONNECT
      uint32    reason code
      string    description in ISO-10646 UTF-8 encoding [RFC3629]
      string    language tag [RFC3066]

   The sender MUST NOT send or receive any data after this message, and
   the recipient MUST NOT accept any data after receiving this message.
   The Disconnection Message 'description' string gives a more specific
   explanation in a human-readable form.  The Disconnection Message
   'reason code' gives the reason in a more machine-readable format
   (suitable for localization), and can have the values as displayed in
   the table below.  Note that the decimal representation is displayed
   in this table for readability, but the values are actually uint32
   values.

           Symbolic name                                reason code
           -------------                                -----------
      SSH_DISCONNECT_HOST_NOT_ALLOWED_TO_CONNECT             1
      SSH_DISCONNECT_PROTOCOL_ERROR                          2
      SSH_DISCONNECT_KEY_EXCHANGE_FAILED                     3
      SSH_DISCONNECT_RESERVED                                4
      SSH_DISCONNECT_MAC_ERROR                               5
      SSH_DISCONNECT_COMPRESSION_ERROR                       6
      SSH_DISCONNECT_SERVICE_NOT_AVAILABLE                   7
      SSH_DISCONNECT_PROTOCOL_VERSION_NOT_SUPPORTED          8
      SSH_DISCONNECT_HOST_KEY_NOT_VERIFIABLE                 9
      SSH_DISCONNECT_CONNECTION_LOST                        10
      SSH_DISCONNECT_BY_APPLICATION                         11
      SSH_DISCONNECT_TOO_MANY_CONNECTIONS                   12
      SSH_DISCONNECT_AUTH_CANCELLED_BY_USER                 13
      SSH_DISCONNECT_NO_MORE_AUTH_METHODS_AVAILABLE         14
      SSH_DISCONNECT_ILLEGAL_USER_NAME                      15

   Requests for assignments of new Disconnection Message 'reason code'
   values (and associated 'description' text) in the range of 0x00000010
   to 0xFDFFFFFF MUST be done through the IETF CONSENSUS method, as
   described in [RFC2434].  The Disconnection Message 'reason code'
   values in the range of 0xFE000000 through 0xFFFFFFFF are reserved for
   PRIVATE USE.  As noted, the actual instructions to the IANA are in
   [SSH-NUMBERS].
-/
/-- RFC 4253 §11.1: a sender uses a code from the table (1-15) or the PRIVATE
USE range 0xFE000000-0xFFFFFFFF. Codes 0x10-0xFDFFFFFF are reserved for IETF
CONSENSUS assignment and none is assigned by the assigned RFCs. A receiver
accepts any uint32 ("All implementations MUST be able to process this
message"). -/
def disconnectReasonSendable (c : UInt32) : Bool :=
  (1 ≤ c && c ≤ 15) || 0xFE000000 ≤ c

/- RFC text (verbatim):
RFC 4254 5.1:
            SSH_OPEN_ADMINISTRATIVELY_PROHIBITED          1
-/
/-- RFC 4254 §5.1 channel open failure reason codes. -/
def SSH_OPEN_ADMINISTRATIVELY_PROHIBITED : UInt32 := 1
/- RFC text (verbatim):
RFC 4254 5.1:
            SSH_OPEN_CONNECT_FAILED                       2
-/
def SSH_OPEN_CONNECT_FAILED : UInt32 := 2
/- RFC text (verbatim):
RFC 4254 5.1:
            SSH_OPEN_UNKNOWN_CHANNEL_TYPE                 3
-/
def SSH_OPEN_UNKNOWN_CHANNEL_TYPE : UInt32 := 3
/- RFC text (verbatim):
RFC 4254 5.1:
            SSH_OPEN_RESOURCE_SHORTAGE                    4
-/
def SSH_OPEN_RESOURCE_SHORTAGE : UInt32 := 4

/- RFC text (verbatim):
RFC 4254 5.1:
      byte      SSH_MSG_CHANNEL_OPEN_FAILURE
      uint32    recipient channel
      uint32    reason code
      string    description in ISO-10646 UTF-8 encoding [RFC3629]
      string    language tag [RFC3066]

   The SSH_MSG_CHANNEL_OPEN_FAILURE 'reason code' values are defined in
   the following table.  Note that the values for the 'reason code' are
   given in decimal format for readability, but they are actually uint32
   values.

             Symbolic name                           reason code
             -------------                           -----------
            SSH_OPEN_ADMINISTRATIVELY_PROHIBITED          1
            SSH_OPEN_CONNECT_FAILED                       2
            SSH_OPEN_UNKNOWN_CHANNEL_TYPE                 3
            SSH_OPEN_RESOURCE_SHORTAGE                    4

   Requests for assignments of new SSH_MSG_CHANNEL_OPEN 'reason code'
   values (and associated 'description' text) in the range of 0x00000005
   to 0xFDFFFFFF MUST be done through the IETF CONSENSUS method, as
   described in [RFC2434].  The IANA will not assign Channel Connection
   Failure 'reason code' values in the range of 0xFE000000 to
   0xFFFFFFFF.  Channel Connection Failure 'reason code' values in that
   range are left for PRIVATE USE, as described in [RFC2434].
-/
/-- RFC 4254 §5.1: table codes 1-4 or PRIVATE USE 0xFE000000-0xFFFFFFFF. -/
def openFailureReasonSendable (c : UInt32) : Bool :=
  (1 ≤ c && c ≤ 4) || 0xFE000000 ≤ c

/- RFC text (verbatim):
RFC 4254 5.2:
             SSH_EXTENDED_DATA_STDERR               1
-/
/-- RFC 4254 §5.2 extended data type codes. -/
def SSH_EXTENDED_DATA_STDERR : UInt32 := 1

/- RFC text (verbatim):
RFC 4254 5.2:
      byte      SSH_MSG_CHANNEL_EXTENDED_DATA
      uint32    recipient channel
      uint32    data_type_code
      string    data

   Currently, only the following type is defined.  Note that the value
   for the 'data_type_code' is given in decimal format for readability,
   but the values are actually uint32 values.

               Symbolic name                  data_type_code
               -------------                  --------------
             SSH_EXTENDED_DATA_STDERR               1

   Extended Channel Data Transfer 'data_type_code' values MUST be
   assigned sequentially.  Requests for assignments of new Extended
   Channel Data Transfer 'data_type_code' values and their associated
   Extended Channel Data Transfer 'data' strings, in the range of
   0x00000002 to 0xFDFFFFFF, MUST be done through the IETF CONSENSUS
   method as described in [RFC2434].  The IANA will not assign Extended
   Channel Data Transfer 'data_type_code' values in the range of
   0xFE000000 to 0xFFFFFFFF.  Extended Channel Data Transfer
   'data_type_code' values in that range are left for PRIVATE USE, as
   described in [RFC2434].  As is noted, the actual instructions to the
   IANA are in [SSH-NUMBERS].
-/
/-- RFC 4254 §5.2: code 1 or PRIVATE USE 0xFE000000-0xFFFFFFFF. -/
def extendedDataCodeSendable (c : UInt32) : Bool := c = 1 || 0xFE000000 ≤ c

/-! ## Message values -/

/- RFC text (verbatim):
RFC 4253 7.1:
      byte         SSH_MSG_KEXINIT
      byte[16]     cookie (random bytes)
      name-list    kex_algorithms
      name-list    server_host_key_algorithms
      name-list    encryption_algorithms_client_to_server
      name-list    encryption_algorithms_server_to_client
      name-list    mac_algorithms_client_to_server
      name-list    mac_algorithms_server_to_client
      name-list    compression_algorithms_client_to_server
      name-list    compression_algorithms_server_to_client
      name-list    languages_client_to_server
      name-list    languages_server_to_client
      boolean      first_kex_packet_follows
      uint32       0 (reserved for future extension)

   Each of the algorithm name-lists MUST be a comma-separated list of
   algorithm names (see Algorithm Naming in [SSH-ARCH] and additional
   information in [SSH-NUMBERS]).  Each supported (allowed) algorithm
   MUST be listed in order of preference, from most to least.

   The first algorithm in each name-list MUST be the preferred (guessed)
   algorithm.  Each name-list MUST contain at least one algorithm name.

      cookie
         The 'cookie' MUST be a random value generated by the sender.
         Its purpose is to make it impossible for either side to fully
         determine the keys and the session identifier.

      kex_algorithms
         Key exchange algorithms were defined above.  The first
         algorithm MUST be the preferred (and guessed) algorithm.  If
         both sides make the same guess, that algorithm MUST be used.
         Otherwise, the following algorithm MUST be used to choose a key
         exchange method: Iterate over client's kex algorithms, one at a
         time.  Choose the first algorithm that satisfies the following
         conditions:

         +  the server also supports the algorithm,

         +  if the algorithm requires an encryption-capable host key,
            there is an encryption-capable algorithm on the server's
            server_host_key_algorithms that is also supported by the
            client, and

         +  if the algorithm requires a signature-capable host key,
            there is a signature-capable algorithm on the server's
            server_host_key_algorithms that is also supported by the
            client.

      If no algorithm satisfying all these conditions can be found, the
      connection fails, and both sides MUST disconnect.

      server_host_key_algorithms
         A name-list of the algorithms supported for the server host
         key.  The server lists the algorithms for which it has host
         keys; the client lists the algorithms that it is willing to
         accept.  There MAY be multiple host keys for a host, possibly
         with different algorithms.

      encryption_algorithms
         A name-list of acceptable symmetric encryption algorithms (also
         known as ciphers) in order of preference.  The chosen
         encryption algorithm to each direction MUST be the first
         algorithm on the client's name-list that is also on the
         server's name-list.  If there is no such algorithm, both sides
         MUST disconnect.

      mac_algorithms
         A name-list of acceptable MAC algorithms in order of
         preference.  The chosen MAC algorithm MUST be the first
         algorithm on the client's name-list that is also on the
         server's name-list.  If there is no such algorithm, both sides
         MUST disconnect.

      compression_algorithms
         A name-list of acceptable compression algorithms in order of
         preference.  The chosen compression algorithm MUST be the first
         algorithm on the client's name-list that is also on the
         server's name-list.  If there is no such algorithm, both sides
         MUST disconnect.

      languages
         This is a name-list of language tags in order of preference
         [RFC3066].  Both parties MAY ignore this name-list.  If there
         are no language preferences, this name-list SHOULD be empty as
         defined in Section 5 of [SSH-ARCH].  Language tags SHOULD NOT
         be present unless they are known to be needed by the sending
         party.

      first_kex_packet_follows
         Indicates whether a guessed key exchange packet follows.  If a
         guessed packet will be sent, this MUST be TRUE.  If no guessed
         packet will be sent, this MUST be FALSE.
-/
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

/- RFC text (verbatim):
RFC 4252 5:
   The following 'method name' values are defined.

      "publickey"             REQUIRED
      "password"              OPTIONAL
      "hostbased"             OPTIONAL
      "none"                  NOT RECOMMENDED

RFC 4252 7:
      byte      SSH_MSG_USERAUTH_REQUEST
      string    user name in ISO-10646 UTF-8 encoding [RFC3629]
      string    service name in US-ASCII
      string    "publickey"
      boolean   FALSE
      string    public key algorithm name
      string    public key blob

      byte      SSH_MSG_USERAUTH_REQUEST
      string    user name
      string    service name
      string    "publickey"
      boolean   TRUE
      string    public key algorithm name
      string    public key to be used for authentication
      string    signature

RFC 4252 8:
      byte      SSH_MSG_USERAUTH_REQUEST
      string    user name
      string    service name
      string    "password"
      boolean   FALSE
      string    plaintext password in ISO-10646 UTF-8 encoding [RFC3629]

      byte      SSH_MSG_USERAUTH_REQUEST
      string    user name
      string    service name
      string    "password"
      boolean   TRUE
      string    plaintext old password in ISO-10646 UTF-8 encoding
                 [RFC3629]
      string    plaintext new password in ISO-10646 UTF-8 encoding
                 [RFC3629]

RFC 4252 9:
      byte      SSH_MSG_USERAUTH_REQUEST
      string    user name
      string    service name
      string    "hostbased"
      string    public key algorithm for host key
      string    public host key and certificates for client host
      string    client host name expressed as the FQDN in US-ASCII
      string    user name on the client host in ISO-10646 UTF-8 encoding
                 [RFC3629]
      string    signature
-/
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

/- RFC text (verbatim):
RFC 4254 4:
      byte      SSH_MSG_GLOBAL_REQUEST
      string    request name in US-ASCII only
      boolean   want reply
      ....      request-specific data follows

RFC 4254 7.1:
      byte      SSH_MSG_GLOBAL_REQUEST
      string    "tcpip-forward"
      boolean   want reply
      string    address to bind (e.g., "0.0.0.0")
      uint32    port number to bind

      byte      SSH_MSG_GLOBAL_REQUEST
      string    "cancel-tcpip-forward"
      boolean   want reply
      string    address_to_bind (e.g., "127.0.0.1")
      uint32    port number to bind
-/
/-- RFC 4254 §4, §7.1: global request kinds. -/
inductive GlobalReq where
  | tcpipForward (addr : Bytes) (port : UInt32)
  | cancelTcpipForward (addr : Bytes) (port : UInt32)
  | other («name» data : Bytes)
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 4254 5.1:
      byte      SSH_MSG_CHANNEL_OPEN
      string    channel type in US-ASCII only
      uint32    sender channel
      uint32    initial window size
      uint32    maximum packet size
      ....      channel type specific data follows

RFC 4254 6.1:
      byte      SSH_MSG_CHANNEL_OPEN
      string    "session"
      uint32    sender channel
      uint32    initial window size
      uint32    maximum packet size

RFC 4254 6.3.2:
      byte      SSH_MSG_CHANNEL_OPEN
      string    "x11"
      uint32    sender channel
      uint32    initial window size
      uint32    maximum packet size
      string    originator address (e.g., "192.168.7.38")
      uint32    originator port

RFC 4254 7.2:
      byte      SSH_MSG_CHANNEL_OPEN
      string    "forwarded-tcpip"
      uint32    sender channel
      uint32    initial window size
      uint32    maximum packet size
      string    address that was connected
      uint32    port that was connected
      string    originator IP address
      uint32    originator port

      byte      SSH_MSG_CHANNEL_OPEN
      string    "direct-tcpip"
      uint32    sender channel
      uint32    initial window size
      uint32    maximum packet size
      string    host to connect
      uint32    port to connect
      string    originator IP address
      uint32    originator port
-/
/-- RFC 4254 §5.1, §6.1, §6.3.2, §7.2: channel types and their open data. -/
inductive ChanType where
  | session
  | x11 (origAddr : Bytes) (origPort : UInt32)
  | forwardedTcpip (connAddr : Bytes) (connPort : UInt32) (origAddr : Bytes) (origPort : UInt32)
  | directTcpip (host : Bytes) (port : UInt32) (origAddr : Bytes) (origPort : UInt32)
  | other («name» data : Bytes)
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 4254 5.4:
      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    request type in US-ASCII characters only
      boolean   want reply
      ....      type-specific data follows

RFC 4254 6.2:
      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    "pty-req"
      boolean   want_reply
      string    TERM environment variable value (e.g., vt100)
      uint32    terminal width, characters (e.g., 80)
      uint32    terminal height, rows (e.g., 24)
      uint32    terminal width, pixels (e.g., 640)
      uint32    terminal height, pixels (e.g., 480)
      string    encoded terminal modes

RFC 4254 6.3.1:
      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    "x11-req"
      boolean   want reply
      boolean   single connection
      string    x11 authentication protocol
      string    x11 authentication cookie
      uint32    x11 screen number

RFC 4254 6.4:
      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    "env"
      boolean   want reply
      string    variable name
      string    variable value

RFC 4254 6.5:
      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    "shell"
      boolean   want reply

      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    "exec"
      boolean   want reply
      string    command

      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    "subsystem"
      boolean   want reply
      string    subsystem name

RFC 4254 6.7:
      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    "window-change"
      boolean   FALSE
      uint32    terminal width, columns
      uint32    terminal height, rows
      uint32    terminal width, pixels
      uint32    terminal height, pixels

RFC 4254 6.8:
      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    "xon-xoff"
      boolean   FALSE
      boolean   client can do

RFC 4254 6.9:
      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    "signal"
      boolean   FALSE
      string    signal name (without the "SIG" prefix)

RFC 4254 6.10:
      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    "exit-status"
      boolean   FALSE
      uint32    exit_status

      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    "exit-signal"
      boolean   FALSE
      string    signal name (without the "SIG" prefix)
      boolean   core dumped
      string    error message in ISO-10646 UTF-8 encoding
      string    language tag [RFC3066]
-/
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

/- RFC text (verbatim):
RFC 4253 11.1:
      byte      SSH_MSG_DISCONNECT
      uint32    reason code
      string    description in ISO-10646 UTF-8 encoding [RFC3629]
      string    language tag [RFC3066]

RFC 4253 11.2:
      byte      SSH_MSG_IGNORE
      string    data

RFC 4253 11.4:
      byte      SSH_MSG_UNIMPLEMENTED
      uint32    packet sequence number of rejected message

RFC 4253 11.3:
      byte      SSH_MSG_DEBUG
      boolean   always_display
      string    message in ISO-10646 UTF-8 encoding [RFC3629]
      string    language tag [RFC3066]

RFC 4253 10:
      byte      SSH_MSG_SERVICE_REQUEST
      string    service name

      byte      SSH_MSG_SERVICE_ACCEPT
      string    service name

RFC 4253 7.1:
      byte         SSH_MSG_KEXINIT
      byte[16]     cookie (random bytes)
      name-list    kex_algorithms
      name-list    server_host_key_algorithms
      name-list    encryption_algorithms_client_to_server
      name-list    encryption_algorithms_server_to_client
      name-list    mac_algorithms_client_to_server
      name-list    mac_algorithms_server_to_client
      name-list    compression_algorithms_client_to_server
      name-list    compression_algorithms_server_to_client
      name-list    languages_client_to_server
      name-list    languages_server_to_client
      boolean      first_kex_packet_follows
      uint32       0 (reserved for future extension)

RFC 4253 7.3:
      byte      SSH_MSG_NEWKEYS

RFC 4253 8:
      byte      SSH_MSG_KEXDH_INIT
      mpint     e

      byte      SSH_MSG_KEXDH_REPLY
      string    server public host key and certificates (K_S)
      mpint     f
      string    signature of H

RFC 4253 12:
   Note that numbers 30-49 are used for kex packets.  Different kex
   methods may reuse message numbers in this range.

RFC 4252 5:
      byte      SSH_MSG_USERAUTH_REQUEST
      string    user name in ISO-10646 UTF-8 encoding [RFC3629]
      string    service name in US-ASCII
      string    method name in US-ASCII
      ....      method specific fields

RFC 4252 5.1:
      byte         SSH_MSG_USERAUTH_FAILURE
      name-list    authentications that can continue
      boolean      partial success

      byte      SSH_MSG_USERAUTH_SUCCESS

RFC 4252 5.4:
      byte      SSH_MSG_USERAUTH_BANNER
      string    message in ISO-10646 UTF-8 encoding [RFC3629]
      string    language tag [RFC3066]

RFC 4252 7:
      byte      SSH_MSG_USERAUTH_PK_OK
      string    public key algorithm name from the request
      string    public key blob from the request

RFC 4252 8:
      byte      SSH_MSG_USERAUTH_PASSWD_CHANGEREQ
      string    prompt in ISO-10646 UTF-8 encoding [RFC3629]
      string    language tag [RFC3066]

RFC 4254 4:
      byte      SSH_MSG_GLOBAL_REQUEST
      string    request name in US-ASCII only
      boolean   want reply
      ....      request-specific data follows

      byte      SSH_MSG_REQUEST_SUCCESS
      ....     response specific data

      byte      SSH_MSG_REQUEST_FAILURE

RFC 4254 5.1:
      byte      SSH_MSG_CHANNEL_OPEN
      string    channel type in US-ASCII only
      uint32    sender channel
      uint32    initial window size
      uint32    maximum packet size
      ....      channel type specific data follows

      byte      SSH_MSG_CHANNEL_OPEN_CONFIRMATION
      uint32    recipient channel
      uint32    sender channel
      uint32    initial window size
      uint32    maximum packet size
      ....      channel type specific data follows

      byte      SSH_MSG_CHANNEL_OPEN_FAILURE
      uint32    recipient channel
      uint32    reason code
      string    description in ISO-10646 UTF-8 encoding [RFC3629]
      string    language tag [RFC3066]

RFC 4254 5.2:
      byte      SSH_MSG_CHANNEL_WINDOW_ADJUST
      uint32    recipient channel
      uint32    bytes to add

      byte      SSH_MSG_CHANNEL_EXTENDED_DATA
      uint32    recipient channel
      uint32    data_type_code
      string    data

RFC 4254 5.3:
      byte      SSH_MSG_CHANNEL_EOF
      uint32    recipient channel

      byte      SSH_MSG_CHANNEL_CLOSE
      uint32    recipient channel

RFC 4254 5.4:
      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    request type in US-ASCII characters only
      boolean   want reply
      ....      type-specific data follows

      byte      SSH_MSG_CHANNEL_SUCCESS
      uint32    recipient channel
      byte      SSH_MSG_CHANNEL_FAILURE
      uint32    recipient channel

RFC 4254 5.2:
   Data transfer is done with messages of the following type.

RFC 4253 11.4:
   An implementation MUST respond to all unrecognized messages with an
   SSH_MSG_UNIMPLEMENTED message in the order in which the messages were
   received.  Such messages MUST be otherwise ignored.  Later protocol
   versions may define other meanings for these message types.
-/
/-- Every message of the scope. `unrecognized` is a payload whose number has
no meaning in the current context (RFC 4253 §11.4). -/
/- RFC text (verbatim):
RFC 5656 4:
     The client sends:

        byte     SSH_MSG_KEX_ECDH_INIT
        string   Q_C, client's ephemeral public key octet string

     The server responds with:

        byte     SSH_MSG_KEX_ECDH_REPLY
        string   K_S, server's public host key
        string   Q_S, server's ephemeral public key octet string
        string   the signature on the exchange hash

RFC 5656 7.1:
        #define SSH_MSG_KEX_ECDH_INIT                30
        #define SSH_MSG_KEX_ECDH_REPLY               31

RFC 5656 7:
     The message numbers 30-49 are key-exchange-specific and in a private
     namespace defined in [RFC4250] that may be redefined by any key
     exchange method [RFC4253] without requiring an IANA registration
     process.

RFC 8731 3:
     The protocol flow, the SSH_MSG_KEX_ECDH_INIT and
     SSH_MSG_KEX_ECDH_REPLY messages, and the structure of the exchange
     hash are identical to Section 4 of [RFC5656].
-/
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
  /-- RFC 5656 §4: "byte SSH_MSG_KEX_ECDH_INIT string Q_C, client's
  ephemeral public key octet string" (also RFC 8731 §3). -/
  | kexEcdhInit (q : Bytes)
  /-- RFC 5656 §4: "byte SSH_MSG_KEX_ECDH_REPLY string K_S, server's public
  host key string Q_S, server's ephemeral public key octet string string
  the signature on the exchange hash". -/
  | kexEcdhReply (hostKey q sig : Bytes)
  /-- RFC 4419 §5: SSH_MSG_KEX_DH_GEX_REQUEST_OLD (30), "the client only
  sends "n"". -/
  | kexGexRequestOld (n : UInt32)
  /-- RFC 4419 §3: "byte SSH_MSG_KEY_DH_GEX_REQUEST uint32 min, minimal size
  in bits of an acceptable group uint32 n, preferred size in bits of the
  group the server will send uint32 max, maximal size in bits of an
  acceptable group" (34, §5). -/
  | kexGexRequest (min n max : UInt32)
  /-- RFC 4419 §3: "byte SSH_MSG_KEX_DH_GEX_GROUP mpint p, safe prime mpint
  g, generator for subgroup in GF(p)" (31). -/
  | kexGexGroup (p g : Int)
  /-- RFC 4419 §3: "byte SSH_MSG_KEX_DH_GEX_INIT mpint e" (32). -/
  | kexGexInit (e : Int)
  /-- RFC 4419 §3: "byte SSH_MSG_KEX_DH_GEX_REPLY string server public host
  key and certificates (K_S) mpint f string signature of H" (33). -/
  | kexGexReply (hostKey : Bytes) (f : Int) (sig : Bytes)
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

/- RFC text (verbatim):
RFC 4251 7:
      1 to 19    Transport layer generic (e.g., disconnect, ignore,
                 debug, etc.)
      20 to 29   Algorithm negotiation
      30 to 49   Key exchange method specific (numbers can be reused
                 for different authentication methods)

RFC 4253 12:
   Note that numbers 30-49 are used for kex packets.  Different kex
   methods may reuse message numbers in this range.
-/
/- RFC text (verbatim):
RFC 5656 4:
     The client sends:

        byte     SSH_MSG_KEX_ECDH_INIT
        string   Q_C, client's ephemeral public key octet string

     The server responds with:

        byte     SSH_MSG_KEX_ECDH_REPLY
        string   K_S, server's public host key
        string   Q_S, server's ephemeral public key octet string
        string   the signature on the exchange hash

RFC 5656 7.1:
        #define SSH_MSG_KEX_ECDH_INIT                30
        #define SSH_MSG_KEX_ECDH_REPLY               31

RFC 5656 7:
     The message numbers 30-49 are key-exchange-specific and in a private
     namespace defined in [RFC4250] that may be redefined by any key
     exchange method [RFC4253] without requiring an IANA registration
     process.

RFC 8731 3:
     The protocol flow, the SSH_MSG_KEX_ECDH_INIT and
     SSH_MSG_KEX_ECDH_REPLY messages, and the structure of the exchange
     hash are identical to Section 4 of [RFC5656].
-/
inductive KexMethodCtx where
  /-- diffie-hellman-group1-sha1, diffie-hellman-group14-sha1 (§8) or
  diffie-hellman-group14-sha256 (RFC 9142 §3.2.2): `dhGroupOf` is some. -/
  | dh
  /-- RFC 5656 §4 ("ecdh-sha2-*", `ecdhCurveOf`) and RFC 8731 §3
  ("curve25519-sha256", "curve448-sha512"): 30 is SSH_MSG_KEX_ECDH_INIT and
  31 SSH_MSG_KEX_ECDH_REPLY (RFC 5656 §7.1). -/
  | ecdh
  /-- RFC 4419 §4: "diffie-hellman-group-exchange-sha1" and
  "diffie-hellman-group-exchange-sha256" (`gexHashOf`): 30 to 34 are the
  messages of RFC 4419 §5. -/
  | gex
  /-- Any other key exchange method: its messages are outside this spec. -/
  | other
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 4252 6:
   In addition to the above, there is a range of message numbers (60 to
   79) reserved for method-specific messages.  These messages are only
   sent by the server (client sends only SSH_MSG_USERAUTH_REQUEST
   messages).  Different authentication methods reuse the same message
   numbers.

RFC 4252 7:
   The following method-specific message numbers are used by the
   "publickey" authentication method.

      SSH_MSG_USERAUTH_PK_OK              60
-/
inductive AuthCtx where
  /-- The last request sent was "publickey": 60 is SSH_MSG_USERAUTH_PK_OK. -/
  | publickey
  /-- The last request sent was "password": 60 is
  SSH_MSG_USERAUTH_PASSWD_CHANGEREQ. -/
  | password
  /-- Another method, or none: 60-79 have no meaning here. -/
  | other
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 4251 7:
      1 to 19    Transport layer generic (e.g., disconnect, ignore,
                 debug, etc.)
      20 to 29   Algorithm negotiation
      30 to 49   Key exchange method specific (numbers can be reused
                 for different authentication methods)

RFC 4252 6:
   In addition to the above, there is a range of message numbers (60 to
   79) reserved for method-specific messages.  These messages are only
   sent by the server (client sends only SSH_MSG_USERAUTH_REQUEST
   messages).  Different authentication methods reuse the same message
   numbers.

RFC 4254 5.4:
   This message does not consume window space and can be sent even if no
   window space is available.  The values of 'request type' are local to
   each channel type.
-/
structure Ctx where
  kex : Option KexMethodCtx
  auth : AuthCtx
  /-- RFC 4254 §5.4: request names are local to the channel type. -/
  channelType : Option ChanType := none
  deriving DecidableEq, Repr

/-! ## Message decoding -/

/- RFC text (verbatim):
RFC 4252 5:
   The following 'method name' values are defined.

      "publickey"             REQUIRED
      "password"              OPTIONAL
      "hostbased"             OPTIONAL
      "none"                  NOT RECOMMENDED

RFC 4252 7:
      byte      SSH_MSG_USERAUTH_REQUEST
      string    user name in ISO-10646 UTF-8 encoding [RFC3629]
      string    service name in US-ASCII
      string    "publickey"
      boolean   FALSE
      string    public key algorithm name
      string    public key blob

      byte      SSH_MSG_USERAUTH_REQUEST
      string    user name
      string    service name
      string    "publickey"
      boolean   TRUE
      string    public key algorithm name
      string    public key to be used for authentication
      string    signature

RFC 4252 8:
      byte      SSH_MSG_USERAUTH_REQUEST
      string    user name
      string    service name
      string    "password"
      boolean   FALSE
      string    plaintext password in ISO-10646 UTF-8 encoding [RFC3629]

      byte      SSH_MSG_USERAUTH_REQUEST
      string    user name
      string    service name
      string    "password"
      boolean   TRUE
      string    plaintext old password in ISO-10646 UTF-8 encoding
                 [RFC3629]
      string    plaintext new password in ISO-10646 UTF-8 encoding
                 [RFC3629]

RFC 4252 9:
      byte      SSH_MSG_USERAUTH_REQUEST
      string    user name
      string    service name
      string    "hostbased"
      string    public key algorithm for host key
      string    public host key and certificates for client host
      string    client host name expressed as the FQDN in US-ASCII
      string    user name on the client host in ISO-10646 UTF-8 encoding
                 [RFC3629]
      string    signature

RFC 4251 5:
      A boolean value is stored as a single byte.  The value 0
      represents FALSE, and the value 1 represents TRUE.  All non-zero
      values MUST be interpreted as TRUE; however, applications MUST NOT
      store values other than 0 and 1.
-/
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

/- RFC text (verbatim):
RFC 4254 4:
      byte      SSH_MSG_GLOBAL_REQUEST
      string    request name in US-ASCII only
      boolean   want reply
      ....      request-specific data follows

RFC 4254 7.1:
      byte      SSH_MSG_GLOBAL_REQUEST
      string    "tcpip-forward"
      boolean   want reply
      string    address to bind (e.g., "0.0.0.0")
      uint32    port number to bind

      byte      SSH_MSG_GLOBAL_REQUEST
      string    "cancel-tcpip-forward"
      boolean   want reply
      string    address_to_bind (e.g., "127.0.0.1")
      uint32    port number to bind
-/
/-- RFC 4254 §4, §7.1. -/
def pGlobalReq («name» : Bytes) : Parser GlobalReq :=
  if «name» = nm "tcpip-forward" then do
    let a ← pStr; let p ← pU32; pEnd; pure (.tcpipForward a p)
  else if «name» = nm "cancel-tcpip-forward" then do
    let a ← pStr; let p ← pU32; pEnd; pure (.cancelTcpipForward a p)
  else do
    let r ← pRest; pure (.other «name» r)

/- RFC text (verbatim):
RFC 4254 5.1:
      byte      SSH_MSG_CHANNEL_OPEN
      string    channel type in US-ASCII only
      uint32    sender channel
      uint32    initial window size
      uint32    maximum packet size
      ....      channel type specific data follows

RFC 4254 6.1:
      byte      SSH_MSG_CHANNEL_OPEN
      string    "session"
      uint32    sender channel
      uint32    initial window size
      uint32    maximum packet size

RFC 4254 6.3.2:
      byte      SSH_MSG_CHANNEL_OPEN
      string    "x11"
      uint32    sender channel
      uint32    initial window size
      uint32    maximum packet size
      string    originator address (e.g., "192.168.7.38")
      uint32    originator port

RFC 4254 7.2:
      byte      SSH_MSG_CHANNEL_OPEN
      string    "forwarded-tcpip"
      uint32    sender channel
      uint32    initial window size
      uint32    maximum packet size
      string    address that was connected
      uint32    port that was connected
      string    originator IP address
      uint32    originator port

      byte      SSH_MSG_CHANNEL_OPEN
      string    "direct-tcpip"
      uint32    sender channel
      uint32    initial window size
      uint32    maximum packet size
      string    host to connect
      uint32    port to connect
      string    originator IP address
      uint32    originator port
-/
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

/- RFC text (verbatim):
RFC 4254 5.4:
      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    request type in US-ASCII characters only
      boolean   want reply
      ....      type-specific data follows

RFC 4254 6.2:
      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    "pty-req"
      boolean   want_reply
      string    TERM environment variable value (e.g., vt100)
      uint32    terminal width, characters (e.g., 80)
      uint32    terminal height, rows (e.g., 24)
      uint32    terminal width, pixels (e.g., 640)
      uint32    terminal height, pixels (e.g., 480)
      string    encoded terminal modes

RFC 4254 6.3.1:
      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    "x11-req"
      boolean   want reply
      boolean   single connection
      string    x11 authentication protocol
      string    x11 authentication cookie
      uint32    x11 screen number

RFC 4254 6.4:
      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    "env"
      boolean   want reply
      string    variable name
      string    variable value

RFC 4254 6.5:
      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    "shell"
      boolean   want reply

      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    "exec"
      boolean   want reply
      string    command

      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    "subsystem"
      boolean   want reply
      string    subsystem name

RFC 4254 6.7:
      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    "window-change"
      boolean   FALSE
      uint32    terminal width, columns
      uint32    terminal height, rows
      uint32    terminal width, pixels
      uint32    terminal height, pixels

RFC 4254 6.8:
      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    "xon-xoff"
      boolean   FALSE
      boolean   client can do

RFC 4254 6.9:
      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    "signal"
      boolean   FALSE
      string    signal name (without the "SIG" prefix)

RFC 4254 6.10:
      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    "exit-status"
      boolean   FALSE
      uint32    exit_status

      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    "exit-signal"
      boolean   FALSE
      string    signal name (without the "SIG" prefix)
      boolean   core dumped
      string    error message in ISO-10646 UTF-8 encoding
      string    language tag [RFC3066]
-/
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

/- RFC text (verbatim):
RFC 4253 11.1:
      byte      SSH_MSG_DISCONNECT
      uint32    reason code
      string    description in ISO-10646 UTF-8 encoding [RFC3629]
      string    language tag [RFC3066]

RFC 4253 11.2:
      byte      SSH_MSG_IGNORE
      string    data

RFC 4253 11.4:
      byte      SSH_MSG_UNIMPLEMENTED
      uint32    packet sequence number of rejected message

RFC 4253 11.3:
      byte      SSH_MSG_DEBUG
      boolean   always_display
      string    message in ISO-10646 UTF-8 encoding [RFC3629]
      string    language tag [RFC3066]

RFC 4253 10:
      byte      SSH_MSG_SERVICE_REQUEST
      string    service name

      byte      SSH_MSG_SERVICE_ACCEPT
      string    service name

RFC 4253 7.1:
      byte         SSH_MSG_KEXINIT
      byte[16]     cookie (random bytes)
      name-list    kex_algorithms
      name-list    server_host_key_algorithms
      name-list    encryption_algorithms_client_to_server
      name-list    encryption_algorithms_server_to_client
      name-list    mac_algorithms_client_to_server
      name-list    mac_algorithms_server_to_client
      name-list    compression_algorithms_client_to_server
      name-list    compression_algorithms_server_to_client
      name-list    languages_client_to_server
      name-list    languages_server_to_client
      boolean      first_kex_packet_follows
      uint32       0 (reserved for future extension)

RFC 4253 7.3:
      byte      SSH_MSG_NEWKEYS

RFC 4253 8:
      byte      SSH_MSG_KEXDH_INIT
      mpint     e

      byte      SSH_MSG_KEXDH_REPLY
      string    server public host key and certificates (K_S)
      mpint     f
      string    signature of H

RFC 4253 12:
   Note that numbers 30-49 are used for kex packets.  Different kex
   methods may reuse message numbers in this range.

RFC 4252 5:
      byte      SSH_MSG_USERAUTH_REQUEST
      string    user name in ISO-10646 UTF-8 encoding [RFC3629]
      string    service name in US-ASCII
      string    method name in US-ASCII
      ....      method specific fields

RFC 4252 5.1:
      byte         SSH_MSG_USERAUTH_FAILURE
      name-list    authentications that can continue
      boolean      partial success

      byte      SSH_MSG_USERAUTH_SUCCESS

RFC 4252 5.4:
      byte      SSH_MSG_USERAUTH_BANNER
      string    message in ISO-10646 UTF-8 encoding [RFC3629]
      string    language tag [RFC3066]

RFC 4252 7:
      byte      SSH_MSG_USERAUTH_PK_OK
      string    public key algorithm name from the request
      string    public key blob from the request

RFC 4252 8:
      byte      SSH_MSG_USERAUTH_PASSWD_CHANGEREQ
      string    prompt in ISO-10646 UTF-8 encoding [RFC3629]
      string    language tag [RFC3066]

RFC 4254 4:
      byte      SSH_MSG_GLOBAL_REQUEST
      string    request name in US-ASCII only
      boolean   want reply
      ....      request-specific data follows

      byte      SSH_MSG_REQUEST_SUCCESS
      ....     response specific data

      byte      SSH_MSG_REQUEST_FAILURE

RFC 4254 5.1:
      byte      SSH_MSG_CHANNEL_OPEN
      string    channel type in US-ASCII only
      uint32    sender channel
      uint32    initial window size
      uint32    maximum packet size
      ....      channel type specific data follows

      byte      SSH_MSG_CHANNEL_OPEN_CONFIRMATION
      uint32    recipient channel
      uint32    sender channel
      uint32    initial window size
      uint32    maximum packet size
      ....      channel type specific data follows

      byte      SSH_MSG_CHANNEL_OPEN_FAILURE
      uint32    recipient channel
      uint32    reason code
      string    description in ISO-10646 UTF-8 encoding [RFC3629]
      string    language tag [RFC3066]

RFC 4254 5.2:
      byte      SSH_MSG_CHANNEL_WINDOW_ADJUST
      uint32    recipient channel
      uint32    bytes to add

      byte      SSH_MSG_CHANNEL_EXTENDED_DATA
      uint32    recipient channel
      uint32    data_type_code
      string    data

RFC 4254 5.3:
      byte      SSH_MSG_CHANNEL_EOF
      uint32    recipient channel

      byte      SSH_MSG_CHANNEL_CLOSE
      uint32    recipient channel

RFC 4254 5.4:
      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    request type in US-ASCII characters only
      boolean   want reply
      ....      type-specific data follows

      byte      SSH_MSG_CHANNEL_SUCCESS
      uint32    recipient channel
      byte      SSH_MSG_CHANNEL_FAILURE
      uint32    recipient channel

RFC 4254 5.2:
   Data transfer is done with messages of the following type.

RFC 4253 11.4:
   An implementation MUST respond to all unrecognized messages with an
   SSH_MSG_UNIMPLEMENTED message in the order in which the messages were
   received.  Such messages MUST be otherwise ignored.  Later protocol
   versions may define other meanings for these message types.

RFC 4254 5.4:
   This message does not consume window space and can be sent even if no
   window space is available.  The values of 'request type' are local to
   each channel type.
-/
/-- The body after the message number. -/
/- RFC text (verbatim):
RFC 5656 4:
     The client sends:

        byte     SSH_MSG_KEX_ECDH_INIT
        string   Q_C, client's ephemeral public key octet string

     The server responds with:

        byte     SSH_MSG_KEX_ECDH_REPLY
        string   K_S, server's public host key
        string   Q_S, server's ephemeral public key octet string
        string   the signature on the exchange hash

RFC 5656 7.1:
        #define SSH_MSG_KEX_ECDH_INIT                30
        #define SSH_MSG_KEX_ECDH_REPLY               31

RFC 5656 7:
     The message numbers 30-49 are key-exchange-specific and in a private
     namespace defined in [RFC4250] that may be redefined by any key
     exchange method [RFC4253] without requiring an IANA registration
     process.

RFC 8731 3:
     The protocol flow, the SSH_MSG_KEX_ECDH_INIT and
     SSH_MSG_KEX_ECDH_REPLY messages, and the structure of the exchange
     hash are identical to Section 4 of [RFC5656].
-/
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
  -- (RFC 5656 §4, §7.1: SSH_MSG_KEX_ECDH_INIT 30 and _REPLY 31 inside an ECDH
  -- exchange)
  | 30 =>
    match ctx.kex with
    | some .dh => do let e ← pMpint; pEnd; pure (.kexdhInit e)
    | some .ecdh => do let q ← pStr; pEnd; pure (.kexEcdhInit q)
    | some .gex => do let m ← pU32; pEnd; pure (.kexGexRequestOld m)
    | _ => do let r ← pRest; pure (.unrecognized n r)
  | 31 =>
    match ctx.kex with
    | some .dh => do
      let k ← pStr; let f ← pMpint; let s ← pStr; pEnd; pure (.kexdhReply k f s)
    | some .ecdh => do
      let k ← pStr; let q ← pStr; let s ← pStr; pEnd; pure (.kexEcdhReply k q s)
    | some .gex => do let p ← pMpint; let g ← pMpint; pEnd; pure (.kexGexGroup p g)
    | _ => do let r ← pRest; pure (.unrecognized n r)
  -- RFC 4419 §5: 32 to 34 inside a group exchange
  | 32 =>
    if ctx.kex = some .gex then do let e ← pMpint; pEnd; pure (.kexGexInit e)
    else do let r ← pRest; pure (.unrecognized n r)
  | 33 =>
    if ctx.kex = some .gex then do
      let k ← pStr; let f ← pMpint; let s ← pStr; pEnd; pure (.kexGexReply k f s)
    else do let r ← pRest; pure (.unrecognized n r)
  | 34 =>
    if ctx.kex = some .gex then do
      let a ← pU32; let m ← pU32; let b ← pU32; pEnd; pure (.kexGexRequest a m b)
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

/- RFC text (verbatim):
RFC 4253 6:
      payload
         The useful contents of the packet.  If compression has been
         negotiated, this field is compressed.  Initially, compression
         MUST be "none".

RFC 4251 7:
   SSH packets have message numbers in the range 1 to 255.  These
   numbers have been allocated as follows:
-/
/-- The meaning of a (decrypted, decompressed) payload. The first byte is the
message number (RFC 4251 §7). -/
def decodeMsg (ctx : Ctx) (payload : Bytes) : Except DecodeError Msg :=
  match payload with
  | [] => .error .emptyPayload
  | n :: body => (pBody ctx n).run' body

/-! ## Message encoding -/

/- RFC text (verbatim):
RFC 4252 5:
   The following 'method name' values are defined.

      "publickey"             REQUIRED
      "password"              OPTIONAL
      "hostbased"             OPTIONAL
      "none"                  NOT RECOMMENDED

RFC 4252 7:
      byte      SSH_MSG_USERAUTH_REQUEST
      string    user name in ISO-10646 UTF-8 encoding [RFC3629]
      string    service name in US-ASCII
      string    "publickey"
      boolean   FALSE
      string    public key algorithm name
      string    public key blob

      byte      SSH_MSG_USERAUTH_REQUEST
      string    user name
      string    service name
      string    "publickey"
      boolean   TRUE
      string    public key algorithm name
      string    public key to be used for authentication
      string    signature

RFC 4252 8:
      byte      SSH_MSG_USERAUTH_REQUEST
      string    user name
      string    service name
      string    "password"
      boolean   FALSE
      string    plaintext password in ISO-10646 UTF-8 encoding [RFC3629]

      byte      SSH_MSG_USERAUTH_REQUEST
      string    user name
      string    service name
      string    "password"
      boolean   TRUE
      string    plaintext old password in ISO-10646 UTF-8 encoding
                 [RFC3629]
      string    plaintext new password in ISO-10646 UTF-8 encoding
                 [RFC3629]

RFC 4252 9:
      byte      SSH_MSG_USERAUTH_REQUEST
      string    user name
      string    service name
      string    "hostbased"
      string    public key algorithm for host key
      string    public host key and certificates for client host
      string    client host name expressed as the FQDN in US-ASCII
      string    user name on the client host in ISO-10646 UTF-8 encoding
                 [RFC3629]
      string    signature

RFC 4251 5:
      A boolean value is stored as a single byte.  The value 0
      represents FALSE, and the value 1 represents TRUE.  All non-zero
      values MUST be interpreted as TRUE; however, applications MUST NOT
      store values other than 0 and 1.
-/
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

/- RFC text (verbatim):
RFC 4254 4:
      byte      SSH_MSG_GLOBAL_REQUEST
      string    request name in US-ASCII only
      boolean   want reply
      ....      request-specific data follows

RFC 4254 7.1:
      byte      SSH_MSG_GLOBAL_REQUEST
      string    "tcpip-forward"
      boolean   want reply
      string    address to bind (e.g., "0.0.0.0")
      uint32    port number to bind

      byte      SSH_MSG_GLOBAL_REQUEST
      string    "cancel-tcpip-forward"
      boolean   want reply
      string    address_to_bind (e.g., "127.0.0.1")
      uint32    port number to bind
-/
def encGlobalReq (w : Bool) : GlobalReq → Bytes
  | .tcpipForward a p => encStr (nm "tcpip-forward") ++ encBool w ++ encStr a ++ encU32 p
  | .cancelTcpipForward a p =>
    encStr (nm "cancel-tcpip-forward") ++ encBool w ++ encStr a ++ encU32 p
  | .other «name» d => encStr «name» ++ encBool w ++ d

/- RFC text (verbatim):
RFC 4254 5.1:
      byte      SSH_MSG_CHANNEL_OPEN
      string    channel type in US-ASCII only
      uint32    sender channel
      uint32    initial window size
      uint32    maximum packet size
      ....      channel type specific data follows

RFC 4254 6.1:
      byte      SSH_MSG_CHANNEL_OPEN
      string    "session"
      uint32    sender channel
      uint32    initial window size
      uint32    maximum packet size

RFC 4254 6.3.2:
      byte      SSH_MSG_CHANNEL_OPEN
      string    "x11"
      uint32    sender channel
      uint32    initial window size
      uint32    maximum packet size
      string    originator address (e.g., "192.168.7.38")
      uint32    originator port

RFC 4254 7.2:
      byte      SSH_MSG_CHANNEL_OPEN
      string    "forwarded-tcpip"
      uint32    sender channel
      uint32    initial window size
      uint32    maximum packet size
      string    address that was connected
      uint32    port that was connected
      string    originator IP address
      uint32    originator port

      byte      SSH_MSG_CHANNEL_OPEN
      string    "direct-tcpip"
      uint32    sender channel
      uint32    initial window size
      uint32    maximum packet size
      string    host to connect
      uint32    port to connect
      string    originator IP address
      uint32    originator port
-/
def chanTypeName : ChanType → Bytes
  | .session => nm "session"
  | .x11 .. => nm "x11"
  | .forwardedTcpip .. => nm "forwarded-tcpip"
  | .directTcpip .. => nm "direct-tcpip"
  | .other «name» _ => «name»

/- RFC text (verbatim):
RFC 4254 5.1:
      byte      SSH_MSG_CHANNEL_OPEN
      string    channel type in US-ASCII only
      uint32    sender channel
      uint32    initial window size
      uint32    maximum packet size
      ....      channel type specific data follows

RFC 4254 6.1:
      byte      SSH_MSG_CHANNEL_OPEN
      string    "session"
      uint32    sender channel
      uint32    initial window size
      uint32    maximum packet size

RFC 4254 6.3.2:
      byte      SSH_MSG_CHANNEL_OPEN
      string    "x11"
      uint32    sender channel
      uint32    initial window size
      uint32    maximum packet size
      string    originator address (e.g., "192.168.7.38")
      uint32    originator port

RFC 4254 7.2:
      byte      SSH_MSG_CHANNEL_OPEN
      string    "forwarded-tcpip"
      uint32    sender channel
      uint32    initial window size
      uint32    maximum packet size
      string    address that was connected
      uint32    port that was connected
      string    originator IP address
      uint32    originator port

      byte      SSH_MSG_CHANNEL_OPEN
      string    "direct-tcpip"
      uint32    sender channel
      uint32    initial window size
      uint32    maximum packet size
      string    host to connect
      uint32    port to connect
      string    originator IP address
      uint32    originator port
-/
def chanTypeData : ChanType → Bytes
  | .session => []
  | .x11 a p => encStr a ++ encU32 p
  | .forwardedTcpip a p oa op => encStr a ++ encU32 p ++ encStr oa ++ encU32 op
  | .directTcpip a p oa op => encStr a ++ encU32 p ++ encStr oa ++ encU32 op
  | .other _ d => d

/- RFC text (verbatim):
RFC 4254 5.4:
      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    request type in US-ASCII characters only
      boolean   want reply
      ....      type-specific data follows

RFC 4254 6.2:
      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    "pty-req"
      boolean   want_reply
      string    TERM environment variable value (e.g., vt100)
      uint32    terminal width, characters (e.g., 80)
      uint32    terminal height, rows (e.g., 24)
      uint32    terminal width, pixels (e.g., 640)
      uint32    terminal height, pixels (e.g., 480)
      string    encoded terminal modes

RFC 4254 6.3.1:
      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    "x11-req"
      boolean   want reply
      boolean   single connection
      string    x11 authentication protocol
      string    x11 authentication cookie
      uint32    x11 screen number

RFC 4254 6.4:
      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    "env"
      boolean   want reply
      string    variable name
      string    variable value

RFC 4254 6.5:
      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    "shell"
      boolean   want reply

      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    "exec"
      boolean   want reply
      string    command

      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    "subsystem"
      boolean   want reply
      string    subsystem name

RFC 4254 6.7:
      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    "window-change"
      boolean   FALSE
      uint32    terminal width, columns
      uint32    terminal height, rows
      uint32    terminal width, pixels
      uint32    terminal height, pixels

RFC 4254 6.8:
      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    "xon-xoff"
      boolean   FALSE
      boolean   client can do

RFC 4254 6.9:
      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    "signal"
      boolean   FALSE
      string    signal name (without the "SIG" prefix)

RFC 4254 6.10:
      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    "exit-status"
      boolean   FALSE
      uint32    exit_status

      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    "exit-signal"
      boolean   FALSE
      string    signal name (without the "SIG" prefix)
      boolean   core dumped
      string    error message in ISO-10646 UTF-8 encoding
      string    language tag [RFC3066]
-/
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

/- RFC text (verbatim):
RFC 4254 5.4:
      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    request type in US-ASCII characters only
      boolean   want reply
      ....      type-specific data follows

RFC 4254 6.2:
      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    "pty-req"
      boolean   want_reply
      string    TERM environment variable value (e.g., vt100)
      uint32    terminal width, characters (e.g., 80)
      uint32    terminal height, rows (e.g., 24)
      uint32    terminal width, pixels (e.g., 640)
      uint32    terminal height, pixels (e.g., 480)
      string    encoded terminal modes

RFC 4254 6.3.1:
      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    "x11-req"
      boolean   want reply
      boolean   single connection
      string    x11 authentication protocol
      string    x11 authentication cookie
      uint32    x11 screen number

RFC 4254 6.4:
      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    "env"
      boolean   want reply
      string    variable name
      string    variable value

RFC 4254 6.5:
      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    "shell"
      boolean   want reply

      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    "exec"
      boolean   want reply
      string    command

      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    "subsystem"
      boolean   want reply
      string    subsystem name

RFC 4254 6.7:
      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    "window-change"
      boolean   FALSE
      uint32    terminal width, columns
      uint32    terminal height, rows
      uint32    terminal width, pixels
      uint32    terminal height, pixels

RFC 4254 6.8:
      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    "xon-xoff"
      boolean   FALSE
      boolean   client can do

RFC 4254 6.9:
      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    "signal"
      boolean   FALSE
      string    signal name (without the "SIG" prefix)

RFC 4254 6.10:
      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    "exit-status"
      boolean   FALSE
      uint32    exit_status

      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    "exit-signal"
      boolean   FALSE
      string    signal name (without the "SIG" prefix)
      boolean   core dumped
      string    error message in ISO-10646 UTF-8 encoding
      string    language tag [RFC3066]
-/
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

/- RFC text (verbatim):
RFC 4253 7.1:
      byte         SSH_MSG_KEXINIT
      byte[16]     cookie (random bytes)
      name-list    kex_algorithms
      name-list    server_host_key_algorithms
      name-list    encryption_algorithms_client_to_server
      name-list    encryption_algorithms_server_to_client
      name-list    mac_algorithms_client_to_server
      name-list    mac_algorithms_server_to_client
      name-list    compression_algorithms_client_to_server
      name-list    compression_algorithms_server_to_client
      name-list    languages_client_to_server
      name-list    languages_server_to_client
      boolean      first_kex_packet_follows
      uint32       0 (reserved for future extension)

   Each of the algorithm name-lists MUST be a comma-separated list of
   algorithm names (see Algorithm Naming in [SSH-ARCH] and additional
   information in [SSH-NUMBERS]).  Each supported (allowed) algorithm
   MUST be listed in order of preference, from most to least.

   The first algorithm in each name-list MUST be the preferred (guessed)
   algorithm.  Each name-list MUST contain at least one algorithm name.

      cookie
         The 'cookie' MUST be a random value generated by the sender.
         Its purpose is to make it impossible for either side to fully
         determine the keys and the session identifier.

      kex_algorithms
         Key exchange algorithms were defined above.  The first
         algorithm MUST be the preferred (and guessed) algorithm.  If
         both sides make the same guess, that algorithm MUST be used.
         Otherwise, the following algorithm MUST be used to choose a key
         exchange method: Iterate over client's kex algorithms, one at a
         time.  Choose the first algorithm that satisfies the following
         conditions:

         +  the server also supports the algorithm,

         +  if the algorithm requires an encryption-capable host key,
            there is an encryption-capable algorithm on the server's
            server_host_key_algorithms that is also supported by the
            client, and

         +  if the algorithm requires a signature-capable host key,
            there is a signature-capable algorithm on the server's
            server_host_key_algorithms that is also supported by the
            client.

      If no algorithm satisfying all these conditions can be found, the
      connection fails, and both sides MUST disconnect.

      server_host_key_algorithms
         A name-list of the algorithms supported for the server host
         key.  The server lists the algorithms for which it has host
         keys; the client lists the algorithms that it is willing to
         accept.  There MAY be multiple host keys for a host, possibly
         with different algorithms.

      encryption_algorithms
         A name-list of acceptable symmetric encryption algorithms (also
         known as ciphers) in order of preference.  The chosen
         encryption algorithm to each direction MUST be the first
         algorithm on the client's name-list that is also on the
         server's name-list.  If there is no such algorithm, both sides
         MUST disconnect.

      mac_algorithms
         A name-list of acceptable MAC algorithms in order of
         preference.  The chosen MAC algorithm MUST be the first
         algorithm on the client's name-list that is also on the
         server's name-list.  If there is no such algorithm, both sides
         MUST disconnect.

      compression_algorithms
         A name-list of acceptable compression algorithms in order of
         preference.  The chosen compression algorithm MUST be the first
         algorithm on the client's name-list that is also on the
         server's name-list.  If there is no such algorithm, both sides
         MUST disconnect.

      languages
         This is a name-list of language tags in order of preference
         [RFC3066].  Both parties MAY ignore this name-list.  If there
         are no language preferences, this name-list SHOULD be empty as
         defined in Section 5 of [SSH-ARCH].  Language tags SHOULD NOT
         be present unless they are known to be needed by the sending
         party.

      first_kex_packet_follows
         Indicates whether a guessed key exchange packet follows.  If a
         guessed packet will be sent, this MUST be TRUE.  If no guessed
         packet will be sent, this MUST be FALSE.
-/
def encKexInit (k : KexInit) : Bytes :=
  k.cookie ++ encNameList k.kexAlgs ++ encNameList k.hostKeyAlgs ++
  encNameList k.encC2S ++ encNameList k.encS2C ++
  encNameList k.macC2S ++ encNameList k.macS2C ++
  encNameList k.compC2S ++ encNameList k.compS2C ++
  encNameList k.langC2S ++ encNameList k.langS2C ++
  encBool k.firstKexFollows ++ encU32 k.reserved

/- RFC text (verbatim):
RFC 4253 11.1:
      byte      SSH_MSG_DISCONNECT
      uint32    reason code
      string    description in ISO-10646 UTF-8 encoding [RFC3629]
      string    language tag [RFC3066]

RFC 4253 11.2:
      byte      SSH_MSG_IGNORE
      string    data

RFC 4253 11.4:
      byte      SSH_MSG_UNIMPLEMENTED
      uint32    packet sequence number of rejected message

RFC 4253 11.3:
      byte      SSH_MSG_DEBUG
      boolean   always_display
      string    message in ISO-10646 UTF-8 encoding [RFC3629]
      string    language tag [RFC3066]

RFC 4253 10:
      byte      SSH_MSG_SERVICE_REQUEST
      string    service name

      byte      SSH_MSG_SERVICE_ACCEPT
      string    service name

RFC 4253 7.1:
      byte         SSH_MSG_KEXINIT
      byte[16]     cookie (random bytes)
      name-list    kex_algorithms
      name-list    server_host_key_algorithms
      name-list    encryption_algorithms_client_to_server
      name-list    encryption_algorithms_server_to_client
      name-list    mac_algorithms_client_to_server
      name-list    mac_algorithms_server_to_client
      name-list    compression_algorithms_client_to_server
      name-list    compression_algorithms_server_to_client
      name-list    languages_client_to_server
      name-list    languages_server_to_client
      boolean      first_kex_packet_follows
      uint32       0 (reserved for future extension)

RFC 4253 7.3:
      byte      SSH_MSG_NEWKEYS

RFC 4253 8:
      byte      SSH_MSG_KEXDH_INIT
      mpint     e

      byte      SSH_MSG_KEXDH_REPLY
      string    server public host key and certificates (K_S)
      mpint     f
      string    signature of H

RFC 4253 12:
   Note that numbers 30-49 are used for kex packets.  Different kex
   methods may reuse message numbers in this range.

RFC 4252 5:
      byte      SSH_MSG_USERAUTH_REQUEST
      string    user name in ISO-10646 UTF-8 encoding [RFC3629]
      string    service name in US-ASCII
      string    method name in US-ASCII
      ....      method specific fields

RFC 4252 5.1:
      byte         SSH_MSG_USERAUTH_FAILURE
      name-list    authentications that can continue
      boolean      partial success

      byte      SSH_MSG_USERAUTH_SUCCESS

RFC 4252 5.4:
      byte      SSH_MSG_USERAUTH_BANNER
      string    message in ISO-10646 UTF-8 encoding [RFC3629]
      string    language tag [RFC3066]

RFC 4252 7:
      byte      SSH_MSG_USERAUTH_PK_OK
      string    public key algorithm name from the request
      string    public key blob from the request

RFC 4252 8:
      byte      SSH_MSG_USERAUTH_PASSWD_CHANGEREQ
      string    prompt in ISO-10646 UTF-8 encoding [RFC3629]
      string    language tag [RFC3066]

RFC 4254 4:
      byte      SSH_MSG_GLOBAL_REQUEST
      string    request name in US-ASCII only
      boolean   want reply
      ....      request-specific data follows

      byte      SSH_MSG_REQUEST_SUCCESS
      ....     response specific data

      byte      SSH_MSG_REQUEST_FAILURE

RFC 4254 5.1:
      byte      SSH_MSG_CHANNEL_OPEN
      string    channel type in US-ASCII only
      uint32    sender channel
      uint32    initial window size
      uint32    maximum packet size
      ....      channel type specific data follows

      byte      SSH_MSG_CHANNEL_OPEN_CONFIRMATION
      uint32    recipient channel
      uint32    sender channel
      uint32    initial window size
      uint32    maximum packet size
      ....      channel type specific data follows

      byte      SSH_MSG_CHANNEL_OPEN_FAILURE
      uint32    recipient channel
      uint32    reason code
      string    description in ISO-10646 UTF-8 encoding [RFC3629]
      string    language tag [RFC3066]

RFC 4254 5.2:
      byte      SSH_MSG_CHANNEL_WINDOW_ADJUST
      uint32    recipient channel
      uint32    bytes to add

      byte      SSH_MSG_CHANNEL_EXTENDED_DATA
      uint32    recipient channel
      uint32    data_type_code
      string    data

RFC 4254 5.3:
      byte      SSH_MSG_CHANNEL_EOF
      uint32    recipient channel

      byte      SSH_MSG_CHANNEL_CLOSE
      uint32    recipient channel

RFC 4254 5.4:
      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    request type in US-ASCII characters only
      boolean   want reply
      ....      type-specific data follows

      byte      SSH_MSG_CHANNEL_SUCCESS
      uint32    recipient channel
      byte      SSH_MSG_CHANNEL_FAILURE
      uint32    recipient channel

RFC 4254 5.2:
   Data transfer is done with messages of the following type.
-/
/-- The payload of a message: its number, then its fields in order. -/
/- RFC text (verbatim):
RFC 5656 4:
     The client sends:

        byte     SSH_MSG_KEX_ECDH_INIT
        string   Q_C, client's ephemeral public key octet string

     The server responds with:

        byte     SSH_MSG_KEX_ECDH_REPLY
        string   K_S, server's public host key
        string   Q_S, server's ephemeral public key octet string
        string   the signature on the exchange hash

RFC 5656 7.1:
        #define SSH_MSG_KEX_ECDH_INIT                30
        #define SSH_MSG_KEX_ECDH_REPLY               31

RFC 5656 7:
     The message numbers 30-49 are key-exchange-specific and in a private
     namespace defined in [RFC4250] that may be redefined by any key
     exchange method [RFC4253] without requiring an IANA registration
     process.

RFC 8731 3:
     The protocol flow, the SSH_MSG_KEX_ECDH_INIT and
     SSH_MSG_KEX_ECDH_REPLY messages, and the structure of the exchange
     hash are identical to Section 4 of [RFC5656].
-/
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
  | .kexEcdhInit q => [30] ++ encStr q
  | .kexEcdhReply k q s => [31] ++ encStr k ++ encStr q ++ encStr s
  | .kexGexRequestOld m => [30] ++ encU32 m
  | .kexGexRequest a m b => [34] ++ encU32 a ++ encU32 m ++ encU32 b
  | .kexGexGroup p g => [31] ++ encMpint p ++ encMpint g
  | .kexGexInit e => [32] ++ encMpint e
  | .kexGexReply k f s => [33] ++ encStr k ++ encMpint f ++ encStr s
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

/- RFC text (verbatim):
RFC 4251 7:
   SSH packets have message numbers in the range 1 to 255.  These
   numbers have been allocated as follows:
-/
/-- The message number of a message. -/
def msgNum (m : Msg) : Nat := ((encodeMsg m).headD 0).toNat

/-! ## Sender rules for message contents -/

/- RFC text (verbatim):
RFC 4253 8:
   The following steps are used to exchange a key.  In this, C is the
   client; S is the server; p is a large safe prime; g is a generator
   for a subgroup of GF(p); q is the order of the subgroup; V_S is S's
   identification string; V_C is C's identification string; K_S is S's
   public host key; I_C is C's SSH_MSG_KEXINIT message and I_S is S's
   SSH_MSG_KEXINIT message that have been exchanged before this part
   begins.
-/
inductive Side where
  | client
  | server
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 4253 8:
   First, the client sends the following:

   The server then responds with the following:

RFC 4253 10:
   After the key exchange, the client requests a service.  The service
   is identified by a name.  The format of names and procedures for
   defining new names are defined in [SSH-ARCH] and [SSH-NUMBERS].

RFC 4252 6:
   All message numbers used by this authentication protocol are in the
   range from 50 to 79, which is part of the range reserved for
   protocols running on top of the SSH transport layer protocol.

   In addition to the above, there is a range of message numbers (60 to
   79) reserved for method-specific messages.  These messages are only
   sent by the server (client sends only SSH_MSG_USERAUTH_REQUEST
   messages).  Different authentication methods reuse the same message
   numbers.
-/
/-- Which side may send a message. `none` means either side.
RFC 4253 §8 (KEXDH_INIT from C, KEXDH_REPLY from S), §10 (service request
from the client, accept from the server), RFC 4252 §5-§6 (the client sends
only SSH_MSG_USERAUTH_REQUEST; FAILURE, SUCCESS, BANNER and 60-79 are sent
only by the server). -/
/- RFC text (verbatim):
RFC 5656 4:
     The client sends:

        byte     SSH_MSG_KEX_ECDH_INIT
        string   Q_C, client's ephemeral public key octet string

     The server responds with:

        byte     SSH_MSG_KEX_ECDH_REPLY
        string   K_S, server's public host key
        string   Q_S, server's ephemeral public key octet string
        string   the signature on the exchange hash

RFC 5656 7.1:
        #define SSH_MSG_KEX_ECDH_INIT                30
        #define SSH_MSG_KEX_ECDH_REPLY               31

RFC 5656 7:
     The message numbers 30-49 are key-exchange-specific and in a private
     namespace defined in [RFC4250] that may be redefined by any key
     exchange method [RFC4253] without requiring an IANA registration
     process.

RFC 8731 3:
     The protocol flow, the SSH_MSG_KEX_ECDH_INIT and
     SSH_MSG_KEX_ECDH_REPLY messages, and the structure of the exchange
     hash are identical to Section 4 of [RFC5656].
-/
def senderOf : Msg → Option Side
  | .serviceRequest _ => some .client
  | .serviceAccept _ => some .server
  | .kexdhInit _ => some .client
  | .kexdhReply .. => some .server
  | .kexEcdhInit _ => some .client
  | .kexEcdhReply .. => some .server
  | .kexGexRequestOld _ => some .client
  | .kexGexRequest .. => some .client
  | .kexGexGroup .. => some .server
  | .kexGexInit _ => some .client
  | .kexGexReply .. => some .server
  | .userauthRequest .. => some .client
  | .userauthFailure .. => some .server
  | .userauthSuccess => some .server
  | .userauthBanner .. => some .server
  | .userauthPkOk .. => some .server
  | .userauthPasswdChangereq .. => some .server
  -- RFC 4252 §6: "All message numbers used by this authentication protocol
  -- are in the range from 50 to 79"; "These messages are only sent by the
  -- server (client sends only SSH_MSG_USERAUTH_REQUEST messages)". So every
  -- other number of 50-79 is sent only by the server.
  | .unrecognized n _ =>
    if isUserauthGeneric n.toNat || isUserauthMethodSpecific n.toNat then some .server else none
  | _ => none

/- RFC text (verbatim):
RFC 4252 5:
   The following 'method name' values are defined.

      "publickey"             REQUIRED
      "password"              OPTIONAL
      "hostbased"             OPTIONAL
      "none"                  NOT RECOMMENDED

RFC 4252 7:
      byte      SSH_MSG_USERAUTH_REQUEST
      string    user name in ISO-10646 UTF-8 encoding [RFC3629]
      string    service name in US-ASCII
      string    "publickey"
      boolean   FALSE
      string    public key algorithm name
      string    public key blob

      byte      SSH_MSG_USERAUTH_REQUEST
      string    user name
      string    service name
      string    "publickey"
      boolean   TRUE
      string    public key algorithm name
      string    public key to be used for authentication
      string    signature

RFC 4252 8:
      byte      SSH_MSG_USERAUTH_REQUEST
      string    user name
      string    service name
      string    "password"
      boolean   FALSE
      string    plaintext password in ISO-10646 UTF-8 encoding [RFC3629]

      byte      SSH_MSG_USERAUTH_REQUEST
      string    user name
      string    service name
      string    "password"
      boolean   TRUE
      string    plaintext old password in ISO-10646 UTF-8 encoding
                 [RFC3629]
      string    plaintext new password in ISO-10646 UTF-8 encoding
                 [RFC3629]

RFC 4252 9:
      byte      SSH_MSG_USERAUTH_REQUEST
      string    user name
      string    service name
      string    "hostbased"
      string    public key algorithm for host key
      string    public host key and certificates for client host
      string    client host name expressed as the FQDN in US-ASCII
      string    user name on the client host in ISO-10646 UTF-8 encoding
                 [RFC3629]
      string    signature
-/
/-- Names that have their own constructor; `other` must not use them, so each
byte string has one meaning. -/
def authMethodKnown : List Bytes := [nm "none", nm "publickey", nm "password", nm "hostbased"]
/- RFC text (verbatim):
RFC 4254 4:
      byte      SSH_MSG_GLOBAL_REQUEST
      string    request name in US-ASCII only
      boolean   want reply
      ....      request-specific data follows

RFC 4254 7.1:
      byte      SSH_MSG_GLOBAL_REQUEST
      string    "tcpip-forward"
      boolean   want reply
      string    address to bind (e.g., "0.0.0.0")
      uint32    port number to bind

      byte      SSH_MSG_GLOBAL_REQUEST
      string    "cancel-tcpip-forward"
      boolean   want reply
      string    address_to_bind (e.g., "127.0.0.1")
      uint32    port number to bind
-/
def globalReqKnown : List Bytes := [nm "tcpip-forward", nm "cancel-tcpip-forward"]
/- RFC text (verbatim):
RFC 4254 5.1:
      byte      SSH_MSG_CHANNEL_OPEN
      string    channel type in US-ASCII only
      uint32    sender channel
      uint32    initial window size
      uint32    maximum packet size
      ....      channel type specific data follows

RFC 4254 6.1:
      byte      SSH_MSG_CHANNEL_OPEN
      string    "session"
      uint32    sender channel
      uint32    initial window size
      uint32    maximum packet size

RFC 4254 6.3.2:
      byte      SSH_MSG_CHANNEL_OPEN
      string    "x11"
      uint32    sender channel
      uint32    initial window size
      uint32    maximum packet size
      string    originator address (e.g., "192.168.7.38")
      uint32    originator port

RFC 4254 7.2:
      byte      SSH_MSG_CHANNEL_OPEN
      string    "forwarded-tcpip"
      uint32    sender channel
      uint32    initial window size
      uint32    maximum packet size
      string    address that was connected
      uint32    port that was connected
      string    originator IP address
      uint32    originator port

      byte      SSH_MSG_CHANNEL_OPEN
      string    "direct-tcpip"
      uint32    sender channel
      uint32    initial window size
      uint32    maximum packet size
      string    host to connect
      uint32    port to connect
      string    originator IP address
      uint32    originator port
-/
def chanTypeKnown : List Bytes := [nm "session", nm "x11", nm "forwarded-tcpip", nm "direct-tcpip"]
/- RFC text (verbatim):
RFC 4254 5.4:
      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    request type in US-ASCII characters only
      boolean   want reply
      ....      type-specific data follows

RFC 4254 6.2:
      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    "pty-req"
      boolean   want_reply
      string    TERM environment variable value (e.g., vt100)
      uint32    terminal width, characters (e.g., 80)
      uint32    terminal height, rows (e.g., 24)
      uint32    terminal width, pixels (e.g., 640)
      uint32    terminal height, pixels (e.g., 480)
      string    encoded terminal modes

RFC 4254 6.3.1:
      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    "x11-req"
      boolean   want reply
      boolean   single connection
      string    x11 authentication protocol
      string    x11 authentication cookie
      uint32    x11 screen number

RFC 4254 6.4:
      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    "env"
      boolean   want reply
      string    variable name
      string    variable value

RFC 4254 6.5:
      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    "shell"
      boolean   want reply

      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    "exec"
      boolean   want reply
      string    command

      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    "subsystem"
      boolean   want reply
      string    subsystem name

RFC 4254 6.7:
      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    "window-change"
      boolean   FALSE
      uint32    terminal width, columns
      uint32    terminal height, rows
      uint32    terminal width, pixels
      uint32    terminal height, pixels

RFC 4254 6.8:
      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    "xon-xoff"
      boolean   FALSE
      boolean   client can do

RFC 4254 6.9:
      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    "signal"
      boolean   FALSE
      string    signal name (without the "SIG" prefix)

RFC 4254 6.10:
      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    "exit-status"
      boolean   FALSE
      uint32    exit_status

      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    "exit-signal"
      boolean   FALSE
      string    signal name (without the "SIG" prefix)
      boolean   core dumped
      string    error message in ISO-10646 UTF-8 encoding
      string    language tag [RFC3066]
-/
def chanReqKnown : List Bytes :=
  [nm "pty-req", nm "x11-req", nm "env", nm "shell", nm "exec", nm "subsystem",
   nm "window-change", nm "xon-xoff", nm "signal", nm "exit-status", nm "exit-signal"]

/- RFC text (verbatim):
RFC 4254 6.9:
   'signal name' values will be encoded as discussed in the passage
   describing SSH_MSG_CHANNEL_REQUEST messages using "exit-signal" in
   this section.

RFC 4254 6.10:
   Additional 'signal name' values MAY be sent in the format
   "sig-name@xyz", where "sig-name" and "xyz" may be anything a
   particular implementer wants (except the "@" sign).  However, it is
   suggested that if a 'configure' script is used, any non-standard
   'signal name' values it finds be encoded as "SIG@xyz.config.guess",
   where "SIG" is the 'signal name' without the "SIG" prefix, and "xyz"
   is the host type, as determined by "config.guess".
-/
/-- RFC 4254 §6.10 signal names: the 13 POSIX names, or "sig-name@xyz" where
neither part contains "@". -/
def stdSignals : List Bytes :=
  [nm "ABRT", nm "ALRM", nm "FPE", nm "HUP", nm "ILL", nm "INT", nm "KILL",
   nm "PIPE", nm "QUIT", nm "SEGV", nm "TERM", nm "USR1", nm "USR2"]

/- RFC text (verbatim):
RFC 4254 6.9:
   'signal name' values will be encoded as discussed in the passage
   describing SSH_MSG_CHANNEL_REQUEST messages using "exit-signal" in
   this section.

RFC 4254 6.10:
   Additional 'signal name' values MAY be sent in the format
   "sig-name@xyz", where "sig-name" and "xyz" may be anything a
   particular implementer wants (except the "@" sign).  However, it is
   suggested that if a 'configure' script is used, any non-standard
   'signal name' values it finds be encoded as "SIG@xyz.config.guess",
   where "SIG" is the 'signal name' without the "SIG" prefix, and "xyz"
   is the host type, as determined by "config.guess".
-/
def validSignalName (s : Bytes) : Bool :=
  stdSignals.contains s || (splitOnByte 64 s).length = 2

/-! ### RFC 4254 §8 terminal modes -/

/- RFC text (verbatim):
RFC 4254 8:
   All 'encoded terminal modes' (as passed in a pty request) are encoded
   into a byte stream.  It is intended that the coding be portable
   across different environments.  The stream consists of opcode-
   argument pairs wherein the opcode is a byte value.  Opcodes 1 to 159
   have a single uint32 argument.  Opcodes 160 to 255 are not yet
   defined, and cause parsing to stop (they should only be used after
   any other data).  The stream is terminated by opcode TTY_OP_END
   (0x00).

   The client SHOULD put any modes it knows about in the stream, and the
   server MAY ignore any modes it does not know about.  This allows some
   degree of machine-independence, at least between systems that use a
   POSIX-like tty interface.  The protocol can support other systems as
   well, but the client may need to fill reasonable values for a number
   of parameters so the server pty gets set to a reasonable mode (the
   server leaves all unspecified mode bits in their default values, and
   only some combinations make sense).
-/
/-- How an encoded terminal-mode stream ends. -/
inductive ModesEnd where
  /-- TTY_OP_END (0), with any bytes that follow it. -/
  | ttyOpEnd (after : Bytes)
  /-- An opcode 160-255: "not yet defined, and cause parsing to stop"; the
  remaining bytes are not parsed. -/
  | undefinedOpcode (op : UInt8) (after : Bytes)
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 4254 8:
   All 'encoded terminal modes' (as passed in a pty request) are encoded
   into a byte stream.  It is intended that the coding be portable
   across different environments.  The stream consists of opcode-
   argument pairs wherein the opcode is a byte value.  Opcodes 1 to 159
   have a single uint32 argument.  Opcodes 160 to 255 are not yet
   defined, and cause parsing to stop (they should only be used after
   any other data).  The stream is terminated by opcode TTY_OP_END
   (0x00).

   The client SHOULD put any modes it knows about in the stream, and the
   server MAY ignore any modes it does not know about.  This allows some
   degree of machine-independence, at least between systems that use a
   POSIX-like tty interface.  The protocol can support other systems as
   well, but the client may need to fill reasonable values for a number
   of parameters so the server pty gets set to a reasonable mode (the
   server leaves all unspecified mode bits in their default values, and
   only some combinations make sense).
-/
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

/- RFC text (verbatim):
RFC 4254 8:
   All 'encoded terminal modes' (as passed in a pty request) are encoded
   into a byte stream.  It is intended that the coding be portable
   across different environments.  The stream consists of opcode-
   argument pairs wherein the opcode is a byte value.  Opcodes 1 to 159
   have a single uint32 argument.  Opcodes 160 to 255 are not yet
   defined, and cause parsing to stop (they should only be used after
   any other data).  The stream is terminated by opcode TTY_OP_END
   (0x00).

   The client SHOULD put any modes it knows about in the stream, and the
   server MAY ignore any modes it does not know about.  This allows some
   degree of machine-independence, at least between systems that use a
   POSIX-like tty interface.  The protocol can support other systems as
   well, but the client may need to fill reasonable values for a number
   of parameters so the server pty gets set to a reasonable mode (the
   server leaves all unspecified mode bits in their default values, and
   only some combinations make sense).

          opcode  mnemonic       description
          ------  --------       -----------
          0     TTY_OP_END  Indicates end of options.
          1     VINTR       Interrupt character; 255 if none.  Similarly
                             for the other characters.  Not all of these
                             characters are supported on all systems.
          2     VQUIT       The quit character (sends SIGQUIT signal on
                             POSIX systems).
          3     VERASE      Erase the character to left of the cursor.
          4     VKILL       Kill the current input line.
          5     VEOF        End-of-file character (sends EOF from the
                             terminal).
          6     VEOL        End-of-line character in addition to
                             carriage return and/or linefeed.
          7     VEOL2       Additional end-of-line character.
          8     VSTART      Continues paused output (normally
                             control-Q).
          9     VSTOP       Pauses output (normally control-S).
          10    VSUSP       Suspends the current program.
          11    VDSUSP      Another suspend character.
-/
/-- RFC 4254 §8 opcode table. -/
def definedModeOpcodes : List Nat :=
  (List.range 18).map (· + 1) ++ (List.range 12).map (· + 30) ++
  (List.range 13).map (· + 50) ++ (List.range 6).map (· + 70) ++
  (List.range 4).map (· + 90) ++ [128, 129]

/- RFC text (verbatim):
RFC 4254 8:
   All 'encoded terminal modes' (as passed in a pty request) are encoded
   into a byte stream.  It is intended that the coding be portable
   across different environments.  The stream consists of opcode-
   argument pairs wherein the opcode is a byte value.  Opcodes 1 to 159
   have a single uint32 argument.  Opcodes 160 to 255 are not yet
   defined, and cause parsing to stop (they should only be used after
   any other data).  The stream is terminated by opcode TTY_OP_END
   (0x00).

   The client SHOULD put any modes it knows about in the stream, and the
   server MAY ignore any modes it does not know about.  This allows some
   degree of machine-independence, at least between systems that use a
   POSIX-like tty interface.  The protocol can support other systems as
   well, but the client may need to fill reasonable values for a number
   of parameters so the server pty gets set to a reasonable mode (the
   server leaves all unspecified mode bits in their default values, and
   only some combinations make sense).
-/
/-- Opcode-argument pairs, each opcode followed by its uint32 argument. -/
def encModePairs (l : List (UInt8 × UInt32)) : Bytes :=
  (l.map (fun (op, a) => op :: encU32 a)).flatten

/- RFC text (verbatim):
RFC 4254 8:
   All 'encoded terminal modes' (as passed in a pty request) are encoded
   into a byte stream.  It is intended that the coding be portable
   across different environments.  The stream consists of opcode-
   argument pairs wherein the opcode is a byte value.  Opcodes 1 to 159
   have a single uint32 argument.  Opcodes 160 to 255 are not yet
   defined, and cause parsing to stop (they should only be used after
   any other data).  The stream is terminated by opcode TTY_OP_END
   (0x00).

   The client SHOULD put any modes it knows about in the stream, and the
   server MAY ignore any modes it does not know about.  This allows some
   degree of machine-independence, at least between systems that use a
   POSIX-like tty interface.  The protocol can support other systems as
   well, but the client may need to fill reasonable values for a number
   of parameters so the server pty gets set to a reasonable mode (the
   server leaves all unspecified mode bits in their default values, and
   only some combinations make sense).
-/
/-- A sender's mode stream ending in TTY_OP_END: "The stream is terminated by
opcode TTY_OP_END (0x00)". -/
def encModes (l : List (UInt8 × UInt32)) : Bytes := encModePairs l ++ [0]

/- RFC text (verbatim):
RFC 4254 8:
   All 'encoded terminal modes' (as passed in a pty request) are encoded
   into a byte stream.  It is intended that the coding be portable
   across different environments.  The stream consists of opcode-
   argument pairs wherein the opcode is a byte value.  Opcodes 1 to 159
   have a single uint32 argument.  Opcodes 160 to 255 are not yet
   defined, and cause parsing to stop (they should only be used after
   any other data).  The stream is terminated by opcode TTY_OP_END
   (0x00).

   The client SHOULD put any modes it knows about in the stream, and the
   server MAY ignore any modes it does not know about.  This allows some
   degree of machine-independence, at least between systems that use a
   POSIX-like tty interface.  The protocol can support other systems as
   well, but the client may need to fill reasonable values for a number
   of parameters so the server pty gets set to a reasonable mode (the
   server leaves all unspecified mode bits in their default values, and
   only some combinations make sense).
-/
/-- RFC 4254 §8 sender rule: pairs with opcodes 1-159, then either
TTY_OP_END and nothing after it, or one opcode 160-255 followed by any bytes:
"Opcodes 160 to 255 are not yet defined, and cause parsing to stop (they
should only be used after any other data)". -/
def ModesSendValid (m : Bytes) : Prop :=
  ∃ l : List (UInt8 × UInt32), (∀ p ∈ l, 1 ≤ p.1 ∧ p.1 ≤ 159) ∧
    (m = encModes l ∨ ∃ op rest, 160 ≤ op ∧ m = encModePairs l ++ op :: rest)

/- RFC text (verbatim):
RFC 4252 5:
      byte      SSH_MSG_USERAUTH_REQUEST
      string    user name in ISO-10646 UTF-8 encoding [RFC3629]
      string    service name in US-ASCII
      string    method name in US-ASCII
      ....      method specific fields

RFC 4252 8:
   Note that the 'plaintext password' value is encoded in ISO-10646
   UTF-8.  It is up to the server how to interpret the password and
   validate it against the password database.  However, if the client
   reads the password in some other encoding (e.g., ISO 8859-1 - ISO
   Latin1), it MUST convert the password to ISO-10646 UTF-8 before
   transmitting, and the server MUST convert the password to the
   encoding used on that system for passwords.

RFC 4252 9:
      byte      SSH_MSG_USERAUTH_REQUEST
      string    user name
      string    service name
      string    "hostbased"
      string    public key algorithm for host key
      string    public host key and certificates for client host
      string    client host name expressed as the FQDN in US-ASCII
      string    user name on the client host in ISO-10646 UTF-8 encoding
                 [RFC3629]
      string    signature

RFC 4252 5:
   The following 'method name' values are defined.

      "publickey"             REQUIRED
      "password"              OPTIONAL
      "hostbased"             OPTIONAL
      "none"                  NOT RECOMMENDED

RFC 4252 4:
   Authentication methods are identified by their name, as defined in
   [SSH-ARCH].  The "none" method is reserved, and MUST NOT be listed as
   supported.  However, it MAY be sent by the client.  The server MUST
   always reject this request, unless the client is to be granted access
   without any authentication, in which case, the server MUST accept
   this request.  The main purpose of sending this request is to get the
   list of supported methods from the server.
-/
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

/- RFC text (verbatim):
RFC 4254 7.2:
   The 'originator IP address' is the numeric IP address of the machine
   from where the connection request originates, and the 'originator
   port' is the port on the host from where the connection originated.

RFC 4254 7.1:
   The 'address to bind' and 'port number to bind' specify the IP
   address (or domain name) and port on which connections for forwarding
   are to be accepted.  Some strings used for 'address to bind' have
   special-case semantics.

RFC 4254 7.2:
   The 'host to connect' and 'port to connect' specify the TCP/IP host
   and port where the recipient should connect the channel.  The 'host
   to connect' may be either a domain name or a numeric IP address.
-/
/-- RFC 4254 §7.2: a numeric IPv4 originator address consists of four
decimal octets. Decimal leading zeros are not prohibited by SSH. -/
def numericIpv4 (a : Bytes) : Bool :=
  let parts := splitOnByte 46 a
  parts.length = 4 && parts.all (fun p =>
    1 ≤ p.length && p.length ≤ 3 && p.all isDigit &&
    p.foldl (fun n b => 10 * n + (b.toNat - 48)) 0 ≤ 255)

/- RFC text (verbatim):
RFC 4254 7.2:
   The 'originator IP address' is the numeric IP address of the machine
   from where the connection request originates, and the 'originator
   port' is the port on the host from where the connection originated.

RFC 4254 7.1:
   The 'address to bind' and 'port number to bind' specify the IP
   address (or domain name) and port on which connections for forwarding
   are to be accepted.  Some strings used for 'address to bind' have
   special-case semantics.

RFC 4254 7.2:
   The 'host to connect' and 'port to connect' specify the TCP/IP host
   and port where the recipient should connect the channel.  The 'host
   to connect' may be either a domain name or a numeric IP address.

RFC 4291 2.2:
   There are three conventional forms for representing IPv6 addresses as
   text strings:
-/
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

/- RFC text (verbatim):
RFC 4254 7.2:
   The 'originator IP address' is the numeric IP address of the machine
   from where the connection request originates, and the 'originator
   port' is the port on the host from where the connection originated.

RFC 4254 7.1:
   The 'address to bind' and 'port number to bind' specify the IP
   address (or domain name) and port on which connections for forwarding
   are to be accepted.  Some strings used for 'address to bind' have
   special-case semantics.

RFC 4254 7.2:
   The 'host to connect' and 'port to connect' specify the TCP/IP host
   and port where the recipient should connect the channel.  The 'host
   to connect' may be either a domain name or a numeric IP address.
-/
/-- RFC 4254 §7.1-§7.2: an IP address or domain name, rather than opaque
binary data. Host name resolution itself belongs to the network layer. -/
def networkHost (a : Bytes) : Bool := numericIpv4 a || numericIpv6 a || validHostFqdn a

/- RFC text (verbatim):
RFC 4291 2.2:
   There are three conventional forms for representing IPv6 addresses as
   text strings:
-/
/-- RFC 4254 §7.2 numeric address boundaries and RFC 4291 §2.2 examples. -/
example : numericIpv4 (nm "192.168.7.38") = true ∧
    numericIpv4 (nm "256.0.0.1") = false ∧
    numericIpv6 (nm "::") = true ∧ numericIpv6 (nm "2001:db8::1") = true ∧
    numericIpv6 (nm "::ffff:192.0.2.1") = true ∧
    numericIpv6 (nm "1::2::3") = false ∧ numericIpv6 (nm ":1:2:3:4:5:6:7:8") = false := by decide

/- RFC text (verbatim):
RFC 4254 4:
      byte      SSH_MSG_GLOBAL_REQUEST
      string    request name in US-ASCII only
      boolean   want reply
      ....      request-specific data follows

RFC 4254 7.1:
      byte      SSH_MSG_GLOBAL_REQUEST
      string    "tcpip-forward"
      boolean   want reply
      string    address to bind (e.g., "0.0.0.0")
      uint32    port number to bind

      byte      SSH_MSG_GLOBAL_REQUEST
      string    "cancel-tcpip-forward"
      boolean   want reply
      string    address_to_bind (e.g., "127.0.0.1")
      uint32    port number to bind

RFC 4254 7.2:
   The 'originator IP address' is the numeric IP address of the machine
   from where the connection request originates, and the 'originator
   port' is the port on the host from where the connection originated.

RFC 4254 7.1:
   The 'address to bind' and 'port number to bind' specify the IP
   address (or domain name) and port on which connections for forwarding
   are to be accepted.  Some strings used for 'address to bind' have
   special-case semantics.

RFC 4254 7.2:
   The 'host to connect' and 'port to connect' specify the TCP/IP host
   and port where the recipient should connect the channel.  The 'host
   to connect' may be either a domain name or a numeric IP address.

RFC 4254 7.1:
   If a client passes 0 as port number to bind and has 'want reply' as
   TRUE, then the server allocates the next available unprivileged port
   number and replies with the following message; otherwise, there is no
   response-specific data.
-/
/-- RFC 4254 §7.1: forwarding binds TCP ports, with zero requesting
allocation. The empty address selects all supported protocol families. -/
def GlobalReq.SendValid : GlobalReq → Prop
  | .tcpipForward a p | .cancelTcpipForward a p =>
    (a = [] ∨ networkHost a = true) ∧ p.toNat ≤ 65535
  | .other «name» _ => validAlgName «name» ∧ «name» ∉ globalReqKnown

/- RFC text (verbatim):
RFC 4254 5.1:
      byte      SSH_MSG_CHANNEL_OPEN
      string    channel type in US-ASCII only
      uint32    sender channel
      uint32    initial window size
      uint32    maximum packet size
      ....      channel type specific data follows

RFC 4254 6.1:
      byte      SSH_MSG_CHANNEL_OPEN
      string    "session"
      uint32    sender channel
      uint32    initial window size
      uint32    maximum packet size

RFC 4254 6.3.2:
      byte      SSH_MSG_CHANNEL_OPEN
      string    "x11"
      uint32    sender channel
      uint32    initial window size
      uint32    maximum packet size
      string    originator address (e.g., "192.168.7.38")
      uint32    originator port

RFC 4254 7.2:
      byte      SSH_MSG_CHANNEL_OPEN
      string    "forwarded-tcpip"
      uint32    sender channel
      uint32    initial window size
      uint32    maximum packet size
      string    address that was connected
      uint32    port that was connected
      string    originator IP address
      uint32    originator port

      byte      SSH_MSG_CHANNEL_OPEN
      string    "direct-tcpip"
      uint32    sender channel
      uint32    initial window size
      uint32    maximum packet size
      string    host to connect
      uint32    port to connect
      string    originator IP address
      uint32    originator port

   The 'originator IP address' is the numeric IP address of the machine
   from where the connection request originates, and the 'originator
   port' is the port on the host from where the connection originated.

RFC 4254 7.1:
   The 'address to bind' and 'port number to bind' specify the IP
   address (or domain name) and port on which connections for forwarding
   are to be accepted.  Some strings used for 'address to bind' have
   special-case semantics.

RFC 4254 7.2:
   The 'host to connect' and 'port to connect' specify the TCP/IP host
   and port where the recipient should connect the channel.  The 'host
   to connect' may be either a domain name or a numeric IP address.
-/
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

/- RFC text (verbatim):
RFC 4254 5.4:
      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    request type in US-ASCII characters only
      boolean   want reply
      ....      type-specific data follows

RFC 4254 6.2:
      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    "pty-req"
      boolean   want_reply
      string    TERM environment variable value (e.g., vt100)
      uint32    terminal width, characters (e.g., 80)
      uint32    terminal height, rows (e.g., 24)
      uint32    terminal width, pixels (e.g., 640)
      uint32    terminal height, pixels (e.g., 480)
      string    encoded terminal modes

RFC 4254 6.3.1:
      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    "x11-req"
      boolean   want reply
      boolean   single connection
      string    x11 authentication protocol
      string    x11 authentication cookie
      uint32    x11 screen number

RFC 4254 6.4:
      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    "env"
      boolean   want reply
      string    variable name
      string    variable value

RFC 4254 6.5:
      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    "shell"
      boolean   want reply

      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    "exec"
      boolean   want reply
      string    command

      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    "subsystem"
      boolean   want reply
      string    subsystem name

RFC 4254 6.7:
      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    "window-change"
      boolean   FALSE
      uint32    terminal width, columns
      uint32    terminal height, rows
      uint32    terminal width, pixels
      uint32    terminal height, pixels

RFC 4254 6.8:
      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    "xon-xoff"
      boolean   FALSE
      boolean   client can do

RFC 4254 6.9:
      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    "signal"
      boolean   FALSE
      string    signal name (without the "SIG" prefix)

RFC 4254 6.10:
      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    "exit-status"
      boolean   FALSE
      uint32    exit_status

      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    "exit-signal"
      boolean   FALSE
      string    signal name (without the "SIG" prefix)
      boolean   core dumped
      string    error message in ISO-10646 UTF-8 encoding
      string    language tag [RFC3066]

RFC 4254 6.3.1:
   The 'x11 authentication cookie' MUST be hexadecimal encoded.

RFC 4254 6.5:
   Subsystem names follow the DNS extensibility naming convention
   outlined in [SSH-NUMBERS].

RFC 4254 6.9:
   'signal name' values will be encoded as discussed in the passage
   describing SSH_MSG_CHANNEL_REQUEST messages using "exit-signal" in
   this section.

RFC 4254 6.10:
   Additional 'signal name' values MAY be sent in the format
   "sig-name@xyz", where "sig-name" and "xyz" may be anything a
   particular implementer wants (except the "@" sign).  However, it is
   suggested that if a 'configure' script is used, any non-standard
   'signal name' values it finds be encoded as "SIG@xyz.config.guess",
   where "SIG" is the 'signal name' without the "SIG" prefix, and "xyz"
   is the host type, as determined by "config.guess".
-/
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

/- RFC text (verbatim):
RFC 4253 7.1:
      byte         SSH_MSG_KEXINIT
      byte[16]     cookie (random bytes)
      name-list    kex_algorithms
      name-list    server_host_key_algorithms
      name-list    encryption_algorithms_client_to_server
      name-list    encryption_algorithms_server_to_client
      name-list    mac_algorithms_client_to_server
      name-list    mac_algorithms_server_to_client
      name-list    compression_algorithms_client_to_server
      name-list    compression_algorithms_server_to_client
      name-list    languages_client_to_server
      name-list    languages_server_to_client
      boolean      first_kex_packet_follows
      uint32       0 (reserved for future extension)

   Each of the algorithm name-lists MUST be a comma-separated list of
   algorithm names (see Algorithm Naming in [SSH-ARCH] and additional
   information in [SSH-NUMBERS]).  Each supported (allowed) algorithm
   MUST be listed in order of preference, from most to least.

   The first algorithm in each name-list MUST be the preferred (guessed)
   algorithm.  Each name-list MUST contain at least one algorithm name.

      cookie
         The 'cookie' MUST be a random value generated by the sender.
         Its purpose is to make it impossible for either side to fully
         determine the keys and the session identifier.

      kex_algorithms
         Key exchange algorithms were defined above.  The first
         algorithm MUST be the preferred (and guessed) algorithm.  If
         both sides make the same guess, that algorithm MUST be used.
         Otherwise, the following algorithm MUST be used to choose a key
         exchange method: Iterate over client's kex algorithms, one at a
         time.  Choose the first algorithm that satisfies the following
         conditions:

         +  the server also supports the algorithm,

         +  if the algorithm requires an encryption-capable host key,
            there is an encryption-capable algorithm on the server's
            server_host_key_algorithms that is also supported by the
            client, and

         +  if the algorithm requires a signature-capable host key,
            there is a signature-capable algorithm on the server's
            server_host_key_algorithms that is also supported by the
            client.

      If no algorithm satisfying all these conditions can be found, the
      connection fails, and both sides MUST disconnect.

      server_host_key_algorithms
         A name-list of the algorithms supported for the server host
         key.  The server lists the algorithms for which it has host
         keys; the client lists the algorithms that it is willing to
         accept.  There MAY be multiple host keys for a host, possibly
         with different algorithms.

      encryption_algorithms
         A name-list of acceptable symmetric encryption algorithms (also
         known as ciphers) in order of preference.  The chosen
         encryption algorithm to each direction MUST be the first
         algorithm on the client's name-list that is also on the
         server's name-list.  If there is no such algorithm, both sides
         MUST disconnect.

      mac_algorithms
         A name-list of acceptable MAC algorithms in order of
         preference.  The chosen MAC algorithm MUST be the first
         algorithm on the client's name-list that is also on the
         server's name-list.  If there is no such algorithm, both sides
         MUST disconnect.

      compression_algorithms
         A name-list of acceptable compression algorithms in order of
         preference.  The chosen compression algorithm MUST be the first
         algorithm on the client's name-list that is also on the
         server's name-list.  If there is no such algorithm, both sides
         MUST disconnect.

      languages
         This is a name-list of language tags in order of preference
         [RFC3066].  Both parties MAY ignore this name-list.  If there
         are no language preferences, this name-list SHOULD be empty as
         defined in Section 5 of [SSH-ARCH].  Language tags SHOULD NOT
         be present unless they are known to be needed by the sending
         party.

      first_kex_packet_follows
         Indicates whether a guessed key exchange packet follows.  If a
         guessed packet will be sent, this MUST be TRUE.  If no guessed
         packet will be sent, this MUST be FALSE.

RFC 4251 6:
   In this protocol, all algorithm and method identifiers MUST be
   printable US-ASCII, non-empty strings no longer than 64 characters.
   Names MUST be case-sensitive.

   o  Names that do not contain an at-sign ("@") are reserved to be
      assigned by IETF CONSENSUS.  Examples include "3des-cbc", "sha-1",
      "hmac-sha1", and "zlib" (the doublequotes are not part of the
      name).  Names of this format are only valid if they are first
      registered with the IANA.  Registered names MUST NOT contain an
      at-sign ("@"), comma (","), whitespace, control characters (ASCII
      codes 32 or less), or the ASCII code 127 (DEL).  Names are case-
      sensitive, and MUST NOT be longer than 64 characters.

   o  Anyone can define additional algorithms or methods by using names
      in the format name@domainname, e.g., "ourcipher-cbc@example.com".
      The format of the part preceding the at-sign is not specified;
      however, these names MUST be printable US-ASCII strings, and MUST
      NOT contain the comma character (","), whitespace, control
      characters (ASCII codes 32 or less), or the ASCII code 127 (DEL).
      They MUST have only a single at-sign in them.  The part following
      the at-sign MUST be a valid, fully qualified domain name [RFC1034]
      controlled by the person or organization defining the name.  Names
      are case-sensitive, and MUST NOT be longer than 64 characters.  It
      is up to each domain how it manages its local namespace.  It
      should be noted that these names resemble STD 11 [RFC0822] email
      addresses.  This is purely coincidental and has nothing to do with
      STD 11 [RFC0822].
-/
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

/- RFC text (verbatim):
RFC 4253 11.1:
      byte      SSH_MSG_DISCONNECT
      uint32    reason code
      string    description in ISO-10646 UTF-8 encoding [RFC3629]
      string    language tag [RFC3066]

RFC 4253 11.2:
      byte      SSH_MSG_IGNORE
      string    data

RFC 4253 11.4:
      byte      SSH_MSG_UNIMPLEMENTED
      uint32    packet sequence number of rejected message

RFC 4253 11.3:
      byte      SSH_MSG_DEBUG
      boolean   always_display
      string    message in ISO-10646 UTF-8 encoding [RFC3629]
      string    language tag [RFC3066]

RFC 4253 10:
      byte      SSH_MSG_SERVICE_REQUEST
      string    service name

      byte      SSH_MSG_SERVICE_ACCEPT
      string    service name

RFC 4253 7.1:
      byte         SSH_MSG_KEXINIT
      byte[16]     cookie (random bytes)
      name-list    kex_algorithms
      name-list    server_host_key_algorithms
      name-list    encryption_algorithms_client_to_server
      name-list    encryption_algorithms_server_to_client
      name-list    mac_algorithms_client_to_server
      name-list    mac_algorithms_server_to_client
      name-list    compression_algorithms_client_to_server
      name-list    compression_algorithms_server_to_client
      name-list    languages_client_to_server
      name-list    languages_server_to_client
      boolean      first_kex_packet_follows
      uint32       0 (reserved for future extension)

RFC 4253 7.3:
      byte      SSH_MSG_NEWKEYS

RFC 4253 8:
      byte      SSH_MSG_KEXDH_INIT
      mpint     e

      byte      SSH_MSG_KEXDH_REPLY
      string    server public host key and certificates (K_S)
      mpint     f
      string    signature of H

RFC 4253 12:
   Note that numbers 30-49 are used for kex packets.  Different kex
   methods may reuse message numbers in this range.

RFC 4252 5:
      byte      SSH_MSG_USERAUTH_REQUEST
      string    user name in ISO-10646 UTF-8 encoding [RFC3629]
      string    service name in US-ASCII
      string    method name in US-ASCII
      ....      method specific fields

RFC 4252 5.1:
      byte         SSH_MSG_USERAUTH_FAILURE
      name-list    authentications that can continue
      boolean      partial success

      byte      SSH_MSG_USERAUTH_SUCCESS

RFC 4252 5.4:
      byte      SSH_MSG_USERAUTH_BANNER
      string    message in ISO-10646 UTF-8 encoding [RFC3629]
      string    language tag [RFC3066]

RFC 4252 7:
      byte      SSH_MSG_USERAUTH_PK_OK
      string    public key algorithm name from the request
      string    public key blob from the request

RFC 4252 8:
      byte      SSH_MSG_USERAUTH_PASSWD_CHANGEREQ
      string    prompt in ISO-10646 UTF-8 encoding [RFC3629]
      string    language tag [RFC3066]

RFC 4254 4:
      byte      SSH_MSG_GLOBAL_REQUEST
      string    request name in US-ASCII only
      boolean   want reply
      ....      request-specific data follows

      byte      SSH_MSG_REQUEST_SUCCESS
      ....     response specific data

      byte      SSH_MSG_REQUEST_FAILURE

RFC 4254 5.1:
      byte      SSH_MSG_CHANNEL_OPEN
      string    channel type in US-ASCII only
      uint32    sender channel
      uint32    initial window size
      uint32    maximum packet size
      ....      channel type specific data follows

      byte      SSH_MSG_CHANNEL_OPEN_CONFIRMATION
      uint32    recipient channel
      uint32    sender channel
      uint32    initial window size
      uint32    maximum packet size
      ....      channel type specific data follows

      byte      SSH_MSG_CHANNEL_OPEN_FAILURE
      uint32    recipient channel
      uint32    reason code
      string    description in ISO-10646 UTF-8 encoding [RFC3629]
      string    language tag [RFC3066]

RFC 4254 5.2:
      byte      SSH_MSG_CHANNEL_WINDOW_ADJUST
      uint32    recipient channel
      uint32    bytes to add

      byte      SSH_MSG_CHANNEL_EXTENDED_DATA
      uint32    recipient channel
      uint32    data_type_code
      string    data

RFC 4254 5.3:
      byte      SSH_MSG_CHANNEL_EOF
      uint32    recipient channel

      byte      SSH_MSG_CHANNEL_CLOSE
      uint32    recipient channel

RFC 4254 5.4:
      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    request type in US-ASCII characters only
      boolean   want reply
      ....      type-specific data follows

      byte      SSH_MSG_CHANNEL_SUCCESS
      uint32    recipient channel
      byte      SSH_MSG_CHANNEL_FAILURE
      uint32    recipient channel

RFC 4252 4:
   Authentication methods are identified by their name, as defined in
   [SSH-ARCH].  The "none" method is reserved, and MUST NOT be listed as
   supported.  However, it MAY be sent by the client.  The server MUST
   always reject this request, unless the client is to be granted access
   without any authentication, in which case, the server MUST accept
   this request.  The main purpose of sending this request is to get the
   list of supported methods from the server.

RFC 4253 11.1:
   The sender MUST NOT send or receive any data after this message, and
   the recipient MUST NOT accept any data after receiving this message.
   The Disconnection Message 'description' string gives a more specific
   explanation in a human-readable form.  The Disconnection Message
   'reason code' gives the reason in a more machine-readable format
   (suitable for localization), and can have the values as displayed in
   the table below.  Note that the decimal representation is displayed
   in this table for readability, but the values are actually uint32
   values.

           Symbolic name                                reason code
           -------------                                -----------
      SSH_DISCONNECT_HOST_NOT_ALLOWED_TO_CONNECT             1
      SSH_DISCONNECT_PROTOCOL_ERROR                          2
      SSH_DISCONNECT_KEY_EXCHANGE_FAILED                     3
      SSH_DISCONNECT_RESERVED                                4
      SSH_DISCONNECT_MAC_ERROR                               5
      SSH_DISCONNECT_COMPRESSION_ERROR                       6
      SSH_DISCONNECT_SERVICE_NOT_AVAILABLE                   7
      SSH_DISCONNECT_PROTOCOL_VERSION_NOT_SUPPORTED          8
      SSH_DISCONNECT_HOST_KEY_NOT_VERIFIABLE                 9
      SSH_DISCONNECT_CONNECTION_LOST                        10
      SSH_DISCONNECT_BY_APPLICATION                         11
      SSH_DISCONNECT_TOO_MANY_CONNECTIONS                   12
      SSH_DISCONNECT_AUTH_CANCELLED_BY_USER                 13
      SSH_DISCONNECT_NO_MORE_AUTH_METHODS_AVAILABLE         14
      SSH_DISCONNECT_ILLEGAL_USER_NAME                      15

   Requests for assignments of new Disconnection Message 'reason code'
   values (and associated 'description' text) in the range of 0x00000010
   to 0xFDFFFFFF MUST be done through the IETF CONSENSUS method, as
   described in [RFC2434].  The Disconnection Message 'reason code'
   values in the range of 0xFE000000 through 0xFFFFFFFF are reserved for
   PRIVATE USE.  As noted, the actual instructions to the IANA are in
   [SSH-NUMBERS].

RFC 4254 5.1:
   The SSH_MSG_CHANNEL_OPEN_FAILURE 'reason code' values are defined in
   the following table.  Note that the values for the 'reason code' are
   given in decimal format for readability, but they are actually uint32
   values.

             Symbolic name                           reason code
             -------------                           -----------
            SSH_OPEN_ADMINISTRATIVELY_PROHIBITED          1
            SSH_OPEN_CONNECT_FAILED                       2
            SSH_OPEN_UNKNOWN_CHANNEL_TYPE                 3
            SSH_OPEN_RESOURCE_SHORTAGE                    4

   Requests for assignments of new SSH_MSG_CHANNEL_OPEN 'reason code'
   values (and associated 'description' text) in the range of 0x00000005
   to 0xFDFFFFFF MUST be done through the IETF CONSENSUS method, as
   described in [RFC2434].  The IANA will not assign Channel Connection
   Failure 'reason code' values in the range of 0xFE000000 to
   0xFFFFFFFF.  Channel Connection Failure 'reason code' values in that
   range are left for PRIVATE USE, as described in [RFC2434].

RFC 4254 5.2:
   Currently, only the following type is defined.  Note that the value
   for the 'data_type_code' is given in decimal format for readability,
   but the values are actually uint32 values.

               Symbolic name                  data_type_code
               -------------                  --------------
             SSH_EXTENDED_DATA_STDERR               1

   Extended Channel Data Transfer 'data_type_code' values MUST be
   assigned sequentially.  Requests for assignments of new Extended
   Channel Data Transfer 'data_type_code' values and their associated
   Extended Channel Data Transfer 'data' strings, in the range of
   0x00000002 to 0xFDFFFFFF, MUST be done through the IETF CONSENSUS
   method as described in [RFC2434].  The IANA will not assign Extended
   Channel Data Transfer 'data_type_code' values in the range of
   0xFE000000 to 0xFFFFFFFF.  Extended Channel Data Transfer
   'data_type_code' values in that range are left for PRIVATE USE, as
   described in [RFC2434].  As is noted, the actual instructions to the
   IANA are in [SSH-NUMBERS].

RFC 4251 7:
   SSH packets have message numbers in the range 1 to 255.  These
   numbers have been allocated as follows:

      1 to 19    Transport layer generic (e.g., disconnect, ignore,
                 debug, etc.)
      20 to 29   Algorithm negotiation
      30 to 49   Key exchange method specific (numbers can be reused
                 for different authentication methods)

      50 to 59   User authentication generic
      60 to 79   User authentication method specific (numbers can be
                 reused for different authentication methods)

      80 to 89   Connection protocol generic
      90 to 127  Channel related messages

      128 to 191 Reserved

      192 to 255 Local extensions
-/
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
  | .kexEcdhInit _ => True     -- the ECDH rules are per exchange, in `EcdhExchangeOk`
  | .kexEcdhReply _ _ _ => True  -- the ECDH rules are per exchange, in `EcdhExchangeOk`
  | .kexGexRequestOld _ => True  -- the group exchange rules are per exchange, in `GexExchangeOk`
  | .kexGexRequest _ _ _ => True
  | .kexGexGroup _ _ => True
  | .kexGexInit _ => True
  | .kexGexReply _ _ _ => True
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

/- RFC text (verbatim):
RFC 4253 8:
   First, the client sends the following:

   The server then responds with the following:

RFC 4252 6:
   All message numbers used by this authentication protocol are in the
   range from 50 to 79, which is part of the range reserved for
   protocols running on top of the SSH transport layer protocol.
-/
/-- A side may send `m`: its role allows it and its content follows the rules. -/
def MaySend (side : Side) (m : Msg) : Prop :=
  (senderOf m = none ∨ senderOf m = some side) ∧ m.SendValid

/- RFC text (verbatim):
RFC 4251 7:
   SSH packets have message numbers in the range 1 to 255.  These
   numbers have been allocated as follows:

      1 to 19    Transport layer generic (e.g., disconnect, ignore,
                 debug, etc.)
      20 to 29   Algorithm negotiation
      30 to 49   Key exchange method specific (numbers can be reused
                 for different authentication methods)

      50 to 59   User authentication generic
      60 to 79   User authentication method specific (numbers can be
                 reused for different authentication methods)

      80 to 89   Connection protocol generic
      90 to 127  Channel related messages

      128 to 191 Reserved

      192 to 255 Local extensions

RFC 4252 6:
   In addition to the above, there is a range of message numbers (60 to
   79) reserved for method-specific messages.  These messages are only
   sent by the server (client sends only SSH_MSG_USERAUTH_REQUEST
   messages).  Different authentication methods reuse the same message
   numbers.
-/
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

/- States no RFC rule: the three results of receiving a payload (see `RecvAllowed`). -/
inductive RecvResult where
  | accept (m : Msg)
  | reject (e : DecodeError)
  | rejectContent (m : Msg)
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 4253 11.4:
   An implementation MUST respond to all unrecognized messages with an
   SSH_MSG_UNIMPLEMENTED message in the order in which the messages were
   received.  Such messages MUST be otherwise ignored.  Later protocol
   versions may define other meanings for these message types.

RFC 4251 5:
      A boolean value is stored as a single byte.  The value 0
      represents FALSE, and the value 1 represents TRUE.  All non-zero
      values MUST be interpreted as TRUE; however, applications MUST NOT
      store values other than 0 and 1.
-/
def RecvAllowed (ctx : Ctx) (payload : Bytes) : RecvResult → Prop
  | .accept m => decodeMsg ctx payload = .ok m
  | .reject e => decodeMsg ctx payload = .error e
  | .rejectContent m => decodeMsg ctx payload = .ok m ∧ ¬ m.SendValid

/- States no RFC rule: a list helper that numbers elements from a start index. -/
/-- Number the elements of a list from 0. -/
def indexedFrom {α : Type} : Nat → List α → List (Nat × α)
  | _, [] => []
  | i, x :: xs => (i, x) :: indexedFrom (i + 1) xs

/- States no RFC rule: a list helper that numbers elements from 0. -/
def indexed {α : Type} (l : List α) : List (Nat × α) := indexedFrom 0 l

/-! ## Primitives defined outside the SSH RFCs

The hashes and the RSA, Ed25519 and Ed448 signatures are the shared crypto
specification's (`CryptoSpec`). The random source and the primitives that
specification does not state are parameters (`Prims`, see the header).
Everything the SSH RFCs say about how they are used is stated where they are
used. -/

/- States no RFC rule: the octets of this spec as the crypto specification's octets. -/
def toWire (b : Bytes) : Wire.Bytes := b.map fun x => Wire.byte x.toNat

/- States no RFC rule: the crypto specification's octets as this spec's octets. -/
def ofWire (b : Wire.Bytes) : Bytes := b.map fun x => x.val.toUInt8

/- RFC text (verbatim):
RFC 4253 6.3:
   An encryption algorithm and a key will be negotiated during the key
   exchange.  When encryption is in effect, the packet length, padding
   length, payload, and padding fields of each packet MUST be encrypted
   with the given algorithm.

   The following ciphers are currently defined:

      3des-cbc         REQUIRED          three-key 3DES in CBC mode
      blowfish-cbc     OPTIONAL          Blowfish in CBC mode
      twofish256-cbc   OPTIONAL          Twofish in CBC mode,
                                         with a 256-bit key
      twofish-cbc      OPTIONAL          alias for "twofish256-cbc"
                                         (this is being retained
                                         for historical reasons)
      twofish192-cbc   OPTIONAL          Twofish with a 192-bit key
      twofish128-cbc   OPTIONAL          Twofish with a 128-bit key
      aes256-cbc       OPTIONAL          AES in CBC mode,
                                         with a 256-bit key
      aes192-cbc       OPTIONAL          AES with a 192-bit key
      aes128-cbc       RECOMMENDED       AES with a 128-bit key
      serpent256-cbc   OPTIONAL          Serpent in CBC mode, with
                                         a 256-bit key
      serpent192-cbc   OPTIONAL          Serpent with a 192-bit key
      serpent128-cbc   OPTIONAL          Serpent with a 128-bit key
      arcfour          OPTIONAL          the ARCFOUR stream cipher
                                         with a 128-bit key
      idea-cbc         OPTIONAL          IDEA in CBC mode
      cast128-cbc      OPTIONAL          CAST-128 in CBC mode
      none             OPTIONAL          no encryption; NOT RECOMMENDED

   The "3des-cbc" cipher is three-key triple-DES (encrypt-decrypt-
   encrypt), where the first 8 bytes of the key are used for the first
   encryption, the next 8 bytes for the decryption, and the following 8
   bytes for the final encryption.  This requires 24 bytes of key data
   (of which 168 bits are actually used).  To implement CBC mode, outer
   chaining MUST be used (i.e., there is only one initialization
   vector).  This is a block cipher with 8-byte blocks.  This algorithm
   is defined in [FIPS-46-3].  Note that since this algorithm only has
   an effective key length of 112 bits ([SCHNEIER]), it does not meet
   the specifications that SSH encryption algorithms should use keys of
   128 bits or more.  However, this algorithm is still REQUIRED for
   historical reasons; essentially, all known implementations at the
   time of this writing support this algorithm, and it is commonly used
   because it is the fundamental interoperable algorithm.  At some
   future time, it is expected that another algorithm, one with better
   strength, will become so prevalent and ubiquitous that the use of
   "3des-cbc" will be deprecated by another STANDARDS ACTION.

   The "blowfish-cbc" cipher is Blowfish in CBC mode, with 128-bit keys
   [SCHNEIER].  This is a block cipher with 8-byte blocks.

   The "twofish-cbc" or "twofish256-cbc" cipher is Twofish in CBC mode,
   with 256-bit keys as described [TWOFISH].  This is a block cipher
   with 16-byte blocks.

   The "twofish192-cbc" cipher is the same as above, but with a 192-bit
   key.

   The "twofish128-cbc" cipher is the same as above, but with a 128-bit
   key.

   The "aes256-cbc" cipher is AES (Advanced Encryption Standard)
   [FIPS-197], in CBC mode.  This version uses a 256-bit key.

   The "aes192-cbc" cipher is the same as above, but with a 192-bit key.

   The "aes128-cbc" cipher is the same as above, but with a 128-bit key.

   The "serpent256-cbc" cipher in CBC mode, with a 256-bit key as
   described in the Serpent AES submission.

   The "serpent192-cbc" cipher is the same as above, but with a 192-bit
   key.

   The "serpent128-cbc" cipher is the same as above, but with a 128-bit
   key.

   The "arcfour" cipher is the Arcfour stream cipher with 128-bit keys.
   The Arcfour cipher is believed to be compatible with the RC4 cipher
   [SCHNEIER].  Arcfour (and RC4) has problems with weak keys, and
   should be used with caution.

   The "idea-cbc" cipher is the IDEA cipher in CBC mode [SCHNEIER].

   The "cast128-cbc" cipher is the CAST-128 cipher in CBC mode with a
   128-bit key [RFC2144].

   The "none" algorithm specifies that no encryption is to be done.
   Note that this method provides no confidentiality protection, and it
   is NOT RECOMMENDED.  Some functionality (e.g., password
   authentication) may be disabled for security reasons if this cipher
   is chosen.
-/
/-- The block algorithms of the CBC ciphers named in RFC 4253 §6.3. -/
inductive BlockAlg where
  | des | blowfish | twofish | aes | serpent | idea | cast128
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 4253 6.3:
   An encryption algorithm and a key will be negotiated during the key
   exchange.  When encryption is in effect, the packet length, padding
   length, payload, and padding fields of each packet MUST be encrypted
   with the given algorithm.

   The following ciphers are currently defined:

      3des-cbc         REQUIRED          three-key 3DES in CBC mode
      blowfish-cbc     OPTIONAL          Blowfish in CBC mode
      twofish256-cbc   OPTIONAL          Twofish in CBC mode,
                                         with a 256-bit key
      twofish-cbc      OPTIONAL          alias for "twofish256-cbc"
                                         (this is being retained
                                         for historical reasons)
      twofish192-cbc   OPTIONAL          Twofish with a 192-bit key
      twofish128-cbc   OPTIONAL          Twofish with a 128-bit key
      aes256-cbc       OPTIONAL          AES in CBC mode,
                                         with a 256-bit key
      aes192-cbc       OPTIONAL          AES with a 192-bit key
      aes128-cbc       RECOMMENDED       AES with a 128-bit key
      serpent256-cbc   OPTIONAL          Serpent in CBC mode, with
                                         a 256-bit key
      serpent192-cbc   OPTIONAL          Serpent with a 192-bit key
      serpent128-cbc   OPTIONAL          Serpent with a 128-bit key
      arcfour          OPTIONAL          the ARCFOUR stream cipher
                                         with a 128-bit key
      idea-cbc         OPTIONAL          IDEA in CBC mode
      cast128-cbc      OPTIONAL          CAST-128 in CBC mode
      none             OPTIONAL          no encryption; NOT RECOMMENDED

   The "3des-cbc" cipher is three-key triple-DES (encrypt-decrypt-
   encrypt), where the first 8 bytes of the key are used for the first
   encryption, the next 8 bytes for the decryption, and the following 8
   bytes for the final encryption.  This requires 24 bytes of key data
   (of which 168 bits are actually used).  To implement CBC mode, outer
   chaining MUST be used (i.e., there is only one initialization
   vector).  This is a block cipher with 8-byte blocks.  This algorithm
   is defined in [FIPS-46-3].  Note that since this algorithm only has
   an effective key length of 112 bits ([SCHNEIER]), it does not meet
   the specifications that SSH encryption algorithms should use keys of
   128 bits or more.  However, this algorithm is still REQUIRED for
   historical reasons; essentially, all known implementations at the
   time of this writing support this algorithm, and it is commonly used
   because it is the fundamental interoperable algorithm.  At some
   future time, it is expected that another algorithm, one with better
   strength, will become so prevalent and ubiquitous that the use of
   "3des-cbc" will be deprecated by another STANDARDS ACTION.

   The "blowfish-cbc" cipher is Blowfish in CBC mode, with 128-bit keys
   [SCHNEIER].  This is a block cipher with 8-byte blocks.

   The "twofish-cbc" or "twofish256-cbc" cipher is Twofish in CBC mode,
   with 256-bit keys as described [TWOFISH].  This is a block cipher
   with 16-byte blocks.

   The "twofish192-cbc" cipher is the same as above, but with a 192-bit
   key.

   The "twofish128-cbc" cipher is the same as above, but with a 128-bit
   key.

   The "aes256-cbc" cipher is AES (Advanced Encryption Standard)
   [FIPS-197], in CBC mode.  This version uses a 256-bit key.

   The "aes192-cbc" cipher is the same as above, but with a 192-bit key.

   The "aes128-cbc" cipher is the same as above, but with a 128-bit key.

   The "serpent256-cbc" cipher in CBC mode, with a 256-bit key as
   described in the Serpent AES submission.

   The "serpent192-cbc" cipher is the same as above, but with a 192-bit
   key.

   The "serpent128-cbc" cipher is the same as above, but with a 128-bit
   key.

   The "arcfour" cipher is the Arcfour stream cipher with 128-bit keys.
   The Arcfour cipher is believed to be compatible with the RC4 cipher
   [SCHNEIER].  Arcfour (and RC4) has problems with weak keys, and
   should be used with caution.

   The "idea-cbc" cipher is the IDEA cipher in CBC mode [SCHNEIER].

   The "cast128-cbc" cipher is the CAST-128 cipher in CBC mode with a
   128-bit key [RFC2144].

   The "none" algorithm specifies that no encryption is to be done.
   Note that this method provides no confidentiality protection, and it
   is NOT RECOMMENDED.  Some functionality (e.g., password
   authentication) may be disabled for security reasons if this cipher
   is chosen.

RFC 4344 4:
   The "aes128-ctr" method uses AES (the Advanced Encryption Standard,
   formerly Rijndael) with 128-bit keys [AES].  The block size is 16
   bytes.
-/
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

/- RFC text (verbatim):
RFC 5656 10.1:
     Every SSH ECC implementation MUST support the named curves below.
     These curves are defined in [SEC2]; the NIST curves were originally
     defined in [NIST-CURVES].  These curves SHOULD always be enabled
     unless specifically disabled by local security policy.

                +----------+-----------+---------------------+
                |   NIST*  |    SEC    |         OID         |
                +----------+-----------+---------------------+
                | nistp256 | secp256r1 | 1.2.840.10045.3.1.7 |
                |          |           |                     |
                | nistp384 | secp384r1 |     1.3.132.0.34    |
                |          |           |                     |
                | nistp521 | secp521r1 |     1.3.132.0.35    |
                +----------+-----------+---------------------+

RFC 8731 3:
     The methods are based on Curve25519 and Curve448 scalar
     multiplication, as described in [RFC7748].  Private and public keys
     are generated as described therein.  Public keys are defined as
     strings of 32 bytes for Curve25519 and 56 bytes for Curve448.
-/
/-- The curves of the ECDH key exchange methods: the three REQUIRED NIST
curves of RFC 5656 §10.1 and the two curves of RFC 8731 §3. Their
arithmetic is defined outside the SSH RFCs (SEC 1 and SEC 2; RFC 7748) and is
reached through `Prims`. -/
inductive EcdhCurve where
  | nistp256
  | nistp384
  | nistp521
  | curve25519
  | curve448
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 8731 3:
     The methods are based on Curve25519 and Curve448 scalar
     multiplication, as described in [RFC7748].  Private and public keys
     are generated as described therein.  Public keys are defined as
     strings of 32 bytes for Curve25519 and 56 bytes for Curve448.
-/
/-- RFC 8731 §3: the public key length of the Curve25519 and Curve448
methods; none for the NIST curves, whose points are SEC 1 octet strings of
more than one form ("point compression MAY be used", RFC 5656 §4). -/
def EcdhCurve.publicLen : EcdhCurve → Option Nat
  | .curve25519 => some 32
  | .curve448 => some 56
  | _ => none

/- RFC text (verbatim):
RFC 4253 7.1:
      cookie
         The 'cookie' MUST be a random value generated by the sender.
         Its purpose is to make it impossible for either side to fully
         determine the keys and the session identifier.

RFC 4253 6.3:
   The "3des-cbc" cipher is three-key triple-DES (encrypt-decrypt-
   encrypt), where the first 8 bytes of the key are used for the first
   encryption, the next 8 bytes for the decryption, and the following 8
   bytes for the final encryption.  This requires 24 bytes of key data
   (of which 168 bits are actually used).  To implement CBC mode, outer
   chaining MUST be used (i.e., there is only one initialization
   vector).  This is a block cipher with 8-byte blocks.  This algorithm
   is defined in [FIPS-46-3].  Note that since this algorithm only has
   an effective key length of 112 bits ([SCHNEIER]), it does not meet
   the specifications that SSH encryption algorithms should use keys of
   128 bits or more.  However, this algorithm is still REQUIRED for
   historical reasons; essentially, all known implementations at the
   time of this writing support this algorithm, and it is commonly used
   because it is the fundamental interoperable algorithm.  At some
   future time, it is expected that another algorithm, one with better
   strength, will become so prevalent and ubiquitous that the use of
   "3des-cbc" will be deprecated by another STANDARDS ACTION.

   The "arcfour" cipher is the Arcfour stream cipher with 128-bit keys.
   The Arcfour cipher is believed to be compatible with the RC4 cipher
   [SCHNEIER].  Arcfour (and RC4) has problems with weak keys, and
   should be used with caution.

RFC 4253 6.4:
   The "hmac-*" algorithms are described in [RFC2104].  The "*-n" MACs
   use only the first n bits of the resulting value.

RFC 4253 6.2:
   The "zlib" compression is described in [RFC1950] and in [RFC1951].
   The compression context is initialized after each key exchange, and
   is passed from one packet to the next, with only a partial flush
   being performed at the end of each packet.  A partial flush means
   that the current compressed block is ended and all data will be
   output.  If the current block is not a stored block, one or more
   empty blocks are added after the current block to ensure that there
   are at least 8 bits, counting from the start of the end-of-block code
   of the current block to the end of the packet payload.

RFC 4253 6.6:
   Signing and verifying using this key format is done according to the
   Digital Signature Standard [FIPS-186-2] using the SHA-1 hash
   [FIPS-180-2].

   Signing and verifying using this key format is performed according to
   the RSASSA-PKCS1-v1_5 scheme in [RFC3447] using the SHA-1 hash.

RFC 8332 3:
   Since RSA keys are not dependent on the choice of hash function, the
   new public key algorithms reuse the "ssh-rsa" public key format as
   defined in [RFC4253]:

RFC 8709 4:
   The "ssh-ed25519" key format has the following encoding:

   string  "ssh-ed25519"

   string  key

   Here, 'key' is the 32-octet public key described in [RFC8032],
   Section 5.1.5.

RFC 4252 7:
   Any public key algorithm may be offered for use in authentication.
   In particular, the list is not constrained by what was negotiated
   during key exchange.  If the server does not support some algorithm,
   it MUST simply reject the request.
-/
structure Prims where
  /-- The actual random source's independent sixteen-byte cookie draws,
  indexed by connection and exchange (§7.1). Randomness is a contract of
  this external generator, not a property that can be established by
  inspecting one generated value. -/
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
  /-- RFC 8032 §5.1.7 step 3: "Check the group equation [8][S]B = [8]R +
  [8][k]A'. It's sufficient, but not required, to instead check [S]B = R +
  [k]A'." The verifier's choice: true for the cofactored equation
  (`CryptoSpec.ed25519Verify`). -/
  ed25519Cofactored : Bool
  /-- RFC 8032 §5.2.7 step 3, the same choice for Ed448
  (`CryptoSpec.ed448Verify`). -/
  ed448Cofactored : Bool
  /-- The order n of the base point of a NIST curve (SEC 2): a private key d
  is an integer in [1, n-1] (SEC 1 §3.2.1, RFC 5656 §4). -/
  ecdhOrder : EcdhCurve → Nat
  /-- `ecdhPublicOk curve d q`: q is an encoding of the public key of private
  key d. NIST curves: an octet string of the point dG (SEC 1 §3.2.1, §2.3.3,
  compressed or not, RFC 5656 §4). Curve25519 / Curve448: the 32 / 56 bytes
  X25519(d, 9) / X448(d, 5) (RFC 7748 §6.1, §6.2), d being the integer of the
  random private key bytes. -/
  ecdhPublicOk : EcdhCurve → Nat → Bytes → Bool
  /-- Public key validation of a NIST curve point octet string (SEC 1
  §3.2.2): it decodes (SEC 1 §2.3.4) to a point of the curve, not the point at
  infinity, of order n. RFC 5656 §4: "All elliptic curve public keys MUST be
  validated after they are received." -/
  ecdhPointValid : EcdhCurve → Bytes → Bool
  /-- The ECDH primitive with private key d and the peer's public key q: for
  a NIST curve the field element xp of SEC 1 §3.3.2 (cofactor
  multiplication) as an octet string (SEC 1 §2.3.5), none when the product is
  the point at infinity; for Curve25519 / Curve448 the 32 / 56-byte string
  X25519(d, q) / X448(d, q) of RFC 7748 §5. -/
  ecdhShared : EcdhCurve → Nat → Bytes → Option Bytes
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

/- RFC text (verbatim):
RFC 4253 6.6:
   The key type MUST always be explicitly known (from algorithm
   negotiation or some other source).  It is not normally included in
   the key blob.

   Certificates and public keys are encoded as follows:

   Signatures are encoded as follows:

   The "ssh-dss" key format has the following specific encoding:

   Signing and verifying using this key format is done according to the
   Digital Signature Standard [FIPS-186-2] using the SHA-1 hash
   [FIPS-180-2].

   The resulting signature is encoded as follows:

   The value for 'dss_signature_blob' is encoded as a string containing
   r, followed by s (which are 160-bit integers, without lengths or
   padding, unsigned, and in network byte order).

   The "ssh-rsa" key format has the following specific encoding:

   Signing and verifying using this key format is performed according to
   the RSASSA-PKCS1-v1_5 scheme in [RFC3447] using the SHA-1 hash.

   The value for 'rsa_signature_blob' is encoded as a string containing
   s (which is an integer, without lengths or padding, unsigned, and in
   network byte order).

   The "pgp-sign-rsa" method indicates the certificates, the public key,
   and the signature are in OpenPGP compatible binary format
   ([RFC2440]).  This method indicates that the key is an RSA-key.
-/
/-- "ssh-dss" public key: string "ssh-dss", mpint p, q, g, y. -/
def encDssKey (p q g y : Int) : Bytes :=
  encStr (nm "ssh-dss") ++ encMpint p ++ encMpint q ++ encMpint g ++ encMpint y

/- RFC text (verbatim):
RFC 4253 6.6:
   The key type MUST always be explicitly known (from algorithm
   negotiation or some other source).  It is not normally included in
   the key blob.

   Certificates and public keys are encoded as follows:

   Signatures are encoded as follows:

   The "ssh-dss" key format has the following specific encoding:

   Signing and verifying using this key format is done according to the
   Digital Signature Standard [FIPS-186-2] using the SHA-1 hash
   [FIPS-180-2].

   The resulting signature is encoded as follows:

   The value for 'dss_signature_blob' is encoded as a string containing
   r, followed by s (which are 160-bit integers, without lengths or
   padding, unsigned, and in network byte order).

   The "ssh-rsa" key format has the following specific encoding:

   Signing and verifying using this key format is performed according to
   the RSASSA-PKCS1-v1_5 scheme in [RFC3447] using the SHA-1 hash.

   The value for 'rsa_signature_blob' is encoded as a string containing
   s (which is an integer, without lengths or padding, unsigned, and in
   network byte order).

   The "pgp-sign-rsa" method indicates the certificates, the public key,
   and the signature are in OpenPGP compatible binary format
   ([RFC2440]).  This method indicates that the key is an RSA-key.
-/
/-- "ssh-rsa" public key: string "ssh-rsa", mpint e, mpint n. -/
def encRsaKey (e n : Int) : Bytes := encStr (nm "ssh-rsa") ++ encMpint e ++ encMpint n

/- RFC text (verbatim):
RFC 4253 6.6:
   The key type MUST always be explicitly known (from algorithm
   negotiation or some other source).  It is not normally included in
   the key blob.

   Certificates and public keys are encoded as follows:

   Signatures are encoded as follows:

   The "ssh-dss" key format has the following specific encoding:

   Signing and verifying using this key format is done according to the
   Digital Signature Standard [FIPS-186-2] using the SHA-1 hash
   [FIPS-180-2].

   The resulting signature is encoded as follows:

   The value for 'dss_signature_blob' is encoded as a string containing
   r, followed by s (which are 160-bit integers, without lengths or
   padding, unsigned, and in network byte order).

   The "ssh-rsa" key format has the following specific encoding:

   Signing and verifying using this key format is performed according to
   the RSASSA-PKCS1-v1_5 scheme in [RFC3447] using the SHA-1 hash.

   The value for 'rsa_signature_blob' is encoded as a string containing
   s (which is an integer, without lengths or padding, unsigned, and in
   network byte order).

   The "pgp-sign-rsa" method indicates the certificates, the public key,
   and the signature are in OpenPGP compatible binary format
   ([RFC2440]).  This method indicates that the key is an RSA-key.

RFC 8709 4:
   The "ssh-ed25519" key format has the following encoding:

   string  "ssh-ed25519"

   string  key

   Here, 'key' is the 32-octet public key described in [RFC8032],
   Section 5.1.5.

RFC 8709 5:
   Signatures are generated according to the procedure in Sections 5.1.6
   and 5.2.6 of [RFC8032].

RFC 8709 6:
   The "ssh-ed25519" key format has the following encoding:

   string  "ssh-ed25519"

   string  signature

   Here, 'signature' is the 64-octet signature produced in accordance
   with [RFC8032], Section 5.1.6.
-/
/- RFC text (verbatim):
RFC 8709 3:
     The name of the algorithm is "ssh-ed448".  This algorithm only
     supports signing and not encryption.

RFC 8709 4:
     The "ssh-ed448" key format has the following encoding:

     string  "ssh-ed448"

     string  key

     Here, 'key' is the 57-octet public key described in [RFC8032],
     Section 5.2.5.

RFC 8709 6:
     The "ssh-ed448" key format has the following encoding:

     string  "ssh-ed448"

     string  signature

     Here, 'signature' is the 114-octet signature produced in accordance
     with [RFC8032], Section 5.2.6.
-/
inductive HostKey where
  | dss (p q g y : Int)
  | rsa (e n : Int)
  /-- RFC 8709 §4: the encoding is the string "ssh-ed25519" then the string
  key, the key being the
  32-octet public key of RFC 8032 §5.1.5. -/
  | ed25519 (key : Bytes)
  /-- RFC 8709 §4: the encoding is the string "ssh-ed448" then the string key,
  the key being the
  57-octet public key of RFC 8032 §5.2.5. -/
  | ed448 (key : Bytes)
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 4253 6.6:
   The key type MUST always be explicitly known (from algorithm
   negotiation or some other source).  It is not normally included in
   the key blob.

   Certificates and public keys are encoded as follows:

   Signatures are encoded as follows:

   The "ssh-dss" key format has the following specific encoding:

   Signing and verifying using this key format is done according to the
   Digital Signature Standard [FIPS-186-2] using the SHA-1 hash
   [FIPS-180-2].

   The resulting signature is encoded as follows:

   The value for 'dss_signature_blob' is encoded as a string containing
   r, followed by s (which are 160-bit integers, without lengths or
   padding, unsigned, and in network byte order).

   The "ssh-rsa" key format has the following specific encoding:

   Signing and verifying using this key format is performed according to
   the RSASSA-PKCS1-v1_5 scheme in [RFC3447] using the SHA-1 hash.

   The value for 'rsa_signature_blob' is encoded as a string containing
   s (which is an integer, without lengths or padding, unsigned, and in
   network byte order).

   The "pgp-sign-rsa" method indicates the certificates, the public key,
   and the signature are in OpenPGP compatible binary format
   ([RFC2440]).  This method indicates that the key is an RSA-key.

RFC 8332 3:
   Since RSA keys are not dependent on the choice of hash function, the
   new public key algorithms reuse the "ssh-rsa" public key format as
   defined in [RFC4253]:

   The resulting signature is encoded as follows:

   The value for 'rsa_signature_blob' is encoded as a string that
   contains an octet string S (which is the output of RSASSA-PKCS1-v1_5)
   and that has the same length (in octets) as the RSA modulus.  When S
   contains leading zeros, there exist signers that will send a shorter
   encoding of S that omits them.  A verifier MAY accept shorter
   encodings of S with one or more leading zeros omitted.

RFC 8709 4:
   The "ssh-ed25519" key format has the following encoding:

   string  "ssh-ed25519"

   string  key

   Here, 'key' is the 32-octet public key described in [RFC8032],
   Section 5.1.5.

RFC 8709 5:
   Signatures are generated according to the procedure in Sections 5.1.6
   and 5.2.6 of [RFC8032].

RFC 8709 6:
   The "ssh-ed25519" key format has the following encoding:

   string  "ssh-ed25519"

   string  signature

   Here, 'signature' is the 64-octet signature produced in accordance
   with [RFC8032], Section 5.1.6.
-/
/- RFC text (verbatim):
RFC 8709 3:
     The name of the algorithm is "ssh-ed448".  This algorithm only
     supports signing and not encryption.

RFC 8709 4:
     The "ssh-ed448" key format has the following encoding:

     string  "ssh-ed448"

     string  key

     Here, 'key' is the 57-octet public key described in [RFC8032],
     Section 5.2.5.

RFC 8709 6:
     The "ssh-ed448" key format has the following encoding:

     string  "ssh-ed448"

     string  signature

     Here, 'signature' is the 114-octet signature produced in accordance
     with [RFC8032], Section 5.2.6.
-/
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
    else if id = nm "ssh-ed448" then do
      let k ← pStr; pEnd
      pure (some (HostKey.ed448 k))
    else pure none : Parser (Option HostKey)).run' blob

/- RFC text (verbatim):
RFC 4253 6.6:
   The key type MUST always be explicitly known (from algorithm
   negotiation or some other source).  It is not normally included in
   the key blob.

   Certificates and public keys are encoded as follows:

   Signatures are encoded as follows:

   The "ssh-dss" key format has the following specific encoding:

   Signing and verifying using this key format is done according to the
   Digital Signature Standard [FIPS-186-2] using the SHA-1 hash
   [FIPS-180-2].

   The resulting signature is encoded as follows:

   The value for 'dss_signature_blob' is encoded as a string containing
   r, followed by s (which are 160-bit integers, without lengths or
   padding, unsigned, and in network byte order).

   The "ssh-rsa" key format has the following specific encoding:

   Signing and verifying using this key format is performed according to
   the RSASSA-PKCS1-v1_5 scheme in [RFC3447] using the SHA-1 hash.

   The value for 'rsa_signature_blob' is encoded as a string containing
   s (which is an integer, without lengths or padding, unsigned, and in
   network byte order).

   The "pgp-sign-rsa" method indicates the certificates, the public key,
   and the signature are in OpenPGP compatible binary format
   ([RFC2440]).  This method indicates that the key is an RSA-key.

RFC 8332 3:
   Since RSA keys are not dependent on the choice of hash function, the
   new public key algorithms reuse the "ssh-rsa" public key format as
   defined in [RFC4253]:

   The resulting signature is encoded as follows:

   The value for 'rsa_signature_blob' is encoded as a string that
   contains an octet string S (which is the output of RSASSA-PKCS1-v1_5)
   and that has the same length (in octets) as the RSA modulus.  When S
   contains leading zeros, there exist signers that will send a shorter
   encoding of S that omits them.  A verifier MAY accept shorter
   encodings of S with one or more leading zeros omitted.

RFC 8709 4:
   The "ssh-ed25519" key format has the following encoding:

   string  "ssh-ed25519"

   string  key

   Here, 'key' is the 32-octet public key described in [RFC8032],
   Section 5.1.5.

RFC 8709 5:
   Signatures are generated according to the procedure in Sections 5.1.6
   and 5.2.6 of [RFC8032].

RFC 8709 6:
   The "ssh-ed25519" key format has the following encoding:

   string  "ssh-ed25519"

   string  signature

   Here, 'signature' is the 64-octet signature produced in accordance
   with [RFC8032], Section 5.1.6.
-/
/-- RFC 4253 §6.6 defines the complete DSS and RSA public-key blobs and
the format identifier of the OpenPGP blobs. RFC 8332 §3: "rsa-sha2-256" and
"rsa-sha2-512" use the "ssh-rsa" key format. RFC 8709 §4: an "ssh-ed25519"
key is the 32-octet key of RFC 8032. A publickey probe still carries a
public key in its advertised algorithm's format, even without a signature
(RFC 4252 §7). Extension key formats belong to their defining specifications. -/
/- RFC text (verbatim):
RFC 8709 3:
     The name of the algorithm is "ssh-ed448".  This algorithm only
     supports signing and not encryption.

RFC 8709 4:
     The "ssh-ed448" key format has the following encoding:

     string  "ssh-ed448"

     string  key

     Here, 'key' is the 57-octet public key described in [RFC8032],
     Section 5.2.5.

RFC 8709 6:
     The "ssh-ed448" key format has the following encoding:

     string  "ssh-ed448"

     string  signature

     Here, 'signature' is the 114-octet signature produced in accordance
     with [RFC8032], Section 5.2.6.
-/
def PublicKeyBlobOk (alg blob : Bytes) : Prop :=
  if alg = nm "ssh-dss" then
    ∃ p q g y, decodeHostKey blob = .ok (some (.dss p q g y))
  else if alg = nm "ssh-rsa" ∨ alg = nm "rsa-sha2-256" ∨ alg = nm "rsa-sha2-512" then
    ∃ e n, decodeHostKey blob = .ok (some (.rsa e n))
  else if alg = nm "ssh-ed25519" then
    ∃ k, decodeHostKey blob = .ok (some (.ed25519 k)) ∧ k.length = 32
  else if alg = nm "ssh-ed448" then
    ∃ k, decodeHostKey blob = .ok (some (.ed448 k)) ∧ k.length = 57
  else if alg = nm "pgp-sign-rsa" ∨ alg = nm "pgp-sign-dss" then
    ∃ data, blob = encStr alg ++ data
  else True

/- RFC text (verbatim):
RFC 4253 6.6:
   The key type MUST always be explicitly known (from algorithm
   negotiation or some other source).  It is not normally included in
   the key blob.

   Certificates and public keys are encoded as follows:

   Signatures are encoded as follows:

   The "ssh-dss" key format has the following specific encoding:

   Signing and verifying using this key format is done according to the
   Digital Signature Standard [FIPS-186-2] using the SHA-1 hash
   [FIPS-180-2].

   The resulting signature is encoded as follows:

   The value for 'dss_signature_blob' is encoded as a string containing
   r, followed by s (which are 160-bit integers, without lengths or
   padding, unsigned, and in network byte order).

   The "ssh-rsa" key format has the following specific encoding:

   Signing and verifying using this key format is performed according to
   the RSASSA-PKCS1-v1_5 scheme in [RFC3447] using the SHA-1 hash.

   The value for 'rsa_signature_blob' is encoded as a string containing
   s (which is an integer, without lengths or padding, unsigned, and in
   network byte order).

   The "pgp-sign-rsa" method indicates the certificates, the public key,
   and the signature are in OpenPGP compatible binary format
   ([RFC2440]).  This method indicates that the key is an RSA-key.
-/
/-- A signature: string format identifier, string blob. "ssh-dss": the blob is
r then s, each a 160-bit unsigned integer "without lengths or padding", so
exactly 40 bytes. "ssh-rsa": the blob is s, unsigned, without lengths or
padding. -/
structure Signature where
  format : Bytes
  blob : Bytes
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 4253 6.6:
   The key type MUST always be explicitly known (from algorithm
   negotiation or some other source).  It is not normally included in
   the key blob.

   Certificates and public keys are encoded as follows:

   Signatures are encoded as follows:

   The "ssh-dss" key format has the following specific encoding:

   Signing and verifying using this key format is done according to the
   Digital Signature Standard [FIPS-186-2] using the SHA-1 hash
   [FIPS-180-2].

   The resulting signature is encoded as follows:

   The value for 'dss_signature_blob' is encoded as a string containing
   r, followed by s (which are 160-bit integers, without lengths or
   padding, unsigned, and in network byte order).

   The "ssh-rsa" key format has the following specific encoding:

   Signing and verifying using this key format is performed according to
   the RSASSA-PKCS1-v1_5 scheme in [RFC3447] using the SHA-1 hash.

   The value for 'rsa_signature_blob' is encoded as a string containing
   s (which is an integer, without lengths or padding, unsigned, and in
   network byte order).

   The "pgp-sign-rsa" method indicates the certificates, the public key,
   and the signature are in OpenPGP compatible binary format
   ([RFC2440]).  This method indicates that the key is an RSA-key.
-/
def encSignature (s : Signature) : Bytes := encStr s.format ++ encStr s.blob

/- RFC text (verbatim):
RFC 4253 6.6:
   The key type MUST always be explicitly known (from algorithm
   negotiation or some other source).  It is not normally included in
   the key blob.

   Certificates and public keys are encoded as follows:

   Signatures are encoded as follows:

   The "ssh-dss" key format has the following specific encoding:

   Signing and verifying using this key format is done according to the
   Digital Signature Standard [FIPS-186-2] using the SHA-1 hash
   [FIPS-180-2].

   The resulting signature is encoded as follows:

   The value for 'dss_signature_blob' is encoded as a string containing
   r, followed by s (which are 160-bit integers, without lengths or
   padding, unsigned, and in network byte order).

   The "ssh-rsa" key format has the following specific encoding:

   Signing and verifying using this key format is performed according to
   the RSASSA-PKCS1-v1_5 scheme in [RFC3447] using the SHA-1 hash.

   The value for 'rsa_signature_blob' is encoded as a string containing
   s (which is an integer, without lengths or padding, unsigned, and in
   network byte order).

   The "pgp-sign-rsa" method indicates the certificates, the public key,
   and the signature are in OpenPGP compatible binary format
   ([RFC2440]).  This method indicates that the key is an RSA-key.
-/
def decodeSignature (b : Bytes) : Except DecodeError Signature :=
  (do let f ← pStr; let s ← pStr; pEnd; pure (Signature.mk f s) : Parser Signature).run' b

/- RFC text (verbatim):
RFC 4253 6.6:
   The key type MUST always be explicitly known (from algorithm
   negotiation or some other source).  It is not normally included in
   the key blob.

   Certificates and public keys are encoded as follows:

   Signatures are encoded as follows:

   The "ssh-dss" key format has the following specific encoding:

   Signing and verifying using this key format is done according to the
   Digital Signature Standard [FIPS-186-2] using the SHA-1 hash
   [FIPS-180-2].

   The resulting signature is encoded as follows:

   The value for 'dss_signature_blob' is encoded as a string containing
   r, followed by s (which are 160-bit integers, without lengths or
   padding, unsigned, and in network byte order).

   The "ssh-rsa" key format has the following specific encoding:

   Signing and verifying using this key format is performed according to
   the RSASSA-PKCS1-v1_5 scheme in [RFC3447] using the SHA-1 hash.

   The value for 'rsa_signature_blob' is encoded as a string containing
   s (which is an integer, without lengths or padding, unsigned, and in
   network byte order).

   The "pgp-sign-rsa" method indicates the certificates, the public key,
   and the signature are in OpenPGP compatible binary format
   ([RFC2440]).  This method indicates that the key is an RSA-key.
-/
/-- "Public key/certificate formats that do not explicitly specify a signature
format identifier MUST use the public key/certificate format identifier as
the signature identifier." -/
def signatureFormatMatches (keyFormat : Bytes) (s : Signature) : Prop := s.format = keyFormat

/- RFC text (verbatim):
RFC 4253 6.6:
   The key type MUST always be explicitly known (from algorithm
   negotiation or some other source).  It is not normally included in
   the key blob.

   Certificates and public keys are encoded as follows:

   Signatures are encoded as follows:

   The "ssh-dss" key format has the following specific encoding:

   Signing and verifying using this key format is done according to the
   Digital Signature Standard [FIPS-186-2] using the SHA-1 hash
   [FIPS-180-2].

   The resulting signature is encoded as follows:

   The value for 'dss_signature_blob' is encoded as a string containing
   r, followed by s (which are 160-bit integers, without lengths or
   padding, unsigned, and in network byte order).

   The "ssh-rsa" key format has the following specific encoding:

   Signing and verifying using this key format is performed according to
   the RSASSA-PKCS1-v1_5 scheme in [RFC3447] using the SHA-1 hash.

   The value for 'rsa_signature_blob' is encoded as a string containing
   s (which is an integer, without lengths or padding, unsigned, and in
   network byte order).

   The "pgp-sign-rsa" method indicates the certificates, the public key,
   and the signature are in OpenPGP compatible binary format
   ([RFC2440]).  This method indicates that the key is an RSA-key.

RFC 8332 3:
   Since RSA keys are not dependent on the choice of hash function, the
   new public key algorithms reuse the "ssh-rsa" public key format as
   defined in [RFC4253]:

   The resulting signature is encoded as follows:

   The value for 'rsa_signature_blob' is encoded as a string that
   contains an octet string S (which is the output of RSASSA-PKCS1-v1_5)
   and that has the same length (in octets) as the RSA modulus.  When S
   contains leading zeros, there exist signers that will send a shorter
   encoding of S that omits them.  A verifier MAY accept shorter
   encodings of S with one or more leading zeros omitted.

RFC 8709 4:
   The "ssh-ed25519" key format has the following encoding:

   string  "ssh-ed25519"

   string  key

   Here, 'key' is the 32-octet public key described in [RFC8032],
   Section 5.1.5.

RFC 8709 5:
   Signatures are generated according to the procedure in Sections 5.1.6
   and 5.2.6 of [RFC8032].

RFC 8709 6:
   The "ssh-ed25519" key format has the following encoding:

   string  "ssh-ed25519"

   string  signature

   Here, 'signature' is the 64-octet signature produced in accordance
   with [RFC8032], Section 5.1.6.
-/
/- RFC text (verbatim):
RFC 4253 6.6:
   The "ssh-rsa" key format has the following specific encoding:

      string    "ssh-rsa"
      mpint     e
      mpint     n

   Here the 'e' and 'n' parameters form the signature key blob.

   Signing and verifying using this key format is performed according to
   the RSASSA-PKCS1-v1_5 scheme in [RFC3447] using the SHA-1 hash.

   The resulting signature is encoded as follows:

      string    "ssh-rsa"
      string    rsa_signature_blob

   The value for 'rsa_signature_blob' is encoded as a string containing
   s (which is an integer, without lengths or padding, unsigned, and in
   network byte order).

RFC 8332 3:
   The value for 'rsa_signature_blob' is encoded as a string that
   contains an octet string S (which is the output of RSASSA-PKCS1-v1_5)
   and that has the same length (in octets) as the RSA modulus.  When S
   contains leading zeros, there exist signers that will send a shorter
   encoding of S that omits them.  A verifier MAY accept shorter
   encodings of S with one or more leading zeros omitted.
-/
/-- RSASSA-PKCS1-v1_5 verification (RFC 8017 §8.2.2, `CryptoSpec.rsaPkcs1Verify`)
with hash `h` under the key (n, e): the signature integer s of the blob,
which is no longer than the modulus, as the octet string of the modulus's
length (I2OSP(s, k)). For "ssh-rsa" the blob has no padding; for
"rsa-sha2-256" and "rsa-sha2-512" it is S, or S without leading zeros (RFC
8332 §3: "A verifier MAY accept shorter encodings"). -/
def RsaVerifies (h : CryptoSpec.SignatureHash) (e n : Int) (blob data : Bytes) : Prop :=
  let k := CryptoSpec.rsaModLen (Wire.beBytes (CryptoSpec.bitLength n.toNat / 8 + 1) n.toNat)
  blob.length ≤ k ∧
    CryptoSpec.rsaPkcs1Verify h
      ⟨Wire.beBytes (CryptoSpec.bitLength n.toNat / 8 + 1) n.toNat,
        Wire.beBytes (CryptoSpec.bitLength e.toNat / 8 + 1) e.toNat⟩
      (toWire data) (Wire.beBytes k (beVal blob)) = true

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
/- RFC text (verbatim):
RFC 8709 3:
     The name of the algorithm is "ssh-ed448".  This algorithm only
     supports signing and not encryption.

RFC 8709 4:
     The "ssh-ed448" key format has the following encoding:

     string  "ssh-ed448"

     string  key

     Here, 'key' is the 57-octet public key described in [RFC8032],
     Section 5.2.5.

RFC 8709 6:
     The "ssh-ed448" key format has the following encoding:

     string  "ssh-ed448"

     string  signature

     Here, 'signature' is the 114-octet signature produced in accordance
     with [RFC8032], Section 5.2.6.
-/
def SignatureVerifies (P : Prims) (alg kS sig data : Bytes) : Prop :=
  if alg = nm "ssh-dss" then
    ∃ p q g y s, decodeHostKey kS = .ok (some (HostKey.dss p q g y)) ∧
      decodeSignature sig = .ok s ∧ signatureFormatMatches alg s ∧ s.blob.length = 40 ∧
      P.dssVerify p q g y (beVal (s.blob.take 20)) (beVal (s.blob.drop 20)) data = true
  else if alg = nm "ssh-rsa" then
    ∃ e n s, decodeHostKey kS = .ok (some (HostKey.rsa e n)) ∧
      decodeSignature sig = .ok s ∧ signatureFormatMatches alg s ∧
      RsaVerifies .sha1 e n s.blob data
  else if alg = nm "pgp-sign-rsa" ∨ alg = nm "pgp-sign-dss" then
    ∃ keyData sigData, kS = encStr alg ++ keyData ∧ sig = encStr alg ++ sigData ∧
      P.pgpVerify alg kS sigData data = true
  else if alg = nm "rsa-sha2-256" then
    ∃ e n s, decodeHostKey kS = .ok (some (HostKey.rsa e n)) ∧
      decodeSignature sig = .ok s ∧ s.format = alg ∧
      RsaVerifies .sha256 e n s.blob data
  else if alg = nm "rsa-sha2-512" then
    ∃ e n s, decodeHostKey kS = .ok (some (HostKey.rsa e n)) ∧
      decodeSignature sig = .ok s ∧ s.format = alg ∧
      RsaVerifies .sha512 e n s.blob data
  else if alg = nm "ssh-ed25519" then
    ∃ k s, decodeHostKey kS = .ok (some (HostKey.ed25519 k)) ∧ k.length = 32 ∧
      decodeSignature sig = .ok s ∧ signatureFormatMatches alg s ∧ s.blob.length = 64 ∧
      CryptoSpec.ed25519Verify P.ed25519Cofactored (toWire k) (toWire data) (toWire s.blob) = true
  else if alg = nm "ssh-ed448" then
    ∃ k s, decodeHostKey kS = .ok (some (HostKey.ed448 k)) ∧ k.length = 57 ∧
      decodeSignature sig = .ok s ∧ signatureFormatMatches alg s ∧ s.blob.length = 114 ∧
      CryptoSpec.ed448Verify P.ed448Cofactored (toWire k) (toWire data) (toWire s.blob) = true
  else False

/- RFC text (verbatim):
RFC 8709 6:
     Here, 'signature' is the 64-octet signature produced in accordance
     with [RFC8032], Section 5.1.6.

     Here, 'signature' is the 114-octet signature produced in accordance
     with [RFC8032], Section 5.2.6.

RFC 8032 5.1.7:
     3.  Check the group equation [8][S]B = [8]R + [8][k]A'.  It's
         sufficient, but not required, to instead check [S]B = R + [k]A'.

RFC 8032 5.2.7:
     3.  Check the group equation [4][S]B = [4]R + [4][k]A'.  It's
         sufficient, but not required, to instead check [S]B = R + [k]A'.
-/
/-- What a signer sends: a signature `SignatureVerifies` accepts whichever
group equation the verifier checks. RFC 8032 §5.1.7 and §5.2.7 leave that
choice to the verifier (`Prims.ed25519Cofactored`, `Prims.ed448Cofactored`),
and the signature of RFC 8032 §5.1.6 and §5.2.6, which RFC 8709 §6 requires,
meets both equations; so the signer's rule does not depend on how the signer
itself verifies. For the other algorithms there is no such choice and this is
`SignatureVerifies`. -/
def SignatureSendOk (P : Prims) (alg kS sig data : Bytes) : Prop :=
  ∀ c25519 c448 : Bool,
    SignatureVerifies { P with ed25519Cofactored := c25519, ed448Cofactored := c448 } alg kS sig data

/- RFC text (verbatim):
RFC 4253 6.6:
   ssh-dss           REQUIRED     sign   Raw DSS Key
   ssh-rsa           RECOMMENDED  sign   Raw RSA Key
   pgp-sign-rsa      OPTIONAL     sign   OpenPGP certificates (RSA key)
   pgp-sign-dss      OPTIONAL     sign   OpenPGP certificates (DSS key)

RFC 8332 3:
   Since RSA keys are not dependent on the choice of hash function, the
   new public key algorithms reuse the "ssh-rsa" public key format as
   defined in [RFC4253]:

   The resulting signature is encoded as follows:

   The value for 'rsa_signature_blob' is encoded as a string that
   contains an octet string S (which is the output of RSASSA-PKCS1-v1_5)
   and that has the same length (in octets) as the RSA modulus.  When S
   contains leading zeros, there exist signers that will send a shorter
   encoding of S that omits them.  A verifier MAY accept shorter
   encodings of S with one or more leading zeros omitted.

RFC 8709 4:
   The "ssh-ed25519" key format has the following encoding:

   string  "ssh-ed25519"

   string  key

   Here, 'key' is the 32-octet public key described in [RFC8032],
   Section 5.1.5.

RFC 8709 5:
   Signatures are generated according to the procedure in Sections 5.1.6
   and 5.2.6 of [RFC8032].

RFC 8709 6:
   The "ssh-ed25519" key format has the following encoding:

   string  "ssh-ed25519"

   string  signature

   Here, 'signature' is the 64-octet signature produced in accordance
   with [RFC8032], Section 5.1.6.
-/
/-- The public key algorithms whose key and signature formats this spec
states: those of RFC 4253 §6.6, the RSA SHA-2 signatures of RFC 8332 §3
(which update RFC 4253) and Ed25519 of RFC 8709. -/
/- RFC text (verbatim):
RFC 8709 3:
     The name of the algorithm is "ssh-ed448".  This algorithm only
     supports signing and not encryption.

RFC 8709 4:
     The "ssh-ed448" key format has the following encoding:

     string  "ssh-ed448"

     string  key

     Here, 'key' is the 57-octet public key described in [RFC8032],
     Section 5.2.5.

RFC 8709 6:
     The "ssh-ed448" key format has the following encoding:

     string  "ssh-ed448"

     string  signature

     Here, 'signature' is the 114-octet signature produced in accordance
     with [RFC8032], Section 5.2.6.
-/
def signingKeyAlgs : List Bytes :=
  [nm "ssh-dss", nm "ssh-rsa", nm "pgp-sign-rsa", nm "pgp-sign-dss", nm "rsa-sha2-256",
    nm "rsa-sha2-512", nm "ssh-ed25519", nm "ssh-ed448"]

/- RFC text (verbatim):
RFC 4252 7:
   The value of 'signature' is a signature by the corresponding private
   key over the following data, in the following order:

      string    session identifier
      byte      SSH_MSG_USERAUTH_REQUEST
      string    user name
      string    service name
      string    "publickey"
      boolean   TRUE
      string    public key algorithm name
      string    public key to be used for authentication

RFC 4252 9:
   The value of 'signature' is a signature with the private host key of
   the following data, in this order:

      string    session identifier
      byte      SSH_MSG_USERAUTH_REQUEST
      string    user name
      string    service name
      string    "hostbased"
      string    public key algorithm for host key
      string    public host key and certificates for client host
      string    client host name expressed as the FQDN in US-ASCII
      string    user name on the client host in ISO-10646 UTF-8 encoding
                 [RFC3629]

RFC 4252 7:
   Any public key algorithm may be offered for use in authentication.
   In particular, the list is not constrained by what was negotiated
   during key exchange.  If the server does not support some algorithm,
   it MUST simply reject the request.
-/
/-- A signature in authentication (RFC 4252 §7 "a signature by the
corresponding private key", and in RFC 4252 §9 "a valid signature on the appropriate value by
the given host key"): for the algorithms of `signingKeyAlgs` it is exactly
`SignatureVerifies`; for any other algorithm, its own spec's verification
(`Prims.otherSigVerify`). -/
def AuthSigVerifies (P : Prims) (alg key sig data : Bytes) : Prop :=
  if alg ∈ signingKeyAlgs then SignatureVerifies P alg key sig data
  else P.otherSigVerify alg key sig data = true

/- RFC text (verbatim):
RFC 8709 6:
     Here, 'signature' is the 64-octet signature produced in accordance
     with [RFC8032], Section 5.1.6.

RFC 8032 5.1.7:
     3.  Check the group equation [8][S]B = [8]R + [8][k]A'.  It's
         sufficient, but not required, to instead check [S]B = R + [k]A'.
-/
/-- A signature a client sends in authentication: one `AuthSigVerifies`
accepts whichever group equation of RFC 8032 §5.1.7 or §5.2.7 the verifier
checks (`SignatureSendOk`). -/
def AuthSigSendOk (P : Prims) (alg key sig data : Bytes) : Prop :=
  ∀ c25519 c448 : Bool,
    AuthSigVerifies { P with ed25519Cofactored := c25519, ed448Cofactored := c448 } alg key sig data

/- RFC text (verbatim):
RFC 8332 3:
   Since RSA keys are not dependent on the choice of hash function, the
   new public key algorithms reuse the "ssh-rsa" public key format as
   defined in [RFC4253]:

   The resulting signature is encoded as follows:

   The value for 'rsa_signature_blob' is encoded as a string that
   contains an octet string S (which is the output of RSASSA-PKCS1-v1_5)
   and that has the same length (in octets) as the RSA modulus.  When S
   contains leading zeros, there exist signers that will send a shorter
   encoding of S that omits them.  A verifier MAY accept shorter
   encodings of S with one or more leading zeros omitted.
-/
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

/- RFC text (verbatim):
RFC 4253 4.2:
   When the connection has been established, both sides MUST send an
   identification string.  This identification string MUST be

      SSH-protoversion-softwareversion SP comments CR LF

   Since the protocol being defined in this set of documents is version
   2.0, the 'protoversion' MUST be "2.0".  The 'comments' string is
   OPTIONAL.  If the 'comments' string is included, a 'space' character
   (denoted above as SP, ASCII 32) MUST separate the 'softwareversion'
   and 'comments' strings.  The identification MUST be terminated by a
   single Carriage Return (CR) and a single Line Feed (LF) character
   (ASCII 13 and 10, respectively).  Implementers who wish to maintain
   compatibility with older, undocumented versions of this protocol may
   want to process the identification string without expecting the
   presence of the carriage return character for reasons described in
   Section 5 of this document.  The null character MUST NOT be sent.
   The maximum length of the string is 255 characters, including the
   Carriage Return and Line Feed.

   The part of the identification string preceding the Carriage Return
   and Line Feed is used in the Diffie-Hellman key exchange (see Section
   8).

   Key exchange will begin immediately after sending this identifier.
   All packets following the identification string SHALL use the binary
   packet protocol, which is described in Section 6.
-/
/-- An identification line `SSH-protoversion-softwareversion SP comments`. -/
structure Ident where
  proto : Bytes
  software : Bytes
  comments : Option Bytes
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 4253 4.2:
   When the connection has been established, both sides MUST send an
   identification string.  This identification string MUST be

      SSH-protoversion-softwareversion SP comments CR LF

   Since the protocol being defined in this set of documents is version
   2.0, the 'protoversion' MUST be "2.0".  The 'comments' string is
   OPTIONAL.  If the 'comments' string is included, a 'space' character
   (denoted above as SP, ASCII 32) MUST separate the 'softwareversion'
   and 'comments' strings.  The identification MUST be terminated by a
   single Carriage Return (CR) and a single Line Feed (LF) character
   (ASCII 13 and 10, respectively).  Implementers who wish to maintain
   compatibility with older, undocumented versions of this protocol may
   want to process the identification string without expecting the
   presence of the carriage return character for reasons described in
   Section 5 of this document.  The null character MUST NOT be sent.
   The maximum length of the string is 255 characters, including the
   Carriage Return and Line Feed.

   The part of the identification string preceding the Carriage Return
   and Line Feed is used in the Diffie-Hellman key exchange (see Section
   8).

   Key exchange will begin immediately after sending this identifier.
   All packets following the identification string SHALL use the binary
   packet protocol, which is described in Section 6.
-/
/-- The line without CR LF (the part that goes into the exchange hash). -/
def identBody (i : Ident) : Bytes :=
  nm "SSH-" ++ i.proto ++ [45] ++ i.software ++
  (match i.comments with
   | none => []
   | some c => 32 :: c)

/- RFC text (verbatim):
RFC 4253 4.2:
   When the connection has been established, both sides MUST send an
   identification string.  This identification string MUST be

      SSH-protoversion-softwareversion SP comments CR LF

   Since the protocol being defined in this set of documents is version
   2.0, the 'protoversion' MUST be "2.0".  The 'comments' string is
   OPTIONAL.  If the 'comments' string is included, a 'space' character
   (denoted above as SP, ASCII 32) MUST separate the 'softwareversion'
   and 'comments' strings.  The identification MUST be terminated by a
   single Carriage Return (CR) and a single Line Feed (LF) character
   (ASCII 13 and 10, respectively).  Implementers who wish to maintain
   compatibility with older, undocumented versions of this protocol may
   want to process the identification string without expecting the
   presence of the carriage return character for reasons described in
   Section 5 of this document.  The null character MUST NOT be sent.
   The maximum length of the string is 255 characters, including the
   Carriage Return and Line Feed.

   The part of the identification string preceding the Carriage Return
   and Line Feed is used in the Diffie-Hellman key exchange (see Section
   8).

   Key exchange will begin immediately after sending this identifier.
   All packets following the identification string SHALL use the binary
   packet protocol, which is described in Section 6.
-/
def identLine (i : Ident) : Bytes := identBody i ++ [13, 10]

/- RFC text (verbatim):
RFC 4253 4.2:
   Both the 'protoversion' and 'softwareversion' strings MUST consist of
   printable US-ASCII characters, with the exception of whitespace
   characters and the minus sign (-).  The 'softwareversion' string is
   primarily used to trigger compatibility extensions and to indicate
   the capabilities of an implementation.  The 'comments' string SHOULD
   contain additional information that might be useful in solving user
   problems.  As such, an example of a valid identification string is
-/
/-- "Both the 'protoversion' and 'softwareversion' strings MUST consist of
printable US-ASCII characters, with the exception of whitespace characters
and the minus sign (-)." -/
def versionChar (b : UInt8) : Bool := isVisible b && b != 45

/- RFC text (verbatim):
RFC 4253 4.2:
   When the connection has been established, both sides MUST send an
   identification string.  This identification string MUST be

      SSH-protoversion-softwareversion SP comments CR LF

   Since the protocol being defined in this set of documents is version
   2.0, the 'protoversion' MUST be "2.0".  The 'comments' string is
   OPTIONAL.  If the 'comments' string is included, a 'space' character
   (denoted above as SP, ASCII 32) MUST separate the 'softwareversion'
   and 'comments' strings.  The identification MUST be terminated by a
   single Carriage Return (CR) and a single Line Feed (LF) character
   (ASCII 13 and 10, respectively).  Implementers who wish to maintain
   compatibility with older, undocumented versions of this protocol may
   want to process the identification string without expecting the
   presence of the carriage return character for reasons described in
   Section 5 of this document.  The null character MUST NOT be sent.
   The maximum length of the string is 255 characters, including the
   Carriage Return and Line Feed.

   The part of the identification string preceding the Carriage Return
   and Line Feed is used in the Diffie-Hellman key exchange (see Section
   8).

   Key exchange will begin immediately after sending this identifier.
   All packets following the identification string SHALL use the binary
   packet protocol, which is described in Section 6.
-/
/-- RFC 4253 §4.2 sender rules: protoversion "2.0"; version strings of version
characters; the null character MUST NOT be sent; at most 255 characters
including CR LF. A LF ends the line. An interior CR in comments is data;
the RFC specifies the ending CR LF but does not prohibit interior CR. -/
def Ident.SendValid (i : Ident) : Prop :=
  i.proto = nm "2.0" ∧ i.software.all versionChar ∧
  (∀ c, i.comments = some c → ¬ c.contains 0 ∧ ¬ c.contains 10) ∧
  (identLine i).length ≤ 255

/- RFC text (verbatim):
RFC 4253 4.2:
   When the connection has been established, both sides MUST send an
   identification string.  This identification string MUST be

      SSH-protoversion-softwareversion SP comments CR LF

   Since the protocol being defined in this set of documents is version
   2.0, the 'protoversion' MUST be "2.0".  The 'comments' string is
   OPTIONAL.  If the 'comments' string is included, a 'space' character
   (denoted above as SP, ASCII 32) MUST separate the 'softwareversion'
   and 'comments' strings.  The identification MUST be terminated by a
   single Carriage Return (CR) and a single Line Feed (LF) character
   (ASCII 13 and 10, respectively).  Implementers who wish to maintain
   compatibility with older, undocumented versions of this protocol may
   want to process the identification string without expecting the
   presence of the carriage return character for reasons described in
   Section 5 of this document.  The null character MUST NOT be sent.
   The maximum length of the string is 255 characters, including the
   Carriage Return and Line Feed.

   The part of the identification string preceding the Carriage Return
   and Line Feed is used in the Diffie-Hellman key exchange (see Section
   8).

   The server MAY send other lines of data before sending the version
   string.  Each line SHOULD be terminated by a Carriage Return and Line
   Feed.  Such lines MUST NOT begin with "SSH-", and SHOULD be encoded
   in ISO-10646 UTF-8 [RFC3629] (language is not specified).  Clients
   MUST be able to process such lines.  Such lines MAY be silently
   ignored, or MAY be displayed to the client user.  If they are
   displayed, control character filtering, as discussed in [SSH-ARCH],
   SHOULD be used.  The primary use of this feature is to allow TCP-
   wrappers to display an error message before disconnecting.

   Key exchange will begin immediately after sending this identifier.
   All packets following the identification string SHALL use the binary
   packet protocol, which is described in Section 6.
-/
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

/- RFC text (verbatim):
RFC 4253 4.2:
   When the connection has been established, both sides MUST send an
   identification string.  This identification string MUST be

      SSH-protoversion-softwareversion SP comments CR LF

   Since the protocol being defined in this set of documents is version
   2.0, the 'protoversion' MUST be "2.0".  The 'comments' string is
   OPTIONAL.  If the 'comments' string is included, a 'space' character
   (denoted above as SP, ASCII 32) MUST separate the 'softwareversion'
   and 'comments' strings.  The identification MUST be terminated by a
   single Carriage Return (CR) and a single Line Feed (LF) character
   (ASCII 13 and 10, respectively).  Implementers who wish to maintain
   compatibility with older, undocumented versions of this protocol may
   want to process the identification string without expecting the
   presence of the carriage return character for reasons described in
   Section 5 of this document.  The null character MUST NOT be sent.
   The maximum length of the string is 255 characters, including the
   Carriage Return and Line Feed.

   The part of the identification string preceding the Carriage Return
   and Line Feed is used in the Diffie-Hellman key exchange (see Section
   8).

   Key exchange will begin immediately after sending this identifier.
   All packets following the identification string SHALL use the binary
   packet protocol, which is described in Section 6.
-/
/-- RFC 4253 §4.2, §5: whether a receiver requires CR before LF. The RFC
allows both: the line MUST end in CR LF, and implementers "may want to
process the identification string without expecting the presence of the
carriage return character". -/
inductive IdentMode where
  | strict
  | lenient
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 4253 4.2:
   When the connection has been established, both sides MUST send an
   identification string.  This identification string MUST be

      SSH-protoversion-softwareversion SP comments CR LF

   Since the protocol being defined in this set of documents is version
   2.0, the 'protoversion' MUST be "2.0".  The 'comments' string is
   OPTIONAL.  If the 'comments' string is included, a 'space' character
   (denoted above as SP, ASCII 32) MUST separate the 'softwareversion'
   and 'comments' strings.  The identification MUST be terminated by a
   single Carriage Return (CR) and a single Line Feed (LF) character
   (ASCII 13 and 10, respectively).  Implementers who wish to maintain
   compatibility with older, undocumented versions of this protocol may
   want to process the identification string without expecting the
   presence of the carriage return character for reasons described in
   Section 5 of this document.  The null character MUST NOT be sent.
   The maximum length of the string is 255 characters, including the
   Carriage Return and Line Feed.

   The part of the identification string preceding the Carriage Return
   and Line Feed is used in the Diffie-Hellman key exchange (see Section
   8).

   Key exchange will begin immediately after sending this identifier.
   All packets following the identification string SHALL use the binary
   packet protocol, which is described in Section 6.
-/
/-- The first line: its content up to the first LF, and the rest. -/
def splitLine : Bytes → Option (Bytes × Bytes)
  | [] => none
  | b :: r =>
    if b = 10 then some ([], r)
    else match splitLine r with
      | none => none
      | some (l, rest) => some (b :: l, rest)

/- RFC text (verbatim):
RFC 4253 4.2:
   When the connection has been established, both sides MUST send an
   identification string.  This identification string MUST be

      SSH-protoversion-softwareversion SP comments CR LF

   Since the protocol being defined in this set of documents is version
   2.0, the 'protoversion' MUST be "2.0".  The 'comments' string is
   OPTIONAL.  If the 'comments' string is included, a 'space' character
   (denoted above as SP, ASCII 32) MUST separate the 'softwareversion'
   and 'comments' strings.  The identification MUST be terminated by a
   single Carriage Return (CR) and a single Line Feed (LF) character
   (ASCII 13 and 10, respectively).  Implementers who wish to maintain
   compatibility with older, undocumented versions of this protocol may
   want to process the identification string without expecting the
   presence of the carriage return character for reasons described in
   Section 5 of this document.  The null character MUST NOT be sent.
   The maximum length of the string is 255 characters, including the
   Carriage Return and Line Feed.

   The part of the identification string preceding the Carriage Return
   and Line Feed is used in the Diffie-Hellman key exchange (see Section
   8).

   Key exchange will begin immediately after sending this identifier.
   All packets following the identification string SHALL use the binary
   packet protocol, which is described in Section 6.
-/
/-- Strip the CR before LF. -/
def stripCR (mode : IdentMode) (l : Bytes) : Except IdentError Bytes :=
  match l.getLast? with
  | some 13 => .ok l.dropLast
  | _ => if mode = .lenient then .ok l else .error .missingCR

/- RFC text (verbatim):
RFC 4253 4.2:
   The server MAY send other lines of data before sending the version
   string.  Each line SHOULD be terminated by a Carriage Return and Line
   Feed.  Such lines MUST NOT begin with "SSH-", and SHOULD be encoded
   in ISO-10646 UTF-8 [RFC3629] (language is not specified).  Clients
   MUST be able to process such lines.  Such lines MAY be silently
   ignored, or MAY be displayed to the client user.  If they are
   displayed, control character filtering, as discussed in [SSH-ARCH],
   SHOULD be used.  The primary use of this feature is to allow TCP-
   wrappers to display an error message before disconnecting.
-/
def startsWithSSH (l : Bytes) : Bool := l.take 4 == nm "SSH-"

/- RFC text (verbatim):
RFC 4253 4.2:
   When the connection has been established, both sides MUST send an
   identification string.  This identification string MUST be

      SSH-protoversion-softwareversion SP comments CR LF

   Since the protocol being defined in this set of documents is version
   2.0, the 'protoversion' MUST be "2.0".  The 'comments' string is
   OPTIONAL.  If the 'comments' string is included, a 'space' character
   (denoted above as SP, ASCII 32) MUST separate the 'softwareversion'
   and 'comments' strings.  The identification MUST be terminated by a
   single Carriage Return (CR) and a single Line Feed (LF) character
   (ASCII 13 and 10, respectively).  Implementers who wish to maintain
   compatibility with older, undocumented versions of this protocol may
   want to process the identification string without expecting the
   presence of the carriage return character for reasons described in
   Section 5 of this document.  The null character MUST NOT be sent.
   The maximum length of the string is 255 characters, including the
   Carriage Return and Line Feed.

   The part of the identification string preceding the Carriage Return
   and Line Feed is used in the Diffie-Hellman key exchange (see Section
   8).

   Key exchange will begin immediately after sending this identifier.
   All packets following the identification string SHALL use the binary
   packet protocol, which is described in Section 6.
-/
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

/- RFC text (verbatim):
RFC 4253 5.1:
   Server implementations MAY support a configurable compatibility flag
   that enables compatibility with old versions.  When this flag is on,
   the server SHOULD identify its 'protoversion' as "1.99".  Clients
   using protocol 2.0 MUST be able to identify this as identical to
   "2.0".  In this mode, the server SHOULD NOT send the Carriage Return
   character (ASCII 13) after the identification string.

   In the compatibility mode, the server SHOULD NOT send any further
   data after sending its identification string until it has received an
   identification string from the client.  The server can then determine
   whether the client is using an old protocol, and can revert to the
   old protocol if required.  In the compatibility mode, the server MUST
   NOT send additional data before the identification string.
-/
/-- Protoversions a client accepts: "2.0", and "1.99" which "Clients using
protocol 2.0 MUST be able to identify ... as identical to '2.0'" (§5.1). -/
def clientAccepts : List Bytes := [nm "2.0", nm "1.99"]

/- RFC text (verbatim):
RFC 4253 4.2:
   When the connection has been established, both sides MUST send an
   identification string.  This identification string MUST be

      SSH-protoversion-softwareversion SP comments CR LF

   Since the protocol being defined in this set of documents is version
   2.0, the 'protoversion' MUST be "2.0".  The 'comments' string is
   OPTIONAL.  If the 'comments' string is included, a 'space' character
   (denoted above as SP, ASCII 32) MUST separate the 'softwareversion'
   and 'comments' strings.  The identification MUST be terminated by a
   single Carriage Return (CR) and a single Line Feed (LF) character
   (ASCII 13 and 10, respectively).  Implementers who wish to maintain
   compatibility with older, undocumented versions of this protocol may
   want to process the identification string without expecting the
   presence of the carriage return character for reasons described in
   Section 5 of this document.  The null character MUST NOT be sent.
   The maximum length of the string is 255 characters, including the
   Carriage Return and Line Feed.

   The part of the identification string preceding the Carriage Return
   and Line Feed is used in the Diffie-Hellman key exchange (see Section
   8).

   Key exchange will begin immediately after sending this identifier.
   All packets following the identification string SHALL use the binary
   packet protocol, which is described in Section 6.

RFC 4253 5.1:
   Server implementations MAY support a configurable compatibility flag
   that enables compatibility with old versions.  When this flag is on,
   the server SHOULD identify its 'protoversion' as "1.99".  Clients
   using protocol 2.0 MUST be able to identify this as identical to
   "2.0".  In this mode, the server SHOULD NOT send the Carriage Return
   character (ASCII 13) after the identification string.
-/
/-- Protoversions a server accepts (compatibility mode is out of scope). -/
def serverAccepts : List Bytes := [nm "2.0"]

/- RFC text (verbatim):
RFC 4253 4.2:
   When the connection has been established, both sides MUST send an
   identification string.  This identification string MUST be

      SSH-protoversion-softwareversion SP comments CR LF

   Since the protocol being defined in this set of documents is version
   2.0, the 'protoversion' MUST be "2.0".  The 'comments' string is
   OPTIONAL.  If the 'comments' string is included, a 'space' character
   (denoted above as SP, ASCII 32) MUST separate the 'softwareversion'
   and 'comments' strings.  The identification MUST be terminated by a
   single Carriage Return (CR) and a single Line Feed (LF) character
   (ASCII 13 and 10, respectively).  Implementers who wish to maintain
   compatibility with older, undocumented versions of this protocol may
   want to process the identification string without expecting the
   presence of the carriage return character for reasons described in
   Section 5 of this document.  The null character MUST NOT be sent.
   The maximum length of the string is 255 characters, including the
   Carriage Return and Line Feed.

   The part of the identification string preceding the Carriage Return
   and Line Feed is used in the Diffie-Hellman key exchange (see Section
   8).

   Key exchange will begin immediately after sending this identifier.
   All packets following the identification string SHALL use the binary
   packet protocol, which is described in Section 6.
-/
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

/- RFC text (verbatim):
RFC 4253 4.2:
   When the connection has been established, both sides MUST send an
   identification string.  This identification string MUST be

      SSH-protoversion-softwareversion SP comments CR LF

   Since the protocol being defined in this set of documents is version
   2.0, the 'protoversion' MUST be "2.0".  The 'comments' string is
   OPTIONAL.  If the 'comments' string is included, a 'space' character
   (denoted above as SP, ASCII 32) MUST separate the 'softwareversion'
   and 'comments' strings.  The identification MUST be terminated by a
   single Carriage Return (CR) and a single Line Feed (LF) character
   (ASCII 13 and 10, respectively).  Implementers who wish to maintain
   compatibility with older, undocumented versions of this protocol may
   want to process the identification string without expecting the
   presence of the carriage return character for reasons described in
   Section 5 of this document.  The null character MUST NOT be sent.
   The maximum length of the string is 255 characters, including the
   Carriage Return and Line Feed.

   The part of the identification string preceding the Carriage Return
   and Line Feed is used in the Diffie-Hellman key exchange (see Section
   8).

   The server MAY send other lines of data before sending the version
   string.  Each line SHOULD be terminated by a Carriage Return and Line
   Feed.  Such lines MUST NOT begin with "SSH-", and SHOULD be encoded
   in ISO-10646 UTF-8 [RFC3629] (language is not specified).  Clients
   MUST be able to process such lines.  Such lines MAY be silently
   ignored, or MAY be displayed to the client user.  If they are
   displayed, control character filtering, as discussed in [SSH-ARCH],
   SHOULD be used.  The primary use of this feature is to allow TCP-
   wrappers to display an error message before disconnecting.

   Key exchange will begin immediately after sending this identifier.
   All packets following the identification string SHALL use the binary
   packet protocol, which is described in Section 6.
-/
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

/- RFC text (verbatim):
RFC 4253 4.2:
   When the connection has been established, both sides MUST send an
   identification string.  This identification string MUST be

      SSH-protoversion-softwareversion SP comments CR LF

   Since the protocol being defined in this set of documents is version
   2.0, the 'protoversion' MUST be "2.0".  The 'comments' string is
   OPTIONAL.  If the 'comments' string is included, a 'space' character
   (denoted above as SP, ASCII 32) MUST separate the 'softwareversion'
   and 'comments' strings.  The identification MUST be terminated by a
   single Carriage Return (CR) and a single Line Feed (LF) character
   (ASCII 13 and 10, respectively).  Implementers who wish to maintain
   compatibility with older, undocumented versions of this protocol may
   want to process the identification string without expecting the
   presence of the carriage return character for reasons described in
   Section 5 of this document.  The null character MUST NOT be sent.
   The maximum length of the string is 255 characters, including the
   Carriage Return and Line Feed.

   The part of the identification string preceding the Carriage Return
   and Line Feed is used in the Diffie-Hellman key exchange (see Section
   8).

   The server MAY send other lines of data before sending the version
   string.  Each line SHOULD be terminated by a Carriage Return and Line
   Feed.  Such lines MUST NOT begin with "SSH-", and SHOULD be encoded
   in ISO-10646 UTF-8 [RFC3629] (language is not specified).  Clients
   MUST be able to process such lines.  Such lines MAY be silently
   ignored, or MAY be displayed to the client user.  If they are
   displayed, control character filtering, as discussed in [SSH-ARCH],
   SHOULD be used.  The primary use of this feature is to allow TCP-
   wrappers to display an error message before disconnecting.

   Key exchange will begin immediately after sending this identifier.
   All packets following the identification string SHALL use the binary
   packet protocol, which is described in Section 6.

RFC 4253 5.1:
   Server implementations MAY support a configurable compatibility flag
   that enables compatibility with old versions.  When this flag is on,
   the server SHOULD identify its 'protoversion' as "1.99".  Clients
   using protocol 2.0 MUST be able to identify this as identical to
   "2.0".  In this mode, the server SHOULD NOT send the Carriage Return
   character (ASCII 13) after the identification string.

   In the compatibility mode, the server SHOULD NOT send any further
   data after sending its identification string until it has received an
   identification string from the client.  The server can then determine
   whether the client is using an old protocol, and can revert to the
   old protocol if required.  In the compatibility mode, the server MUST
   NOT send additional data before the identification string.
-/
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

/- RFC text (verbatim):
RFC 4253 4.2:
   When the connection has been established, both sides MUST send an
   identification string.  This identification string MUST be

      SSH-protoversion-softwareversion SP comments CR LF

   Since the protocol being defined in this set of documents is version
   2.0, the 'protoversion' MUST be "2.0".  The 'comments' string is
   OPTIONAL.  If the 'comments' string is included, a 'space' character
   (denoted above as SP, ASCII 32) MUST separate the 'softwareversion'
   and 'comments' strings.  The identification MUST be terminated by a
   single Carriage Return (CR) and a single Line Feed (LF) character
   (ASCII 13 and 10, respectively).  Implementers who wish to maintain
   compatibility with older, undocumented versions of this protocol may
   want to process the identification string without expecting the
   presence of the carriage return character for reasons described in
   Section 5 of this document.  The null character MUST NOT be sent.
   The maximum length of the string is 255 characters, including the
   Carriage Return and Line Feed.

   The part of the identification string preceding the Carriage Return
   and Line Feed is used in the Diffie-Hellman key exchange (see Section
   8).

   The server MAY send other lines of data before sending the version
   string.  Each line SHOULD be terminated by a Carriage Return and Line
   Feed.  Such lines MUST NOT begin with "SSH-", and SHOULD be encoded
   in ISO-10646 UTF-8 [RFC3629] (language is not specified).  Clients
   MUST be able to process such lines.  Such lines MAY be silently
   ignored, or MAY be displayed to the client user.  If they are
   displayed, control character filtering, as discussed in [SSH-ARCH],
   SHOULD be used.  The primary use of this feature is to allow TCP-
   wrappers to display an error message before disconnecting.

   Key exchange will begin immediately after sending this identifier.
   All packets following the identification string SHALL use the binary
   packet protocol, which is described in Section 6.

RFC 4253 5.1:
   Server implementations MAY support a configurable compatibility flag
   that enables compatibility with old versions.  When this flag is on,
   the server SHOULD identify its 'protoversion' as "1.99".  Clients
   using protocol 2.0 MUST be able to identify this as identical to
   "2.0".  In this mode, the server SHOULD NOT send the Carriage Return
   character (ASCII 13) after the identification string.

   In the compatibility mode, the server SHOULD NOT send any further
   data after sending its identification string until it has received an
   identification string from the client.  The server can then determine
   whether the client is using an old protocol, and can revert to the
   old protocol if required.  In the compatibility mode, the server MUST
   NOT send additional data before the identification string.
-/
def recvServerIdent (mode : IdentMode) (s : Bytes) : Except IdentError (List Bytes × Ident × Bytes) :=
  recvServerIdentAux mode (s.length + 1) s

/- RFC text (verbatim):
RFC 4253 4.2:
   When the connection has been established, both sides MUST send an
   identification string.  This identification string MUST be

      SSH-protoversion-softwareversion SP comments CR LF

   Since the protocol being defined in this set of documents is version
   2.0, the 'protoversion' MUST be "2.0".  The 'comments' string is
   OPTIONAL.  If the 'comments' string is included, a 'space' character
   (denoted above as SP, ASCII 32) MUST separate the 'softwareversion'
   and 'comments' strings.  The identification MUST be terminated by a
   single Carriage Return (CR) and a single Line Feed (LF) character
   (ASCII 13 and 10, respectively).  Implementers who wish to maintain
   compatibility with older, undocumented versions of this protocol may
   want to process the identification string without expecting the
   presence of the carriage return character for reasons described in
   Section 5 of this document.  The null character MUST NOT be sent.
   The maximum length of the string is 255 characters, including the
   Carriage Return and Line Feed.

   The part of the identification string preceding the Carriage Return
   and Line Feed is used in the Diffie-Hellman key exchange (see Section
   8).

   The server MAY send other lines of data before sending the version
   string.  Each line SHOULD be terminated by a Carriage Return and Line
   Feed.  Such lines MUST NOT begin with "SSH-", and SHOULD be encoded
   in ISO-10646 UTF-8 [RFC3629] (language is not specified).  Clients
   MUST be able to process such lines.  Such lines MAY be silently
   ignored, or MAY be displayed to the client user.  If they are
   displayed, control character filtering, as discussed in [SSH-ARCH],
   SHOULD be used.  The primary use of this feature is to allow TCP-
   wrappers to display an error message before disconnecting.

   Key exchange will begin immediately after sending this identifier.
   All packets following the identification string SHALL use the binary
   packet protocol, which is described in Section 6.

RFC 4253 5.1:
   Server implementations MAY support a configurable compatibility flag
   that enables compatibility with old versions.  When this flag is on,
   the server SHOULD identify its 'protoversion' as "1.99".  Clients
   using protocol 2.0 MUST be able to identify this as identical to
   "2.0".  In this mode, the server SHOULD NOT send the Carriage Return
   character (ASCII 13) after the identification string.

   In the compatibility mode, the server SHOULD NOT send any further
   data after sending its identification string until it has received an
   identification string from the client.  The server can then determine
   whether the client is using an old protocol, and can revert to the
   old protocol if required.  In the compatibility mode, the server MUST
   NOT send additional data before the identification string.
-/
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

/- RFC text (verbatim):
RFC 4253 4.2:
   When the connection has been established, both sides MUST send an
   identification string.  This identification string MUST be

      SSH-protoversion-softwareversion SP comments CR LF

   Since the protocol being defined in this set of documents is version
   2.0, the 'protoversion' MUST be "2.0".  The 'comments' string is
   OPTIONAL.  If the 'comments' string is included, a 'space' character
   (denoted above as SP, ASCII 32) MUST separate the 'softwareversion'
   and 'comments' strings.  The identification MUST be terminated by a
   single Carriage Return (CR) and a single Line Feed (LF) character
   (ASCII 13 and 10, respectively).  Implementers who wish to maintain
   compatibility with older, undocumented versions of this protocol may
   want to process the identification string without expecting the
   presence of the carriage return character for reasons described in
   Section 5 of this document.  The null character MUST NOT be sent.
   The maximum length of the string is 255 characters, including the
   Carriage Return and Line Feed.

   The part of the identification string preceding the Carriage Return
   and Line Feed is used in the Diffie-Hellman key exchange (see Section
   8).

   Key exchange will begin immediately after sending this identifier.
   All packets following the identification string SHALL use the binary
   packet protocol, which is described in Section 6.
-/
def ClientGreetingSendValid (i : Ident) (wire : Bytes) : Prop :=
  i.SendValid ∧ wire = identLine i

/- RFC text (verbatim):
RFC 4253 4.2:
   When the connection has been established, both sides MUST send an
   identification string.  This identification string MUST be

      SSH-protoversion-softwareversion SP comments CR LF

   Since the protocol being defined in this set of documents is version
   2.0, the 'protoversion' MUST be "2.0".  The 'comments' string is
   OPTIONAL.  If the 'comments' string is included, a 'space' character
   (denoted above as SP, ASCII 32) MUST separate the 'softwareversion'
   and 'comments' strings.  The identification MUST be terminated by a
   single Carriage Return (CR) and a single Line Feed (LF) character
   (ASCII 13 and 10, respectively).  Implementers who wish to maintain
   compatibility with older, undocumented versions of this protocol may
   want to process the identification string without expecting the
   presence of the carriage return character for reasons described in
   Section 5 of this document.  The null character MUST NOT be sent.
   The maximum length of the string is 255 characters, including the
   Carriage Return and Line Feed.

   The part of the identification string preceding the Carriage Return
   and Line Feed is used in the Diffie-Hellman key exchange (see Section
   8).

   The server MAY send other lines of data before sending the version
   string.  Each line SHOULD be terminated by a Carriage Return and Line
   Feed.  Such lines MUST NOT begin with "SSH-", and SHOULD be encoded
   in ISO-10646 UTF-8 [RFC3629] (language is not specified).  Clients
   MUST be able to process such lines.  Such lines MAY be silently
   ignored, or MAY be displayed to the client user.  If they are
   displayed, control character filtering, as discussed in [SSH-ARCH],
   SHOULD be used.  The primary use of this feature is to allow TCP-
   wrappers to display an error message before disconnecting.

   Key exchange will begin immediately after sending this identifier.
   All packets following the identification string SHALL use the binary
   packet protocol, which is described in Section 6.

RFC 4253 5.1:
   Server implementations MAY support a configurable compatibility flag
   that enables compatibility with old versions.  When this flag is on,
   the server SHOULD identify its 'protoversion' as "1.99".  Clients
   using protocol 2.0 MUST be able to identify this as identical to
   "2.0".  In this mode, the server SHOULD NOT send the Carriage Return
   character (ASCII 13) after the identification string.

   In the compatibility mode, the server SHOULD NOT send any further
   data after sending its identification string until it has received an
   identification string from the client.  The server can then determine
   whether the client is using an old protocol, and can revert to the
   old protocol if required.  In the compatibility mode, the server MUST
   NOT send additional data before the identification string.
-/
/-- The bytes a party sends before its first binary packet: its greeting
for its role, with identification `i`. -/
def GreetingSendValid (side : Side) (i : Ident) (greeting : Bytes) : Prop :=
  match side with
  | .server => ∃ pre, ServerGreetingSendValid pre i greeting
  | .client => ClientGreetingSendValid i greeting

/- RFC text (verbatim):
RFC 4253 4.2:
   When the connection has been established, both sides MUST send an
   identification string.  This identification string MUST be

      SSH-protoversion-softwareversion SP comments CR LF

   Since the protocol being defined in this set of documents is version
   2.0, the 'protoversion' MUST be "2.0".  The 'comments' string is
   OPTIONAL.  If the 'comments' string is included, a 'space' character
   (denoted above as SP, ASCII 32) MUST separate the 'softwareversion'
   and 'comments' strings.  The identification MUST be terminated by a
   single Carriage Return (CR) and a single Line Feed (LF) character
   (ASCII 13 and 10, respectively).  Implementers who wish to maintain
   compatibility with older, undocumented versions of this protocol may
   want to process the identification string without expecting the
   presence of the carriage return character for reasons described in
   Section 5 of this document.  The null character MUST NOT be sent.
   The maximum length of the string is 255 characters, including the
   Carriage Return and Line Feed.

   The part of the identification string preceding the Carriage Return
   and Line Feed is used in the Diffie-Hellman key exchange (see Section
   8).

   The server MAY send other lines of data before sending the version
   string.  Each line SHOULD be terminated by a Carriage Return and Line
   Feed.  Such lines MUST NOT begin with "SSH-", and SHOULD be encoded
   in ISO-10646 UTF-8 [RFC3629] (language is not specified).  Clients
   MUST be able to process such lines.  Such lines MAY be silently
   ignored, or MAY be displayed to the client user.  If they are
   displayed, control character filtering, as discussed in [SSH-ARCH],
   SHOULD be used.  The primary use of this feature is to allow TCP-
   wrappers to display an error message before disconnecting.

   Key exchange will begin immediately after sending this identifier.
   All packets following the identification string SHALL use the binary
   packet protocol, which is described in Section 6.

RFC 4253 5.1:
   Server implementations MAY support a configurable compatibility flag
   that enables compatibility with old versions.  When this flag is on,
   the server SHOULD identify its 'protoversion' as "1.99".  Clients
   using protocol 2.0 MUST be able to identify this as identical to
   "2.0".  In this mode, the server SHOULD NOT send the Carriage Return
   character (ASCII 13) after the identification string.

   In the compatibility mode, the server SHOULD NOT send any further
   data after sending its identification string until it has received an
   identification string from the client.  The server can then determine
   whether the client is using an old protocol, and can revert to the
   old protocol if required.  In the compatibility mode, the server MUST
   NOT send additional data before the identification string.
-/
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

/- RFC text (verbatim):
RFC 4253 4.2:
   Both the 'protoversion' and 'softwareversion' strings MUST consist of
   printable US-ASCII characters, with the exception of whitespace
   characters and the minus sign (-).  The 'softwareversion' string is
   primarily used to trigger compatibility extensions and to indicate
   the capabilities of an implementation.  The 'comments' string SHOULD
   contain additional information that might be useful in solving user
   problems.  As such, an example of a valid identification string is

      SSH-2.0-billsSSH_3.6.3q3<CR><LF>

   This identification string does not contain the optional 'comments'
   string and is thus terminated by a CR and LF immediately after the
   'softwareversion' string.
-/
/-- RFC 4253 §4.2 example, checked. -/
example :
    (match recvClientIdent .strict
      [83, 83, 72, 45, 50, 46, 48, 45, 98, 105, 108, 108, 115, 83, 83, 72, 95, 51, 46, 54,
       46, 51, 113, 51, 13, 10] with
     | .ok (i, rest) =>
       decide (i = ⟨[50, 46, 48], [98, 105, 108, 108, 115, 83, 83, 72, 95, 51, 46, 54, 46,
         51, 113, 51], none⟩ ∧ rest = [])
     | .error _ => false) = true := by decide

/- RFC text (verbatim):
RFC 4253 4.2:
   When the connection has been established, both sides MUST send an
   identification string.  This identification string MUST be

      SSH-protoversion-softwareversion SP comments CR LF

   Since the protocol being defined in this set of documents is version
   2.0, the 'protoversion' MUST be "2.0".  The 'comments' string is
   OPTIONAL.  If the 'comments' string is included, a 'space' character
   (denoted above as SP, ASCII 32) MUST separate the 'softwareversion'
   and 'comments' strings.  The identification MUST be terminated by a
   single Carriage Return (CR) and a single Line Feed (LF) character
   (ASCII 13 and 10, respectively).  Implementers who wish to maintain
   compatibility with older, undocumented versions of this protocol may
   want to process the identification string without expecting the
   presence of the carriage return character for reasons described in
   Section 5 of this document.  The null character MUST NOT be sent.
   The maximum length of the string is 255 characters, including the
   Carriage Return and Line Feed.

   The part of the identification string preceding the Carriage Return
   and Line Feed is used in the Diffie-Hellman key exchange (see Section
   8).

   Key exchange will begin immediately after sending this identifier.
   All packets following the identification string SHALL use the binary
   packet protocol, which is described in Section 6.
-/
/-- A bare LF ends the line only for a lenient receiver. -/
example : (match recvClientIdent .strict (nm "SSH-2.0-x\n") with
    | .error .missingCR => true | _ => false) = true := by decide
/- RFC text (verbatim):
RFC 4253 4.2:
   When the connection has been established, both sides MUST send an
   identification string.  This identification string MUST be

      SSH-protoversion-softwareversion SP comments CR LF

   Since the protocol being defined in this set of documents is version
   2.0, the 'protoversion' MUST be "2.0".  The 'comments' string is
   OPTIONAL.  If the 'comments' string is included, a 'space' character
   (denoted above as SP, ASCII 32) MUST separate the 'softwareversion'
   and 'comments' strings.  The identification MUST be terminated by a
   single Carriage Return (CR) and a single Line Feed (LF) character
   (ASCII 13 and 10, respectively).  Implementers who wish to maintain
   compatibility with older, undocumented versions of this protocol may
   want to process the identification string without expecting the
   presence of the carriage return character for reasons described in
   Section 5 of this document.  The null character MUST NOT be sent.
   The maximum length of the string is 255 characters, including the
   Carriage Return and Line Feed.

   The part of the identification string preceding the Carriage Return
   and Line Feed is used in the Diffie-Hellman key exchange (see Section
   8).

   Key exchange will begin immediately after sending this identifier.
   All packets following the identification string SHALL use the binary
   packet protocol, which is described in Section 6.
-/
example : (match recvClientIdent .lenient (nm "SSH-2.0-x\n") with
    | .ok (i, _) => decide (i = ⟨nm "2.0", nm "x", none⟩) | _ => false) = true := by decide
/- RFC text (verbatim):
RFC 4253 4.2:
   When the connection has been established, both sides MUST send an
   identification string.  This identification string MUST be

      SSH-protoversion-softwareversion SP comments CR LF

   Since the protocol being defined in this set of documents is version
   2.0, the 'protoversion' MUST be "2.0".  The 'comments' string is
   OPTIONAL.  If the 'comments' string is included, a 'space' character
   (denoted above as SP, ASCII 32) MUST separate the 'softwareversion'
   and 'comments' strings.  The identification MUST be terminated by a
   single Carriage Return (CR) and a single Line Feed (LF) character
   (ASCII 13 and 10, respectively).  Implementers who wish to maintain
   compatibility with older, undocumented versions of this protocol may
   want to process the identification string without expecting the
   presence of the carriage return character for reasons described in
   Section 5 of this document.  The null character MUST NOT be sent.
   The maximum length of the string is 255 characters, including the
   Carriage Return and Line Feed.

   The part of the identification string preceding the Carriage Return
   and Line Feed is used in the Diffie-Hellman key exchange (see Section
   8).

   Key exchange will begin immediately after sending this identifier.
   All packets following the identification string SHALL use the binary
   packet protocol, which is described in Section 6.
-/
example : (match recvClientIdent .strict (nm "SSH-1.5-x\r\n") with
    | .error (.versionNotSupported _) => true | _ => false) = true := by decide
/- RFC text (verbatim):
RFC 4253 4.2:
   The server MAY send other lines of data before sending the version
   string.  Each line SHOULD be terminated by a Carriage Return and Line
   Feed.  Such lines MUST NOT begin with "SSH-", and SHOULD be encoded
   in ISO-10646 UTF-8 [RFC3629] (language is not specified).  Clients
   MUST be able to process such lines.  Such lines MAY be silently
   ignored, or MAY be displayed to the client user.  If they are
   displayed, control character filtering, as discussed in [SSH-ARCH],
   SHOULD be used.  The primary use of this feature is to allow TCP-
   wrappers to display an error message before disconnecting.

RFC 4253 5.1:
   Server implementations MAY support a configurable compatibility flag
   that enables compatibility with old versions.  When this flag is on,
   the server SHOULD identify its 'protoversion' as "1.99".  Clients
   using protocol 2.0 MUST be able to identify this as identical to
   "2.0".  In this mode, the server SHOULD NOT send the Carriage Return
   character (ASCII 13) after the identification string.

   In the compatibility mode, the server SHOULD NOT send any further
   data after sending its identification string until it has received an
   identification string from the client.  The server can then determine
   whether the client is using an old protocol, and can revert to the
   old protocol if required.  In the compatibility mode, the server MUST
   NOT send additional data before the identification string.
-/
/-- A client skips the server's other lines and accepts "1.99" (§5.1). -/
example : (match recvServerIdent .strict (nm "hi\r\nSSH-1.99-x\r\n") with
    | .ok (ls, i, rest) => decide (ls = [nm "hi"] ∧ i = ⟨nm "1.99", nm "x", none⟩ ∧ rest = [])
    | _ => false) = true := by decide
-- 255 bytes without LF are already too long.
/- RFC text (verbatim):
RFC 4253 4.2:
   Since the protocol being defined in this set of documents is version
   2.0, the 'protoversion' MUST be "2.0".  The 'comments' string is
   OPTIONAL.  If the 'comments' string is included, a 'space' character
   (denoted above as SP, ASCII 32) MUST separate the 'softwareversion'
   and 'comments' strings.  The identification MUST be terminated by a
   single Carriage Return (CR) and a single Line Feed (LF) character
   (ASCII 13 and 10, respectively).  Implementers who wish to maintain
   compatibility with older, undocumented versions of this protocol may
   want to process the identification string without expecting the
   presence of the carriage return character for reasons described in
   Section 5 of this document.  The null character MUST NOT be sent.
   The maximum length of the string is 255 characters, including the
   Carriage Return and Line Feed.
-/
set_option maxRecDepth 20000 in
example : (match recvClientIdent .lenient (nm "SSH-2.0-" ++ List.replicate 247 120) with
    | .error .tooLong => true | _ => false) = true := by decide

/-! ## RFC 4253 §6 binary packet protocol -/

/- RFC text (verbatim):
RFC 4253 6:
   Each packet is in the following format:

      uint32    packet_length
      byte      padding_length
      byte[n1]  payload; n1 = packet_length - padding_length - 1
      byte[n2]  random padding; n2 = padding_length
      byte[m]   mac (Message Authentication Code - MAC); m = mac_length
      packet_length
         The length of the packet in bytes, not including 'mac' or the
         'packet_length' field itself.

      padding_length
         Length of 'random padding' (bytes).

      payload
         The useful contents of the packet.  If compression has been
         negotiated, this field is compressed.  Initially, compression
         MUST be "none".

      random padding
         Arbitrary-length padding, such that the total length of
         (packet_length || padding_length || payload || random padding)
         is a multiple of the cipher block size or 8, whichever is
         larger.  There MUST be at least four bytes of padding.  The
         padding SHOULD consist of random bytes.  The maximum amount of
         padding is 255 bytes.

      mac
         Message Authentication Code.  If message authentication has
         been negotiated, this field contains the MAC bytes.  Initially,
         the MAC algorithm MUST be "none".

   Note that the length of the concatenation of 'packet_length',
   'padding_length', 'payload', and 'random padding' MUST be a multiple
   of the cipher block size or 8, whichever is larger.  This constraint
   MUST be enforced, even when using stream ciphers.  Note that the
   'packet_length' field is also encrypted, and processing it requires
   special care when sending or receiving packets.  Also note that the
   insertion of variable amounts of 'random padding' may help thwart
   traffic analysis.

   The minimum size of a packet is 16 (or the cipher block size,
   whichever is larger) bytes (plus 'mac').  Implementations SHOULD
   decrypt the length after receiving the first 8 (or cipher block size,
   whichever is larger) bytes of a packet.

RFC 4253 6.4:
   Data integrity is protected by including with each packet a MAC that
   is computed from a shared secret, packet sequence number, and the
   contents of the packet.

   The message authentication algorithm and key are negotiated during
   key exchange.  Initially, no MAC will be in effect, and its length
   MUST be zero.  After key exchange, the 'mac' for the selected MAC
   algorithm will be computed before encryption from the concatenation
   of packet data:

   The MAC algorithms for each direction MUST run independently, and
   implementations MUST allow choosing the algorithm independently for
   both directions.  In practice however, it is RECOMMENDED that the
   same algorithm be used in both directions.

   The value of 'mac' resulting from the MAC algorithm MUST be
   transmitted without encryption as the last part of the packet.  The
   number of 'mac' bytes depends on the algorithm chosen.

   The following MAC algorithms are currently defined:

      hmac-sha1    REQUIRED        HMAC-SHA1 (digest length = key
                                   length = 20)
      hmac-sha1-96 RECOMMENDED     first 96 bits of HMAC-SHA1 (digest
                                   length = 12, key length = 20)
      hmac-md5     OPTIONAL        HMAC-MD5 (digest length = key
                                   length = 16)
      hmac-md5-96  OPTIONAL        first 96 bits of HMAC-MD5 (digest
                                   length = 12, key length = 16)
      none         OPTIONAL        no MAC; NOT RECOMMENDED

   The "hmac-*" algorithms are described in [RFC2104].  The "*-n" MACs
   use only the first n bits of the resulting value.

   SHA-1 is described in [FIPS-180-2] and MD5 is described in [RFC1321].
-/
/-- The packet framing in one direction under the current algorithms.
`blockSize` is the cipher block size (§6: "a multiple of the cipher block size
or 8, whichever is larger"); `mac seq unencrypted` is the MAC bytes for the
negotiated MAC algorithm, of length `macLen`. Before the first NEWKEYS: no
encryption, MAC "none" with length zero (§6.4). -/
structure Framing where
  blockSize : Nat
  macLen : Nat
  mac : Nat → Bytes → Bytes

/- RFC text (verbatim):
RFC 4253 6:
   Note that the length of the concatenation of 'packet_length',
   'padding_length', 'payload', and 'random padding' MUST be a multiple
   of the cipher block size or 8, whichever is larger.  This constraint
   MUST be enforced, even when using stream ciphers.  Note that the
   'packet_length' field is also encrypted, and processing it requires
   special care when sending or receiving packets.  Also note that the
   insertion of variable amounts of 'random padding' may help thwart
   traffic analysis.
-/
def Framing.align (f : Framing) : Nat := max f.blockSize 8

/- RFC text (verbatim):
RFC 4253 6.3:
   An encryption algorithm and a key will be negotiated during the key
   exchange.  When encryption is in effect, the packet length, padding
   length, payload, and padding fields of each packet MUST be encrypted
   with the given algorithm.

RFC 4253 6:
      mac
         Message Authentication Code.  If message authentication has
         been negotiated, this field contains the MAC bytes.  Initially,
         the MAC algorithm MUST be "none".
-/
/-- The initial framing: cipher "none", MAC "none" (§6, §6.4). -/
def Framing.initial : Framing := ⟨8, 0, fun _ _ => []⟩

/- RFC text (verbatim):
RFC 4253 6:
   Each packet is in the following format:

      uint32    packet_length
      byte      padding_length
      byte[n1]  payload; n1 = packet_length - padding_length - 1
      byte[n2]  random padding; n2 = padding_length
      byte[m]   mac (Message Authentication Code - MAC); m = mac_length
      packet_length
         The length of the packet in bytes, not including 'mac' or the
         'packet_length' field itself.

      padding_length
         Length of 'random padding' (bytes).

      payload
         The useful contents of the packet.  If compression has been
         negotiated, this field is compressed.  Initially, compression
         MUST be "none".

      random padding
         Arbitrary-length padding, such that the total length of
         (packet_length || padding_length || payload || random padding)
         is a multiple of the cipher block size or 8, whichever is
         larger.  There MUST be at least four bytes of padding.  The
         padding SHOULD consist of random bytes.  The maximum amount of
         padding is 255 bytes.

      mac
         Message Authentication Code.  If message authentication has
         been negotiated, this field contains the MAC bytes.  Initially,
         the MAC algorithm MUST be "none".

   Note that the length of the concatenation of 'packet_length',
   'padding_length', 'payload', and 'random padding' MUST be a multiple
   of the cipher block size or 8, whichever is larger.  This constraint
   MUST be enforced, even when using stream ciphers.  Note that the
   'packet_length' field is also encrypted, and processing it requires
   special care when sending or receiving packets.  Also note that the
   insertion of variable amounts of 'random padding' may help thwart
   traffic analysis.

   The minimum size of a packet is 16 (or the cipher block size,
   whichever is larger) bytes (plus 'mac').  Implementations SHOULD
   decrypt the length after receiving the first 8 (or cipher block size,
   whichever is larger) bytes of a packet.
-/
/-- The unencrypted packet: packet_length, padding_length, payload, padding.
"packet_length: The length of the packet in bytes, not including 'mac' or the
'packet_length' field itself." -/
def unencryptedPacket (payload padding : Bytes) : Bytes :=
  beNat 4 (1 + payload.length + padding.length) ++ [UInt8.ofNat padding.length] ++ payload ++ padding

/- RFC text (verbatim):
RFC 4253 6.4:
      mac = MAC(key, sequence_number || unencrypted_packet)

   where unencrypted_packet is the entire packet without 'mac' (the
   length fields, 'payload' and 'random padding'), and sequence_number
   is an implicit packet sequence number represented as uint32.  The
   sequence_number is initialized to zero for the first packet, and is
   incremented after every packet (regardless of whether encryption or
   MAC is in use).  It is never reset, even if keys/algorithms are
   renegotiated later.  It wraps around to zero after every 2^32
   packets.  The packet sequence_number itself is not included in the
   packet sent over the wire.
-/
/-- §6.4: "The sequence_number is initialized to zero for the first packet,
and is incremented after every packet ... It is never reset ... It wraps
around to zero after every 2^32 packets." The i-th packet (from 0) of a
direction has sequence number i mod 2^32. -/
def seqNo (i : Nat) : Nat := i % 2 ^ 32

/- RFC text (verbatim):
RFC 4253 6.4:
      mac = MAC(key, sequence_number || unencrypted_packet)

   where unencrypted_packet is the entire packet without 'mac' (the
   length fields, 'payload' and 'random padding'), and sequence_number
   is an implicit packet sequence number represented as uint32.  The
   sequence_number is initialized to zero for the first packet, and is
   incremented after every packet (regardless of whether encryption or
   MAC is in use).  It is never reset, even if keys/algorithms are
   renegotiated later.  It wraps around to zero after every 2^32
   packets.  The packet sequence_number itself is not included in the
   packet sent over the wire.
-/
/-- §6.4: "mac = MAC(key, sequence_number || unencrypted_packet)", with the
sequence number as uint32. `Framing.mac` receives the number and the packet;
this is the MAC input, for MAC algorithms parametrised over the bytes. -/
def macInput (seq : Nat) (unenc : Bytes) : Bytes := beNat 4 seq ++ unenc

/- RFC text (verbatim):
RFC 4253 6:
   Each packet is in the following format:

      uint32    packet_length
      byte      padding_length
      byte[n1]  payload; n1 = packet_length - padding_length - 1
      byte[n2]  random padding; n2 = padding_length
      byte[m]   mac (Message Authentication Code - MAC); m = mac_length
      packet_length
         The length of the packet in bytes, not including 'mac' or the
         'packet_length' field itself.

      padding_length
         Length of 'random padding' (bytes).

      payload
         The useful contents of the packet.  If compression has been
         negotiated, this field is compressed.  Initially, compression
         MUST be "none".

      random padding
         Arbitrary-length padding, such that the total length of
         (packet_length || padding_length || payload || random padding)
         is a multiple of the cipher block size or 8, whichever is
         larger.  There MUST be at least four bytes of padding.  The
         padding SHOULD consist of random bytes.  The maximum amount of
         padding is 255 bytes.

      mac
         Message Authentication Code.  If message authentication has
         been negotiated, this field contains the MAC bytes.  Initially,
         the MAC algorithm MUST be "none".

   Note that the length of the concatenation of 'packet_length',
   'padding_length', 'payload', and 'random padding' MUST be a multiple
   of the cipher block size or 8, whichever is larger.  This constraint
   MUST be enforced, even when using stream ciphers.  Note that the
   'packet_length' field is also encrypted, and processing it requires
   special care when sending or receiving packets.  Also note that the
   insertion of variable amounts of 'random padding' may help thwart
   traffic analysis.

   The minimum size of a packet is 16 (or the cipher block size,
   whichever is larger) bytes (plus 'mac').  Implementations SHOULD
   decrypt the length after receiving the first 8 (or cipher block size,
   whichever is larger) bytes of a packet.

RFC 4253 6.4:
      mac = MAC(key, sequence_number || unencrypted_packet)

   where unencrypted_packet is the entire packet without 'mac' (the
   length fields, 'payload' and 'random padding'), and sequence_number
   is an implicit packet sequence number represented as uint32.  The
   sequence_number is initialized to zero for the first packet, and is
   incremented after every packet (regardless of whether encryption or
   MAC is in use).  It is never reset, even if keys/algorithms are
   renegotiated later.  It wraps around to zero after every 2^32
   packets.  The packet sequence_number itself is not included in the
   packet sent over the wire.

RFC 4253 6.1:
   All implementations MUST be able to process packets with an
   uncompressed payload length of 32768 bytes or less and a total packet
   size of 35000 bytes or less (including 'packet_length',
   'padding_length', 'payload', 'random padding', and 'mac').  The
   maximum of 35000 bytes is an arbitrarily chosen value that is larger
   than the uncompressed length noted above.  Implementations SHOULD
   support longer packets, where they might be needed.  For example, if
   an implementation wants to send a very large number of certificates,
   the larger packets MAY be sent if the identification string indicates
   that the other party is able to process them.  However,
   implementations SHOULD check that the packet length is reasonable in
   order for the implementation to avoid denial of service and/or buffer
   overflow attacks.
-/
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

/- RFC text (verbatim):
RFC 4253 6:
   Each packet is in the following format:

      uint32    packet_length
      byte      padding_length
      byte[n1]  payload; n1 = packet_length - padding_length - 1
      byte[n2]  random padding; n2 = padding_length
      byte[m]   mac (Message Authentication Code - MAC); m = mac_length
      packet_length
         The length of the packet in bytes, not including 'mac' or the
         'packet_length' field itself.

      padding_length
         Length of 'random padding' (bytes).

      payload
         The useful contents of the packet.  If compression has been
         negotiated, this field is compressed.  Initially, compression
         MUST be "none".

      random padding
         Arbitrary-length padding, such that the total length of
         (packet_length || padding_length || payload || random padding)
         is a multiple of the cipher block size or 8, whichever is
         larger.  There MUST be at least four bytes of padding.  The
         padding SHOULD consist of random bytes.  The maximum amount of
         padding is 255 bytes.

      mac
         Message Authentication Code.  If message authentication has
         been negotiated, this field contains the MAC bytes.  Initially,
         the MAC algorithm MUST be "none".

   Note that the length of the concatenation of 'packet_length',
   'padding_length', 'payload', and 'random padding' MUST be a multiple
   of the cipher block size or 8, whichever is larger.  This constraint
   MUST be enforced, even when using stream ciphers.  Note that the
   'packet_length' field is also encrypted, and processing it requires
   special care when sending or receiving packets.  Also note that the
   insertion of variable amounts of 'random padding' may help thwart
   traffic analysis.

   The minimum size of a packet is 16 (or the cipher block size,
   whichever is larger) bytes (plus 'mac').  Implementations SHOULD
   decrypt the length after receiving the first 8 (or cipher block size,
   whichever is larger) bytes of a packet.

RFC 4253 6.4:
      mac = MAC(key, sequence_number || unencrypted_packet)

   where unencrypted_packet is the entire packet without 'mac' (the
   length fields, 'payload' and 'random padding'), and sequence_number
   is an implicit packet sequence number represented as uint32.  The
   sequence_number is initialized to zero for the first packet, and is
   incremented after every packet (regardless of whether encryption or
   MAC is in use).  It is never reset, even if keys/algorithms are
   renegotiated later.  It wraps around to zero after every 2^32
   packets.  The packet sequence_number itself is not included in the
   packet sent over the wire.

RFC 4253 6.1:
   All implementations MUST be able to process packets with an
   uncompressed payload length of 32768 bytes or less and a total packet
   size of 35000 bytes or less (including 'packet_length',
   'padding_length', 'payload', 'random padding', and 'mac').  The
   maximum of 35000 bytes is an arbitrarily chosen value that is larger
   than the uncompressed length noted above.  Implementations SHOULD
   support longer packets, where they might be needed.  For example, if
   an implementation wants to send a very large number of certificates,
   the larger packets MAY be sent if the identification string indicates
   that the other party is able to process them.  However,
   implementations SHOULD check that the packet length is reasonable in
   order for the implementation to avoid denial of service and/or buffer
   overflow attacks.
-/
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

/- RFC text (verbatim):
RFC 4253 6.3:
   An encryption algorithm and a key will be negotiated during the key
   exchange.  When encryption is in effect, the packet length, padding
   length, payload, and padding fields of each packet MUST be encrypted
   with the given algorithm.

   The ciphers in each direction MUST run independently of each other.
   Implementations MUST allow the algorithm for each direction to be
   independently selected, if multiple algorithms are allowed by local
   policy.  In practice however, it is RECOMMENDED that the same
   algorithm be used in both directions.
-/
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

/- RFC text (verbatim):
RFC 4253 6.3:
   The "none" algorithm specifies that no encryption is to be done.
   Note that this method provides no confidentiality protection, and it
   is NOT RECOMMENDED.  Some functionality (e.g., password
   authentication) may be disabled for security reasons if this cipher
   is chosen.
-/
/-- The cipher "none". -/
def Cipher.none : Cipher := ⟨id, id⟩

/- RFC text (verbatim):
RFC 4253 6.3:
   An encryption algorithm and a key will be negotiated during the key
   exchange.  When encryption is in effect, the packet length, padding
   length, payload, and padding fields of each packet MUST be encrypted
   with the given algorithm.

   The ciphers in each direction MUST run independently of each other.
   Implementations MUST allow the algorithm for each direction to be
   independently selected, if multiple algorithms are allowed by local
   policy.  In practice however, it is RECOMMENDED that the same
   algorithm be used in both directions.

RFC 4253 6.4:
   The value of 'mac' resulting from the MAC algorithm MUST be
   transmitted without encryption as the last part of the packet.  The
   number of 'mac' bytes depends on the algorithm chosen.
-/
/-- Interleave the encrypted stream, cut at the packet lengths, with the MACs. -/
def interleave : List Nat → List Bytes → Bytes → Bytes
  | n :: ns, m :: ms, c => c.take n ++ m ++ interleave ns ms (c.drop n)
  | _, _, _ => []

/- RFC text (verbatim):
RFC 4253 6.3:
   An encryption algorithm and a key will be negotiated during the key
   exchange.  When encryption is in effect, the packet length, padding
   length, payload, and padding fields of each packet MUST be encrypted
   with the given algorithm.

   The ciphers in each direction MUST run independently of each other.
   Implementations MUST allow the algorithm for each direction to be
   independently selected, if multiple algorithms are allowed by local
   policy.  In practice however, it is RECOMMENDED that the same
   algorithm be used in both directions.

RFC 4253 6.4:
   The value of 'mac' resulting from the MAC algorithm MUST be
   transmitted without encryption as the last part of the packet.  The
   number of 'mac' bytes depends on the algorithm chosen.
-/
/-- The wire bytes of a direction's packets (unencrypted packets `pkts` with
their MACs `macs`) under one cipher. -/
def wireOf (c : Cipher) (pkts macs : List Bytes) : Bytes :=
  interleave (pkts.map List.length) macs (c.encrypt pkts.flatten)

/-! ## RFC 4253 §8 Diffie-Hellman -/

/- RFC text (verbatim):
RFC 4253 8.1:
   The "diffie-hellman-group1-sha1" method specifies the Diffie-Hellman
   key exchange with SHA-1 as HASH, and Oakley Group 2 [RFC2409] (1024-
   bit MODP Group).  This method MUST be supported for interoperability
   as all of the known implementations currently support it.  Note that
   this method is named using the phrase "group1", even though it
   specifies the use of Oakley Group 2.

RFC 2409 6.2:
   IKE implementations SHOULD support a MODP group with the following
   prime and generator. This group is assigned id 2 (two).

   The prime is 2^1024 - 2^960 - 1 + 2^64 * { [2^894 pi] + 129093 }.
   Its hexadecimal value is

         FFFFFFFF FFFFFFFF C90FDAA2 2168C234 C4C6628B 80DC1CD1
         29024E08 8A67CC74 020BBEA6 3B139B22 514A0879 8E3404DD
         EF9519B3 CD3A431B 302B0A6D F25F1437 4FE1356D 6D51C245
         E485B576 625E7EC6 F44C42E9 A637ED6B 0BFF5CB6 F406B7ED
         EE386BFB 5A899FA5 AE9F2411 7C4B1FE6 49286651 ECE65381
         FFFFFFFF FFFFFFFF

   The generator is 2 (decimal)
-/
/-- Oakley Group 2 (RFC 2409 §6.2), used by "diffie-hellman-group1-sha1". -/
def oakleyGroup2Prime : Nat :=
  0xFFFFFFFFFFFFFFFFC90FDAA22168C234C4C6628B80DC1CD129024E088A67CC74020BBEA63B139B22514A08798E3404DDEF9519B3CD3A431B302B0A6DF25F14374FE1356D6D51C245E485B576625E7EC6F44C42E9A637ED6B0BFF5CB6F406B7EDEE386BFB5A899FA5AE9F24117C4B1FE649286651ECE65381FFFFFFFFFFFFFFFF

/- RFC text (verbatim):
RFC 4253 8.2:
   The "diffie-hellman-group14-sha1" method specifies a Diffie-Hellman
   key exchange with SHA-1 as HASH and Oakley Group 14 [RFC3526] (2048-
   bit MODP Group), and it MUST also be supported.

RFC 3526 3:
   This group is assigned id 14.

   This prime is: 2^2048 - 2^1984 - 1 + 2^64 * { [2^1918 pi] + 124476 }

   Its hexadecimal value is:

      FFFFFFFF FFFFFFFF C90FDAA2 2168C234 C4C6628B 80DC1CD1
      29024E08 8A67CC74 020BBEA6 3B139B22 514A0879 8E3404DD
      EF9519B3 CD3A431B 302B0A6D F25F1437 4FE1356D 6D51C245
      E485B576 625E7EC6 F44C42E9 A637ED6B 0BFF5CB6 F406B7ED
      EE386BFB 5A899FA5 AE9F2411 7C4B1FE6 49286651 ECE45B3D
      C2007CB8 A163BF05 98DA4836 1C55D39A 69163FA8 FD24CF5F
      83655D23 DCA3AD96 1C62F356 208552BB 9ED52907 7096966D
      670C354E 4ABC9804 F1746C08 CA18217C 32905E46 2E36CE3B
      E39E772C 180E8603 9B2783A2 EC07A28F B5C55DF0 6F4C52C9
      DE2BCBF6 95581718 3995497C EA956AE5 15D22618 98FA0510
      15728E5A 8AACAA68 FFFFFFFF FFFFFFFF
-/
/-- Oakley Group 14 (RFC 3526 §3), used by "diffie-hellman-group14-sha1". -/
def oakleyGroup14Prime : Nat :=
  0xFFFFFFFFFFFFFFFFC90FDAA22168C234C4C6628B80DC1CD129024E088A67CC74020BBEA63B139B22514A08798E3404DDEF9519B3CD3A431B302B0A6DF25F14374FE1356D6D51C245E485B576625E7EC6F44C42E9A637ED6B0BFF5CB6F406B7EDEE386BFB5A899FA5AE9F24117C4B1FE649286651ECE45B3DC2007CB8A163BF0598DA48361C55D39A69163FA8FD24CF5F83655D23DCA3AD961C62F356208552BB9ED529077096966D670C354E4ABC9804F1746C08CA18217C32905E462E36CE3BE39E772C180E86039B2783A2EC07A28FB5C55DF06F4C52C9DE2BCBF6955817183995497CEA956AE515D2261898FA051015728E5A8AACAA68FFFFFFFFFFFFFFFF

/- RFC text (verbatim):
RFC 4253 7.2:
   The key exchange produces two values: a shared secret K, and an
   exchange hash H.  Encryption and authentication keys are derived from
   these.  The exchange hash H from the first key exchange is
   additionally used as the session identifier, which is a unique
   identifier for this connection.  It is used by authentication methods
   as a part of the data that is signed as a proof of possession of a
   private key.  Once computed, the session identifier is not changed,
   even if keys are later re-exchanged.

   Each key exchange method specifies a hash function that is used in
   the key exchange.  The same hash algorithm MUST be used in key
   derivation.  Here, we'll call it HASH.

   o  Initial IV client to server: HASH(K || H || "A" || session_id)
      (Here K is encoded as mpint and "A" as byte and session_id as raw
      data.  "A" means the single character A, ASCII 65).

   Key data MUST be taken from the beginning of the hash output.  As
   many bytes as needed are taken from the beginning of the hash value.
   If the key length needed is longer than the output of the HASH, the
   key is extended by computing HASH of the concatenation of K and H and
   the entire key so far, and appending the resulting bytes (as many as
   HASH generates) to the key.  This process is repeated until enough
   key material is available; the key is taken from the beginning of
   this value.  In other words:

      K1 = HASH(K || H || X || session_id)   (X is e.g., "A")
      K2 = HASH(K || H || K1)
      K3 = HASH(K || H || K1 || K2)
      ...
      key = K1 || K2 || K3 || ...

RFC 4253 8.1:
   The "diffie-hellman-group1-sha1" method specifies the Diffie-Hellman
   key exchange with SHA-1 as HASH, and Oakley Group 2 [RFC2409] (1024-
   bit MODP Group).  This method MUST be supported for interoperability
   as all of the known implementations currently support it.  Note that
   this method is named using the phrase "group1", even though it
   specifies the use of Oakley Group 2.

RFC 4253 8.2:
   The "diffie-hellman-group14-sha1" method specifies a Diffie-Hellman
   key exchange with SHA-1 as HASH and Oakley Group 14 [RFC3526] (2048-
   bit MODP Group), and it MUST also be supported.

RFC 9142 3.4:
   The diffie-hellman-group1-sha1 and diffie-hellman-group-exchange-sha1
   SHOULD NOT be implemented.  The gss-group1-sha1-*, gss-
   group14-sha1-*, and gss-gex-sha1-* key exchanges are already
   specified as SHOULD NOT be implemented by [RFC8732].

RFC 8268 3:
   The SHA-2 family of secure hash algorithms is defined in [RFC6234].

   The method of key exchange used for the name "diffie-hellman-
   group14-sha256" is the same as that for "diffie-hellman-group14-sha1"
   except that the SHA256 hash algorithm is used.  It is recommended
   that "diffie-hellman-group14-sha256" SHOULD be supported to smooth
   the transition to newer group sizes.

RFC 9142 3.2.2:
   The diffie-hellman-group14-sha256 key exchange method is defined in
   [RFC8268] and represents a key exchange that has approximately 112
   bits of security strength that matches 3des-cbc symmetric cipher
   security strength.  It is a reasonably simple transition from SHA-1
   to SHA-2, and given that diffie-hellman-group14-sha1 and diffie-
   hellman-group14-sha256 share a MODP group and only differ in the hash
   function used for the KDF and integrity, it is a correspondingly
   simple transition from implementing diffie-hellman-group14-sha1 to
   implementing diffie-hellman-group14-sha256.  Given that diffie-
   hellman-group14-sha1 is being removed from mandatory to implement
   (MTI) status, the diffie-hellman-group14-sha256 method MUST be
   implemented.  The rest of the FFC MODP group from [RFC8268] have a
   larger number of security bits and are suitable for symmetric ciphers
   that also have a similar number of security bits.
-/
/-- The hash a DH method names for its exchange hash H and its key
derivation (§7.2: "The same hash algorithm MUST be used in key
derivation"): SHA-1 for the two methods of §8.1 and §8.2, SHA-256 for
"diffie-hellman-group14-sha256" (RFC 9142 §3.2.2, RFC 8268 §3). -/
/- RFC text (verbatim):
RFC 5656 6.2.1:
                      +----------------+----------------+
                      |   Curve Size   | Hash Algorithm |
                      +----------------+----------------+
                      |    b <= 256    |     SHA-256    |
                      |                |                |
                      | 256 < b <= 384 |     SHA-384    |
                      |                |                |
                      |     384 < b    |     SHA-512    |
                      +----------------+----------------+

RFC 8268 3:
     The SHA512 algorithm is to be used when "sha512" is specified as a
     part of the key exchange method name.
-/
inductive HashAlg where
  | sha1
  | sha256
  | sha384
  | sha512
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 4253 8.1:
   The "diffie-hellman-group1-sha1" method specifies the Diffie-Hellman
   key exchange with SHA-1 as HASH, and Oakley Group 2 [RFC2409] (1024-
   bit MODP Group).  This method MUST be supported for interoperability
   as all of the known implementations currently support it.  Note that
   this method is named using the phrase "group1", even though it
   specifies the use of Oakley Group 2.

RFC 4253 8.2:
   The "diffie-hellman-group14-sha1" method specifies a Diffie-Hellman
   key exchange with SHA-1 as HASH and Oakley Group 14 [RFC3526] (2048-
   bit MODP Group), and it MUST also be supported.

RFC 9142 3.4:
   The diffie-hellman-group1-sha1 and diffie-hellman-group-exchange-sha1
   SHOULD NOT be implemented.  The gss-group1-sha1-*, gss-
   group14-sha1-*, and gss-gex-sha1-* key exchanges are already
   specified as SHOULD NOT be implemented by [RFC8732].

RFC 8268 3:
   The SHA-2 family of secure hash algorithms is defined in [RFC6234].

   The method of key exchange used for the name "diffie-hellman-
   group14-sha256" is the same as that for "diffie-hellman-group14-sha1"
   except that the SHA256 hash algorithm is used.  It is recommended
   that "diffie-hellman-group14-sha256" SHOULD be supported to smooth
   the transition to newer group sizes.

RFC 9142 3.2.2:
   The diffie-hellman-group14-sha256 key exchange method is defined in
   [RFC8268] and represents a key exchange that has approximately 112
   bits of security strength that matches 3des-cbc symmetric cipher
   security strength.  It is a reasonably simple transition from SHA-1
   to SHA-2, and given that diffie-hellman-group14-sha1 and diffie-
   hellman-group14-sha256 share a MODP group and only differ in the hash
   function used for the KDF and integrity, it is a correspondingly
   simple transition from implementing diffie-hellman-group14-sha1 to
   implementing diffie-hellman-group14-sha256.  Given that diffie-
   hellman-group14-sha1 is being removed from mandatory to implement
   (MTI) status, the diffie-hellman-group14-sha256 method MUST be
   implemented.  The rest of the FFC MODP group from [RFC8268] have a
   larger number of security bits and are suitable for symmetric ciphers
   that also have a similar number of security bits.
-/
/- RFC text (verbatim):
RFC 5656 6.2.1:
                      +----------------+----------------+
                      |   Curve Size   | Hash Algorithm |
                      +----------------+----------------+
                      |    b <= 256    |     SHA-256    |
                      |                |                |
                      | 256 < b <= 384 |     SHA-384    |
                      |                |                |
                      |     384 < b    |     SHA-512    |
                      +----------------+----------------+

RFC 8268 3:
     The SHA512 algorithm is to be used when "sha512" is specified as a
     part of the key exchange method name.
-/
/-- The hash of each name: SHA-1, SHA-256, SHA-384 and SHA-512 of FIPS
180-4, as the shared crypto specification states them. -/
def HashAlg.fn : HashAlg → CryptoSpec.HashFn
  | .sha1 => CryptoSpec.sha1
  | .sha256 => CryptoSpec.sha256
  | .sha384 => CryptoSpec.sha384
  | .sha512 => CryptoSpec.sha512

/- States no RFC rule: `HashAlg.fn` on this spec's octets. -/
def HashAlg.run (h : HashAlg) (m : Bytes) : Bytes := ofWire (h.fn.digest (toWire m))

/- RFC text (verbatim):
RFC 4253 8:
   The Diffie-Hellman (DH) key exchange provides a shared secret that
   cannot be determined by either party alone.  The key exchange is
   combined with a signature with the host key to provide host
   authentication.  This key exchange method provides explicit server
   authentication as defined in Section 7.

   The following steps are used to exchange a key.  In this, C is the
   client; S is the server; p is a large safe prime; g is a generator
   for a subgroup of GF(p); q is the order of the subgroup; V_S is S's
   identification string; V_C is C's identification string; K_S is S's
   public host key; I_C is C's SSH_MSG_KEXINIT message and I_S is S's
   SSH_MSG_KEXINIT message that have been exchanged before this part
   begins.

   1. C generates a random number x (1 < x < q) and computes
      e = g^x mod p.  C sends e to S.

   2. S generates a random number y (0 < y < q) and computes
      f = g^y mod p.  S receives e.  It computes K = e^y mod p,
      H = hash(V_C || V_S || I_C || I_S || K_S || e || f || K)
      (these elements are encoded according to their types; see below),
      and signature s on H with its private host key.  S sends
      (K_S || f || s) to C.  The signing operation may involve a
      second hashing operation.

   3. C verifies that K_S really is the host key for S (e.g., using
      certificates or a local database).  C is also allowed to accept
      the key without verification; however, doing so will render the
      protocol insecure against active attacks (but may be desirable for
      practical reasons in the short term in many environments).  C then
      computes K = f^x mod p, H = hash(V_C || V_S || I_C || I_S || K_S
      || e || f || K), and verifies the signature s on H.

   Values of 'e' or 'f' that are not in the range [1, p-1] MUST NOT be
   sent or accepted by either side.  If this condition is violated, the
   key exchange fails.

   This is implemented with the following messages.  The hash algorithm
   for computing the exchange hash is defined by the method name, and is
   called HASH.  The public key algorithm for signing is negotiated with
   the SSH_MSG_KEXINIT messages.

RFC 4253 8.1:
   The "diffie-hellman-group1-sha1" method specifies the Diffie-Hellman
   key exchange with SHA-1 as HASH, and Oakley Group 2 [RFC2409] (1024-
   bit MODP Group).  This method MUST be supported for interoperability
   as all of the known implementations currently support it.  Note that
   this method is named using the phrase "group1", even though it
   specifies the use of Oakley Group 2.

RFC 4253 8.2:
   The "diffie-hellman-group14-sha1" method specifies a Diffie-Hellman
   key exchange with SHA-1 as HASH and Oakley Group 14 [RFC3526] (2048-
   bit MODP Group), and it MUST also be supported.

RFC 9142 3.4:
   The diffie-hellman-group1-sha1 and diffie-hellman-group-exchange-sha1
   SHOULD NOT be implemented.  The gss-group1-sha1-*, gss-
   group14-sha1-*, and gss-gex-sha1-* key exchanges are already
   specified as SHOULD NOT be implemented by [RFC8732].
-/
/-- A DH method's group: prime p, generator g, subgroup order q, with the
hash the method names. Both groups have generator 2 and p a safe prime, so
q = (p-1)/2. -/
structure DhGroup where
  p : Nat
  g : Nat
  q : Nat
  hash : HashAlg

/- RFC text (verbatim):
RFC 4253 8.1:
   The "diffie-hellman-group1-sha1" method specifies the Diffie-Hellman
   key exchange with SHA-1 as HASH, and Oakley Group 2 [RFC2409] (1024-
   bit MODP Group).  This method MUST be supported for interoperability
   as all of the known implementations currently support it.  Note that
   this method is named using the phrase "group1", even though it
   specifies the use of Oakley Group 2.

RFC 4253 8.2:
   The "diffie-hellman-group14-sha1" method specifies a Diffie-Hellman
   key exchange with SHA-1 as HASH and Oakley Group 14 [RFC3526] (2048-
   bit MODP Group), and it MUST also be supported.

RFC 9142 3.4:
   The diffie-hellman-group1-sha1 and diffie-hellman-group-exchange-sha1
   SHOULD NOT be implemented.  The gss-group1-sha1-*, gss-
   group14-sha1-*, and gss-gex-sha1-* key exchanges are already
   specified as SHOULD NOT be implemented by [RFC8732].

RFC 2409 6.2:
   The generator is 2 (decimal)
-/
def group1 : DhGroup := ⟨oakleyGroup2Prime, 2, (oakleyGroup2Prime - 1) / 2, .sha1⟩
/- RFC text (verbatim):
RFC 4253 8.1:
   The "diffie-hellman-group1-sha1" method specifies the Diffie-Hellman
   key exchange with SHA-1 as HASH, and Oakley Group 2 [RFC2409] (1024-
   bit MODP Group).  This method MUST be supported for interoperability
   as all of the known implementations currently support it.  Note that
   this method is named using the phrase "group1", even though it
   specifies the use of Oakley Group 2.

RFC 4253 8.2:
   The "diffie-hellman-group14-sha1" method specifies a Diffie-Hellman
   key exchange with SHA-1 as HASH and Oakley Group 14 [RFC3526] (2048-
   bit MODP Group), and it MUST also be supported.

RFC 9142 3.4:
   The diffie-hellman-group1-sha1 and diffie-hellman-group-exchange-sha1
   SHOULD NOT be implemented.  The gss-group1-sha1-*, gss-
   group14-sha1-*, and gss-gex-sha1-* key exchanges are already
   specified as SHOULD NOT be implemented by [RFC8732].

RFC 3526 3:
   This group is assigned id 14.

   This prime is: 2^2048 - 2^1984 - 1 + 2^64 * { [2^1918 pi] + 124476 }

   Its hexadecimal value is:

      FFFFFFFF FFFFFFFF C90FDAA2 2168C234 C4C6628B 80DC1CD1
      29024E08 8A67CC74 020BBEA6 3B139B22 514A0879 8E3404DD
      EF9519B3 CD3A431B 302B0A6D F25F1437 4FE1356D 6D51C245
      E485B576 625E7EC6 F44C42E9 A637ED6B 0BFF5CB6 F406B7ED
      EE386BFB 5A899FA5 AE9F2411 7C4B1FE6 49286651 ECE45B3D
      C2007CB8 A163BF05 98DA4836 1C55D39A 69163FA8 FD24CF5F
      83655D23 DCA3AD96 1C62F356 208552BB 9ED52907 7096966D
      670C354E 4ABC9804 F1746C08 CA18217C 32905E46 2E36CE3B
      E39E772C 180E8603 9B2783A2 EC07A28F B5C55DF0 6F4C52C9
      DE2BCBF6 95581718 3995497C EA956AE5 15D22618 98FA0510
      15728E5A 8AACAA68 FFFFFFFF FFFFFFFF
-/
def group14 : DhGroup := ⟨oakleyGroup14Prime, 2, (oakleyGroup14Prime - 1) / 2, .sha1⟩
/- RFC text (verbatim):
RFC 8268 3:
   The SHA-2 family of secure hash algorithms is defined in [RFC6234].

   The method of key exchange used for the name "diffie-hellman-
   group14-sha256" is the same as that for "diffie-hellman-group14-sha1"
   except that the SHA256 hash algorithm is used.  It is recommended
   that "diffie-hellman-group14-sha256" SHOULD be supported to smooth
   the transition to newer group sizes.

RFC 9142 3.2.2:
   The diffie-hellman-group14-sha256 key exchange method is defined in
   [RFC8268] and represents a key exchange that has approximately 112
   bits of security strength that matches 3des-cbc symmetric cipher
   security strength.  It is a reasonably simple transition from SHA-1
   to SHA-2, and given that diffie-hellman-group14-sha1 and diffie-
   hellman-group14-sha256 share a MODP group and only differ in the hash
   function used for the KDF and integrity, it is a correspondingly
   simple transition from implementing diffie-hellman-group14-sha1 to
   implementing diffie-hellman-group14-sha256.  Given that diffie-
   hellman-group14-sha1 is being removed from mandatory to implement
   (MTI) status, the diffie-hellman-group14-sha256 method MUST be
   implemented.  The rest of the FFC MODP group from [RFC8268] have a
   larger number of security bits and are suitable for symmetric ciphers
   that also have a similar number of security bits.
-/
/-- RFC 9142 §3.2.2 (from RFC 8268 §3): Oakley group 14 with SHA-256. RFC
9142 §4 updates RFC 4253: "diffie-hellman-group14-sha256" MUST be
implemented. -/
def group14Sha256 : DhGroup := ⟨oakleyGroup14Prime, 2, (oakleyGroup14Prime - 1) / 2, .sha256⟩

/- RFC text (verbatim):
RFC 4253 8.1:
   The "diffie-hellman-group1-sha1" method specifies the Diffie-Hellman
   key exchange with SHA-1 as HASH, and Oakley Group 2 [RFC2409] (1024-
   bit MODP Group).  This method MUST be supported for interoperability
   as all of the known implementations currently support it.  Note that
   this method is named using the phrase "group1", even though it
   specifies the use of Oakley Group 2.

RFC 4253 8.2:
   The "diffie-hellman-group14-sha1" method specifies a Diffie-Hellman
   key exchange with SHA-1 as HASH and Oakley Group 14 [RFC3526] (2048-
   bit MODP Group), and it MUST also be supported.

RFC 9142 3.4:
   The diffie-hellman-group1-sha1 and diffie-hellman-group-exchange-sha1
   SHOULD NOT be implemented.  The gss-group1-sha1-*, gss-
   group14-sha1-*, and gss-gex-sha1-* key exchanges are already
   specified as SHOULD NOT be implemented by [RFC8732].

RFC 8268 3:
   The SHA-2 family of secure hash algorithms is defined in [RFC6234].

   The method of key exchange used for the name "diffie-hellman-
   group14-sha256" is the same as that for "diffie-hellman-group14-sha1"
   except that the SHA256 hash algorithm is used.  It is recommended
   that "diffie-hellman-group14-sha256" SHOULD be supported to smooth
   the transition to newer group sizes.

RFC 9142 3.2.2:
   The diffie-hellman-group14-sha256 key exchange method is defined in
   [RFC8268] and represents a key exchange that has approximately 112
   bits of security strength that matches 3des-cbc symmetric cipher
   security strength.  It is a reasonably simple transition from SHA-1
   to SHA-2, and given that diffie-hellman-group14-sha1 and diffie-
   hellman-group14-sha256 share a MODP group and only differ in the hash
   function used for the KDF and integrity, it is a correspondingly
   simple transition from implementing diffie-hellman-group14-sha1 to
   implementing diffie-hellman-group14-sha256.  Given that diffie-
   hellman-group14-sha1 is being removed from mandatory to implement
   (MTI) status, the diffie-hellman-group14-sha256 method MUST be
   implemented.  The rest of the FFC MODP group from [RFC8268] have a
   larger number of security bits and are suitable for symmetric ciphers
   that also have a similar number of security bits.
-/
/- RFC text (verbatim):
RFC 3526 4:
  4.  3072-bit MODP Group

     This group is assigned id 15.

     This prime is: 2^3072 - 2^3008 - 1 + 2^64 * { [2^2942 pi] + 1690314 }

     Its hexadecimal value is:

        FFFFFFFF FFFFFFFF C90FDAA2 2168C234 C4C6628B 80DC1CD1
        29024E08 8A67CC74 020BBEA6 3B139B22 514A0879 8E3404DD
        EF9519B3 CD3A431B 302B0A6D F25F1437 4FE1356D 6D51C245
        E485B576 625E7EC6 F44C42E9 A637ED6B 0BFF5CB6 F406B7ED
        EE386BFB 5A899FA5 AE9F2411 7C4B1FE6 49286651 ECE45B3D
        C2007CB8 A163BF05 98DA4836 1C55D39A 69163FA8 FD24CF5F
        83655D23 DCA3AD96 1C62F356 208552BB 9ED52907 7096966D
        670C354E 4ABC9804 F1746C08 CA18217C 32905E46 2E36CE3B
        E39E772C 180E8603 9B2783A2 EC07A28F B5C55DF0 6F4C52C9
        DE2BCBF6 95581718 3995497C EA956AE5 15D22618 98FA0510
        15728E5A 8AAAC42D AD33170D 04507A33 A85521AB DF1CBA64
        ECFB8504 58DBEF0A 8AEA7157 5D060C7D B3970F85 A6E1E4C7
        ABF5AE8C DB0933D7 1E8C94E0 4A25619D CEE3D226 1AD2EE6B
        F12FFA06 D98A0864 D8760273 3EC86A64 521F2B18 177B200C
        BBE11757 7A615D6C 770988C0 BAD946E2 08E24FA0 74E5AB31
        43DB5BFC E0FD108E 4B82D120 A93AD2CA FFFFFFFF FFFFFFFF

     The generator is: 2.
-/
/-- The 3072-bit MODP group, id 15 (RFC 3526 §4). -/
def modpGroup15Prime : Nat :=
  0xFFFFFFFFFFFFFFFFC90FDAA22168C234C4C6628B80DC1CD129024E088A67CC74020BBEA63B139B22514A08798E3404DDEF9519B3CD3A431B302B0A6DF25F14374FE1356D6D51C245E485B576625E7EC6F44C42E9A637ED6B0BFF5CB6F406B7EDEE386BFB5A899FA5AE9F24117C4B1FE649286651ECE45B3DC2007CB8A163BF0598DA48361C55D39A69163FA8FD24CF5F83655D23DCA3AD961C62F356208552BB9ED529077096966D670C354E4ABC9804F1746C08CA18217C32905E462E36CE3BE39E772C180E86039B2783A2EC07A28FB5C55DF06F4C52C9DE2BCBF6955817183995497CEA956AE515D2261898FA051015728E5A8AAAC42DAD33170D04507A33A85521ABDF1CBA64ECFB850458DBEF0A8AEA71575D060C7DB3970F85A6E1E4C7ABF5AE8CDB0933D71E8C94E04A25619DCEE3D2261AD2EE6BF12FFA06D98A0864D87602733EC86A64521F2B18177B200CBBE117577A615D6C770988C0BAD946E208E24FA074E5AB3143DB5BFCE0FD108E4B82D120A93AD2CAFFFFFFFFFFFFFFFF

/- RFC text (verbatim):
RFC 3526 5:
  5.  4096-bit MODP Group

     This group is assigned id 16.

     This prime is: 2^4096 - 2^4032 - 1 + 2^64 * { [2^3966 pi] + 240904 }

     Its hexadecimal value is:

        FFFFFFFF FFFFFFFF C90FDAA2 2168C234 C4C6628B 80DC1CD1
        29024E08 8A67CC74 020BBEA6 3B139B22 514A0879 8E3404DD
        EF9519B3 CD3A431B 302B0A6D F25F1437 4FE1356D 6D51C245
        E485B576 625E7EC6 F44C42E9 A637ED6B 0BFF5CB6 F406B7ED
        EE386BFB 5A899FA5 AE9F2411 7C4B1FE6 49286651 ECE45B3D
        C2007CB8 A163BF05 98DA4836 1C55D39A 69163FA8 FD24CF5F
        83655D23 DCA3AD96 1C62F356 208552BB 9ED52907 7096966D
        670C354E 4ABC9804 F1746C08 CA18217C 32905E46 2E36CE3B
        E39E772C 180E8603 9B2783A2 EC07A28F B5C55DF0 6F4C52C9
        DE2BCBF6 95581718 3995497C EA956AE5 15D22618 98FA0510
        15728E5A 8AAAC42D AD33170D 04507A33 A85521AB DF1CBA64
        ECFB8504 58DBEF0A 8AEA7157 5D060C7D B3970F85 A6E1E4C7
        ABF5AE8C DB0933D7 1E8C94E0 4A25619D CEE3D226 1AD2EE6B
        F12FFA06 D98A0864 D8760273 3EC86A64 521F2B18 177B200C
        BBE11757 7A615D6C 770988C0 BAD946E2 08E24FA0 74E5AB31
        43DB5BFC E0FD108E 4B82D120 A9210801 1A723C12 A787E6D7
        88719A10 BDBA5B26 99C32718 6AF4E23C 1A946834 B6150BDA
        2583E9CA 2AD44CE8 DBBBC2DB 04DE8EF9 2E8EFC14 1FBECAA6
        287C5947 4E6BC05D 99B2964F A090C3A2 233BA186 515BE7ED
        1F612970 CEE2D7AF B81BDD76 2170481C D0069127 D5B05AA9
        93B4EA98 8D8FDDC1 86FFB7DC 90A6C08F 4DF435C9 34063199
        FFFFFFFF FFFFFFFF

     The generator is: 2.
-/
/-- The 4096-bit MODP group, id 16 (RFC 3526 §5). -/
def modpGroup16Prime : Nat :=
  0xFFFFFFFFFFFFFFFFC90FDAA22168C234C4C6628B80DC1CD129024E088A67CC74020BBEA63B139B22514A08798E3404DDEF9519B3CD3A431B302B0A6DF25F14374FE1356D6D51C245E485B576625E7EC6F44C42E9A637ED6B0BFF5CB6F406B7EDEE386BFB5A899FA5AE9F24117C4B1FE649286651ECE45B3DC2007CB8A163BF0598DA48361C55D39A69163FA8FD24CF5F83655D23DCA3AD961C62F356208552BB9ED529077096966D670C354E4ABC9804F1746C08CA18217C32905E462E36CE3BE39E772C180E86039B2783A2EC07A28FB5C55DF06F4C52C9DE2BCBF6955817183995497CEA956AE515D2261898FA051015728E5A8AAAC42DAD33170D04507A33A85521ABDF1CBA64ECFB850458DBEF0A8AEA71575D060C7DB3970F85A6E1E4C7ABF5AE8CDB0933D71E8C94E04A25619DCEE3D2261AD2EE6BF12FFA06D98A0864D87602733EC86A64521F2B18177B200CBBE117577A615D6C770988C0BAD946E208E24FA074E5AB3143DB5BFCE0FD108E4B82D120A92108011A723C12A787E6D788719A10BDBA5B2699C327186AF4E23C1A946834B6150BDA2583E9CA2AD44CE8DBBBC2DB04DE8EF92E8EFC141FBECAA6287C59474E6BC05D99B2964FA090C3A2233BA186515BE7ED1F612970CEE2D7AFB81BDD762170481CD0069127D5B05AA993B4EA988D8FDDC186FFB7DC90A6C08F4DF435C934063199FFFFFFFFFFFFFFFF

/- RFC text (verbatim):
RFC 3526 6:
  6.  6144-bit MODP Group

     This group is assigned id 17.

     This prime is: 2^6144 - 2^6080 - 1 + 2^64 * { [2^6014 pi] + 929484 }

     Its hexadecimal value is:

     FFFFFFFF FFFFFFFF C90FDAA2 2168C234 C4C6628B 80DC1CD1 29024E08
     8A67CC74 020BBEA6 3B139B22 514A0879 8E3404DD EF9519B3 CD3A431B
     302B0A6D F25F1437 4FE1356D 6D51C245 E485B576 625E7EC6 F44C42E9
     A637ED6B 0BFF5CB6 F406B7ED EE386BFB 5A899FA5 AE9F2411 7C4B1FE6
     49286651 ECE45B3D C2007CB8 A163BF05 98DA4836 1C55D39A 69163FA8
     FD24CF5F 83655D23 DCA3AD96 1C62F356 208552BB 9ED52907 7096966D
     670C354E 4ABC9804 F1746C08 CA18217C 32905E46 2E36CE3B E39E772C
     180E8603 9B2783A2 EC07A28F B5C55DF0 6F4C52C9 DE2BCBF6 95581718
     3995497C EA956AE5 15D22618 98FA0510 15728E5A 8AAAC42D AD33170D
     04507A33 A85521AB DF1CBA64 ECFB8504 58DBEF0A 8AEA7157 5D060C7D
     B3970F85 A6E1E4C7 ABF5AE8C DB0933D7 1E8C94E0 4A25619D CEE3D226
     1AD2EE6B F12FFA06 D98A0864 D8760273 3EC86A64 521F2B18 177B200C
     BBE11757 7A615D6C 770988C0 BAD946E2 08E24FA0 74E5AB31 43DB5BFC
     E0FD108E 4B82D120 A9210801 1A723C12 A787E6D7 88719A10 BDBA5B26
     99C32718 6AF4E23C 1A946834 B6150BDA 2583E9CA 2AD44CE8 DBBBC2DB
     04DE8EF9 2E8EFC14 1FBECAA6 287C5947 4E6BC05D 99B2964F A090C3A2
     233BA186 515BE7ED 1F612970 CEE2D7AF B81BDD76 2170481C D0069127
     D5B05AA9 93B4EA98 8D8FDDC1 86FFB7DC 90A6C08F 4DF435C9 34028492
     36C3FAB4 D27C7026 C1D4DCB2 602646DE C9751E76 3DBA37BD F8FF9406
     AD9E530E E5DB382F 413001AE B06A53ED 9027D831 179727B0 865A8918
     DA3EDBEB CF9B14ED 44CE6CBA CED4BB1B DB7F1447 E6CC254B 33205151
     2BD7AF42 6FB8F401 378CD2BF 5983CA01 C64B92EC F032EA15 D1721D03
     F482D7CE 6E74FEF6 D55E702F 46980C82 B5A84031 900B1C9E 59E7C97F
     BEC7E8F3 23A97A7E 36CC88BE 0F1D45B7 FF585AC5 4BD407B2 2B4154AA
     CC8F6D7E BF48E1D8 14CC5ED2 0F8037E0 A79715EE F29BE328 06A1D58B
     B7C5DA76 F550AA3D 8A1FBFF0 EB19CCB1 A313D55C DA56C9EC 2EF29632
     387FE8D7 6E3C0468 043E8F66 3F4860EE 12BF2D5B 0B7474D6 E694F91E
     6DCC4024 FFFFFFFF FFFFFFFF

     The generator is: 2.
-/
/-- The 6144-bit MODP group, id 17 (RFC 3526 §6). -/
def modpGroup17Prime : Nat :=
  0xFFFFFFFFFFFFFFFFC90FDAA22168C234C4C6628B80DC1CD129024E088A67CC74020BBEA63B139B22514A08798E3404DDEF9519B3CD3A431B302B0A6DF25F14374FE1356D6D51C245E485B576625E7EC6F44C42E9A637ED6B0BFF5CB6F406B7EDEE386BFB5A899FA5AE9F24117C4B1FE649286651ECE45B3DC2007CB8A163BF0598DA48361C55D39A69163FA8FD24CF5F83655D23DCA3AD961C62F356208552BB9ED529077096966D670C354E4ABC9804F1746C08CA18217C32905E462E36CE3BE39E772C180E86039B2783A2EC07A28FB5C55DF06F4C52C9DE2BCBF6955817183995497CEA956AE515D2261898FA051015728E5A8AAAC42DAD33170D04507A33A85521ABDF1CBA64ECFB850458DBEF0A8AEA71575D060C7DB3970F85A6E1E4C7ABF5AE8CDB0933D71E8C94E04A25619DCEE3D2261AD2EE6BF12FFA06D98A0864D87602733EC86A64521F2B18177B200CBBE117577A615D6C770988C0BAD946E208E24FA074E5AB3143DB5BFCE0FD108E4B82D120A92108011A723C12A787E6D788719A10BDBA5B2699C327186AF4E23C1A946834B6150BDA2583E9CA2AD44CE8DBBBC2DB04DE8EF92E8EFC141FBECAA6287C59474E6BC05D99B2964FA090C3A2233BA186515BE7ED1F612970CEE2D7AFB81BDD762170481CD0069127D5B05AA993B4EA988D8FDDC186FFB7DC90A6C08F4DF435C93402849236C3FAB4D27C7026C1D4DCB2602646DEC9751E763DBA37BDF8FF9406AD9E530EE5DB382F413001AEB06A53ED9027D831179727B0865A8918DA3EDBEBCF9B14ED44CE6CBACED4BB1BDB7F1447E6CC254B332051512BD7AF426FB8F401378CD2BF5983CA01C64B92ECF032EA15D1721D03F482D7CE6E74FEF6D55E702F46980C82B5A84031900B1C9E59E7C97FBEC7E8F323A97A7E36CC88BE0F1D45B7FF585AC54BD407B22B4154AACC8F6D7EBF48E1D814CC5ED20F8037E0A79715EEF29BE32806A1D58BB7C5DA76F550AA3D8A1FBFF0EB19CCB1A313D55CDA56C9EC2EF29632387FE8D76E3C0468043E8F663F4860EE12BF2D5B0B7474D6E694F91E6DCC4024FFFFFFFFFFFFFFFF

/- RFC text (verbatim):
RFC 3526 7:
  7.  8192-bit MODP Group

     This group is assigned id 18.

     This prime is: 2^8192 - 2^8128 - 1 + 2^64 * { [2^8062 pi] + 4743158 }

     Its hexadecimal value is:

        FFFFFFFF FFFFFFFF C90FDAA2 2168C234 C4C6628B 80DC1CD1
        29024E08 8A67CC74 020BBEA6 3B139B22 514A0879 8E3404DD
        EF9519B3 CD3A431B 302B0A6D F25F1437 4FE1356D 6D51C245
        E485B576 625E7EC6 F44C42E9 A637ED6B 0BFF5CB6 F406B7ED
        EE386BFB 5A899FA5 AE9F2411 7C4B1FE6 49286651 ECE45B3D
        C2007CB8 A163BF05 98DA4836 1C55D39A 69163FA8 FD24CF5F
        83655D23 DCA3AD96 1C62F356 208552BB 9ED52907 7096966D
        670C354E 4ABC9804 F1746C08 CA18217C 32905E46 2E36CE3B
        E39E772C 180E8603 9B2783A2 EC07A28F B5C55DF0 6F4C52C9
        DE2BCBF6 95581718 3995497C EA956AE5 15D22618 98FA0510
        15728E5A 8AAAC42D AD33170D 04507A33 A85521AB DF1CBA64
        ECFB8504 58DBEF0A 8AEA7157 5D060C7D B3970F85 A6E1E4C7
        ABF5AE8C DB0933D7 1E8C94E0 4A25619D CEE3D226 1AD2EE6B
        F12FFA06 D98A0864 D8760273 3EC86A64 521F2B18 177B200C
        BBE11757 7A615D6C 770988C0 BAD946E2 08E24FA0 74E5AB31
        43DB5BFC E0FD108E 4B82D120 A9210801 1A723C12 A787E6D7
        88719A10 BDBA5B26 99C32718 6AF4E23C 1A946834 B6150BDA
        2583E9CA 2AD44CE8 DBBBC2DB 04DE8EF9 2E8EFC14 1FBECAA6
        287C5947 4E6BC05D 99B2964F A090C3A2 233BA186 515BE7ED
        1F612970 CEE2D7AF B81BDD76 2170481C D0069127 D5B05AA9
        93B4EA98 8D8FDDC1 86FFB7DC 90A6C08F 4DF435C9 34028492
        36C3FAB4 D27C7026 C1D4DCB2 602646DE C9751E76 3DBA37BD
        F8FF9406 AD9E530E E5DB382F 413001AE B06A53ED 9027D831
        179727B0 865A8918 DA3EDBEB CF9B14ED 44CE6CBA CED4BB1B
        DB7F1447 E6CC254B 33205151 2BD7AF42 6FB8F401 378CD2BF
        5983CA01 C64B92EC F032EA15 D1721D03 F482D7CE 6E74FEF6
        D55E702F 46980C82 B5A84031 900B1C9E 59E7C97F BEC7E8F3
        23A97A7E 36CC88BE 0F1D45B7 FF585AC5 4BD407B2 2B4154AA
        CC8F6D7E BF48E1D8 14CC5ED2 0F8037E0 A79715EE F29BE328
        06A1D58B B7C5DA76 F550AA3D 8A1FBFF0 EB19CCB1 A313D55C
        DA56C9EC 2EF29632 387FE8D7 6E3C0468 043E8F66 3F4860EE
        12BF2D5B 0B7474D6 E694F91E 6DBE1159 74A3926F 12FEE5E4
        38777CB6 A932DF8C D8BEC4D0 73B931BA 3BC832B6 8D9DD300
        741FA7BF 8AFC47ED 2576F693 6BA42466 3AAB639C 5AE4F568
        3423B474 2BF1C978 238F16CB E39D652D E3FDB8BE FC848AD9
        22222E04 A4037C07 13EB57A8 1A23F0C7 3473FC64 6CEA306B
        4BCBC886 2F8385DD FA9D4B7F A2C087E8 79683303 ED5BDD3A
        062B3CF5 B3A278A6 6D2A13F8 3F44F82D DF310EE0 74AB6A36
        4597E899 A0255DC1 64F31CC5 0846851D F9AB4819 5DED7EA1
        B1D510BD 7EE74D73 FAF36BC3 1ECFA268 359046F4 EB879F92
        4009438B 481C6CD7 889A002E D5EE382B C9190DA6 FC026E47
        9558E447 5677E9AA 9E3050E2 765694DF C81F56E8 80B96E71
        60C980DD 98EDD3DF FFFFFFFF FFFFFFFF

     The generator is: 2.
-/
/-- The 8192-bit MODP group, id 18 (RFC 3526 §7). -/
def modpGroup18Prime : Nat :=
  0xFFFFFFFFFFFFFFFFC90FDAA22168C234C4C6628B80DC1CD129024E088A67CC74020BBEA63B139B22514A08798E3404DDEF9519B3CD3A431B302B0A6DF25F14374FE1356D6D51C245E485B576625E7EC6F44C42E9A637ED6B0BFF5CB6F406B7EDEE386BFB5A899FA5AE9F24117C4B1FE649286651ECE45B3DC2007CB8A163BF0598DA48361C55D39A69163FA8FD24CF5F83655D23DCA3AD961C62F356208552BB9ED529077096966D670C354E4ABC9804F1746C08CA18217C32905E462E36CE3BE39E772C180E86039B2783A2EC07A28FB5C55DF06F4C52C9DE2BCBF6955817183995497CEA956AE515D2261898FA051015728E5A8AAAC42DAD33170D04507A33A85521ABDF1CBA64ECFB850458DBEF0A8AEA71575D060C7DB3970F85A6E1E4C7ABF5AE8CDB0933D71E8C94E04A25619DCEE3D2261AD2EE6BF12FFA06D98A0864D87602733EC86A64521F2B18177B200CBBE117577A615D6C770988C0BAD946E208E24FA074E5AB3143DB5BFCE0FD108E4B82D120A92108011A723C12A787E6D788719A10BDBA5B2699C327186AF4E23C1A946834B6150BDA2583E9CA2AD44CE8DBBBC2DB04DE8EF92E8EFC141FBECAA6287C59474E6BC05D99B2964FA090C3A2233BA186515BE7ED1F612970CEE2D7AFB81BDD762170481CD0069127D5B05AA993B4EA988D8FDDC186FFB7DC90A6C08F4DF435C93402849236C3FAB4D27C7026C1D4DCB2602646DEC9751E763DBA37BDF8FF9406AD9E530EE5DB382F413001AEB06A53ED9027D831179727B0865A8918DA3EDBEBCF9B14ED44CE6CBACED4BB1BDB7F1447E6CC254B332051512BD7AF426FB8F401378CD2BF5983CA01C64B92ECF032EA15D1721D03F482D7CE6E74FEF6D55E702F46980C82B5A84031900B1C9E59E7C97FBEC7E8F323A97A7E36CC88BE0F1D45B7FF585AC54BD407B22B4154AACC8F6D7EBF48E1D814CC5ED20F8037E0A79715EEF29BE32806A1D58BB7C5DA76F550AA3D8A1FBFF0EB19CCB1A313D55CDA56C9EC2EF29632387FE8D76E3C0468043E8F663F4860EE12BF2D5B0B7474D6E694F91E6DBE115974A3926F12FEE5E438777CB6A932DF8CD8BEC4D073B931BA3BC832B68D9DD300741FA7BF8AFC47ED2576F6936BA424663AAB639C5AE4F5683423B4742BF1C978238F16CBE39D652DE3FDB8BEFC848AD922222E04A4037C0713EB57A81A23F0C73473FC646CEA306B4BCBC8862F8385DDFA9D4B7FA2C087E879683303ED5BDD3A062B3CF5B3A278A66D2A13F83F44F82DDF310EE074AB6A364597E899A0255DC164F31CC50846851DF9AB48195DED7EA1B1D510BD7EE74D73FAF36BC31ECFA268359046F4EB879F924009438B481C6CD7889A002ED5EE382BC9190DA6FC026E479558E4475677E9AA9E3050E2765694DFC81F56E880B96E7160C980DD98EDD3DFFFFFFFFFFFFFFFFF

/- RFC text (verbatim):
RFC 8268 3:
     The group15 through group18 names are the same as those specified in
     [RFC3526]: 3072-bit MODP group15, 4096-bit MODP group16, 6144-bit
     MODP group17, and 8192-bit MODP group18.

RFC 8268 3:
     The SHA512 algorithm is to be used when "sha512" is specified as a
     part of the key exchange method name.

RFC 8268 3:
     The following new key exchange method algorithms are defined:

RFC 8268 3:
     o  diffie-hellman-group15-sha512

     o  diffie-hellman-group16-sha512

     o  diffie-hellman-group17-sha512

     o  diffie-hellman-group18-sha512
-/
/-- "diffie-hellman-group15-sha512" (RFC 8268 §3): group 15 of RFC 3526
with SHA-512, generator 2, q = (p - 1) / 2. -/
def group15Sha512 : DhGroup :=
  ⟨modpGroup15Prime, 2, (modpGroup15Prime - 1) / 2, .sha512⟩

/-- "diffie-hellman-group16-sha512" (RFC 8268 §3): group 16 of RFC 3526
with SHA-512, generator 2, q = (p - 1) / 2. -/
def group16Sha512 : DhGroup :=
  ⟨modpGroup16Prime, 2, (modpGroup16Prime - 1) / 2, .sha512⟩

/-- "diffie-hellman-group17-sha512" (RFC 8268 §3): group 17 of RFC 3526
with SHA-512, generator 2, q = (p - 1) / 2. -/
def group17Sha512 : DhGroup :=
  ⟨modpGroup17Prime, 2, (modpGroup17Prime - 1) / 2, .sha512⟩

/-- "diffie-hellman-group18-sha512" (RFC 8268 §3): group 18 of RFC 3526
with SHA-512, generator 2, q = (p - 1) / 2. -/
def group18Sha512 : DhGroup :=
  ⟨modpGroup18Prime, 2, (modpGroup18Prime - 1) / 2, .sha512⟩
def dhGroupOf (kex : Bytes) : Option DhGroup :=
  if kex = nm "diffie-hellman-group1-sha1" then some group1
  else if kex = nm "diffie-hellman-group14-sha1" then some group14
  else if kex = nm "diffie-hellman-group14-sha256" then some group14Sha256
  else if kex = nm "diffie-hellman-group15-sha512" then some group15Sha512
  else if kex = nm "diffie-hellman-group16-sha512" then some group16Sha512
  else if kex = nm "diffie-hellman-group17-sha512" then some group17Sha512
  else if kex = nm "diffie-hellman-group18-sha512" then some group18Sha512
  else none

/- RFC text (verbatim):
RFC 8268 4:
      DH Public Key values MUST be checked and both conditions:

RFC 4253 8:
   The Diffie-Hellman (DH) key exchange provides a shared secret that
   cannot be determined by either party alone.  The key exchange is
   combined with a signature with the host key to provide host
   authentication.  This key exchange method provides explicit server
   authentication as defined in Section 7.

   The following steps are used to exchange a key.  In this, C is the
   client; S is the server; p is a large safe prime; g is a generator
   for a subgroup of GF(p); q is the order of the subgroup; V_S is S's
   identification string; V_C is C's identification string; K_S is S's
   public host key; I_C is C's SSH_MSG_KEXINIT message and I_S is S's
   SSH_MSG_KEXINIT message that have been exchanged before this part
   begins.

   1. C generates a random number x (1 < x < q) and computes
      e = g^x mod p.  C sends e to S.

   2. S generates a random number y (0 < y < q) and computes
      f = g^y mod p.  S receives e.  It computes K = e^y mod p,
      H = hash(V_C || V_S || I_C || I_S || K_S || e || f || K)
      (these elements are encoded according to their types; see below),
      and signature s on H with its private host key.  S sends
      (K_S || f || s) to C.  The signing operation may involve a
      second hashing operation.

   3. C verifies that K_S really is the host key for S (e.g., using
      certificates or a local database).  C is also allowed to accept
      the key without verification; however, doing so will render the
      protocol insecure against active attacks (but may be desirable for
      practical reasons in the short term in many environments).  C then
      computes K = f^x mod p, H = hash(V_C || V_S || I_C || I_S || K_S
      || e || f || K), and verifies the signature s on H.

   Values of 'e' or 'f' that are not in the range [1, p-1] MUST NOT be
   sent or accepted by either side.  If this condition is violated, the
   key exchange fails.

   This is implemented with the following messages.  The hash algorithm
   for computing the exchange hash is defined by the method name, and is
   called HASH.  The public key algorithm for signing is negotiated with
   the SSH_MSG_KEXINIT messages.
-/
/- RFC text (verbatim):
RFC 8268 4:
      DH Public Key values MUST be checked and both conditions:

         1 < e < p-1

         1 < f < p-1

      MUST be true.  Values not within these bounds MUST NOT be sent or
      accepted by either side.  If either one of these conditions is
      violated, then the key exchange fails.
-/
/-- RFC 4253 section 8 as amended by RFC 8268 section 4 (the text above).
RFC 4253's own text, "the range [1, p-1]", included the endpoints in error. -/
def dhValueOk (G : DhGroup) (v : Int) : Bool := 1 < v && v < (G.p : Int) - 1

/- RFC text (verbatim):
RFC 4253 8:
   The Diffie-Hellman (DH) key exchange provides a shared secret that
   cannot be determined by either party alone.  The key exchange is
   combined with a signature with the host key to provide host
   authentication.  This key exchange method provides explicit server
   authentication as defined in Section 7.

   The following steps are used to exchange a key.  In this, C is the
   client; S is the server; p is a large safe prime; g is a generator
   for a subgroup of GF(p); q is the order of the subgroup; V_S is S's
   identification string; V_C is C's identification string; K_S is S's
   public host key; I_C is C's SSH_MSG_KEXINIT message and I_S is S's
   SSH_MSG_KEXINIT message that have been exchanged before this part
   begins.

   1. C generates a random number x (1 < x < q) and computes
      e = g^x mod p.  C sends e to S.

   2. S generates a random number y (0 < y < q) and computes
      f = g^y mod p.  S receives e.  It computes K = e^y mod p,
      H = hash(V_C || V_S || I_C || I_S || K_S || e || f || K)
      (these elements are encoded according to their types; see below),
      and signature s on H with its private host key.  S sends
      (K_S || f || s) to C.  The signing operation may involve a
      second hashing operation.

   3. C verifies that K_S really is the host key for S (e.g., using
      certificates or a local database).  C is also allowed to accept
      the key without verification; however, doing so will render the
      protocol insecure against active attacks (but may be desirable for
      practical reasons in the short term in many environments).  C then
      computes K = f^x mod p, H = hash(V_C || V_S || I_C || I_S || K_S
      || e || f || K), and verifies the signature s on H.

   Values of 'e' or 'f' that are not in the range [1, p-1] MUST NOT be
   sent or accepted by either side.  If this condition is violated, the
   key exchange fails.

   This is implemented with the following messages.  The hash algorithm
   for computing the exchange hash is defined by the method name, and is
   called HASH.  The public key algorithm for signing is negotiated with
   the SSH_MSG_KEXINIT messages.

RFC 8268 4:
      DH Public Key values MUST be checked and both conditions:
-/
/-- Step 1: "C generates a random number x (1 < x < q) and computes
e = g^x mod p." Step 2: "S generates a random number y (0 < y < q) and
computes f = g^y mod p ... K = e^y mod p". Step 3: "C then computes
K = f^x mod p". -/
def ClientDhOk (G : DhGroup) (x : Nat) (e : Int) : Prop :=
  1 < x ∧ x < G.q ∧ e = ((G.g ^ x % G.p : Nat) : Int) ∧ dhValueOk G e

/- RFC text (verbatim):
RFC 4253 8:
   The Diffie-Hellman (DH) key exchange provides a shared secret that
   cannot be determined by either party alone.  The key exchange is
   combined with a signature with the host key to provide host
   authentication.  This key exchange method provides explicit server
   authentication as defined in Section 7.

   The following steps are used to exchange a key.  In this, C is the
   client; S is the server; p is a large safe prime; g is a generator
   for a subgroup of GF(p); q is the order of the subgroup; V_S is S's
   identification string; V_C is C's identification string; K_S is S's
   public host key; I_C is C's SSH_MSG_KEXINIT message and I_S is S's
   SSH_MSG_KEXINIT message that have been exchanged before this part
   begins.

   1. C generates a random number x (1 < x < q) and computes
      e = g^x mod p.  C sends e to S.

   2. S generates a random number y (0 < y < q) and computes
      f = g^y mod p.  S receives e.  It computes K = e^y mod p,
      H = hash(V_C || V_S || I_C || I_S || K_S || e || f || K)
      (these elements are encoded according to their types; see below),
      and signature s on H with its private host key.  S sends
      (K_S || f || s) to C.  The signing operation may involve a
      second hashing operation.

   3. C verifies that K_S really is the host key for S (e.g., using
      certificates or a local database).  C is also allowed to accept
      the key without verification; however, doing so will render the
      protocol insecure against active attacks (but may be desirable for
      practical reasons in the short term in many environments).  C then
      computes K = f^x mod p, H = hash(V_C || V_S || I_C || I_S || K_S
      || e || f || K), and verifies the signature s on H.

   Values of 'e' or 'f' that are not in the range [1, p-1] MUST NOT be
   sent or accepted by either side.  If this condition is violated, the
   key exchange fails.

   This is implemented with the following messages.  The hash algorithm
   for computing the exchange hash is defined by the method name, and is
   called HASH.  The public key algorithm for signing is negotiated with
   the SSH_MSG_KEXINIT messages.

RFC 8268 4:
      DH Public Key values MUST be checked and both conditions:
-/
def ServerDhOk (G : DhGroup) (y : Nat) (e f : Int) (K : Int) : Prop :=
  0 < y ∧ y < G.q ∧ dhValueOk G e ∧ f = ((G.g ^ y % G.p : Nat) : Int) ∧ dhValueOk G f ∧
  K = ((e.toNat ^ y % G.p : Nat) : Int)

/- RFC text (verbatim):
RFC 4253 8:
   The Diffie-Hellman (DH) key exchange provides a shared secret that
   cannot be determined by either party alone.  The key exchange is
   combined with a signature with the host key to provide host
   authentication.  This key exchange method provides explicit server
   authentication as defined in Section 7.

   The following steps are used to exchange a key.  In this, C is the
   client; S is the server; p is a large safe prime; g is a generator
   for a subgroup of GF(p); q is the order of the subgroup; V_S is S's
   identification string; V_C is C's identification string; K_S is S's
   public host key; I_C is C's SSH_MSG_KEXINIT message and I_S is S's
   SSH_MSG_KEXINIT message that have been exchanged before this part
   begins.

   1. C generates a random number x (1 < x < q) and computes
      e = g^x mod p.  C sends e to S.

   2. S generates a random number y (0 < y < q) and computes
      f = g^y mod p.  S receives e.  It computes K = e^y mod p,
      H = hash(V_C || V_S || I_C || I_S || K_S || e || f || K)
      (these elements are encoded according to their types; see below),
      and signature s on H with its private host key.  S sends
      (K_S || f || s) to C.  The signing operation may involve a
      second hashing operation.

   3. C verifies that K_S really is the host key for S (e.g., using
      certificates or a local database).  C is also allowed to accept
      the key without verification; however, doing so will render the
      protocol insecure against active attacks (but may be desirable for
      practical reasons in the short term in many environments).  C then
      computes K = f^x mod p, H = hash(V_C || V_S || I_C || I_S || K_S
      || e || f || K), and verifies the signature s on H.

   Values of 'e' or 'f' that are not in the range [1, p-1] MUST NOT be
   sent or accepted by either side.  If this condition is violated, the
   key exchange fails.

   This is implemented with the following messages.  The hash algorithm
   for computing the exchange hash is defined by the method name, and is
   called HASH.  The public key algorithm for signing is negotiated with
   the SSH_MSG_KEXINIT messages.
-/
def ClientSharedSecret (G : DhGroup) (x : Nat) (f : Int) : Int := ((f.toNat ^ x % G.p : Nat) : Int)

/- RFC text (verbatim):
RFC 4253 8:
   The Diffie-Hellman (DH) key exchange provides a shared secret that
   cannot be determined by either party alone.  The key exchange is
   combined with a signature with the host key to provide host
   authentication.  This key exchange method provides explicit server
   authentication as defined in Section 7.

   The following steps are used to exchange a key.  In this, C is the
   client; S is the server; p is a large safe prime; g is a generator
   for a subgroup of GF(p); q is the order of the subgroup; V_S is S's
   identification string; V_C is C's identification string; K_S is S's
   public host key; I_C is C's SSH_MSG_KEXINIT message and I_S is S's
   SSH_MSG_KEXINIT message that have been exchanged before this part
   begins.

   1. C generates a random number x (1 < x < q) and computes
      e = g^x mod p.  C sends e to S.

   2. S generates a random number y (0 < y < q) and computes
      f = g^y mod p.  S receives e.  It computes K = e^y mod p,
      H = hash(V_C || V_S || I_C || I_S || K_S || e || f || K)
      (these elements are encoded according to their types; see below),
      and signature s on H with its private host key.  S sends
      (K_S || f || s) to C.  The signing operation may involve a
      second hashing operation.

   3. C verifies that K_S really is the host key for S (e.g., using
      certificates or a local database).  C is also allowed to accept
      the key without verification; however, doing so will render the
      protocol insecure against active attacks (but may be desirable for
      practical reasons in the short term in many environments).  C then
      computes K = f^x mod p, H = hash(V_C || V_S || I_C || I_S || K_S
      || e || f || K), and verifies the signature s on H.

   Values of 'e' or 'f' that are not in the range [1, p-1] MUST NOT be
   sent or accepted by either side.  If this condition is violated, the
   key exchange fails.

   This is implemented with the following messages.  The hash algorithm
   for computing the exchange hash is defined by the method name, and is
   called HASH.  The public key algorithm for signing is negotiated with
   the SSH_MSG_KEXINIT messages.

   The hash H is computed as the HASH hash of the concatenation of the
   following:

      string    V_C, the client's identification string (CR and LF
                excluded)
      string    V_S, the server's identification string (CR and LF
                excluded)
      string    I_C, the payload of the client's SSH_MSG_KEXINIT
      string    I_S, the payload of the server's SSH_MSG_KEXINIT
      string    K_S, the host key
      mpint     e, exchange value sent by the client
      mpint     f, exchange value sent by the server
      mpint     K, the shared secret
-/
/-- The exchange hash input: "string V_C, the client's identification string
(CR and LF excluded); string V_S; string I_C, the payload of the client's
SSH_MSG_KEXINIT; string I_S; string K_S, the host key; mpint e; mpint f;
mpint K". -/
def exchangeHashInput (vC vS iC iS kS : Bytes) (e f K : Int) : Bytes :=
  encStr vC ++ encStr vS ++ encStr iC ++ encStr iS ++ encStr kS ++
  encMpint e ++ encMpint f ++ encMpint K

/- RFC text (verbatim):
RFC 4253 8:
   The Diffie-Hellman (DH) key exchange provides a shared secret that
   cannot be determined by either party alone.  The key exchange is
   combined with a signature with the host key to provide host
   authentication.  This key exchange method provides explicit server
   authentication as defined in Section 7.

   The following steps are used to exchange a key.  In this, C is the
   client; S is the server; p is a large safe prime; g is a generator
   for a subgroup of GF(p); q is the order of the subgroup; V_S is S's
   identification string; V_C is C's identification string; K_S is S's
   public host key; I_C is C's SSH_MSG_KEXINIT message and I_S is S's
   SSH_MSG_KEXINIT message that have been exchanged before this part
   begins.

   1. C generates a random number x (1 < x < q) and computes
      e = g^x mod p.  C sends e to S.

   2. S generates a random number y (0 < y < q) and computes
      f = g^y mod p.  S receives e.  It computes K = e^y mod p,
      H = hash(V_C || V_S || I_C || I_S || K_S || e || f || K)
      (these elements are encoded according to their types; see below),
      and signature s on H with its private host key.  S sends
      (K_S || f || s) to C.  The signing operation may involve a
      second hashing operation.

   3. C verifies that K_S really is the host key for S (e.g., using
      certificates or a local database).  C is also allowed to accept
      the key without verification; however, doing so will render the
      protocol insecure against active attacks (but may be desirable for
      practical reasons in the short term in many environments).  C then
      computes K = f^x mod p, H = hash(V_C || V_S || I_C || I_S || K_S
      || e || f || K), and verifies the signature s on H.

   Values of 'e' or 'f' that are not in the range [1, p-1] MUST NOT be
   sent or accepted by either side.  If this condition is violated, the
   key exchange fails.

   This is implemented with the following messages.  The hash algorithm
   for computing the exchange hash is defined by the method name, and is
   called HASH.  The public key algorithm for signing is negotiated with
   the SSH_MSG_KEXINIT messages.

   The hash H is computed as the HASH hash of the concatenation of the
   following:

      string    V_C, the client's identification string (CR and LF
                excluded)
      string    V_S, the server's identification string (CR and LF
                excluded)
      string    I_C, the payload of the client's SSH_MSG_KEXINIT
      string    I_S, the payload of the server's SSH_MSG_KEXINIT
      string    K_S, the host key
      mpint     e, exchange value sent by the client
      mpint     f, exchange value sent by the server
      mpint     K, the shared secret
-/
/-- H = HASH(...), HASH being the method's hash (`DhGroup.hash`): SHA-1 for both
methods of §8.1 and §8.2, SHA-256 for "diffie-hellman-group14-sha256". -/
def exchangeHash (hash : Bytes → Bytes) (vC vS : Ident) (iC iS kS : Bytes) (e f K : Int) : Bytes :=
  hash (exchangeHashInput (identBody vC) (identBody vS) iC iS kS e f K)

/- RFC text (verbatim):
RFC 4253 8:
   The Diffie-Hellman (DH) key exchange provides a shared secret that
   cannot be determined by either party alone.  The key exchange is
   combined with a signature with the host key to provide host
   authentication.  This key exchange method provides explicit server
   authentication as defined in Section 7.

   The following steps are used to exchange a key.  In this, C is the
   client; S is the server; p is a large safe prime; g is a generator
   for a subgroup of GF(p); q is the order of the subgroup; V_S is S's
   identification string; V_C is C's identification string; K_S is S's
   public host key; I_C is C's SSH_MSG_KEXINIT message and I_S is S's
   SSH_MSG_KEXINIT message that have been exchanged before this part
   begins.

   1. C generates a random number x (1 < x < q) and computes
      e = g^x mod p.  C sends e to S.

   2. S generates a random number y (0 < y < q) and computes
      f = g^y mod p.  S receives e.  It computes K = e^y mod p,
      H = hash(V_C || V_S || I_C || I_S || K_S || e || f || K)
      (these elements are encoded according to their types; see below),
      and signature s on H with its private host key.  S sends
      (K_S || f || s) to C.  The signing operation may involve a
      second hashing operation.

   3. C verifies that K_S really is the host key for S (e.g., using
      certificates or a local database).  C is also allowed to accept
      the key without verification; however, doing so will render the
      protocol insecure against active attacks (but may be desirable for
      practical reasons in the short term in many environments).  C then
      computes K = f^x mod p, H = hash(V_C || V_S || I_C || I_S || K_S
      || e || f || K), and verifies the signature s on H.

   Values of 'e' or 'f' that are not in the range [1, p-1] MUST NOT be
   sent or accepted by either side.  If this condition is violated, the
   key exchange fails.

   This is implemented with the following messages.  The hash algorithm
   for computing the exchange hash is defined by the method name, and is
   called HASH.  The public key algorithm for signing is negotiated with
   the SSH_MSG_KEXINIT messages.

   The hash H is computed as the HASH hash of the concatenation of the
   following:

      string    V_C, the client's identification string (CR and LF
                excluded)
      string    V_S, the server's identification string (CR and LF
                excluded)
      string    I_C, the payload of the client's SSH_MSG_KEXINIT
      string    I_S, the payload of the server's SSH_MSG_KEXINIT
      string    K_S, the host key
      mpint     e, exchange value sent by the client
      mpint     f, exchange value sent by the server
      mpint     K, the shared secret

   The signature algorithm MUST be applied over H, not the original
   data.  Most signature algorithms include hashing and additional
   padding (e.g., "ssh-dss" specifies SHA-1 hashing).  In that case, the
   data is first hashed with HASH to compute H, and H is then hashed
   with SHA-1 as part of the signing operation.

RFC 8332 3:
   Since RSA keys are not dependent on the choice of hash function, the
   new public key algorithms reuse the "ssh-rsa" public key format as
   defined in [RFC4253]:

   The resulting signature is encoded as follows:

   The value for 'rsa_signature_blob' is encoded as a string that
   contains an octet string S (which is the output of RSASSA-PKCS1-v1_5)
   and that has the same length (in octets) as the RSA modulus.  When S
   contains leading zeros, there exist signers that will send a shorter
   encoding of S that omits them.  A verifier MAY accept shorter
   encodings of S with one or more leading zeros omitted.
-/
/-- Step 2 and the KEXDH_REPLY format: S "computes K = e^y mod p, H =
hash(V_C || V_S || I_C || I_S || K_S || e || f || K) ..., and signature s on
H with its private host key. S sends (K_S || f || s)". K_S is "S's public
host key", here `ownHostKey`, in the format of the negotiated host key
algorithm `hostKeyAlg`, and s is a §6.6 signature in that algorithm's format
which verifies under K_S (RFC 4253 §8: "The signature algorithm MUST be
applied over H, not the original data"), whichever group equation of RFC 8032 the verifier
checks (`SignatureSendOk`). HASH is the method's hash (`DhGroup.hash`).
`iC` and `iS` are the KEXINIT payloads exactly as exchanged, message number
byte included ("I_C, the payload of the client's SSH_MSG_KEXINIT"). `e` is
the received value and `y` the server's secret exponent. -/
def ServerKexdhReplyOk (P : Prims) (G : DhGroup) (vC vS : Ident) (iC iS : Bytes)
    (hostKeyAlg ownHostKey : Bytes) (e : Int) (y : Nat) : Msg → Prop
  | .kexdhReply kS f sig =>
    kS = ownHostKey ∧
    SignatureSendValid hostKeyAlg kS sig ∧
    ∃ K, ServerDhOk G y e f K ∧
      SignatureSendOk P hostKeyAlg kS sig (exchangeHash G.hash.run vC vS iC iS kS e f K)
  | _ => False

/- RFC text (verbatim):
RFC 4253 8:
   The Diffie-Hellman (DH) key exchange provides a shared secret that
   cannot be determined by either party alone.  The key exchange is
   combined with a signature with the host key to provide host
   authentication.  This key exchange method provides explicit server
   authentication as defined in Section 7.

   The following steps are used to exchange a key.  In this, C is the
   client; S is the server; p is a large safe prime; g is a generator
   for a subgroup of GF(p); q is the order of the subgroup; V_S is S's
   identification string; V_C is C's identification string; K_S is S's
   public host key; I_C is C's SSH_MSG_KEXINIT message and I_S is S's
   SSH_MSG_KEXINIT message that have been exchanged before this part
   begins.

   1. C generates a random number x (1 < x < q) and computes
      e = g^x mod p.  C sends e to S.

   2. S generates a random number y (0 < y < q) and computes
      f = g^y mod p.  S receives e.  It computes K = e^y mod p,
      H = hash(V_C || V_S || I_C || I_S || K_S || e || f || K)
      (these elements are encoded according to their types; see below),
      and signature s on H with its private host key.  S sends
      (K_S || f || s) to C.  The signing operation may involve a
      second hashing operation.

   3. C verifies that K_S really is the host key for S (e.g., using
      certificates or a local database).  C is also allowed to accept
      the key without verification; however, doing so will render the
      protocol insecure against active attacks (but may be desirable for
      practical reasons in the short term in many environments).  C then
      computes K = f^x mod p, H = hash(V_C || V_S || I_C || I_S || K_S
      || e || f || K), and verifies the signature s on H.

   Values of 'e' or 'f' that are not in the range [1, p-1] MUST NOT be
   sent or accepted by either side.  If this condition is violated, the
   key exchange fails.

   This is implemented with the following messages.  The hash algorithm
   for computing the exchange hash is defined by the method name, and is
   called HASH.  The public key algorithm for signing is negotiated with
   the SSH_MSG_KEXINIT messages.

RFC 8268 4:
      DH Public Key values MUST be checked and both conditions:
-/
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
    (exchangeHash G.hash.run vC vS iC iS kS e f (ClientSharedSecret G x f))

/-! ## RFC 4253 §7.2 key derivation -/

/-! ## Diffie-Hellman group exchange (RFC 4419, RFC 8270) -/

/- RFC text (verbatim):
RFC 4419 4:
     This document defines two new key exchange methods:
     "diffie-hellman-group-exchange-sha1" and
     "diffie-hellman-group-exchange-sha256".

RFC 4419 4.1:
     The "diffie-hellman-group-exchange-sha1" method specifies
     Diffie-Hellman Group and Key Exchange with SHA-1 [FIPS-180-2] as
     HASH.

RFC 4419 4.2:
     The "diffie-hellman-group-exchange-sha256" method specifies
     Diffie-Hellman Group and Key Exchange with SHA-256 [FIPS-180-2] as
     HASH.
-/
/-- The exchange hash of a group exchange method name. -/
def gexHashOf (kex : Bytes) : Option HashAlg :=
  if kex = nm "diffie-hellman-group-exchange-sha1" then some .sha1
  else if kex = nm "diffie-hellman-group-exchange-sha256" then some .sha256
  else none

/- RFC text (verbatim):
RFC 4419 3:
     First, the client sends:

RFC 4419 5:
     SSH_MSG_KEX_DH_GEX_REQUEST_OLD is used for backward compatibility.
     Instead of sending "min || n || max", the client only sends "n".  In
     addition, the hash is calculated using only "n" instead of "min || n
     || max".
-/
/-- The client's request: "min || n || max" (SSH_MSG_KEY_DH_GEX_REQUEST), or
"n" alone (SSH_MSG_KEX_DH_GEX_REQUEST_OLD). -/
inductive GexRequest where
  | old (n : UInt32)
  | sized (min n max : UInt32)
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 4419 5:
     SSH_MSG_KEX_DH_GEX_REQUEST_OLD is used for backward compatibility.
     Instead of sending "min || n || max", the client only sends "n".  In
     addition, the hash is calculated using only "n" instead of "min || n
     || max".

RFC 4419 3:
     The hash H is computed as the HASH hash of the concatenation of the
     following:
-/
/-- The request's part of the exchange hash: "uint32 min, uint32 n, uint32
max", or "only "n"" for the old request. -/
def GexRequest.hashFields : GexRequest → Bytes
  | .old n => encU32 n
  | .sized a n b => encU32 a ++ encU32 n ++ encU32 b

/- RFC text (verbatim):
RFC 4419 3:
     The hash H is computed as the HASH hash of the concatenation of the
     following:
-/
def gexExchangeHashInput (vC vS iC iS kS : Bytes) (r : GexRequest) (p g e f K : Int) : Bytes :=
  encStr vC ++ encStr vS ++ encStr iC ++ encStr iS ++ encStr kS ++ r.hashFields ++
  encMpint p ++ encMpint g ++ encMpint e ++ encMpint f ++ encMpint K

/-- H over the identification strings "CR and NL excluded". -/
def gexExchangeHash (hash : Bytes → Bytes) (vC vS : Ident) (iC iS kS : Bytes) (r : GexRequest)
    (p g e f K : Int) : Bytes :=
  hash (gexExchangeHashInput (identBody vC) (identBody vS) iC iS kS r p g e f K)

/- RFC text (verbatim):
RFC 4419 3:
     The server keeps a list of safe primes and corresponding generators
     that it can select from.  A prime p is safe if p = 2q + 1 and q is
     prime.  New primes can be generated in the background.
-/
/-- A prime, without a library: at least 2 and divisible only by 1 and itself. -/
def NatPrime (n : Nat) : Prop := 2 ≤ n ∧ ∀ d, d ∣ n → d = 1 ∨ d = n

/-- "A prime p is safe if p = 2q + 1 and q is prime." -/
def SafePrime (p : Nat) : Prop := NatPrime p ∧ NatPrime ((p - 1) / 2) ∧ p % 2 = 1

/- RFC text (verbatim):
RFC 4419 3:
     The client requests a modulus from the server indicating the
     preferred size.  In the following description (C is the client, S is
     the server, the modulus p is a large safe prime, and g is a generator
     for a subgroup of GF(p), min is the minimal size of p in bits that is
     acceptable to the client, n is the size of the modulus p in bits that
     the client would like to receive from the server, max is the maximal
     size of p in bits that the client can accept, V_S is S's version
     string, V_C is C's version string, K_S is S's public host key, I_C is
     C's KEXINIT message, and I_S is S's KEXINIT message that has been
     exchanged before this part begins):

RFC 4419 3:
     2.  S finds a group that best matches the client's request, and sends
         "p || g" to C.

RFC 4419 3:
     The server responds with
       byte    SSH_MSG_KEX_DH_GEX_GROUP
       mpint   p, safe prime
       mpint   g, generator for subgroup in GF(p)
-/
/-- The server's SSH_MSG_KEX_DH_GEX_GROUP: "p, safe prime", "g, generator for
subgroup in GF(p)". The choice of g (lower case "should", RFC 4419 §3) and how
well the group "best matches the client's request" are in `SshRecommended`
(`GexGeneratorOk`, `GexGroupSizeOk`). -/
def ServerGexGroupOk (p _g : Int) : Prop :=
  0 < p ∧ SafePrime p.toNat

/- RFC text (verbatim):
RFC 4419 3:
     Either side MUST NOT send or accept e or f values that are not in the
     range [1, p-1].  If this condition is violated, the key exchange
     fails.  To prevent confinement attacks, they MUST accept the shared
     secret K only if 1 < K < p - 1.
-/
/-- "Either side MUST NOT send or accept e or f values that are not in the
range [1, p-1]." -/
def gexValueOk (p v : Int) : Bool := 1 ≤ v && v ≤ p - 1

/-- "they MUST accept the shared secret K only if 1 < K < p - 1". -/
def gexSecretOk (p K : Int) : Bool := 1 < K && K < p - 1

/- RFC text (verbatim):
RFC 4419 3:
     3.  C generates a random number x, where 1 < x < (p-1)/2.  It
         computes e = g^x mod p, and sends "e" to S.

RFC 4419 3:
     The client responds with:
-/
/-- The client's KEX_DH_GEX_INIT for group (p, g): "C generates a random
number x, where 1 < x < (p-1)/2. It computes e = g^x mod p". -/
def ClientGexOk (p g : Int) (x : Nat) (e : Int) : Prop :=
  1 < x ∧ x < (p.toNat - 1) / 2 ∧ e = ((g.toNat ^ x % p.toNat : Nat) : Int) ∧ gexValueOk p e = true

/- RFC text (verbatim):
RFC 4419 3:
     4.  S generates a random number y, where 0 < y < (p-1)/2, and
         computes f = g^y mod p.  S receives "e".  It computes K = e^y mod
         p, H = hash(V_C || V_S || I_C || I_S || K_S || min || n || max ||
         p || g || e || f || K) (these elements are encoded according to
         their types; see below), and signature s on H with its private
         host key.  S sends "K_S || f || s" to C.  The signing operation
         may involve a second hashing operation.

RFC 4419 3:
       byte    SSH_MSG_KEX_DH_GEX_REPLY
       string  server public host key and certificates (K_S)
       mpint   f
       string  signature of H

RFC 4253 8:
     The signature algorithm MUST be applied over H, not the original
     data.  Most signature algorithms include hashing and additional
     padding (e.g., "ssh-dss" specifies SHA-1 hashing).  In that case, the
     data is first hashed with HASH to compute H, and H is then hashed
     with SHA-1 as part of the signing operation.
-/
/-- The server's KEX_DH_GEX_REPLY to e, for its request r and group (p, g)
and its exponent y: "S generates a random number y, where 0 < y < (p-1)/2,
and computes f = g^y mod p. S receives "e". It computes K = e^y mod p, H =
hash(V_C || V_S || I_C || I_S || K_S || min || n || max || p || g || e || f
|| K) ... and signature s on H with its private host key. S sends "K_S || f
|| s" to C." -/
def ServerGexReplyOk (P : Prims) (hash : HashAlg) (vC vS : Ident) (iC iS : Bytes) (r : GexRequest)
    (p g : Int) (hostKeyAlg ownHostKey : Bytes) (e : Int) (y : Nat) : Msg → Prop
  | .kexGexReply kS f sig =>
    kS = ownHostKey ∧ SignatureSendValid hostKeyAlg kS sig ∧
    0 < y ∧ y < (p.toNat - 1) / 2 ∧ gexValueOk p e = true ∧
    f = ((g.toNat ^ y % p.toNat : Nat) : Int) ∧ gexValueOk p f = true ∧
    ∃ K, K = ((e.toNat ^ y % p.toNat : Nat) : Int) ∧ gexSecretOk p K = true ∧
      SignatureSendOk P hostKeyAlg kS sig (gexExchangeHash hash.run vC vS iC iS kS r p g e f K)
  | _ => False

/- RFC text (verbatim):
RFC 4419 3:
     5.  C verifies that K_S really is the host key for S (e.g., using
         certificates or a local database to obtain the public key).  C is
         also allowed to accept the key without verification; however,
         doing so will render the protocol insecure against active attacks
         (but may be desirable for practical reasons in the short term in
         many environments).  C then computes K = f^x mod p, H = hash(V_C
         || V_S || I_C || I_S || K_S || min || n || max || p || g || e ||
         f || K), and verifies the signature s on H.

RFC 4419 3:
     Either side MUST NOT send or accept e or f values that are not in the
     range [1, p-1].  If this condition is violated, the key exchange
     fails.  To prevent confinement attacks, they MUST accept the shared
     secret K only if 1 < K < p - 1.
-/
/-- The client accepts a KEX_DH_GEX_REPLY: f in range, K = f^x mod p in
(1, p-1), the host key accepted, and the signature on H valid. -/
def ClientAcceptsGexReply (P : Prims) (hostKeyTrusted : Bytes → Bool) (hash : HashAlg)
    (vC vS : Ident) (iC iS hostKeyAlg : Bytes) (r : GexRequest) (p g : Int) (x : Nat) (e : Int)
    (kS : Bytes) (f : Int) (sig : Bytes) : Prop :=
  gexValueOk p f = true ∧ hostKeyTrusted kS = true ∧
  gexSecretOk p ((f.toNat ^ x % p.toNat : Nat) : Int) = true ∧
  SignatureVerifies P hostKeyAlg kS sig
    (gexExchangeHash hash.run vC vS iC iS kS r p g e f ((f.toNat ^ x % p.toNat : Nat) : Int))

/- States no RFC rule: checks of `gexHashOf` and `SafePrime`. -/
example : gexHashOf (nm "diffie-hellman-group-exchange-sha256") = some .sha256 ∧
    gexHashOf (nm "diffie-hellman-group14-sha256") = none := by decide

/-! ## ECDH key exchange (RFC 5656 §4, RFC 8731 §3) -/

/- RFC text (verbatim):
RFC 5656 6.3:
     The Elliptic Curve Diffie-Hellman (ECDH) key exchange is defined by a
     family of method names.  Each method name is the concatenation of the
     string "ecdh-sha2-" with the elliptic curve domain parameter
     identifier as defined in Section 6.1.  A list of the required and
     recommended curves and their OIDs can be found in Section 10.

RFC 5656 10.1:
     *  For these three REQUIRED curves, the elliptic curve domain
        parameter identifier is the string in the first column of the
        table, the NIST name of the curve.  (See Section 6.1.)

RFC 8731 3:
     The method names registered by this document are "curve25519-sha256"
     and "curve448-sha512".
-/
/-- The curve of an ECDH key exchange method name. -/
def ecdhCurveOf (kex : Bytes) : Option EcdhCurve :=
  if kex = nm "ecdh-sha2-nistp256" then some .nistp256
  else if kex = nm "ecdh-sha2-nistp384" then some .nistp384
  else if kex = nm "ecdh-sha2-nistp521" then some .nistp521
  else if kex = nm "curve25519-sha256" then some .curve25519
  else if kex = nm "curve448-sha512" then some .curve448
  else none

/- RFC text (verbatim):
RFC 5656 6.2.1:
                      +----------------+----------------+
                      |   Curve Size   | Hash Algorithm |
                      +----------------+----------------+
                      |    b <= 256    |     SHA-256    |
                      |                |                |
                      | 256 < b <= 384 |     SHA-384    |
                      |                |                |
                      |     384 < b    |     SHA-512    |
                      +----------------+----------------+

RFC 5656 6.3:
     The hashing algorithm defined by this family of method names is the
     SHA2 family of hashing algorithms [FIPS-180-3].  The hashing
     algorithm is defined in the method name to allow room for other
     algorithms to be defined in future documents.  The algorithm from the
     SHA2 family that will be used is chosen based on the size of the
     named curve specified in the method name according to the table in
     Section 6.2.1.

RFC 8731 3:
     The hash used is SHA-256 for "curve25519-sha256" and SHA-512 for
     "curve448-sha512".
-/
/-- The exchange hash of each curve's method: nistp256 is 256 bits, nistp384
384 and nistp521 521. -/
def EcdhCurve.hash : EcdhCurve → HashAlg
  | .nistp256 => .sha256
  | .nistp384 => .sha384
  | .nistp521 => .sha512
  | .curve25519 => .sha256
  | .curve448 => .sha512

/- RFC text (verbatim):
RFC 5656 4:
     The primitive used for shared key generation is ECDH with cofactor
     multiplication, the full specification of which can be found in
     Section 3.3.2 of [SEC1].  The algorithm for key pair generation can
     be found in Section 3.2.1 of [SEC1].

RFC 5656 3.1:
     The algorithm for ECC key generation can be found in Section 3.2 of
     [SEC1].  Given some elliptic curve domain parameters, an ECC key pair
     can be generated containing a private key (an integer d), and a
     public key (an elliptic curve point Q).

RFC 8731 3:
     The methods are based on Curve25519 and Curve448 scalar
     multiplication, as described in [RFC7748].  Private and public keys
     are generated as described therein.  Public keys are defined as
     strings of 32 bytes for Curve25519 and 56 bytes for Curve448.
-/
/-- A private key: an integer d in [1, n-1] for a NIST curve (SEC 1
§3.2.1); the integer of 32 / 56 random bytes for Curve25519 / Curve448 (RFC
7748 §6.1, §6.2). -/
def ecdhPrivateOk (P : Prims) (C : EcdhCurve) (d : Nat) : Prop :=
  match C.publicLen with
  | some n => d < 2 ^ (8 * n)
  | none => 1 ≤ d ∧ d < P.ecdhOrder C

/- RFC text (verbatim):
RFC 5656 4:
     All elliptic curve public keys MUST be validated after they are
     received.  An example of a validation algorithm can be found in
     Section 3.2.2 of [SEC1].  If a key fails validation, the key exchange
     MUST fail.

RFC 8731 3:
     The key-agreement schemes "curve25519-sha256" and "curve448-sha512"
     perform the Diffie-Hellman protocol using the functions X25519 and
     X448, respectively.  Implementations SHOULD compute these functions
     using the algorithms described in [RFC7748].  When they do so,
     implementations MUST check whether the computed Diffie-Hellman shared
     secret is the all-zero value and abort if so, as described in
     Section 6 of [RFC7748].  Alternative implementations of these
     functions SHOULD abort when either the client or the server input
     forces the shared secret to one of a small set of values, as
     described in Sections 6 and 7 of [RFC7748].  Clients and servers MUST
     also abort if the length of the received public keys are not the
     expected lengths.  An abort for these purposes is defined as a
     disconnect (SSH_MSG_DISCONNECT) of the session and SHOULD use the
     SSH_DISCONNECT_KEY_EXCHANGE_FAILED reason for the message
     [IANA-REASON].  No further validation is required beyond what is
     described in [RFC7748].  The derived shared secret is 32 bytes when
     "curve25519-sha256" is used and 56 bytes when "curve448-sha512" is
     used.  The encodings of all values are defined in [RFC7748].  The
     hash used is SHA-256 for "curve25519-sha256" and SHA-512 for
     "curve448-sha512".
-/
/-- A received public key passes validation: a NIST curve point that SEC 1
§3.2.2 validates; for Curve25519 / Curve448 a string of the expected
length. -/
def ecdhKeyValid (P : Prims) (C : EcdhCurve) (q : Bytes) : Bool :=
  match C.publicLen with
  | some n => q.length == n
  | none => P.ecdhPointValid C q

/- RFC text (verbatim):
RFC 5656 4:
     The elliptic curve public keys (points) that must be transmitted are
     encoded into octet strings before they are transmitted.  The
     transformation between elliptic curve points and octet strings is
     specified in Sections 2.3.3 and 2.3.4 of [SEC1]; point compression
     MAY be used.  The output of shared key generation is a field element
     xp.  The SSH framework requires that the shared key be an integer.
     The conversion between a field element and an integer is specified in
     Section 2.3.9 of [SEC1].

RFC 8731 3.1:
     The shared secret, K, is defined in [RFC4253] and [RFC5656] as an
     integer encoded as a multiple precision integer (mpint).
     Curve25519/448 outputs a binary string X, which is the 32- or 56-byte
     point obtained by scalar multiplication of the other side's public
     key and the local private key scalar.  The 32 or 56 bytes of X are
     converted into K by interpreting the octets as an unsigned fixed-
     length integer encoded in network byte order.

RFC 8731 3:
     The key-agreement schemes "curve25519-sha256" and "curve448-sha512"
     perform the Diffie-Hellman protocol using the functions X25519 and
     X448, respectively.  Implementations SHOULD compute these functions
     using the algorithms described in [RFC7748].  When they do so,
     implementations MUST check whether the computed Diffie-Hellman shared
     secret is the all-zero value and abort if so, as described in
     Section 6 of [RFC7748].  Alternative implementations of these
     functions SHOULD abort when either the client or the server input
     forces the shared secret to one of a small set of values, as
     described in Sections 6 and 7 of [RFC7748].  Clients and servers MUST
     also abort if the length of the received public keys are not the
     expected lengths.  An abort for these purposes is defined as a
     disconnect (SSH_MSG_DISCONNECT) of the session and SHOULD use the
     SSH_DISCONNECT_KEY_EXCHANGE_FAILED reason for the message
     [IANA-REASON].  No further validation is required beyond what is
     described in [RFC7748].  The derived shared secret is 32 bytes when
     "curve25519-sha256" is used and 56 bytes when "curve448-sha512" is
     used.  The encodings of all values are defined in [RFC7748].  The
     hash used is SHA-256 for "curve25519-sha256" and SHA-512 for
     "curve448-sha512".
-/
/-- The shared secret K of private key d and the peer's public key q, or
none when the key exchange fails: the peer key fails validation, the ECDH
primitive gives no field element, or (Curve25519 / Curve448) X is all zero.
K is the octets read as an unsigned big-endian integer (SEC 1 §2.3.9 for the
field element; RFC 8731 §3.1 for X). -/
def ecdhSecret (P : Prims) (C : EcdhCurve) (d : Nat) (q : Bytes) : Option Int :=
  if ecdhKeyValid P C q = false then none
  else match P.ecdhShared C d q with
    | none => none
    | some x =>
      if C.publicLen.isSome && x.all (· == 0) then none else some (beVal x : Int)

/- RFC text (verbatim):
RFC 5656 4:
     The exchange hash H is computed as the hash of the concatenation of
     the following.

        string   V_C, client's identification string (CR and LF excluded)
        string   V_S, server's identification string (CR and LF excluded)
        string   I_C, payload of the client's SSH_MSG_KEXINIT
        string   I_S, payload of the server's SSH_MSG_KEXINIT
        string   K_S, server's public host key
        string   Q_C, client's ephemeral public key octet string
        string   Q_S, server's ephemeral public key octet string
        mpint    K,   shared secret

RFC 8731 3:
     The protocol flow, the SSH_MSG_KEX_ECDH_INIT and
     SSH_MSG_KEX_ECDH_REPLY messages, and the structure of the exchange
     hash are identical to Section 4 of [RFC5656].
-/
def ecdhExchangeHashInput (vC vS iC iS kS qC qS : Bytes) (K : Int) : Bytes :=
  encStr vC ++ encStr vS ++ encStr iC ++ encStr iS ++ encStr kS ++
  encStr qC ++ encStr qS ++ encMpint K

/- RFC text (verbatim): the RFC 5656 4 exchange hash above
`ecdhExchangeHashInput`; V_C and V_S are the identification strings "CR and
LF excluded". -/
def ecdhExchangeHash (hash : Bytes → Bytes) (vC vS : Ident) (iC iS kS qC qS : Bytes) (K : Int) :
    Bytes :=
  hash (ecdhExchangeHashInput (identBody vC) (identBody vS) iC iS kS qC qS K)

/- RFC text (verbatim):
RFC 5656 4:
     The following is an overview of the key exchange process:

        Client                                                Server
        ------                                                ------
        Generate ephemeral key pair.
        SSH_MSG_KEX_ECDH_INIT  -------------->

                                        Verify received key is valid.
                                         Generate ephemeral key pair.
                                               Compute shared secret.
                                     Generate and sign exchange hash.
                               <------------- SSH_MSG_KEX_ECDH_REPLY

        Verify received key is valid.
        *Verify host key belongs to server.
        Compute shared secret.
        Generate exchange hash.
        Verify server's signature.

RFC 5656 4:
     The client sends:

        byte     SSH_MSG_KEX_ECDH_INIT
        string   Q_C, client's ephemeral public key octet string
-/
/-- The client's ephemeral key pair: private key d, and Q_C the encoding of
its public key. -/
def ClientEcdhOk (P : Prims) (C : EcdhCurve) (d : Nat) (qC : Bytes) : Prop :=
  ecdhPrivateOk P C d ∧ P.ecdhPublicOk C d qC = true

/- RFC text (verbatim):
RFC 5656 4:
     The server responds with:

        byte     SSH_MSG_KEX_ECDH_REPLY
        string   K_S, server's public host key
        string   Q_S, server's ephemeral public key octet string
        string   the signature on the exchange hash

RFC 5656 4:
     The Elliptic Curve Diffie-Hellman (ECDH) key exchange method
     generates a shared secret from an ephemeral local elliptic curve
     private key and ephemeral remote elliptic curve public key.  This key
     exchange method provides explicit server authentication as defined in
     [RFC4253] using a signature on the exchange hash.  Every compliant
     SSH ECC implementation MUST implement ECDH key exchange.

RFC 4253 8:
     The signature algorithm MUST be applied over H, not the original
     data.  Most signature algorithms include hashing and additional
     padding (e.g., "ssh-dss" specifies SHA-1 hashing).  In that case, the
     data is first hashed with HASH to compute H, and H is then hashed
     with SHA-1 as part of the signing operation.
-/
/-- The server's KEX_ECDH_REPLY to Q_C, with its ephemeral private key d:
Q_C passed validation and gives a shared secret K (RFC 5656 §4: "Verify
received key is valid", "Compute shared secret"); K_S is its host key for the negotiated
algorithm; Q_S encodes the public key of d; the signature is on
H = hash(V_C || V_S || I_C || I_S || K_S || Q_C || Q_S || K), at the length
RFC 8332 §3 requires. -/
def ServerEcdhReplyOk (P : Prims) (C : EcdhCurve) (vC vS : Ident) (iC iS : Bytes)
    (hostKeyAlg ownHostKey qC : Bytes) (d : Nat) : Msg → Prop
  | .kexEcdhReply kS qS sig =>
    kS = ownHostKey ∧ ecdhPrivateOk P C d ∧ P.ecdhPublicOk C d qS = true ∧
    SignatureSendValid hostKeyAlg kS sig ∧
    ∃ K, ecdhSecret P C d qC = some K ∧
      SignatureSendOk P hostKeyAlg kS sig (ecdhExchangeHash C.hash.run vC vS iC iS kS qC qS K)
  | _ => False

/- RFC text (verbatim):
RFC 5656 4:
     The following is an overview of the key exchange process:

        Client                                                Server
        ------                                                ------
        Generate ephemeral key pair.
        SSH_MSG_KEX_ECDH_INIT  -------------->

                                        Verify received key is valid.
                                         Generate ephemeral key pair.
                                               Compute shared secret.
                                     Generate and sign exchange hash.
                               <------------- SSH_MSG_KEX_ECDH_REPLY

        Verify received key is valid.
        *Verify host key belongs to server.
        Compute shared secret.
        Generate exchange hash.
        Verify server's signature.

RFC 5656 4:
        *  It is RECOMMENDED that the client verify that the host key sent
           is the server's host key (for example, using a local database).
           The client MAY accept the host key without verification, but
           doing so will render the protocol insecure against active
           attacks; see the discussion in Section 4.1 of [RFC4251].
-/
/-- The client accepts a KEX_ECDH_REPLY (K_S, Q_S, signature) for its
private key d and Q_C: Q_S passes validation and gives a shared secret K,
the host key is accepted (`hostKeyTrusted`, the client's verification or
its choice to accept without it), and the signature verifies on H. -/
def ClientAcceptsEcdhReply (P : Prims) (hostKeyTrusted : Bytes → Bool) (C : EcdhCurve)
    (vC vS : Ident) (iC iS hostKeyAlg : Bytes) (d : Nat) (qC kS qS sig : Bytes) : Prop :=
  hostKeyTrusted kS = true ∧
  ∃ K, ecdhSecret P C d qS = some K ∧
    SignatureVerifies P hostKeyAlg kS sig (ecdhExchangeHash C.hash.run vC vS iC iS kS qC qS K)

/- States no RFC rule: checks of `ecdhCurveOf` and of the X25519 length rule. -/
example : ecdhCurveOf (nm "curve25519-sha256") = some .curve25519 ∧
    ecdhCurveOf (nm "ecdh-sha2-nistp384") = some .nistp384 ∧
    ecdhCurveOf (nm "curve25519-sha256@libssh.org") = none := by decide
example (P : Prims) : ecdhKeyValid P .curve25519 (List.replicate 31 1) = false := rfl

/- RFC text (verbatim):
RFC 4253 7.2:
   The key exchange produces two values: a shared secret K, and an
   exchange hash H.  Encryption and authentication keys are derived from
   these.  The exchange hash H from the first key exchange is
   additionally used as the session identifier, which is a unique
   identifier for this connection.  It is used by authentication methods
   as a part of the data that is signed as a proof of possession of a
   private key.  Once computed, the session identifier is not changed,
   even if keys are later re-exchanged.

   Each key exchange method specifies a hash function that is used in
   the key exchange.  The same hash algorithm MUST be used in key
   derivation.  Here, we'll call it HASH.

   o  Initial IV client to server: HASH(K || H || "A" || session_id)
      (Here K is encoded as mpint and "A" as byte and session_id as raw
      data.  "A" means the single character A, ASCII 65).

   Key data MUST be taken from the beginning of the hash output.  As
   many bytes as needed are taken from the beginning of the hash value.
   If the key length needed is longer than the output of the HASH, the
   key is extended by computing HASH of the concatenation of K and H and
   the entire key so far, and appending the resulting bytes (as many as
   HASH generates) to the key.  This process is repeated until enough
   key material is available; the key is taken from the beginning of
   this value.  In other words:

      K1 = HASH(K || H || X || session_id)   (X is e.g., "A")
      K2 = HASH(K || H || K1)
      K3 = HASH(K || H || K1 || K2)
      ...
      key = K1 || K2 || K3 || ...
-/
/-- Kn+1 = HASH(K || H || K1 || ... || Kn), "K is encoded as mpint". -/
def extendKey (hash : Bytes → Bytes) (K : Int) (H : Bytes) (need : Nat) : Nat → Bytes → Bytes
  | 0, acc => acc
  | fuel + 1, acc =>
    if need ≤ acc.length then acc
    else extendKey hash K H need fuel (acc ++ hash (encMpint K ++ H ++ acc))

/- RFC text (verbatim):
RFC 4253 7.2:
   The key exchange produces two values: a shared secret K, and an
   exchange hash H.  Encryption and authentication keys are derived from
   these.  The exchange hash H from the first key exchange is
   additionally used as the session identifier, which is a unique
   identifier for this connection.  It is used by authentication methods
   as a part of the data that is signed as a proof of possession of a
   private key.  Once computed, the session identifier is not changed,
   even if keys are later re-exchanged.

   Each key exchange method specifies a hash function that is used in
   the key exchange.  The same hash algorithm MUST be used in key
   derivation.  Here, we'll call it HASH.

   o  Initial IV client to server: HASH(K || H || "A" || session_id)
      (Here K is encoded as mpint and "A" as byte and session_id as raw
      data.  "A" means the single character A, ASCII 65).

   Key data MUST be taken from the beginning of the hash output.  As
   many bytes as needed are taken from the beginning of the hash value.
   If the key length needed is longer than the output of the HASH, the
   key is extended by computing HASH of the concatenation of K and H and
   the entire key so far, and appending the resulting bytes (as many as
   HASH generates) to the key.  This process is repeated until enough
   key material is available; the key is taken from the beginning of
   this value.  In other words:

      K1 = HASH(K || H || X || session_id)   (X is e.g., "A")
      K2 = HASH(K || H || K1)
      K3 = HASH(K || H || K1 || K2)
      ...
      key = K1 || K2 || K3 || ...
-/
/-- K1 = HASH(K || H || X || session_id), "K is encoded as mpint and 'A' as
byte and session_id as raw data"; "Key data MUST be taken from the beginning
of the hash output." -/
def deriveKey (hash : Bytes → Bytes) (K : Int) (H : Bytes) (X : UInt8) (sid : Bytes) (need : Nat) : Bytes :=
  (extendKey hash K H need need (hash (encMpint K ++ H ++ [X] ++ sid))).take need

/- RFC text (verbatim):
RFC 4253 7.2:
   o  Initial IV client to server: HASH(K || H || "A" || session_id)
-/
/-- The six keys: "A" IV c→s, "B" IV s→c, "C" key c→s, "D" key s→c, "E"
integrity c→s, "F" integrity s→c. -/
def ivC2S := (65 : UInt8)
/- RFC text (verbatim):
RFC 4253 7.2:
   o  Initial IV server to client: HASH(K || H || "B" || session_id)
-/
def ivS2C := (66 : UInt8)
/- RFC text (verbatim):
RFC 4253 7.2:
   o  Encryption key client to server: HASH(K || H || "C" || session_id)
-/
def encKeyC2S := (67 : UInt8)
/- RFC text (verbatim):
RFC 4253 7.2:
   o  Encryption key server to client: HASH(K || H || "D" || session_id)
-/
def encKeyS2C := (68 : UInt8)
/- RFC text (verbatim):
RFC 4253 7.2:
   o  Integrity key client to server: HASH(K || H || "E" || session_id)
-/
def macKeyC2S := (69 : UInt8)
/- RFC text (verbatim):
RFC 4253 7.2:
   o  Integrity key server to client: HASH(K || H || "F" || session_id)
-/
def macKeyS2C := (70 : UInt8)

/-! ## RFC 4253 §6.2-§6.4, §7.2, §7.3: algorithms, keys and key epochs -/

/- RFC text (verbatim):
RFC 4253 6.3:
   An encryption algorithm and a key will be negotiated during the key
   exchange.  When encryption is in effect, the packet length, padding
   length, payload, and padding fields of each packet MUST be encrypted
   with the given algorithm.

   The following ciphers are currently defined:

      3des-cbc         REQUIRED          three-key 3DES in CBC mode
      blowfish-cbc     OPTIONAL          Blowfish in CBC mode
      twofish256-cbc   OPTIONAL          Twofish in CBC mode,
                                         with a 256-bit key
      twofish-cbc      OPTIONAL          alias for "twofish256-cbc"
                                         (this is being retained
                                         for historical reasons)
      twofish192-cbc   OPTIONAL          Twofish with a 192-bit key
      twofish128-cbc   OPTIONAL          Twofish with a 128-bit key
      aes256-cbc       OPTIONAL          AES in CBC mode,
                                         with a 256-bit key
      aes192-cbc       OPTIONAL          AES with a 192-bit key
      aes128-cbc       RECOMMENDED       AES with a 128-bit key
      serpent256-cbc   OPTIONAL          Serpent in CBC mode, with
                                         a 256-bit key
      serpent192-cbc   OPTIONAL          Serpent with a 192-bit key
      serpent128-cbc   OPTIONAL          Serpent with a 128-bit key
      arcfour          OPTIONAL          the ARCFOUR stream cipher
                                         with a 128-bit key
      idea-cbc         OPTIONAL          IDEA in CBC mode
      cast128-cbc      OPTIONAL          CAST-128 in CBC mode
      none             OPTIONAL          no encryption; NOT RECOMMENDED

   The "3des-cbc" cipher is three-key triple-DES (encrypt-decrypt-
   encrypt), where the first 8 bytes of the key are used for the first
   encryption, the next 8 bytes for the decryption, and the following 8
   bytes for the final encryption.  This requires 24 bytes of key data
   (of which 168 bits are actually used).  To implement CBC mode, outer
   chaining MUST be used (i.e., there is only one initialization
   vector).  This is a block cipher with 8-byte blocks.  This algorithm
   is defined in [FIPS-46-3].  Note that since this algorithm only has
   an effective key length of 112 bits ([SCHNEIER]), it does not meet
   the specifications that SSH encryption algorithms should use keys of
   128 bits or more.  However, this algorithm is still REQUIRED for
   historical reasons; essentially, all known implementations at the
   time of this writing support this algorithm, and it is commonly used
   because it is the fundamental interoperable algorithm.  At some
   future time, it is expected that another algorithm, one with better
   strength, will become so prevalent and ubiquitous that the use of
   "3des-cbc" will be deprecated by another STANDARDS ACTION.

   The "blowfish-cbc" cipher is Blowfish in CBC mode, with 128-bit keys
   [SCHNEIER].  This is a block cipher with 8-byte blocks.

   The "twofish-cbc" or "twofish256-cbc" cipher is Twofish in CBC mode,
   with 256-bit keys as described [TWOFISH].  This is a block cipher
   with 16-byte blocks.

   The "twofish192-cbc" cipher is the same as above, but with a 192-bit
   key.

   The "twofish128-cbc" cipher is the same as above, but with a 128-bit
   key.

   The "aes256-cbc" cipher is AES (Advanced Encryption Standard)
   [FIPS-197], in CBC mode.  This version uses a 256-bit key.

   The "aes192-cbc" cipher is the same as above, but with a 192-bit key.

   The "aes128-cbc" cipher is the same as above, but with a 128-bit key.

   The "serpent256-cbc" cipher in CBC mode, with a 256-bit key as
   described in the Serpent AES submission.

   The "serpent192-cbc" cipher is the same as above, but with a 192-bit
   key.

   The "serpent128-cbc" cipher is the same as above, but with a 128-bit
   key.

   The "arcfour" cipher is the Arcfour stream cipher with 128-bit keys.
   The Arcfour cipher is believed to be compatible with the RC4 cipher
   [SCHNEIER].  Arcfour (and RC4) has problems with weak keys, and
   should be used with caution.

   The "idea-cbc" cipher is the IDEA cipher in CBC mode [SCHNEIER].

   The "cast128-cbc" cipher is the CAST-128 cipher in CBC mode with a
   128-bit key [RFC2144].

   The "none" algorithm specifies that no encryption is to be done.
   Note that this method provides no confidentiality protection, and it
   is NOT RECOMMENDED.  Some functionality (e.g., password
   authentication) may be disabled for security reasons if this cipher
   is chosen.

RFC 4344 4:
   This document describes the following new methods:

   The label <cipher>-ctr indicates that the block cipher <cipher> is to
   be used in "stateful-decryption counter" (SDCTR) mode.  Let L be the
   block length of <cipher> in bits.  In stateful-decryption counter
   mode, both the sender and the receiver maintain an internal L-bit
   counter X.  The initial value of X should be the initial IV (as
   computed in Section 7.2 of [RFC4253]) interpreted as an L-bit
   unsigned integer in network-byte-order.  If X=(2**L)-1, then
   "increment X" has the traditional semantics of "set X to 0."  We use
   the notation <X> to mean "convert X to an L-bit string in network-
   byte-order."  Naturally, implementations may differ in how the
   internal value X is stored.  For example, implementations may store X
   as multiple unsigned 32-bit counters.

   To encrypt a packet P=P1||P2||...||Pn (where P1, P2, ..., Pn are each
   blocks of length L), the encryptor first encrypts <X> with <cipher>
   to obtain a block B1.  The block B1 is then XORed with P1 to generate
   the ciphertext block C1.  The counter X is then incremented, and the
   process is repeated for each subsequent block in order to generate
   the entire ciphertext C=C1||C2||...||Cn corresponding to the packet
   P.  Note that the counter X is not included in the ciphertext.  Also
   note that the keystream can be pre-computed and that encryption is
   parallelizable.

   To decrypt a ciphertext C=C1||C2||...||Cn, the decryptor (who also
   maintains its own copy of X) first encrypts its copy of <X> with
   <cipher> to generate a block B1 and then XORs B1 to C1 to get P1.
   The decryptor then increments its copy of the counter X and repeats
   the above process for each block to obtain the plaintext packet
   P=P1||P2||...||Pn.  As before, the keystream can be pre-computed, and
   decryption is parallelizable.

   The "aes128-ctr" method uses AES (the Advanced Encryption Standard,
   formerly Rijndael) with 128-bit keys [AES].  The block size is 16
   bytes.

   The "aes192-ctr" method uses AES with 192-bit keys.

   The "aes256-ctr" method uses AES with 256-bit keys.

   The "3des-ctr" method uses three-key triple-DES (encrypt-decrypt-
   encrypt), where the first 8 bytes of the key are used for the first
   encryption, the next 8 bytes for the decryption, and the following 8
   bytes for the final encryption.  This requires 24 bytes of key data
   (of which 168 bits are actually used).  The block size is 8 bytes.
   This algorithm is defined in [DES].

   The "blowfish-ctr" method uses Blowfish with 256-bit keys [SCHNEIER].
   The block size is 8 bytes.  (Note that "blowfish-cbc" from [RFC4253]
   uses 128-bit keys.)

   The "twofish128-ctr" method uses Twofish with 128-bit keys [TWOFISH].
   The block size is 16 bytes.

   The "twofish192-ctr" method uses Twofish with 192-bit keys.

   The "twofish256-ctr" method uses Twofish with 256-bit keys.

   The "serpent128-ctr" method uses the Serpent block cipher [SERPENT]
   with 128-bit keys.  The block size is 16 bytes.

   The "serpent192-ctr" method uses Serpent with 192-bit keys.

   The "serpent256-ctr" method uses Serpent with 256-bit keys.

   The "idea-ctr" method uses the IDEA cipher [SCHNEIER].  The block
   size is 8 bytes.

   The "cast128-ctr" method uses the CAST-128 cipher with 128-bit keys
   [RFC2144].  The block size is 8 bytes.
-/
/-- §6.3 ciphers. `cbc b keyLen` is block algorithm `b` in CBC mode with a
`keyLen`-byte key. -/
inductive CipherAlg where
  | none
  | des3Cbc
  | cbc (b : BlockAlg) (keyLen : Nat)
  | arcfour
  /-- RFC 4344 §4: "The label <cipher>-ctr indicates that the block cipher
  <cipher> is to be used in "stateful-decryption counter" (SDCTR) mode." -/
  | ctr (b : BlockAlg) (keyLen : Nat)
  /-- RFC 4344 §4: "The "3des-ctr" method uses three-key triple-DES
  (encrypt-decrypt-encrypt), where the first 8 bytes of the key are used for
  the first encryption, the next 8 bytes for the decryption, and the
  following 8 bytes for the final encryption.  This requires 24 bytes of key
  data (of which 168 bits are actually used).  The block size is 8 bytes." -/
  | des3Ctr
  deriving DecidableEq, Repr

/- RFC 4344 §4, verbatim:
     aes128-ctr       RECOMMENDED       AES (Rijndael) in SDCTR mode,
                                        with 128-bit key
     aes192-ctr       RECOMMENDED       AES with 192-bit key
     aes256-ctr       RECOMMENDED       AES with 256-bit key
     3des-ctr         RECOMMENDED       Three-key 3DES in SDCTR mode
     blowfish-ctr     OPTIONAL          Blowfish in SDCTR mode
     twofish128-ctr   OPTIONAL          Twofish in SDCTR mode,
                                        with 128-bit key
     twofish192-ctr   OPTIONAL          Twofish with 192-bit key
     twofish256-ctr   OPTIONAL          Twofish with 256-bit key
     serpent128-ctr   OPTIONAL          Serpent in SDCTR mode, with
                                        128-bit key
     serpent192-ctr   OPTIONAL          Serpent with 192-bit key
     serpent256-ctr   OPTIONAL          Serpent with 256-bit key
     idea-ctr         OPTIONAL          IDEA in SDCTR mode
     cast128-ctr      OPTIONAL          CAST-128 in SDCTR mode,
                                        with 128-bit key

   The "aes128-ctr" method uses AES (the Advanced Encryption Standard,
   formerly Rijndael) with 128-bit keys [AES].  The block size is 16
   bytes.

   The "blowfish-ctr" method uses Blowfish with 256-bit keys [SCHNEIER].
   The block size is 8 bytes.  (Note that "blowfish-cbc" from [RFC4253]
   uses 128-bit keys.)
-/
/- IDEA's key is 128 bits by its definition. -/
/- RFC text (verbatim):
RFC 4344 4:
   This document describes the following new methods:

   The label <cipher>-ctr indicates that the block cipher <cipher> is to
   be used in "stateful-decryption counter" (SDCTR) mode.  Let L be the
   block length of <cipher> in bits.  In stateful-decryption counter
   mode, both the sender and the receiver maintain an internal L-bit
   counter X.  The initial value of X should be the initial IV (as
   computed in Section 7.2 of [RFC4253]) interpreted as an L-bit
   unsigned integer in network-byte-order.  If X=(2**L)-1, then
   "increment X" has the traditional semantics of "set X to 0."  We use
   the notation <X> to mean "convert X to an L-bit string in network-
   byte-order."  Naturally, implementations may differ in how the
   internal value X is stored.  For example, implementations may store X
   as multiple unsigned 32-bit counters.

   To encrypt a packet P=P1||P2||...||Pn (where P1, P2, ..., Pn are each
   blocks of length L), the encryptor first encrypts <X> with <cipher>
   to obtain a block B1.  The block B1 is then XORed with P1 to generate
   the ciphertext block C1.  The counter X is then incremented, and the
   process is repeated for each subsequent block in order to generate
   the entire ciphertext C=C1||C2||...||Cn corresponding to the packet
   P.  Note that the counter X is not included in the ciphertext.  Also
   note that the keystream can be pre-computed and that encryption is
   parallelizable.

   To decrypt a ciphertext C=C1||C2||...||Cn, the decryptor (who also
   maintains its own copy of X) first encrypts its copy of <X> with
   <cipher> to generate a block B1 and then XORs B1 to C1 to get P1.
   The decryptor then increments its copy of the counter X and repeats
   the above process for each block to obtain the plaintext packet
   P=P1||P2||...||Pn.  As before, the keystream can be pre-computed, and
   decryption is parallelizable.

   The "aes128-ctr" method uses AES (the Advanced Encryption Standard,
   formerly Rijndael) with 128-bit keys [AES].  The block size is 16
   bytes.

   The "aes192-ctr" method uses AES with 192-bit keys.

   The "aes256-ctr" method uses AES with 256-bit keys.

   The "3des-ctr" method uses three-key triple-DES (encrypt-decrypt-
   encrypt), where the first 8 bytes of the key are used for the first
   encryption, the next 8 bytes for the decryption, and the following 8
   bytes for the final encryption.  This requires 24 bytes of key data
   (of which 168 bits are actually used).  The block size is 8 bytes.
   This algorithm is defined in [DES].

   The "blowfish-ctr" method uses Blowfish with 256-bit keys [SCHNEIER].
   The block size is 8 bytes.  (Note that "blowfish-cbc" from [RFC4253]
   uses 128-bit keys.)

   The "twofish128-ctr" method uses Twofish with 128-bit keys [TWOFISH].
   The block size is 16 bytes.

   The "twofish192-ctr" method uses Twofish with 192-bit keys.

   The "twofish256-ctr" method uses Twofish with 256-bit keys.

   The "serpent128-ctr" method uses the Serpent block cipher [SERPENT]
   with 128-bit keys.  The block size is 16 bytes.

   The "serpent192-ctr" method uses Serpent with 192-bit keys.

   The "serpent256-ctr" method uses Serpent with 256-bit keys.

   The "idea-ctr" method uses the IDEA cipher [SCHNEIER].  The block
   size is 8 bytes.

   The "cast128-ctr" method uses the CAST-128 cipher with 128-bit keys
   [RFC2144].  The block size is 8 bytes.
-/
/-- RFC 4344 §4: the SDCTR cipher names and their key lengths in bytes. -/
def ctrAlgOf (n : Bytes) : Option CipherAlg :=
  if n = nm "aes128-ctr" then some (.ctr .aes 16)
  else if n = nm "aes192-ctr" then some (.ctr .aes 24)
  else if n = nm "aes256-ctr" then some (.ctr .aes 32)
  else if n = nm "3des-ctr" then some .des3Ctr
  else if n = nm "blowfish-ctr" then some (.ctr .blowfish 32)
  else if n = nm "twofish128-ctr" then some (.ctr .twofish 16)
  else if n = nm "twofish192-ctr" then some (.ctr .twofish 24)
  else if n = nm "twofish256-ctr" then some (.ctr .twofish 32)
  else if n = nm "serpent128-ctr" then some (.ctr .serpent 16)
  else if n = nm "serpent192-ctr" then some (.ctr .serpent 24)
  else if n = nm "serpent256-ctr" then some (.ctr .serpent 32)
  else if n = nm "idea-ctr" then some (.ctr .idea 16)
  else if n = nm "cast128-ctr" then some (.ctr .cast128 16)
  else none

/- RFC text (verbatim):
RFC 4253 6.3:
   An encryption algorithm and a key will be negotiated during the key
   exchange.  When encryption is in effect, the packet length, padding
   length, payload, and padding fields of each packet MUST be encrypted
   with the given algorithm.

   The following ciphers are currently defined:

      3des-cbc         REQUIRED          three-key 3DES in CBC mode
      blowfish-cbc     OPTIONAL          Blowfish in CBC mode
      twofish256-cbc   OPTIONAL          Twofish in CBC mode,
                                         with a 256-bit key
      twofish-cbc      OPTIONAL          alias for "twofish256-cbc"
                                         (this is being retained
                                         for historical reasons)
      twofish192-cbc   OPTIONAL          Twofish with a 192-bit key
      twofish128-cbc   OPTIONAL          Twofish with a 128-bit key
      aes256-cbc       OPTIONAL          AES in CBC mode,
                                         with a 256-bit key
      aes192-cbc       OPTIONAL          AES with a 192-bit key
      aes128-cbc       RECOMMENDED       AES with a 128-bit key
      serpent256-cbc   OPTIONAL          Serpent in CBC mode, with
                                         a 256-bit key
      serpent192-cbc   OPTIONAL          Serpent with a 192-bit key
      serpent128-cbc   OPTIONAL          Serpent with a 128-bit key
      arcfour          OPTIONAL          the ARCFOUR stream cipher
                                         with a 128-bit key
      idea-cbc         OPTIONAL          IDEA in CBC mode
      cast128-cbc      OPTIONAL          CAST-128 in CBC mode
      none             OPTIONAL          no encryption; NOT RECOMMENDED

   The "3des-cbc" cipher is three-key triple-DES (encrypt-decrypt-
   encrypt), where the first 8 bytes of the key are used for the first
   encryption, the next 8 bytes for the decryption, and the following 8
   bytes for the final encryption.  This requires 24 bytes of key data
   (of which 168 bits are actually used).  To implement CBC mode, outer
   chaining MUST be used (i.e., there is only one initialization
   vector).  This is a block cipher with 8-byte blocks.  This algorithm
   is defined in [FIPS-46-3].  Note that since this algorithm only has
   an effective key length of 112 bits ([SCHNEIER]), it does not meet
   the specifications that SSH encryption algorithms should use keys of
   128 bits or more.  However, this algorithm is still REQUIRED for
   historical reasons; essentially, all known implementations at the
   time of this writing support this algorithm, and it is commonly used
   because it is the fundamental interoperable algorithm.  At some
   future time, it is expected that another algorithm, one with better
   strength, will become so prevalent and ubiquitous that the use of
   "3des-cbc" will be deprecated by another STANDARDS ACTION.

   The "blowfish-cbc" cipher is Blowfish in CBC mode, with 128-bit keys
   [SCHNEIER].  This is a block cipher with 8-byte blocks.

   The "twofish-cbc" or "twofish256-cbc" cipher is Twofish in CBC mode,
   with 256-bit keys as described [TWOFISH].  This is a block cipher
   with 16-byte blocks.

   The "twofish192-cbc" cipher is the same as above, but with a 192-bit
   key.

   The "twofish128-cbc" cipher is the same as above, but with a 128-bit
   key.

   The "aes256-cbc" cipher is AES (Advanced Encryption Standard)
   [FIPS-197], in CBC mode.  This version uses a 256-bit key.

   The "aes192-cbc" cipher is the same as above, but with a 192-bit key.

   The "aes128-cbc" cipher is the same as above, but with a 128-bit key.

   The "serpent256-cbc" cipher in CBC mode, with a 256-bit key as
   described in the Serpent AES submission.

   The "serpent192-cbc" cipher is the same as above, but with a 192-bit
   key.

   The "serpent128-cbc" cipher is the same as above, but with a 128-bit
   key.

   The "arcfour" cipher is the Arcfour stream cipher with 128-bit keys.
   The Arcfour cipher is believed to be compatible with the RC4 cipher
   [SCHNEIER].  Arcfour (and RC4) has problems with weak keys, and
   should be used with caution.

   The "idea-cbc" cipher is the IDEA cipher in CBC mode [SCHNEIER].

   The "cast128-cbc" cipher is the CAST-128 cipher in CBC mode with a
   128-bit key [RFC2144].

   The "none" algorithm specifies that no encryption is to be done.
   Note that this method provides no confidentiality protection, and it
   is NOT RECOMMENDED.  Some functionality (e.g., password
   authentication) may be disabled for security reasons if this cipher
   is chosen.

RFC 4344 4:
   This document describes the following new methods:

   The label <cipher>-ctr indicates that the block cipher <cipher> is to
   be used in "stateful-decryption counter" (SDCTR) mode.  Let L be the
   block length of <cipher> in bits.  In stateful-decryption counter
   mode, both the sender and the receiver maintain an internal L-bit
   counter X.  The initial value of X should be the initial IV (as
   computed in Section 7.2 of [RFC4253]) interpreted as an L-bit
   unsigned integer in network-byte-order.  If X=(2**L)-1, then
   "increment X" has the traditional semantics of "set X to 0."  We use
   the notation <X> to mean "convert X to an L-bit string in network-
   byte-order."  Naturally, implementations may differ in how the
   internal value X is stored.  For example, implementations may store X
   as multiple unsigned 32-bit counters.

   To encrypt a packet P=P1||P2||...||Pn (where P1, P2, ..., Pn are each
   blocks of length L), the encryptor first encrypts <X> with <cipher>
   to obtain a block B1.  The block B1 is then XORed with P1 to generate
   the ciphertext block C1.  The counter X is then incremented, and the
   process is repeated for each subsequent block in order to generate
   the entire ciphertext C=C1||C2||...||Cn corresponding to the packet
   P.  Note that the counter X is not included in the ciphertext.  Also
   note that the keystream can be pre-computed and that encryption is
   parallelizable.

   To decrypt a ciphertext C=C1||C2||...||Cn, the decryptor (who also
   maintains its own copy of X) first encrypts its copy of <X> with
   <cipher> to generate a block B1 and then XORs B1 to C1 to get P1.
   The decryptor then increments its copy of the counter X and repeats
   the above process for each block to obtain the plaintext packet
   P=P1||P2||...||Pn.  As before, the keystream can be pre-computed, and
   decryption is parallelizable.

   The "aes128-ctr" method uses AES (the Advanced Encryption Standard,
   formerly Rijndael) with 128-bit keys [AES].  The block size is 16
   bytes.

   The "aes192-ctr" method uses AES with 192-bit keys.

   The "aes256-ctr" method uses AES with 256-bit keys.

   The "3des-ctr" method uses three-key triple-DES (encrypt-decrypt-
   encrypt), where the first 8 bytes of the key are used for the first
   encryption, the next 8 bytes for the decryption, and the following 8
   bytes for the final encryption.  This requires 24 bytes of key data
   (of which 168 bits are actually used).  The block size is 8 bytes.
   This algorithm is defined in [DES].

   The "blowfish-ctr" method uses Blowfish with 256-bit keys [SCHNEIER].
   The block size is 8 bytes.  (Note that "blowfish-cbc" from [RFC4253]
   uses 128-bit keys.)

   The "twofish128-ctr" method uses Twofish with 128-bit keys [TWOFISH].
   The block size is 16 bytes.

   The "twofish192-ctr" method uses Twofish with 192-bit keys.

   The "twofish256-ctr" method uses Twofish with 256-bit keys.

   The "serpent128-ctr" method uses the Serpent block cipher [SERPENT]
   with 128-bit keys.  The block size is 16 bytes.

   The "serpent192-ctr" method uses Serpent with 192-bit keys.

   The "serpent256-ctr" method uses Serpent with 256-bit keys.

   The "idea-ctr" method uses the IDEA cipher [SCHNEIER].  The block
   size is 8 bytes.

   The "cast128-ctr" method uses the CAST-128 cipher with 128-bit keys
   [RFC2144].  The block size is 8 bytes.
-/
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
  else ctrAlgOf n


/- RFC text (verbatim):
RFC 4253 6:
   Note that the length of the concatenation of 'packet_length',
   'padding_length', 'payload', and 'random padding' MUST be a multiple
   of the cipher block size or 8, whichever is larger.  This constraint
   MUST be enforced, even when using stream ciphers.  Note that the
   'packet_length' field is also encrypted, and processing it requires
   special care when sending or receiving packets.  Also note that the
   insertion of variable amounts of 'random padding' may help thwart
   traffic analysis.

RFC 4253 6.3:
   An encryption algorithm and a key will be negotiated during the key
   exchange.  When encryption is in effect, the packet length, padding
   length, payload, and padding fields of each packet MUST be encrypted
   with the given algorithm.

   The following ciphers are currently defined:

      3des-cbc         REQUIRED          three-key 3DES in CBC mode
      blowfish-cbc     OPTIONAL          Blowfish in CBC mode
      twofish256-cbc   OPTIONAL          Twofish in CBC mode,
                                         with a 256-bit key
      twofish-cbc      OPTIONAL          alias for "twofish256-cbc"
                                         (this is being retained
                                         for historical reasons)
      twofish192-cbc   OPTIONAL          Twofish with a 192-bit key
      twofish128-cbc   OPTIONAL          Twofish with a 128-bit key
      aes256-cbc       OPTIONAL          AES in CBC mode,
                                         with a 256-bit key
      aes192-cbc       OPTIONAL          AES with a 192-bit key
      aes128-cbc       RECOMMENDED       AES with a 128-bit key
      serpent256-cbc   OPTIONAL          Serpent in CBC mode, with
                                         a 256-bit key
      serpent192-cbc   OPTIONAL          Serpent with a 192-bit key
      serpent128-cbc   OPTIONAL          Serpent with a 128-bit key
      arcfour          OPTIONAL          the ARCFOUR stream cipher
                                         with a 128-bit key
      idea-cbc         OPTIONAL          IDEA in CBC mode
      cast128-cbc      OPTIONAL          CAST-128 in CBC mode
      none             OPTIONAL          no encryption; NOT RECOMMENDED

   The "3des-cbc" cipher is three-key triple-DES (encrypt-decrypt-
   encrypt), where the first 8 bytes of the key are used for the first
   encryption, the next 8 bytes for the decryption, and the following 8
   bytes for the final encryption.  This requires 24 bytes of key data
   (of which 168 bits are actually used).  To implement CBC mode, outer
   chaining MUST be used (i.e., there is only one initialization
   vector).  This is a block cipher with 8-byte blocks.  This algorithm
   is defined in [FIPS-46-3].  Note that since this algorithm only has
   an effective key length of 112 bits ([SCHNEIER]), it does not meet
   the specifications that SSH encryption algorithms should use keys of
   128 bits or more.  However, this algorithm is still REQUIRED for
   historical reasons; essentially, all known implementations at the
   time of this writing support this algorithm, and it is commonly used
   because it is the fundamental interoperable algorithm.  At some
   future time, it is expected that another algorithm, one with better
   strength, will become so prevalent and ubiquitous that the use of
   "3des-cbc" will be deprecated by another STANDARDS ACTION.

   The "blowfish-cbc" cipher is Blowfish in CBC mode, with 128-bit keys
   [SCHNEIER].  This is a block cipher with 8-byte blocks.

   The "twofish-cbc" or "twofish256-cbc" cipher is Twofish in CBC mode,
   with 256-bit keys as described [TWOFISH].  This is a block cipher
   with 16-byte blocks.

   The "twofish192-cbc" cipher is the same as above, but with a 192-bit
   key.

   The "twofish128-cbc" cipher is the same as above, but with a 128-bit
   key.

   The "aes256-cbc" cipher is AES (Advanced Encryption Standard)
   [FIPS-197], in CBC mode.  This version uses a 256-bit key.

   The "aes192-cbc" cipher is the same as above, but with a 192-bit key.

   The "aes128-cbc" cipher is the same as above, but with a 128-bit key.

   The "serpent256-cbc" cipher in CBC mode, with a 256-bit key as
   described in the Serpent AES submission.

   The "serpent192-cbc" cipher is the same as above, but with a 192-bit
   key.

   The "serpent128-cbc" cipher is the same as above, but with a 128-bit
   key.

   The "arcfour" cipher is the Arcfour stream cipher with 128-bit keys.
   The Arcfour cipher is believed to be compatible with the RC4 cipher
   [SCHNEIER].  Arcfour (and RC4) has problems with weak keys, and
   should be used with caution.

   The "idea-cbc" cipher is the IDEA cipher in CBC mode [SCHNEIER].

   The "cast128-cbc" cipher is the CAST-128 cipher in CBC mode with a
   128-bit key [RFC2144].

   The "none" algorithm specifies that no encryption is to be done.
   Note that this method provides no confidentiality protection, and it
   is NOT RECOMMENDED.  Some functionality (e.g., password
   authentication) may be disabled for security reasons if this cipher
   is chosen.

RFC 4344 4:
   Recall from [RFC4253] that the encryption methods in each direction
   of an SSH connection MUST run independently of each other and that,
   when encryption is in effect, the packet length, padding length,
   payload, and padding fields of each packet MUST be encrypted with the
   chosen method.  Further recall that the total length of the
   concatenation of the packet length, padding length, payload, and
   padding MUST be a multiple of the cipher's block size when the
   cipher's block size is greater than or equal to 8 bytes (which is the
   case for all of the following methods).
-/
/-- The block size used for packet alignment (§6: "a multiple of the cipher
block size or 8, whichever is larger"); a stream cipher and "none" have no
block size above 8. -/
def CipherAlg.framingBlock : CipherAlg → Nat
  | .none => 8
  | .des3Cbc => 8
  | .cbc b _ => b.blockLen
  | .arcfour => 8
  | .ctr b _ => b.blockLen
  | .des3Ctr => 8

/- RFC text (verbatim):
RFC 4253 6.3:
   An encryption algorithm and a key will be negotiated during the key
   exchange.  When encryption is in effect, the packet length, padding
   length, payload, and padding fields of each packet MUST be encrypted
   with the given algorithm.

   The following ciphers are currently defined:

      3des-cbc         REQUIRED          three-key 3DES in CBC mode
      blowfish-cbc     OPTIONAL          Blowfish in CBC mode
      twofish256-cbc   OPTIONAL          Twofish in CBC mode,
                                         with a 256-bit key
      twofish-cbc      OPTIONAL          alias for "twofish256-cbc"
                                         (this is being retained
                                         for historical reasons)
      twofish192-cbc   OPTIONAL          Twofish with a 192-bit key
      twofish128-cbc   OPTIONAL          Twofish with a 128-bit key
      aes256-cbc       OPTIONAL          AES in CBC mode,
                                         with a 256-bit key
      aes192-cbc       OPTIONAL          AES with a 192-bit key
      aes128-cbc       RECOMMENDED       AES with a 128-bit key
      serpent256-cbc   OPTIONAL          Serpent in CBC mode, with
                                         a 256-bit key
      serpent192-cbc   OPTIONAL          Serpent with a 192-bit key
      serpent128-cbc   OPTIONAL          Serpent with a 128-bit key
      arcfour          OPTIONAL          the ARCFOUR stream cipher
                                         with a 128-bit key
      idea-cbc         OPTIONAL          IDEA in CBC mode
      cast128-cbc      OPTIONAL          CAST-128 in CBC mode
      none             OPTIONAL          no encryption; NOT RECOMMENDED

   The "3des-cbc" cipher is three-key triple-DES (encrypt-decrypt-
   encrypt), where the first 8 bytes of the key are used for the first
   encryption, the next 8 bytes for the decryption, and the following 8
   bytes for the final encryption.  This requires 24 bytes of key data
   (of which 168 bits are actually used).  To implement CBC mode, outer
   chaining MUST be used (i.e., there is only one initialization
   vector).  This is a block cipher with 8-byte blocks.  This algorithm
   is defined in [FIPS-46-3].  Note that since this algorithm only has
   an effective key length of 112 bits ([SCHNEIER]), it does not meet
   the specifications that SSH encryption algorithms should use keys of
   128 bits or more.  However, this algorithm is still REQUIRED for
   historical reasons; essentially, all known implementations at the
   time of this writing support this algorithm, and it is commonly used
   because it is the fundamental interoperable algorithm.  At some
   future time, it is expected that another algorithm, one with better
   strength, will become so prevalent and ubiquitous that the use of
   "3des-cbc" will be deprecated by another STANDARDS ACTION.

   The "blowfish-cbc" cipher is Blowfish in CBC mode, with 128-bit keys
   [SCHNEIER].  This is a block cipher with 8-byte blocks.

   The "twofish-cbc" or "twofish256-cbc" cipher is Twofish in CBC mode,
   with 256-bit keys as described [TWOFISH].  This is a block cipher
   with 16-byte blocks.

   The "twofish192-cbc" cipher is the same as above, but with a 192-bit
   key.

   The "twofish128-cbc" cipher is the same as above, but with a 128-bit
   key.

   The "aes256-cbc" cipher is AES (Advanced Encryption Standard)
   [FIPS-197], in CBC mode.  This version uses a 256-bit key.

   The "aes192-cbc" cipher is the same as above, but with a 192-bit key.

   The "aes128-cbc" cipher is the same as above, but with a 128-bit key.

   The "serpent256-cbc" cipher in CBC mode, with a 256-bit key as
   described in the Serpent AES submission.

   The "serpent192-cbc" cipher is the same as above, but with a 192-bit
   key.

   The "serpent128-cbc" cipher is the same as above, but with a 128-bit
   key.

   The "arcfour" cipher is the Arcfour stream cipher with 128-bit keys.
   The Arcfour cipher is believed to be compatible with the RC4 cipher
   [SCHNEIER].  Arcfour (and RC4) has problems with weak keys, and
   should be used with caution.

   The "idea-cbc" cipher is the IDEA cipher in CBC mode [SCHNEIER].

   The "cast128-cbc" cipher is the CAST-128 cipher in CBC mode with a
   128-bit key [RFC2144].

   The "none" algorithm specifies that no encryption is to be done.
   Note that this method provides no confidentiality protection, and it
   is NOT RECOMMENDED.  Some functionality (e.g., password
   authentication) may be disabled for security reasons if this cipher
   is chosen.

RFC 4344 4:
   This document describes the following new methods:

   The label <cipher>-ctr indicates that the block cipher <cipher> is to
   be used in "stateful-decryption counter" (SDCTR) mode.  Let L be the
   block length of <cipher> in bits.  In stateful-decryption counter
   mode, both the sender and the receiver maintain an internal L-bit
   counter X.  The initial value of X should be the initial IV (as
   computed in Section 7.2 of [RFC4253]) interpreted as an L-bit
   unsigned integer in network-byte-order.  If X=(2**L)-1, then
   "increment X" has the traditional semantics of "set X to 0."  We use
   the notation <X> to mean "convert X to an L-bit string in network-
   byte-order."  Naturally, implementations may differ in how the
   internal value X is stored.  For example, implementations may store X
   as multiple unsigned 32-bit counters.

   To encrypt a packet P=P1||P2||...||Pn (where P1, P2, ..., Pn are each
   blocks of length L), the encryptor first encrypts <X> with <cipher>
   to obtain a block B1.  The block B1 is then XORed with P1 to generate
   the ciphertext block C1.  The counter X is then incremented, and the
   process is repeated for each subsequent block in order to generate
   the entire ciphertext C=C1||C2||...||Cn corresponding to the packet
   P.  Note that the counter X is not included in the ciphertext.  Also
   note that the keystream can be pre-computed and that encryption is
   parallelizable.

   To decrypt a ciphertext C=C1||C2||...||Cn, the decryptor (who also
   maintains its own copy of X) first encrypts its copy of <X> with
   <cipher> to generate a block B1 and then XORs B1 to C1 to get P1.
   The decryptor then increments its copy of the counter X and repeats
   the above process for each block to obtain the plaintext packet
   P=P1||P2||...||Pn.  As before, the keystream can be pre-computed, and
   decryption is parallelizable.

   The "aes128-ctr" method uses AES (the Advanced Encryption Standard,
   formerly Rijndael) with 128-bit keys [AES].  The block size is 16
   bytes.

   The "aes192-ctr" method uses AES with 192-bit keys.

   The "aes256-ctr" method uses AES with 256-bit keys.

   The "3des-ctr" method uses three-key triple-DES (encrypt-decrypt-
   encrypt), where the first 8 bytes of the key are used for the first
   encryption, the next 8 bytes for the decryption, and the following 8
   bytes for the final encryption.  This requires 24 bytes of key data
   (of which 168 bits are actually used).  The block size is 8 bytes.
   This algorithm is defined in [DES].

   The "blowfish-ctr" method uses Blowfish with 256-bit keys [SCHNEIER].
   The block size is 8 bytes.  (Note that "blowfish-cbc" from [RFC4253]
   uses 128-bit keys.)

   The "twofish128-ctr" method uses Twofish with 128-bit keys [TWOFISH].
   The block size is 16 bytes.

   The "twofish192-ctr" method uses Twofish with 192-bit keys.

   The "twofish256-ctr" method uses Twofish with 256-bit keys.

   The "serpent128-ctr" method uses the Serpent block cipher [SERPENT]
   with 128-bit keys.  The block size is 16 bytes.

   The "serpent192-ctr" method uses Serpent with 192-bit keys.

   The "serpent256-ctr" method uses Serpent with 256-bit keys.

   The "idea-ctr" method uses the IDEA cipher [SCHNEIER].  The block
   size is 8 bytes.

   The "cast128-ctr" method uses the CAST-128 cipher with 128-bit keys
   [RFC2144].  The block size is 8 bytes.

RFC 4253 7.2:
   The key exchange produces two values: a shared secret K, and an
   exchange hash H.  Encryption and authentication keys are derived from
   these.  The exchange hash H from the first key exchange is
   additionally used as the session identifier, which is a unique
   identifier for this connection.  It is used by authentication methods
   as a part of the data that is signed as a proof of possession of a
   private key.  Once computed, the session identifier is not changed,
   even if keys are later re-exchanged.

   Each key exchange method specifies a hash function that is used in
   the key exchange.  The same hash algorithm MUST be used in key
   derivation.  Here, we'll call it HASH.

   o  Initial IV client to server: HASH(K || H || "A" || session_id)
      (Here K is encoded as mpint and "A" as byte and session_id as raw
      data.  "A" means the single character A, ASCII 65).

   Key data MUST be taken from the beginning of the hash output.  As
   many bytes as needed are taken from the beginning of the hash value.
   If the key length needed is longer than the output of the HASH, the
   key is extended by computing HASH of the concatenation of K and H and
   the entire key so far, and appending the resulting bytes (as many as
   HASH generates) to the key.  This process is repeated until enough
   key material is available; the key is taken from the beginning of
   this value.  In other words:

      K1 = HASH(K || H || X || session_id)   (X is e.g., "A")
      K2 = HASH(K || H || K1)
      K3 = HASH(K || H || K1 || K2)
      ...
      key = K1 || K2 || K3 || ...
-/
/-- Encryption key length in bytes (`deriveKey` takes this many). -/
def CipherAlg.keyLen : CipherAlg → Nat
  | .none => 0
  | .des3Cbc => 24
  | .cbc _ k => k
  | .arcfour => 16
  | .ctr _ k => k
  | .des3Ctr => 24

/- RFC text (verbatim):
RFC 4253 6.3:
   An encryption algorithm and a key will be negotiated during the key
   exchange.  When encryption is in effect, the packet length, padding
   length, payload, and padding fields of each packet MUST be encrypted
   with the given algorithm.

   The following ciphers are currently defined:

      3des-cbc         REQUIRED          three-key 3DES in CBC mode
      blowfish-cbc     OPTIONAL          Blowfish in CBC mode
      twofish256-cbc   OPTIONAL          Twofish in CBC mode,
                                         with a 256-bit key
      twofish-cbc      OPTIONAL          alias for "twofish256-cbc"
                                         (this is being retained
                                         for historical reasons)
      twofish192-cbc   OPTIONAL          Twofish with a 192-bit key
      twofish128-cbc   OPTIONAL          Twofish with a 128-bit key
      aes256-cbc       OPTIONAL          AES in CBC mode,
                                         with a 256-bit key
      aes192-cbc       OPTIONAL          AES with a 192-bit key
      aes128-cbc       RECOMMENDED       AES with a 128-bit key
      serpent256-cbc   OPTIONAL          Serpent in CBC mode, with
                                         a 256-bit key
      serpent192-cbc   OPTIONAL          Serpent with a 192-bit key
      serpent128-cbc   OPTIONAL          Serpent with a 128-bit key
      arcfour          OPTIONAL          the ARCFOUR stream cipher
                                         with a 128-bit key
      idea-cbc         OPTIONAL          IDEA in CBC mode
      cast128-cbc      OPTIONAL          CAST-128 in CBC mode
      none             OPTIONAL          no encryption; NOT RECOMMENDED

   The "3des-cbc" cipher is three-key triple-DES (encrypt-decrypt-
   encrypt), where the first 8 bytes of the key are used for the first
   encryption, the next 8 bytes for the decryption, and the following 8
   bytes for the final encryption.  This requires 24 bytes of key data
   (of which 168 bits are actually used).  To implement CBC mode, outer
   chaining MUST be used (i.e., there is only one initialization
   vector).  This is a block cipher with 8-byte blocks.  This algorithm
   is defined in [FIPS-46-3].  Note that since this algorithm only has
   an effective key length of 112 bits ([SCHNEIER]), it does not meet
   the specifications that SSH encryption algorithms should use keys of
   128 bits or more.  However, this algorithm is still REQUIRED for
   historical reasons; essentially, all known implementations at the
   time of this writing support this algorithm, and it is commonly used
   because it is the fundamental interoperable algorithm.  At some
   future time, it is expected that another algorithm, one with better
   strength, will become so prevalent and ubiquitous that the use of
   "3des-cbc" will be deprecated by another STANDARDS ACTION.

   The "blowfish-cbc" cipher is Blowfish in CBC mode, with 128-bit keys
   [SCHNEIER].  This is a block cipher with 8-byte blocks.

   The "twofish-cbc" or "twofish256-cbc" cipher is Twofish in CBC mode,
   with 256-bit keys as described [TWOFISH].  This is a block cipher
   with 16-byte blocks.

   The "twofish192-cbc" cipher is the same as above, but with a 192-bit
   key.

   The "twofish128-cbc" cipher is the same as above, but with a 128-bit
   key.

   The "aes256-cbc" cipher is AES (Advanced Encryption Standard)
   [FIPS-197], in CBC mode.  This version uses a 256-bit key.

   The "aes192-cbc" cipher is the same as above, but with a 192-bit key.

   The "aes128-cbc" cipher is the same as above, but with a 128-bit key.

   The "serpent256-cbc" cipher in CBC mode, with a 256-bit key as
   described in the Serpent AES submission.

   The "serpent192-cbc" cipher is the same as above, but with a 192-bit
   key.

   The "serpent128-cbc" cipher is the same as above, but with a 128-bit
   key.

   The "arcfour" cipher is the Arcfour stream cipher with 128-bit keys.
   The Arcfour cipher is believed to be compatible with the RC4 cipher
   [SCHNEIER].  Arcfour (and RC4) has problems with weak keys, and
   should be used with caution.

   The "idea-cbc" cipher is the IDEA cipher in CBC mode [SCHNEIER].

   The "cast128-cbc" cipher is the CAST-128 cipher in CBC mode with a
   128-bit key [RFC2144].

   The "none" algorithm specifies that no encryption is to be done.
   Note that this method provides no confidentiality protection, and it
   is NOT RECOMMENDED.  Some functionality (e.g., password
   authentication) may be disabled for security reasons if this cipher
   is chosen.

RFC 4344 4:
   The label <cipher>-ctr indicates that the block cipher <cipher> is to
   be used in "stateful-decryption counter" (SDCTR) mode.  Let L be the
   block length of <cipher> in bits.  In stateful-decryption counter
   mode, both the sender and the receiver maintain an internal L-bit
   counter X.  The initial value of X should be the initial IV (as
   computed in Section 7.2 of [RFC4253]) interpreted as an L-bit
   unsigned integer in network-byte-order.  If X=(2**L)-1, then
   "increment X" has the traditional semantics of "set X to 0."  We use
   the notation <X> to mean "convert X to an L-bit string in network-
   byte-order."  Naturally, implementations may differ in how the
   internal value X is stored.  For example, implementations may store X
   as multiple unsigned 32-bit counters.

RFC 4253 7.2:
   The key exchange produces two values: a shared secret K, and an
   exchange hash H.  Encryption and authentication keys are derived from
   these.  The exchange hash H from the first key exchange is
   additionally used as the session identifier, which is a unique
   identifier for this connection.  It is used by authentication methods
   as a part of the data that is signed as a proof of possession of a
   private key.  Once computed, the session identifier is not changed,
   even if keys are later re-exchanged.

   Each key exchange method specifies a hash function that is used in
   the key exchange.  The same hash algorithm MUST be used in key
   derivation.  Here, we'll call it HASH.

   o  Initial IV client to server: HASH(K || H || "A" || session_id)
      (Here K is encoded as mpint and "A" as byte and session_id as raw
      data.  "A" means the single character A, ASCII 65).

   Key data MUST be taken from the beginning of the hash output.  As
   many bytes as needed are taken from the beginning of the hash value.
   If the key length needed is longer than the output of the HASH, the
   key is extended by computing HASH of the concatenation of K and H and
   the entire key so far, and appending the resulting bytes (as many as
   HASH generates) to the key.  This process is repeated until enough
   key material is available; the key is taken from the beginning of
   this value.  In other words:

      K1 = HASH(K || H || X || session_id)   (X is e.g., "A")
      K2 = HASH(K || H || K1)
      K3 = HASH(K || H || K1 || K2)
      ...
      key = K1 || K2 || K3 || ...
-/
/-- IV length in bytes: one block for CBC ("there is only one initialization
vector" for 3des-cbc, of its 8-byte block); none for a stream cipher. -/
def CipherAlg.ivLen : CipherAlg → Nat
  | .none => 0
  | .des3Cbc => 8
  | .cbc b _ => b.blockLen
  | .arcfour => 0
  -- RFC 4344 §4: "The initial value of X should be the initial IV (as
  -- computed in Section 7.2 of [RFC4253]) interpreted as an L-bit unsigned
  -- integer in network-byte-order": the IV is one block.
  | .ctr b _ => b.blockLen
  | .des3Ctr => 8

/- States no RFC rule: bytewise exclusive or, used by CBC, ARCFOUR, SDCTR and HMAC below. -/
def xorBytes (a b : Bytes) : Bytes := List.zipWith (· ^^^ ·) a b

/- States no RFC rule: cuts bytes into blocks of a fixed length. -/
/-- Cut into `n`-byte blocks (structural on a fuel bound). -/
def chunks (n : Nat) : Nat → Bytes → List Bytes
  | 0, _ => []
  | fuel + 1, d => if d.isEmpty then [] else d.take n :: chunks n fuel (d.drop n)

/- States no RFC rule: cuts bytes into blocks of a fixed length. -/
def blocksOf (n : Nat) (d : Bytes) : List Bytes := chunks n d.length d

/- RFC text (verbatim):
RFC 4253 6.3:
   An encryption algorithm and a key will be negotiated during the key
   exchange.  When encryption is in effect, the packet length, padding
   length, payload, and padding fields of each packet MUST be encrypted
   with the given algorithm.

   The encrypted data in all packets sent in one direction SHOULD be
   considered a single data stream.  For example, initialization vectors
   SHOULD be passed from the end of one packet to the beginning of the
   next packet.  All ciphers SHOULD use keys with an effective key
   length of 128 bits or more.

   The following ciphers are currently defined:

      3des-cbc         REQUIRED          three-key 3DES in CBC mode
      blowfish-cbc     OPTIONAL          Blowfish in CBC mode
      twofish256-cbc   OPTIONAL          Twofish in CBC mode,
                                         with a 256-bit key
      twofish-cbc      OPTIONAL          alias for "twofish256-cbc"
                                         (this is being retained
                                         for historical reasons)
      twofish192-cbc   OPTIONAL          Twofish with a 192-bit key
      twofish128-cbc   OPTIONAL          Twofish with a 128-bit key
      aes256-cbc       OPTIONAL          AES in CBC mode,
                                         with a 256-bit key
      aes192-cbc       OPTIONAL          AES with a 192-bit key
      aes128-cbc       RECOMMENDED       AES with a 128-bit key
      serpent256-cbc   OPTIONAL          Serpent in CBC mode, with
                                         a 256-bit key
      serpent192-cbc   OPTIONAL          Serpent with a 192-bit key
      serpent128-cbc   OPTIONAL          Serpent with a 128-bit key
      arcfour          OPTIONAL          the ARCFOUR stream cipher
                                         with a 128-bit key
      idea-cbc         OPTIONAL          IDEA in CBC mode
      cast128-cbc      OPTIONAL          CAST-128 in CBC mode
      none             OPTIONAL          no encryption; NOT RECOMMENDED

   The "3des-cbc" cipher is three-key triple-DES (encrypt-decrypt-
   encrypt), where the first 8 bytes of the key are used for the first
   encryption, the next 8 bytes for the decryption, and the following 8
   bytes for the final encryption.  This requires 24 bytes of key data
   (of which 168 bits are actually used).  To implement CBC mode, outer
   chaining MUST be used (i.e., there is only one initialization
   vector).  This is a block cipher with 8-byte blocks.  This algorithm
   is defined in [FIPS-46-3].  Note that since this algorithm only has
   an effective key length of 112 bits ([SCHNEIER]), it does not meet
   the specifications that SSH encryption algorithms should use keys of
   128 bits or more.  However, this algorithm is still REQUIRED for
   historical reasons; essentially, all known implementations at the
   time of this writing support this algorithm, and it is commonly used
   because it is the fundamental interoperable algorithm.  At some
   future time, it is expected that another algorithm, one with better
   strength, will become so prevalent and ubiquitous that the use of
   "3des-cbc" will be deprecated by another STANDARDS ACTION.

   The "blowfish-cbc" cipher is Blowfish in CBC mode, with 128-bit keys
   [SCHNEIER].  This is a block cipher with 8-byte blocks.

   The "twofish-cbc" or "twofish256-cbc" cipher is Twofish in CBC mode,
   with 256-bit keys as described [TWOFISH].  This is a block cipher
   with 16-byte blocks.

   The "twofish192-cbc" cipher is the same as above, but with a 192-bit
   key.

   The "twofish128-cbc" cipher is the same as above, but with a 128-bit
   key.

   The "aes256-cbc" cipher is AES (Advanced Encryption Standard)
   [FIPS-197], in CBC mode.  This version uses a 256-bit key.

   The "aes192-cbc" cipher is the same as above, but with a 192-bit key.

   The "aes128-cbc" cipher is the same as above, but with a 128-bit key.

   The "serpent256-cbc" cipher in CBC mode, with a 256-bit key as
   described in the Serpent AES submission.

   The "serpent192-cbc" cipher is the same as above, but with a 192-bit
   key.

   The "serpent128-cbc" cipher is the same as above, but with a 128-bit
   key.

   The "arcfour" cipher is the Arcfour stream cipher with 128-bit keys.
   The Arcfour cipher is believed to be compatible with the RC4 cipher
   [SCHNEIER].  Arcfour (and RC4) has problems with weak keys, and
   should be used with caution.

   The "idea-cbc" cipher is the IDEA cipher in CBC mode [SCHNEIER].

   The "cast128-cbc" cipher is the CAST-128 cipher in CBC mode with a
   128-bit key [RFC2144].

   The "none" algorithm specifies that no encryption is to be done.
   Note that this method provides no confidentiality protection, and it
   is NOT RECOMMENDED.  Some functionality (e.g., password
   authentication) may be disabled for security reasons if this cipher
   is chosen.
-/
/-- CBC: C_i = E(P_i xor C_(i-1)), C_0 = IV. -/
def cbcEncBlocks (E : Bytes → Bytes) : Bytes → List Bytes → Bytes
  | _, [] => []
  | prev, p :: ps => let c := E (xorBytes p prev); c ++ cbcEncBlocks E c ps

/- RFC text (verbatim):
RFC 4253 6.3:
   An encryption algorithm and a key will be negotiated during the key
   exchange.  When encryption is in effect, the packet length, padding
   length, payload, and padding fields of each packet MUST be encrypted
   with the given algorithm.

   The encrypted data in all packets sent in one direction SHOULD be
   considered a single data stream.  For example, initialization vectors
   SHOULD be passed from the end of one packet to the beginning of the
   next packet.  All ciphers SHOULD use keys with an effective key
   length of 128 bits or more.

   The following ciphers are currently defined:

      3des-cbc         REQUIRED          three-key 3DES in CBC mode
      blowfish-cbc     OPTIONAL          Blowfish in CBC mode
      twofish256-cbc   OPTIONAL          Twofish in CBC mode,
                                         with a 256-bit key
      twofish-cbc      OPTIONAL          alias for "twofish256-cbc"
                                         (this is being retained
                                         for historical reasons)
      twofish192-cbc   OPTIONAL          Twofish with a 192-bit key
      twofish128-cbc   OPTIONAL          Twofish with a 128-bit key
      aes256-cbc       OPTIONAL          AES in CBC mode,
                                         with a 256-bit key
      aes192-cbc       OPTIONAL          AES with a 192-bit key
      aes128-cbc       RECOMMENDED       AES with a 128-bit key
      serpent256-cbc   OPTIONAL          Serpent in CBC mode, with
                                         a 256-bit key
      serpent192-cbc   OPTIONAL          Serpent with a 192-bit key
      serpent128-cbc   OPTIONAL          Serpent with a 128-bit key
      arcfour          OPTIONAL          the ARCFOUR stream cipher
                                         with a 128-bit key
      idea-cbc         OPTIONAL          IDEA in CBC mode
      cast128-cbc      OPTIONAL          CAST-128 in CBC mode
      none             OPTIONAL          no encryption; NOT RECOMMENDED

   The "3des-cbc" cipher is three-key triple-DES (encrypt-decrypt-
   encrypt), where the first 8 bytes of the key are used for the first
   encryption, the next 8 bytes for the decryption, and the following 8
   bytes for the final encryption.  This requires 24 bytes of key data
   (of which 168 bits are actually used).  To implement CBC mode, outer
   chaining MUST be used (i.e., there is only one initialization
   vector).  This is a block cipher with 8-byte blocks.  This algorithm
   is defined in [FIPS-46-3].  Note that since this algorithm only has
   an effective key length of 112 bits ([SCHNEIER]), it does not meet
   the specifications that SSH encryption algorithms should use keys of
   128 bits or more.  However, this algorithm is still REQUIRED for
   historical reasons; essentially, all known implementations at the
   time of this writing support this algorithm, and it is commonly used
   because it is the fundamental interoperable algorithm.  At some
   future time, it is expected that another algorithm, one with better
   strength, will become so prevalent and ubiquitous that the use of
   "3des-cbc" will be deprecated by another STANDARDS ACTION.

   The "blowfish-cbc" cipher is Blowfish in CBC mode, with 128-bit keys
   [SCHNEIER].  This is a block cipher with 8-byte blocks.

   The "twofish-cbc" or "twofish256-cbc" cipher is Twofish in CBC mode,
   with 256-bit keys as described [TWOFISH].  This is a block cipher
   with 16-byte blocks.

   The "twofish192-cbc" cipher is the same as above, but with a 192-bit
   key.

   The "twofish128-cbc" cipher is the same as above, but with a 128-bit
   key.

   The "aes256-cbc" cipher is AES (Advanced Encryption Standard)
   [FIPS-197], in CBC mode.  This version uses a 256-bit key.

   The "aes192-cbc" cipher is the same as above, but with a 192-bit key.

   The "aes128-cbc" cipher is the same as above, but with a 128-bit key.

   The "serpent256-cbc" cipher in CBC mode, with a 256-bit key as
   described in the Serpent AES submission.

   The "serpent192-cbc" cipher is the same as above, but with a 192-bit
   key.

   The "serpent128-cbc" cipher is the same as above, but with a 128-bit
   key.

   The "arcfour" cipher is the Arcfour stream cipher with 128-bit keys.
   The Arcfour cipher is believed to be compatible with the RC4 cipher
   [SCHNEIER].  Arcfour (and RC4) has problems with weak keys, and
   should be used with caution.

   The "idea-cbc" cipher is the IDEA cipher in CBC mode [SCHNEIER].

   The "cast128-cbc" cipher is the CAST-128 cipher in CBC mode with a
   128-bit key [RFC2144].

   The "none" algorithm specifies that no encryption is to be done.
   Note that this method provides no confidentiality protection, and it
   is NOT RECOMMENDED.  Some functionality (e.g., password
   authentication) may be disabled for security reasons if this cipher
   is chosen.
-/
/-- CBC decryption: P_i = D(C_i) xor C_(i-1). -/
def cbcDecBlocks (D : Bytes → Bytes) : Bytes → List Bytes → Bytes
  | _, [] => []
  | prev, c :: cs => xorBytes (D c) prev ++ cbcDecBlocks D c cs

/- RFC text (verbatim):
RFC 4253 6.3:
   The "3des-cbc" cipher is three-key triple-DES (encrypt-decrypt-
   encrypt), where the first 8 bytes of the key are used for the first
   encryption, the next 8 bytes for the decryption, and the following 8
   bytes for the final encryption.  This requires 24 bytes of key data
   (of which 168 bits are actually used).  To implement CBC mode, outer
   chaining MUST be used (i.e., there is only one initialization
   vector).  This is a block cipher with 8-byte blocks.  This algorithm
   is defined in [FIPS-46-3].  Note that since this algorithm only has
   an effective key length of 112 bits ([SCHNEIER]), it does not meet
   the specifications that SSH encryption algorithms should use keys of
   128 bits or more.  However, this algorithm is still REQUIRED for
   historical reasons; essentially, all known implementations at the
   time of this writing support this algorithm, and it is commonly used
   because it is the fundamental interoperable algorithm.  At some
   future time, it is expected that another algorithm, one with better
   strength, will become so prevalent and ubiquitous that the use of
   "3des-cbc" will be deprecated by another STANDARDS ACTION.

RFC 4344 4:
   The "3des-ctr" method uses three-key triple-DES (encrypt-decrypt-
   encrypt), where the first 8 bytes of the key are used for the first
   encryption, the next 8 bytes for the decryption, and the following 8
   bytes for the final encryption.  This requires 24 bytes of key data
   (of which 168 bits are actually used).  The block size is 8 bytes.
   This algorithm is defined in [DES].
-/
/-- 3des-cbc: "three-key triple-DES (encrypt-decrypt-encrypt), where the first
8 bytes of the key are used for the first encryption, the next 8 bytes for the
decryption, and the following 8 bytes for the final encryption". -/
def des3Enc (P : Prims) (key block : Bytes) : Bytes :=
  P.blockEnc .des ((key.drop 16).take 8)
    (P.blockDec .des ((key.drop 8).take 8) (P.blockEnc .des (key.take 8) block))

/- RFC text (verbatim):
RFC 4253 6.3:
   The "3des-cbc" cipher is three-key triple-DES (encrypt-decrypt-
   encrypt), where the first 8 bytes of the key are used for the first
   encryption, the next 8 bytes for the decryption, and the following 8
   bytes for the final encryption.  This requires 24 bytes of key data
   (of which 168 bits are actually used).  To implement CBC mode, outer
   chaining MUST be used (i.e., there is only one initialization
   vector).  This is a block cipher with 8-byte blocks.  This algorithm
   is defined in [FIPS-46-3].  Note that since this algorithm only has
   an effective key length of 112 bits ([SCHNEIER]), it does not meet
   the specifications that SSH encryption algorithms should use keys of
   128 bits or more.  However, this algorithm is still REQUIRED for
   historical reasons; essentially, all known implementations at the
   time of this writing support this algorithm, and it is commonly used
   because it is the fundamental interoperable algorithm.  At some
   future time, it is expected that another algorithm, one with better
   strength, will become so prevalent and ubiquitous that the use of
   "3des-cbc" will be deprecated by another STANDARDS ACTION.
-/
def des3Dec (P : Prims) (key block : Bytes) : Bytes :=
  P.blockDec .des (key.take 8)
    (P.blockEnc .des ((key.drop 8).take 8) (P.blockDec .des ((key.drop 16).take 8) block))

/- RFC text (verbatim):
RFC 4344 4:
   The label <cipher>-ctr indicates that the block cipher <cipher> is to
   be used in "stateful-decryption counter" (SDCTR) mode.  Let L be the
   block length of <cipher> in bits.  In stateful-decryption counter
   mode, both the sender and the receiver maintain an internal L-bit
   counter X.  The initial value of X should be the initial IV (as
   computed in Section 7.2 of [RFC4253]) interpreted as an L-bit
   unsigned integer in network-byte-order.  If X=(2**L)-1, then
   "increment X" has the traditional semantics of "set X to 0."  We use
   the notation <X> to mean "convert X to an L-bit string in network-
   byte-order."  Naturally, implementations may differ in how the
   internal value X is stored.  For example, implementations may store X
   as multiple unsigned 32-bit counters.

   To encrypt a packet P=P1||P2||...||Pn (where P1, P2, ..., Pn are each
   blocks of length L), the encryptor first encrypts <X> with <cipher>
   to obtain a block B1.  The block B1 is then XORed with P1 to generate
   the ciphertext block C1.  The counter X is then incremented, and the
   process is repeated for each subsequent block in order to generate
   the entire ciphertext C=C1||C2||...||Cn corresponding to the packet
   P.  Note that the counter X is not included in the ciphertext.  Also
   note that the keystream can be pre-computed and that encryption is
   parallelizable.
-/
/-- RFC 4344 §4: the SDCTR key stream of `n` blocks of `len` bytes from
counter value `x`. "both the sender and the receiver maintain an internal
L-bit counter X. ... If X=(2**L)-1, then "increment X" has the traditional
semantics of "set X to 0."  We use the notation <X> to mean "convert X to an
L-bit string in network-byte-order."" "To encrypt a packet P=P1||P2||...||Pn
(where P1, P2, ..., Pn are each blocks of length L), the encryptor first
encrypts <X> with <cipher> to obtain a block B1.  The block B1 is then XORed
with P1 to generate the ciphertext block C1.  The counter X is then
incremented, and the process is repeated for each subsequent block in order
to generate the entire ciphertext C=C1||C2||...||Cn corresponding to the
packet P." The counter is not reset between packets, so over the stream of
an epoch the i-th block uses <X0 + i mod 2^L>. -/
def ctrKeystream (E : Bytes → Bytes) (len : Nat) : Nat → Nat → Bytes
  | _, 0 => []
  | x, n + 1 => E (beNat len (x % 2 ^ (8 * len))) ++ ctrKeystream E len (x + 1) n

/- RFC text (verbatim):
RFC 4344 4:
   The label <cipher>-ctr indicates that the block cipher <cipher> is to
   be used in "stateful-decryption counter" (SDCTR) mode.  Let L be the
   block length of <cipher> in bits.  In stateful-decryption counter
   mode, both the sender and the receiver maintain an internal L-bit
   counter X.  The initial value of X should be the initial IV (as
   computed in Section 7.2 of [RFC4253]) interpreted as an L-bit
   unsigned integer in network-byte-order.  If X=(2**L)-1, then
   "increment X" has the traditional semantics of "set X to 0."  We use
   the notation <X> to mean "convert X to an L-bit string in network-
   byte-order."  Naturally, implementations may differ in how the
   internal value X is stored.  For example, implementations may store X
   as multiple unsigned 32-bit counters.

   To encrypt a packet P=P1||P2||...||Pn (where P1, P2, ..., Pn are each
   blocks of length L), the encryptor first encrypts <X> with <cipher>
   to obtain a block B1.  The block B1 is then XORed with P1 to generate
   the ciphertext block C1.  The counter X is then incremented, and the
   process is repeated for each subsequent block in order to generate
   the entire ciphertext C=C1||C2||...||Cn corresponding to the packet
   P.  Note that the counter X is not included in the ciphertext.  Also
   note that the keystream can be pre-computed and that encryption is
   parallelizable.

   To decrypt a ciphertext C=C1||C2||...||Cn, the decryptor (who also
   maintains its own copy of X) first encrypts its copy of <X> with
   <cipher> to generate a block B1 and then XORs B1 to C1 to get P1.
   The decryptor then increments its copy of the counter X and repeats
   the above process for each block to obtain the plaintext packet
   P=P1||P2||...||Pn.  As before, the keystream can be pre-computed, and
   decryption is parallelizable.
-/
/-- RFC 4344 §4: SDCTR over a stream `d` with IV `iv`: XOR with the key
stream. "To decrypt a ciphertext C=C1||C2||...||Cn, the decryptor (who also
maintains its own copy of X) first encrypts its copy of <X> with <cipher> to
generate a block B1 and then XORs B1 to C1 to get P1." -/
def ctrXor (E : Bytes → Bytes) (len : Nat) (iv d : Bytes) : Bytes :=
  xorBytes d (ctrKeystream E len (beVal iv) ((d.length + len - 1) / len))

/- RFC text (verbatim):
RFC 4253 6.3:
   An encryption algorithm and a key will be negotiated during the key
   exchange.  When encryption is in effect, the packet length, padding
   length, payload, and padding fields of each packet MUST be encrypted
   with the given algorithm.

   The encrypted data in all packets sent in one direction SHOULD be
   considered a single data stream.  For example, initialization vectors
   SHOULD be passed from the end of one packet to the beginning of the
   next packet.  All ciphers SHOULD use keys with an effective key
   length of 128 bits or more.

   The ciphers in each direction MUST run independently of each other.
   Implementations MUST allow the algorithm for each direction to be
   independently selected, if multiple algorithms are allowed by local
   policy.  In practice however, it is RECOMMENDED that the same
   algorithm be used in both directions.

   The following ciphers are currently defined:

      3des-cbc         REQUIRED          three-key 3DES in CBC mode
      blowfish-cbc     OPTIONAL          Blowfish in CBC mode
      twofish256-cbc   OPTIONAL          Twofish in CBC mode,
                                         with a 256-bit key
      twofish-cbc      OPTIONAL          alias for "twofish256-cbc"
                                         (this is being retained
                                         for historical reasons)
      twofish192-cbc   OPTIONAL          Twofish with a 192-bit key
      twofish128-cbc   OPTIONAL          Twofish with a 128-bit key
      aes256-cbc       OPTIONAL          AES in CBC mode,
                                         with a 256-bit key
      aes192-cbc       OPTIONAL          AES with a 192-bit key
      aes128-cbc       RECOMMENDED       AES with a 128-bit key
      serpent256-cbc   OPTIONAL          Serpent in CBC mode, with
                                         a 256-bit key
      serpent192-cbc   OPTIONAL          Serpent with a 192-bit key
      serpent128-cbc   OPTIONAL          Serpent with a 128-bit key
      arcfour          OPTIONAL          the ARCFOUR stream cipher
                                         with a 128-bit key
      idea-cbc         OPTIONAL          IDEA in CBC mode
      cast128-cbc      OPTIONAL          CAST-128 in CBC mode
      none             OPTIONAL          no encryption; NOT RECOMMENDED

   The "3des-cbc" cipher is three-key triple-DES (encrypt-decrypt-
   encrypt), where the first 8 bytes of the key are used for the first
   encryption, the next 8 bytes for the decryption, and the following 8
   bytes for the final encryption.  This requires 24 bytes of key data
   (of which 168 bits are actually used).  To implement CBC mode, outer
   chaining MUST be used (i.e., there is only one initialization
   vector).  This is a block cipher with 8-byte blocks.  This algorithm
   is defined in [FIPS-46-3].  Note that since this algorithm only has
   an effective key length of 112 bits ([SCHNEIER]), it does not meet
   the specifications that SSH encryption algorithms should use keys of
   128 bits or more.  However, this algorithm is still REQUIRED for
   historical reasons; essentially, all known implementations at the
   time of this writing support this algorithm, and it is commonly used
   because it is the fundamental interoperable algorithm.  At some
   future time, it is expected that another algorithm, one with better
   strength, will become so prevalent and ubiquitous that the use of
   "3des-cbc" will be deprecated by another STANDARDS ACTION.

   The "blowfish-cbc" cipher is Blowfish in CBC mode, with 128-bit keys
   [SCHNEIER].  This is a block cipher with 8-byte blocks.

   The "twofish-cbc" or "twofish256-cbc" cipher is Twofish in CBC mode,
   with 256-bit keys as described [TWOFISH].  This is a block cipher
   with 16-byte blocks.

   The "twofish192-cbc" cipher is the same as above, but with a 192-bit
   key.

   The "twofish128-cbc" cipher is the same as above, but with a 128-bit
   key.

   The "aes256-cbc" cipher is AES (Advanced Encryption Standard)
   [FIPS-197], in CBC mode.  This version uses a 256-bit key.

   The "aes192-cbc" cipher is the same as above, but with a 192-bit key.

   The "aes128-cbc" cipher is the same as above, but with a 128-bit key.

   The "serpent256-cbc" cipher in CBC mode, with a 256-bit key as
   described in the Serpent AES submission.

   The "serpent192-cbc" cipher is the same as above, but with a 192-bit
   key.

   The "serpent128-cbc" cipher is the same as above, but with a 128-bit
   key.

   The "arcfour" cipher is the Arcfour stream cipher with 128-bit keys.
   The Arcfour cipher is believed to be compatible with the RC4 cipher
   [SCHNEIER].  Arcfour (and RC4) has problems with weak keys, and
   should be used with caution.

   The "idea-cbc" cipher is the IDEA cipher in CBC mode [SCHNEIER].

   The "cast128-cbc" cipher is the CAST-128 cipher in CBC mode with a
   128-bit key [RFC2144].

   The "none" algorithm specifies that no encryption is to be done.
   Note that this method provides no confidentiality protection, and it
   is NOT RECOMMENDED.  Some functionality (e.g., password
   authentication) may be disabled for security reasons if this cipher
   is chosen.

RFC 4344 4:
   This document describes the following new methods:

   The label <cipher>-ctr indicates that the block cipher <cipher> is to
   be used in "stateful-decryption counter" (SDCTR) mode.  Let L be the
   block length of <cipher> in bits.  In stateful-decryption counter
   mode, both the sender and the receiver maintain an internal L-bit
   counter X.  The initial value of X should be the initial IV (as
   computed in Section 7.2 of [RFC4253]) interpreted as an L-bit
   unsigned integer in network-byte-order.  If X=(2**L)-1, then
   "increment X" has the traditional semantics of "set X to 0."  We use
   the notation <X> to mean "convert X to an L-bit string in network-
   byte-order."  Naturally, implementations may differ in how the
   internal value X is stored.  For example, implementations may store X
   as multiple unsigned 32-bit counters.

   To encrypt a packet P=P1||P2||...||Pn (where P1, P2, ..., Pn are each
   blocks of length L), the encryptor first encrypts <X> with <cipher>
   to obtain a block B1.  The block B1 is then XORed with P1 to generate
   the ciphertext block C1.  The counter X is then incremented, and the
   process is repeated for each subsequent block in order to generate
   the entire ciphertext C=C1||C2||...||Cn corresponding to the packet
   P.  Note that the counter X is not included in the ciphertext.  Also
   note that the keystream can be pre-computed and that encryption is
   parallelizable.

   To decrypt a ciphertext C=C1||C2||...||Cn, the decryptor (who also
   maintains its own copy of X) first encrypts its copy of <X> with
   <cipher> to generate a block B1 and then XORs B1 to C1 to get P1.
   The decryptor then increments its copy of the counter X and repeats
   the above process for each block to obtain the plaintext packet
   P=P1||P2||...||Pn.  As before, the keystream can be pre-computed, and
   decryption is parallelizable.

   The "aes128-ctr" method uses AES (the Advanced Encryption Standard,
   formerly Rijndael) with 128-bit keys [AES].  The block size is 16
   bytes.

   The "aes192-ctr" method uses AES with 192-bit keys.

   The "aes256-ctr" method uses AES with 256-bit keys.

   The "3des-ctr" method uses three-key triple-DES (encrypt-decrypt-
   encrypt), where the first 8 bytes of the key are used for the first
   encryption, the next 8 bytes for the decryption, and the following 8
   bytes for the final encryption.  This requires 24 bytes of key data
   (of which 168 bits are actually used).  The block size is 8 bytes.
   This algorithm is defined in [DES].

   The "blowfish-ctr" method uses Blowfish with 256-bit keys [SCHNEIER].
   The block size is 8 bytes.  (Note that "blowfish-cbc" from [RFC4253]
   uses 128-bit keys.)

   The "twofish128-ctr" method uses Twofish with 128-bit keys [TWOFISH].
   The block size is 16 bytes.

   The "twofish192-ctr" method uses Twofish with 192-bit keys.

   The "twofish256-ctr" method uses Twofish with 256-bit keys.

   The "serpent128-ctr" method uses the Serpent block cipher [SERPENT]
   with 128-bit keys.  The block size is 16 bytes.

   The "serpent192-ctr" method uses Serpent with 192-bit keys.

   The "serpent256-ctr" method uses Serpent with 256-bit keys.

   The "idea-ctr" method uses the IDEA cipher [SCHNEIER].  The block
   size is 8 bytes.

   The "cast128-ctr" method uses the CAST-128 cipher with 128-bit keys
   [RFC2144].  The block size is 8 bytes.
-/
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
  | .ctr b _ =>
    ⟨ctrXor (P.blockEnc b key) b.blockLen iv, ctrXor (P.blockEnc b key) b.blockLen iv⟩
  | .des3Ctr => ⟨ctrXor (des3Enc P key) 8 iv, ctrXor (des3Enc P key) 8 iv⟩

/- RFC text (verbatim):
RFC 4253 6.4:
   Data integrity is protected by including with each packet a MAC that
   is computed from a shared secret, packet sequence number, and the
   contents of the packet.

   The message authentication algorithm and key are negotiated during
   key exchange.  Initially, no MAC will be in effect, and its length
   MUST be zero.  After key exchange, the 'mac' for the selected MAC
   algorithm will be computed before encryption from the concatenation
   of packet data:

   The MAC algorithms for each direction MUST run independently, and
   implementations MUST allow choosing the algorithm independently for
   both directions.  In practice however, it is RECOMMENDED that the
   same algorithm be used in both directions.

   The value of 'mac' resulting from the MAC algorithm MUST be
   transmitted without encryption as the last part of the packet.  The
   number of 'mac' bytes depends on the algorithm chosen.

   The following MAC algorithms are currently defined:

      hmac-sha1    REQUIRED        HMAC-SHA1 (digest length = key
                                   length = 20)
      hmac-sha1-96 RECOMMENDED     first 96 bits of HMAC-SHA1 (digest
                                   length = 12, key length = 20)
      hmac-md5     OPTIONAL        HMAC-MD5 (digest length = key
                                   length = 16)
      hmac-md5-96  OPTIONAL        first 96 bits of HMAC-MD5 (digest
                                   length = 12, key length = 16)
      none         OPTIONAL        no MAC; NOT RECOMMENDED

   The "hmac-*" algorithms are described in [RFC2104].  The "*-n" MACs
   use only the first n bits of the resulting value.

   SHA-1 is described in [FIPS-180-2] and MD5 is described in [RFC1321].
-/
/-- §6.4 MAC algorithms. -/
inductive MacAlg where
  | none | hmacSha1 | hmacSha1_96 | hmacMd5 | hmacMd5_96
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 4253 6.4:
   Data integrity is protected by including with each packet a MAC that
   is computed from a shared secret, packet sequence number, and the
   contents of the packet.

   The message authentication algorithm and key are negotiated during
   key exchange.  Initially, no MAC will be in effect, and its length
   MUST be zero.  After key exchange, the 'mac' for the selected MAC
   algorithm will be computed before encryption from the concatenation
   of packet data:

   The MAC algorithms for each direction MUST run independently, and
   implementations MUST allow choosing the algorithm independently for
   both directions.  In practice however, it is RECOMMENDED that the
   same algorithm be used in both directions.

   The value of 'mac' resulting from the MAC algorithm MUST be
   transmitted without encryption as the last part of the packet.  The
   number of 'mac' bytes depends on the algorithm chosen.

   The following MAC algorithms are currently defined:

      hmac-sha1    REQUIRED        HMAC-SHA1 (digest length = key
                                   length = 20)
      hmac-sha1-96 RECOMMENDED     first 96 bits of HMAC-SHA1 (digest
                                   length = 12, key length = 20)
      hmac-md5     OPTIONAL        HMAC-MD5 (digest length = key
                                   length = 16)
      hmac-md5-96  OPTIONAL        first 96 bits of HMAC-MD5 (digest
                                   length = 12, key length = 16)
      none         OPTIONAL        no MAC; NOT RECOMMENDED

   The "hmac-*" algorithms are described in [RFC2104].  The "*-n" MACs
   use only the first n bits of the resulting value.

   SHA-1 is described in [FIPS-180-2] and MD5 is described in [RFC1321].
-/
def macAlgOf (n : Bytes) : Option MacAlg :=
  if n = nm "hmac-sha1" then some .hmacSha1
  else if n = nm "hmac-sha1-96" then some .hmacSha1_96
  else if n = nm "hmac-md5" then some .hmacMd5
  else if n = nm "hmac-md5-96" then some .hmacMd5_96
  else if n = nm "none" then some .none
  else none

/- RFC text (verbatim):
RFC 4253 6.4:
   Data integrity is protected by including with each packet a MAC that
   is computed from a shared secret, packet sequence number, and the
   contents of the packet.

   The message authentication algorithm and key are negotiated during
   key exchange.  Initially, no MAC will be in effect, and its length
   MUST be zero.  After key exchange, the 'mac' for the selected MAC
   algorithm will be computed before encryption from the concatenation
   of packet data:

   The MAC algorithms for each direction MUST run independently, and
   implementations MUST allow choosing the algorithm independently for
   both directions.  In practice however, it is RECOMMENDED that the
   same algorithm be used in both directions.

   The value of 'mac' resulting from the MAC algorithm MUST be
   transmitted without encryption as the last part of the packet.  The
   number of 'mac' bytes depends on the algorithm chosen.

   The following MAC algorithms are currently defined:

      hmac-sha1    REQUIRED        HMAC-SHA1 (digest length = key
                                   length = 20)
      hmac-sha1-96 RECOMMENDED     first 96 bits of HMAC-SHA1 (digest
                                   length = 12, key length = 20)
      hmac-md5     OPTIONAL        HMAC-MD5 (digest length = key
                                   length = 16)
      hmac-md5-96  OPTIONAL        first 96 bits of HMAC-MD5 (digest
                                   length = 12, key length = 16)
      none         OPTIONAL        no MAC; NOT RECOMMENDED

   The "hmac-*" algorithms are described in [RFC2104].  The "*-n" MACs
   use only the first n bits of the resulting value.

   SHA-1 is described in [FIPS-180-2] and MD5 is described in [RFC1321].

RFC 4253 6:
      mac
         Message Authentication Code.  If message authentication has
         been negotiated, this field contains the MAC bytes.  Initially,
         the MAC algorithm MUST be "none".
-/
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

/- RFC text (verbatim):
RFC 4253 6.4:
   Data integrity is protected by including with each packet a MAC that
   is computed from a shared secret, packet sequence number, and the
   contents of the packet.

   The message authentication algorithm and key are negotiated during
   key exchange.  Initially, no MAC will be in effect, and its length
   MUST be zero.  After key exchange, the 'mac' for the selected MAC
   algorithm will be computed before encryption from the concatenation
   of packet data:

   The MAC algorithms for each direction MUST run independently, and
   implementations MUST allow choosing the algorithm independently for
   both directions.  In practice however, it is RECOMMENDED that the
   same algorithm be used in both directions.

   The value of 'mac' resulting from the MAC algorithm MUST be
   transmitted without encryption as the last part of the packet.  The
   number of 'mac' bytes depends on the algorithm chosen.

   The following MAC algorithms are currently defined:

      hmac-sha1    REQUIRED        HMAC-SHA1 (digest length = key
                                   length = 20)
      hmac-sha1-96 RECOMMENDED     first 96 bits of HMAC-SHA1 (digest
                                   length = 12, key length = 20)
      hmac-md5     OPTIONAL        HMAC-MD5 (digest length = key
                                   length = 16)
      hmac-md5-96  OPTIONAL        first 96 bits of HMAC-MD5 (digest
                                   length = 12, key length = 16)
      none         OPTIONAL        no MAC; NOT RECOMMENDED

   The "hmac-*" algorithms are described in [RFC2104].  The "*-n" MACs
   use only the first n bits of the resulting value.

   SHA-1 is described in [FIPS-180-2] and MD5 is described in [RFC1321].
-/
def MacAlg.keyLen : MacAlg → Nat
  | .none => 0
  | .hmacSha1 => 20
  | .hmacSha1_96 => 20
  | .hmacMd5 => 16
  | .hmacMd5_96 => 16

/- RFC text (verbatim):
RFC 2104 2:
   We define two fixed and different strings ipad and opad as follows
   (the 'i' and 'o' are mnemonics for inner and outer):

   To compute HMAC over the data `text' we perform

RFC 2104 3:
   The key for HMAC can be of any length (keys longer than B bytes are
   first hashed using H).  However, less than L bytes is strongly
   discouraged as it would decrease the security strength of the
   function.  Keys longer than L bytes are acceptable but the extra
   length would not significantly increase the function strength. (A
   longer key may be advisable if the randomness of the key is
   considered weak.)
-/
/-- HMAC as RFC 2104 §2 defines it, which RFC 4253 §6.4 names: with block
length B (64 bytes for SHA-1 and MD5), a key longer than B is first hashed,
then padded with zeros to B bytes; HMAC = H(K xor opad, H(K xor ipad, text))
with ipad = 0x36 and opad = 0x5C repeated B times. -/
def hmac (H : Bytes → Bytes) (B : Nat) (key text : Bytes) : Bytes :=
  let k := if B < key.length then H key else key
  let k0 := k ++ List.replicate (B - k.length) 0
  H (xorBytes k0 (List.replicate B 0x5C) ++ H (xorBytes k0 (List.replicate B 0x36) ++ text))

/- RFC text (verbatim):
RFC 4253 6.4:
   Data integrity is protected by including with each packet a MAC that
   is computed from a shared secret, packet sequence number, and the
   contents of the packet.

   The message authentication algorithm and key are negotiated during
   key exchange.  Initially, no MAC will be in effect, and its length
   MUST be zero.  After key exchange, the 'mac' for the selected MAC
   algorithm will be computed before encryption from the concatenation
   of packet data:

      mac = MAC(key, sequence_number || unencrypted_packet)

   where unencrypted_packet is the entire packet without 'mac' (the
   length fields, 'payload' and 'random padding'), and sequence_number
   is an implicit packet sequence number represented as uint32.  The
   sequence_number is initialized to zero for the first packet, and is
   incremented after every packet (regardless of whether encryption or
   MAC is in use).  It is never reset, even if keys/algorithms are
   renegotiated later.  It wraps around to zero after every 2^32
   packets.  The packet sequence_number itself is not included in the
   packet sent over the wire.

   The MAC algorithms for each direction MUST run independently, and
   implementations MUST allow choosing the algorithm independently for
   both directions.  In practice however, it is RECOMMENDED that the
   same algorithm be used in both directions.

   The value of 'mac' resulting from the MAC algorithm MUST be
   transmitted without encryption as the last part of the packet.  The
   number of 'mac' bytes depends on the algorithm chosen.

   The following MAC algorithms are currently defined:

      hmac-sha1    REQUIRED        HMAC-SHA1 (digest length = key
                                   length = 20)
      hmac-sha1-96 RECOMMENDED     first 96 bits of HMAC-SHA1 (digest
                                   length = 12, key length = 20)
      hmac-md5     OPTIONAL        HMAC-MD5 (digest length = key
                                   length = 16)
      hmac-md5-96  OPTIONAL        first 96 bits of HMAC-MD5 (digest
                                   length = 12, key length = 16)
      none         OPTIONAL        no MAC; NOT RECOMMENDED

   The "hmac-*" algorithms are described in [RFC2104].  The "*-n" MACs
   use only the first n bits of the resulting value.

   SHA-1 is described in [FIPS-180-2] and MD5 is described in [RFC1321].
-/
/-- "mac = MAC(key, sequence_number || unencrypted_packet)"; "The '*-n' MACs
use only the first n bits of the resulting value." -/
def MacAlg.compute (P : Prims) (key : Bytes) (seq : Nat) (unenc : Bytes) : MacAlg → Bytes
  | .none => []
  | .hmacSha1 => hmac (HashAlg.run .sha1) 64 key (macInput seq unenc)
  | .hmacSha1_96 => (hmac (HashAlg.run .sha1) 64 key (macInput seq unenc)).take 12
  | .hmacMd5 => hmac P.md5 64 key (macInput seq unenc)
  | .hmacMd5_96 => (hmac P.md5 64 key (macInput seq unenc)).take 12

/- RFC text (verbatim):
RFC 4253 6.2:
   If compression has been negotiated, the 'payload' field (and only it)
   will be compressed using the negotiated algorithm.  The
   'packet_length' field and 'mac' will be computed from the compressed
   payload.  Encryption will be done after compression.

      none     REQUIRED        no compression
      zlib     OPTIONAL        ZLIB (LZ77) compression

   The "zlib" compression is described in [RFC1950] and in [RFC1951].
   The compression context is initialized after each key exchange, and
   is passed from one packet to the next, with only a partial flush
   being performed at the end of each packet.  A partial flush means
   that the current compressed block is ended and all data will be
   output.  If the current block is not a stored block, one or more
   empty blocks are added after the current block to ensure that there
   are at least 8 bits, counting from the start of the end-of-block code
   of the current block to the end of the packet payload.
-/
/-- §6.2 compression methods. -/
inductive CompAlg where
  | none | zlib
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 4253 6.2:
   If compression has been negotiated, the 'payload' field (and only it)
   will be compressed using the negotiated algorithm.  The
   'packet_length' field and 'mac' will be computed from the compressed
   payload.  Encryption will be done after compression.

      none     REQUIRED        no compression
      zlib     OPTIONAL        ZLIB (LZ77) compression

   The "zlib" compression is described in [RFC1950] and in [RFC1951].
   The compression context is initialized after each key exchange, and
   is passed from one packet to the next, with only a partial flush
   being performed at the end of each packet.  A partial flush means
   that the current compressed block is ended and all data will be
   output.  If the current block is not a stored block, one or more
   empty blocks are added after the current block to ensure that there
   are at least 8 bits, counting from the start of the end-of-block code
   of the current block to the end of the packet payload.
-/
def compAlgOf (n : Bytes) : Option CompAlg :=
  if n = nm "none" then some .none else if n = nm "zlib" then some .zlib else none

/- RFC text (verbatim):
RFC 4253 6.1:
   All implementations MUST be able to process packets with an
   uncompressed payload length of 32768 bytes or less and a total packet
   size of 35000 bytes or less (including 'packet_length',
   'padding_length', 'payload', 'random padding', and 'mac').  The
   maximum of 35000 bytes is an arbitrarily chosen value that is larger
   than the uncompressed length noted above.  Implementations SHOULD
   support longer packets, where they might be needed.  For example, if
   an implementation wants to send a very large number of certificates,
   the larger packets MAY be sent if the identification string indicates
   that the other party is able to process them.  However,
   implementations SHOULD check that the packet length is reasonable in
   order for the implementation to avoid denial of service and/or buffer
   overflow attacks.
-/
/-- The packet-size limits of a receiver: largest uncompressed payload and
largest total packet. -/
structure Limits where
  payload : Nat
  total : Nat

/- RFC text (verbatim):
RFC 4253 6.1:
   All implementations MUST be able to process packets with an
   uncompressed payload length of 32768 bytes or less and a total packet
   size of 35000 bytes or less (including 'packet_length',
   'padding_length', 'payload', 'random padding', and 'mac').  The
   maximum of 35000 bytes is an arbitrarily chosen value that is larger
   than the uncompressed length noted above.  Implementations SHOULD
   support longer packets, where they might be needed.  For example, if
   an implementation wants to send a very large number of certificates,
   the larger packets MAY be sent if the identification string indicates
   that the other party is able to process them.  However,
   implementations SHOULD check that the packet length is reasonable in
   order for the implementation to avoid denial of service and/or buffer
   overflow attacks.
-/
/-- §6.1: "All implementations MUST be able to process packets with an
uncompressed payload length of 32768 bytes or less and a total packet size of
35000 bytes or less (including 'packet_length', 'padding_length', 'payload',
'random padding', and 'mac')". -/
def RecvLimits (L : Limits) : Prop := 32768 ≤ L.payload ∧ 35000 ≤ L.total

/- RFC text (verbatim):
RFC 4253 6.1:
   All implementations MUST be able to process packets with an
   uncompressed payload length of 32768 bytes or less and a total packet
   size of 35000 bytes or less (including 'packet_length',
   'padding_length', 'payload', 'random padding', and 'mac').  The
   maximum of 35000 bytes is an arbitrarily chosen value that is larger
   than the uncompressed length noted above.  Implementations SHOULD
   support longer packets, where they might be needed.  For example, if
   an implementation wants to send a very large number of certificates,
   the larger packets MAY be sent if the identification string indicates
   that the other party is able to process them.  However,
   implementations SHOULD check that the packet length is reasonable in
   order for the implementation to avoid denial of service and/or buffer
   overflow attacks.
-/
/-- What a sender may assume of its peer, unless "the identification string
indicates that the other party is able to process" more (§6.1). -/
def defaultPeerLimits : Limits := ⟨32768, 35000⟩

/-! ## RFC 4253 §10 service names (the rules are in `ServiceTraceOk`) -/

/- RFC text (verbatim):
RFC 4253 10:
   Currently, the following names have been reserved:
-/
def serviceUserauth : Bytes := nm "ssh-userauth"
/- RFC text (verbatim):
RFC 4253 10:
   Currently, the following names have been reserved:
-/
def serviceConnection : Bytes := nm "ssh-connection"

/-! ## RFC 4252 authentication -/

/- RFC text (verbatim):
RFC 4252 7:
   The value of 'signature' is a signature by the corresponding private
   key over the following data, in the following order:

      string    session identifier
      byte      SSH_MSG_USERAUTH_REQUEST
      string    user name
      string    service name
      string    "publickey"
      boolean   TRUE
      string    public key algorithm name
      string    public key to be used for authentication
-/
/-- RFC 4252 §7: the data signed for "publickey", in the order of the block
above: the session identifier (a string), the byte SSH_MSG_USERAUTH_REQUEST,
the strings user name, service name and "publickey", the boolean TRUE, and
the strings public key algorithm name and public key to be used for
authentication. -/
def publickeySignedData (sid user service alg key : Bytes) : Bytes :=
  encStr sid ++ [50] ++ encStr user ++ encStr service ++ encStr (nm "publickey") ++
  encBool true ++ encStr alg ++ encStr key

/- RFC text (verbatim):
RFC 4252 9:
   The value of 'signature' is a signature with the private host key of
   the following data, in this order:

      string    session identifier
      byte      SSH_MSG_USERAUTH_REQUEST
      string    user name
      string    service name
      string    "hostbased"
      string    public key algorithm for host key
      string    public host key and certificates for client host
      string    client host name expressed as the FQDN in US-ASCII
      string    user name on the client host in ISO-10646 UTF-8 encoding
                 [RFC3629]
-/
/-- RFC 4252 §9: the data signed for "hostbased". -/
def hostbasedSignedData (sid user service alg hostKey hostName clientUser : Bytes) : Bytes :=
  encStr sid ++ [50] ++ encStr user ++ encStr service ++ encStr (nm "hostbased") ++
  encStr alg ++ encStr hostKey ++ encStr hostName ++ encStr clientUser

/-! ## RFC examples and rejection checks

These checks use the literal complete encodings in RFC 4251 section 5,
including each length prefix. The earlier checks also retain the RFC 4253
section 4.2 identification and RFC 4251 section 6 naming examples.
-/

/- RFC text (verbatim):
RFC 4251 5:
      Represents a 32-bit unsigned integer.  Stored as four bytes in the
      order of decreasing significance (network byte order).  For
      example: the value 699921578 (0x29b7f4aa) is stored as 29 b7 f4
      aa.
-/
example : pU32 [0x29, 0xb7, 0xf4, 0xaa] = .ok (699921578, []) := by rfl
/- RFC text (verbatim):
RFC 4251 5:
      Strings are also used to store text.  In that case, US-ASCII is
      used for internal names, and ISO-10646 UTF-8 for text that might
      be displayed to the user.  The terminating null character SHOULD
      NOT normally be stored in the string.  For example: the US-ASCII
      string "testing" is represented as 00 00 00 07 t e s t i n g.  The
      UTF-8 mapping does not alter the encoding of US-ASCII characters.
-/
example : encStr (nm "testing") = [0, 0, 0, 7, 116, 101, 115, 116, 105, 110, 103] ∧
    pStr [0, 0, 0, 7, 116, 101, 115, 116, 105, 110, 103] = .ok (nm "testing", []) := ⟨by decide, rfl⟩
/- RFC text (verbatim):
RFC 4251 5:
         0                  00 00 00 00
-/
example : encMpint 0 = [0, 0, 0, 0] ∧
    pMpint [0, 0, 0, 0] = .ok (0, []) := ⟨by decide, rfl⟩
/- RFC text (verbatim):
RFC 4251 5:
         9a378f9b2e332a7    00 00 00 08 09 a3 78 f9 b2 e3 32 a7
-/
example : encMpint 0x9a378f9b2e332a7 =
      [0, 0, 0, 8, 0x09, 0xa3, 0x78, 0xf9, 0xb2, 0xe3, 0x32, 0xa7] ∧
    pMpint [0, 0, 0, 8, 0x09, 0xa3, 0x78, 0xf9, 0xb2, 0xe3, 0x32, 0xa7] =
      .ok (0x9a378f9b2e332a7, []) := ⟨by decide, rfl⟩
/- RFC text (verbatim):
RFC 4251 5:
         80                 00 00 00 02 00 80
-/
example : encMpint 0x80 = [0, 0, 0, 2, 0, 0x80] ∧
    pMpint [0, 0, 0, 2, 0, 0x80] = .ok (0x80, []) := ⟨by decide, rfl⟩
/- RFC text (verbatim):
RFC 4251 5:
         -1234              00 00 00 02 ed cc
-/
example : encMpint (-0x1234) = [0, 0, 0, 2, 0xed, 0xcc] ∧
    pMpint [0, 0, 0, 2, 0xed, 0xcc] = .ok (-0x1234, []) := ⟨by decide, rfl⟩
/- RFC text (verbatim):
RFC 4251 5:
         -deadbeef          00 00 00 05 ff 21 52 41 11
-/
example : encMpint (-0xdeadbeef) = [0, 0, 0, 5, 0xff, 0x21, 0x52, 0x41, 0x11] ∧
    pMpint [0, 0, 0, 5, 0xff, 0x21, 0x52, 0x41, 0x11] = .ok (-0xdeadbeef, []) := ⟨by decide, rfl⟩
/- RFC text (verbatim):
RFC 4251 5:
       (), the empty name-list    00 00 00 00
-/
example : encNameList [] = [0, 0, 0, 0] ∧
    pNameList [0, 0, 0, 0] = .ok ([], []) := ⟨by decide, rfl⟩
/- RFC text (verbatim):
RFC 4251 5:
       ("zlib")                   00 00 00 04 7a 6c 69 62
-/
example : encNameList [nm "zlib"] = [0, 0, 0, 4, 0x7a, 0x6c, 0x69, 0x62] ∧
    pNameList [0, 0, 0, 4, 0x7a, 0x6c, 0x69, 0x62] = .ok ([nm "zlib"], []) := ⟨by decide, rfl⟩
/- RFC text (verbatim):
RFC 4251 5:
       ("zlib,none")              00 00 00 09 7a 6c 69 62 2c 6e 6f 6e 65
-/
example : encNameList [nm "zlib", nm "none"] =
      [0, 0, 0, 9, 0x7a, 0x6c, 0x69, 0x62, 0x2c, 0x6e, 0x6f, 0x6e, 0x65] ∧
    pNameList [0, 0, 0, 9, 0x7a, 0x6c, 0x69, 0x62, 0x2c, 0x6e, 0x6f, 0x6e, 0x65] =
      .ok ([nm "zlib", nm "none"], []) := ⟨by decide, rfl⟩

/- RFC text (verbatim):
RFC 4254 5.2:
   Data transfer is done with messages of the following type.
-/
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

/- RFC text (verbatim):
RFC 4251 5:
      Arbitrary length binary string.  Strings are allowed to contain
      arbitrary binary data, including null characters and 8-bit
      characters.  They are stored as a uint32 containing its length
      (number of bytes that follow) and zero (= empty string) or more
      bytes that are the value of the string.  Terminating null
      characters are not used.

      Strings are also used to store text.  In that case, US-ASCII is
      used for internal names, and ISO-10646 UTF-8 for text that might
      be displayed to the user.  The terminating null character SHOULD
      NOT normally be stored in the string.  For example: the US-ASCII
      string "testing" is represented as 00 00 00 07 t e s t i n g.  The
      UTF-8 mapping does not alter the encoding of US-ASCII characters.

      Represents multiple precision integers in two's complement format,
      stored as a string, 8 bits per byte, MSB first.  Negative numbers
      have the value 1 as the most significant bit of the first byte of
      the data partition.  If the most significant bit would be set for
      a positive number, the number MUST be preceded by a zero byte.
      Unnecessary leading bytes with the value 0 or 255 MUST NOT be
      included.  The value zero MUST be stored as a string with zero
      bytes of data.

      By convention, a number that is used in modular computations in
      Z_n SHOULD be represented in the range 0 <= x < n.

      A string containing a comma-separated list of names.  A name-list
      is represented as a uint32 containing its length (number of bytes
      that follow) followed by a comma-separated list of zero or more
      names.  A name MUST have a non-zero length, and it MUST NOT
      contain a comma (",").  As this is a list of names, all of the
      elements contained are names and MUST be in US-ASCII.  Context may
      impose additional restrictions on the names.  For example, the
      names in a name-list may have to be a list of valid algorithm
      identifiers (see Section 6 below), or a list of [RFC3066] language
      tags.  The order of the names in a name-list may or may not be
      significant.  Again, this depends on the context in which the list
      is used.  Terminating null characters MUST NOT be used, neither
      for the individual names, nor for the list as a whole.
-/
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

/- RFC text (verbatim):
RFC 4251 5:
      A boolean value is stored as a single byte.  The value 0
      represents FALSE, and the value 1 represents TRUE.  All non-zero
      values MUST be interpreted as TRUE; however, applications MUST NOT
      store values other than 0 and 1.
-/
example : pBool [0] = .ok (false, []) ∧ pBool [255] = .ok (true, []) := ⟨rfl, rfl⟩

/- RFC text (verbatim):
RFC 4251 6:
   o  Names that do not contain an at-sign ("@") are reserved to be
      assigned by IETF CONSENSUS.  Examples include "3des-cbc", "sha-1",
      "hmac-sha1", and "zlib" (the doublequotes are not part of the
      name).  Names of this format are only valid if they are first
      registered with the IANA.  Registered names MUST NOT contain an
      at-sign ("@"), comma (","), whitespace, control characters (ASCII
      codes 32 or less), or the ASCII code 127 (DEL).  Names are case-
      sensitive, and MUST NOT be longer than 64 characters.
-/
/-- RFC 4251 section 6 also illustrates these registered spellings; this
checks their syntax, not the administrative fact of registration. -/
example : validAlgName (nm "sha-1") = true ∧ validAlgName (nm "hmac-sha1") = true ∧
    validAlgName (nm "zlib") = true := by decide

/- RFC text (verbatim):
RFC 4252 5:
   The following 'method name' values are defined.

      "publickey"             REQUIRED
      "password"              OPTIONAL
      "hostbased"             OPTIONAL
      "none"                  NOT RECOMMENDED

RFC 4252 7:
      byte      SSH_MSG_USERAUTH_REQUEST
      string    user name in ISO-10646 UTF-8 encoding [RFC3629]
      string    service name in US-ASCII
      string    "publickey"
      boolean   FALSE
      string    public key algorithm name
      string    public key blob

      byte      SSH_MSG_USERAUTH_REQUEST
      string    user name
      string    service name
      string    "publickey"
      boolean   TRUE
      string    public key algorithm name
      string    public key to be used for authentication
      string    signature

RFC 4252 8:
      byte      SSH_MSG_USERAUTH_REQUEST
      string    user name
      string    service name
      string    "password"
      boolean   FALSE
      string    plaintext password in ISO-10646 UTF-8 encoding [RFC3629]

      byte      SSH_MSG_USERAUTH_REQUEST
      string    user name
      string    service name
      string    "password"
      boolean   TRUE
      string    plaintext old password in ISO-10646 UTF-8 encoding
                 [RFC3629]
      string    plaintext new password in ISO-10646 UTF-8 encoding
                 [RFC3629]

RFC 4252 9:
      byte      SSH_MSG_USERAUTH_REQUEST
      string    user name
      string    service name
      string    "hostbased"
      string    public key algorithm for host key
      string    public host key and certificates for client host
      string    client host name expressed as the FQDN in US-ASCII
      string    user name on the client host in ISO-10646 UTF-8 encoding
                 [RFC3629]
      string    signature
-/
def methodName : AuthMethod → Bytes
  | .methodNone => nm "none"
  | .publickeyQuery .. | .publickeySigned .. => nm "publickey"
  | .password _ | .passwordChange .. => nm "password"
  | .hostbased .. => nm "hostbased"
  | .other n _ => n

/- RFC text (verbatim):
RFC 4254 4:
      byte      SSH_MSG_GLOBAL_REQUEST
      string    request name in US-ASCII only
      boolean   want reply
      ....      request-specific data follows

      byte      SSH_MSG_REQUEST_SUCCESS
      ....     response specific data

      byte      SSH_MSG_REQUEST_FAILURE

RFC 4254 5.1:
      byte      SSH_MSG_CHANNEL_OPEN
      string    channel type in US-ASCII only
      uint32    sender channel
      uint32    initial window size
      uint32    maximum packet size
      ....      channel type specific data follows

      byte      SSH_MSG_CHANNEL_OPEN_CONFIRMATION
      uint32    recipient channel
      uint32    sender channel
      uint32    initial window size
      uint32    maximum packet size
      ....      channel type specific data follows

      byte      SSH_MSG_CHANNEL_OPEN_FAILURE
      uint32    recipient channel
      uint32    reason code
      string    description in ISO-10646 UTF-8 encoding [RFC3629]
      string    language tag [RFC3066]

RFC 4254 5.2:
      byte      SSH_MSG_CHANNEL_WINDOW_ADJUST
      uint32    recipient channel
      uint32    bytes to add

      byte      SSH_MSG_CHANNEL_EXTENDED_DATA
      uint32    recipient channel
      uint32    data_type_code
      string    data

RFC 4254 5.3:
      byte      SSH_MSG_CHANNEL_EOF
      uint32    recipient channel

      byte      SSH_MSG_CHANNEL_CLOSE
      uint32    recipient channel

RFC 4254 5.4:
      byte      SSH_MSG_CHANNEL_REQUEST
      uint32    recipient channel
      string    request type in US-ASCII characters only
      boolean   want reply
      ....      type-specific data follows

      byte      SSH_MSG_CHANNEL_SUCCESS
      uint32    recipient channel
      byte      SSH_MSG_CHANNEL_FAILURE
      uint32    recipient channel

RFC 4254 5.2:
   Data transfer is done with messages of the following type.
-/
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

/-! ## Packets: the padding, and checks

RFC 4253 §6 constrains the padding of a sent packet only by its length.
The stream-level rules (key epochs, compression, one cipher stream per
epoch) are `DirectionWire` and its uses in `SshConnection`. -/

/- States no RFC rule: a lemma about `unencryptedPacket`, the packet format quoted above it. -/
/-- The length of a framed packet depends on the payload and on the padding
only through its length. -/
theorem unencryptedPacket_length (payload p q : Bytes) (h : p.length = q.length) :
    (unencryptedPacket payload p).length = (unencryptedPacket payload q).length := by
  simp [unencryptedPacket, h]

/- RFC text (verbatim):
RFC 4253 6:
      random padding
         Arbitrary-length padding, such that the total length of
         (packet_length || padding_length || payload || random padding)
         is a multiple of the cipher block size or 8, whichever is
         larger.  There MUST be at least four bytes of padding.  The
         padding SHOULD consist of random bytes.  The maximum amount of
         padding is 255 bytes.
-/
/-- §6: the padding of a sent packet is constrained only by its length, so
any pool of at least 255 bytes holds a padding that frames a payload some
packet carries, given a MAC of fixed length. -/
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

/- RFC text (verbatim):
RFC 4254 5.2:
   Data transfer is done with messages of the following type.
-/
example : RecvAllowed { kex := none, auth := .other } [94, 0, 0, 0, 7, 0, 0, 0, 3, 102, 111, 111]
    (.accept (.channelData 7 (nm "foo"))) := rfl

/- RFC text (verbatim):
RFC 4253 6:
      random padding
         Arbitrary-length padding, such that the total length of
         (packet_length || padding_length || payload || random padding)
         is a multiple of the cipher block size or 8, whichever is
         larger.  There MUST be at least four bytes of padding.  The
         padding SHOULD consist of random bytes.  The maximum amount of
         padding is 255 bytes.

      mac
         Message Authentication Code.  If message authentication has
         been negotiated, this field contains the MAC bytes.  Initially,
         the MAC algorithm MUST be "none".
-/
example : SendPacket Framing.initial 35000 0 [21]
    (unencryptedPacket [21] (List.replicate 10 0)) [] :=
  ⟨List.replicate 10 0, by decide, by decide, by decide, by decide, by decide, rfl, rfl, rfl,
    by decide⟩

end Ssh
