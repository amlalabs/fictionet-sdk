import SshConnection

/-!
# SSH: the SHOULD, SHOULD NOT and RECOMMENDED rules

The MUST rules of the SSH RFCs are `Ssh.ConnOk` and `Ssh.PartyLive`
(`SshConnection`). This file states the rules the RFCs give at the levels
SHOULD, SHOULD NOT, RECOMMENDED and NOT RECOMMENDED (RFC 2119), each as its
RFC states it, with the RFC's text copied above it. None of them is a
conjunct of `ConnOk`: a party that breaks one still conforms to the RFC (RFC
2119 section 3: "there may exist valid reasons in particular circumstances
to ignore a particular item, but the full implications must be understood
and carefully weighed before choosing a different course"). An
implementation states which of them it takes.

Some rules speak of things a party's trace does not record: a clock, what is
waiting in the network buffers, what a client shows its user, the bytes of
each packet on the wire, or a party's intent to send no more data. Those are
parameters here, named after what the RFC says.

| RFC section | Rule | Definition |
| --- | --- | --- |
| 4251 4.1 | Each server host SHOULD have a host key | `ServerHostKeyOk` |
| 4251 9.2, 4253 4.2, 4252 5.4 | Displayed text has control characters replaced; banners shown by default | `DisplaySafe`, `DisplayFilterOk`, `BannerDisplayOk` |
| 4251 9.3.1 | With CBC and no unsent packets, send IGNORE | `CbcIgnoreOk` |
| 4251 9.3.2 | Rekey after 2^28 packets at the very most | `rekeyPackets`, `RekeyPacketsOk` |
| 4253 4.2 | Preamble lines end in CR LF and are UTF-8 | `ServerPreambleOk`, `GreetingRecommendedOk` |
| 4253 5.1 | Compatibility mode: no CR, nothing more until the client's line | `GreetingRecommendedOk`, `CompatWaitOk` |
| 4253 6 | Random padding | `PaddingRandomOk` |
| 4253 6 | Decrypt the length after the first max(8, block) bytes | `LengthEarlyOk` |
| 4253 6.3, 6.4, 6.6; 4344 4; 9142 3.5, 4; 8709 3; 4252 8 | Algorithms to implement | `RecommendedAlgorithmsOk` |
| 4253 7.1 | Language lists empty unless needed | `LanguagesOk` |
| 4253 9 | Rekey after each gigabyte or hour | `rekeyBytes`, `rekeyMillis`, `RekeyIntervalOk` |
| 4253 10 | A rejected service request gets a DISCONNECT | `ServiceRejectDisconnectOk` |
| 4344 3.1 | At most 2^32 packets sent under one set of keys; attempt a rekey before receiving more than 2^32 | `rekeySendPackets`, `rekeyReceived`, `SendRekeyOk`, `RecvRekeyAttemptOk` |
| 4344 3.2 | At most 2^(L/4) blocks under one key for L of 128 or more | `BlockRekeyOk` |
| 4252 4 | Authentication timeout (10 minutes) and attempt limit (20) | `authTimeout`, `authAttempts`, `AuthTimeoutOk`, `AuthAttemptsOk` |
| 4252 5.1 | Completed methods not listed; only useful methods listed | `CanContinueOk`, `ServerAuthRecommended` |
| 4252 5.1 | Requests after SUCCESS silently ignored | `SilentAfterSuccessOk` |
| 4252 8 | No password authentication without confidentiality; no password change without confidentiality and MAC | `passwordAllowed`, `PasswordDisabledOk` |
| 4252 9 | Check the network address against the client host name | `HostbasedAddressChecked` |
| 4254 5.3 | Send CHANNEL_EOF when no more data will be sent | `ChannelEofOk` |
| 4254 5.3 | Data sent before CLOSE is delivered | `DataDeliveredOk` |
| 4254 8 | IGNPAR argument 0 or 1 | `IgnparOk` |
| 4254 6.1, 7.1, 7.2 | Clients reject session opens, forwarding requests and direct-tcpip opens | `ClientRejectsOk` |
| 4253 11.3 | DEBUG with always_display shown; others not unless requested | `DebugDisplayOk` |
| 4254 5.1 | Locally assigned reason codes for understood local channel types | `LocalReasonOk` |
| 4254 6.2, 6.5 | Clients ignore pty, shell, exec and subsystem requests; replies to these requested | `ClientIgnoresSessionRequestsOk` |
| 4254 6.3.1 | Fake, random X11 cookie | `X11FakeCookieOk` |
| 4254 6.4 | Environment variables only from a list or after dropping privileges (lower case) | `EnvPolicyOk` |
| 4254 6.9 | Ignore signals where not implemented | `SignalIgnoredOk` |
| 4254 7.1 | Privileged ports only for privileged users (lower case) | `PrivilegedForwardOk` |
| 4254 8 | Clients send every mode they know | `ClientModesOk` |
| 4344 3.2 (receiving) | Attempt a rekey before receiving more than 2^(L/4) blocks (lower case) | `RecvBlockRekeyAttemptOk` |
| 4254 6.7 | No response to window-change | `WindowChangeNoReplyOk` |
| 4252 8 | Normalize passwords and user names with RFC 4013 | `PasswordNormalizedOk` |
| 8270 3; 4419 3 | Group exchange: request sizes, returned group size, generator | `GexRequestOk`, `GexGroupSizeOk`, `GexGeneratorOk` |
| 8308 3.1, 8332 3.3 | Servers send "server-sig-algs" | `ServerSigAlgsSentOk` |
| 9142 3.5 | ext-info-c and ext-info-s implemented | `ExtInfoOfferedOk` |
| strict KEX 3.1 | Offer both the standard and pre-standard strict KEX names | `StrictNamesOk` |
-/

namespace Ssh

/-! ## RFC 4251 -/

/- RFC text (verbatim):
RFC 4251 4.1:
     Each server host SHOULD have a host key.  Hosts MAY have multiple
     host keys using multiple different algorithms.  Multiple hosts MAY
     share the same host key.  If a host has keys at all, it MUST have at
     least one key that uses each REQUIRED public key algorithm (DSS
     [FIPS-186-2]).
-/
/-- A server has at least one host key. The MUST of the same paragraph is
`HostKeysHeldOk`. -/
def ServerHostKeyOk (c : Conn) : Prop :=
  c.side = .server → ∃ alg key, c.hostKeys alg = some key

/- RFC text (verbatim):
RFC 4251 9.2:
     When displaying text to a user, such as error or debug messages, the
     client software SHOULD replace any control characters (except tab,
     carriage return, and newline) with safe sequences to avoid attacks by
     sending terminal control characters.
-/
/-- A control character of US-ASCII other than tab (9), carriage return (13)
and newline (10): 0 to 31, and DEL (127). -/
def unsafeAsciiControl (b : UInt8) : Bool :=
  (b < 32 && b != 9 && b != 10 && b != 13) || b == 127

/-- No C1 control character (U+0080 to U+009F, UTF-8 bytes C2 80 to C2 9F). -/
def noC1Control (text : Bytes) : Bool :=
  (text.zip text.tail).all (fun (a, b) => !(a == 0xC2 && 0x80 ≤ b && b ≤ 0x9F))

/-- Text that is safe to display: valid UTF-8 (the SSH strings shown to a
user are ISO-10646 UTF-8, RFC 4251 section 5) with no control character
other than tab, carriage return and newline. -/
def DisplaySafe (text : Bytes) : Prop :=
  validUtf8 text = true ∧ text.all (fun b => !unsafeAsciiControl b) = true ∧
    noC1Control text = true

/-- What a client shows its user for a received text is always safe to
display: control characters are replaced. -/
def DisplayFilterOk (filter : Bytes → Bytes) : Prop := ∀ text, DisplaySafe (filter text)

/- RFC text (verbatim):
RFC 4251 9.3.1:
     In the optimal case, an implementer would need to add an extra packet
     only if the packet has been sent out onto the network and there are
     no other packets waiting for transmission.  Implementers may wish to
     check if there are any unsent packets awaiting transmission;
     unfortunately, it is not normally easy to obtain this information
     from the kernel or buffers.  If there are no unsent packets, then a
     packet containing SSH_MSG_IGNORE SHOULD be sent.  If a new packet is
     added to the stream every time the attacker knows the IV that is
     supposed to be used for the next packet, then the attacker will not
     be able to guess the correct IV, thus the attack will never be
     successful.
-/
/-- A CBC cipher of RFC 4253 section 6.3. -/
def CipherAlg.isCbc : CipherAlg → Bool
  | .des3Cbc => true
  | .cbc _ _ => true
  | _ => false

/-- `nothingUnsent j`: when this party sends the event at position j, no
packet of its own is waiting for transmission (the kernel and buffer state
the RFC refers to). Under a CBC send cipher, a packet sent with nothing
unsent is an IGNORE. -/
def CbcIgnoreOk (P : Prims) (c : Conn) (nothingUnsent : Nat → Bool) : Prop :=
  ∀ j m, c.trace[j]? = some (Ev.send m) → nothingUnsent j = true →
    (epochAt c.dirs.1 (c.kexOutputs P)
      (sendPositions (c.trace.take j) isNewkeysMsg).length).any (fun s => s.cipher.isCbc) = true →
    ∃ d, m = .ignore d

/- RFC text (verbatim):
RFC 4251 9.3.2:
     Because MACs use a 32-bit sequence number, they might start to leak
     information after 2**32 packets have been sent.  However, following
     the rekeying recommendations should prevent this attack.  The
     transport protocol [SSH-TRANS] recommends rekeying after one gigabyte
     of data, and the smallest possible packet is 16 bytes.  Therefore,
     rekeying SHOULD happen after 2**28 packets at the very most.
-/
def rekeyPackets : Nat := 2 ^ 28

/-- At most 2^28 packets of a direction (`payloads`, as in `epochIdx`) under
one set of keys. -/
def RekeyPacketsOk (payloads : List Bytes) : Prop :=
  ∀ e, (epochIdxs payloads e).length ≤ rekeyPackets

/-! ## RFC 4253 -/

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
/-- The server's preamble lines (as in `ServerGreetingSendValid`: the line
and whether it ends in CR LF) end in CR LF and are UTF-8. A client that shows
them filters them (`DisplayFilterOk`). -/
def ServerPreambleOk (pre : List (Bytes × Bool)) : Prop :=
  ∀ l ∈ pre, l.2 = true ∧ validUtf8 l.1 = true

/- RFC text (verbatim):
RFC 4253 5.1:
     Server implementations MAY support a configurable compatibility flag
     that enables compatibility with old versions.  When this flag is on,
     the server SHOULD identify its 'protoversion' as "1.99".  Clients
     using protocol 2.0 MUST be able to identify this as identical to
     "2.0".  In this mode, the server SHOULD NOT send the Carriage Return
     character (ASCII 13) after the identification string.
-/
/-- The greeting a server sends: its preamble lines follow
`ServerPreambleOk`, and in the compatibility mode ("1.99") its
identification ends in LF without CR. -/
def GreetingRecommendedOk (side : Side) (i : Ident) (greeting : Bytes) : Prop :=
  side = .server →
    (i.proto = nm "1.99" → greeting = identBody i ++ [10]) ∧
    (i.proto ≠ nm "1.99" → ∃ pre, ServerGreetingSendValid pre i greeting ∧ ServerPreambleOk pre)

/- RFC text (verbatim):
RFC 4253 5.1:
     In the compatibility mode, the server SHOULD NOT send any further
     data after sending its identification string until it has received an
     identification string from the client.  The server can then determine
     whether the client is using an old protocol, and can revert to the
     old protocol if required.  In the compatibility mode, the server MUST
     NOT send additional data before the identification string.
-/
/-- `peerIdentAt`: the trace position by which the client's identification
string had been received (the trace records packets, not the
identification). In the compatibility mode the server sends no packet
before it. The MUST of the paragraph is `ServerGreetingSendValid`. -/
def CompatWaitOk (c : Conn) (peerIdentAt : Nat) : Prop :=
  c.side = .server → c.ownIdent.proto = nm "1.99" →
    ∀ j m, c.trace[j]? = some (Ev.send m) → peerIdentAt ≤ j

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
/-- `paddings[i]` is the padding of the i-th packet a party sends (the
padding of `SendPacket`); `random i n` is the external random source's draw
of n bytes for packet i. Randomness is a contract of that source, as for
`Prims.randomCookie`. The MUST rules of the paragraph are `SendPacket`. -/
def PaddingRandomOk (random : Nat → Nat → Bytes) (paddings : List Bytes) : Prop :=
  ∀ i p, paddings[i]? = some p → p = random i p.length

/- RFC text (verbatim):
RFC 4253 6:
     The minimum size of a packet is 16 (or the cipher block size,
     whichever is larger) bytes (plus 'mac').  Implementations SHOULD
     decrypt the length after receiving the first 8 (or cipher block size,
     whichever is larger) bytes of a packet.
-/
/-- `lengthOf bytes`: the packet_length a receiver decrypts from the first
bytes it has received of a packet, under framing `f`. It is known from the
first max(8, block size) bytes: more bytes do not change it. -/
def LengthEarlyOk (f : Framing) (lengthOf : Bytes → Option Nat) : Prop :=
  ∀ first more, first.length = max 8 f.blockSize →
    (lengthOf first).isSome = true ∧ lengthOf (first ++ more) = lengthOf first

/- RFC text (verbatim):
RFC 4253 6.3:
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

RFC 4253 6.4:
        hmac-sha1    REQUIRED        HMAC-SHA1 (digest length = key
                                     length = 20)
        hmac-sha1-96 RECOMMENDED     first 96 bits of HMAC-SHA1 (digest
                                     length = 12, key length = 20)
        hmac-md5     OPTIONAL        HMAC-MD5 (digest length = key
                                     length = 16)
        hmac-md5-96  OPTIONAL        first 96 bits of HMAC-MD5 (digest
                                     length = 12, key length = 16)
        none         OPTIONAL        no MAC; NOT RECOMMENDED

RFC 4253 6.6:
     ssh-dss           REQUIRED     sign   Raw DSS Key
     ssh-rsa           RECOMMENDED  sign   Raw RSA Key
     pgp-sign-rsa      OPTIONAL     sign   OpenPGP certificates (RSA key)
     pgp-sign-dss      OPTIONAL     sign   OpenPGP certificates (DSS key)

RFC 4344 4:
       aes128-ctr       RECOMMENDED       AES (Rijndael) in SDCTR mode,
                                          with 128-bit key
       aes192-ctr       RECOMMENDED       AES with 192-bit key
       aes256-ctr       RECOMMENDED       AES with 256-bit key
       3des-ctr         RECOMMENDED       Three-key 3DES in SDCTR mode

RFC 9142 4 (Table 12, the rows at SHOULD and SHOULD NOT):
    | curve25519-sha256     | [RFC8731]  | none           | SHOULD    |

    | diffie-hellman-group- | [RFC4419], | none           | SHOULD    |
    | exchange-sha1         | [RFC8270]  |                | NOT       |

    | diffie-hellman-       | [RFC4253]  | MUST           | SHOULD    |
    | group1-sha1           |            |                | NOT       |

    | diffie-hellman-       | [RFC8268]  | none           | SHOULD    |
    | group16-sha512        |            |                |           |

    | ecdh-sha2-nistp256    | [RFC5656]  | MUST           | SHOULD    |

    | ecdh-sha2-nistp384    | [RFC5656]  | MUST           | SHOULD    |

    | ecdh-sha2-nistp521    | [RFC5656]  | MUST           | SHOULD    |

RFC 8709 1:
     This document describes the method implemented by OpenSSH and others
     and formalizes the use of the name "ssh-ed25519".  Additionally, this
     document describes the use of Ed448 and formalizes the use of the
     name "ssh-ed448".

RFC 8709 3:
     Standard implementations of SSH SHOULD implement these signature
     algorithms.

RFC 4252 8:
     Password authentication uses the following packets.  Note that a
     server MAY request that a user change the password.  All
     implementations SHOULD support password authentication.
-/
/-- The algorithms an implementation SHOULD (RECOMMENDED) implement, and
those it SHOULD NOT (NOT RECOMMENDED). The MUST list is `CapabilitiesOk`.
Each is defined in the protocol spec: the ECDH methods (`ecdhCurveOf`,
`EcdhExchangeOk`), "diffie-hellman-group16-sha512" (`dhGroupOf`), the SDCTR
ciphers (`ctrAlgOf`) and "ssh-ed448" (`PublicKeyBlobOk`,
`SignatureVerifies`). -/
def RecommendedAlgorithmsOk (a : Capabilities) : Prop :=
  a.cipher (nm "aes128-cbc") = true ∧ a.cipher (nm "none") = false ∧
  a.mac (nm "hmac-sha1-96") = true ∧ a.mac (nm "none") = false ∧
  a.publicKey (nm "ssh-rsa") = true ∧
  a.cipher (nm "aes128-ctr") = true ∧ a.cipher (nm "aes192-ctr") = true ∧
  a.cipher (nm "aes256-ctr") = true ∧ a.cipher (nm "3des-ctr") = true ∧
  a.kex (nm "curve25519-sha256") = true ∧ a.kex (nm "diffie-hellman-group16-sha512") = true ∧
  a.kex (nm "ecdh-sha2-nistp256") = true ∧ a.kex (nm "ecdh-sha2-nistp384") = true ∧
  a.kex (nm "ecdh-sha2-nistp521") = true ∧
  a.kex (nm "diffie-hellman-group-exchange-sha1") = false ∧
  a.kex (nm "diffie-hellman-group1-sha1") = false ∧
  a.publicKey (nm "ssh-ed25519") = true ∧ a.publicKey (nm "ssh-ed448") = true ∧
  a.authMethod (nm "password") = true

/- RFC text (verbatim):
RFC 4253 7.1:
        languages
           This is a name-list of language tags in order of preference
           [RFC3066].  Both parties MAY ignore this name-list.  If there
           are no language preferences, this name-list SHOULD be empty as
           defined in Section 5 of [SSH-ARCH].  Language tags SHOULD NOT
           be present unless they are known to be needed by the sending
           party.
-/
/-- `needed`: the language tags the sender knows it needs (empty when it has
no language preferences). Every KEXINIT it sends lists only those. -/
def LanguagesOk (needed : List Bytes) (t : Trace) : Prop :=
  ∀ ki, Msg.kexinit ki ∈ sentMsgs t → ∀ l ∈ ki.langC2S ++ ki.langS2C, l ∈ needed

/- RFC text (verbatim):
RFC 4253 9:
     It is RECOMMENDED that the keys be changed after each gigabyte of
     transmitted data or after each hour of connection time, whichever
     comes sooner.  However, since the re-exchange is a public key
     operation, it requires a fair amount of processing power and should
     not be performed too often.
-/
/-- One gigabyte, 2^30 octets. -/
def rekeyBytes : Nat := 2 ^ 30

/-- One hour, in milliseconds. -/
def rekeyMillis : Nat := 3600000

/-- For a direction with payloads `payloads`: `wireLen i` is the number of
octets packet i occupies on the wire, and `clock i` the connection time in
milliseconds when it is sent. Under one set of keys at most one gigabyte is
transmitted and at most one hour passes. -/
def RekeyIntervalOk (clock wireLen : Nat → Nat) (payloads : List Bytes) : Prop :=
  ∀ e, ((epochIdxs payloads e).map wireLen).sum ≤ rekeyBytes ∧
    ∀ i ∈ epochIdxs payloads e, ∀ j ∈ epochIdxs payloads e, clock j - clock i ≤ rekeyMillis

/- RFC text (verbatim):
RFC 4253 10:
     If the server rejects the service request, it SHOULD send an
     appropriate SSH_MSG_DISCONNECT message and MUST disconnect.
-/
/-- After a service request it rejects (`supported` as in `ServiceTraceOk`,
which states the MUST), the server sends a DISCONNECT before it closes the
transport. -/
def ServiceRejectDisconnectOk (supported : List Bytes → Bytes → Bool) (t : Trace) : Prop :=
  ∀ k i «name», (serviceRequestsRecv t)[k]? = some (i, «name») →
    supported (((serviceRequestsRecv t).take k).map Prod.snd) «name» = false →
    ∀ j, i < j → t[j]? = some Ev.closed → ∃ d, i < d ∧ d < j ∧ isDisconnectSendAt t d = true

/-! ## RFC 4344 -/

/- RFC text (verbatim):
RFC 4344 3.1:
     Because of possible information leakage through the MAC tag, SSH
     implementations SHOULD rekey at least once every 2**32 outgoing
     packets.  More explicitly, after a key exchange, an SSH
     implementation SHOULD NOT send more than 2**32 packets before
     rekeying again.
-/
def rekeySendPackets : Nat := 2 ^ 32

/-- At most 2^32 packets sent under one set of keys (`RekeyPacketsOk` of
RFC 4251 section 9.3.2 is the tighter rule). -/
def SendRekeyOk (payloads : List Bytes) : Prop :=
  ∀ e, (epochIdxs payloads e).length ≤ rekeySendPackets

/- RFC text (verbatim):
RFC 4344 3.1:
     SSH implementations SHOULD also attempt to rekey before receiving
     more than 2**32 packets since the last rekey operation.  The
     preferred way to do this is to rekey after receiving more than 2**31
     packets since the last rekey operation.
-/
/-- The preferred threshold: more than 2^31 packets received. -/
def rekeyReceived : Nat := 2 ^ 31

/-- Once more than 2^32 packets have been received since the last NEWKEYS
received, this party has sent a KEXINIT since that NEWKEYS: it attempted
the rekey. -/
def RecvRekeyAttemptOk (t : Trace) : Prop :=
  ∀ i, i ≤ t.length → 2 ^ 32 < recvSinceNewkeys 0 (t.take i) →
    ∃ j, j < i ∧ (∀ p ∈ recvPositions (t.take i) isNewkeysMsg, p < j) ∧
      ∃ ki, t[j]? = some (Ev.send (.kexinit ki))

/- RFC text (verbatim):
RFC 4344 3.2:
     Let L be the block length (in bits) of an SSH encryption method's
     block cipher (e.g., 128 for AES).  If L is at least 128, then, after
     rekeying, an SSH implementation SHOULD NOT encrypt more than 2**(L/4)
     blocks before rekeying again.  If L is at least 128, then SSH
     implementations should also attempt to force a rekey before receiving
     more than 2**(L/4) blocks.  If L is less than 128 (which is the case
     for older ciphers such as 3DES, Blowfish, CAST-128, and IDEA), then,
     although it may be too expensive to rekey every 2**(L/4) blocks, it
     is still advisable for SSH implementations to follow the original
     recommendation in [RFC4253]: rekey at least once for every gigabyte
     of transmitted data.
-/
/-- For a sending direction with payloads `payloads`: `blockBits e` is L
for the cipher of epoch e, and `unencLen i` the length of packet i's
encrypted part (packet_length, padding_length, payload and padding: the
`unenc` of `SendPacket`). With L of at least 128, at most 2^(L/4) blocks are
encrypted under one key. The receiving-side sentence is lower case
("should"); for L below 128 the advice is `RekeyIntervalOk`. -/
def BlockRekeyOk (blockBits : Nat → Nat) (unencLen : Nat → Nat) (payloads : List Bytes) : Prop :=
  ∀ e, 128 ≤ blockBits e →
    ((epochIdxs payloads e).map (fun i => unencLen i * 8 / blockBits e)).sum ≤ 2 ^ (blockBits e / 4)

/-! ## RFC 4252 -/

/- RFC text (verbatim):
RFC 4252 4:
     The server SHOULD have a timeout for authentication and disconnect if
     the authentication has not been accepted within the timeout period.
     The RECOMMENDED timeout period is 10 minutes.  Additionally, the
     implementation SHOULD limit the number of failed authentication
     attempts a client may perform in a single session (the RECOMMENDED
     limit is 20 attempts).  If the threshold is exceeded, the server
     SHOULD disconnect.
-/
/-- Ten minutes, in milliseconds. -/
def authTimeout : Nat := 600000

/-- Twenty failed attempts. -/
def authAttempts : Nat := 20

/-- `clock j`: the connection time in milliseconds at trace position j. Once
`timeout` has passed without SUCCESS sent, the server sends nothing but
DISCONNECT. -/
def AuthTimeoutOk (clock : Nat → Nat) (timeout : Nat) (t : Trace) : Prop :=
  ∀ j m, t[j]? = some (Ev.send m) → timeout ≤ clock j →
    (∃ i, i < j ∧ t[i]? = some (Ev.send .userauthSuccess)) ∨ isDisconnectMsg m = true

/-- The failed attempts answered so far: FAILURE with partial success FALSE
("It MUST be FALSE if the request was not successfully processed", RFC 4252
section 5.1). -/
def failedAttempts (t : Trace) : Nat :=
  ((sentMsgs t).filter (fun m => match m with
    | .userauthFailure _ false => true
    | _ => false)).length

/-- At most `limit` failed attempts; an authentication request received
after the limit is reached is answered by disconnecting: the server sends
nothing but DISCONNECT after it. -/
def AuthAttemptsOk (limit : Nat) (t : Trace) : Prop :=
  failedAttempts t ≤ limit ∧
  ∀ q s u sv a h, t[q]? = some (Ev.recv s (.userauthRequest u sv a) h) →
    limit ≤ failedAttempts (t.take q) →
    ∀ j m, q < j → t[j]? = some (Ev.send m) → isDisconnectMsg m = true

/- RFC text (verbatim):
RFC 4252 5.1:
     It is RECOMMENDED that servers only include those 'method name'
     values in the name-list that are actually useful.  However, it is not
     illegal to include 'method name' values that cannot be used to
     authenticate the user.

RFC 4252 5.1:
     Already successfully completed authentications SHOULD NOT be included
     in the name-list, unless they should be performed again for some
     reason.
-/
/-- Over the server's requests and outcomes (as in `AuthStepsOk`, with the
same state: the methods that succeeded since the last flush): every FAILURE
lists only methods that are `useful` for its user and service, and lists a
method that already succeeded (including the one this reply calls a partial
success) only if it is to be performed `again`. -/
def CanContinueOk (useful again : Bytes → Bytes → Bytes → Bool) :
    AuthState → List (Bytes × Bytes × AuthMethod) → List AuthOutcome → Prop
  | _, _, [] => True
  | _, [], _ :: _ => True
  | st, (u, s, m) :: rs, o :: os =>
    let changed : Bool := st.prev.isSome && st.prev != some (u, s)
    let acc := if changed then [] else st.acc
    match o with
    | .reply _ r =>
      (∀ l p, r = .userauthFailure l p →
        (∀ n ∈ l, useful u s n = true) ∧
        ∀ n ∈ l, n ∈ acc ++ (if p then [methodName m] else []) → again u s n = true) ∧
      CanContinueOk useful again
        (if st.done then st else
          ⟨some (u, s),
            (if r = .userauthSuccess ∨ isPartial r = true then acc ++ [methodName m] else acc),
            decide (r = .userauthSuccess)⟩) rs os
    | .aborted => CanContinueOk useful again ⟨some (u, s), acc, false⟩ rs os
    | _ => CanContinueOk useful again st rs os

/- RFC text (verbatim):
RFC 4252 5.1:
     SSH_MSG_USERAUTH_SUCCESS MUST be sent only once.  When
     SSH_MSG_USERAUTH_SUCCESS has been sent, any further authentication
     requests received after that SHOULD be silently ignored.
-/
/-- After SUCCESS is sent, every authentication request received is ignored
and no FAILURE is sent. The MUST is `ServerAuthStep`. -/
def SilentAfterSuccessOk (t : Trace) : Prop :=
  ∀ (i j : Nat), i < j → t[i]? = some (Ev.send .userauthSuccess) →
    (∀ l p, t[j]? ≠ some (Ev.send (.userauthFailure l p))) ∧
    (∀ s u sv a h, t[j]? = some (Ev.recv s (.userauthRequest u sv a) h) → h = .ignored)

/- RFC text (verbatim):
RFC 4252 8:
     Note that even though the cleartext password is transmitted in the
     packet, the entire packet is encrypted by the transport layer.  Both
     the server and the client should check whether the underlying
     transport layer provides confidentiality (i.e., if encryption is
     being used).  If no confidentiality is provided ("none" cipher),
     password authentication SHOULD be disabled.  If there is no
     confidentiality or no MAC, password change SHOULD be disabled.
-/
/-- The cipher of a direction in a negotiation. -/
def Negotiated.encFor (n : Negotiated) : Dir → Bytes
  | .c2s => n.encC2S
  | .s2c => n.encS2C

/-- The MAC of a direction in a negotiation. -/
def Negotiated.macFor (n : Negotiated) : Dir → Bytes
  | .c2s => n.macC2S
  | .s2c => n.macS2C

/-- Whether password authentication (`change` false) or password change
(`change` true) is enabled for `side`, with `send` the algorithms of its
current send keys and `receive` those of its receive keys (none before the
first NEWKEYS in that direction: "none" cipher and MAC). -/
def passwordAllowed (side : Side) (send receive : Option Negotiated) (change : Bool) : Bool :=
  let dirs : Dir × Dir := match side with
    | .client => (.c2s, .s2c)
    | .server => (.s2c, .c2s)
  match send, receive with
  | some a, some b =>
    a.encFor dirs.1 != nm "none" && b.encFor dirs.2 != nm "none" &&
      (!change || (a.macFor dirs.1 != nm "none" && b.macFor dirs.2 != nm "none"))
  | _, _ => false

/-- The algorithms of the keys in effect after `count` NEWKEYS of one
direction: exchange `count - 1`, none for the initial keys. -/
def negotiatedAfter (side : Side) (t : Trace) : Nat → Option Negotiated
  | 0 => none
  | k + 1 => match negAt side t k with
    | some (.ok n) => some n
    | _ => none

/-- `passwordAllowed` at trace position j. -/
def passwordAllowedAt (side : Side) (t : Trace) (j : Nat) (change : Bool) : Bool :=
  passwordAllowed side
    (negotiatedAfter side t (sendPositions (t.take j) isNewkeysMsg).length)
    (negotiatedAfter side t (recvPositions (t.take j) isNewkeysMsg).length) change

/-- Whether a method is password authentication, and whether it changes the
password. -/
def passwordMethod : AuthMethod → Option Bool
  | .password _ => some false
  | .passwordChange _ _ => some true
  | _ => none

/-- Password authentication disabled where it is not allowed: a client does
not send such a request; a server (with outcomes `outs` as in
`ServerAuthTraceWith`) answers one only with FAILURE without partial
success, and lists "password" in no FAILURE it sends without
confidentiality. -/
def PasswordDisabledOk (side : Side) (t : Trace) (outs : List AuthOutcome) : Prop :=
  match side with
  | .client => ∀ (j : Nat) u s a ch, t[j]? = some (Ev.send (.userauthRequest u s a)) →
      passwordMethod a = some ch → passwordAllowedAt side t j ch = true
  | .server =>
    (∀ (k : Nat) q u s a ch p r, (authRequestsRecv t)[k]? = some (q, u, s, a) →
      passwordMethod a = some ch → passwordAllowedAt side t q ch = false →
      outs[k]? = some (AuthOutcome.reply p r) → isFailure false r) ∧
    (∀ (j : Nat) l p, t[j]? = some (Ev.send (.userauthFailure l p)) →
      passwordAllowedAt side t j false = false → nm "password" ∉ l)

/-- The server's authentication sequence of `ServerAuthTraceWith` taking the
RECOMMENDED and SHOULD rules of RFC 4252 sections 5.1 and 8. -/
def ServerAuthRecommended (Pr : Prims) (A : AuthPolicy) (sid : Bytes)
    (useful again : Bytes → Bytes → Bytes → Bool) (t : Trace) : Prop :=
  ∃ outs, ServerAuthTraceWith Pr A sid t outs ∧
    CanContinueOk useful again AuthState.start
      ((authRequestsRecv t).map (fun (_, u, s, a) => (u, s, a))) outs ∧
    SilentAfterSuccessOk t ∧ PasswordDisabledOk .server t outs

/- RFC text (verbatim):
RFC 4252 9:
     Whenever possible, it is RECOMMENDED that the server perform
     additional checks to verify that the network address obtained from
     the (untrusted) network matches the given client host name.  This
     makes exploiting compromised host keys more difficult.  Note that
     this may require special handling for connections coming through a
     firewall.
-/
/-- `possible`: the check can be made for this connection; `addressMatches
host`: the network address the connection came from matches the client host
name. Where possible, the server's policy authorizes a hostbased request only
for a matching host name. -/
def HostbasedAddressChecked (A : AuthPolicy) (possible : Bool) (addressMatches : Bytes → Bool) : Prop :=
  possible = true → ∀ u alg key host cu, A.hostbasedAuthorized u alg key host cu = true →
    addressMatches host = true

/- RFC text (verbatim):
RFC 4252 5.4:
     By default, the client SHOULD display the 'message' on the screen.
     However, since the 'message' is likely to be sent for every login
     attempt, and since some client software will need to open a separate
     window for this warning, the client software may allow the user to
     explicitly disable the display of banners from the server.  The
     'message' may consist of multiple lines, with line breaks indicated
     by CRLF pairs.

RFC 4251 9.2:
     When displaying text to a user, such as error or debug messages, the
     client software SHOULD replace any control characters (except tab,
     carriage return, and newline) with safe sequences to avoid attacks by
     sending terminal control characters.
-/
/-- `shown i`: what the client displays for the message received at trace
position i; `disabled`: the user turned banner display off. Unless disabled,
each banner received is displayed, as safe text. -/
def BannerDisplayOk (disabled : Bool) (shown : Nat → Option Bytes) (t : Trace) : Prop :=
  disabled = false → ∀ (i : Nat) s msg lang h, t[i]? = some (Ev.recv s (.userauthBanner msg lang) h) →
    ∃ text, shown i = some text ∧ DisplaySafe text

/-! ## RFC 4254 -/

/- RFC text (verbatim):
RFC 4254 5.3:
     When a party will no longer send more data to a channel, it SHOULD
     send SSH_MSG_CHANNEL_EOF.

RFC 4254 5.3:
     When either party wishes to terminate the channel, it sends
     SSH_MSG_CHANNEL_CLOSE.  Upon receiving this message, a party MUST
     send back an SSH_MSG_CHANNEL_CLOSE unless it has already sent this
     message for the channel.  The channel is considered closed for a
     party when it has both sent and received SSH_MSG_CHANNEL_CLOSE, and
     the party may then reuse the channel number.  A party MAY send
     SSH_MSG_CHANNEL_CLOSE without having sent or received
     SSH_MSG_CHANNEL_EOF.
-/
/-- `done t i pc`: at position i of trace t the party will no longer send
data on the channel the peer numbers `pc`. It then sends CHANNEL_EOF for it,
or CLOSE, which the second paragraph lets it send without EOF; as an
obligation (`Obliged`), before it waits for input. -/
def eofObligation (done : Trace → Nat → UInt32 → Prop) : Obligation where
  owed t i := ∃ pc, done t i pc
  met t i := ∀ pc, done t i pc → ∃ j, i ≤ j ∧
    (t[j]? = some (Ev.send (.channelEof pc)) ∨ t[j]? = some (Ev.send (.channelClose pc)))

def ChannelEofOk (T : Party) (done : Trace → Nat → UInt32 → Prop) : Prop :=
  Obliged T (eofObligation done)

/- RFC text (verbatim):
RFC 4254 5.3:
     It is RECOMMENDED that all data sent before this message be delivered
     to the actual destination, if possible.
-/
/-- `delivered i`: the channel data received at trace position i reached
its destination. Every data message received before the peer's CLOSE of its
channel is delivered. -/
def DataDeliveredOk (delivered : Nat → Prop) (t : Trace) : Prop :=
  ∀ (i : Nat) s m h c, t[i]? = some (Ev.recv s m h) → isDataMsg m = true → chanRecipient m = some c →
    (∃ k s' h', i < k ∧ t[k]? = some (Ev.recv s' (.channelClose c) h')) → delivered i

/- RFC text (verbatim):
RFC 4254 8:
            30    IGNPAR      The ignore parity flag.  The parameter
                               SHOULD be 0 if this flag is FALSE,
                               and 1 if it is TRUE.
-/
/-- In every pty-req this party sends, an IGNPAR (30) argument is 0 or 1. -/
def IgnparOk (t : Trace) : Prop :=
  ∀ m ∈ sentMsgs t, match m with
    | .channelRequest _ _ (.ptyReq _ _ _ _ _ modes) =>
      ∀ r, decodeModes modes = .ok r → ∀ p ∈ r.1, p.1 = 30 → p.2 ≤ 1
    | _ => True

/- RFC text (verbatim):
RFC 4254 6.1:
     Client implementations SHOULD reject any session channel open
     requests to make it more difficult for a corrupt server to attack the
     client.

RFC 4254 7.1:
     Client implementations SHOULD reject these messages; they are
     normally only sent by the client.

RFC 4254 7.2:
     Client implementations SHOULD reject direct TCP/IP open requests for
     security reasons.
-/
/-- The channel type of the last CHANNEL_OPEN with sender channel `r` that
the party processed before position j. -/
def lastOpenType (t : Trace) (j : Nat) (r : UInt32) : Option ChanType :=
  ((indexed (t.take j)).filterMap (fun (_, e) => match e with
    | .recv _ (.channelOpen s _ _ ty) .processed => if s = r then some ty else none
    | _ => none)).getLast?

/-- A session or direct-tcpip open, which a client rejects. -/
def clientRejectsType : ChanType → Bool
  | .session => true
  | .directTcpip .. => true
  | _ => false

/-- "tcpip-forward" and "cancel-tcpip-forward" (section 7.1's "these
messages"), which a client rejects. -/
def isForwardRequest : GlobalReq → Bool
  | .tcpipForward .. => true
  | .cancelTcpipForward .. => true
  | _ => false

/-- A client confirms no session or direct-tcpip open, and answers each
forwarding request with REQUEST_FAILURE. -/
def ClientRejectsOk (side : Side) (t : Trace) : Prop :=
  side = .client →
    (∀ j r s w mp d ty, t[j]? = some (Ev.send (.channelOpenConfirmation r s w mp d)) →
      lastOpenType t j r = some ty → clientRejectsType ty = false) ∧
    (∀ (i : Nat) r m, (wantReplyGlobals (processedMsgs t))[i]? = some r → isForwardRequest r = true →
      (globalReplies (sentMsgs t))[i]? = some m → m = .requestFailure)

/-! ## RFC 8308, RFC 8332, RFC 9142 and strict KEX -/

/- RFC text (verbatim):
RFC 8308 3.1:
     Servers that implement public key authentication SHOULD implement
     this extension.

RFC 8332 3.3:
     Servers that accept rsa-sha2-* signatures for client authentication
     SHOULD implement the extension negotiation mechanism defined in
     [RFC8308], including especially the "server-sig-algs" extension.
-/
/-- An EXT_INFO at position j that carries "server-sig-algs". -/
def sigAlgsSentAt (t : Trace) (j : Nat) : Prop :=
  ∃ body exts value, t[j]? = some (Ev.send (.unrecognized SSH_MSG_EXT_INFO body)) ∧
    decodeExtInfo body = .ok exts ∧ (serverSigAlgs, value) ∈ exts

/-- When the client offered "ext-info-c", the server sends "server-sig-algs"
at one of its RFC 8308 section 2.4 places: the packet after its first
NEWKEYS, or the packet just before USERAUTH_SUCCESS. -/
def ServerSigAlgsSentOk (t : Trace) : Prop :=
  peerExtInfo .server t = true →
    (∀ k j m, (sendPositions t isNewkeysMsg)[0]? = some k → nextSend t k = some (j, m) →
      sigAlgsSentAt t j) ∨
    (∀ j, t[j]? = some (Ev.send .userauthSuccess) →
      ∃ i, i < j ∧ sigAlgsSentAt t i ∧ ∀ i', i < i' → i' < j → ∀ m, t[i']? ≠ some (Ev.send m))

/- RFC text (verbatim):
RFC 9142 3.5:
     There are two methods, ext-info-c and ext-info-s, defined in
     [RFC8308].  They provide a mechanism to support other Secure Shell
     negotiations.  Being able to extend functionality is desirable.  Both
     ext-info-c and ext-info-s SHOULD be implemented.
-/
/-- The party offers extension negotiation for its role in its first
KEXINIT. -/
def ExtInfoOfferedOk (side : Side) (t : Trace) : Prop :=
  ∀ k, ownKexinit t 0 = some k → offersExtInfo side k = true

/- RFC text (verbatim):
strict-kex-01 3.1:
     Implementations seeking these protections with maximum
     interoperability SHOULD offer both the standard and pre-standard
     names, as support for Strict KEX is widely deployed under the pre-
     standard names.
-/
/-- A first KEXINIT that offers strict KEX for the party's role lists both
the standard and the pre-standard name. -/
def StrictNamesOk (side : Side) (t : Trace) : Prop :=
  let (std, v00) := match side with
    | .client => (strictClient, strictClientV00)
    | .server => (strictServer, strictServerV00)
  ∀ k, ownKexinit t 0 = some k → (std ∈ k.kexAlgs ∨ v00 ∈ k.kexAlgs) →
    std ∈ k.kexAlgs ∧ v00 ∈ k.kexAlgs

/-! ## Further SHOULD rules of RFC 4253 section 11.3 and RFC 4254 -/

/- RFC text (verbatim):
RFC 4253 11.3:
     All implementations MUST understand this message, but they are
     allowed to ignore it.  This message is used to transmit information
     that may help debugging.  If 'always_display' is TRUE, the message
     SHOULD be displayed.  Otherwise, it SHOULD NOT be displayed unless
     debugging information has been explicitly requested by the user.
-/
/-- `shown i`: what the party displays for the message received at trace
position i; `requested`: the user asked for debugging information. A DEBUG
with always_display TRUE is displayed (as safe text, RFC 4251 section 9.2);
one with FALSE is not, unless requested. -/
def DebugDisplayOk (requested : Bool) (shown : Nat → Option Bytes) (t : Trace) : Prop :=
  ∀ (i : Nat) s always msg lang h, t[i]? = some (Ev.recv s (.debug always msg lang) h) →
    (always = true → ∃ text, shown i = some text ∧ DisplaySafe text) ∧
    (always = false → requested = false → shown i = none)

/- RFC text (verbatim):
RFC 4254 5.1:
     o  The range of 0xFE000000 to 0xFEFFFFFF is to be used in conjunction
        with locally assigned channels.  For example, if a channel is
        proposed with a 'channel type' of "example_session@example.com",
        but fails, then the response will contain either a 'reason code'
        assigned by the IANA (as listed above and in the range of
        0x00000001 to 0xFDFFFFFF) or a locally assigned value in the range
        of 0xFE000000 to 0xFEFFFFFF.  Naturally, if the server does not
        understand the proposed 'channel type', even if it is a locally
        defined 'channel type', then the 'reason code' MUST be 0x00000003,
        as described above, if the 'reason code' is sent.  If the server
        does understand the 'channel type', but the channel still fails to
        open, then the server SHOULD respond with a locally assigned
        'reason code' value consistent with the proposed, local 'channel
        type'.  It is assumed that practitioners will first attempt to use
        the IANA assigned 'reason code' values and then document their
        locally assigned 'reason code' values.
-/
/-- A server that understands (`known`) a locally defined channel type (one
whose name holds "@") and fails to open it answers with a reason code in
0xFE000000 to 0xFEFFFFFF. The MUST of the paragraph is `OpenReplyOk`. -/
def LocalReasonOk (known : Bytes → Bool) (t : Trace) : Prop :=
  ∀ (j : Nat) r c d l n f, t[j]? = some (Ev.send (.channelOpenFailure r c d l)) →
    lastOpenType t j r = some (.other n f) → n.contains 64 = true → known n = true →
    0xFE000000 ≤ c ∧ c ≤ 0xFEFFFFFF

/- RFC text (verbatim):
RFC 4254 6.2:
     The client SHOULD ignore pty requests.

RFC 4254 6.5:
     It is RECOMMENDED that the reply to these messages be requested and
     checked.  The client SHOULD ignore these messages.
-/
/-- A client ignores the pty-req, shell, exec and subsystem requests it
receives; a party that sends shell, exec or subsystem requests a reply. -/
def ClientIgnoresSessionRequestsOk (side : Side) (t : Trace) : Prop :=
  (side = .client → ∀ (i : Nat) s c w r h, t[i]? = some (Ev.recv s (.channelRequest c w r) h) →
    (match r with
      | .ptyReq .. | .shell | .exec _ | .subsystem _ => true
      | _ => false) = true → h = .ignored) ∧
  (∀ c w r, Msg.channelRequest c w r ∈ sentMsgs t →
    (match r with
      | .shell | .exec _ | .subsystem _ => true
      | _ => false) = true → w = true)

/- RFC text (verbatim):
RFC 4254 6.3.1:
     It is RECOMMENDED that the 'x11 authentication cookie' that is sent
     be a fake, random cookie, and that the cookie be checked and replaced
     by the real cookie when a connection request is received.
-/
/-- `fake j`: the external random source's fake cookie for the x11-req sent
at trace position j; `real`: the real cookie. Each x11-req sent carries the
fake cookie, never the real one. -/
def X11FakeCookieOk (fake : Nat → Bytes) (real : Bytes) (t : Trace) : Prop :=
  ∀ (j : Nat) c w single proto cookie screen,
    t[j]? = some (Ev.send (.channelRequest c w (.x11Req single proto cookie screen))) →
    cookie = fake j ∧ cookie ≠ real

/- RFC text (verbatim):
RFC 4254 6.4:
     Environment variables may be passed to the shell/command to be
     started later.  Uncontrolled setting of environment variables in a
     privileged process can be a security hazard.  It is recommended that
     implementations either maintain a list of allowable variable names or
     only set environment variables after the server process has dropped
     sufficient privileges.
-/
/-- Lower case "recommended". `allowed`: the list of allowable variable
names; `dropped`: the server process has dropped its privileges. An env
request is acted on only if one of the two holds. -/
def EnvPolicyOk (allowed : Bytes → Bool) (dropped : Bool) (t : Trace) : Prop :=
  ∀ (i : Nat) s c w n v, t[i]? = some (Ev.recv s (.channelRequest c w (.env n v)) .processed) →
    dropped = true ∨ allowed n = true

/- RFC text (verbatim):
RFC 4254 6.9:
     A signal can be delivered to the remote process/service using the
     following message.  Some systems may not implement signals, in which
     case they SHOULD ignore this message.
-/
/-- A party whose system does not implement signals (`signals` false)
ignores every signal request it receives. -/
def SignalIgnoredOk (signals : Bool) (t : Trace) : Prop :=
  signals = false → ∀ (i : Nat) s c w n h, t[i]? = some (Ev.recv s (.channelRequest c w (.signal n)) h) →
    h = .ignored

/- RFC text (verbatim):
RFC 4254 7.1:
     Implementations should only allow forwarding privileged ports if the
     user has been authenticated as a privileged user.
-/
/-- Lower case "should". A tcpip-forward for a privileged port (1 to 1023)
is answered with REQUEST_SUCCESS only for a `privileged` user. -/
def PrivilegedForwardOk (privileged : Bool) (t : Trace) : Prop :=
  ∀ (i : Nat) a p d, (wantReplyGlobals (processedMsgs t))[i]? = some (.tcpipForward a p) →
    0 < p.toNat → p.toNat < 1024 → (globalReplies (sentMsgs t))[i]? = some (.requestSuccess d) →
    privileged = true

/- RFC text (verbatim):
RFC 4254 8:
     The client SHOULD put any modes it knows about in the stream, and the
     server MAY ignore any modes it does not know about.  This allows some
     degree of machine-independence, at least between systems that use a
     POSIX-like tty interface.  The protocol can support other systems as
     well, but the client may need to fill reasonable values for a number
     of parameters so the server pty gets set to a reasonable mode (the
     server leaves all unspecified mode bits in their default values, and
     only some combinations make sense).
-/
/-- `known`: the opcodes of the modes the client knows about. Every pty-req
the client sends carries each of them. -/
def ClientModesOk (known : List UInt8) (t : Trace) : Prop :=
  ∀ m ∈ sentMsgs t, match m with
    | .channelRequest _ _ (.ptyReq _ _ _ _ _ modes) =>
      ∀ r, decodeModes modes = .ok r → ∀ op ∈ known, ∃ a, (op, a) ∈ r.1
    | _ => True

/- RFC text (verbatim):
RFC 4344 3.2:
     Let L be the block length (in bits) of an SSH encryption method's
     block cipher (e.g., 128 for AES).  If L is at least 128, then, after
     rekeying, an SSH implementation SHOULD NOT encrypt more than 2**(L/4)
     blocks before rekeying again.  If L is at least 128, then SSH
     implementations should also attempt to force a rekey before receiving
     more than 2**(L/4) blocks.  If L is less than 128 (which is the case
     for older ciphers such as 3DES, Blowfish, CAST-128, and IDEA), then,
     although it may be too expensive to rekey every 2**(L/4) blocks, it
     is still advisable for SSH implementations to follow the original
     recommendation in [RFC4253]: rekey at least once for every gigabyte
     of transmitted data.
-/
/-- The blocks received at positions before i since the last NEWKEYS
received, for receive epoch block lengths `blockBits` (L of the epoch's
cipher) and `unencLen s`, the length of the encrypted part of the received
packet with index s. -/
def recvBlocksSince (blockBits unencLen : Nat → Nat) (t : Trace) (i : Nat) : Nat :=
  let nk := recvPositions (t.take i) isNewkeysMsg
  let start := (nk.getLast?.map (· + 1)).getD 0
  ((indexed (t.take i)).filterMap (fun (j, ev) => match ev with
    | .recv s _ _ => if start ≤ j then some (unencLen s * 8 / blockBits nk.length) else none
    | _ => none)).sum

/-- The receiving side, at the level the text gives it (lower case "should
... attempt"): with L of at least 128 for the current receive keys, once more
than 2^(L/4) blocks have been received under them, this party has sent a
KEXINIT since they took effect: it attempted to force a rekey. -/
def RecvBlockRekeyAttemptOk (blockBits unencLen : Nat → Nat) (t : Trace) : Prop :=
  ∀ i, i ≤ t.length →
    let nk := recvPositions (t.take i) isNewkeysMsg
    128 ≤ blockBits nk.length →
    2 ^ (blockBits nk.length / 4) < recvBlocksSince blockBits unencLen t i →
    ∃ j, j < i ∧ (∀ p ∈ nk, p < j) ∧ ∃ ki, t[j]? = some (Ev.send (.kexinit ki))

/- RFC text (verbatim):
RFC 4254 6.7:
     A response SHOULD NOT be sent to this message.
-/
/-- No reply is sent to a window-change: a received window-change is never
processed as a request that asks for a reply (its sender sets 'want reply'
FALSE, `ChanReq.SendValid`; one that sets it TRUE breaks that sender rule
and may be ignored or refused, so no reply is owed). -/
def WindowChangeNoReplyOk (t : Trace) : Prop :=
  ∀ (i : Nat) s c cols rows wpx hpx,
    t[i]? ≠ some (Ev.recv s (.channelRequest c true (.windowChange cols rows wpx hpx)) .processed)

/- RFC text (verbatim):
RFC 4252 8:
     From an internationalization standpoint, it is desired that if a user
     enters their password, the authentication process will work
     regardless of what OS and client software the user is using.  Doing
     so requires normalization.  Systems supporting non-ASCII passwords
     SHOULD always normalize passwords and user names whenever they are
     added to the database, or compared (with or without hashing) to
     existing entries in the database.  SSH implementations that both
     store the passwords and compare them SHOULD use [RFC4013] for
     normalization.
-/
/-- `saslprep`: the SASLprep profile of RFC 4013 (opaque; none where it
prohibits the input). Passwords and user names are compared after
normalization: the check of a user name and password is the check of their
normalized forms. -/
def PasswordNormalizedOk (A : AuthPolicy) (saslprep : Bytes → Option Bytes) : Prop :=
  ∀ u pw nu npw, saslprep u = some nu → saslprep pw = some npw →
    A.passwordCorrect u pw = A.passwordCorrect nu npw

/-! ## RFC 4419 and RFC 8270: group exchange -/

/- States no RFC rule: the size in bits of a modulus. -/
def modulusBits (p : Int) : Nat := Nat.log2 p.toNat + 1

/- States no RFC rule: the preferred size n of a request. -/
def GexRequest.preferred : GexRequest → Nat
  | .old n => n.toNat
  | .sized _ n _ => n.toNat

/- RFC text (verbatim):
RFC 8270 3:
     Recent research [LOGJAM] strongly suggests that DH groups that are
     1024 bits can be broken by state-sponsored actors and any
     organization with enough computing resources.  The authors show how
     they are able to break 768-bit DH groups and extrapolate the attack
     to 1024-bit DH groups.  In their analysis, they show that breaking
     1024 bits can be done with sufficient computing resources.  This
     document provides the following recommendation: SSH servers and SSH
     clients SHOULD support groups with a minimum acceptable group size of
     2048 bits for the "min" value of the SSH_MSG_KEY_DH_GEX_REQUEST
     client message given in [RFC4419].  Further, SSH clients SHOULD be
     able to send a value of 3072 bits for the preferred acceptable group
     size "n" in the SSH_MSG_KEY_DH_GEX_REQUEST message.

RFC 8270 3:
     o  Section 3, paragraph 9:
        Servers and clients SHOULD support groups with a modulus length of
        k bits where 2048 <= k <= 8192.  The recommended minimum values
        for min and max are 2048 and 8192, respectively.  Setting k to
        3072 SHOULD be possible, as the need may arise in the coming
        years.
-/
/-- The client's requests: "min" at least 2048 and "max" at least 8192 (the
recommended minimum values), and `canSend3072` (the client is able to send
3072 as "n"). -/
def GexRequestOk (canSend3072 : Bool) (t : Trace) : Prop :=
  canSend3072 = true ∧
  ∀ a n b, Msg.kexGexRequest a n b ∈ sentMsgs t → 2048 ≤ a.toNat ∧ 8192 ≤ b.toNat

/- RFC text (verbatim):
RFC 8270 4:
     This document keeps the following requirement from [RFC4419]:

RFC 8270 4:
        The server should return the smallest group it knows that is
        larger than the size the client requested.  If the server does not
        know a group that is larger than the client request, then it
        SHOULD return the largest group it knows.

RFC 8270 4:
        In all cases, the size of the returned group SHOULD be at least
        2048 bits.  Setting the group size to 3072 SHOULD be possible, as
        the need may arise in the coming years.
-/
/-- `known`: the sizes in bits of the groups the server knows. Each GROUP the
server sends, answering the request it processed in that exchange, has the
smallest known size larger than the requested "n" (lower case "should"), or
the largest known size when none is larger; and it has at least 2048 bits. -/
def GexGroupSizeOk (known : List Nat) (t : Trace) : Prop :=
  ∀ k w ow j p g i r, peerWindow t k = some w → ownWindow t k = some ow →
    (j, p, g) ∈ sentGexGroupsIn .server t k → (i, r) ∈ processedGexRequestsIn t w →
    2048 ≤ modulusBits p ∧
    ((∃ s ∈ known, r.preferred < s) →
      r.preferred < modulusBits p ∧ ∀ s ∈ known, r.preferred < s → modulusBits p ≤ s) ∧
    ((∀ s ∈ known, s ≤ r.preferred) → ∀ s ∈ known, s ≤ modulusBits p)

/- RFC text (verbatim):
RFC 4419 3:
     The generator g should be chosen such that the order of the generated
     subgroup does not factor into small primes; that is, with p = 2q + 1,
     the order has to be either q or p - 1.  If the order is p - 1, then
     the exponents generate all possible public values, evenly distributed
     throughout the range of the modulus p, without cycling through a
     smaller subset.  Such a generator is called a "primitive root" (which
     is trivial to find when p is "safe").

RFC 4419 6.1:
     It is recommended to use 2 as generator, because it improves
     efficiency in multiplication performance.  It is usable even when it
     is not a primitive root, as it still covers half of the space of
     possible residues.
-/
/-- Lower case "should" and "recommended": each GROUP the server sends has a
generator whose subgroup has order q or p - 1. With p = 2q + 1 the orders are
1, 2, q and p - 1, so this is g^2 mod p not 1 (and g not 0 mod p). `useTwo`:
the server also follows the recommendation to use 2. -/
def GexGeneratorOk (useTwo : Bool) (t : Trace) : Prop :=
  ∀ (j : Nat) p g, t[j]? = some (Ev.send (.kexGexGroup p g)) →
    g.toNat % p.toNat ≠ 0 ∧ g.toNat ^ 2 % p.toNat ≠ 1 ∧ (useTwo = true → g = 2)

/- States no RFC rule: checks of the display filter. -/
/-- Checks: the display filter rejects ESC and C1 CSI, keeps tab, CR, LF and
other UTF-8 text. -/
example : unsafeAsciiControl 27 = true ∧ unsafeAsciiControl 9 = false ∧
    noC1Control [0xC2, 0x9B] = false ∧ noC1Control [0xC3, 0xA9] = true := by decide

end Ssh
