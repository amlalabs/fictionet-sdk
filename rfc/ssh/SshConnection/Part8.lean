import SshConnection.Part7

namespace Ssh

/- RFC text (verbatim):
RFC 4252 7:
     The only REQUIRED authentication 'method name' is "publickey"
     authentication.  All implementations MUST support this method;
     however, not all users need to have public keys, and most local
     policies are not likely to require public key authentication for all
     users in the near future.

RFC 4252 7:
     Public key algorithms are defined in the transport layer
     specification [SSH-TRANS].  The 'public key blob' may contain
     certificates.

RFC 4253 6.6:
     ssh-dss           REQUIRED     sign   Raw DSS Key
     ssh-rsa           RECOMMENDED  sign   Raw RSA Key
     pgp-sign-rsa      OPTIONAL     sign   OpenPGP certificates (RSA key)
     pgp-sign-dss      OPTIONAL     sign   OpenPGP certificates (DSS key)
-/
/-- A server supports "publickey" (`CapabilitiesOk`) with the public key
algorithm the transport layer makes REQUIRED, "ssh-dss": a publickey request
with it is not rejected as an unsupported algorithm (`MethodReplyAllowed`). -/
def PublickeySupportedOk (A : AuthPolicy) : Prop :=
  A.supportsPkAlg (nm "ssh-dss") = true

/- RFC text (verbatim):
RFC 4254 5.2:
     Implementations are expected to have some limit on the SSH transport
     layer packet size (any limit for received packets MUST be 32768 bytes
     or larger, as described in [SSH-TRANS]).  The implementation of the
     SSH connection layer
     o  MUST NOT advertise a maximum packet size that would result in
        transport packets larger than its transport layer is willing to
        receive.
-/
/-- RFC 4254 §5.2 advertising rule over the trace: each maximum packet size
this party advertises fits the receive keys and algorithms in effect when it
advertises, and, for a channel that opens, the ones in effect at every point
of the channel's life (a later key re-exchange may change the MAC length,
the block size or the compression; the advertisement still holds then). -/
def MaxPacketAdvertTraceOk (P : Prims) (kexes : List KexOutput) (L : Limits) (c : Conn) : Prop :=
  let recvEpochAt := fun (j : Nat) =>
    epochAt c.dirs.2 kexes (recvPositions (c.trace.take j) isNewkeysMsg).length
  (∀ (j : Nat) m mp, c.trace[j]? = some (Ev.send m) → advertisedMax m = some mp →
    ∃ s, recvEpochAt j = some s ∧ MaxPacketAdvertOk P L s mp.toNat) ∧
  (∀ ci, ChannelAt c.trace ci → ∀ j s, ci.b ≤ j → j ≤ lifeEnd c.trace ci → j ≤ c.trace.length →
    recvEpochAt j = some s → MaxPacketAdvertOk P L s ci.ownMax.toNat)

/- RFC text (verbatim):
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
-/
/-- The party has stopped reading the connection: it sent or received
DISCONNECT (RFC 4253 §11.1: "The sender MUST NOT send or receive any data
after this message"), it refused a received message (`HandlingOk` allows a
refusal only where `RefusalJustified` does), or a payload it received did not
decode (`RecvMatches`: that payload is the last one it reads). -/
def RecvStopped (c : Conn) : Prop :=
  (∃ j, isClosingAt c.trace j = true) ∨
  (∃ s m h, Ev.recv s m h ∈ c.trace ∧ (isDisconnectMsg m = true ∨ ∃ r, h = Handling.refused r)) ∨
  (c.trace.filter isRecvEv).length < c.recvPayloads.length

/- RFC text (verbatim):
RFC 4253 4.2:
     Key exchange will begin immediately after sending this identifier.
     All packets following the identification string SHALL use the binary
     packet protocol, which is described in Section 6.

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
  let strict := strictAt c.side t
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
    DhExchangeOk E.P c k ∧ EcdhExchangeOk E.P c k ∧ GexExchangeOk E.P c k) ∧
  RandomnessOk E.P c ∧ NewkeysReady E.P c ∧ HostKeyOffersOk c ∧
  -- the wire, under exactly the keys those exchanges produced
  SendDirectionOk E.P c.dirs.1 kexes
    ⟨min E.ownSendLimits.payload (E.peerIndicated.getD defaultPeerLimits).payload,
      min E.ownSendLimits.total (E.peerIndicated.getD defaultPeerLimits).total⟩
    ((sentMsgs t).map encodeMsg) sendWire strict ∧
  RecvDirectionSound E.P c.dirs.2 kexes E.ownLimits recvWire c.recvPayloads c.discardedPackets strict ∧
  (RecvStopped c ∨
    RecvDirectionComplete E.P c.dirs.2 kexes E.ownLimits recvWire c.recvPayloads c.discardedPackets strict) ∧
  -- authentication and services
  ServiceUseTraceOk c.side t ∧
  (c.side = .server → ServerAuthTraceOk E.P E.auth sid t ∧ ServerAuthGateOk t (wrongGuessAt c.side t) ∧ BannerTraceOk t ∧
    ServiceTraceOk E.services t ∧ ServerSigAlgsOk E.auth t ∧ PublickeySupportedOk E.auth ∧
    PasswordConvertedOk E) ∧
  (c.side = .client → ClientAuthTraceOk E.multiStep t ∧ ClientAuthSigOk E.P sid t) ∧
  -- connection protocol
  GlobalRepliesTraceOk E.globalSupported t ∧ ChanRepliesTraceOk E.chanSupported t ∧
  OpenRepliesTraceOk E.knownChanType t ∧ ChanSendOk t ∧ ChanNumberOk t ∧
  MaxPacketAdvertTraceOk E.P kexes E.ownLimits c ∧
  ChannelOutcomesOk E.chanSupported E.commandAuthorized t c.chanOutcomes ∧
  ProgramOutcomesOk t c.chanOutcomes ∧ TerminalTraceOk t c.chanOutcomes c.terminalSizes ∧
  GlobalOutcomesOk E.globalSupported E.portAvailable t c.globalOutcomes ∧
  ForwardSendOk E.resolveHost t c.globalOutcomes ∧ X11SendOk t c.chanOutcomes c.x11Origins ∧
  -- sequence numbers under one set of keys (RFC 4251 §9.3.3), strict KEX and extension negotiation
  SeqNoWrapOk strict [] ((sentMsgs t).map encodeMsg) ∧
  SeqNoWrapOk strict c.discardedPackets c.recvPayloads ∧
  StrictSendOk c.side t ∧ ExtInfoSendOk c.side t ∧ IndicatorRoleOk c.side t ∧
  -- host keys (RFC 4251 §4.1)
  HostKeysHeldOk c


/-! ## Obligations: what a party MUST send in response -/

/- RFC text (verbatim):
RFC 4253 11.4:
     An implementation MUST respond to all unrecognized messages with an
     SSH_MSG_UNIMPLEMENTED message in the order in which the messages were
     received.  Such messages MUST be otherwise ignored.  Later protocol
     versions may define other meanings for these message types.
-/
/-- §11.4 "An implementation MUST respond to all unrecognized messages with an
SSH_MSG_UNIMPLEMENTED message", carrying the "packet sequence number of
rejected message" (`recvSeqNo`). The peer's EXT_INFO (RFC 8308 §2.2,
`extInfoRecvAt`) is not unrecognized and is owed none. -/
def unimplementedObligation (side : Side) : Obligation where
  owed t i := ∃ s n b, t[i]? = some (Ev.recv s (.unrecognized n b) .ignored) ∧
    wrongGuessAt side t i = false ∧ extInfoRecvAt side t i (.unrecognized n b) = false
  met t i := ∃ s n b h k, t[i]? = some (Ev.recv s (.unrecognized n b) h) ∧ i < k ∧
    t[k]? = some (Ev.send (.unimplemented (UInt32.ofNat (recvSeqNo side t i s))))

/- RFC text (verbatim):
strict-kex-01 3.2:
     When strict KEX is enabled, implementations MUST terminate the
     connection if they receive a non-KEX message during the initial key
     exchange.  Permitted messages include only SSH_MSG_KEXINIT,
     SSH_MSG_NEWKEYS and the messages specific to each KEX algorithm:
-/
/-- Strict KEX §3.2: "implementations MUST terminate the connection if they
receive a non-KEX message during the initial key exchange", and likewise for
the other rules of `StrictViolation`; recording the refusal alone is not
enough. -/
def strictKexObligation : Obligation where
  owed t i := ∃ s m, t[i]? = some (Ev.recv s m (.refused .strictKex))
  met t i := ∃ j, i < j ∧ isClosingAt t j = true

/- RFC text (verbatim):
RFC 4253 9:
     Key re-exchange is started by sending an SSH_MSG_KEXINIT packet when
     not already doing a key exchange (as described in Section 7.1).  When
     this message is received, a party MUST respond with its own
     SSH_MSG_KEXINIT message, except when the received SSH_MSG_KEXINIT
     already was a reply.  Either party MAY initiate the re-exchange, but
     roles MUST NOT be changed (i.e., the server remains the server, and
     the client remains the client).
-/
/-- §9: "When this message is received, a party MUST respond with its own
SSH_MSG_KEXINIT message, except when the received SSH_MSG_KEXINIT already was
a reply": a KEXINIT received while this party has not sent its own for that
exchange. -/
def kexinitObligation : Obligation where
  owed t i := ∃ s k, t[i]? = some (Ev.recv s (.kexinit k) .processed) ∧
    (sendPositions (t.take i) isKexinitMsg).length ≤ (recvPositions (t.take i) isKexinitMsg).length
  met t i := (recvPositions (t.take i) isKexinitMsg).length < (sendPositions t isKexinitMsg).length

/- RFC text (verbatim):
RFC 4253 4.2:
     Key exchange will begin immediately after sending this identifier.
     All packets following the identification string SHALL use the binary
     packet protocol, which is described in Section 6.

RFC 4253 7.1:
     Key exchange begins by each side sending the following packet:

        byte         SSH_MSG_KEXINIT
-/
/-- RFC 4253 §4.2: "Key exchange will begin immediately after sending this
identifier". And RFC 4253 §7.1: "Key exchange begins by each side sending" its
SSH_MSG_KEXINIT. Each party owes its first KEXINIT from the start of the
binary packet protocol, whether or not the peer has sent anything: it does not
wait for input before sending it, and in every infinite run it sends it
(unless the connection is closed). -/
def initialKexinitObligation : Obligation where
  owed _ i := i = 0
  met t _ := sendPositions t isKexinitMsg ≠ []

/- RFC text (verbatim):
RFC 4253 7.1:
        first_kex_packet_follows
           Indicates whether a guessed key exchange packet follows.  If a
           guessed packet will be sent, this MUST be TRUE.  If no guessed
           packet will be sent, this MUST be FALSE.
-/
/-- RFC 4253 §7.1: setting first_kex_packet_follows promises an actual
guessed packet. A party cannot set it and then wait indefinitely; connection
closure still discharges the obligation under §11. -/
def guessedPacketObligation : Obligation where
  owed t i := ∃ ki, t[i]? = some (Ev.send (.kexinit ki)) ∧ ki.firstKexFollows = true
  met t i := (nextSend t i).isSome = true

/- RFC text (verbatim):
RFC 4253 7.1:
        If no algorithm satisfying all these conditions can be found, the
        connection fails, and both sides MUST disconnect.
-/
/-- §7.1 "both sides MUST disconnect" when negotiation fails. -/
def negotiationObligation (side : Side) : Obligation where
  owed t i := ∃ k f, pairKnownAt t k = some i ∧ negAt side t k = some (.error f)
  met t i := ∃ j, i < j ∧ isClosingAt t j = true

/- RFC text (verbatim):
RFC 4252 6:
     Message numbers of 80 and higher are reserved for protocols running
     after this authentication protocol, so receiving one of them before
     authentication is complete is an error, to which the server MUST
     respond by disconnecting, preferably with a proper disconnect message
     sent to ease troubleshooting.
-/
/-- RFC 4252 §6 requires closing on connection-layer messages received
before authentication completes; recording a refusal alone is insufficient. -/
def authGateObligation (side : Side) : Obligation where
  owed t i := side = .server ∧ ∃ s m,
    t[i]? = some (Ev.recv s m (.refused .beforeAuth))
  met t i := ∃ j, i < j ∧ isClosingAt t j = true

/- RFC text (verbatim):
RFC 5656 4:
     The Elliptic Curve Diffie-Hellman (ECDH) key exchange method
     generates a shared secret from an ephemeral local elliptic curve
     private key and ephemeral remote elliptic curve public key.  This key
     exchange method provides explicit server authentication as defined in
     [RFC4253] using a signature on the exchange hash.  Every compliant
     SSH ECC implementation MUST implement ECDH key exchange.

RFC 5656 4:
     The family of key exchange method names defined for use with this key
     exchange can be found in Section 6.3.  Algorithm negotiation chooses
     the public key algorithm to be used for signing and the method name
     of the key exchange.  The method name of the key exchange chosen
     determines the elliptic curve domain parameters and hash function to
     be used in the remainder of this section.

RFC 8731 3:
     The key exchange procedure is similar to the ECDH method described in
     Section 4 of [RFC5656], though with a different wire encoding used
     for public values and the final shared secret.  Public ephemeral keys
     are encoded for transmission as standard SSH strings.
-/
/- RFC text (verbatim):
RFC 4253 8:
     1. C generates a random number x (1 < x < q) and computes
        e = g^x mod p.  C sends e to S.
-/
/-- §8 step 1: once a DH method is negotiated, the client sends its
KEXDH_INIT. -/
def dhInitObligation (side : Side) : Obligation where
  owed t i := side = .client ∧ ∃ k n, pairKnownAt t k = some i ∧ negAt side t k = some (.ok n) ∧
    ((dhGroupOf n.kex).isSome = true ∨ (ecdhCurveOf n.kex).isSome = true ∨
      (gexHashOf n.kex).isSome = true)
  met t i := ∃ k, pairKnownAt t k = some i ∧ (effectiveInits side t k ≠ [] ∨
    effectiveEcdhInits side t k ≠ [] ∨ effectiveGexRequests side t k ≠ [])

/- RFC text (verbatim):
RFC 5656 4:
     The Elliptic Curve Diffie-Hellman (ECDH) key exchange method
     generates a shared secret from an ephemeral local elliptic curve
     private key and ephemeral remote elliptic curve public key.  This key
     exchange method provides explicit server authentication as defined in
     [RFC4253] using a signature on the exchange hash.  Every compliant
     SSH ECC implementation MUST implement ECDH key exchange.

RFC 5656 4:
     The family of key exchange method names defined for use with this key
     exchange can be found in Section 6.3.  Algorithm negotiation chooses
     the public key algorithm to be used for signing and the method name
     of the key exchange.  The method name of the key exchange chosen
     determines the elliptic curve domain parameters and hash function to
     be used in the remainder of this section.

RFC 8731 3:
     The key exchange procedure is similar to the ECDH method described in
     Section 4 of [RFC5656], though with a different wire encoding used
     for public values and the final shared secret.  Public ephemeral keys
     are encoded for transmission as standard SSH strings.
-/
/- RFC text (verbatim):
RFC 4253 8:
     2. S generates a random number y (0 < y < q) and computes
        f = g^y mod p.  S receives e.  It computes K = e^y mod p,
        H = hash(V_C || V_S || I_C || I_S || K_S || e || f || K)
        (these elements are encoded according to their types; see below),
        and signature s on H with its private host key.  S sends
        (K_S || f || s) to C.  The signing operation may involve a
        second hashing operation.
-/
/-- §8 step 2: the server answers the KEXDH_INIT it processed with its
KEXDH_REPLY. -/
def dhReplyObligation (side : Side) : Obligation where
  owed t i := side = .server ∧ ∃ k w,  peerWindow t k = some w ∧
    ((∃ e, (i, e) ∈ processedInitsIn t w) ∨ (∃ q, (i, q) ∈ processedEcdhInitsIn t w) ∨
      ∃ e, (i, e) ∈ processedGexInitsIn t w)
  met t i := ∃ k w ow, peerWindow t k = some w ∧ ownWindow t k = some ow ∧
    (((∃ e, (i, e) ∈ processedInitsIn t w) ∧ sentRepliesIn side t k ≠ []) ∨
      ((∃ q, (i, q) ∈ processedEcdhInitsIn t w) ∧ sentEcdhRepliesIn side t k ≠ []) ∨
      ((∃ e, (i, e) ∈ processedGexInitsIn t w) ∧ sentGexRepliesIn side t k ≠ []))

/- States no RFC rule: a checked example. -/
/-- RFC 4253 §7.1: a server whose preferred method is outside this spec set
first_kex_packet_follows, and its guess was wrong, so the client ignores the
server's next packet. That packet, here a KEXDH_REPLY, does not count as the
server's reply: the server still owes one (`dhReplyObligation`). -/
example :
    let kc : KexInit := ⟨[], [nm "diffie-hellman-group14-sha256"], [nm "ssh-ed25519"], [nm "none"],
      [nm "none"], [nm "none"], [nm "none"], [nm "none"], [nm "none"], [], [], false, 0⟩
    let ks : KexInit := { kc with
      kexAlgs := [nm "example-kex@example.com", nm "diffie-hellman-group14-sha256"], firstKexFollows := true }
    let t : Trace := [.send (.kexinit ks), .recv 0 (.kexinit kc) .processed,
      .recv 1 (.kexdhInit 4) .processed, .send (.kexdhReply [] 2 [])]
    (dhReplyObligation .server).owed t 2 ∧ methodSentIn .server t 0 = [] := by
  refine ⟨⟨rfl, 0, (1, 4), rfl, Or.inl ⟨4, by decide⟩⟩, rfl⟩

/- RFC text (verbatim):
RFC 5656 4:
     The Elliptic Curve Diffie-Hellman (ECDH) key exchange method
     generates a shared secret from an ephemeral local elliptic curve
     private key and ephemeral remote elliptic curve public key.  This key
     exchange method provides explicit server authentication as defined in
     [RFC4253] using a signature on the exchange hash.  Every compliant
     SSH ECC implementation MUST implement ECDH key exchange.

RFC 5656 4:
     The family of key exchange method names defined for use with this key
     exchange can be found in Section 6.3.  Algorithm negotiation chooses
     the public key algorithm to be used for signing and the method name
     of the key exchange.  The method name of the key exchange chosen
     determines the elliptic curve domain parameters and hash function to
     be used in the remainder of this section.

RFC 8731 3:
     The key exchange procedure is similar to the ECDH method described in
     Section 4 of [RFC5656], though with a different wire encoding used
     for public values and the final shared secret.  Public ephemeral keys
     are encoded for transmission as standard SSH strings.
-/
/- States no RFC rule: trace helper. -/
/-- The position i completes this party's part of DH exchange k: the client
processed the KEXDH_REPLY, or the server sent it. -/
def dhDoneAt (side : Side) (t : Trace) (i k : Nat) : Prop :=
  match side with
  | .client => ∃ w, peerWindow t k = some w ∧
      ((∃ r ∈ processedRepliesIn t w, r.1 = i) ∨ (∃ r ∈ processedEcdhRepliesIn t w, r.1 = i) ∨
        ∃ r ∈ processedGexRepliesIn t w, r.1 = i)
  | .server => ∃ w, ownWindow t k = some w ∧
      ((∃ r ∈ sentRepliesIn .server t k, r.1 = i) ∨ (∃ r ∈ sentEcdhRepliesIn .server t k, r.1 = i) ∨
        ∃ r ∈ sentGexRepliesIn .server t k, r.1 = i)

/- RFC text (verbatim):
RFC 4253 7.3:
     Key exchange ends by each side sending an SSH_MSG_NEWKEYS message.
     This message is sent with the old keys and algorithms.  All messages
     sent after this message MUST use the new keys and algorithms.
-/
/-- §7.3: "Key exchange ends by each side sending an SSH_MSG_NEWKEYS
message." -/
def newkeysObligation (side : Side) : Obligation where
  owed t i := ∃ k, dhDoneAt side t i k
  met t i := ∀ k, dhDoneAt side t i k → k < (sendPositions t isNewkeysMsg).length

/- RFC text (verbatim):
RFC 4419 3:
     1.  C sends "min || n || max" to S, indicating the minimal acceptable
         group size, the preferred size of the group, and the maximal
         group size in bits the client will accept.

RFC 4419 3:
     2.  S finds a group that best matches the client's request, and sends
         "p || g" to C.
-/
/-- RFC 4419 §3 step 2: after the server processes the client's group
exchange request, it sends "p || g" (KEX_DH_GEX_GROUP). -/
def gexGroupObligation (side : Side) : Obligation where
  owed t i := side = .server ∧ ∃ k w r, peerWindow t k = some w ∧ (i, r) ∈ processedGexRequestsIn t w
  met t i := ∃ k w r ow, peerWindow t k = some w ∧ (i, r) ∈ processedGexRequestsIn t w ∧
    ownWindow t k = some ow ∧ sentGexGroupsIn side t k ≠ []

/- RFC text (verbatim):
RFC 4419 3:
     3.  C generates a random number x, where 1 < x < (p-1)/2.  It
         computes e = g^x mod p, and sends "e" to S.
-/
/-- RFC 4419 §3 step 3: after the client processes the group, it sends "e"
(KEX_DH_GEX_INIT). -/
def gexInitObligation (side : Side) : Obligation where
  owed t i := side = .client ∧ ∃ k w p g, peerWindow t k = some w ∧ (i, p, g) ∈ processedGexGroupsIn t w
  met t i := ∃ k w p g, peerWindow t k = some w ∧ (i, p, g) ∈ processedGexGroupsIn t w ∧
    gexInitsAt side t k ≠ []

/- RFC text (verbatim):
RFC 4253 10:
     If the server rejects the service request, it SHOULD send an
     appropriate SSH_MSG_DISCONNECT message and MUST disconnect.

RFC 4253 10:
     If the server supports the service (and permits the client to use
     it), it MUST respond with the following:

        byte      SSH_MSG_SERVICE_ACCEPT
        string    service name
-/
/-- RFC 4253 §10: the server answers each SERVICE_REQUEST with SERVICE_ACCEPT,
or disconnects. -/
def serviceObligation (side : Side) : Obligation where
  owed t i := side = .server ∧ ∃ n, (i, n) ∈ serviceRequestsRecv t
  met t i := ∃ k n, (serviceRequestsRecv t)[k]? = some (i, n) ∧ k < (serviceAcceptsOf (sentMsgs t)).length

/- RFC text (verbatim):
RFC 4252 5.1:
     The client MAY send several authentication requests without waiting
     for responses from previous requests.  The server MUST process each
     request completely and acknowledge any failed requests with a
     SSH_MSG_USERAUTH_FAILURE message before processing the next request.
-/
/-- RFC 4252 §5: "The server MUST process each request completely": every
USERAUTH_REQUEST gets its outcome (a reply, abort by a later request, or
silence after SUCCESS). -/
def authObligation (side : Side) (Pr : Prims) (A : AuthPolicy) : Obligation where
  owed t i := side = .server ∧ ∃ u s a, (i, u, s, a) ∈ authRequestsRecv t
  met t i := ∃ sid outs k u s a, ServerAuthTraceWith Pr A sid t outs ∧
    (authRequestsRecv t)[k]? = some (i, u, s, a) ∧ k < outs.length

/- RFC text (verbatim):
RFC 4254 4:
     The recipient will respond to this message with
     SSH_MSG_REQUEST_SUCCESS or SSH_MSG_REQUEST_FAILURE if 'want reply' is
     TRUE.
-/
/-- RFC 4254 §4: a want-reply global request gets its reply. -/
def globalObligation : Obligation where
  owed t i := ∃ s r, t[i]? = some (Ev.recv s (.globalRequest true r) .processed)
  met t i := (wantReplyGlobals (processedMsgs (t.take (i + 1)))).length ≤ (globalReplies (sentMsgs t)).length

/- RFC text (verbatim):
RFC 4254 5.1:
     The remote side then decides whether it can open the channel, and
     responds with either SSH_MSG_CHANNEL_OPEN_CONFIRMATION or
     SSH_MSG_CHANNEL_OPEN_FAILURE.
-/
/-- RFC 4254 §5.1: a CHANNEL_OPEN gets OPEN_CONFIRMATION or OPEN_FAILURE. -/
def openObligation : Obligation where
  owed t i := ∃ s r w mp ty, t[i]? = some (Ev.recv s (.channelOpen r w mp ty) .processed)
  met t i := ∃ s r w mp ty j m, t[i]? = some (Ev.recv s (.channelOpen r w mp ty) .processed) ∧
    i < j ∧ t[j]? = some (Ev.send m) ∧ isOpenReply m = true ∧ chanRecipient m = some r

/- RFC text (verbatim):
RFC 4254 5.4:
     If 'want reply' is FALSE, no response will be sent to the request.
     Otherwise, the recipient responds with either
     SSH_MSG_CHANNEL_SUCCESS, SSH_MSG_CHANNEL_FAILURE, or request-specific
     continuation messages.  If the request is not recognized or is not
     supported for the channel, SSH_MSG_CHANNEL_FAILURE is returned.
-/
/-- RFC 4254 §5.4: a want-reply channel request gets its reply, unless the
channel is closed first. -/
def chanRequestObligation : Obligation where
  owed t i := ∃ ci s q, ChanOpenAt t ci i ∧ t[i]? = some (Ev.recv s (.channelRequest ci.c true q) .processed)
  met t i := ∀ ci, ChanOpenAt t ci i →
    chanCloseIn (chanLife t ci.c ci.pc ci.b) ci.c ci.pc = true ∨
    (wantReplyChanReqs (chanRequestsIn ((t.take (i + 1)).drop (ci.b + 1)) ci.c)).length ≤
      (chanRepliesIn (chanLife t ci.c ci.pc ci.b) ci.pc).length

/- RFC text (verbatim):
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
/-- RFC 4254 §5.3: "Upon receiving this message, a party MUST send back an
SSH_MSG_CHANNEL_CLOSE unless it has already sent this message for the
channel." -/
def closeObligation : Obligation where
  owed t i := ∃ ci s, ChanOpenAt t ci i ∧ t[i]? = some (Ev.recv s (.channelClose ci.c) .processed)
  met t i := ∀ ci, ChanOpenAt t ci i →
    ∃ j, ci.b < j ∧ j < lifeEnd t ci ∧ t[j]? = some (Ev.send (.channelClose ci.pc))

/- RFC text (verbatim):
RFC 4254 6.10:
     When the command running at the other end terminates, the following
     message can be sent to return the exit status of the command.
     Returning the status is RECOMMENDED.  No acknowledgement is sent for
     this message.  The channel needs to be closed with
     SSH_MSG_CHANNEL_CLOSE after this message.
-/
/-- RFC 4254 §6.10: after returning an exit status the sending side closes
the channel. This applies without a reply request or a peer CLOSE. -/
def exitStatusObligation : Obligation where
  owed t i := ∃ ci status, ChanOpenAt t ci i ∧ channelTypeAt t ci = some .session ∧
    t[i]? = some (Ev.send (.channelRequest ci.pc false (.exitStatus status)))
  met t i := ∀ ci status, ChanOpenAt t ci i →
    t[i]? = some (Ev.send (.channelRequest ci.pc false (.exitStatus status))) →
    ∃ j, i < j ∧ j < lifeEnd t ci ∧ t[j]? = some (Ev.send (.channelClose ci.pc))

/- RFC text (verbatim):
RFC 4253 7.1:
     Note, however, that during a key re-exchange, after sending a
     SSH_MSG_KEXINIT message, each party MUST be prepared to process an
     arbitrary number of messages that may be in-flight before receiving a
     SSH_MSG_KEXINIT message from the other party.
-/
/-- RFC 4253 §7.1: "during a key re-exchange, after sending a SSH_MSG_KEXINIT
message, each party MUST be prepared to process an arbitrary number of
messages that may be in-flight before receiving a SSH_MSG_KEXINIT message
from the other party." Over the traces of party `T`: in a re-exchange (this
party has sent its second or later KEXINIT) after it sent its KEXINIT and
before it received the peer's, while the connection is open and it has
refused nothing (a refusal ends its reading, `RecvStopped`), the party can
take as its next received packet any message the peer may send there
(`PeerConsistent`), however many it has taken before. How it handles the
message is `HandlingOk`; this rule says only that it is not unable to read
it. There is no bound on the number. -/
def InFlightOk (side : Side) (T : Party) : Prop :=
  ∀ t m, T.traces t → NoDisconnect t →
    (∀ s m' r, Ev.recv s m' (.refused r) ∉ t) →
    2 ≤ (sendPositions t isKexinitMsg).length →
    (recvPositions t isKexinitMsg).length < (sendPositions t isKexinitMsg).length →
    PeerConsistent side (t ++ [Ev.recv (t.filter isRecvEv).length m .processed]) t.length m →
    ∃ h, T.traces (t ++ [Ev.recv (t.filter isRecvEv).length m h])

/- RFC text (verbatim):
RFC 4253 11:
     Either party may send any of the following messages at any time.

RFC 4253 11.1:
     This message causes immediate termination of the connection.  All
     implementations MUST be able to process this message; they SHOULD be
     able to send this message.

RFC 4253 11.2:
     All implementations MUST understand (and ignore) this message at any
     time (after receiving the identification string).  No implementation
     is required to send them.  This message can be used as an additional
     protection measure against advanced traffic analysis techniques.

RFC 4253 11.3:
     All implementations MUST understand this message, but they are
     allowed to ignore it.  This message is used to transmit information
     that may help debugging.  If 'always_display' is TRUE, the message
     SHOULD be displayed.  Otherwise, it SHOULD NOT be displayed unless
     debugging information has been explicitly requested by the user.

RFC 4253 11.4:
     An implementation MUST respond to all unrecognized messages with an
     SSH_MSG_UNIMPLEMENTED message in the order in which the messages were
     received.  Such messages MUST be otherwise ignored.  Later protocol
     versions may define other meanings for these message types.
-/
/-- RFC 4253 §11: "Either party may send any of the following messages at any
time": DISCONNECT (1), IGNORE (2), UNIMPLEMENTED (3) and DEBUG (4); every
implementation "MUST be able to process" DISCONNECT (§11.1), "MUST
understand" IGNORE "at any time (after receiving the identification string)"
(§11.2) and "MUST understand" DEBUG (§11.3), and "MUST respond to all
unrecognized messages" (§11.4). Over the traces of party `T`: wherever the
party reads its next packet on an open connection, it can read any of these
messages there instead, with the sequence number that packet would have.
How it handles the message is `HandlingOk`, and the UNIMPLEMENTED reply is
`unimplementedObligation`; this rule says only that the party is not unable
to read it. A party's traces begin after the identification strings. -/
def AnyTimeOk (T : Party) : Prop :=
  ∀ t m, T.traces t → NoDisconnect t → (∃ s m' h, T.traces (t ++ [Ev.recv s m' h])) →
    ((1 ≤ msgNum m ∧ msgNum m ≤ 4) ∨ isUnrec m = true) → m.SendValid →
    ∃ h, T.traces (t ++ [Ev.recv (t.filter isRecvEv).length m h])

/- RFC text (verbatim):
RFC 4253 7.1:
     Note, however, that during a key re-exchange, after sending a
     SSH_MSG_KEXINIT message, each party MUST be prepared to process an
     arbitrary number of messages that may be in-flight before receiving a
     SSH_MSG_KEXINIT message from the other party.
-/
/-- Every "MUST respond" of the RFCs, RFC 4253 §7.1's in-flight rule
(`InFlightOk`) and RFC 4253 §11's messages accepted at any time
(`AnyTimeOk`), over the set of traces a party can produce. Together with
`ConnOk` on each of its connections, this is what a conforming party
satisfies. -/
def PartyLive (side : Side) (Pr : Prims) (A : AuthPolicy) (T : Party) : Prop :=
  T.Wf ∧ InFlightOk side T ∧ Obliged T initialKexinitObligation ∧
  Obliged T (unimplementedObligation side) ∧ Obliged T kexinitObligation ∧
  Obliged T guessedPacketObligation ∧
  Obliged T (negotiationObligation side) ∧ Obliged T (dhInitObligation side) ∧
  Obliged T (authGateObligation side) ∧ Obliged T strictKexObligation ∧
  Obliged T (dhReplyObligation side) ∧ Obliged T (newkeysObligation side) ∧
  Obliged T (gexGroupObligation side) ∧ Obliged T (gexInitObligation side) ∧

  Obliged T (serviceObligation side) ∧ Obliged T (authObligation side Pr A) ∧
  Obliged T globalObligation ∧ Obliged T openObligation ∧
  Obliged T chanRequestObligation ∧ Obliged T closeObligation ∧ Obliged T exitStatusObligation ∧
  AnyTimeOk T


/- States no RFC rule: a checked example. -/
/-- RFC 4254 section 5.1's private channel example permits a private failure
code, while an unknown type still requires the unknown-channel reason. -/
example : OpenReplyOk (fun _ => true) ⟨false, []⟩ 7
      (.other (nm "example_session@example.com") [])
      (.channelOpenFailure 7 0xFE000001 [] []) := by unfold OpenReplyOk; decide
/- States no RFC rule: a checked example. -/
example : ¬ OpenReplyOk (fun _ => false) ⟨false, []⟩ 7
      (.other (nm "example_session@example.com") [])
      (.channelOpenFailure 7 0xFE000001 [] []) := by unfold OpenReplyOk; decide

end Ssh
