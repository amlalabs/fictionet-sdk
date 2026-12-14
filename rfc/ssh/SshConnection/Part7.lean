import SshConnection.Part6

namespace Ssh

/- RFC text (verbatim):
RFC 8308 2.4:
     If a client sends SSH_MSG_EXT_INFO, it MUST send it as the next
     packet following the client's first SSH_MSG_NEWKEYS message to the
     server.

RFC 8308 2.4:
     If a server sends SSH_MSG_EXT_INFO, it MAY send it at zero, one, or
     both of the following opportunities:

     o  As the next packet following the server's first SSH_MSG_NEWKEYS.

        Where clients need information in the server's SSH_MSG_EXT_INFO to
        authenticate, it is helpful if the server sends its
        SSH_MSG_EXT_INFO not only as the next packet after
        SSH_MSG_NEWKEYS, but without delay.

        Clients cannot rely on this because the server is not required to
        send the message at this time; if sent, it may be delayed by the
        network.  However, if a timely SSH_MSG_EXT_INFO is received, a
        client can pipeline an authentication request after its
        SSH_MSG_SERVICE_REQUEST, even when it needs extension information.

     o  Immediately preceding the server's SSH_MSG_USERAUTH_SUCCESS, as
        defined in [RFC4252].

        The server MAY send SSH_MSG_EXT_INFO at this second opportunity,
        whether or not it sent it at the first.  A client that sent
        "ext-info-c" MUST accept a server's SSH_MSG_EXT_INFO at both
        opportunities but MUST NOT require it.

        This allows a server to reveal support for additional extensions
        that it was unwilling to reveal to an unauthenticated client.  If
        a server sends a second SSH_MSG_EXT_INFO, this replaces any
        initial one, and both the client and the server re-evaluate
        extensions in effect.  The server's second SSH_MSG_EXT_INFO is
        matched against the client's original.

        The timing of the second opportunity is chosen for the following
        reasons.  If the message was sent earlier, it would not allow the
        server to withhold information until the client has authenticated.
        If it was sent later, a client that needs information from the
        second SSH_MSG_EXT_INFO immediately after it authenticates would
        have no way to reliably know whether to expect the message.
-/
/-- RFC 8308 §2.4, in receive order: where the peer's EXT_INFO may come. "If
a client sends SSH_MSG_EXT_INFO, it MUST send it as the next packet following
the client's first SSH_MSG_NEWKEYS message to the server." A server "MAY send
it at zero, one, or both of the following opportunities": "As the next packet
following the server's first SSH_MSG_NEWKEYS" and "Immediately preceding the
server's SSH_MSG_USERAUTH_SUCCESS". So position i is the first packet after
the peer's first NEWKEYS, or, at a client, the packet just before
USERAUTH_SUCCESS (or the last packet received so far, which the next one may
still show to be that). -/
def extInfoRecvPlace (side : Side) (t : Trace) (i : Nat) : Bool :=
  (match (recvPositions t isNewkeysMsg)[0]? with
    | some j => (nextRecv t j).map (·.1) == some i
    | none => false) ||
  (side == .client && match nextRecv t i with
    | some (_, m, _) => m == .userauthSuccess
    | none => true)

/- RFC text (verbatim):
RFC 8308 2.2:
     If a client or server offers "ext-info-c" or "ext-info-s"
     respectively, it MUST be prepared to accept an SSH_MSG_EXT_INFO
     message from the peer.

RFC 8308 2.4:
        The server MAY send SSH_MSG_EXT_INFO at this second opportunity,
        whether or not it sent it at the first.  A client that sent
        "ext-info-c" MUST accept a server's SSH_MSG_EXT_INFO at both
        opportunities but MUST NOT require it.
-/
/-- RFC 8308 §2.2: "If a client or server offers "ext-info-c" or "ext-info-s"
respectively, it MUST be prepared to accept an SSH_MSG_EXT_INFO message from
the peer". RFC 8308 §2.4: "A client that sent "ext-info-c" MUST accept a server's
SSH_MSG_EXT_INFO at both opportunities". The message received at position i
is the peer's EXT_INFO: number 7 (`SSH_MSG_EXT_INFO`), at a place of §2.4,
at a party that offered the indicator. Anywhere else number 7 is an
unrecognized message (RFC 4253 §11.4). -/
def extInfoRecvAt (side : Side) (t : Trace) (i : Nat) (m : Msg) : Bool :=
  ownExtInfo side t && extInfoRecvPlace side t i &&
    match m with
    | .unrecognized n _ => n == SSH_MSG_EXT_INFO
    | _ => false

/- RFC text (verbatim):
RFC 8308 2.4:
     If a client sends SSH_MSG_EXT_INFO, it MUST send it as the next
     packet following the client's first SSH_MSG_NEWKEYS message to the
     server.

RFC 8308 2.4:
     If a server sends SSH_MSG_EXT_INFO, it MAY send it at zero, one, or
     both of the following opportunities:

     o  As the next packet following the server's first SSH_MSG_NEWKEYS.

        Where clients need information in the server's SSH_MSG_EXT_INFO to
        authenticate, it is helpful if the server sends its
        SSH_MSG_EXT_INFO not only as the next packet after
        SSH_MSG_NEWKEYS, but without delay.

        Clients cannot rely on this because the server is not required to
        send the message at this time; if sent, it may be delayed by the
        network.  However, if a timely SSH_MSG_EXT_INFO is received, a
        client can pipeline an authentication request after its
        SSH_MSG_SERVICE_REQUEST, even when it needs extension information.

     o  Immediately preceding the server's SSH_MSG_USERAUTH_SUCCESS, as
        defined in [RFC4252].

        The server MAY send SSH_MSG_EXT_INFO at this second opportunity,
        whether or not it sent it at the first.  A client that sent
        "ext-info-c" MUST accept a server's SSH_MSG_EXT_INFO at both
        opportunities but MUST NOT require it.

        This allows a server to reveal support for additional extensions
        that it was unwilling to reveal to an unauthenticated client.  If
        a server sends a second SSH_MSG_EXT_INFO, this replaces any
        initial one, and both the client and the server re-evaluate
        extensions in effect.  The server's second SSH_MSG_EXT_INFO is
        matched against the client's original.

        The timing of the second opportunity is chosen for the following
        reasons.  If the message was sent earlier, it would not allow the
        server to withhold information until the client has authenticated.
        If it was sent later, a client that needs information from the
        second SSH_MSG_EXT_INFO immediately after it authenticates would
        have no way to reliably know whether to expect the message.
-/
/-- RFC 8308 §2.4, in send order: the places of §2.4 for this party's own
EXT_INFO at position j: its next packet after its first NEWKEYS, or, at a
server, the packet just before its USERAUTH_SUCCESS (or its last packet so
far). -/
def extInfoSendPlace (side : Side) (t : Trace) (j : Nat) : Bool :=
  (match (sendPositions t isNewkeysMsg)[0]? with
    | some k => (nextSend t k).map (·.1) == some j
    | none => false) ||
  (side == .server && match nextSend t j with
    | some (_, m) => m == .userauthSuccess
    | none => true)

/- RFC text (verbatim):
RFC 8308 2.3:
     A party that received the "ext-info-c" or "ext-info-s" indicator MAY
     send the following message:

       byte       SSH_MSG_EXT_INFO (value 7)
       uint32     nr-extensions
       repeat the following 2 fields "nr-extensions" times:
         string   extension-name
         string   extension-value (binary)

RFC 8308 2.4:
     If a client sends SSH_MSG_EXT_INFO, it MUST send it as the next
     packet following the client's first SSH_MSG_NEWKEYS message to the
     server.
-/
/-- RFC 8308 §2.3: "A party that received the "ext-info-c" or "ext-info-s"
indicator MAY send the following message"; §2.4 fixes where; §2.3 its format
(`encExtInfo`, `ExtInfoSendValid`). Every message number 7 this party sends
is such an EXT_INFO. -/
def ExtInfoSendOk (side : Side) (t : Trace) : Prop :=
  ∀ (j : Nat) body, t[j]? = some (Ev.send (.unrecognized SSH_MSG_EXT_INFO body)) →
    peerExtInfo side (t.take j) = true ∧ extInfoSendPlace side t j = true ∧
    ∃ exts, body = encExtInfo exts ∧ ExtInfoSendValid exts

/- RFC text (verbatim):
RFC 8308 3.1:
     This extension is sent by the server and contains a list of public
     key algorithms that the server is able to process as part of a
     "publickey" authentication request.  If a client sends this
     extension, the server MAY ignore it and MAY disconnect.

RFC 8308 3.1:
     In this extension, a server MUST enumerate all public key algorithms
     it might accept during user authentication.  However, early server
     implementations that do not enumerate all accepted algorithms do
     exist.  For this reason, a client MAY send a user authentication
     request using a public key algorithm not included in "server-sig-
     algs".
-/
/-- RFC 8308 §3.1, verbatim: "This extension is sent by the server and
contains a list of public key algorithms that the server is able to process
as part of a "publickey" authentication request. ... In this extension, a
server MUST enumerate all public key algorithms it might accept during user
authentication." Over a server's trace with authentication policy `A`: every
"server-sig-algs" extension in an EXT_INFO it sends is a name-list
(`name-list public-key-algorithms-accepted`) that lists every public key
algorithm the server supports for "publickey" (`AuthPolicy.supportsPkAlg`). -/
def ServerSigAlgsOk (A : AuthPolicy) (t : Trace) : Prop :=
  ∀ (j : Nat) body exts value, t[j]? = some (Ev.send (.unrecognized SSH_MSG_EXT_INFO body)) →
    decodeExtInfo body = .ok exts → (serverSigAlgs, value) ∈ exts →
    ∃ algs, splitNameList value = some algs ∧ ∀ alg, A.supportsPkAlg alg = true → alg ∈ algs

/- RFC text (verbatim):
RFC 8308 2.2:
     Implementations MUST NOT send an incorrect indicator name for their
     role.  Implementations MAY disconnect if the counterparty sends an
     incorrect indicator.  If "ext-info-c" or "ext-info-s" ends up being
     negotiated as a key exchange method, the parties MUST disconnect.
-/
/-- RFC 8308 §2.2: "Implementations MUST NOT send an incorrect indicator name
for their role." -/
def IndicatorRoleOk (side : Side) (t : Trace) : Prop :=
  ∀ ki, Msg.kexinit ki ∈ sentMsgs t → extInfoIndicator (otherSide side) ∉ ki.kexAlgs

/- RFC text (verbatim):
RFC 4253 9:
     Key re-exchange is started by sending an SSH_MSG_KEXINIT packet when
     not already doing a key exchange (as described in Section 7.1).  When
     this message is received, a party MUST respond with its own
     SSH_MSG_KEXINIT message, except when the received SSH_MSG_KEXINIT
     already was a reply.  Either party MAY initiate the re-exchange, but
     roles MUST NOT be changed (i.e., the server remains the server, and
     the client remains the client).

RFC 4253 7.3:
     Key exchange ends by each side sending an SSH_MSG_NEWKEYS message.
     This message is sent with the old keys and algorithms.  All messages
     sent after this message MUST use the new keys and algorithms.

RFC 8308 2.2:
     Implementations MUST NOT send an incorrect indicator name for their
     role.  Implementations MAY disconnect if the counterparty sends an
     incorrect indicator.  If "ext-info-c" or "ext-info-s" ends up being
     negotiated as a key exchange method, the parties MUST disconnect.

RFC 4253 10:
     If the server supports the service (and permits the client to use
     it), it MUST respond with the following:

        byte      SSH_MSG_SERVICE_ACCEPT
        string    service name

RFC 4252 5.4:
     The SSH server may send an SSH_MSG_USERAUTH_BANNER message at any
     time after this authentication protocol starts and before
     authentication is successful.  This message contains text to be
     displayed to the client user before authentication is attempted.  The
     format is as follows:

        byte      SSH_MSG_USERAUTH_BANNER
        string    message in ISO-10646 UTF-8 encoding [RFC3629]
        string    language tag [RFC3066]

RFC 4254 5:
     Channels are flow-controlled.  No data may be sent to a channel until
     a message is received to indicate that window space is available.

RFC 4254 5.2:
     After receiving this message, the recipient MAY send the given number
     of bytes more than it was previously allowed to send; the window size
     is incremented.  Implementations MUST correctly handle window sizes
     of up to 2^32 - 1 bytes.  The window MUST NOT be increased above
     2^32 - 1 bytes.
-/
/-- Whether the peer could have sent `m`, received at position i, under the
rules of this spec as far as this party's trace shows: the role allows it
(`senderOf`); a KEXINIT starts an exchange only when the previous one has
ended on this party's side too (RFC 4253 §9: "Key re-exchange is started by
sending an SSH_MSG_KEXINIT packet when not already doing a key exchange".
RFC 4253 §7.3: "Key exchange ends by each side sending an SSH_MSG_NEWKEYS message"; a
peer whose KEXINIT arrives before this party sent its NEWKEYS of the
previous exchange was still doing that exchange) and does not carry this
party's own extension indicator (RFC 8308 §2.2: "Implementations MAY
disconnect if the counterparty sends an incorrect indicator"); NEWKEYS and
the DH messages come inside the peer's key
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
  | .kexinit k =>
    (recvPositions pre isNewkeysMsg).length ≤ (sendPositions pre isNewkeysMsg).length ∧
    extInfoIndicator side ∉ k.kexAlgs
  | .newkeys => peerInKexWindow t i = true
  | .kexdhInit _ => peerInKexWindow t i = true
  | .kexdhReply .. => peerInKexWindow t i = true
  | .kexEcdhInit _ => peerInKexWindow t i = true
  | .kexEcdhReply .. => peerInKexWindow t i = true
  | .kexGexRequestOld _ | .kexGexRequest .. | .kexGexGroup .. | .kexGexInit _ | .kexGexReply .. =>
    peerInKexWindow t i = true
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

/- States no RFC rule: trace accessor. -/
/-- The DH group of the exchange the peer is in at position i. -/
def recvGroupAt (side : Side) (t : Trace) (i : Nat) : Option DhGroup :=
  match negAt side (t.take i) (recvPositions (t.take i) isNewkeysMsg).length with
  | some (.ok n) => dhGroupOf n.kex
  | _ => none

/- RFC text (verbatim):
RFC 4253 8:
     Values of 'e' or 'f' that are not in the range [1, p-1] MUST NOT be
     sent or accepted by either side.  If this condition is violated, the
     key exchange fails.
-/
/-- RFC 4253 §8: "Values of 'e' or 'f' that are not in the range [1, p-1]
MUST NOT be sent or accepted by either side. If this condition is violated,
the key exchange fails." -/
def DhValueBad (side : Side) (t : Trace) (i : Nat) : Msg → Prop
  | .kexdhInit e => ∃ G, recvGroupAt side t i = some G ∧ dhValueOk G e = false
  | .kexdhReply _ f _ => ∃ G, recvGroupAt side t i = some G ∧ dhValueOk G f = false
  | _ => False

/- RFC text (verbatim):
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

RFC 4253 7.1:
           After receiving the SSH_MSG_KEXINIT packet from the other side,
           each party will know whether their guess was right.  If the
           other party's guess was wrong, and this field was TRUE, the
           next packet MUST be silently ignored, and both sides MUST then
           act as determined by the negotiated key exchange method.  If
           the guess was right, key exchange MUST continue using the
           guessed packet.

RFC 4252 5.1:
     SSH_MSG_USERAUTH_SUCCESS MUST be sent only once.  When
     SSH_MSG_USERAUTH_SUCCESS has been sent, any further authentication
     requests received after that SHOULD be silently ignored.

RFC 4254 5.2:
     The maximum amount of data allowed is determined by the maximum
     packet size for the channel, and the current window size, whichever
     is smaller.  The window size is decremented by the amount of data
     sent.  Both parties MAY ignore all extra data sent after the allowed
     window is empty.
-/
/-- When a party may drop a received message without effect: IGNORE (RFC 4253
§11.2: "understand (and ignore)"); DEBUG (RFC 4253 §11.3: "allowed to ignore it"); an
unrecognized message (RFC 4253 §11.4: "MUST be otherwise ignored"); the packet after
a wrong guess (§7.1); a USERAUTH_REQUEST after SUCCESS was sent (RFC 4252
§5.1: "SHOULD be silently ignored"); channel data once this party's window
is empty (RFC 4254 §5.2: "Both parties MAY ignore all extra data sent after
the allowed window is empty"). -/
def Ignorable (side : Side) (t : Trace) (i : Nat) (m : Msg) : Prop :=
  (∃ d, m = .ignore d) ∨ (∃ a ms l, m = .debug a ms l) ∨ isUnrec m = true ∨
  wrongGuessAt side t i = true ∨ SessionIgnorable t i m ∨
  (side = .server ∧ (∃ u s a, m = .userauthRequest u s a) ∧ Msg.userauthSuccess ∈ sentMsgs (t.take i)) ∨
  (isDataMsg m = true ∧ ∃ ci, ChanOpenAt t ci i ∧ chanRecipient m = some ci.c ∧ recvWindowAt t ci i ≤ 0)

/- RFC text (verbatim):
RFC 4253 11.2:
     All implementations MUST understand (and ignore) this message at any
     time (after receiving the identification string).  No implementation
     is required to send them.  This message can be used as an additional
     protection measure against advanced traffic analysis techniques.

RFC 4253 11.4:
     An implementation MUST respond to all unrecognized messages with an
     SSH_MSG_UNIMPLEMENTED message in the order in which the messages were
     received.  Such messages MUST be otherwise ignored.  Later protocol
     versions may define other meanings for these message types.

RFC 4253 7.1:
           After receiving the SSH_MSG_KEXINIT packet from the other side,
           each party will know whether their guess was right.  If the
           other party's guess was wrong, and this field was TRUE, the
           next packet MUST be silently ignored, and both sides MUST then
           act as determined by the negotiated key exchange method.  If
           the guess was right, key exchange MUST continue using the
           guessed packet.

RFC 4253 8:
     Values of 'e' or 'f' that are not in the range [1, p-1] MUST NOT be
     sent or accepted by either side.  If this condition is violated, the
     key exchange fails.

RFC 4253 8:
     3. C verifies that K_S really is the host key for S (e.g., using
        certificates or a local database).  C is also allowed to accept
        the key without verification; however, doing so will render the
        protocol insecure against active attacks (but may be desirable for
        practical reasons in the short term in many environments).  C then
        computes K = f^x mod p, H = hash(V_C || V_S || I_C || I_S || K_S
        || e || f || K), and verifies the signature s on H.

RFC 4252 6:
     Message numbers of 80 and higher are reserved for protocols running
     after this authentication protocol, so receiving one of them before
     authentication is complete is an error, to which the server MUST
     respond by disconnecting, preferably with a proper disconnect message
     sent to ease troubleshooting.

RFC 8308 2.2:
     If a client or server offers "ext-info-c" or "ext-info-s"
     respectively, it MUST be prepared to accept an SSH_MSG_EXT_INFO
     message from the peer.
-/
/-- When a party must not act on a received message: IGNORE, an unrecognized
message and the packet after a wrong guess must be ignored (§11.2, §11.4,
§7.1); a DH value out of range (RFC 4253 §8: "MUST NOT be ... accepted"); the client
does not proceed on a KEXDH_REPLY it does not accept (§8 step 3); the server
does not pass on a message numbered 80 or higher before authentication is
complete (RFC 4252 §6). The peer's EXT_INFO (`extInfoRecvAt`) is not an
unrecognized message: RFC 8308 §2.2 "MUST be prepared to accept" it. -/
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
def MustNotProcess (P : Prims) (c : Conn) (i : Nat) (m : Msg) : Prop :=
  (∃ d, m = .ignore d) ∨ (isUnrec m = true ∧ extInfoRecvAt c.side c.trace i m = false) ∨
  wrongGuessAt c.side c.trace i = true ∨
  DhValueBad c.side c.trace i m ∨ EcdhValueBad P c i m ∨ GexValueBad c i m ∨
  (c.side = .client ∧ ∃ ks f sg, m = .kexGexReply ks f sg ∧ ¬ ClientAcceptsGexAt P c i ks f sg) ∨
  (c.side = .client ∧ ∃ ks f sg, m = .kexdhReply ks f sg ∧ ¬ ClientAcceptsAt P c i ks f sg) ∨
  (c.side = .client ∧ ∃ ks q sg, m = .kexEcdhReply ks q sg ∧ ¬ ClientAcceptsEcdhAt P c i ks q sg) ∨
  (c.side = .server ∧ 80 ≤ msgNum m ∧ beforeSuccessAt c.trace i)

/- RFC text (verbatim):
RFC 4253 7.1:
     Once a party has sent a SSH_MSG_KEXINIT message for key exchange or
     re-exchange, until it has sent a SSH_MSG_NEWKEYS message (Section
     7.3), it MUST NOT send any messages other than:

     o  Transport layer generic messages (1 to 19) (but
        SSH_MSG_SERVICE_REQUEST and SSH_MSG_SERVICE_ACCEPT MUST NOT be
        sent);

     o  Algorithm negotiation messages (20 to 29) (but further
        SSH_MSG_KEXINIT messages MUST NOT be sent);

     o  Specific key exchange method messages (30 to 49).

RFC 4252 6:
     Message numbers of 80 and higher are reserved for protocols running
     after this authentication protocol, so receiving one of them before
     authentication is complete is an error, to which the server MUST
     respond by disconnecting, preferably with a proper disconnect message
     sent to ease troubleshooting.

RFC 4253 8:
     Values of 'e' or 'f' that are not in the range [1, p-1] MUST NOT be
     sent or accepted by either side.  If this condition is violated, the
     key exchange fails.

RFC 8308 2.5:
     The cumulative size of an SSH_MSG_EXT_INFO message is limited only by
     the maximum packet length that an implementation may apply in
     accordance with [RFC4253].  Implementations MUST accept well-formed
     SSH_MSG_EXT_INFO messages up to the maximum packet length they
     accept.

strict-kex-01 3.2:
     When strict KEX is enabled, implementations MUST terminate the
     connection if they receive a non-KEX message during the initial key
     exchange.  Permitted messages include only SSH_MSG_KEXINIT,
     SSH_MSG_NEWKEYS and the messages specific to each KEX algorithm:
-/
/-- When each reason for refusing a received message applies. An
unrecognized message is never refused for its content or state: it is
answered with UNIMPLEMENTED (§11.4). The peer's EXT_INFO whose body is not
in the format of RFC 8308 §2.3 may be refused for its content; RFC 8308 §2.5
requires accepting only "well-formed SSH_MSG_EXT_INFO messages". With strict KEX on,
a message that breaks a rule of the initial exchange is refused
(`StrictViolation`). -/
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
def RefusalJustified (P : Prims) (c : Conn) (i : Nat) (m : Msg) : Refusal → Prop
  | .kexWindow => peerInKexWindow c.trace i = true ∧ kexAllowed (msgNum m) = false ∧ isUnrec m = false
  | .beforeAuth => c.side = .server ∧ 80 ≤ msgNum m ∧ beforeSuccessAt c.trace i
  | .content => (¬ m.SendValid ∧ isUnrec m = false) ∨
      (extInfoRecvAt c.side c.trace i m = true ∧
        ∃ n body e, m = .unrecognized n body ∧ decodeExtInfo body = .error e)
  | .dhValue => DhValueBad c.side c.trace i m ∨ EcdhValueBad P c i m ∨ GexValueBad c i m
  | .kexFailed => c.side = .client ∧
      ((∃ ks f sg, m = .kexdhReply ks f sg ∧ ¬ ClientAcceptsAt P c i ks f sg) ∨
        (∃ ks q sg, m = .kexEcdhReply ks q sg ∧ ¬ ClientAcceptsEcdhAt P c i ks q sg) ∨
        ∃ ks f sg, m = .kexGexReply ks f sg ∧ ¬ ClientAcceptsGexAt P c i ks f sg)
  | .outOfState => ¬ PeerConsistent c.side c.trace i m ∧ isUnrec m = false
  | .strictKex => StrictViolation c.side c.trace i m

/- RFC text (verbatim):
RFC 4253 7.1:
     Note, however, that during a key re-exchange, after sending a
     SSH_MSG_KEXINIT message, each party MUST be prepared to process an
     arbitrary number of messages that may be in-flight before receiving a
     SSH_MSG_KEXINIT message from the other party.

RFC 4253 11.4:
     An implementation MUST respond to all unrecognized messages with an
     SSH_MSG_UNIMPLEMENTED message in the order in which the messages were
     received.  Such messages MUST be otherwise ignored.  Later protocol
     versions may define other meanings for these message types.

strict-kex-01 3.2:
     When strict KEX is enabled, implementations MUST terminate the
     connection if they receive a non-KEX message during the initial key
     exchange.  Permitted messages include only SSH_MSG_KEXINIT,
     SSH_MSG_NEWKEYS and the messages specific to each KEX algorithm:
-/
/-- Every received message is handled in a way the RFCs allow: processed only
where nothing forbids it, ignored only where the RFCs allow ignoring, refused
only for a reason that applies. In particular a receiver accepts every
payload that decodes, except where the RFC requires or allows a rejection.
With strict KEX on, a message that breaks a rule of the initial key exchange
is neither processed nor ignored: it is refused as such (strict KEX §3.2,
`StrictViolation`), and the connection is then terminated
(`strictKexObligation`). -/
def HandlingOk (P : Prims) (c : Conn) : Prop :=
  ∀ (i : Nat) s m h, c.trace[i]? = some (Ev.recv s m h) →
    (StrictViolation c.side c.trace i m → h = .refused .strictKex) ∧
    match h with
    | .processed => ¬ MustNotProcess P c i m
    | .ignored => Ignorable c.side c.trace i m
    | .refused r => RefusalJustified P c i m r

/- RFC text (verbatim):
RFC 4253 11.4:
     An implementation MUST respond to all unrecognized messages with an
     SSH_MSG_UNIMPLEMENTED message in the order in which the messages were
     received.  Such messages MUST be otherwise ignored.  Later protocol
     versions may define other meanings for these message types.

RFC 8308 2.2:
     If a client or server offers "ext-info-c" or "ext-info-s"
     respectively, it MUST be prepared to accept an SSH_MSG_EXT_INFO
     message from the peer.
-/
/-- §11.4: the UNIMPLEMENTED replies owed so far, in receive order: one for
each unrecognized message that was not refused (`RefusalJustified`), is not
the packet after a wrong guess (§7.1: "silently ignored") and is not the
peer's EXT_INFO (RFC 8308 §2.2, `extInfoRecvAt`). Each carries the "packet
sequence number of rejected message" (`recvSeqNo`). -/
def unimplementedOwedSeqs (side : Side) (t : Trace) : List UInt32 :=
  (indexed t).filterMap (fun (i, e) => match e with
    | .recv _ (.unrecognized _ _) (.refused _) => none
    | .recv s (.unrecognized n b) _ =>
      if wrongGuessAt side t i || extInfoRecvAt side t i (.unrecognized n b) then none
      else some (UInt32.ofNat (recvSeqNo side t i s))
    | _ => none)

/- RFC text (verbatim):
RFC 4253 11.4:
     An implementation MUST respond to all unrecognized messages with an
     SSH_MSG_UNIMPLEMENTED message in the order in which the messages were
     received.  Such messages MUST be otherwise ignored.  Later protocol
     versions may define other meanings for these message types.
-/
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
/- RFC text (verbatim):
RFC 4253 7.1:
     Each of the algorithm name-lists MUST be a comma-separated list of
     algorithm names (see Algorithm Naming in [SSH-ARCH] and additional
     information in [SSH-NUMBERS]).  Each supported (allowed) algorithm
     MUST be listed in order of preference, from most to least.
-/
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

/- RFC text (verbatim):
RFC 4253 6.2:
     The following compression methods are currently defined:

        none     REQUIRED        no compression
        zlib     OPTIONAL        ZLIB (LZ77) compression

RFC 4253 6.3:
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

RFC 4253 6.4:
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

RFC 4253 6.6:
     The following public key and/or certificate formats are currently
     defined:

     ssh-dss           REQUIRED     sign   Raw DSS Key
     ssh-rsa           RECOMMENDED  sign   Raw RSA Key
     pgp-sign-rsa      OPTIONAL     sign   OpenPGP certificates (RSA key)
     pgp-sign-dss      OPTIONAL     sign   OpenPGP certificates (DSS key)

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

RFC 9142 3.4:
     Prior to the changes made by this document, diffie-hellman-
     group1-sha1 and diffie-hellman-group14-sha1 were MTI.  diffie-
     hellman-group14-sha1 is the stronger of the two.  Group14 (a 2048-bit
     MODP group) is defined in Section 3 of [RFC3526].  The SSH group1 is
     defined in Section 8.1 of [RFC4253] as using the Oakley Group 2
     provided in Section 6.2 of [RFC2409] (a 1024-bit MODP group).  This
     group1 MODP group with approximately 80 bits of security is too weak
     to be retained.  However, rather than jumping from the MTI status to
     making it disallowed, many implementers suggested that it should
     transition to deprecated first and be disallowed at a later time.
     The group14 MODP group using a SHA-1 hash for the KDF is not as weak
     as the group1 MODP group.  There are some legacy situations where it
     will still provide administrators with value, such as small hardware
     Internet of Things (IOT) devices that have insufficient compute and
     memory resources to use larger MODP groups before a timeout of the
     session occurs.  There was consensus to transition from MTI to a
     requirement status that provides for continued use with the
     expectation that it would be deprecated or disallowed in the future.
     Therefore, it is considered reasonable to retain the diffie-hellman-
     group14-sha1 exchange for interoperability with legacy
     implementations.  The diffie-hellman-group14-sha1 key exchange MAY be
     implemented, but should be put at the end of the list of negotiated
     key exchanges.

RFC 9142 3.4:
     The diffie-hellman-group1-sha1 and diffie-hellman-group-exchange-sha1
     SHOULD NOT be implemented.  The gss-group1-sha1-*, gss-
     group14-sha1-*, and gss-gex-sha1-* key exchanges are already
     specified as SHOULD NOT be implemented by [RFC8732].

RFC 4252 7:
     The only REQUIRED authentication 'method name' is "publickey"
     authentication.  All implementations MUST support this method;
     however, not all users need to have public keys, and most local
     policies are not likely to require public key authentication for all
     users in the near future.
-/
/-- RFC 4253 §6.2-§6.6 require these algorithms, and RFC 9142 §4
(updating RFC 4253) "diffie-hellman-group14-sha256"; RFC 4252 §7
requires publickey authentication. RFC 4253 §8.1 and §8.2 required
"diffie-hellman-group1-sha1" and "diffie-hellman-group14-sha1"; RFC 9142 §4
changes them to SHOULD NOT and MAY (RFC 9142 §3.4: "The
diffie-hellman-group14-sha1 key exchange MAY be implemented"), so neither is required here. Every advertised
algorithm is actually implemented. These predicates describe the
implementation, not wire data. -/
def CapabilitiesOk (a : Capabilities) (t : Trace) : Prop :=
  a.kex (nm "diffie-hellman-group14-sha256") = true ∧
  a.publicKey (nm "ssh-dss") = true ∧ a.cipher (nm "3des-cbc") = true ∧
  a.mac (nm "hmac-sha1") = true ∧ a.compression (nm "none") = true ∧
  a.authMethod (nm "publickey") = true ∧
  (∀ ki, Msg.kexinit ki ∈ sentMsgs t →
    (∀ n ∈ ki.kexAlgs, a.kex n = true) ∧
    (∀ n ∈ ki.hostKeyAlgs, a.publicKey n = true) ∧
    (∀ n ∈ ki.encC2S ++ ki.encS2C, a.cipher n = true) ∧
    (∀ n ∈ ki.macC2S ++ ki.macS2C, a.mac n = true) ∧
    (∀ n ∈ ki.compC2S ++ ki.compS2C, a.compression n = true))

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
structure Env where
  P : Prims
  capabilities : Capabilities
  ownLimits : Limits
  peerIndicated : Option Limits
  identMode : IdentMode
  auth : AuthPolicy
  /-- RFC 4253 §10: the services the server supports and permits, given the
  names of the service requests it processed earlier (`ServiceTraceOk`). -/
  services : List Bytes → Bytes → Bool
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
  /-- RFC 4252 §8: "the server MUST convert the password to the encoding
  used on that system for passwords": the server system's conversion of a
  UTF-8 password to its own encoding (none when it has no form there). -/
  passwordEncoding : Bytes → Option Bytes := some
  /-- RFC 4252 §8: "It is up to the server how to interpret the password and
  validate it against the password database": the database's check of a
  user's password in the system's encoding. -/
  passwordDatabase : Bytes → Bytes → Bool := fun _ _ => false

/- RFC text (verbatim):
RFC 4252 8:
     Note that the 'plaintext password' value is encoded in ISO-10646
     UTF-8.  It is up to the server how to interpret the password and
     validate it against the password database.  However, if the client
     reads the password in some other encoding (e.g., ISO 8859-1 - ISO
     Latin1), it MUST convert the password to ISO-10646 UTF-8 before
     transmitting, and the server MUST convert the password to the
     encoding used on that system for passwords.
-/
/-- The server's password check (`AuthPolicy.passwordCorrect`, on the
password as sent, in UTF-8) is the password database's check of the
password converted to the system's encoding. The client half is
`AuthMethod.SendValid` (the password is UTF-8). -/
def PasswordConvertedOk (E : Env) : Prop :=
  ∀ user pw, E.auth.passwordCorrect user pw = true ↔
    ∃ s, E.passwordEncoding pw = some s ∧ E.passwordDatabase user s = true

end Ssh
