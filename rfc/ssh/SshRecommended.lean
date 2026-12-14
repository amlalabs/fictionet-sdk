import SshRecommended.Part1

namespace Ssh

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
