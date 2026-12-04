import SshProtoSpec
import SshStrictKex
import SshExtInfo


/-! SSH trace and connection rules. The protocol package owns their wire types.
The requirements table in `SshProtoSpec` names the duties of both modules.
The companions `SshStrictKex` (draft-miller-sshm-strict-kex-01) and
`SshExtInfo` (RFC 8308) name theirs. -/

namespace Ssh

/-! ## A party's local trace

Rules that relate what a party receives to what it does are stated over its
local trace: the messages it sent and received, in its own order. A `recv`
event is the point where the party processes the message (messages are
processed in the order received); it records the packet's index among the
packets received, from 0, and how the party handled it. The index is the
packet's sequence number (RFC 4253 §6.4) modulo 2^32, except that strict KEX
restarts the sequence number after each NEWKEYS (`recvSeqNo`). -/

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

RFC 4253 8:
     3. C verifies that K_S really is the host key for S (e.g., using
        certificates or a local database).  C is also allowed to accept
        the key without verification; however, doing so will render the
        protocol insecure against active attacks (but may be desirable for
        practical reasons in the short term in many environments).  C then
        computes K = f^x mod p, H = hash(V_C || V_S || I_C || I_S || K_S
        || e || f || K), and verifies the signature s on H.

strict-kex-01 3.2:
     When strict KEX is enabled, implementations MUST terminate the
     connection if they receive a non-KEX message during the initial key
     exchange.  Permitted messages include only SSH_MSG_KEXINIT,
     SSH_MSG_NEWKEYS and the messages specific to each KEX algorithm:
-/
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
  /-- Strict KEX §3.2: with strict KEX on, the message breaks a rule of the
  initial key exchange (`StrictViolation`). -/
  | strictKex
  deriving DecidableEq, Repr

/- States no RFC rule: how a party handled a received message; which handling is allowed is `HandlingOk`. -/
inductive Handling where
  /-- Acted on, or passed to the layer above. -/
  | processed
  /-- Dropped without effect. -/
  | ignored
  /-- Treated as an error. -/
  | refused (r : Refusal)
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 4253 6.4:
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
inductive Ev where
  | send (m : Msg)
  | recv (seq : Nat) (m : Msg) (h : Handling)
  /-- The underlying connection is closed without another SSH packet. -/
  | closed
  deriving DecidableEq, Repr

/- States no RFC rule: a party's local trace. -/
abbrev Trace := List Ev

/- States no RFC rule: trace accessor. -/
def sentMsgs (t : Trace) : List Msg :=
  t.filterMap (fun e => match e with | .send m => some m | _ => none)

/- States no RFC rule: trace accessor. -/
def recvMsgs (t : Trace) : List Msg :=
  t.filterMap (fun e => match e with | .recv _ m _ => some m | _ => none)

/- States no RFC rule: trace accessor. -/
def recvSeqMsgs (t : Trace) : List (Nat × Msg) :=
  t.filterMap (fun e => match e with | .recv s m _ => some (s, m) | _ => none)

/- States no RFC rule: trace accessor. -/
/-- The received messages the party processed (not ignored, not refused). -/
def processedMsgs (t : Trace) : List Msg :=
  t.filterMap (fun e => match e with | .recv _ m .processed => some m | _ => none)

/- States no RFC rule: trace accessor. -/
def isRecvEv : Ev → Bool
  | .recv .. => true
  | _ => false

/- States no RFC rule: message test. -/
def isDisconnectMsg : Msg → Bool
  | .disconnect .. => true
  | _ => false

/- States no RFC rule: trace accessor. -/
def isDisconnectSendAt (t : Trace) (j : Nat) : Bool :=
  match t[j]? with
  | some (Ev.send m) => isDisconnectMsg m
  | _ => false

/- RFC text (verbatim):
RFC 4253 11.1:
     This message causes immediate termination of the connection.  All
     implementations MUST be able to process this message; they SHOULD be
     able to send this message.
-/
/-- RFC 4253 §10-§11: closure may use DISCONNECT or close the transport. -/
def isClosingAt (t : Trace) (j : Nat) : Bool :=
  isDisconnectSendAt t j || t[j]? == some Ev.closed

/- RFC text (verbatim):
RFC 4253 11.1:
     This message causes immediate termination of the connection.  All
     implementations MUST be able to process this message; they SHOULD be
     able to send this message.
-/
/-- RFC 4253 §11.1: neither a DISCONNECT nor transport closure has occurred. -/
def NoDisconnect (t : Trace) : Prop :=
  ∀ e ∈ t, match e with
    | .send m => isDisconnectMsg m = false
    | .recv _ m _ => isDisconnectMsg m = false
    | .closed => False

/- RFC text (verbatim):
RFC 4253 11.2:
     All implementations MUST understand (and ignore) this message at any
     time (after receiving the identification string).  No implementation
     is required to send them.  This message can be used as an additional
     protection measure against advanced traffic analysis techniques.
-/
/-- A party: the local traces it can produce (`traces`), and the traces at
which it may stop with nothing more to send and wait for input (`blocks`).
The second is part of the description because a party that may send
optional messages (IGNORE "at any time", RFC 4253 §11.2) can always produce
a send, so where it actually waits cannot be read off `traces`. -/
structure Party where
  traces : Trace → Prop
  blocks : Trace → Prop

/- States no RFC rule: well-formedness of a party description (it blocks only where it can still receive). -/
/-- RFC 4253 §10-§11: a party blocks only where it can still receive;
at every open trace it can block, send, or close the underlying transport. -/
def Party.Wf (T : Party) : Prop :=
  (∀ t, T.blocks t → T.traces t ∧ ∃ s m h, T.traces (t ++ [.recv s m h])) ∧
  (∀ t, T.traces t → NoDisconnect t →
    T.blocks t ∨ (∃ m, T.traces (t ++ [.send m])) ∨ T.traces (t ++ [.closed]))

/- States no RFC rule: the party waits for input. -/
/-- The party waits for input on an open connection. -/
def Idle (T : Party) (t : Trace) : Prop := T.blocks t ∧ NoDisconnect t

/- States no RFC rule: prefix of an infinite run. -/
/-- The first `n` events of an infinite run. -/
def runPrefix (r : Nat → Ev) (n : Nat) : Trace := (List.range n).map r

/- States no RFC rule: an infinite run of a party. -/
/-- An infinite run of the party: every prefix is one of its traces. -/
def Run (T : Party) (r : Nat → Ev) : Prop := ∀ n, T.traces (runPrefix r n)

/- States no RFC rule: the shape of a reply rule; the rules are the obligations below. -/
/-- A reply rule: event `i` of trace `t` creates an obligation (`owed t i`),
and in `t` it has been discharged (`met t i`). -/
structure Obligation where
  owed : Trace → Nat → Prop
  met : Trace → Nat → Prop

/- States no RFC rule: what discharging a reply rule means; the MUST rules are the obligations below. -/
/-- "MUST respond" / "will respond": every obligation is discharged before
the party waits for input, and in every infinite run it is discharged at
some later point, unless the connection has been closed (a DISCONNECT). So
a party that keeps sending IGNORE, or keeps receiving, never escapes it. -/
def Obliged (T : Party) (o : Obligation) : Prop :=
  (∀ t, Idle T t → ∀ i, o.owed t i → o.met t i) ∧
  (∀ r, Run T r → ∀ n i, o.owed (runPrefix r n) i →
    ∃ k, n ≤ k ∧ (o.met (runPrefix r k) i ∨ ¬ NoDisconnect (runPrefix r k)))


/- RFC text (verbatim):
RFC 4253 6.6:
     The key type MUST always be explicitly known (from algorithm
     negotiation or some other source).  It is not normally included in
     the key blob.

RFC 4252 7:
     Public key algorithms are defined in the transport layer
     specification [SSH-TRANS].  The 'public key blob' may contain
     certificates.
-/
/-- RFC 4252 §7, §9 and RFC 4253 §6.6: keys in sent authentication
requests and echoed probes have the format of the named algorithm. -/
def AuthKeyBlobsSendOk (t : Trace) : Prop :=
  ∀ m ∈ sentMsgs t, match m with
    | .userauthRequest _ _ (.publickeyQuery alg key) |
      .userauthRequest _ _ (.publickeySigned alg key _) |
      .userauthRequest _ _ (.hostbased alg key _ _ _) |
      .userauthPkOk alg key => PublicKeyBlobOk alg key
    | _ => True


/- RFC text (verbatim):
RFC 4253 7.3:
     Key exchange ends by each side sending an SSH_MSG_NEWKEYS message.
     This message is sent with the old keys and algorithms.  All messages
     sent after this message MUST use the new keys and algorithms.
-/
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

/- RFC text (verbatim):
RFC 4253 7.1:
           After receiving the SSH_MSG_KEXINIT packet from the other side,
           each party will know whether their guess was right.  If the
           other party's guess was wrong, and this field was TRUE, the
           next packet MUST be silently ignored, and both sides MUST then
           act as determined by the negotiated key exchange method.  If
           the guess was right, key exchange MUST continue using the
           guessed packet.
-/
/-- A wrongly guessed packet is discarded before its message number is
interpreted (§7.1), so even a discarded byte 21 does not install keys. -/
def epochIdxExcept (ignored : List Nat) (payloads : List Bytes) (i : Nat) : Nat :=
  ((List.range (min i payloads.length)).filter
    (fun j => !ignored.contains j && payloads[j]? == some [21])).length

/- States no RFC rule: a checked example. -/
/-- Discarding a wrong guess whose byte happens to be NEWKEYS must not
install keys; the next genuine NEWKEYS does. -/
example : epochIdxExcept [0] [[21], [21]] 1 = 0 ∧
    epochIdxExcept [0] [[21], [21]] 2 = 1 := by decide

/- RFC text (verbatim):
RFC 4253 6.4:
     where unencrypted_packet is the entire packet without 'mac' (the
     length fields, 'payload' and 'random padding'), and sequence_number
     is an implicit packet sequence number represented as uint32.  The
     sequence_number is initialized to zero for the first packet, and is
     incremented after every packet (regardless of whether encryption or
     MAC is in use).  It is never reset, even if keys/algorithms are
     renegotiated later.  It wraps around to zero after every 2^32
     packets.  The packet sequence_number itself is not included in the
     packet sent over the wire.

strict-kex-01 3.3:
     Specifically, the sequence number used when sending packets MUST be
     reset to zero immediately after any SSH_MSG_NEWKEYS packet is sent.

strict-kex-01 3.3:
     Likewise, the expected sequence number for packets received from the
     peer MUST be reset after a SSH_MSG_NEWKEYS is received.
-/
/-- The sequence number of packet i of a direction. RFC 4253 §6.4: "The
sequence_number is initialized to zero for the first packet, and is
incremented after every packet (regardless of whether encryption or MAC is
in use). It is never reset, even if keys/algorithms are renegotiated later.
It wraps around to zero after every 2^32 packets." With strict KEX on
(draft-miller-sshm-strict-kex-01 §3.3: "the sequence number used when sending packets MUST be reset to zero
immediately after any SSH_MSG_NEWKEYS packet is sent. Likewise, the expected
sequence number for packets received from the peer MUST be reset after a
SSH_MSG_NEWKEYS is received") it is the number of earlier packets of the
same key epoch: a NEWKEYS is the last packet of its epoch, so the count
starts again at zero after it. -/
def seqAt (strict : Strict) (ignored : List Nat) (payloads : List Bytes) (i : Nat) : Nat :=
  match strict with
  | .off => seqNo i
  | .on => seqNo ((List.range i).filter (fun j =>
      epochIdxExcept ignored payloads j = epochIdxExcept ignored payloads i)).length

/- States no RFC rule: a checked example. -/
/-- KEXINIT, KEXDH_REPLY, NEWKEYS, then two more packets: without strict KEX
the fourth packet has sequence number 3; with it the NEWKEYS still has 2 and
the packets after it 0 and 1. -/
example : seqAt .off [] [[20], [31], [21], [6], [52]] 3 = 3 ∧
    seqAt .on [] [[20], [31], [21], [6], [52]] 2 = 2 ∧
    seqAt .on [] [[20], [31], [21], [6], [52]] 3 = 0 ∧
    seqAt .on [] [[20], [31], [21], [6], [52]] 4 = 1 := by decide

/- RFC text (verbatim):
RFC 4251 9.3.3:
     Replay detection using monotonically increasing sequence numbers as
     input to the MAC, or HMAC in some cases, is described in [RFC2085],
     [RFC2246], [RFC2743], [RFC1964], [RFC2025], and [RFC4120].  The
     underlying construct is discussed in [RFC2104].  Essentially, a
     different sequence number in each packet ensures that at least this
     one input to the MAC function will be unique and will provide a
     nonrecurring MAC output that is not predictable to an attacker.  If
     the session stays active long enough, however, this sequence number
     will wrap.  This event may provide an attacker an opportunity to
     replay a previously recorded packet with an identical sequence number
     but only if the peers have not rekeyed since the transmission of the
     first packet with that sequence number.  If the peers have rekeyed,
     then the replay will be detected since the MAC check will fail.  For
     this reason, it must be emphasized that peers MUST rekey before a
     wrap of the sequence numbers.  Naturally, if an attacker does attempt
     to replay a captured packet before the peers have rekeyed, then the
     receiver of the duplicate packet will not be able to validate the MAC
     and it will be discarded.  The reason that the MAC will fail is
     because the receiver will formulate a MAC based upon the packet
     contents, the shared secret, and the expected sequence number.  Since
     the replayed packet will not be using that expected sequence number
     (the sequence number of the replayed packet will have already been
     passed by the receiver), the calculated MAC will not match the MAC
     received with the packet.
-/
/-- RFC 4251 §9.3.3: "peers MUST rekey before a wrap of the sequence
numbers", because a wrap lets an attacker "replay a previously recorded
packet with an identical sequence number but only if the peers have not
rekeyed since the transmission of the first packet with that sequence
number". So no two packets of one key epoch of a direction carry the same
sequence number. -/
def SeqNoWrapOk (strict : Strict) (ignored : List Nat) (payloads : List Bytes) : Prop :=
  ∀ i j, i < j → j < payloads.length →
    epochIdxExcept ignored payloads i = epochIdxExcept ignored payloads j →
    seqAt strict ignored payloads i ≠ seqAt strict ignored payloads j


/-! ## RFC 4253 §7.1 algorithm negotiation -/

/- RFC text (verbatim):
RFC 4253 7.1:
           Algorithm selection depends on whether the chosen key exchange
           algorithm requires a signature or an encryption-capable host
           key.  It MUST be possible to determine this from the public key
           algorithm name.  The first algorithm on the client's name-list
           that satisfies the requirements and is also supported by the
           server MUST be chosen.  If there is no such algorithm, both
           sides MUST disconnect.
-/
/-- Whether a key exchange method needs an encryption-capable or a
signature-capable host key, and what each host key algorithm can do. "It MUST
be possible to determine this from the public key algorithm name." -/
structure AlgCaps where
  kexNeedsEnc : Bytes → Bool
  kexNeedsSig : Bytes → Bool
  hostKeyEnc : Bytes → Bool
  hostKeySig : Bytes → Bool

/- RFC text (verbatim):
RFC 4253 6.6:
     The following public key and/or certificate formats are currently
     defined:

     ssh-dss           REQUIRED     sign   Raw DSS Key
     ssh-rsa           RECOMMENDED  sign   Raw RSA Key
     pgp-sign-rsa      OPTIONAL     sign   OpenPGP certificates (RSA key)
     pgp-sign-dss      OPTIONAL     sign   OpenPGP certificates (DSS key)

RFC 4253 8:
     The following steps are used to exchange a key.  In this, C is the
     client; S is the server; p is a large safe prime; g is a generator
     for a subgroup of GF(p); q is the order of the subgroup; V_S is S's
     identification string; V_C is C's identification string; K_S is S's
     public host key; I_C is C's SSH_MSG_KEXINIT message and I_S is S's
     SSH_MSG_KEXINIT message that have been exchanged before this part
     begins.

RFC 8332 3:
     The following new public key algorithms are defined:

       rsa-sha2-256        RECOMMENDED    sign    Raw RSA key
       rsa-sha2-512        OPTIONAL       sign    Raw RSA key

RFC 8709 3:
     This document describes a public key algorithm for use with SSH, as
     per [RFC4253], Section 6.6.  The name of the algorithm is "ssh-
     ed25519".  This algorithm only supports signing and not encryption.
-/
/-- The capabilities of the names defined in RFC 4253 §6.5, §6.6, RFC 9142
§3.2.2, RFC 8332 §3 and RFC 8709 §4: the three DH methods (`dhGroupOf`) need
a signature-capable host key; ssh-dss, ssh-rsa, pgp-sign-rsa, pgp-sign-dss,
rsa-sha2-256, rsa-sha2-512 and ssh-ed25519 (`signingKeyAlgs`) sign. -/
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
def rfcCaps : AlgCaps where
  kexNeedsEnc := fun _ => false
  kexNeedsSig := fun n => (dhGroupOf n).isSome || (ecdhCurveOf n).isSome || (gexHashOf n).isSome
  hostKeyEnc := fun _ => false
  hostKeySig := fun n => decide (n ∈ signingKeyAlgs)

/- RFC text (verbatim):
RFC 4253 7.1:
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
-/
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

/- RFC text (verbatim):
RFC 4253 7.1:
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
-/
/-- "If both sides make the same guess, that algorithm MUST be used.
Otherwise" the iteration above. -/
def chooseKex (caps : AlgCaps) (c s : KexInit) : Option Bytes :=
  match c.kexAlgs.head?, s.kexAlgs.head? with
  | some a, some b => if a = b then some a else c.kexAlgs.find? (kexCandidate caps c s)
  | _, _ => c.kexAlgs.find? (kexCandidate caps c s)

/- RFC text (verbatim):
RFC 4253 7.1:
           Algorithm selection depends on whether the chosen key exchange
           algorithm requires a signature or an encryption-capable host
           key.  It MUST be possible to determine this from the public key
           algorithm name.  The first algorithm on the client's name-list
           that satisfies the requirements and is also supported by the
           server MUST be chosen.  If there is no such algorithm, both
           sides MUST disconnect.
-/
/-- "The first algorithm on the client's name-list that satisfies the
requirements and is also supported by the server MUST be chosen." -/
def chooseHostKey (caps : AlgCaps) (kex : Bytes) (c s : KexInit) : Option Bytes :=
  c.hostKeyAlgs.find? (fun h =>
    s.hostKeyAlgs.contains h &&
    (!caps.kexNeedsEnc kex || caps.hostKeyEnc h) &&
    (!caps.kexNeedsSig kex || caps.hostKeySig h))

/- RFC text (verbatim):
RFC 4253 7.1:
        encryption_algorithms
           A name-list of acceptable symmetric encryption algorithms (also
           known as ciphers) in order of preference.  The chosen
           encryption algorithm to each direction MUST be the first
           algorithm on the client's name-list that is also on the
           server's name-list.  If there is no such algorithm, both sides
           MUST disconnect.
-/
/-- Encryption, MAC and compression: "the first algorithm on the client's
name-list that is also on the server's name-list". -/
def chooseFirst (client server : List Bytes) : Option Bytes :=
  client.find? (server.contains ·)

/- RFC text (verbatim):
RFC 4253 7.1:
        If no algorithm satisfying all these conditions can be found, the
        connection fails, and both sides MUST disconnect.
-/
/-- Which category had no common algorithm. -/
inductive NegotiationFailure where
  | kex | hostKey | encC2S | encS2C | macC2S | macS2C | compC2S | compS2C
  deriving DecidableEq, Repr

/- States no RFC rule: the algorithm chosen in each category of RFC 4253 7.1. -/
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

/- RFC text (verbatim):
RFC 4253 7.1:
        If no algorithm satisfying all these conditions can be found, the
        connection fails, and both sides MUST disconnect.

RFC 4253 7.1:
        encryption_algorithms
           A name-list of acceptable symmetric encryption algorithms (also
           known as ciphers) in order of preference.  The chosen
           encryption algorithm to each direction MUST be the first
           algorithm on the client's name-list that is also on the
           server's name-list.  If there is no such algorithm, both sides
           MUST disconnect.

RFC 4253 7.1:
        mac_algorithms
           A name-list of acceptable MAC algorithms in order of
           preference.  The chosen MAC algorithm MUST be the first
           algorithm on the client's name-list that is also on the
           server's name-list.  If there is no such algorithm, both sides
           MUST disconnect.

RFC 4253 7.1:
        compression_algorithms
           A name-list of acceptable compression algorithms in order of
           preference.  The chosen compression algorithm MUST be the first
           algorithm on the client's name-list that is also on the
           server's name-list.  If there is no such algorithm, both sides
           MUST disconnect.

RFC 4253 7.1:
        languages
           This is a name-list of language tags in order of preference
           [RFC3066].  Both parties MAY ignore this name-list.  If there
           are no language preferences, this name-list SHOULD be empty as
           defined in Section 5 of [SSH-ARCH].  Language tags SHOULD NOT
           be present unless they are known to be needed by the sending
           party.

RFC 8308 2.2:
     Implementations MUST NOT send an incorrect indicator name for their
     role.  Implementations MAY disconnect if the counterparty sends an
     incorrect indicator.  If "ext-info-c" or "ext-info-s" ends up being
     negotiated as a key exchange method, the parties MUST disconnect.
-/
/-- The negotiated algorithms, from the client's KEXINIT `c` and the server's
`s`. Languages: "Both parties MAY ignore this name-list." On failure "both
sides MUST disconnect". RFC 8308 §2.2: "If "ext-info-c" or "ext-info-s" ends
up being negotiated as a key exchange method, the parties MUST disconnect":
choosing an indicator name is a failure of the key exchange category. -/
def negotiate (caps : AlgCaps) (c s : KexInit) : Except NegotiationFailure Negotiated := do
  let kex ← (chooseKex caps c s).elim (.error .kex) .ok
  let kex ← (if isExtInfoIndicator kex then Except.error NegotiationFailure.kex else Except.ok kex)
  let hk ← (chooseHostKey caps kex c s).elim (.error .hostKey) .ok
  let ec ← (chooseFirst c.encC2S s.encC2S).elim (.error .encC2S) .ok
  let es ← (chooseFirst c.encS2C s.encS2C).elim (.error .encS2C) .ok
  let mc ← (chooseFirst c.macC2S s.macC2S).elim (.error .macC2S) .ok
  let ms ← (chooseFirst c.macS2C s.macS2C).elim (.error .macS2C) .ok
  let cc ← (chooseFirst c.compC2S s.compC2S).elim (.error .compC2S) .ok
  let cs ← (chooseFirst c.compS2C s.compS2C).elim (.error .compS2C) .ok
  pure ⟨kex, hk, ec, es, mc, ms, cc, cs⟩

/- RFC text (verbatim):
RFC 4253 7:
     The guess is considered wrong if:

     o  the kex algorithm and/or the host key algorithm is guessed wrong
        (server and client have different preferred algorithm), or
     o  if any of the other algorithms cannot be agreed upon (the
        procedure is defined below in Section 7.1).
-/
/-- "The guess is considered wrong if: the kex algorithm and/or the host key
algorithm is guessed wrong (server and client have different preferred
algorithm), or if any of the other algorithms cannot be agreed upon." -/
def guessWrong (caps : AlgCaps) (c s : KexInit) : Bool :=
  c.kexAlgs.head? != s.kexAlgs.head? || c.hostKeyAlgs.head? != s.hostKeyAlgs.head? ||
  (match negotiate caps c s with | .ok _ => false | .error _ => true)

/-! ## RFC 4253 §7.1, §9, §11: rules over a direction's messages -/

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
-/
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

/- RFC text (verbatim):
RFC 4253 7.3:
     Key exchange ends by each side sending an SSH_MSG_NEWKEYS message.
     This message is sent with the old keys and algorithms.  All messages
     sent after this message MUST use the new keys and algorithms.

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
-/
/-- The messages a party sends, in order, respect the kex window. NEWKEYS
ends a key exchange (§7.3: "Key exchange ends by each side sending an
SSH_MSG_NEWKEYS message"), so it is sent only inside a window. -/
def kexWindowOk : Bool → List Msg → Bool
  | _, [] => true
  | false, m :: r =>
    if msgNum m = 20 then kexWindowOk true r else msgNum m != 21 && kexWindowOk false r
  | true, m :: r => if msgNum m = 21 then kexWindowOk false r else kexAllowed (msgNum m) && kexWindowOk true r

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
-/
def KexWindowOk (sent : List Msg) : Prop := kexWindowOk false sent = true

/- RFC text (verbatim):
RFC 4253 4.2:
     Key exchange will begin immediately after sending this identifier.
     All packets following the identification string SHALL use the binary
     packet protocol, which is described in Section 6.

RFC 4253 10:
     After the key exchange, the client requests a service.  The service
     is identified by a name.  The format of names and procedures for
     defining new names are defined in [SSH-ARCH] and [SSH-NUMBERS].
-/
/-- §4.2 "Key exchange will begin immediately after sending this identifier"
and §10 "After the key exchange, the client requests a service": before a
party's first NEWKEYS it sends only KEXINIT and the messages allowed during a
key exchange. -/
def beforeFirstKexOk : List Msg → Bool
  | [] => true
  | m :: r => if msgNum m = 21 then true else (msgNum m = 20 || kexAllowed (msgNum m)) && beforeFirstKexOk r

/- RFC text (verbatim):
RFC 4253 4.2:
     Key exchange will begin immediately after sending this identifier.
     All packets following the identification string SHALL use the binary
     packet protocol, which is described in Section 6.
-/
def BeforeFirstKexOk (sent : List Msg) : Prop := beforeFirstKexOk sent = true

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
/-- §11.1: "The sender MUST NOT send or receive any data after this message,
and the recipient MUST NOT accept any data after receiving this message." A
sent DISCONNECT is the last event of the sender's trace; after a received
DISCONNECT the recipient processes no further message. -/
def DisconnectRule (t : Trace) : Prop :=
  (∀ i, isClosingAt t i = true → i + 1 = t.length) ∧
  (∀ i s m h, t[i]? = some (Ev.recv s m h) → isDisconnectMsg m = true →
    ∀ j, i < j → j < t.length → ∀ s' m' h', t[j]? ≠ some (Ev.recv s' m' h'))

/- States no RFC rule: the sequence numbers carried by the UNIMPLEMENTED messages sent. -/
/-- The sequence numbers carried by the UNIMPLEMENTED messages sent (§11.4). -/
def unimplementedSent (sent : List Msg) : List UInt32 :=
  sent.filterMap (fun m => match m with | .unimplemented s => some s | _ => none)

/- RFC text (verbatim):
RFC 4253 7.1:
     Note, however, that during a key re-exchange, after sending a
     SSH_MSG_KEXINIT message, each party MUST be prepared to process an
     arbitrary number of messages that may be in-flight before receiving a
     SSH_MSG_KEXINIT message from the other party.
-/
/-- In receive order, the peer is inside its key exchange window: the last
KEXINIT received came after the last NEWKEYS received. -/
def recvKexState : Bool → List Ev → Bool
  | st, [] => st
  | st, .recv _ m _ :: r =>
    recvKexState (match m with | .kexinit _ => true | .newkeys => false | _ => st) r
  | st, _ :: r => recvKexState st r

/- RFC text (verbatim):
RFC 4253 7.1:
     Note, however, that during a key re-exchange, after sending a
     SSH_MSG_KEXINIT message, each party MUST be prepared to process an
     arbitrary number of messages that may be in-flight before receiving a
     SSH_MSG_KEXINIT message from the other party.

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
-/
def peerInKexWindow (t : Trace) (i : Nat) : Bool := recvKexState false (t.take i)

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
-/
/-- §7.2: the session identifier is the exchange hash of the first key
exchange and "is not changed, even if keys are later re-exchanged". -/
def sessionId (hashes : List Bytes) : Option Bytes := hashes.head?


/- RFC text (verbatim):
RFC 4253 6.2:
     If compression has been negotiated, the 'payload' field (and only it)
     will be compressed using the negotiated algorithm.  The
     'packet_length' field and 'mac' will be computed from the compressed
     payload.  Encryption will be done after compression.

RFC 4253 6.2:
     The following compression methods are currently defined:

        none     REQUIRED        no compression
        zlib     OPTIONAL        ZLIB (LZ77) compression
-/
/-- §6.2: "the 'payload' field (and only it) will be compressed"; "The
compression context is initialized after each key exchange, and is passed
from one packet to the next". `prevIn` / `prevOut` are the earlier payloads
of the same direction and key epoch and their compressed forms. -/
def CompressOk (P : Prims) : CompAlg → (prevIn prevOut : List Bytes) → (input out : Bytes) → Prop
  | .none, _, _, i, o => o = i
  | .zlib, pi, po, i, o => P.zlibOk pi po i o

/- RFC text (verbatim):
RFC 4253 6.3:
     The ciphers in each direction MUST run independently of each other.
     Implementations MUST allow the algorithm for each direction to be
     independently selected, if multiple algorithms are allowed by local
     policy.  In practice however, it is RECOMMENDED that the same
     algorithm be used in both directions.
-/
inductive Dir where
  | c2s
  | s2c
  deriving DecidableEq, Repr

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
-/
/-- What one key exchange produced (§7.2: "a shared secret K, and an exchange
hash H"), with the algorithms it negotiated. -/
structure KexOutput where
  neg : Negotiated
  K : Int
  H : Bytes

/- RFC text (verbatim):
RFC 4253 7.2:
     Each key exchange method specifies a hash function that is used in
     the key exchange.  The same hash algorithm MUST be used in key
     derivation.  Here, we'll call it HASH.

RFC 8268 3:
     The method of key exchange used for the name "diffie-hellman-
     group14-sha256" is the same as that for "diffie-hellman-group14-sha1"
     except that the SHA256 hash algorithm is used.  It is recommended
     that "diffie-hellman-group14-sha256" SHOULD be supported to smooth
     the transition to newer group sizes.
-/
/-- §7.2 "Each key exchange method specifies a hash function ... The same hash
algorithm MUST be used in key derivation": the DH method's hash
(`DhGroup.hash`), SHA-1 for both methods of §8.1 and §8.2 and SHA-256 for
"diffie-hellman-group14-sha256" (RFC 9142 §3.2.2, RFC 8268 §3). -/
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
def kexHashOf (kex : Bytes) : Option (Bytes → Bytes) :=
  match dhGroupOf kex, ecdhCurveOf kex with
  | some G, _ => some G.hash.run
  | none, some C => some C.hash.run
  | none, none => (gexHashOf kex).map HashAlg.run

/- RFC text (verbatim):
RFC 4253 7.2:
     o  Initial IV client to server: HASH(K || H || "A" || session_id)
        (Here K is encoded as mpint and "A" as byte and session_id as raw
        data.  "A" means the single character A, ASCII 65).
-/
/-- The algorithms and keys a direction uses in one key epoch. -/
structure EpochState where
  cipher : CipherAlg
  mac : MacAlg
  comp : CompAlg
  iv : Bytes
  encKey : Bytes
  macKey : Bytes

/- RFC text (verbatim):
RFC 4253 6:
        payload
           The useful contents of the packet.  If compression has been
           negotiated, this field is compressed.  Initially, compression
           MUST be "none".

RFC 4253 6.4:
     The message authentication algorithm and key are negotiated during
     key exchange.  Initially, no MAC will be in effect, and its length
     MUST be zero.  After key exchange, the 'mac' for the selected MAC
     algorithm will be computed before encryption from the concatenation
     of packet data:

        mac = MAC(key, sequence_number || unencrypted_packet)
-/
/-- Epoch 0: cipher, MAC and compression "none" (§6: "Initially, no MAC will
be in effect"; §6.2, §6.3; the first key exchange starts in the clear). -/
def EpochState.initial : EpochState := ⟨.none, .none, .none, [], [], []⟩

/- RFC text (verbatim):
RFC 4253 6.3:
     The ciphers in each direction MUST run independently of each other.
     Implementations MUST allow the algorithm for each direction to be
     independently selected, if multiple algorithms are allowed by local
     policy.  In practice however, it is RECOMMENDED that the same
     algorithm be used in both directions.
-/
def dirAlgNames (n : Negotiated) : Dir → Bytes × Bytes × Bytes
  | .c2s => (n.encC2S, n.macC2S, n.compC2S)
  | .s2c => (n.encS2C, n.macS2C, n.compS2C)

/- RFC text (verbatim):
RFC 4253 7.2:
     o  Initial IV client to server: HASH(K || H || "A" || session_id)
        (Here K is encoded as mpint and "A" as byte and session_id as raw
        data.  "A" means the single character A, ASCII 65).
-/
/-- §7.2: client to server uses "A" (initial IV), "C" (encryption key) and
"E" (integrity key); server to client uses "B", "D" and "F". -/
def dirLetters : Dir → UInt8 × UInt8 × UInt8
  | .c2s => (ivC2S, encKeyC2S, macKeyC2S)
  | .s2c => (ivS2C, encKeyS2C, macKeyS2C)

/- RFC text (verbatim):
RFC 4253 7.2:
     o  Initial IV client to server: HASH(K || H || "A" || session_id)
        (Here K is encoded as mpint and "A" as byte and session_id as raw
        data.  "A" means the single character A, ASCII 65).

RFC 4253 7.2:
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
/-- The epoch after key exchange `k`, for direction `dir`, with session
identifier `sid`: the direction's negotiated cipher, MAC and compression, and
keys of exactly the lengths they need ("As many bytes as needed are taken from
the beginning of the hash value", RFC 4253 7.2). `none` for an algorithm outside RFC 4253. -/
def epochFromKex (sid : Bytes) (dir : Dir) (k : KexOutput) : Option EpochState := do
  let hash ← kexHashOf k.neg.kex
  let (cn, mn, zn) := dirAlgNames k.neg dir
  let c ← cipherAlgOf cn
  let m ← macAlgOf mn
  let z ← compAlgOf zn
  let (li, lk, lm) := dirLetters dir
  pure ⟨c, m, z, deriveKey hash k.K k.H li sid c.ivLen,
    deriveKey hash k.K k.H lk sid c.keyLen, deriveKey hash k.K k.H lm sid m.keyLen⟩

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

RFC 4253 7.3:
     Key exchange ends by each side sending an SSH_MSG_NEWKEYS message.
     This message is sent with the old keys and algorithms.  All messages
     sent after this message MUST use the new keys and algorithms.
-/
/-- Epoch n of a direction, given the outputs of the key exchanges so far in
order: epoch 0 is the initial state, epoch n+1 uses the n-th output (from 0).
The session identifier is H of the first exchange (§7.2: "Once computed, the
session identifier is not changed, even if keys are later re-exchanged"). -/
def epochAt (dir : Dir) (kexes : List KexOutput) : Nat → Option EpochState
  | 0 => some EpochState.initial
  | n + 1 =>
    match kexes[n]?, kexes.head? with
    | some k, some k0 => epochFromKex k0.H dir k
    | _, _ => none

/- RFC text (verbatim):
RFC 4253 6:
        random padding
           Arbitrary-length padding, such that the total length of
           (packet_length || padding_length || payload || random padding)
           is a multiple of the cipher block size or 8, whichever is
           larger.  There MUST be at least four bytes of padding.  The
           padding SHOULD consist of random bytes.  The maximum amount of
           padding is 255 bytes.

RFC 4253 6.4:
        mac = MAC(key, sequence_number || unencrypted_packet)
-/
def EpochState.framing (P : Prims) (s : EpochState) : Framing :=
  ⟨s.cipher.framingBlock, s.mac.len, fun seq unenc => s.mac.compute P s.macKey seq unenc⟩

/- RFC text (verbatim):
RFC 4253 6.3:
     An encryption algorithm and a key will be negotiated during the key
     exchange.  When encryption is in effect, the packet length, padding
     length, payload, and padding fields of each packet MUST be encrypted
     with the given algorithm.
-/
def EpochState.cipherOf (P : Prims) (s : EpochState) : Cipher := s.cipher.cipher P s.encKey s.iv

/- States no RFC rule: a checked example. -/
/-- RFC 4253 §6.3, §6.4 table entries, checked. -/
example : cipherAlgOf (nm "3des-cbc") = some .des3Cbc ∧ CipherAlg.des3Cbc.keyLen = 24 ∧
    CipherAlg.des3Cbc.ivLen = 8 ∧ cipherAlgOf (nm "twofish-cbc") = some (.cbc .twofish 32) ∧
    cipherAlgOf (nm "aes128-cbc") = some (.cbc .aes 16) ∧
    (CipherAlg.cbc .aes 16).framingBlock = 16 ∧ cipherAlgOf (nm "aes128-ctr") = some (.ctr .aes 16) ∧
    cipherAlgOf (nm "3des-ctr") = some .des3Ctr ∧ cipherAlgOf (nm "aes128-gcm@openssh.com") = none := by decide
/- States no RFC rule: a checked example. -/
example : macAlgOf (nm "hmac-sha1-96") = some .hmacSha1_96 ∧ MacAlg.hmacSha1_96.len = 12 ∧
    MacAlg.hmacSha1_96.keyLen = 20 ∧ MacAlg.hmacMd5.len = 16 ∧ MacAlg.none.len = 0 := by decide
/- States no RFC rule: a checked example. -/
/-- The initial epoch frames as `Framing.initial`: block 8, no MAC. -/
example (P : Prims) : (EpochState.initial.framing P).blockSize = Framing.initial.blockSize ∧
    (EpochState.initial.framing P).macLen = Framing.initial.macLen := ⟨rfl, rfl⟩


/- States no RFC rule: list helper. -/
/-- The indices of the packets of epoch `e`. -/
def epochIdxs (payloads : List Bytes) (e : Nat) : List Nat :=
  (List.range payloads.length).filter (fun i => epochIdx payloads i = e)

/- States no RFC rule: list helper. -/
/-- RFC 4253 §7.1, §7.3: epoch membership excludes discarded guesses. -/
def epochIdxsExcept (ignored : List Nat) (payloads : List Bytes) (e : Nat) : List Nat :=
  (List.range payloads.length).filter (fun i => epochIdxExcept ignored payloads i = e)

/- States no RFC rule: list helper. -/
def pick (l : List Bytes) (is : List Nat) : List Bytes := is.filterMap (l[·]?)

/- States no RFC rule: the shape shared by the sender's and the receiver's packet rules. -/
/-- A packet rule: `SendPacket` for what a sender may emit, `RecvPacketForm`
for what a receiver may accept. -/
abbrev PacketRule := Framing → (limit seq : Nat) → (payload unenc mac : Bytes) → Prop

/- RFC text (verbatim):
RFC 4253 6.2:
     If compression has been negotiated, the 'payload' field (and only it)
     will be compressed using the negotiated algorithm.  The
     'packet_length' field and 'mac' will be computed from the compressed
     payload.  Encryption will be done after compression.

RFC 4253 6.3:
     An encryption algorithm and a key will be negotiated during the key
     exchange.  When encryption is in effect, the packet length, padding
     length, payload, and padding fields of each packet MUST be encrypted
     with the given algorithm.

RFC 4253 6.4:
        mac = MAC(key, sequence_number || unencrypted_packet)

RFC 4253 6.3:
     The encrypted data in all packets sent in one direction SHOULD be
     considered a single data stream.  For example, initialization vectors
     SHOULD be passed from the end of one packet to the beginning of the
     next packet.  All ciphers SHOULD use keys with an effective key
     length of 128 bits or more.

RFC 4253 7.3:
     Key exchange ends by each side sending an SSH_MSG_NEWKEYS message.
     This message is sent with the old keys and algorithms.  All messages
     sent after this message MUST use the new keys and algorithms.
-/
/-- The wire bytes `wire` of one direction carrying the uncompressed payloads
`payloads`, given the outputs `kexes` of the key exchanges, the limits `L`
of the receiver and the packet rule `pkt`. For every packet i, in key epoch
e = `epochIdx payloads i`:
* the epoch's algorithms and keys are `epochAt dir kexes e` (§7.3);
* the payload is compressed with the epoch's method, its context starting
  fresh at the epoch (§6.2); the uncompressed payload is at most `L.payload`
  bytes (§6.1). Sending requires a message number; receiving can deliver an
  empty payload to the decoder or the unconditional wrong-guess discard;
* the packet is framed by `pkt` with the epoch's block size, MAC and
  MAC key over the compressed payload ("The 'packet_length' field and 'mac'
  will be computed from the compressed payload"), sequence number
  `seqAt strict ignored payloads i`: i mod 2^32 (§6.4: "never reset"), or with
  strict KEX on the count since the last NEWKEYS (draft §3.3), and total size
  at most `L.total`;
and the wire is, epoch by epoch, the packets encrypted as one stream with the
epoch's cipher, key and IV, each followed by its unencrypted MAC ("Encryption
will be done after compression"). -/
def DirectionWire (pkt : PacketRule) (P : Prims) (dir : Dir) (kexes : List KexOutput) (L : Limits)
    (payloads : List Bytes) (wire : Bytes) (ignored : List Nat := []) (allowEmpty : Bool := false)
    (strict : Strict := .off) : Prop :=
  ∃ comp unencs macs : List Bytes,
    comp.length = payloads.length ∧ unencs.length = payloads.length ∧
    macs.length = payloads.length ∧
    (∀ i, i < payloads.length →
      ∃ s, epochAt dir kexes (epochIdxExcept ignored payloads i) = some s ∧
        (let same := (List.range i).filter (fun j => epochIdxExcept ignored payloads j = epochIdxExcept ignored payloads i)
         CompressOk P s.comp (pick payloads same) (pick comp same)
           (payloads.getD i []) (comp.getD i [])) ∧
        (allowEmpty = true ∨ payloads.getD i [] ≠ []) ∧ (payloads.getD i []).length ≤ L.payload ∧
        pkt (s.framing P) L.total (seqAt strict ignored payloads i) (comp.getD i []) (unencs.getD i [])
          (macs.getD i [])) ∧
    wire = ((List.range (epochIdxExcept ignored payloads payloads.length + 1)).map (fun e =>
      match epochAt dir kexes e with
      | some s => wireOf (s.cipherOf P) (pick unencs (epochIdxsExcept ignored payloads e))
                    (pick macs (epochIdxsExcept ignored payloads e))
      | none => [])).flatten

/- RFC text (verbatim):
RFC 4253 6:
        random padding
           Arbitrary-length padding, such that the total length of
           (packet_length || padding_length || payload || random padding)
           is a multiple of the cipher block size or 8, whichever is
           larger.  There MUST be at least four bytes of padding.  The
           padding SHOULD consist of random bytes.  The maximum amount of
           padding is 255 bytes.

RFC 4253 6:
     The minimum size of a packet is 16 (or the cipher block size,
     whichever is larger) bytes (plus 'mac').  Implementations SHOULD
     decrypt the length after receiving the first 8 (or cipher block size,
     whichever is larger) bytes of a packet.
-/
/-- A sender's direction: its wire is a `DirectionWire` of the payloads it
sends, for the limits it may assume of the peer (`defaultPeerLimits` unless
it knows more). -/
def SendDirectionOk (P : Prims) (dir : Dir) (kexes : List KexOutput) (peer : Limits)
    (payloads : List Bytes) (wire : Bytes) (strict : Strict := .off) : Prop :=
  DirectionWire SendPacket P dir kexes peer payloads wire [] false strict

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
/-- A receiver with limits `L` (`RecvLimits L`) that has read `wire` delivers
payloads `delivered` only if some prefix of the wire carries them in packets
it may accept (`RecvPacketForm`: the MAC matches, the fields parse, the size
is within `L`); it switches keys on receiving NEWKEYS, since `epochIdx` counts
the received NEWKEYS payloads. Whether it also enforces the sender's padding
and alignment rules is its choice. -/
def RecvDirectionSound (P : Prims) (dir : Dir) (kexes : List KexOutput) (L : Limits)
    (wire : Bytes) (delivered : List Bytes) (ignored : List Nat := []) (strict : Strict := .off) :
    Prop :=
  ∃ used rest, wire = used ++ rest ∧
    DirectionWire RecvPacketForm P dir kexes L delivered used ignored true strict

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

RFC 4253 7.1:
     Note, however, that during a key re-exchange, after sending a
     SSH_MSG_KEXINIT message, each party MUST be prepared to process an
     arbitrary number of messages that may be in-flight before receiving a
     SSH_MSG_KEXINIT message from the other party.
-/
/-- And it delivers every payload of every prefix of the wire that a
conforming sender could have produced within the receiver's limits (§6.1:
"All implementations MUST be able to process packets with an uncompressed
payload length of 32768 bytes or less and a total packet size of 35000 bytes
or less"; `RecvLimits L` makes `L` at least that). `ConnOk` requires this
until the party stops reading (`RecvStopped`). -/
def RecvDirectionComplete (P : Prims) (dir : Dir) (kexes : List KexOutput) (L : Limits)
    (wire : Bytes) (delivered : List Bytes) (ignored : List Nat := []) (strict : Strict := .off) :
    Prop :=
  ∀ payloads used rest, wire = used ++ rest →
    DirectionWire SendPacket P dir kexes L payloads used ignored true strict →
    payloads <+: delivered



/- RFC text (verbatim):
RFC 4252 5:
     The 'user name' and 'service name' are repeated in every new
     authentication attempt, and MAY change.  The server implementation
     MUST carefully check them in every message, and MUST flush any
     accumulated authentication states if they change.  If it is unable to
     flush an authentication state, it MUST disconnect if the 'user name'
     or 'service name' changes.

RFC 4252 5:
     If the requested 'user name' does not exist, the server MAY
     disconnect, or MAY send a bogus list of acceptable authentication
     'method name' values, but never accept any.  This makes it possible
     for the server to avoid disclosing information on which accounts
     exist.  In any case, if the 'user name' does not exist, the
     authentication request MUST NOT be accepted.

RFC 4252 9:
     The server MUST verify that the host key actually belongs to the
     client host named in the message, that the given user on that host is
     allowed to log in, and that the 'signature' value is a valid
     signature on the appropriate value by the given host key.  The server
     MAY ignore the client 'user name', if it wants to authenticate only
     the client host.
-/
/-- The server's knowledge about users, keys and passwords. -/
structure AuthPolicy where
  userExists : Bytes → Bool
  serviceExists : Bytes → Bool
  /-- Whether the methods that have succeeded, in order, for this user and
  service complete the authentication (RFC 4252 §5.1: SUCCESS "is not sent
  after each step in a multi-method authentication sequence, but only when
  the authentication is complete"). `enough user service []` means, in
  RFC 4252 §5.2, "no authentication is needed for the user". -/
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

/- RFC text (verbatim):
RFC 4252 5.1:
     The value of 'partial success' MUST be TRUE if the authentication
     request to which this is a response was successful.  It MUST be FALSE
     if the request was not successfully processed.

RFC 4252 4:
     Authentication methods are identified by their name, as defined in
     [SSH-ARCH].  The "none" method is reserved, and MUST NOT be listed as
     supported.  However, it MAY be sent by the client.  The server MUST
     always reject this request, unless the client is to be granted access
     without any authentication, in which case, the server MUST accept
     this request.  The main purpose of sending this request is to get the
     list of supported methods from the server.
-/
/-- RFC 4252 §5.1 FAILURE: "The value of 'partial success' MUST be TRUE if
the authentication request to which this is a response was successful. It
MUST be FALSE if the request was not successfully processed." RFC 4252
§5.2: "none" "MUST NOT be listed as supported by the server". -/
def isFailure (partialSuccess : Bool) : Msg → Prop
  | .userauthFailure l p => p = partialSuccess ∧ nm "none" ∉ l
  | _ => False

/- RFC text (verbatim):
RFC 4252 5.1:
     The value of 'partial success' MUST be TRUE if the authentication
     request to which this is a response was successful.  It MUST be FALSE
     if the request was not successfully processed.
-/
def isPartial : Msg → Bool
  | .userauthFailure _ true => true
  | _ => false

/- RFC text (verbatim):
RFC 4252 5:
     The 'service name' specifies the service to start after
     authentication.  There may be several different authenticated
     services provided.  If the requested service is not available, the
     server MAY disconnect immediately or at any later time.  Sending a
     proper disconnect message is RECOMMENDED.  In any case, if the
     service does not exist, authentication MUST NOT be accepted.

RFC 4252 5:
     If the requested 'user name' does not exist, the server MAY
     disconnect, or MAY send a bogus list of acceptable authentication
     'method name' values, but never accept any.  This makes it possible
     for the server to avoid disclosing information on which accounts
     exist.  In any case, if the 'user name' does not exist, the
     authentication request MUST NOT be accepted.

RFC 4252 5.1:
     If the server rejects the authentication request, it MUST respond
     with the following:

        byte         SSH_MSG_USERAUTH_FAILURE
        name-list    authentications that can continue
        boolean      partial success

RFC 4252 5.1:
     The value of 'partial success' MUST be TRUE if the authentication
     request to which this is a response was successful.  It MUST be FALSE
     if the request was not successfully processed.

RFC 4252 5.2:
     If no authentication is needed for the user, the server MUST return
     SSH_MSG_USERAUTH_SUCCESS.  Otherwise, the server MUST return
     SSH_MSG_USERAUTH_FAILURE and MAY return with it a list of methods
     that may continue in its 'authentications that can continue' value.

RFC 4252 7:
     Any public key algorithm may be offered for use in authentication.
     In particular, the list is not constrained by what was negotiated
     during key exchange.  If the server does not support some algorithm,
     it MUST simply reject the request.

RFC 4252 7:
     The server MUST respond to this message with either
     SSH_MSG_USERAUTH_FAILURE or with the following:

        byte      SSH_MSG_USERAUTH_PK_OK
        string    public key algorithm name from the request
        string    public key blob from the request

RFC 4252 7:
     When the server receives this message, it MUST check whether the
     supplied key is acceptable for authentication, and if so, it MUST
     check whether the signature is correct.

RFC 4252 7:
     If both checks succeed, this method is successful.  Note that the
     server may require additional authentications.  The server MUST
     respond with SSH_MSG_USERAUTH_SUCCESS (if no more authentications are
     needed), or SSH_MSG_USERAUTH_FAILURE (if the request failed, or more
     authentications are needed).

RFC 4252 8:
     The server must reply to each request message with
     SSH_MSG_USERAUTH_SUCCESS, SSH_MSG_USERAUTH_FAILURE, or another
     SSH_MSG_USERAUTH_PASSWD_CHANGEREQ.  The meaning of these is as
     follows:

        SSH_MSG_USERAUTH_SUCCESS - The password has been changed, and
        authentication has been successfully completed.

        SSH_MSG_USERAUTH_FAILURE with partial success - The password has
        been changed, but more authentications are needed.

        SSH_MSG_USERAUTH_FAILURE without partial success - The password
        has not been changed.  Either password changing was not supported,
        or the old password was bad.  Note that if the server has already
        sent SSH_MSG_USERAUTH_PASSWD_CHANGEREQ, we know that it supports
        changing the password.

        SSH_MSG_USERAUTH_CHANGEREQ - The password was not changed because
        the new password was not acceptable (e.g., too easy to guess).

RFC 4252 8:
     Normally, the server responds to this message with success or
     failure.  However, if the password has expired, the server SHOULD
     indicate this by responding with SSH_MSG_USERAUTH_PASSWD_CHANGEREQ.
     In any case, the server MUST NOT allow an expired password to be used
     for authentication.

RFC 4252 9:
     The server MUST verify that the host key actually belongs to the
     client host named in the message, that the given user on that host is
     allowed to log in, and that the 'signature' value is a valid
     signature on the appropriate value by the given host key.  The server
     MAY ignore the client 'user name', if it wants to authenticate only
     the client host.

RFC 4252 5:
     While there is usually little point for clients to send requests that
     the server does not list as acceptable, sending such requests is not
     an error, and the server SHOULD simply reject requests that it does
     not recognize.
-/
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

/- RFC text (verbatim):
RFC 4252 5.1:
     A request that requires further messages to be exchanged will be
     aborted by a subsequent request.  A client MUST NOT send a subsequent
     request if it has not received a response from the server for a
     previous request.  A SSH_MSG_USERAUTH_FAILURE message MUST NOT be
     sent for an aborted method.

RFC 4252 5.1:
     SSH_MSG_USERAUTH_SUCCESS MUST be sent only once.  When
     SSH_MSG_USERAUTH_SUCCESS has been sent, any further authentication
     requests received after that SHOULD be silently ignored.
-/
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

/- States no RFC rule: accessor. -/
def AuthOutcome.replyAt : AuthOutcome → Option (Nat × Msg)
  | .reply p m => some (p, m)
  | _ => none

/- RFC text (verbatim):
RFC 4252 5:
     The 'user name' and 'service name' are repeated in every new
     authentication attempt, and MAY change.  The server implementation
     MUST carefully check them in every message, and MUST flush any
     accumulated authentication states if they change.  If it is unable to
     flush an authentication state, it MUST disconnect if the 'user name'
     or 'service name' changes.
-/
/-- The server's authentication state: the user and service of the previous
request, the methods that have succeeded since the state was last flushed,
and whether SUCCESS has been sent. -/
structure AuthState where
  prev : Option (Bytes × Bytes)
  acc : List Bytes
  done : Bool

/- States no RFC rule: the initial authentication state. -/
def AuthState.start : AuthState := ⟨none, [], false⟩

/- RFC text (verbatim):
RFC 4252 5:
     The 'user name' and 'service name' are repeated in every new
     authentication attempt, and MAY change.  The server implementation
     MUST carefully check them in every message, and MUST flush any
     accumulated authentication states if they change.  If it is unable to
     flush an authentication state, it MUST disconnect if the 'user name'
     or 'service name' changes.

RFC 4252 5.1:
     SSH_MSG_USERAUTH_SUCCESS MUST be sent only once.  When
     SSH_MSG_USERAUTH_SUCCESS has been sent, any further authentication
     requests received after that SHOULD be silently ignored.

RFC 4252 5.1:
     The value of 'partial success' MUST be TRUE if the authentication
     request to which this is a response was successful.  It MUST be FALSE
     if the request was not successfully processed.
-/
/-- One request in the server's authentication sequence (RFC 4252 §5, §5.1):
* "The 'user name' and 'service name' are repeated in every new
  authentication attempt, and MAY change. The server implementation ... MUST
  flush any accumulated authentication states if they change. If it is unable
  to flush an authentication state, it MUST disconnect if the 'user name' or
  'service name' changes";
* a DISCONNECT is allowed at any request (RFC 4253 §11: "Either party may
  send any of the following messages at any time". RFC 4252 §5: "If the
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

/- RFC text (verbatim):
RFC 4252 5.1:
     The client MAY send several authentication requests without waiting
     for responses from previous requests.  The server MUST process each
     request completely and acknowledge any failed requests with a
     SSH_MSG_USERAUTH_FAILURE message before processing the next request.
-/
def AuthStepsOk (Pr : Prims) (P : AuthPolicy) (sid : Bytes) :
    AuthState → List (Bytes × Bytes × AuthMethod) → List AuthOutcome → Prop
  | _, _, [] => True
  | _, [], _ :: _ => False
  | st, (u, s, m) :: rs, o :: os =>
    ∃ st', ServerAuthStep Pr P sid st u s m o st' ∧ AuthStepsOk Pr P sid st' rs os

/- States no RFC rule: trace accessor. -/
/-- The USERAUTH_REQUESTs in a server's trace, with their positions: those it
processed or ignored. A request it refused as an error (`HandlingOk`) has no
authentication outcome. -/
def authRequestsRecv (t : Trace) : List (Nat × Bytes × Bytes × AuthMethod) :=
  (indexed t).filterMap (fun (i, e) => match e with
    | .recv _ (.userauthRequest _ _ _) (.refused _) => none
    | .recv _ (.userauthRequest u s m) _ => some (i, u, s, m)
    | _ => none)

/- States no RFC rule: message test. -/
def isAuthFinal : Msg → Bool
  | .userauthFailure .. | .userauthSuccess | .userauthPkOk .. | .userauthPasswdChangereq .. => true
  | _ => false

/- States no RFC rule: trace accessor. -/
/-- The final authentication replies a server sent, with their positions. -/
def authFinalsSent (t : Trace) : List (Nat × Msg) :=
  (indexed t).filterMap (fun (i, e) => match e with
    | .send m => if isAuthFinal m then some (i, m) else none
    | _ => none)

/- States no RFC rule: trace accessor. -/
/-- A method-specific message (60-79, RFC 4252 §6) sent at position j. -/
def isMethodSpecificSendAt (t : Trace) (j : Nat) : Bool :=
  match t[j]? with
  | some (.send m) => 60 ≤ msgNum m && msgNum m ≤ 79
  | _ => false

/- RFC text (verbatim):
RFC 4252 5.1:
     The client MAY send several authentication requests without waiting
     for responses from previous requests.  The server MUST process each
     request completely and acknowledge any failed requests with a
     SSH_MSG_USERAUTH_FAILURE message before processing the next request.

RFC 4252 5.1:
     A request that requires further messages to be exchanged will be
     aborted by a subsequent request.  A client MUST NOT send a subsequent
     request if it has not received a response from the server for a
     previous request.  A SSH_MSG_USERAUTH_FAILURE message MUST NOT be
     sent for an aborted method.

RFC 4252 5:
     An authentication request MAY result in a further exchange of
     messages.  All such messages depend on the authentication 'method
     name' used, and the client MAY at any time continue with a new
     SSH_MSG_USERAUTH_REQUEST message, in which case the server MUST
     abandon the previous authentication attempt and continue with the new
     one.
-/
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

/- RFC text (verbatim):
RFC 4252 5.1:
     The client MAY send several authentication requests without waiting
     for responses from previous requests.  The server MUST process each
     request completely and acknowledge any failed requests with a
     SSH_MSG_USERAUTH_FAILURE message before processing the next request.
-/
def ServerAuthTraceOk (Pr : Prims) (P : AuthPolicy) (sid : Bytes) (t : Trace) : Prop :=
  ∃ outs, ServerAuthTraceWith Pr P sid t outs

/- States no RFC rule: message test. -/
/-- A server authentication message (51, 52, or method-specific 60-79). -/
def isAuthResponse (m : Msg) : Bool :=
  msgNum m = 51 || msgNum m = 52 || (60 ≤ msgNum m && msgNum m ≤ 79)

/- States no RFC rule: trace accessor. -/
def authRequestSendPositions (t : Trace) : List Nat :=
  (indexed t).filterMap (fun (i, e) => match e with
    | .send (.userauthRequest ..) => some i
    | _ => none)

/- RFC text (verbatim):
RFC 4252 5.1:
     The client MAY send several authentication requests without waiting
     for responses from previous requests.  The server MUST process each
     request completely and acknowledge any failed requests with a
     SSH_MSG_USERAUTH_FAILURE message before processing the next request.
-/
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
-/
/-- RFC 4252 §7: "The value of 'signature' is a signature by the corresponding
private key over the following data" (`publickeySignedData`, with this
connection's session identifier `sid`); RFC 4252 §9: "The value of 'signature' is a
signature with the private host key of the following data"
(`hostbasedSignedData`). Every signed request a client sends carries a
signature that verifies, under the key it names, over exactly that data,
whichever group equation of RFC 8032 the verifier checks (`AuthSigSendOk`). -/
def ClientAuthSigOk (Pr : Prims) (sid : Bytes) (t : Trace) : Prop :=
  ∀ m ∈ sentMsgs t, match m with
    | .userauthRequest u s (.publickeySigned alg key sig) =>
      AuthSigSendOk Pr alg key sig (publickeySignedData sid u s alg key) ∧
      SignatureSendValid alg key sig
    | .userauthRequest u s (.hostbased alg key host cuser sig) =>
      AuthSigSendOk Pr alg key sig (hostbasedSignedData sid u s alg key host cuser) ∧
      SignatureSendValid alg key sig
    | _ => True

/- RFC text (verbatim):
RFC 4252 5.1:
     Any non-authentication messages sent by the client after the request
     that resulted in SSH_MSG_USERAUTH_SUCCESS being sent MUST be passed
     to the service being run on top of this protocol.  Such messages can
     be identified by their message numbers (see Section 6).
-/
/-- The position of the request that resulted in SUCCESS: the last request
the server processed before it sent SUCCESS (it processes each request
completely before the next). -/
def successRequestPos (t : Trace) : Option Nat :=
  match (authFinalsSent t).find? (fun (_, m) => m == .userauthSuccess) with
  | some (p, _) => ((authRequestsRecv t).filter (fun r => r.1 < p)).getLast?.map (·.1)
  | none => none

/- RFC text (verbatim):
RFC 4252 5.1:
     Any non-authentication messages sent by the client after the request
     that resulted in SSH_MSG_USERAUTH_SUCCESS being sent MUST be passed
     to the service being run on top of this protocol.  Such messages can
     be identified by their message numbers (see Section 6).
-/
/-- Position `i` is before the request that resulted in SUCCESS was
processed (or no SUCCESS has been sent). -/
def beforeSuccessAt (t : Trace) (i : Nat) : Prop :=
  Msg.serviceAccept serviceConnection ∉ sentMsgs (t.take i) ∧
  match successRequestPos t with
  | some q => ¬ q < i
  | none => True

/- RFC text (verbatim):
RFC 4252 6:
     Message numbers of 80 and higher are reserved for protocols running
     after this authentication protocol, so receiving one of them before
     authentication is complete is an error, to which the server MUST
     respond by disconnecting, preferably with a proper disconnect message
     sent to ease troubleshooting.

RFC 4252 5.1:
     Any non-authentication messages sent by the client after the request
     that resulted in SSH_MSG_USERAUTH_SUCCESS being sent MUST be passed
     to the service being run on top of this protocol.  Such messages can
     be identified by their message numbers (see Section 6).
-/
/-- RFC 4252 §6: "Message numbers of 80 and higher are reserved for protocols
running after this authentication protocol, so receiving one of them before
authentication is complete is an error, to which the server MUST respond by
disconnecting". RFC 4252 §5.1: "Any non-authentication messages sent by the client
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

/- RFC text (verbatim):
RFC 4252 5.4:
     The SSH server may send an SSH_MSG_USERAUTH_BANNER message at any
     time after this authentication protocol starts and before
     authentication is successful.  This message contains text to be
     displayed to the client user before authentication is attempted.  The
     format is as follows:

        byte      SSH_MSG_USERAUTH_BANNER
        string    message in ISO-10646 UTF-8 encoding [RFC3629]
        string    language tag [RFC3066]
-/
/-- RFC 4252 §5.4: "The SSH server may send an SSH_MSG_USERAUTH_BANNER message
at any time after this authentication protocol starts and before
authentication is successful." The protocol starts when the server accepts
the "ssh-userauth" service (RFC 4253 §10). -/
def BannerTraceOk (t : Trace) : Prop :=
  ∀ (j : Nat) ms l, t[j]? = some (Ev.send (.userauthBanner ms l)) →
    (∃ i : Nat, i < j ∧ t[i]? = some (Ev.send (.serviceAccept serviceUserauth))) ∧
    ∀ i : Nat, t[i]? = some (Ev.send .userauthSuccess) → j < i

/-! ## RFC 4253 §10 service requests over the server's trace -/

/- States no RFC rule: message list accessor. -/
def serviceRequestsOf (ms : List Msg) : List Bytes :=
  ms.filterMap (fun m => match m with | .serviceRequest n => some n | _ => none)

/- States no RFC rule: message list accessor. -/
def serviceAcceptsOf (ms : List Msg) : List Bytes :=
  ms.filterMap (fun m => match m with | .serviceAccept n => some n | _ => none)

/- States no RFC rule: trace accessor. -/
/-- The SERVICE_REQUESTs the server processed, with their positions. -/
def serviceRequestsRecv (t : Trace) : List (Nat × Bytes) :=
  (indexed t).filterMap (fun (i, e) => match e with
    | .recv _ (.serviceRequest n) .processed => some (i, n)
    | _ => none)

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
/-- RFC 4253 §10: "If the server rejects the service request, it SHOULD send
an appropriate SSH_MSG_DISCONNECT message and MUST disconnect. ... If the
server supports the service (and permits the client to use it), it MUST
respond with" SERVICE_ACCEPT carrying the same service name. `supported` is
"supports the service (and permits the client to use it)", given the names
of the requests processed earlier on the connection: the RFC leaves the
permission to the server, which may for example permit one service request
per connection. The k-th
SERVICE_ACCEPT the server sends answers the k-th request it processed, comes
after it, and names that same, supported service; after a request it
rejects, the server sends nothing but DISCONNECT. That the reply (or the
disconnect) is sent at all is an obligation (`serviceObligation`). -/
def ServiceTraceOk (supported : List Bytes → Bytes → Bool) (t : Trace) : Prop :=
  let earlier := fun (k : Nat) => ((serviceRequestsRecv t).take k).map Prod.snd
  (∀ (j : Nat) «name», t[j]? = some (Ev.send (.serviceAccept «name»)) →
    ∃ i, (serviceRequestsRecv t)[(serviceAcceptsOf (sentMsgs (t.take j))).length]? = some (i, «name») ∧
      i < j ∧ supported (earlier (serviceAcceptsOf (sentMsgs (t.take j))).length) «name» = true) ∧
  (∀ k i «name», (serviceRequestsRecv t)[k]? = some (i, «name») →
    supported (earlier k) «name» = false →
    ∀ (j : Nat) m, i < j → t[j]? = some (Ev.send m) → isDisconnectMsg m = true)

/- RFC text (verbatim):
RFC 4253 10:
     After the key exchange, the client requests a service.  The service
     is identified by a name.  The format of names and procedures for
     defining new names are defined in [SSH-ARCH] and [SSH-NUMBERS].

RFC 4252 5.3:
     Authentication is complete when the server has responded with
     SSH_MSG_USERAUTH_SUCCESS.  All authentication related messages
     received after sending this message SHOULD be silently ignored.

RFC 4252 5.1:
     Any non-authentication messages sent by the client after the request
     that resulted in SSH_MSG_USERAUTH_SUCCESS being sent MUST be passed
     to the service being run on top of this protocol.  Such messages can
     be identified by their message numbers (see Section 6).
-/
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

/- RFC text (verbatim):
RFC 4254 4:
     The recipient will respond to this message with
     SSH_MSG_REQUEST_SUCCESS or SSH_MSG_REQUEST_FAILURE if 'want reply' is
     TRUE.
-/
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

/- RFC text (verbatim):
RFC 4254 4:
     The recipient will respond to this message with
     SSH_MSG_REQUEST_SUCCESS or SSH_MSG_REQUEST_FAILURE if 'want reply' is
     TRUE.
-/
def globalReplies (sent : List Msg) : List Msg :=
  sent.filter (fun m => match m with | .requestSuccess _ | .requestFailure => true | _ => false)

/- RFC text (verbatim):
RFC 4254 7.1:
     If a client passes 0 as port number to bind and has 'want reply' as
     TRUE, then the server allocates the next available unprivileged port
     number and replies with the following message; otherwise, there is no
     response-specific data.
-/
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

/- RFC text (verbatim):
RFC 4254 4:
     In general, the reply messages do not include request type
     identifiers.  To make it possible for the originator of a request to
     identify to which request each reply refers, it is REQUIRED that
     replies to SSH_MSG_GLOBAL_REQUESTS MUST be sent in the same order as
     the corresponding request messages.  For channel requests, replies
     that relate to the same channel MUST also be replied to in the right
     order.  However, channel requests for distinct channels MAY be
     replied to out-of-order.

RFC 4254 4:
     If the recipient does not recognize or support the request, it simply
     responds with SSH_MSG_REQUEST_FAILURE.
-/
def GlobalRepliesOk (supported : GlobalReq → Bool) (received sent : List Msg) : Prop :=
  (globalReplies sent).length ≤ (wantReplyGlobals received).length ∧
  ∀ (i : Nat) r m, (wantReplyGlobals received)[i]? = some r → (globalReplies sent)[i]? = some m →
    GlobalReplyContentOk supported r m

/- RFC text (verbatim):
RFC 4254 4:
     In general, the reply messages do not include request type
     identifiers.  To make it possible for the originator of a request to
     identify to which request each reply refers, it is REQUIRED that
     replies to SSH_MSG_GLOBAL_REQUESTS MUST be sent in the same order as
     the corresponding request messages.  For channel requests, replies
     that relate to the same channel MUST also be replied to in the right
     order.  However, channel requests for distinct channels MAY be
     replied to out-of-order.
-/
/-- Over a party's trace: at every point the replies sent so far follow
`GlobalRepliesOk` for the requests processed so far, so a reply never
precedes its request. That each is sent is `globalObligation`. -/
def GlobalRepliesTraceOk (supported : GlobalReq → Bool) (t : Trace) : Prop :=
  ∀ n, n ≤ t.length → GlobalRepliesOk supported (processedMsgs (t.take n)) (sentMsgs (t.take n))

/- States no RFC rule: message test. -/
def isOpenReply : Msg → Bool
  | .channelOpenConfirmation .. => true
  | .channelOpenFailure .. => true
  | _ => false

/- States no RFC rule: message test. -/
def isDataMsg : Msg → Bool
  | .channelData .. => true
  | .channelExtendedData .. => true
  | _ => false

/- RFC text (verbatim):
RFC 4254 5.2:
     Data sent with these messages consumes the same window as ordinary
     data.
-/
/-- Bytes of channel data a message carries (§5.2: extended data "consumes
the same window as ordinary data"). -/
def dataLen : Msg → Nat
  | .channelData _ d => d.length
  | .channelExtendedData _ _ d => d.length
  | _ => 0

/- RFC text (verbatim):
RFC 4254 6.3.2:
     Implementations MUST reject any X11 channel open requests if they
     have not requested X11 forwarding.

RFC 4254 7.2:
     Implementations MUST reject these messages unless they have
     previously requested a remote TCP/IP port forwarding with the given
     port number.
-/
/-- What this party's trace says about forwarding it asked for (RFC 4254
§6.3.2, §7.2): whether it sent an x11-req, and the ports of the tcpip-forward
requests it sent (a nonzero port, or for port 0 the port bound in the
server's success reply, §7.1). -/
structure ForwardState where
  x11Requested : Bool
  forwardedPorts : List UInt32

/- RFC text (verbatim):
RFC 4254 7.1:
     If a client passes 0 as port number to bind and has 'want reply' as
     TRUE, then the server allocates the next available unprivileged port
     number and replies with the following message; otherwise, there is no
     response-specific data.
-/
def boundPorts (t : Trace) : List UInt32 :=
  ((wantReplyGlobals (sentMsgs t)).zip (globalReplies (processedMsgs t))).filterMap (fun (r, m) =>
    match r, m with
    | .tcpipForward _ 0, .requestSuccess d => if d.length = 4 then some (UInt32.ofNat (beVal d)) else none
    | _, _ => none)

/- RFC text (verbatim):
RFC 4254 6.3.2:
     Implementations MUST reject any X11 channel open requests if they
     have not requested X11 forwarding.

RFC 4254 7.2:
     Implementations MUST reject these messages unless they have
     previously requested a remote TCP/IP port forwarding with the given
     port number.
-/
def forwardStateOf (t : Trace) : ForwardState where
  x11Requested := (sentMsgs t).any (fun m => match m with
    | .channelRequest _ _ (.x11Req ..) => true
    | _ => false)
  forwardedPorts := (sentMsgs t).filterMap (fun m => match m with
      | .globalRequest _ (.tcpipForward _ p) => if p = 0 then none else some p
      | _ => none) ++ boundPorts t

/- RFC text (verbatim):
RFC 4254 5.1:
     The remote side then decides whether it can open the channel, and
     responds with either SSH_MSG_CHANNEL_OPEN_CONFIRMATION or
     SSH_MSG_CHANNEL_OPEN_FAILURE.

RFC 4254 5.1:
     The 'recipient channel' is the channel number given in the original
     open request, and 'sender channel' is the channel number allocated by
     the other side.

RFC 4254 5.1:
     If the recipient of the SSH_MSG_CHANNEL_OPEN message does not support
     the specified 'channel type', it simply responds with
     SSH_MSG_CHANNEL_OPEN_FAILURE.  The client MAY show the 'description'
     string to the user.  If this is done, the client software should take
     the precautions discussed in [SSH-ARCH].

RFC 4254 5.1:
     Requests for assignments of new SSH_MSG_CHANNEL_OPEN 'reason code'
     values (and associated 'description' text) in the range of 0x00000005
     to 0xFDFFFFFF MUST be done through the IETF CONSENSUS method, as
     described in [RFC2434].  The IANA will not assign Channel Connection
     Failure 'reason code' values in the range of 0xFE000000 to
     0xFFFFFFFF.  Channel Connection Failure 'reason code' values in that
     range are left for PRIVATE USE, as described in [RFC2434].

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

     o  There are no restrictions or suggestions for the range starting
        with 0xFF.  No interoperability is expected for anything used in
        this range.  Essentially, it is for experimentation.

RFC 4254 6.3.2:
     Implementations MUST reject any X11 channel open requests if they
     have not requested X11 forwarding.

RFC 4254 7.2:
     Implementations MUST reject these messages unless they have
     previously requested a remote TCP/IP port forwarding with the given
     port number.
-/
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
    known (chanTypeName t) = true ∧
    (match t with
     | .x11 .. => fs.x11Requested = true
     | .forwardedTcpip _ p _ _ => p ∈ fs.forwardedPorts
     | _ => True)
  | .channelOpenFailure r c _ _ =>
    r = sender ∧
    (0xFE000000 ≤ c ∧ c < 0xFF000000 → (chanTypeName t).contains 64 = true) ∧
    (known (chanTypeName t) = false → c = SSH_OPEN_UNKNOWN_CHANNEL_TYPE)
  | _ => False

/- RFC text (verbatim):
RFC 4254 5.1:
     The remote side then decides whether it can open the channel, and
     responds with either SSH_MSG_CHANNEL_OPEN_CONFIRMATION or
     SSH_MSG_CHANNEL_OPEN_FAILURE.
-/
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

/- RFC text (verbatim):
RFC 4254 5.1:
     When either side wishes to open a new channel, it allocates a local
     number for the channel.  It then sends the following message to the
     other side, and includes the local channel number and initial window
     size in the message.
-/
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

/- RFC text (verbatim):
RFC 4254 5.1:
     When either side wishes to open a new channel, it allocates a local
     number for the channel.  It then sends the following message to the
     other side, and includes the local channel number and initial window
     size in the message.

RFC 4254 5.1:
     The 'recipient channel' is the channel number given in the original
     open request, and 'sender channel' is the channel number allocated by
     the other side.
-/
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
/-- The events of a channel's life: up to and including the point where this
party has both sent and received CHANNEL_CLOSE (§5.3: then "the party may
reuse the channel number"). -/
def untilClosed (c pc : UInt32) : Bool → Bool → List Ev → List Ev
  | _, _, [] => []
  | sent, recvd, e :: r =>
    let sent' := sent || e == Ev.send (.channelClose pc)
    let recvd' := recvd || (match e with | .recv _ (.channelClose x) _ => x == c | _ => false)
    if sent' && recvd' then [e] else e :: untilClosed c pc sent' recvd' r

/- States no RFC rule: the events of a channel's life (see `untilClosed`). -/
def chanLife (t : Trace) (c pc : UInt32) (b : Nat) : List Ev := untilClosed c pc false false (t.drop (b + 1))

/- States no RFC rule: trace position helper. -/
/-- The position just after a channel's life. -/
def lifeEnd (t : Trace) (ci : ChanInfo) : Nat := ci.b + 1 + (chanLife t ci.c ci.pc ci.b).length

/- States no RFC rule: the channel is open for this party at a position (see `untilClosed`). -/
/-- The channel is open for this party at position j. -/
def ChanOpenAt (t : Trace) (ci : ChanInfo) (j : Nat) : Prop :=
  ChannelAt t ci ∧ ci.b < j ∧ j < lifeEnd t ci

/- States no RFC rule: trace helper. -/
/-- The channel's events before position j. -/
def lifeBefore (t : Trace) (ci : ChanInfo) (j : Nat) : List Ev := (t.take j).drop (ci.b + 1)

/- RFC text (verbatim):
RFC 4254 5.2:
     The window size specifies how many bytes the other party can send
     before it must wait for the window to be adjusted.  Both parties use
     the following message to adjust the window.

RFC 4254 5.2:
     After receiving this message, the recipient MAY send the given number
     of bytes more than it was previously allowed to send; the window size
     is incremented.  Implementations MUST correctly handle window sizes
     of up to 2^32 - 1 bytes.  The window MUST NOT be increased above
     2^32 - 1 bytes.
-/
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

/- RFC text (verbatim):
RFC 4254 5.2:
     The window size specifies how many bytes the other party can send
     before it must wait for the window to be adjusted.  Both parties use
     the following message to adjust the window.

RFC 4254 5.2:
     After receiving this message, the recipient MAY send the given number
     of bytes more than it was previously allowed to send; the window size
     is incremented.  Implementations MUST correctly handle window sizes
     of up to 2^32 - 1 bytes.  The window MUST NOT be increased above
     2^32 - 1 bytes.
-/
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

/- RFC text (verbatim):
RFC 4254 5:
     Channels are flow-controlled.  No data may be sent to a channel until
     a message is received to indicate that window space is available.

RFC 4254 5.2:
     The maximum amount of data allowed is determined by the maximum
     packet size for the channel, and the current window size, whichever
     is smaller.  The window size is decremented by the amount of data
     sent.  Both parties MAY ignore all extra data sent after the allowed
     window is empty.

RFC 4254 5.2:
     After receiving this message, the recipient MAY send the given number
     of bytes more than it was previously allowed to send; the window size
     is incremented.  Implementations MUST correctly handle window sizes
     of up to 2^32 - 1 bytes.  The window MUST NOT be increased above
     2^32 - 1 bytes.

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

/- States no RFC rule: trace helper. -/
/-- An open this party sent with sender channel c is still awaiting its
reply at position j. -/
def openPendingSent (t : Trace) (c : UInt32) (j : Nat) : Prop :=
  ∃ i w mp ty, i < j ∧ t[i]? = some (Ev.send (.channelOpen c w mp ty)) ∧
    ∀ k s m h, i < k → k < j → t[k]? = some (Ev.recv s m h) → chanRecipient m = some c →
      isOpenReply m = false

/- States no RFC rule: message accessor. -/
/-- The local channel number a message allocates. -/
def localNumberOf : Msg → Option UInt32
  | .channelOpen c .. => some c
  | .channelOpenConfirmation _ c .. => some c
  | _ => none

/- RFC text (verbatim):
RFC 4254 5.1:
     When either side wishes to open a new channel, it allocates a local
     number for the channel.  It then sends the following message to the
     other side, and includes the local channel number and initial window
     size in the message.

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
/-- RFC 4254 §5.1: "it allocates a local number for the channel"; RFC 4254
§5.3: "The channel is considered closed for a party when it has both sent and received
SSH_MSG_CHANNEL_CLOSE, and the party may then reuse the channel number". A
number is not reused while a channel with it is open for this party, or
while an open with it awaits its reply. -/
def ChanNumberOk (t : Trace) : Prop :=
  ∀ (j : Nat) m c, t[j]? = some (Ev.send m) → localNumberOf m = some c →
    (∀ ci, ChanOpenAt t ci j → ci.c ≠ c) ∧ ¬ openPendingSent t c j

/- RFC text (verbatim):
RFC 4254 5.4:
     If 'want reply' is FALSE, no response will be sent to the request.
     Otherwise, the recipient responds with either
     SSH_MSG_CHANNEL_SUCCESS, SSH_MSG_CHANNEL_FAILURE, or request-specific
     continuation messages.  If the request is not recognized or is not
     supported for the channel, SSH_MSG_CHANNEL_FAILURE is returned.
-/
/-- RFC 4254 §5.4: replies to channel requests on one channel. "If 'want
reply' is FALSE, no response will be sent"; otherwise SUCCESS, FAILURE or a
request-specific continuation; "If the request is not recognized or is not
supported for the channel, SSH_MSG_CHANNEL_FAILURE is returned"; replies on
one channel come in request order. -/
def wantReplyChanReqs (received : List Msg) : List ChanReq :=
  received.filterMap (fun m => match m with
    | .channelRequest _ true q => some q
    | _ => none)

/- States no RFC rule: message list accessor. -/
def chanReplies (sent : List Msg) : List Msg :=
  sent.filter (fun m => match m with | .channelSuccess _ | .channelFailure _ => true | _ => false)

/- RFC text (verbatim):
RFC 4254 5.4:
     If 'want reply' is FALSE, no response will be sent to the request.
     Otherwise, the recipient responds with either
     SSH_MSG_CHANNEL_SUCCESS, SSH_MSG_CHANNEL_FAILURE, or request-specific
     continuation messages.  If the request is not recognized or is not
     supported for the channel, SSH_MSG_CHANNEL_FAILURE is returned.

RFC 4254 4:
     In general, the reply messages do not include request type
     identifiers.  To make it possible for the originator of a request to
     identify to which request each reply refers, it is REQUIRED that
     replies to SSH_MSG_GLOBAL_REQUESTS MUST be sent in the same order as
     the corresponding request messages.  For channel requests, replies
     that relate to the same channel MUST also be replied to in the right
     order.  However, channel requests for distinct channels MAY be
     replied to out-of-order.
-/
def ChanRepliesOk (supported : ChanReq → Bool) (received sent : List Msg) : Prop :=
  (chanReplies sent).length ≤ (wantReplyChanReqs received).length ∧
  ∀ (i : Nat) q m, (wantReplyChanReqs received)[i]? = some q → (chanReplies sent)[i]? = some m →
    (∀ r, m = Msg.channelSuccess r → supported q)

/- States no RFC rule: trace helper. -/
/-- The requests processed on the channel and the SUCCESS / FAILURE replies
sent on it, among some of its events. -/
def chanRequestsIn (es : List Ev) (c : UInt32) : List Msg :=
  (processedMsgs es).filter (fun m => match m with | .channelRequest r _ _ => r == c | _ => false)

/- States no RFC rule: trace helper. -/
def chanRepliesIn (es : List Ev) (pc : UInt32) : List Msg :=
  (sentMsgs es).filter (fun m => match m with
    | .channelSuccess r | .channelFailure r => r == pc
    | _ => false)

/- States no RFC rule: trace helper. -/
def chanCloseIn (es : List Ev) (c pc : UInt32) : Bool :=
  es.any (fun e => match e with
    | .send (.channelClose r) => r == pc
    | .recv _ (.channelClose r) _ => r == c
    | _ => false)

/- RFC text (verbatim):
RFC 4254 4:
     In general, the reply messages do not include request type
     identifiers.  To make it possible for the originator of a request to
     identify to which request each reply refers, it is REQUIRED that
     replies to SSH_MSG_GLOBAL_REQUESTS MUST be sent in the same order as
     the corresponding request messages.  For channel requests, replies
     that relate to the same channel MUST also be replied to in the right
     order.  However, channel requests for distinct channels MAY be
     replied to out-of-order.
-/
/-- Over a party's trace, for every channel: at every point the replies sent
on it so far follow `ChanRepliesOk` for the requests processed on it so far.
That each is sent is `chanRequestObligation`. -/
def ChanRepliesTraceOk (supported : ChanReq → Bool) (t : Trace) : Prop :=
  ∀ ci, ChannelAt t ci → ∀ n, ci.b < n → n ≤ t.length →
    ChanRepliesOk supported (chanRequestsIn (chanLife (t.take n) ci.c ci.pc ci.b) ci.c)
      (chanRepliesIn (chanLife (t.take n) ci.c ci.pc ci.b) ci.pc)

/- RFC text (verbatim):
RFC 4254 6.5:
     Once the session has been set up, a program is started at the remote
     end.  The program can be a shell, an application program, or a
     subsystem with a host-independent name.  Only one of these requests
     can succeed per channel.
-/
/-- RFC 4254 §6.5: the three program-start requests. -/
def isProgramReq : ChanReq → Bool
  | .shell | .exec _ | .subsystem _ => true
  | _ => false

/- RFC text (verbatim):
RFC 4254 6.5:
     Once the session has been set up, a program is started at the remote
     end.  The program can be a shell, an application program, or a
     subsystem with a host-independent name.  Only one of these requests
     can succeed per channel.
-/
def AtMostOneProgram (received sent : List Msg) : Prop :=
  (((wantReplyChanReqs received).zip (chanReplies sent)).filter (fun (q, m) =>
    isProgramReq q && match m with | .channelSuccess _ => true | _ => false)).length ≤ 1

/- RFC text (verbatim):
RFC 4254 6.5:
     Once the session has been set up, a program is started at the remote
     end.  The program can be a shell, an application program, or a
     subsystem with a host-independent name.  Only one of these requests
     can succeed per channel.
-/
/-- RFC 4254 §6.5 projected onto wire acknowledgements. The full rule,
including silent starts, is `ProgramOutcomesOk`. Kept as a wire-level helper. -/
def AtMostOneProgramTraceOk (t : Trace) : Prop :=
  ∀ ci, ChannelAt t ci →
    AtMostOneProgram (chanRequestsIn (chanLife t ci.c ci.pc ci.b) ci.c)
      (chanRepliesIn (chanLife t ci.c ci.pc ci.b) ci.pc)

/- States no RFC rule: the channel type of a channel incarnation. -/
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

/- States no RFC rule: which side opened the session channel. -/
/-- RFC 4254 §6.8: client and server in the session rules mean the session
originator and its peer, independently of their transport roles. -/
def originatedSession (t : Trace) (ci : ChanInfo) : Bool :=
  match t[ci.b]? with
  | some (.recv _ (.channelOpenConfirmation ..) .processed) => true
  | _ => false

/- RFC text (verbatim):
RFC 4254 6.2:
     The 'encoded terminal modes' are described in Section 8.  Zero
     dimension parameters MUST be ignored.  The character/row dimensions
     override the pixel dimensions (when nonzero).  Pixel dimensions refer
     to the drawable area of the window.
-/
/-- RFC 4254 §6.2, §6.7: an effective terminal dimension records its unit,
so a character dimension cannot accidentally be interpreted as pixels. -/
inductive TerminalDimension where
  | characters (value : UInt32)
  | pixels (value : UInt32)
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 4254 6.2:
     The 'encoded terminal modes' are described in Section 8.  Zero
     dimension parameters MUST be ignored.  The character/row dimensions
     override the pixel dimensions (when nonzero).  Pixel dimensions refer
     to the drawable area of the window.
-/
/-- RFC 4254 §6.2: zero dimensions do not change the previous value;
nonzero character dimensions take precedence over pixel dimensions. -/
def terminalDimension (old : Option TerminalDimension) (cells pixels : UInt32) : Option TerminalDimension :=
  if cells != 0 then some (.characters cells)
  else if pixels != 0 then some (.pixels pixels)
  else old

/- RFC text (verbatim):
RFC 4254 6.2:
     The 'encoded terminal modes' are described in Section 8.  Zero
     dimension parameters MUST be ignored.  The character/row dimensions
     override the pixel dimensions (when nonzero).  Pixel dimensions refer
     to the drawable area of the window.
-/
/-- RFC 4254 §6.2, §6.7: terminal width and height, initially unspecified. -/
abbrev TerminalSize := Option TerminalDimension × Option TerminalDimension

/- RFC text (verbatim):
RFC 4254 6.2:
     The 'encoded terminal modes' are described in Section 8.  Zero
     dimension parameters MUST be ignored.  The character/row dimensions
     override the pixel dimensions (when nonzero).  Pixel dimensions refer
     to the drawable area of the window.

RFC 4254 6.7:
     When the window (terminal) size changes on the client side, it MAY
     send a message to the other side to inform it of the new dimensions.
-/
/-- RFC 4254 §6.2, §6.7: the informational size after accepting a size request. -/
def terminalSizeAfter (old : TerminalSize) : ChanReq → TerminalSize
  | .ptyReq _ c r w h _ | .windowChange c r w h =>
    (terminalDimension old.1 c w, terminalDimension old.2 r h)
  | _ => old

/- States no RFC rule: a checked example. -/
/-- RFC 4254 §6.2: zero is ignored and character dimensions override pixels. -/
example : terminalDimension (some (.pixels 640)) 0 0 = some (.pixels 640) ∧
    terminalDimension (some (.pixels 640)) 80 1024 = some (.characters 80) := by decide

/- RFC text (verbatim):
RFC 4254 5.4:
     If 'want reply' is FALSE, no response will be sent to the request.
     Otherwise, the recipient responds with either
     SSH_MSG_CHANNEL_SUCCESS, SSH_MSG_CHANNEL_FAILURE, or request-specific
     continuation messages.  If the request is not recognized or is not
     supported for the channel, SSH_MSG_CHANNEL_FAILURE is returned.

RFC 4254 6.5:
     This message will request that the server start the execution of the
     given command.  The 'command' string may contain a path.  Normal
     precautions MUST be taken to prevent the execution of unauthorized
     commands.
-/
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

/- RFC text (verbatim):
RFC 4254 6.5:
     Once the session has been set up, a program is started at the remote
     end.  The program can be a shell, an application program, or a
     subsystem with a host-independent name.  Only one of these requests
     can succeed per channel.
-/
/-- RFC 4254 §6.5: at most one actual shell, exec or subsystem start,
whether or not the originator requested acknowledgement. -/
def ProgramOutcomesOk (t : Trace) (outcomes : List (Nat × Bool)) : Prop :=
  ∀ ci, ChannelAt t ci →
    (outcomes.filter (fun (i, ok) => ok && ci.b < i && i < lifeEnd t ci &&
      match t[i]? with
      | some (.recv _ (.channelRequest c _ q) .processed) => c == ci.c && isProgramReq q
      | _ => false)).length ≤ 1

/- RFC text (verbatim):
RFC 4254 6.2:
     The 'encoded terminal modes' are described in Section 8.  Zero
     dimension parameters MUST be ignored.  The character/row dimensions
     override the pixel dimensions (when nonzero).  Pixel dimensions refer
     to the drawable area of the window.

RFC 4254 6.7:
     When the window (terminal) size changes on the client side, it MAY
     send a message to the other side to inform it of the new dimensions.
-/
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

/- RFC text (verbatim):
RFC 4254 6.9:
     A signal can be delivered to the remote process/service using the
     following message.  Some systems may not implement signals, in which
     case they SHOULD ignore this message.

RFC 4254 6.2:
     The client SHOULD ignore pty requests.

RFC 4254 5.4:
     If 'want reply' is FALSE, no response will be sent to the request.
     Otherwise, the recipient responds with either
     SSH_MSG_CHANNEL_SUCCESS, SSH_MSG_CHANNEL_FAILURE, or request-specific
     continuation messages.  If the request is not recognized or is not
     supported for the channel, SSH_MSG_CHANNEL_FAILURE is returned.
-/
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

/- RFC text (verbatim):
RFC 4254 7.1:
     The 'address to bind' and 'port number to bind' specify the IP
     address (or domain name) and port on which connections for forwarding
     are to be accepted.  Some strings used for 'address to bind' have
     special-case semantics.

RFC 4254 7.1:
     o  "" means that connections are to be accepted on all protocol
        families supported by the SSH implementation.

RFC 4254 7.1:
     o  "0.0.0.0" means to listen on all IPv4 addresses.

RFC 4254 7.1:
     o  "::" means to listen on all IPv6 addresses.

RFC 4254 7.1:
     o  "localhost" means to listen on all protocol families supported by
        the SSH implementation on loopback addresses only ([RFC3330] and
        [RFC3513]).

RFC 4254 7.1:
     o  "127.0.0.1" and "::1" indicate listening on the loopback
        interfaces for IPv4 and IPv6, respectively.
-/
/-- RFC 4254 §7.1: bind addresses carry these distinct listener scopes.
An ordinary address or domain name is resolved by the host network layer. -/
inductive BindScope where
  | allFamilies | allIpv4 | allIpv6 | loopbackFamilies | loopbackIpv4 | loopbackIpv6
  | host (address : Bytes)
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 4254 7.1:
     The 'address to bind' and 'port number to bind' specify the IP
     address (or domain name) and port on which connections for forwarding
     are to be accepted.  Some strings used for 'address to bind' have
     special-case semantics.

RFC 4254 7.1:
     o  "" means that connections are to be accepted on all protocol
        families supported by the SSH implementation.

RFC 4254 7.1:
     o  "0.0.0.0" means to listen on all IPv4 addresses.

RFC 4254 7.1:
     o  "::" means to listen on all IPv6 addresses.

RFC 4254 7.1:
     o  "localhost" means to listen on all protocol families supported by
        the SSH implementation on loopback addresses only ([RFC3330] and
        [RFC3513]).

RFC 4254 7.1:
     o  "127.0.0.1" and "::1" indicate listening on the loopback
        interfaces for IPv4 and IPv6, respectively.
-/
/-- RFC 4254 §7.1: the special bind address strings and their meanings. -/
def bindScope (address : Bytes) : BindScope :=
  if address = [] then .allFamilies
  else if address = nm "0.0.0.0" then .allIpv4
  else if address = nm "::" then .allIpv6
  else if address = nm "localhost" then .loopbackFamilies
  else if address = nm "127.0.0.1" then .loopbackIpv4
  else if address = nm "::1" then .loopbackIpv6
  else .host address

/- RFC text (verbatim):
RFC 4254 7.1:
     If a client passes 0 as port number to bind and has 'want reply' as
     TRUE, then the server allocates the next available unprivileged port
     number and replies with the following message; otherwise, there is no
     response-specific data.
-/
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

/- RFC text (verbatim):
RFC 4254 4:
     The recipient will respond to this message with
     SSH_MSG_REQUEST_SUCCESS or SSH_MSG_REQUEST_FAILURE if 'want reply' is
     TRUE.

RFC 4254 7.1:
     If a client passes 0 as port number to bind and has 'want reply' as
     TRUE, then the server allocates the next available unprivileged port
     number and replies with the following message; otherwise, there is no
     response-specific data.
-/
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

/- States no RFC rule: address spelling helper. -/
/-- RFC 4254 §7.2: the numeric IPv4 value for comparing address spellings. -/
def ipv4Value (a : Bytes) : List Nat :=
  (splitOnByte 46 a).map (fun part => part.foldl (fun n b => 10 * n + (b.toNat - 48)) 0)

/- States no RFC rule: address spelling helper (RFC 4291 2.2 text representation). -/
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

/- States no RFC rule: address comparison helper. -/
/-- RFC 4254 §7.1: semantic equality of numeric IP address spellings. -/
def sameAddress (a b : Bytes) : Bool :=
  (numericIpv4 a && numericIpv4 b && ipv4Value a == ipv4Value b) ||
  (numericIpv6 a && numericIpv6 b && ipv6Value a == ipv6Value b)

/- States no RFC rule: address comparison helper. -/
/-- RFC 4254 §7.1 and RFC 1034 §3.1: bind targets compare numeric addresses
by value and DNS names without
case or the optional final root dot. Distinct DNS aliases need not identify
the same listener, even if they currently resolve to the same address. -/
def sameBindAddress (a b : Bytes) : Bool :=
  let dnsName := fun («name» : Bytes) =>
    (if «name».getLast? = some 46 then «name».dropLast else «name»).map
      (fun c => if 65 ≤ c && c ≤ 90 then c + 32 else c)
  a == b || sameAddress a b ||
    (validHostFqdn a && validHostFqdn b && dnsName a == dnsName b)

/- RFC text (verbatim):
RFC 4254 7.1:
     A port forwarding can be canceled with the following message.  Note
     that channel open requests may be received until a reply to this
     message is received.
-/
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

/- States no RFC rule: a checked example. -/
/-- RFC 4291 §2.2 equivalent IPv6 spellings used by RFC 4254 §7.1. -/
example : sameAddress (nm "::1") (nm "0:0:0:0:0:0:0:1") = true ∧
    sameAddress (nm "::ffff:192.0.2.1") (nm "0:0:0:0:0:ffff:c000:201") = true := by decide

/- RFC text (verbatim):
RFC 4254 7.1:
     The 'address to bind' and 'port number to bind' specify the IP
     address (or domain name) and port on which connections for forwarding
     are to be accepted.  Some strings used for 'address to bind' have
     special-case semantics.

RFC 4254 7.1:
     o  "" means that connections are to be accepted on all protocol
        families supported by the SSH implementation.

RFC 4254 7.1:
     o  "0.0.0.0" means to listen on all IPv4 addresses.

RFC 4254 7.1:
     o  "::" means to listen on all IPv6 addresses.

RFC 4254 7.1:
     o  "localhost" means to listen on all protocol families supported by
        the SSH implementation on loopback addresses only ([RFC3330] and
        [RFC3513]).

RFC 4254 7.1:
     o  "127.0.0.1" and "::1" indicate listening on the loopback
        interfaces for IPv4 and IPv6, respectively.
-/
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
  | .host «name» =>
    if numericIpv4 «name» || numericIpv6 «name» then sameAddress address «name»
    else (resolve «name»).any (sameAddress address)

/- RFC text (verbatim):
RFC 4254 7.2:
     When a connection comes to a port for which remote forwarding has
     been requested, a channel is opened to forward the port to the other
     side.
-/
/-- RFC 4254 §7.2: outgoing forwarded channels originate from an active
remote forwarding at the connected address and port. Session closure does
not enter this condition. -/
def ForwardSendOk (resolve : Bytes → List Bytes) (t : Trace) (outcomes : List GlobalOutcome) : Prop :=
  ∀ j c w mp a p oa op, t[j]? = some (Ev.send (.channelOpen c w mp (.forwardedTcpip a p oa op))) →
    ∃ scope, ActiveForward t outcomes j p scope ∧ scope.accepts resolve a = true

/- RFC text (verbatim):
RFC 4254 6.3.2:
     X11 channels are opened with a channel open request.  The resulting
     channels are independent of the session, and closing the session
     channel does not close the forwarded X11 channels.

RFC 4254 6.3.1:
     It is RECOMMENDED that the 'x11 authentication cookie' that is sent
     be a fake, random cookie, and that the cookie be checked and replaced
     by the real cookie when a connection request is received.

RFC 4254 6.3.1:
     If 'single connection' is TRUE, only a single connection should be
     forwarded.  No more connections will be forwarded after the first, or
     after the session channel has been closed.
-/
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

/- RFC text (verbatim):
RFC 4253 6:
     The minimum size of a packet is 16 (or the cipher block size,
     whichever is larger) bytes (plus 'mac').  Implementations SHOULD
     decrypt the length after receiving the first 8 (or cipher block size,
     whichever is larger) bytes of a packet.

RFC 4253 6:
        random padding
           Arbitrary-length padding, such that the total length of
           (packet_length || padding_length || payload || random padding)
           is a multiple of the cipher block size or 8, whichever is
           larger.  There MUST be at least four bytes of padding.  The
           padding SHOULD consist of random bytes.  The maximum amount of
           padding is 255 bytes.
-/
/-- The smallest transport packet (RFC 4253 §6) for a payload of
`payloadLen` bytes under framing `f`: at least four bytes of padding, total
a multiple of the alignment and at least 16 or the block size, plus the MAC. -/
def minPacketTotal (f : Framing) (payloadLen : Nat) : Nat :=
  let base := max (5 + payloadLen + 4) (max 16 f.blockSize)
  (base + f.align - 1) / f.align * f.align + f.macLen

/- RFC text (verbatim):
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
-/
/-- RFC 4253 §6.2: a valid compression history starts with a fresh context
and each compressed payload continues the preceding history. -/
def CompressionHistoryOk (P : Prims) (z : CompAlg) (inputs outputs : List Bytes) : Prop :=
  inputs.length = outputs.length ∧ ∀ i input output,
    inputs[i]? = some input → outputs[i]? = some output →
    CompressOk P z (inputs.take i) (outputs.take i) input output

/- RFC text (verbatim):
RFC 4254 5.1:
     The 'channel type' is a name, as described in [SSH-ARCH] and
     [SSH-NUMBERS], with similar extension mechanisms.  The 'sender
     channel' is a local identifier for the channel used by the sender of
     this message.  The 'initial window size' specifies how many bytes of
     channel data can be sent to the sender of this message without
     adjusting the window.  The 'maximum packet size' specifies the
     maximum size of an individual data packet that can be sent to the
     sender.  For example, one might want to use smaller packets for
     interactive connections to get better interactive response on slow
     links.

RFC 4254 5.2:
     Implementations are expected to have some limit on the SSH transport
     layer packet size (any limit for received packets MUST be 32768 bytes
     or larger, as described in [SSH-TRANS]).  The implementation of the
     SSH connection layer
     o  MUST NOT advertise a maximum packet size that would result in
        transport packets larger than its transport layer is willing to
        receive.
-/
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

/- States no RFC rule: message accessor. -/
def advertisedMax : Msg → Option UInt32
  | .channelOpen _ _ mp _ => some mp
  | .channelOpenConfirmation _ _ _ mp _ => some mp
  | _ => none

/-! ## RFC 4253 §7-§9 over a party's trace: key exchanges -/

/- States no RFC rule: message test. -/
def isKexinitMsg : Msg → Bool
  | .kexinit _ => true
  | _ => false

/- States no RFC rule: message test. -/
def isNewkeysMsg : Msg → Bool
  | .newkeys => true
  | _ => false

/- States no RFC rule: message accessor. -/
def kexinitOf : Msg → Option KexInit
  | .kexinit k => some k
  | _ => none

/- States no RFC rule: trace accessor. -/
def sendPositions (t : Trace) (p : Msg → Bool) : List Nat :=
  (indexed t).filterMap (fun (i, e) => match e with
    | .send m => if p m then some i else none
    | _ => none)

/- States no RFC rule: trace accessor. -/
def recvPositions (t : Trace) (p : Msg → Bool) : List Nat :=
  (indexed t).filterMap (fun (i, e) => match e with
    | .recv _ m _ => if p m then some i else none
    | _ => none)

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

RFC 4253 9:
     Key re-exchange is started by sending an SSH_MSG_KEXINIT packet when
     not already doing a key exchange (as described in Section 7.1).  When
     this message is received, a party MUST respond with its own
     SSH_MSG_KEXINIT message, except when the received SSH_MSG_KEXINIT
     already was a reply.  Either party MAY initiate the re-exchange, but
     roles MUST NOT be changed (i.e., the server remains the server, and
     the client remains the client).
-/
/-- Key exchange k (from 0) pairs this party's k-th KEXINIT with the peer's
k-th KEXINIT: each side sends one KEXINIT per exchange (§7.1: "further
SSH_MSG_KEXINIT messages MUST NOT be sent"), and "roles MUST NOT be changed"
(§9), so the client's KEXINIT is always I_C. -/
def ownKexinit (t : Trace) (k : Nat) : Option KexInit := ((sentMsgs t).filterMap kexinitOf)[k]?

/- States no RFC rule: trace accessor. -/
def peerKexinit (t : Trace) (k : Nat) : Option (Nat × KexInit) :=
  ((recvSeqMsgs t).filterMap (fun (s, m) => (kexinitOf m).map (fun ki => (s, ki))))[k]?

/- States no RFC rule: trace accessor. -/
/-- This party's window in exchange k: from its k-th KEXINIT to its k-th
NEWKEYS, or the end of the trace. -/
def ownWindow (t : Trace) (k : Nat) : Option (Nat × Nat) :=
  ((sendPositions t isKexinitMsg)[k]?).map (fun s => (s, ((sendPositions t isNewkeysMsg)[k]?).getD t.length))

/- States no RFC rule: trace accessor. -/
/-- The peer's window in exchange k, in receive order. -/
def peerWindow (t : Trace) (k : Nat) : Option (Nat × Nat) :=
  ((recvPositions t isKexinitMsg)[k]?).map (fun s => (s, ((recvPositions t isNewkeysMsg)[k]?).getD t.length))

/- States no RFC rule: trace accessor. -/
/-- The client's and the server's KEXINIT of exchange k. -/
def kexPairMsgs (side : Side) (t : Trace) (k : Nat) : Option (KexInit × KexInit) := do
  let o ← ownKexinit t k
  let (_, p) ← peerKexinit t k
  pure (if side = .client then (o, p) else (p, o))

/- States no RFC rule: trace accessor. -/
def negAt (side : Side) (t : Trace) (k : Nat) : Option (Except NegotiationFailure Negotiated) :=
  (kexPairMsgs side t k).map (fun (c, s) => negotiate rfcCaps c s)

/- States no RFC rule: trace accessor. -/
/-- The position at which both KEXINITs of exchange k are in the trace. -/
def pairKnownAt (t : Trace) (k : Nat) : Option Nat := do
  let (a, _) ← ownWindow t k
  let (b, _) ← peerWindow t k
  pure (max a b)

/- States no RFC rule: trace accessor. -/
def nextSend (t : Trace) (j : Nat) : Option (Nat × Msg) :=
  (indexed t).findSome? (fun (i, e) => match e with
    | .send m => if j < i then some (i, m) else none
    | _ => none)

/- States no RFC rule: trace accessor. -/
def nextRecv (t : Trace) (j : Nat) : Option (Nat × Msg × Handling) :=
  (indexed t).findSome? (fun (i, e) => match e with
    | .recv _ m h => if j < i then some (i, m, h) else none
    | _ => none)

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
/- States no RFC rule: classifies a key exchange method name. -/
def kexKind (kex : Bytes) : KexMethodCtx :=
  if (dhGroupOf kex).isSome then .dh else if (ecdhCurveOf kex).isSome then .ecdh
  else if (gexHashOf kex).isSome then .gex else .other

/- RFC text (verbatim):
RFC 4253 7.1:
     The first algorithm in each name-list MUST be the preferred (guessed)
     algorithm.  Each name-list MUST contain at least one algorithm name.

RFC 4253 7.1:
        first_kex_packet_follows
           Indicates whether a guessed key exchange packet follows.  If a
           guessed packet will be sent, this MUST be TRUE.  If no guessed
           packet will be sent, this MUST be FALSE.

RFC 4253 8:
     1. C generates a random number x (1 < x < q) and computes
        e = g^x mod p.  C sends e to S.
-/
/-- §7.1 "The first algorithm in each name-list MUST be the preferred
(guessed) algorithm"; a guessed packet is the first message of that
algorithm that this side sends. Under the DH methods that is the client's
KEXDH_INIT with e = g^x mod p (§8 step 1); the server sends nothing first,
so it has no guessed packet. The first messages of other methods are
outside this spec. -/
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
def GuessPacketOk (side : Side) (preferred : Option Bytes) (m : Msg) : Prop :=
  match preferred.bind dhGroupOf, preferred.bind ecdhCurveOf with
  | some G, _ => side = .client ∧ ∃ x e, m = .kexdhInit e ∧ ClientDhOk G x e
  | none, some _ => side = .client ∧ ∃ q, m = .kexEcdhInit q
  | none, none =>
    if (preferred.bind gexHashOf).isSome then
      side = .client ∧ ((∃ n, m = .kexGexRequestOld n) ∨ ∃ a n b, m = .kexGexRequest a n b)
    else isKexMethodSpecific (msgNum m) = true

/- RFC text (verbatim):
RFC 4253 7.1:
        first_kex_packet_follows
           Indicates whether a guessed key exchange packet follows.  If a
           guessed packet will be sent, this MUST be TRUE.  If no guessed
           packet will be sent, this MUST be FALSE.
-/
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

/- RFC text (verbatim):
RFC 4253 7.1:
           After receiving the SSH_MSG_KEXINIT packet from the other side,
           each party will know whether their guess was right.  If the
           other party's guess was wrong, and this field was TRUE, the
           next packet MUST be silently ignored, and both sides MUST then
           act as determined by the negotiated key exchange method.  If
           the guess was right, key exchange MUST continue using the
           guessed packet.
-/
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

/- RFC text (verbatim):
RFC 4253 7.1:
           After receiving the SSH_MSG_KEXINIT packet from the other side,
           each party will know whether their guess was right.  If the
           other party's guess was wrong, and this field was TRUE, the
           next packet MUST be silently ignored, and both sides MUST then
           act as determined by the negotiated key exchange method.  If
           the guess was right, key exchange MUST continue using the
           guessed packet.
-/
/-- Position i holds the packet that follows a wrong guess. -/
def wrongGuessAt (side : Side) (t : Trace) (i : Nat) : Bool :=
  (List.range t.length).any (fun k =>
    match peerWindow t k, peerKexinit t k, kexPairMsgs side t k with
    | some w, some (_, kp), some (c, s) =>
      kp.firstKexFollows && guessWrong rfcCaps c s && ((nextRecv t w.1).map (·.1) == some i)
    | _, _, _ => false)

/- RFC text (verbatim):
RFC 4253 7.1:
           After receiving the SSH_MSG_KEXINIT packet from the other side,
           each party will know whether their guess was right.  If the
           other party's guess was wrong, and this field was TRUE, the
           next packet MUST be silently ignored, and both sides MUST then
           act as determined by the negotiated key exchange method.  If
           the guess was right, key exchange MUST continue using the
           guessed packet.
-/
/-- Whether the next incoming packet is owed unconditional discard. -/
def wrongGuessPending (side : Side) (t : Trace) : Bool :=
  (List.range t.length).any (fun k =>
    match peerWindow t k, peerKexinit t k, kexPairMsgs side t k with
    | some w, some (_, kp), some (c, s) =>
      kp.firstKexFollows && guessWrong rfcCaps c s && (nextRecv t w.1).isNone
    | _, _, _ => false)

/- RFC text (verbatim):
RFC 4253 7.1:
     Key exchange begins by each side sending the following packet:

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
-/
/-- See the header: key exchange method messages in the peer's window, and
the packet after a guessing KEXINIT, are processed only after this party has
sent its own KEXINIT of that exchange. -/
def KexOrderOk (t : Trace) : Prop :=
  ∀ k w i s m h, peerWindow t k = some w → w.1 < i → i < w.2 → t[i]? = some (Ev.recv s m h) →
    (isKexMethodSpecific (msgNum m) = true ∨
      ((nextRecv t w.1).map (·.1) = some i ∧
        ∃ sq kp, peerKexinit t k = some (sq, kp) ∧ kp.firstKexFollows = true)) →
    ∃ a b, ownWindow t k = some (a, b) ∧ a < i

/- RFC text (verbatim):
RFC 4253 7.1:
        If no algorithm satisfying all these conditions can be found, the
        connection fails, and both sides MUST disconnect.
-/
/-- §7.1: "If no algorithm satisfying all these conditions can be found, the
connection fails, and both sides MUST disconnect", and for every other
category "If there is no such algorithm, both sides MUST disconnect". Once
both KEXINITs are known and negotiation fails, this party processes nothing
more and sends nothing but DISCONNECT. The DISCONNECT itself is owed
(`negotiationObligation`). -/
def NegotiationFailOk (side : Side) (t : Trace) (k : Nat) : Prop :=
  ∀ p f, pairKnownAt t k = some p → negAt side t k = some (.error f) →
    ∀ j, p < j → j < t.length → isClosingAt t j = true

/- States no RFC rule: message list accessor. -/
def kexdhInitsOf (l : List (Nat × Msg)) : List (Nat × Int) :=
  l.filterMap (fun (i, m) => match m with | .kexdhInit e => some (i, e) | _ => none)

/- States no RFC rule: trace accessor. -/
/-- The messages this party sent strictly inside window `w`. -/
def sentIn (t : Trace) (w : Nat × Nat) : List (Nat × Msg) :=
  (indexed t).filterMap (fun (i, e) => match e with
    | .send m => if w.1 < i ∧ i < w.2 then some (i, m) else none
    | _ => none)

/- States no RFC rule: trace accessor. -/
def ownGuessWrong (side : Side) (t : Trace) (k : Nat) : Bool :=
  match ownKexinit t k, kexPairMsgs side t k with
  | some ko, some (c, s) => ko.firstKexFollows && guessWrong rfcCaps c s
  | _, _ => false

/- RFC text (verbatim):
RFC 4253 7.1:
           After receiving the SSH_MSG_KEXINIT packet from the other side,
           each party will know whether their guess was right.  If the
           other party's guess was wrong, and this field was TRUE, the
           next packet MUST be silently ignored, and both sides MUST then
           act as determined by the negotiated key exchange method.  If
           the guess was right, key exchange MUST continue using the
           guessed packet.
-/
/-- The messages this party sent in its window of exchange k that count for
the negotiated method: all of them except its guessed packet when the guess
was wrong (§7.1: the peer ignores that packet, and "both sides MUST then act
as determined by the negotiated key exchange method"). The guessed packet is
the first message sent after the KEXINIT (`OwnGuessOk`). -/
def methodSentIn (side : Side) (t : Trace) (k : Nat) : List (Nat × Msg) :=
  match ownWindow t k with
  | some w =>
    if ownGuessWrong side t k then (sentIn t w).filter (fun p => some p.1 != (nextSend t w.1).map (·.1))
    else sentIn t w
  | none => []

/- States no RFC rule: trace accessor. -/
def processedInitsIn (t : Trace) (w : Nat × Nat) : List (Nat × Int) :=
  (indexed t).filterMap (fun (i, e) => match e with
    | .recv _ (.kexdhInit x) .processed => if w.1 < i ∧ i < w.2 then some (i, x) else none
    | _ => none)

/- States no RFC rule: trace accessor. -/
def processedRepliesIn (t : Trace) (w : Nat × Nat) : List (Nat × Bytes × Int × Bytes) :=
  (indexed t).filterMap (fun (i, e) => match e with
    | .recv _ (.kexdhReply ks f sg) .processed => if w.1 < i ∧ i < w.2 then some (i, ks, f, sg) else none
    | _ => none)

/- States no RFC rule: trace accessor. -/
/-- The KEXDH_REPLYs this party sent in exchange k that count
(`methodSentIn`). -/
def sentRepliesIn (side : Side) (t : Trace) (k : Nat) : List (Nat × Bytes × Int × Bytes) :=
  (methodSentIn side t k).filterMap (fun (i, m) => match m with
    | .kexdhReply ks f sg => some (i, ks, f, sg)
    | _ => none)

/- RFC text (verbatim):
RFC 4253 7.1:
           After receiving the SSH_MSG_KEXINIT packet from the other side,
           each party will know whether their guess was right.  If the
           other party's guess was wrong, and this field was TRUE, the
           next packet MUST be silently ignored, and both sides MUST then
           act as determined by the negotiated key exchange method.  If
           the guess was right, key exchange MUST continue using the
           guessed packet.
-/
/-- The client's KEXDH_INITs of exchange k that count: those it sent in its
window, without the guessed packet when the guess was wrong (§7.1: after a
wrong guess "both sides MUST then act as determined by the negotiated key
exchange method"). The guessed packet is the first message sent after the
KEXINIT (`OwnGuessOk`). -/
def effectiveInits (side : Side) (t : Trace) (k : Nat) : List (Nat × Int) :=
  kexdhInitsOf (methodSentIn side t k)

/- States no RFC rule: trace accessor (the values of RFC 4253 8 in this party's trace). -/
/-- e, K_S, f and the signature of DH exchange k, from this party's trace:
the client's own KEXDH_INIT and the KEXDH_REPLY it processed; the
KEXDH_INIT the server processed and the KEXDH_REPLY it sent. -/
def dhValuesAt (side : Side) (t : Trace) (k : Nat) : Option (Int × Bytes × Int × Bytes) := do
  let _ ← ownWindow t k
  let pw ← peerWindow t k
  match side with
  | .client => do
    let (_, e) ← (effectiveInits side t k).head?
    let (_, ks, f, sg) ← (processedRepliesIn t pw).head?
    pure (e, ks, f, sg)
  | .server => do
    let (_, e) ← (processedInitsIn t pw).head?
    let (_, ks, f, sg) ← (sentRepliesIn .server t k).head?
    pure (e, ks, f, sg)

/- States no RFC rule: message list accessor (the KEX_ECDH_INITs of RFC 5656 4). -/
def ecdhInitsOf (l : List (Nat × Msg)) : List (Nat × Bytes) :=
  l.filterMap (fun (i, m) => match m with | .kexEcdhInit q => some (i, q) | _ => none)

/- States no RFC rule: trace accessor (the KEX_ECDH_INITs processed in a window). -/
def processedEcdhInitsIn (t : Trace) (w : Nat × Nat) : List (Nat × Bytes) :=
  (indexed t).filterMap (fun (i, e) => match e with
    | .recv _ (.kexEcdhInit q) .processed => if w.1 < i ∧ i < w.2 then some (i, q) else none
    | _ => none)

/- States no RFC rule: trace accessor (the KEX_ECDH_REPLYs processed in a window). -/
def processedEcdhRepliesIn (t : Trace) (w : Nat × Nat) : List (Nat × Bytes × Bytes × Bytes) :=
  (indexed t).filterMap (fun (i, e) => match e with
    | .recv _ (.kexEcdhReply ks q sg) .processed => if w.1 < i ∧ i < w.2 then some (i, ks, q, sg) else none
    | _ => none)

/- States no RFC rule: trace accessor (the KEX_ECDH_REPLYs sent in a window). -/
def sentEcdhRepliesIn (side : Side) (t : Trace) (k : Nat) : List (Nat × Bytes × Bytes × Bytes) :=
  (methodSentIn side t k).filterMap (fun (i, m) => match m with
    | .kexEcdhReply ks q sg => some (i, ks, q, sg)
    | _ => none)

/- RFC text (verbatim):
RFC 4253 7:
     If the other party's guess was wrong, and this field was TRUE, the
     next packet MUST be silently ignored, and both sides MUST then act as
     determined by the negotiated key exchange method.  If the guess was
     right, key exchange MUST continue using the guessed packet.
-/
/-- The client's KEX_ECDH_INITs of exchange k that count: those it sent in
its window, without the guessed packet when the guess was wrong. -/
def effectiveEcdhInits (side : Side) (t : Trace) (k : Nat) : List (Nat × Bytes) :=
  ecdhInitsOf (methodSentIn side t k)

/- States no RFC rule: trace accessor (the values of RFC 5656 4 in this party's trace). -/
/-- Q_C, K_S, Q_S and the signature of ECDH exchange k, from this party's
trace: the client's own KEX_ECDH_INIT and the KEX_ECDH_REPLY it processed;
the KEX_ECDH_INIT the server processed and the KEX_ECDH_REPLY it sent. -/
def ecdhValuesAt (side : Side) (t : Trace) (k : Nat) : Option (Bytes × Bytes × Bytes × Bytes) := do
  let _ ← ownWindow t k
  let pw ← peerWindow t k
  match side with
  | .client => do
    let (_, qC) ← (effectiveEcdhInits side t k).head?
    let (_, ks, qS, sg) ← (processedEcdhRepliesIn t pw).head?
    pure (qC, ks, qS, sg)
  | .server => do
    let (_, qC) ← (processedEcdhInitsIn t pw).head?
    let (_, ks, qS, sg) ← (sentEcdhRepliesIn .server t k).head?
    pure (qC, ks, qS, sg)

/- States no RFC rule: trace accessor (the group exchange requests sent in a window). -/
def gexRequestsOf (l : List (Nat × Msg)) : List (Nat × GexRequest) :=
  l.filterMap (fun (i, m) => match m with
    | .kexGexRequestOld n => some (i, .old n)
    | .kexGexRequest a n b => some (i, .sized a n b)
    | _ => none)

/- States no RFC rule: trace accessor (the group exchange requests processed in a window). -/
def processedGexRequestsIn (t : Trace) (w : Nat × Nat) : List (Nat × GexRequest) :=
  (indexed t).filterMap (fun (i, e) => match e with
    | .recv _ (.kexGexRequestOld n) .processed => if w.1 < i ∧ i < w.2 then some (i, .old n) else none
    | .recv _ (.kexGexRequest a n b) .processed =>
      if w.1 < i ∧ i < w.2 then some (i, .sized a n b) else none
    | _ => none)

/- States no RFC rule: trace accessor (the groups sent in a window). -/
def sentGexGroupsIn (side : Side) (t : Trace) (k : Nat) : List (Nat × Int × Int) :=
  (methodSentIn side t k).filterMap (fun (i, m) => match m with
    | .kexGexGroup p g => some (i, p, g)
    | _ => none)

/- States no RFC rule: trace accessor (the groups processed in a window). -/
def processedGexGroupsIn (t : Trace) (w : Nat × Nat) : List (Nat × Int × Int) :=
  (indexed t).filterMap (fun (i, e) => match e with
    | .recv _ (.kexGexGroup p g) .processed => if w.1 < i ∧ i < w.2 then some (i, p, g) else none
    | _ => none)

/- States no RFC rule: trace accessor (the group exchange INITs sent in a window). -/
def gexInitsOf (l : List (Nat × Msg)) : List (Nat × Int) :=
  l.filterMap (fun (i, m) => match m with | .kexGexInit e => some (i, e) | _ => none)

/- States no RFC rule: trace accessor (the group exchange INITs processed in a window). -/
def processedGexInitsIn (t : Trace) (w : Nat × Nat) : List (Nat × Int) :=
  (indexed t).filterMap (fun (i, e) => match e with
    | .recv _ (.kexGexInit x) .processed => if w.1 < i ∧ i < w.2 then some (i, x) else none
    | _ => none)

/- States no RFC rule: trace accessor (the group exchange REPLYs processed in a window). -/
def processedGexRepliesIn (t : Trace) (w : Nat × Nat) : List (Nat × Bytes × Int × Bytes) :=
  (indexed t).filterMap (fun (i, e) => match e with
    | .recv _ (.kexGexReply ks f sg) .processed => if w.1 < i ∧ i < w.2 then some (i, ks, f, sg) else none
    | _ => none)

/- States no RFC rule: trace accessor (the group exchange REPLYs sent in a window). -/
def sentGexRepliesIn (side : Side) (t : Trace) (k : Nat) : List (Nat × Bytes × Int × Bytes) :=
  (methodSentIn side t k).filterMap (fun (i, m) => match m with
    | .kexGexReply ks f sg => some (i, ks, f, sg)
    | _ => none)

/- RFC text (verbatim):
RFC 4253 7.1:
           After receiving the SSH_MSG_KEXINIT packet from the other side,
           each party will know whether their guess was right.  If the
           other party's guess was wrong, and this field was TRUE, the
           next packet MUST be silently ignored, and both sides MUST then
           act as determined by the negotiated key exchange method.  If
           the guess was right, key exchange MUST continue using the
           guessed packet.
-/
/-- The client's group exchange requests of exchange k that count: those it
sent in its window, without the guessed packet when the guess was wrong. -/
def effectiveGexRequests (side : Side) (t : Trace) (k : Nat) : List (Nat × GexRequest) :=
  gexRequestsOf (methodSentIn side t k)

/- States no RFC rule: trace accessor (the client's KEX_DH_GEX_INITs of exchange k). -/
def gexInitsAt (side : Side) (t : Trace) (k : Nat) : List (Nat × Int) :=
  gexInitsOf (methodSentIn side t k)

/- States no RFC rule: trace accessor (the values of RFC 4419 3 in this party's trace). -/
/-- The request, p, g, e, K_S, f and the signature of group exchange k, from
this party's trace. -/
def gexValuesAt (side : Side) (t : Trace) (k : Nat) :
    Option (GexRequest × Int × Int × Int × Bytes × Int × Bytes) := do
  let _ ← ownWindow t k
  let pw ← peerWindow t k
  match side with
  | .client => do
    let (_, r) ← (effectiveGexRequests side t k).head?
    let (_, p, g) ← (processedGexGroupsIn t pw).head?
    let (_, e) ← (gexInitsAt .client t k).head?
    let (_, ks, f, sg) ← (processedGexRepliesIn t pw).head?
    pure (r, p, g, e, ks, f, sg)
  | .server => do
    let (_, r) ← (processedGexRequestsIn t pw).head?
    let (_, p, g) ← (sentGexGroupsIn .server t k).head?
    let (_, e) ← (processedGexInitsIn t pw).head?
    let (_, ks, f, sg) ← (sentGexRepliesIn .server t k).head?
    pure (r, p, g, e, ks, f, sg)

/-! ## One connection, seen from one party -/

/- RFC text (verbatim):
RFC 4253 8:
     3. C verifies that K_S really is the host key for S (e.g., using
        certificates or a local database).  C is also allowed to accept
        the key without verification; however, doing so will render the
        protocol insecure against active attacks (but may be desirable for
        practical reasons in the short term in many environments).  C then
        computes K = f^x mod p, H = hash(V_C || V_S || I_C || I_S || K_S
        || e || f || K), and verifies the signature s on H.

RFC 4253 8:
     The following steps are used to exchange a key.  In this, C is the
     client; S is the server; p is a large safe prime; g is a generator
     for a subgroup of GF(p); q is the order of the subgroup; V_S is S's
     identification string; V_C is C's identification string; K_S is S's
     public host key; I_C is C's SSH_MSG_KEXINIT message and I_S is S's
     SSH_MSG_KEXINIT message that have been exchanged before this part
     begins.
-/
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
def Conn.vC (c : Conn) : Ident := if c.side = .client then c.ownIdent else c.peerIdent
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
def Conn.vS (c : Conn) : Ident := if c.side = .client then c.peerIdent else c.ownIdent

/- States no RFC rule: the send and receive directions of a party. -/
/-- The two directions: the one this party sends on, and the one it receives
on. -/
def Conn.dirs (c : Conn) : Dir × Dir := if c.side = .client then (.c2s, .s2c) else (.s2c, .c2s)

/- RFC text (verbatim):
RFC 4253 7.1:
        server_host_key_algorithms
           A name-list of the algorithms supported for the server host
           key.  The server lists the algorithms for which it has host
           keys; the client lists the algorithms that it is willing to
           accept.  There MAY be multiple host keys for a host, possibly
           with different algorithms.
-/
/-- RFC 4253 §7.1: a server lists only algorithms for which it actually
has a host key; RFC 4253 §6.6 supplies each known key's wire format. -/
def HostKeyOffersOk (c : Conn) : Prop :=
  c.side = .server → ∀ ki, Msg.kexinit ki ∈ sentMsgs c.trace →
    ∀ alg ∈ ki.hostKeyAlgs, ∃ key, c.hostKeys alg = some key ∧ PublicKeyBlobOk alg key

/- RFC text (verbatim):
RFC 4251 4.1:
     Each server host SHOULD have a host key.  Hosts MAY have multiple
     host keys using multiple different algorithms.  Multiple hosts MAY
     share the same host key.  If a host has keys at all, it MUST have at
     least one key that uses each REQUIRED public key algorithm (DSS
     [FIPS-186-2]).
-/
/-- RFC 4251 §4.1: "If a host has keys at all, it MUST have at least one key
that uses each REQUIRED public key algorithm (DSS [FIPS-186-2])". RFC 4253
§6.6 marks only "ssh-dss" REQUIRED. -/
def HostKeysHeldOk (c : Conn) : Prop :=
  c.side = .server → (∃ alg key, c.hostKeys alg = some key) →
    ∃ key, c.hostKeys (nm "ssh-dss") = some key ∧ PublicKeyBlobOk (nm "ssh-dss") key

/- RFC text (verbatim):
RFC 4253 8:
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
/-- I_C and I_S of exchange k (§8: "the payload of the client's
SSH_MSG_KEXINIT"): this party's own KEXINIT payload as sent, and the peer's
exactly as received. -/
def Conn.kexPayloads (c : Conn) (k : Nat) : Option (Bytes × Bytes) := do
  let o ← ownKexinit c.trace k
  let (sq, _) ← peerKexinit c.trace k
  let p ← c.recvPayloads[sq]?
  pure (if c.side = .client then (encodeMsg (.kexinit o), p) else (p, encodeMsg (.kexinit o)))

/- RFC text (verbatim):
RFC 4253 8:
     The following steps are used to exchange a key.  In this, C is the
     client; S is the server; p is a large safe prime; g is a generator
     for a subgroup of GF(p); q is the order of the subgroup; V_S is S's
     identification string; V_C is C's identification string; K_S is S's
     public host key; I_C is C's SSH_MSG_KEXINIT message and I_S is S's
     SSH_MSG_KEXINIT message that have been exchanged before this part
     begins.

RFC 4253 8:
     1. C generates a random number x (1 < x < q) and computes
        e = g^x mod p.  C sends e to S.

RFC 4253 8:
     2. S generates a random number y (0 < y < q) and computes
        f = g^y mod p.  S receives e.  It computes K = e^y mod p,
        H = hash(V_C || V_S || I_C || I_S || K_S || e || f || K)
        (these elements are encoded according to their types; see below),
        and signature s on H with its private host key.  S sends
        (K_S || f || s) to C.  The signing operation may involve a
        second hashing operation.
-/
/-- What DH exchange k of this connection produced (§7.1, §7.2, §8): the
algorithms negotiated from the two KEXINITs exchanged; K = f^x mod p at the
client and e^y mod p at the server, from this exchange's e and f and the
party's exponent; H = hash(V_C || V_S || I_C || I_S || K_S || e || f || K)
over this exchange's values. -/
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
def Conn.kexOutputAt (P : Prims) (c : Conn) (k : Nat) : Option KexOutput := do
  let (kc, ks) ← kexPairMsgs c.side c.trace k
  let neg ← (negotiate rfcCaps kc ks).toOption
  match dhGroupOf neg.kex, ecdhCurveOf neg.kex with
  | some G, _ => do
    let (iC, iS) ← c.kexPayloads k
    let x ← c.secrets[k]?
    let (e, kS, f, _) ← dhValuesAt c.side c.trace k
    let K : Int := if c.side = .client then ClientSharedSecret G x f else ((e.toNat ^ x % G.p : Nat) : Int)
    pure ⟨neg, K, exchangeHash G.hash.run c.vC c.vS iC iS kS e f K⟩
  -- RFC 5656 §4 and RFC 8731 §3: K from this party's private key and the
  -- peer's public key; H over Q_C and Q_S.
  | none, some C => do
    let (iC, iS) ← c.kexPayloads k
    let d ← c.secrets[k]?
    let (qC, kS, qS, _) ← ecdhValuesAt c.side c.trace k
    let K ← ecdhSecret P C d (if c.side = .client then qS else qC)
    pure ⟨neg, K, ecdhExchangeHash C.hash.run c.vC c.vS iC iS kS qC qS K⟩
  -- RFC 4419 §3: K = f^x mod p at the client, e^y mod p at the server; H over
  -- the request, p, g, e and f.
  | none, none => do
    let hash ← gexHashOf neg.kex
    let (iC, iS) ← c.kexPayloads k
    let x ← c.secrets[k]?
    let (r, p, g, e, kS, f, _) ← gexValuesAt c.side c.trace k
    let K : Int := ((((if c.side = .client then f else e).toNat) ^ x % p.toNat : Nat) : Int)
    pure ⟨neg, K, gexExchangeHash hash.run c.vC c.vS iC iS kS r p g e f K⟩

/- States no RFC rule: list helper. -/
def takeSomes {α : Type} : List (Option α) → List α
  | some a :: r => a :: takeSomes r
  | _ => []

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

RFC 4253 9:
     Key re-exchange is performed using whatever encryption was in effect
     when the exchange was started.  Encryption, compression, and MAC
     methods are not changed before a new SSH_MSG_NEWKEYS is sent after
     the key exchange (as in the initial key exchange).  Re-exchange is
     processed identically to the initial key exchange, except for the
     session identifier that will remain unchanged.  It is permissible to
     change some or all of the algorithms during the re-exchange.  Host
     keys can also change.  All keys and initialization vectors are
     recomputed after the exchange.  Compression and encryption contexts
     are reset.
-/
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

/- RFC text (verbatim):
RFC 4253 8:
     3. C verifies that K_S really is the host key for S (e.g., using
        certificates or a local database).  C is also allowed to accept
        the key without verification; however, doing so will render the
        protocol insecure against active attacks (but may be desirable for
        practical reasons in the short term in many environments).  C then
        computes K = f^x mod p, H = hash(V_C || V_S || I_C || I_S || K_S
        || e || f || K), and verifies the signature s on H.
-/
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

/- RFC text (verbatim):
RFC 4253 8:
     1. C generates a random number x (1 < x < q) and computes
        e = g^x mod p.  C sends e to S.

RFC 4253 8:
     2. S generates a random number y (0 < y < q) and computes
        f = g^y mod p.  S receives e.  It computes K = e^y mod p,
        H = hash(V_C || V_S || I_C || I_S || K_S || e || f || K)
        (these elements are encoded according to their types; see below),
        and signature s on H with its private host key.  S sends
        (K_S || f || s) to C.  The signing operation may involve a
        second hashing operation.

RFC 4253 8:
     3. C verifies that K_S really is the host key for S (e.g., using
        certificates or a local database).  C is also allowed to accept
        the key without verification; however, doing so will render the
        protocol insecure against active attacks (but may be desirable for
        practical reasons in the short term in many environments).  C then
        computes K = f^x mod p, H = hash(V_C || V_S || I_C || I_S || K_S
        || e || f || K), and verifies the signature s on H.

RFC 4253 8:
     Values of 'e' or 'f' that are not in the range [1, p-1] MUST NOT be
     sent or accepted by either side.  If this condition is violated, the
     key exchange fails.

RFC 4253 7.3:
     Key exchange ends by each side sending an SSH_MSG_NEWKEYS message.
     This message is sent with the old keys and algorithms.  All messages
     sent after this message MUST use the new keys and algorithms.
-/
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
        (sentRepliesIn .server c.trace k).length ≤ 1 ∧
        (∀ j kS' f sg, (j, kS', f, sg) ∈ sentRepliesIn .server c.trace k →
          ∃ i e kS, (i, e) ∈ processedInitsIn c.trace pw ∧ i < j ∧ c.hostKeys neg.hostKey = some kS ∧
            ServerKexdhReplyOk P G c.vC c.vS iC iS neg.hostKey kS e x (.kexdhReply kS' f sg)) ∧
        (∀ j, (sendPositions c.trace isNewkeysMsg)[k]? = some j →
          ∃ r ∈ sentRepliesIn .server c.trace k, r.1 < j)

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
-/
/-- The client's steps for the KEX_ECDH_REPLY it processes at position i,
in the exchange the peer is in: the values of that exchange, the client's
own Q_C (sent before i) and private key d (`ClientAcceptsEcdhReply`). -/
def ClientAcceptsEcdhAt (P : Prims) (c : Conn) (i : Nat) (kS qS sg : Bytes) : Prop :=
  ∃ k kc ks neg C d iC iS j qC,
    (recvPositions (c.trace.take i) isNewkeysMsg).length = k ∧
    kexPairMsgs c.side (c.trace.take i) k = some (kc, ks) ∧ negotiate rfcCaps kc ks = .ok neg ∧
    ecdhCurveOf neg.kex = some C ∧ c.secrets[k]? = some d ∧ c.kexPayloads k = some (iC, iS) ∧
    (j, qC) ∈ effectiveEcdhInits .client (c.trace.take i) k ∧ j < i ∧
    ClientAcceptsEcdhReply P c.hostKeyTrusted C c.vC c.vS iC iS neg.hostKey d qC kS qS sg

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
     All elliptic curve public keys MUST be validated after they are
     received.  An example of a validation algorithm can be found in
     Section 3.2.2 of [SEC1].  If a key fails validation, the key exchange
     MUST fail.

RFC 8731 3:
     The protocol flow, the SSH_MSG_KEX_ECDH_INIT and
     SSH_MSG_KEX_ECDH_REPLY messages, and the structure of the exchange
     hash are identical to Section 4 of [RFC5656].

RFC 4253 7.3:
     This message is sent with the old keys and algorithms.  All messages
     sent after this message MUST use the new keys and algorithms.
-/
/-- RFC 5656 §4, the steps of exchange k when an ECDH method was negotiated
on curve C, with this party's ephemeral private key d.
Client: at most one KEX_ECDH_INIT counts, carrying its public key, sent after
the peer's KEXINIT unless it is the right guess; it processes at most one
KEX_ECDH_REPLY and only one it accepts (`ClientAcceptsEcdhAt`); it sends
NEWKEYS only after that.
Server: it processes at most one KEX_ECDH_INIT, only with a Q_C that passes
validation and gives a shared secret; it sends at most one KEX_ECDH_REPLY,
after that KEX_ECDH_INIT, following `ServerEcdhReplyOk`; it sends NEWKEYS
only after its reply. -/
def EcdhExchangeOk (P : Prims) (c : Conn) (k : Nat) : Prop :=
  ∀ kc ks neg C, kexPairMsgs c.side c.trace k = some (kc, ks) → negotiate rfcCaps kc ks = .ok neg →
    ecdhCurveOf neg.kex = some C →
    ∃ d iC iS ow pw, c.secrets[k]? = some d ∧ c.kexPayloads k = some (iC, iS) ∧
      ownWindow c.trace k = some ow ∧ peerWindow c.trace k = some pw ∧
      match c.side with
      | .client =>
        (effectiveEcdhInits .client c.trace k).length ≤ 1 ∧
        (∀ j q, (j, q) ∈ effectiveEcdhInits .client c.trace k →
          ClientEcdhOk P C d q ∧ (pw.1 < j ∨ ((nextSend c.trace ow.1).map (·.1)) = some j)) ∧
        (processedEcdhRepliesIn c.trace pw).length ≤ 1 ∧
        (∀ i kS' qS sg, (i, kS', qS, sg) ∈ processedEcdhRepliesIn c.trace pw →
          ClientAcceptsEcdhAt P c i kS' qS sg) ∧
        (∀ j, (sendPositions c.trace isNewkeysMsg)[k]? = some j →
          ∃ r ∈ processedEcdhRepliesIn c.trace pw, r.1 < j)
      | .server =>
        (processedEcdhInitsIn c.trace pw).length ≤ 1 ∧
        (∀ i q, (i, q) ∈ processedEcdhInitsIn c.trace pw → (ecdhSecret P C d q).isSome = true) ∧
        (sentEcdhRepliesIn .server c.trace k).length ≤ 1 ∧
        (∀ j kS' qS sg, (j, kS', qS, sg) ∈ sentEcdhRepliesIn .server c.trace k →
          ∃ i qC kS, (i, qC) ∈ processedEcdhInitsIn c.trace pw ∧ i < j ∧ c.hostKeys neg.hostKey = some kS ∧
            ServerEcdhReplyOk P C c.vC c.vS iC iS neg.hostKey kS qC d (.kexEcdhReply kS' qS sg)) ∧
        (∀ j, (sendPositions c.trace isNewkeysMsg)[k]? = some j →
          ∃ r ∈ sentEcdhRepliesIn .server c.trace k, r.1 < j)

/- RFC text (verbatim):
RFC 8731 3:
     The methods are based on Curve25519 and Curve448 scalar
     multiplication, as described in [RFC7748].  Private and public keys
     are generated as described therein.  Public keys are defined as
     strings of 32 bytes for Curve25519 and 56 bytes for Curve448.

RFC 5656 4:
     The primitive used for shared key generation is ECDH with cofactor
     multiplication, the full specification of which can be found in
     Section 3.3.2 of [SEC1].  The algorithm for key pair generation can
     be found in Section 3.2.1 of [SEC1].
-/
/-- The ephemeral private key of exchange k drawn from the external random
source: the integer of 32 / 56 random bytes for Curve25519 / Curve448 (RFC
7748 §6.1, §6.2), a random integer in [1, n-1] for a NIST curve (SEC 1
§3.2.1). -/
def randomEcdhKey (P : Prims) (c : Conn) (k : Nat) (C : EcdhCurve) (draw : Nat := 0) : Nat :=
  match C.publicLen with
  | some n => P.randomBelow c.randomness k draw (2 ^ (8 * n))
  | none => 1 + P.randomBelow c.randomness k draw (P.ecdhOrder C - 1)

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
/-- The ECDH public value received at position i fails: in the exchange the
peer is in (curve C, this party's private key d), the server's received Q_C
or the client's received Q_S gives no shared secret (`ecdhSecret`: it fails
validation, has the wrong length, or gives the all-zero value). The key
exchange fails there. -/
def EcdhValueBad (P : Prims) (c : Conn) (i : Nat) : Msg → Prop
  | .kexEcdhInit q => c.side = .server ∧ EcdhPeerKeyBad P c i q
  | .kexEcdhReply _ q _ => c.side = .client ∧ EcdhPeerKeyBad P c i q
  | _ => False
where
  /-- No shared secret from peer key q at position i. -/
  EcdhPeerKeyBad (P : Prims) (c : Conn) (i : Nat) (q : Bytes) : Prop :=
    ∃ k n C d, (recvPositions (c.trace.take i) isNewkeysMsg).length = k ∧
      negAt c.side (c.trace.take i) k = some (.ok n) ∧ ecdhCurveOf n.kex = some C ∧
      c.secrets[k]? = some d ∧ ecdhSecret P C d q = none

/- RFC text (verbatim):
RFC 4419 3:
     1.  C sends "min || n || max" to S, indicating the minimal acceptable
         group size, the preferred size of the group, and the maximal
         group size in bits the client will accept.

RFC 4419 3:
     2.  S finds a group that best matches the client's request, and sends
         "p || g" to C.

RFC 4419 3:
     3.  C generates a random number x, where 1 < x < (p-1)/2.  It
         computes e = g^x mod p, and sends "e" to S.

RFC 4419 3:
     4.  S generates a random number y, where 0 < y < (p-1)/2, and
         computes f = g^y mod p.  S receives "e".  It computes K = e^y mod
         p, H = hash(V_C || V_S || I_C || I_S || K_S || min || n || max ||
         p || g || e || f || K) (these elements are encoded according to
         their types; see below), and signature s on H with its private
         host key.  S sends "K_S || f || s" to C.  The signing operation
         may involve a second hashing operation.

RFC 4419 3:
     5.  C verifies that K_S really is the host key for S (e.g., using
         certificates or a local database to obtain the public key).  C is
         also allowed to accept the key without verification; however,
         doing so will render the protocol insecure against active attacks
         (but may be desirable for practical reasons in the short term in
         many environments).  C then computes K = f^x mod p, H = hash(V_C
         || V_S || I_C || I_S || K_S || min || n || max || p || g || e ||
         f || K), and verifies the signature s on H.
-/
/-- The client's steps for the KEX_DH_GEX_REPLY it processes at position i:
the values of the exchange the peer is in, its own request and e, the group
it processed, and its exponent x (`ClientAcceptsGexReply`). -/
def ClientAcceptsGexAt (P : Prims) (c : Conn) (i : Nat) (kS : Bytes) (f : Int) (sg : Bytes) : Prop :=
  ∃ k kc ks neg hash x iC iS pw r p g e,
    (recvPositions (c.trace.take i) isNewkeysMsg).length = k ∧
    kexPairMsgs c.side (c.trace.take i) k = some (kc, ks) ∧ negotiate rfcCaps kc ks = .ok neg ∧
    gexHashOf neg.kex = some hash ∧ c.secrets[k]? = some x ∧ c.kexPayloads k = some (iC, iS) ∧
    peerWindow (c.trace.take i) k = some pw ∧
    (effectiveGexRequests .client (c.trace.take i) k).head?.map Prod.snd = some r ∧
    (processedGexGroupsIn (c.trace.take i) pw).head?.map Prod.snd = some (p, g) ∧
    (gexInitsAt .client (c.trace.take i) k).head?.map Prod.snd = some e ∧
    ClientAcceptsGexReply P c.hostKeyTrusted hash c.vC c.vS iC iS neg.hostKey r p g x e kS f sg

/- RFC text (verbatim):
RFC 4419 3:
     1.  C sends "min || n || max" to S, indicating the minimal acceptable
         group size, the preferred size of the group, and the maximal
         group size in bits the client will accept.

RFC 4419 3:
     2.  S finds a group that best matches the client's request, and sends
         "p || g" to C.

RFC 4419 3:
     3.  C generates a random number x, where 1 < x < (p-1)/2.  It
         computes e = g^x mod p, and sends "e" to S.

RFC 4419 3:
     4.  S generates a random number y, where 0 < y < (p-1)/2, and
         computes f = g^y mod p.  S receives "e".  It computes K = e^y mod
         p, H = hash(V_C || V_S || I_C || I_S || K_S || min || n || max ||
         p || g || e || f || K) (these elements are encoded according to
         their types; see below), and signature s on H with its private
         host key.  S sends "K_S || f || s" to C.  The signing operation
         may involve a second hashing operation.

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

RFC 4419 3:
     This is implemented with the following messages.  The hash algorithm
     for computing the exchange hash is defined by the method name, and is
     called HASH.  The public key algorithm for signing is negotiated with
     the KEXINIT messages.

RFC 4253 7.3:
     Key exchange ends by each side sending an SSH_MSG_NEWKEYS message.
     This message is sent with the old keys and algorithms.  All messages
     sent after this message MUST use the new keys and algorithms.
-/
/-- RFC 4419 §3, the steps of group exchange k, with this party's exponent
x (client) or y (server).
Client: at most one request counts; it processes at most one GROUP, after
its request; at most one KEX_DH_GEX_INIT, after that GROUP, with
`ClientGexOk`; at most one REPLY processed, and only one it accepts
(`ClientAcceptsGexAt`); NEWKEYS after it.
Server: it processes at most one request; it sends at most one GROUP, after
that request, with a safe prime (`ServerGexGroupOk`); it processes at most
one KEX_DH_GEX_INIT, after its GROUP, with e in [1, p-1] and e^y mod p in
(1, p-1); it sends at most one REPLY, after that INIT (`ServerGexReplyOk`);
NEWKEYS after it. -/
def GexExchangeOk (P : Prims) (c : Conn) (k : Nat) : Prop :=
  ∀ kc ks neg hash, kexPairMsgs c.side c.trace k = some (kc, ks) → negotiate rfcCaps kc ks = .ok neg →
    gexHashOf neg.kex = some hash →
    ∃ x iC iS ow pw, c.secrets[k]? = some x ∧ c.kexPayloads k = some (iC, iS) ∧
      ownWindow c.trace k = some ow ∧ peerWindow c.trace k = some pw ∧
      match c.side with
      | .client =>
        (effectiveGexRequests .client c.trace k).length ≤ 1 ∧
        (∀ j r, (j, r) ∈ effectiveGexRequests .client c.trace k →
          pw.1 < j ∨ ((nextSend c.trace ow.1).map (·.1)) = some j) ∧
        (processedGexGroupsIn c.trace pw).length ≤ 1 ∧
        (∀ i p g, (i, p, g) ∈ processedGexGroupsIn c.trace pw →
          ∃ j r, (j, r) ∈ effectiveGexRequests .client c.trace k ∧ j < i) ∧
        (gexInitsAt .client c.trace k).length ≤ 1 ∧
        (∀ j e, (j, e) ∈ gexInitsAt .client c.trace k →
          ∃ i p g, (i, p, g) ∈ processedGexGroupsIn c.trace pw ∧ i < j ∧ ClientGexOk p g x e) ∧
        (processedGexRepliesIn c.trace pw).length ≤ 1 ∧
        (∀ i kS' f sg, (i, kS', f, sg) ∈ processedGexRepliesIn c.trace pw →
          ClientAcceptsGexAt P c i kS' f sg) ∧
        (∀ j, (sendPositions c.trace isNewkeysMsg)[k]? = some j →
          ∃ r ∈ processedGexRepliesIn c.trace pw, r.1 < j)
      | .server =>
        (processedGexRequestsIn c.trace pw).length ≤ 1 ∧
        (sentGexGroupsIn .server c.trace k).length ≤ 1 ∧
        (∀ j p g, (j, p, g) ∈ sentGexGroupsIn .server c.trace k →
          ServerGexGroupOk p g ∧ ∃ i r, (i, r) ∈ processedGexRequestsIn c.trace pw ∧ i < j) ∧
        (processedGexInitsIn c.trace pw).length ≤ 1 ∧
        (∀ i e, (i, e) ∈ processedGexInitsIn c.trace pw →
          ∃ j p g, (j, p, g) ∈ sentGexGroupsIn .server c.trace k ∧ j < i ∧ gexValueOk p e = true ∧
            gexSecretOk p ((e.toNat ^ x % p.toNat : Nat) : Int) = true) ∧
        (sentGexRepliesIn .server c.trace k).length ≤ 1 ∧
        (∀ j kS' f sg, (j, kS', f, sg) ∈ sentGexRepliesIn .server c.trace k →
          ∃ i e r rp p g kS, (i, e) ∈ processedGexInitsIn c.trace pw ∧ i < j ∧
            (rp, r) ∈ processedGexRequestsIn c.trace pw ∧
            (sentGexGroupsIn .server c.trace k).head?.map Prod.snd = some (p, g) ∧
            c.hostKeys neg.hostKey = some kS ∧
            ServerGexReplyOk P hash c.vC c.vS iC iS r p g neg.hostKey kS e x (.kexGexReply kS' f sg)) ∧
        (∀ j, (sendPositions c.trace isNewkeysMsg)[k]? = some j →
          ∃ r ∈ sentGexRepliesIn .server c.trace k, r.1 < j)

/- RFC text (verbatim):
RFC 4419 3:
     3.  C generates a random number x, where 1 < x < (p-1)/2.  It
         computes e = g^x mod p, and sends "e" to S.

RFC 4419 3:
     4.  S generates a random number y, where 0 < y < (p-1)/2, and
         computes f = g^y mod p.  S receives "e".  It computes K = e^y mod
         p, H = hash(V_C || V_S || I_C || I_S || K_S || min || n || max ||
         p || g || e || f || K) (these elements are encoded according to
         their types; see below), and signature s on H with its private
         host key.  S sends "K_S || f || s" to C.  The signing operation
         may involve a second hashing operation.
-/
/-- The exponent of group exchange k drawn from the external random source
for the group p of the exchange: the client's x in (1, (p-1)/2), the
server's y in (0, (p-1)/2). -/
def randomGexExponent (P : Prims) (c : Conn) (k : Nat) (p : Int) : Nat :=
  if c.side = .client then 2 + P.randomBelow c.randomness k 0 ((p.toNat - 1) / 2 - 2)
  else 1 + P.randomBelow c.randomness k 0 ((p.toNat - 1) / 2 - 1)

/- RFC text (verbatim):
RFC 4419 3:
     Either side MUST NOT send or accept e or f values that are not in the
     range [1, p-1].  If this condition is violated, the key exchange
     fails.  To prevent confinement attacks, they MUST accept the shared
     secret K only if 1 < K < p - 1.
-/
/-- The group exchange value received at position i fails, for the group of
the exchange the peer is in: at the server a KEX_DH_GEX_INIT whose e is
outside [1, p-1] or whose K = e^y mod p is outside (1, p-1); at the client a
KEX_DH_GEX_REPLY whose f is outside [1, p-1]. -/
def GexValueBad (c : Conn) (i : Nat) : Msg → Prop
  | .kexGexInit e => c.side = .server ∧
      ∃ k ow p g y, (recvPositions (c.trace.take i) isNewkeysMsg).length = k ∧
        ownWindow (c.trace.take i) k = some ow ∧
        (sentGexGroupsIn .server (c.trace.take i) k).head?.map Prod.snd = some (p, g) ∧
        c.secrets[k]? = some y ∧
        (gexValueOk p e = false ∨ gexSecretOk p ((e.toNat ^ y % p.toNat : Nat) : Int) = false)
  | .kexGexReply _ f _ => c.side = .client ∧
      ∃ k pw p g, (recvPositions (c.trace.take i) isNewkeysMsg).length = k ∧
        peerWindow (c.trace.take i) k = some pw ∧
        (processedGexGroupsIn (c.trace.take i) pw).head?.map Prod.snd = some (p, g) ∧
        gexValueOk p f = false
  | _ => False


/- RFC text (verbatim):
RFC 4253 8:
     1. C generates a random number x (1 < x < q) and computes
        e = g^x mod p.  C sends e to S.

RFC 4253 8:
     2. S generates a random number y (0 < y < q) and computes
        f = g^y mod p.  S receives e.  It computes K = e^y mod p,
        H = hash(V_C || V_S || I_C || I_S || K_S || e || f || K)
        (these elements are encoded according to their types; see below),
        and signature s on H with its private host key.  S sends
        (K_S || f || s) to C.  The signing operation may involve a
        second hashing operation.
-/
/-- The random secret exponent for this connection and group. The client
draws from 2 through q-1; the server from 1 through q-1 (§8). -/
def randomDhExponent (P : Prims) (c : Conn) (k : Nat) (G : DhGroup) (draw : Nat := 0) : Nat :=
  if c.side = .client then 2 + P.randomBelow c.randomness k draw (G.q - 2)
  else 1 + P.randomBelow c.randomness k draw (G.q - 1)

/- RFC text (verbatim):
RFC 4253 7.1:
        cookie
           The 'cookie' MUST be a random value generated by the sender.
           Its purpose is to make it impossible for either side to fully
           determine the keys and the session identifier.

RFC 4253 8:
     1. C generates a random number x (1 < x < q) and computes
        e = g^x mod p.  C sends e to S.
-/
/-- Cookies and DH secrets are the actual external generator's draws, not
arbitrary constants selected to satisfy the arithmetic afterwards. -/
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
      m = .kexdhInit ((G.g ^ randomDhExponent P c k G % G.p : Nat) : Int)) ∧
  -- RFC 5656 §4, RFC 8731 §3: the ephemeral ECDH private keys are draws of
  -- the random source, and so is the key of a guessed KEX_ECDH_INIT.
  (∀ k n C, negAt c.side c.trace k = some (.ok n) → ecdhCurveOf n.kex = some C →
    c.secrets[k]? = some (randomEcdhKey P c k C) ∨
      (ownGuessWrong c.side c.trace k = true ∧ c.secrets[k]? = some (randomEcdhKey P c k C 1))) ∧
  (∀ k ki w j m C, ownKexinit c.trace k = some ki → ownWindow c.trace k = some w →
    ki.firstKexFollows = true → ki.kexAlgs.head?.bind ecdhCurveOf = some C →
    nextSend c.trace w.1 = some (j, m) →
    isDisconnectMsg m = true ∨
      ∃ q, m = .kexEcdhInit q ∧ P.ecdhPublicOk C (randomEcdhKey P c k C) q = true) ∧
  -- RFC 4419 §3: the group exchange exponents are draws of the random source
  -- for the group of the exchange.
  (∀ k n hash w p g, negAt c.side c.trace k = some (.ok n) → gexHashOf n.kex = some hash →
    (if c.side = .client then peerWindow c.trace k else ownWindow c.trace k) = some w →
    (if c.side = .client then processedGexGroupsIn c.trace w else sentGexGroupsIn c.side c.trace k).head?.map
      Prod.snd = some (p, g) →
    c.secrets[k]? = some (randomGexExponent P c k p))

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
RFC 4253 7.3:
     Key exchange ends by each side sending an SSH_MSG_NEWKEYS message.
     This message is sent with the old keys and algorithms.  All messages
     sent after this message MUST use the new keys and algorithms.
-/
/-- NEWKEYS finishes a completed exchange (§7.3); a prefix containing only
our KEXINIT does not suffice to send it. -/
def NewkeysReady (P : Prims) (c : Conn) : Prop :=
  ∀ j, c.trace[j]? = some (Ev.send .newkeys) →
    let k := (sendPositions (c.trace.take j) isNewkeysMsg).length
    ∃ neg, negAt c.side (c.trace.take j) k = some (.ok neg) ∧
      ((dhGroupOf neg.kex).isSome = true ∨ (ecdhCurveOf neg.kex).isSome = true ∨
          (gexHashOf neg.kex).isSome = true →
        ∃ output, ({ c with trace := c.trace.take j } : Conn).kexOutputAt P k = some output)

/-! ## Decoding and sending contexts over the trace -/

/- RFC text (verbatim):
RFC 4251 7:
     Transport layer protocol:

        1 to 19    Transport layer generic (e.g., disconnect, ignore,
                   debug, etc.)
        20 to 29   Algorithm negotiation
        30 to 49   Key exchange method specific (numbers can be reused
                   for different authentication methods)
-/
def kexCtxOf : Option (Except NegotiationFailure Negotiated) → Option KexMethodCtx
  | some (.ok n) => some (kexKind n.kex)
  | _ => none

/- RFC text (verbatim):
RFC 4251 7:
     User authentication protocol:

        50 to 59   User authentication generic
        60 to 79   User authentication method specific (numbers can be
                   reused for different authentication methods)

RFC 4252 6:
     In addition to the above, there is a range of message numbers (60 to
     79) reserved for method-specific messages.  These messages are only
     sent by the server (client sends only SSH_MSG_USERAUTH_REQUEST
     messages).  Different authentication methods reuse the same message
     numbers.
-/
def authCtxOf : AuthMethod → AuthCtx
  | .publickeyQuery .. => .publickey
  | .publickeySigned .. => .publickey
  | .password _ => .password
  | .passwordChange .. => .password
  | _ => .other

/- States no RFC rule: message list accessor. -/
def lastAuthMethod (ms : List Msg) : Option AuthMethod :=
  (ms.filterMap (fun m => match m with | .userauthRequest _ _ a => some a | _ => none)).getLast?

/- RFC text (verbatim):
RFC 4252 5.1:
     The client MAY send several authentication requests without waiting
     for responses from previous requests.  The server MUST process each
     request completely and acknowledge any failed requests with a
     SSH_MSG_USERAUTH_FAILURE message before processing the next request.
-/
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

/- States no RFC rule: which pending authentication request the next response answers (see `pendingAuth`). -/
/-- RFC 4252 §5.1: the next response belongs to the oldest pending request;
RFC 4253 §7.1 discarded guesses cannot acknowledge authentication. -/
def nextAuthMethod (t : Trace) : Option AuthMethod :=
  let relevant := (indexed t).filterMap (fun (i, e) =>
    if wrongGuessAt .client t i then none else
      match e with | .recv _ _ (.refused _) => none | _ => some e)
  ((pendingAuth [] relevant).head?).map Prod.fst

/- RFC text (verbatim):
RFC 4254 5.4:
     Many 'channel type' values have extensions that are specific to that
     particular 'channel type'.  An example is requesting a pty (pseudo
     terminal) for an interactive session.
-/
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

/- RFC text (verbatim):
RFC 4254 5.4:
     Many 'channel type' values have extensions that are specific to that
     particular 'channel type'.  An example is requesting a pty (pseudo
     terminal) for an interactive session.
-/
/-- RFC 4254 §5.4: the request's recipient selects the channel namespace. -/
def channelRequestContext (t : Trace) (i : Nat) (sending : Bool) : Option ChanType := do
  let event ← t[i]?
  let recipient ← match event with
    | .send (.channelRequest r ..) | .recv _ (.channelRequest r ..) _ => some r
    | _ => none
  channelTypeForRecipient t i sending recipient

/- RFC text (verbatim):
RFC 4251 7:
     Transport layer protocol:

        1 to 19    Transport layer generic (e.g., disconnect, ignore,
                   debug, etc.)
        20 to 29   Algorithm negotiation
        30 to 49   Key exchange method specific (numbers can be reused
                   for different authentication methods)

RFC 4251 7:
     User authentication protocol:

        50 to 59   User authentication generic
        60 to 79   User authentication method specific (numbers can be
                   reused for different authentication methods)

RFC 4252 6:
     In addition to the above, there is a range of message numbers (60 to
     79) reserved for method-specific messages.  These messages are only
     sent by the server (client sends only SSH_MSG_USERAUTH_REQUEST
     messages).  Different authentication methods reuse the same message
     numbers.
-/
/-- RFC 4253 §7 and RFC 4252 §6: method and channel namespaces in receive order. -/
def recvCtxAt (side : Side) (t : Trace) (i : Nat) : Ctx where
  channelType := channelRequestContext t i false
  kex := if peerInKexWindow t i then
      kexCtxOf (negAt side (t.take i) (recvPositions (t.take i) isNewkeysMsg).length)
    else none
  auth := if side = .client then ((nextAuthMethod (t.take i)).map authCtxOf).getD .other
    else .other

/- RFC text (verbatim):
RFC 4251 7:
     Transport layer protocol:

        1 to 19    Transport layer generic (e.g., disconnect, ignore,
                   debug, etc.)
        20 to 29   Algorithm negotiation
        30 to 49   Key exchange method specific (numbers can be reused
                   for different authentication methods)

RFC 4251 7:
     User authentication protocol:

        50 to 59   User authentication generic
        60 to 79   User authentication method specific (numbers can be
                   reused for different authentication methods)

RFC 4252 6:
     In addition to the above, there is a range of message numbers (60 to
     79) reserved for method-specific messages.  These messages are only
     sent by the server (client sends only SSH_MSG_USERAUTH_REQUEST
     messages).  Different authentication methods reuse the same message
     numbers.
-/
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

/- States no RFC rule: a checked example. -/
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

/- States no RFC rule: applies the sender rules of `MaySendIn` to every message sent. -/
/-- Every message this party sends is allowed for its role, follows the
content rules, and decodes as itself at the peer (`MaySendIn`). -/
def MaySendTraceOk (side : Side) (t : Trace) : Prop :=
  ∀ (j : Nat) m, t[j]? = some (Ev.send m) → MaySendIn (sendCtxAt side t j) side m

/- RFC text (verbatim):
RFC 4254 5.4:
     Many 'channel type' values have extensions that are specific to that
     particular 'channel type'.  An example is requesting a pty (pseudo
     terminal) for an interactive session.
-/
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

/- States no RFC rule: a checked example. -/
/-- RFC 4254 §5.4: a channel-local request named shell need not have the
session request's empty body on a channel of another type. -/
example :
    let payload := encodeMsg (.channelRequest 7 true (.other (nm "shell") [42]))
    decodeMsg ⟨none, .other, some (.other (nm "example@test.example") [])⟩ payload =
      .ok (.channelRequest 7 true (.other (nm "shell") [42])) ∧
    decodeMsg ⟨none, .other, some .session⟩ payload = .error .trailing := by
  constructor <;> rfl

/- States no RFC rule: relates the trace's receive events to the received payloads. -/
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

/- RFC text (verbatim):
RFC 4253 7.1:
           After receiving the SSH_MSG_KEXINIT packet from the other side,
           each party will know whether their guess was right.  If the
           other party's guess was wrong, and this field was TRUE, the
           next packet MUST be silently ignored, and both sides MUST then
           act as determined by the negotiated key exchange method.  If
           the guess was right, key exchange MUST continue using the
           guessed packet.

RFC 4253 6.4:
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
/-- Sequence positions discarded under the wrong-guess rule. They still
consume packet sequence numbers and compression state, but no message state. -/
def Conn.discardedPackets (c : Conn) : List Nat :=
  (indexed c.trace).filterMap (fun (i, e) => match e with
    | .recv s _ _ => if wrongGuessAt c.side c.trace i then some s else none
    | _ => none)

/-! ## How a party may handle what it receives -/

/- States no RFC rule: the peer's role. -/
def otherSide : Side → Side
  | .client => .server
  | .server => .client

/- States no RFC rule: message test. -/
def isUnrec : Msg → Bool
  | .unrecognized .. => true
  | _ => false

/- States no RFC rule: trace helper. -/
/-- This party's want-reply channel requests sent on the channel, and the
replies it received on it. -/
def chanRequestsSentIn (es : List Ev) (pc : UInt32) : List Msg :=
  (sentMsgs es).filter (fun m => match m with | .channelRequest r true _ => r == pc | _ => false)

/- States no RFC rule: trace helper. -/
def chanRepliesRecvIn (es : List Ev) (c : UInt32) : List Msg :=
  (recvMsgs es).filter (fun m => match m with
    | .channelSuccess r | .channelFailure r => r == c
    | _ => false)

/-! ## Strict KEX and extension negotiation over a party's trace -/

/- RFC text (verbatim):
strict-kex-01 3.1:
     Finally, the "kex-strict-*" pseudo-algorithm identifiers are valid
     only in the initial SSH_MSG_KEXINIT message from each endpoint.
     Their presence or absence in subsequent SSH_MSG_KEXINIT packets MUST
     be ignored by all parties.

strict-kex-01 3.1:
     If the client advertises support for the "kex-strict-c" extension and
     the server advertises support for the "kex-strict-s" extension, then
     both endpoints MUST enable the transport protocol changes described
     below for the duration of the connection.
-/
/-- Strict KEX §3.1: whether strict KEX is on, from the kex_algorithms of the
two first KEXINITs in the trace: the "kex-strict-*" names "are valid only in
the initial SSH_MSG_KEXINIT message from each endpoint. Their presence or
absence in subsequent SSH_MSG_KEXINIT packets MUST be ignored by all
parties." It is off until both first KEXINITs are in the trace. -/
def strictAt (side : Side) (t : Trace) : Strict :=
  match ownKexinit t 0, peerKexinit t 0 with
  | some own, some (_, peer) =>
    if side = .client then strictOf own.kexAlgs peer.kexAlgs else strictOf peer.kexAlgs own.kexAlgs
  | _, _ => .off

/- States no RFC rule: count helper. -/
/-- The packets received since the last NEWKEYS received, starting from `n`. -/
def recvSinceNewkeys : Nat → List Ev → Nat
  | n, [] => n
  | _, .recv _ .newkeys _ :: r => recvSinceNewkeys 0 r
  | n, .recv .. :: r => recvSinceNewkeys (n + 1) r
  | n, _ :: r => recvSinceNewkeys n r

/- RFC text (verbatim):
RFC 4253 6.4:
     where unencrypted_packet is the entire packet without 'mac' (the
     length fields, 'payload' and 'random padding'), and sequence_number
     is an implicit packet sequence number represented as uint32.  The
     sequence_number is initialized to zero for the first packet, and is
     incremented after every packet (regardless of whether encryption or
     MAC is in use).  It is never reset, even if keys/algorithms are
     renegotiated later.  It wraps around to zero after every 2^32
     packets.  The packet sequence_number itself is not included in the
     packet sent over the wire.

strict-kex-01 3.3:
     Specifically, the sequence number used when sending packets MUST be
     reset to zero immediately after any SSH_MSG_NEWKEYS packet is sent.

strict-kex-01 3.3:
     Likewise, the expected sequence number for packets received from the
     peer MUST be reset after a SSH_MSG_NEWKEYS is received.
-/
/-- RFC 4253 §6.4, strict KEX §3.3: the sequence number, before reduction
modulo 2^32, of the packet received at position i, whose index among the
received packets is `s`. Without strict KEX it is the index ("never reset").
With strict KEX "the expected sequence number for packets received from the
peer MUST be reset after a SSH_MSG_NEWKEYS is received": it is the number of
packets received since the last NEWKEYS received. -/
def recvSeqNo (side : Side) (t : Trace) (i s : Nat) : Nat :=
  match strictAt side t with
  | .off => s
  | .on => recvSinceNewkeys 0 (t.take i)

/- RFC text (verbatim):
strict-kex-01 3.2:
     When strict KEX is enabled, implementations MUST terminate the
     connection if they receive a non-KEX message during the initial key
     exchange.  Permitted messages include only SSH_MSG_KEXINIT,
     SSH_MSG_NEWKEYS and the messages specific to each KEX algorithm:
-/
/-- Strict KEX §3.2: position i is in the initial key exchange of the receive
direction: no NEWKEYS was received before it. -/
def recvInitialKex (t : Trace) (i : Nat) : Bool :=
  (recvPositions (t.take i) isNewkeysMsg).isEmpty

/- RFC text (verbatim):
strict-kex-01 3.2:
     When strict KEX is enabled, implementations MUST terminate the
     connection if they receive a non-KEX message during the initial key
     exchange.  Permitted messages include only SSH_MSG_KEXINIT,
     SSH_MSG_NEWKEYS and the messages specific to each KEX algorithm:

strict-kex-01 3.2:
     Finally, implementations MUST additionally ensure that any message
     permitted during KEX only be accepted the expected number of times.
     For example, for ECDH KEX, the SSH_MSG_KEX_ECDH_INIT will only be
     sent a single time by a well-behaved client.  A server implementing
     this extension MUST only accept it once.
-/
/-- Strict KEX (draft-miller-sshm-strict-kex-01 §3.2): what the peer may send
in the initial exchange, at position i after its first KEXINIT at position p.
"Permitted messages include only SSH_MSG_KEXINIT, SSH_MSG_NEWKEYS and the
messages specific to each KEX algorithm", and (draft-miller-sshm-strict-kex-01
§3.2) "any message permitted during KEX only be accepted the expected number
of times".
* The packet after a wrong guess (RFC 4253 §7.1) is a message of the guessed
  method: its number is 30 to 49.
* In a DH exchange: NEWKEYS, and the one DH message of the peer's role
  (`initialKexNumber`), each once; the KEXINIT at p was the one KEXINIT.
* For a method outside this spec: NEWKEYS and its own messages, 30 to 49.
* When negotiation failed there is no exchange and nothing is permitted. -/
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
def strictPermitted (side : Side) (t : Trace) (p i : Nat) (m : Msg) : Prop :=
  if wrongGuessAt side t i then isKexMethodSpecific (msgNum m) = true
  else match kexCtxOf (negAt side t 0) with
    | some .dh | some .ecdh =>
      initialKexNumber (otherSide side) (msgNum m) = true ∧
      ∀ j s' m' h', p ≤ j → j < i → t[j]? = some (Ev.recv s' m' h') →
        wrongGuessAt side t j = false → msgNum m' ≠ msgNum m
    | some .gex =>
      initialGexNumber (otherSide side) (msgNum m) = true ∧
      ∀ j s' m' h', p ≤ j → j < i → t[j]? = some (Ev.recv s' m' h') →
        wrongGuessAt side t j = false → msgNum m' ≠ msgNum m ∧
          ¬ (gexRequestNumber (msgNum m) = true ∧ gexRequestNumber (msgNum m') = true)
    | some .other => m = .newkeys ∨ isKexMethodSpecific (msgNum m) = true
    | none => False

/- RFC text (verbatim):
strict-kex-01 3.2:
     When strict KEX is enabled, implementations MUST terminate the
     connection if they receive a non-KEX message during the initial key
     exchange.  Permitted messages include only SSH_MSG_KEXINIT,
     SSH_MSG_NEWKEYS and the messages specific to each KEX algorithm:

strict-kex-01 3.2:
     Because the message that signals support for strict KEX is enabled by
     the SSH_MSG_KEXINIT message, implementations MUST verify that the
     SSH_MSG_KEXINIT was the first message received from the peer.
     Additionally, implementations MUST ensure that the sequence number
     does not wrap (by incrementing past 2^32-1) at any time prior to the
     completion of the initial KEX phase.  These check is noted
     separately, because they must happen somewhat retrospectively, unlike
     the other enforcement mentioned in this section.

strict-kex-01 3.2:
     Finally, implementations MUST additionally ensure that any message
     permitted during KEX only be accepted the expected number of times.
     For example, for ECDH KEX, the SSH_MSG_KEX_ECDH_INIT will only be
     sent a single time by a well-behaved client.  A server implementing
     this extension MUST only accept it once.
-/
/-- Strict KEX §3.2, with strict KEX on, for the message received at position
i during the initial key exchange: "implementations MUST terminate the
connection if they receive a non-KEX message during the initial key
exchange"; "implementations MUST verify that the SSH_MSG_KEXINIT was the
first message received from the peer"; "implementations MUST ensure that the
sequence number does not wrap (by incrementing past 2^32-1) at any time prior
to the completion of the initial KEX phase"; "any message permitted during
KEX only be accepted the expected number of times". The message breaks one
of these when the peer's first KEXINIT (at position p) was not its first
packet, or when after it the message is not permitted (`strictPermitted`) or
is packet 2^32 or later. A DISCONNECT ends the connection itself. The party
knows its own first KEXINIT, so it judges each message as it arrives; the
draft notes the first-packet and wrap checks "must happen somewhat
retrospectively". -/
def StrictViolation (side : Side) (t : Trace) (i : Nat) (m : Msg) : Prop :=
  strictAt side t = .on ∧ recvInitialKex t i = true ∧ isDisconnectMsg m = false ∧
  ∃ p s h, ((peerWindow t 0).map Prod.fst) = some p ∧ t[i]? = some (Ev.recv s m h) ∧
    ((p = i ∧ s ≠ 0) ∨ (p < i ∧ (2 ^ 32 ≤ s ∨ ¬ strictPermitted side t p i m)))

/- RFC text (verbatim):
strict-kex-01 3.2:
     Because the message that signals support for strict KEX is enabled by
     the SSH_MSG_KEXINIT message, implementations MUST verify that the
     SSH_MSG_KEXINIT was the first message received from the peer.
     Additionally, implementations MUST ensure that the sequence number
     does not wrap (by incrementing past 2^32-1) at any time prior to the
     completion of the initial KEX phase.  These check is noted
     separately, because they must happen somewhat retrospectively, unlike
     the other enforcement mentioned in this section.
-/
/-- Strict KEX §3.2 on the sending side: "the sequence number does not wrap
(by incrementing past 2^32-1) at any time prior to the completion of the
initial KEX phase". This party's first NEWKEYS is among its first 2^32
packets. -/
def StrictSendOk (side : Side) (t : Trace) : Prop :=
  strictAt side t = .on → ((sentMsgs t).takeWhile (fun m => !isNewkeysMsg m)).length < 2 ^ 32

/- RFC text (verbatim):
RFC 8308 2.1:
     Applications implementing this mechanism MUST add one of the
     following indicator names to the field kex_algorithms in the
     SSH_MSG_KEXINIT message sent by the application in the first key
     exchange:

     o  When acting as server: "ext-info-s"

     o  When acting as client: "ext-info-c"
-/
/-- RFC 8308 §2.1: this party offered extension negotiation: the indicator
of its role is in "the SSH_MSG_KEXINIT message sent by the application in
the first key exchange". -/
def ownExtInfo (side : Side) (t : Trace) : Bool :=
  match ownKexinit t 0 with
  | some k => offersExtInfo side k
  | none => false

/- RFC text (verbatim):
RFC 8308 2.1:
     Applications implementing this mechanism MUST add one of the
     following indicator names to the field kex_algorithms in the
     SSH_MSG_KEXINIT message sent by the application in the first key
     exchange:

     o  When acting as server: "ext-info-s"

     o  When acting as client: "ext-info-c"
-/
/-- RFC 8308 §2.1: the peer's first KEXINIT lists the indicator of its role. -/
def peerExtInfo (side : Side) (t : Trace) : Bool :=
  match peerKexinit t 0 with
  | some (_, k) => offersExtInfo (otherSide side) k
  | none => false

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

namespace RfcExamples

/- States no RFC rule: a fixture or lemma of the checked examples. -/
/-- RFC 4254 section 4: a local reply-order check, without an established
connection. A forwarding refusal follows its request. -/
private def forwardingRun : Trace :=
  [.recv 0 (.globalRequest true (.tcpipForward (nm "localhost") 8080)) .processed,
   .send .requestFailure]

/- States no RFC rule: a fixture or lemma of the checked examples. -/
/-- Reversing the same events sends an unsolicited reply. -/
private def prematureReplyRun : Trace := forwardingRun.reverse

/- States no RFC rule: a checked example. -/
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

/- States no RFC rule: a checked example. -/
example : ¬ GlobalRepliesTraceOk (fun _ => false) prematureReplyRun := by
  intro h
  have first := h 1 (by decide)
  simp [prematureReplyRun, forwardingRun, GlobalRepliesOk, processedMsgs,
    sentMsgs, wantReplyGlobals, globalReplies] at first

/-! The following checks cover the complete connection relation. -/

/- States no RFC rule: a fixture or lemma of the checked examples. -/
/-- RFC 4253 sections 11.4 and 11.1: answer an unknown transport message,
then close. Both packets use the initial cleartext epoch, before NEWKEYS.
Unlike a connection-service reply, UNIMPLEMENTED is allowed at this stage. -/
private def unknownMessageRun : Trace :=
  [.recv 0 (.unrecognized 10 []) .ignored, .send (.unimplemented 0), .closed]

/- States no RFC rule: a fixture or lemma of the checked examples. -/
private def exampleIdent : Ident := ⟨nm "2.0", nm "example", none⟩

/- States no RFC rule: a fixture or lemma of the checked examples. -/
private def unknownMessageConn : Conn where
  side := .client
  ownIdent := exampleIdent
  peerIdent := exampleIdent
  hostKeys := fun _ => none
  hostKeyTrusted := fun _ => false
  secrets := []
  trace := unknownMessageRun
  recvPayloads := [[10]]

/- States no RFC rule: a fixture or lemma of the checked examples. -/
/-- Primitives and account policy are arbitrary: neither is used before key
exchange or authentication. The fixture supplies the mandatory capabilities. -/
private def exampleEnv (P : Prims) (A : AuthPolicy) : Env where
  P := P
  auth := A
  capabilities := ⟨fun _ => true, fun _ => true, fun _ => true,
    fun _ => true, fun _ => true, fun _ => true⟩
  ownLimits := defaultPeerLimits
  peerIndicated := none
  identMode := .strict
  services := fun _ _ => false
  globalSupported := fun _ => false
  chanSupported := fun _ => false
  knownChanType := fun _ => false
  multiStep := fun _ => false

/- States no RFC rule: a fixture or lemma of the checked examples. -/
private def unknownReplyPacket : Bytes :=
  unencryptedPacket (encodeMsg (.unimplemented 0)) [0, 0, 0, 0, 0, 0]

/- States no RFC rule: a fixture or lemma of the checked examples. -/
private def unknownInputPacket : Bytes :=
  unencryptedPacket [10] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/- States no RFC rule: a fixture or lemma of the checked examples. -/
private theorem unknownMessage_get (i : Nat) (e : Ev) :
    [Ev.recv 0 (.unrecognized 10 []) .ignored, .send (.unimplemented 0), .closed][i]? = some e ↔
      (i = 0 ∧ e = .recv 0 (.unrecognized 10 []) .ignored) ∨
      (i = 1 ∧ e = .send (.unimplemented 0)) ∨ (i = 2 ∧ e = .closed) := by
  rcases i with _ | _ | _ | i <;> simp [eq_comm]

/- States no RFC rule: a fixture or lemma of the checked examples. -/
private theorem unknownMessage_noChannel (ci : ChanInfo) :
    ¬ ChannelAt [.recv 0 (.unrecognized 10 []) .ignored, .send (.unimplemented 0), .closed] ci := by
  simp [ChannelAt, unknownMessage_get]

/- States no RFC rule: a fixture or lemma of the checked examples. -/
private theorem unknownMessage_closing (i : Nat) :
    isClosingAt [.recv 0 (.unrecognized 10 []) .ignored, .send (.unimplemented 0), .closed] i = true ↔ i = 2 := by
  rcases i with _ | _ | _ | i <;>
    simp [isClosingAt, isDisconnectSendAt, isDisconnectMsg]

/- States no RFC rule: a fixture or lemma of the checked examples. -/
/-- No KEXINIT is in the run, so strict KEX is off. -/
private theorem unknownMessage_strict :
    strictAt .client [.recv 0 (.unrecognized 10 []) .ignored, .send (.unimplemented 0), .closed] =
      .off := rfl

/- States no RFC rule: a fixture or lemma of the checked examples. -/
private theorem unknownMessage_noViolation (i : Nat) (m : Msg) :
    ¬ StrictViolation .client
      [.recv 0 (.unrecognized 10 []) .ignored, .send (.unimplemented 0), .closed] i m := by
  intro h
  have := h.1
  rw [unknownMessage_strict] at this
  cases this

/- States no RFC rule: a fixture or lemma of the checked examples. -/
/-- One packet has no second packet to share its sequence number. -/
private theorem seqNoWrapOk_singleton (strict : Strict) (ignored : List Nat) (p : Bytes) :
    SeqNoWrapOk strict ignored [p] := by
  intro i j hij hj
  simp only [List.length_singleton] at hj
  omega

attribute [local simp] unknownMessage_get unknownMessage_noChannel unknownMessage_closing
  unknownMessage_strict unknownMessage_noViolation

/- States no RFC rule: a fixture or lemma of the checked examples. -/
private theorem unknownReply_wire (P : Prims) (dir : Dir) :
    SendDirectionOk P dir [] defaultPeerLimits
      [encodeMsg (.unimplemented 0)] unknownReplyPacket := by
  refine ⟨[encodeMsg (.unimplemented 0)], [unknownReplyPacket], [[]], rfl, rfl, rfl, ?_, ?_⟩
  · intro i hi
    have hi : i = 0 := by simpa using hi
    subst i
    refine ⟨EpochState.initial, rfl, rfl, by decide, by decide, ?_⟩
    change SendPacket Framing.initial 35000 0 (encodeMsg (.unimplemented 0)) unknownReplyPacket []
    exact ⟨[0, 0, 0, 0, 0, 0], by decide⟩
  · rfl

/- States no RFC rule: a fixture or lemma of the checked examples. -/
private theorem unknownInput_wire (P : Prims) (dir : Dir) :
    DirectionWire RecvPacketForm P dir [] defaultPeerLimits [[10]] unknownInputPacket [] true := by
  refine ⟨[[10]], [unknownInputPacket], [[]], rfl, rfl, rfl, ?_, ?_⟩
  · intro i hi
    have hi : i = 0 := by simpa using hi
    subst i
    refine ⟨EpochState.initial, rfl, rfl, Or.inl rfl, by decide, ?_⟩
    change RecvPacketForm Framing.initial 35000 0 [10] unknownInputPacket []
    exact ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0, 0], by decide⟩
  · rfl

/- States no RFC rule: a fixture or lemma of the checked examples. -/
/-- The tactic that closes each part of `ConnOk` for the three-event run. -/
local macro "unknown_tac" : tactic => `(tactic| (
  try dsimp only
  try dsimp only [unknownMessageConn, exampleEnv]
  dsimp [GreetingSendValid, ClientGreetingSendValid, Ident.SendValid, exampleIdent,
    PeerIdentOk, RecvLimits, defaultPeerLimits, CapabilitiesOk, sentMsgs,
    unknownMessageRun, Conn.kexOutputs, sendPositions, recvPositions, indexed,
    indexedFrom, isNewkeysMsg, takeSomes, unknownMessage_strict]
  repeat' apply And.intro
  all_goals try exact seqNoWrapOk_singleton _ _ _
  all_goals try dsimp [StrictSendOk, ExtInfoSendOk, IndicatorRoleOk, sentMsgs]
  all_goals try dsimp [RecvMatches, MaySendTraceOk, AuthKeyBlobsSendOk, KexWindowOk,
    BeforeFirstKexOk, DisconnectRule, HandlingOk, UnimplementedTraceOk,
    KexOrderOk, OwnGuessOk, PeerGuessOk, NegotiationFailOk, DhExchangeOk, EcdhExchangeOk,
    GexExchangeOk,
    RandomnessOk, NewkeysReady, HostKeyOffersOk, RecvStopped,
    ServiceUseTraceOk, ClientAuthTraceOk, ClientAuthSigOk,
    GlobalRepliesTraceOk, ChanRepliesTraceOk, OpenRepliesTraceOk,
    ChanSendOk, ChanNumberOk, MaxPacketAdvertTraceOk, ChannelOutcomesOk,
    ProgramOutcomesOk, TerminalTraceOk, GlobalOutcomesOk, ForwardSendOk, X11SendOk,
    ownKexinit, peerKexinit, kexPairMsgs, negAt, sentMsgs, recvSeqMsgs,
    ownWindow, peerWindow, sendPositions, recvPositions, indexed, indexedFrom,
    kexinitOf, isKexinitMsg, isNewkeysMsg, takeSomes,
    kexWindowOk, beforeFirstKexOk, kexAllowed, msgNum, isTransportGeneric,
    Ignorable, isUnrec, isDisconnectMsg, isOpenReply, isDataMsg, advertisedMax,
    MaySendIn, Msg.SendValid, MaySend, GlobalRepliesOk,
    processedMsgs, wantReplyGlobals, globalReplies, unimplementedSent,
    unimplementedOwedSeqs, wrongGuessAt, peerWindow, recvPositions, indexedFrom,
    Conn.dirs, Conn.discardedPackets]
  all_goals try simp_all
  all_goals try rfl
  all_goals try decide
  all_goals try exact unknownReply_wire P _
  all_goals try exact ⟨unknownInputPacket, [], by simp, unknownInput_wire P _⟩
  all_goals try (dsimp [chanRecipient, localNumberOf, kexinitOf]; simp_all)
  all_goals try (intro k; rcases k with _ | k <;> simp_all; rfl)
  all_goals try
    intro n hn
    have hn' : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases hn' with rfl | rfl | rfl | rfl <;> simp_all))

/- States no RFC rule: a fixture or lemma of the checked examples. -/
private theorem unknownMessageConn_greeting (P : Prims) (A : AuthPolicy) :
    let E := exampleEnv P A
    let c := unknownMessageConn
    GreetingSendValid c.side c.ownIdent (identLine exampleIdent) ∧
    PeerIdentOk c.side E.identMode (identLine exampleIdent ++ unknownInputPacket) c.peerIdent
      unknownInputPacket ∧
    (unknownInputPacket = [] → c.recvPayloads = []) ∧
    RecvLimits E.ownLimits ∧ RecvMatches c ∧ CapabilitiesOk E.capabilities c.trace := by
  unknown_tac

/- States no RFC rule: a fixture or lemma of the checked examples. -/
private theorem unknownMessageConn_sends :
    let c := unknownMessageConn
    let t := c.trace
    MaySendTraceOk c.side t ∧ AuthKeyBlobsSendOk t ∧ KexWindowOk (sentMsgs t) ∧
    BeforeFirstKexOk (sentMsgs t) ∧ DisconnectRule t := by
  unknown_tac

/- States no RFC rule: a fixture or lemma of the checked examples. -/
private theorem unknownMessageConn_handling (P : Prims) (A : AuthPolicy) :
    let E := exampleEnv P A
    let c := unknownMessageConn
    let t := c.trace
    HandlingOk E.P c ∧ UnimplementedTraceOk c.side t ∧ KexOrderOk t := by
  refine ⟨?_, ?_, ?_⟩
  · intro i s m h hi
    change unknownMessageRun[i]? = some _ at hi
    rcases (unknownMessage_get i _).1 hi with ⟨rfl, he⟩ | ⟨_, he⟩ | ⟨_, he⟩ <;> cases he
    exact ⟨fun hv => (unknownMessage_noViolation 0 _ hv).elim, Or.inr (Or.inr (Or.inl rfl))⟩
  · intro n hn
    have hn' : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by
      change n ≤ 3 at hn
      omega
    rcases hn' with rfl | rfl | rfl | rfl <;> decide
  · intro k w i s m h hw
    have hk : recvPositions unknownMessageRun isKexinitMsg = [] := rfl
    change ((recvPositions unknownMessageRun isKexinitMsg)[k]?).map _ = _ at hw
    simp [hk] at hw

/- States no RFC rule: a fixture or lemma of the checked examples. -/
private theorem unknownMessageConn_kex (P : Prims) (A : AuthPolicy) :
    let E := exampleEnv P A
    let c := unknownMessageConn
    let t := c.trace
    (∀ k, OwnGuessOk c.side t k ∧ PeerGuessOk c.side t k ∧ NegotiationFailOk c.side t k ∧
      DhExchangeOk E.P c k ∧ EcdhExchangeOk E.P c k ∧ GexExchangeOk E.P c k) ∧
    NewkeysReady E.P c ∧ HostKeyOffersOk c := by
  unknown_tac

/- States no RFC rule: a fixture or lemma of the checked examples. -/
private theorem unknownMessageConn_randomness (P : Prims) (A : AuthPolicy) :
    RandomnessOk (exampleEnv P A).P unknownMessageConn := by
  unknown_tac
  change ∀ k ki, ([] : List KexInit)[k]? = some ki → ki.cookie = P.randomCookie 0 k
  simp

/- States no RFC rule: a fixture or lemma of the checked examples. -/
private theorem unknownMessageConn_wire (P : Prims) (A : AuthPolicy) :
    let E := exampleEnv P A
    let c := unknownMessageConn
    let t := c.trace
    let kexes := c.kexOutputs E.P
    let strict := strictAt c.side t
    SendDirectionOk E.P c.dirs.1 kexes
      ⟨min E.ownSendLimits.payload (E.peerIndicated.getD defaultPeerLimits).payload,
        min E.ownSendLimits.total (E.peerIndicated.getD defaultPeerLimits).total⟩
      ((sentMsgs t).map encodeMsg) unknownReplyPacket strict ∧
    RecvDirectionSound E.P c.dirs.2 kexes E.ownLimits unknownInputPacket c.recvPayloads
      c.discardedPackets strict ∧
    (RecvStopped c ∨
      RecvDirectionComplete E.P c.dirs.2 kexes E.ownLimits unknownInputPacket c.recvPayloads
        c.discardedPackets strict) := by
  exact ⟨unknownReply_wire P _, ⟨unknownInputPacket, [], by simp, unknownInput_wire P _⟩,
    Or.inl (Or.inl ⟨2, rfl⟩)⟩

/- States no RFC rule: a fixture or lemma of the checked examples. -/
private theorem unknownMessageConn_auth (P : Prims) (A : AuthPolicy) :
    let E := exampleEnv P A
    let c := unknownMessageConn
    let t := c.trace
    let kexes := c.kexOutputs E.P
    let sid := (sessionId (kexes.map (·.H))).getD []
    ServiceUseTraceOk c.side t ∧
    (c.side = .server → ServerAuthTraceOk E.P E.auth sid t ∧
      ServerAuthGateOk t (wrongGuessAt c.side t) ∧ BannerTraceOk t ∧
      ServiceTraceOk E.services t ∧ ServerSigAlgsOk E.auth t ∧ PublickeySupportedOk E.auth ∧
      PasswordConvertedOk E) ∧
    (c.side = .client → ClientAuthTraceOk E.multiStep t ∧ ClientAuthSigOk E.P sid t) := by
  unknown_tac

/- States no RFC rule: a fixture or lemma of the checked examples. -/
private theorem unknownMessageConn_channels (P : Prims) (A : AuthPolicy) :
    let E := exampleEnv P A
    let c := unknownMessageConn
    let t := c.trace
    let kexes := c.kexOutputs E.P
    GlobalRepliesTraceOk E.globalSupported t ∧ ChanRepliesTraceOk E.chanSupported t ∧
    OpenRepliesTraceOk E.knownChanType t ∧ ChanSendOk t ∧ ChanNumberOk t ∧
    MaxPacketAdvertTraceOk E.P kexes E.ownLimits c ∧
    ChannelOutcomesOk E.chanSupported E.commandAuthorized t c.chanOutcomes ∧
    ProgramOutcomesOk t c.chanOutcomes ∧ TerminalTraceOk t c.chanOutcomes c.terminalSizes ∧
    GlobalOutcomesOk E.globalSupported E.portAvailable t c.globalOutcomes ∧
    ForwardSendOk E.resolveHost t c.globalOutcomes ∧ X11SendOk t c.chanOutcomes c.x11Origins := by
  unknown_tac

/- States no RFC rule: a fixture or lemma of the checked examples. -/
private theorem unknownMessageConn_seq :
    let c := unknownMessageConn
    let t := c.trace
    let strict := strictAt c.side t
    SeqNoWrapOk strict [] ((sentMsgs t).map encodeMsg) ∧
    SeqNoWrapOk strict c.discardedPackets c.recvPayloads ∧
    StrictSendOk c.side t ∧ ExtInfoSendOk c.side t ∧ IndicatorRoleOk c.side t := by
  unknown_tac

/- States no RFC rule: a fixture or lemma of the checked examples. -/
private theorem unknownMessageConn_ok (P : Prims) (A : AuthPolicy) :
    ConnOk (exampleEnv P A) unknownMessageConn
      (identLine exampleIdent ++ unknownReplyPacket)
      (identLine exampleIdent ++ unknownInputPacket) := by
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := unknownMessageConn_greeting P A
  obtain ⟨s1, s2, s3, s4, s5⟩ := unknownMessageConn_sends
  obtain ⟨s6, s7, s8⟩ := unknownMessageConn_handling P A
  obtain ⟨k1, k2, k3⟩ := unknownMessageConn_kex P A
  obtain ⟨w1, w2, w3⟩ := unknownMessageConn_wire P A
  obtain ⟨a1, a2, a3⟩ := unknownMessageConn_auth P A
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩ := unknownMessageConn_channels P A
  obtain ⟨q1, q2, q3, q4, q5⟩ := unknownMessageConn_seq
  exact ⟨identLine exampleIdent, unknownReplyPacket, unknownInputPacket, rfl, g1, g2, g3, g4, g5, g6,
    s1, s2, s3, s4, s5, s6, s7, s8, k1, unknownMessageConn_randomness P A, k2, k3, w1, w2, w3,
    a1, a2, a3, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, q1, q2, q3, q4, q5,
    fun h => nomatch h⟩

/- States no RFC rule: a fixture or lemma of the checked examples. -/
/-- The finite conversation answers, then closes. It never waits for input:
key exchange begins immediately after the identification (RFC 4253 §4.2,
`initialKexinitObligation`), so a party that has not sent its KEXINIT may not
stop and wait. At the start it may instead close at once. It reads at the
start only, and there any message of RFC 4253 §11 may arrive instead
(`AnyTimeOk`); after another one it closes. -/
private def unknownMessageParty : Party where
  traces := fun t => t <+: unknownMessageRun ∨ t = [.closed] ∨
    ∃ m h, t = [.recv 0 m h] ∨ t = [.recv 0 m h, .closed]
  blocks := fun _ => False

/- States no RFC rule: a fixture or lemma of the checked examples. -/
private theorem unknownMessageParty_traces (t : Trace) (ht : unknownMessageParty.traces t) :
    t = [] ∨ t = [.recv 0 (.unrecognized 10 []) .ignored] ∨
      t = [.recv 0 (.unrecognized 10 []) .ignored, .send (.unimplemented 0)] ∨
      t = unknownMessageRun ∨ t = [.closed] ∨
      ∃ m h, t = [.recv 0 m h] ∨ t = [.recv 0 m h, .closed] := by
  rcases ht with ht | ht | ht
  · have hlen := ht.length_le
    have heq := List.prefix_iff_eq_take.mp ht
    change t = unknownMessageRun.take t.length at heq
    have hlen : t.length ≤ 3 := hlen
    have cases : t.length = 0 ∨ t.length = 1 ∨ t.length = 2 ∨ t.length = 3 := by omega
    rcases cases with h | h | h | h <;> simp [h, unknownMessageRun] at heq <;> subst t <;> simp [unknownMessageRun]
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ht))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ht))))

/- States no RFC rule: a fixture or lemma of the checked examples. -/
private theorem unknownMessageParty_wf : unknownMessageParty.Wf := by
  constructor
  · intro t h; exact h.elim
  · intro t ht hopen
    rcases unknownMessageParty_traces t ht with rfl | rfl | rfl | rfl | rfl | ⟨m, h, rfl | rfl⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inl ⟨.unimplemented 0, Or.inl (by simp [unknownMessageRun])⟩)
    · exact Or.inr (Or.inr (Or.inl (by simp [unknownMessageRun])))
    · simp [NoDisconnect, unknownMessageRun] at hopen
    · simp [NoDisconnect] at hopen
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨m, h, Or.inr rfl⟩)))
    · simp [NoDisconnect] at hopen

/- States no RFC rule: a fixture or lemma of the checked examples. -/
private theorem unknownMessageParty_noRun (r : Nat → Ev) : ¬ Run unknownMessageParty r := by
  intro hr
  rcases unknownMessageParty_traces _ (hr 4) with h | h | h | h | h | ⟨m, hh, h | h⟩ <;>
    have := congrArg List.length h <;> simp [runPrefix, unknownMessageRun] at this

/- States no RFC rule: a fixture or lemma of the checked examples. -/
/-- The party never waits and has no infinite run, so every obligation holds. -/
private theorem unknownMessageParty_obliged (o : Obligation) : Obliged unknownMessageParty o := by
  constructor
  · rintro t ⟨h, _⟩; exact h.elim
  · intro r hr
    exact False.elim (unknownMessageParty_noRun r hr)

/- States no RFC rule: a fixture or lemma of the checked examples. -/
/-- The run sends no KEXINIT, so it is never in a re-exchange. -/
private theorem unknownMessageParty_inFlight (side : Side) : InFlightOk side unknownMessageParty := by
  unfold InFlightOk
  intro t m ht _ _ hk _ _
  exfalso
  rcases unknownMessageParty_traces t ht with rfl | rfl | rfl | rfl | rfl | ⟨m, h, rfl | rfl⟩ <;>
    simp [unknownMessageRun, sendPositions, indexed, indexedFrom, isKexinitMsg] at hk

/- States no RFC rule: a fixture or lemma of the checked examples. -/
/-- It reads only at the start, where it can read any message. -/
private theorem unknownMessageParty_anyTime : AnyTimeOk unknownMessageParty := by
  intro t m _ _ ⟨s, m', h, hr⟩ _ _
  have ht : t = [] := by
    rcases unknownMessageParty_traces _ hr with he | he | he | he | he | ⟨m2, h2, he | he⟩
    · simpa using congrArg List.length he
    · simpa using congrArg List.length he
    · simpa using congrArg List.getLast? he
    · simpa [unknownMessageRun] using congrArg List.getLast? he
    · simpa using congrArg List.getLast? he
    · simpa using congrArg List.length he
    · simpa using congrArg List.getLast? he
  subst ht
  exact ⟨.ignored, Or.inr (Or.inr ⟨m, .ignored, Or.inl rfl⟩)⟩

/- States no RFC rule: a fixture or lemma of the checked examples. -/
private theorem unknownMessageParty_live (P : Prims) (A : AuthPolicy) :
    PartyLive .client P A unknownMessageParty := by
  refine ⟨unknownMessageParty_wf, unknownMessageParty_inFlight .client, ?_⟩
  repeat' first | apply unknownMessageParty_obliged | apply And.intro
  exact unknownMessageParty_anyTime

/- States no RFC rule: a checked example. -/
/-- This run incurs a real response obligation and sends its matching reply
before closure; it does not rely on closure to discharge that obligation. -/
example : (unimplementedObligation .client).owed unknownMessageRun 0 ∧
    (unimplementedObligation .client).met unknownMessageRun 0 := by
  constructor
  · exact ⟨0, 10, [], rfl, by decide, by decide⟩
  · exact ⟨0, 10, [], .ignored, 1, rfl, by decide, rfl⟩


/- States no RFC rule: a checked example. -/
example (P : Prims) (A : AuthPolicy) :
    ConnOk (exampleEnv P A) unknownMessageConn
      (identLine exampleIdent ++ unknownReplyPacket)
      (identLine exampleIdent ++ unknownInputPacket) ∧
    PartyLive .client P A unknownMessageParty ∧
    unknownMessageParty.traces unknownMessageRun :=
  ⟨unknownMessageConn_ok P A, unknownMessageParty_live P A, Or.inl (List.prefix_refl _)⟩

/- States no RFC rule: a fixture or lemma of the checked examples. -/
/-- The local forwarding example cannot be a conforming connection: its
REQUEST_FAILURE precedes NEWKEYS and service establishment. -/
private def prematureServiceConn : Conn :=
  { unknownMessageConn with
    trace := forwardingRun ++ [.closed]
    recvPayloads := [encodeMsg (.globalRequest true (.tcpipForward (nm "localhost") 8080))] }

/- States no RFC rule: a fixture or lemma of the checked examples. -/
private def prematureServiceParty : Party where
  traces := fun t => t <+: prematureServiceConn.trace
  blocks := fun t => t = []

/- States no RFC rule: a checked example. -/
example (P : Prims) (A : AuthPolicy) (sendBytes recvBytes : Bytes) :
    ¬ (ConnOk (exampleEnv P A) prematureServiceConn sendBytes recvBytes ∧
      PartyLive .client P A prematureServiceParty ∧
      prematureServiceParty.traces prematureServiceConn.trace) := by
  rintro ⟨h, _⟩
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hfirst, _⟩
  change false = true at hfirst
  contradiction

end RfcExamples


end Ssh
