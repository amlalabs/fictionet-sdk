import SshProtoSpec
import SshProtoSpec.Tail6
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

end Ssh
