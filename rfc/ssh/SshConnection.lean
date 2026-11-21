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


/-- RFC 4252 §7, §9 and RFC 4253 §6.6: keys in sent authentication
requests and echoed probes have the format of the named algorithm. -/
def AuthKeyBlobsSendOk (t : Trace) : Prop :=
  ∀ m ∈ sentMsgs t, match m with
    | .userauthRequest _ _ (.publickeyQuery alg key) |
      .userauthRequest _ _ (.publickeySigned alg key _) |
      .userauthRequest _ _ (.hostbased alg key _ _ _) |
      .userauthPkOk alg key => PublicKeyBlobOk alg key
    | _ => True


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

/-- The sequence number of packet i of a direction. RFC 4253 §6.4: "The
sequence_number is initialized to zero for the first packet, and is
incremented after every packet (regardless of whether encryption or MAC is
in use). It is never reset, even if keys/algorithms are renegotiated later.
It wraps around to zero after every 2^32 packets." With strict KEX on (draft
§3.3: "the sequence number used when sending packets MUST be reset to zero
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

/-- KEXINIT, KEXDH_REPLY, NEWKEYS, then two more packets: without strict KEX
the fourth packet has sequence number 3; with it the NEWKEYS still has 2 and
the packets after it 0 and 1. -/
example : seqAt .off [] [[20], [31], [21], [6], [52]] 3 = 3 ∧
    seqAt .on [] [[20], [31], [21], [6], [52]] 2 = 2 ∧
    seqAt .on [] [[20], [31], [21], [6], [52]] 3 = 0 ∧
    seqAt .on [] [[20], [31], [21], [6], [52]] 4 = 1 := by decide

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

/-- Whether a key exchange method needs an encryption-capable or a
signature-capable host key, and what each host key algorithm can do. "It MUST
be possible to determine this from the public key algorithm name." -/
structure AlgCaps where
  kexNeedsEnc : Bytes → Bool
  kexNeedsSig : Bytes → Bool
  hostKeyEnc : Bytes → Bool
  hostKeySig : Bytes → Bool

/-- The capabilities of the names defined in RFC 4253 §6.5, §6.6, RFC 9142
§3.2.2, RFC 8332 §3 and RFC 8709 §4: the three DH methods (`dhGroupOf`) need
a signature-capable host key; ssh-dss, ssh-rsa, pgp-sign-rsa, pgp-sign-dss,
rsa-sha2-256, rsa-sha2-512 and ssh-ed25519 (`signingKeyAlgs`) sign. -/
def rfcCaps : AlgCaps where
  kexNeedsEnc := fun _ => false
  kexNeedsSig := fun n => (dhGroupOf n).isSome
  hostKeyEnc := fun _ => false
  hostKeySig := fun n => decide (n ∈ signingKeyAlgs)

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
algorithm MUST be used in key derivation": the DH method's hash
(`DhGroup.hash`), SHA-1 for both methods of §8.1 and §8.2 and SHA-256 for
"diffie-hellman-group14-sha256" (RFC 9142 §3.2.2, RFC 8268 §3). -/
def kexHashOf (P : Prims) (kex : Bytes) : Option (Bytes → Bytes) :=
  match dhGroupOf kex with
  | some G => some (G.hash.run P)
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
      ∃ s, epochAt P dir kexes (epochIdxExcept ignored payloads i) = some s ∧
        (let same := (List.range i).filter (fun j => epochIdxExcept ignored payloads j = epochIdxExcept ignored payloads i)
         CompressOk P s.comp (pick payloads same) (pick comp same)
           (payloads.getD i []) (comp.getD i [])) ∧
        (allowEmpty = true ∨ payloads.getD i [] ≠ []) ∧ (payloads.getD i []).length ≤ L.payload ∧
        pkt (s.framing P) L.total (seqAt strict ignored payloads i) (comp.getD i []) (unencs.getD i [])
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
    (payloads : List Bytes) (wire : Bytes) (strict : Strict := .off) : Prop :=
  DirectionWire SendPacket P dir kexes peer payloads wire [] false strict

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
      AuthSigVerifies Pr alg key sig (publickeySignedData sid u s alg key) ∧
      SignatureSendValid alg key sig
    | .userauthRequest u s (.hostbased alg key host cuser sig) =>
      AuthSigVerifies Pr alg key sig (hostbasedSignedData sid u s alg key host cuser) ∧
      SignatureSendValid alg key sig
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
     | .other «name» _ => known «name» = true
     | _ => True)
  | .channelOpenFailure r c _ _ =>
    r = sender ∧
    (0xFE000000 ≤ c ∧ c < 0xFF000000 → (chanTypeName t).contains 64 = true) ∧
    (match t with
     | .other «name» _ => known «name» = false → c = SSH_OPEN_UNKNOWN_CHANNEL_TYPE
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
  let dnsName := fun («name» : Bytes) =>
    (if «name».getLast? = some 46 then «name».dropLast else «name»).map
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
  | .host «name» =>
    if numericIpv4 «name» || numericIpv6 «name» then sameAddress address «name»
    else (resolve «name»).any (sameAddress address)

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

/-- RFC 4251 §4.1: "If a host has keys at all, it MUST have at least one key
that uses each REQUIRED public key algorithm (DSS [FIPS-186-2])." RFC 4253
§6.6 marks only "ssh-dss" REQUIRED. -/
def HostKeysHeldOk (c : Conn) : Prop :=
  c.side = .server → (∃ alg key, c.hostKeys alg = some key) →
    ∃ key, c.hostKeys (nm "ssh-dss") = some key ∧ PublicKeyBlobOk (nm "ssh-dss") key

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
  pure ⟨neg, K, exchangeHash (G.hash.run P) c.vC c.vS iC iS kS e f K⟩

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

/-! ## Strict KEX and extension negotiation over a party's trace -/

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

/-- The packets received since the last NEWKEYS received, starting from `n`. -/
def recvSinceNewkeys : Nat → List Ev → Nat
  | n, [] => n
  | _, .recv _ .newkeys _ :: r => recvSinceNewkeys 0 r
  | n, .recv .. :: r => recvSinceNewkeys (n + 1) r
  | n, _ :: r => recvSinceNewkeys n r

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

/-- Strict KEX §3.2: position i is in the initial key exchange of the receive
direction: no NEWKEYS was received before it. -/
def recvInitialKex (t : Trace) (i : Nat) : Bool :=
  (recvPositions (t.take i) isNewkeysMsg).isEmpty

/-- Strict KEX §3.2: what the peer may send in the initial exchange, at
position i after its first KEXINIT at position p. "Permitted messages include
only SSH_MSG_KEXINIT, SSH_MSG_NEWKEYS and the messages specific to each KEX
algorithm", and "any message permitted during KEX only be accepted the
expected number of times".
* The packet after a wrong guess (RFC 4253 §7.1) is a message of the guessed
  method: its number is 30 to 49.
* In a DH exchange: NEWKEYS, and the one DH message of the peer's role
  (`initialKexNumber`), each once; the KEXINIT at p was the one KEXINIT.
* For a method outside this spec: NEWKEYS and its own messages, 30 to 49.
* When negotiation failed there is no exchange and nothing is permitted. -/
def strictPermitted (side : Side) (t : Trace) (p i : Nat) (m : Msg) : Prop :=
  if wrongGuessAt side t i then isKexMethodSpecific (msgNum m) = true
  else match kexCtxOf (negAt side t 0) with
    | some .dh =>
      initialKexNumber (otherSide side) (msgNum m) = true ∧
      ∀ j s' m' h', p ≤ j → j < i → t[j]? = some (Ev.recv s' m' h') →
        wrongGuessAt side t j = false → msgNum m' ≠ msgNum m
    | some .other => m = .newkeys ∨ isKexMethodSpecific (msgNum m) = true
    | none => False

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

/-- Strict KEX §3.2 on the sending side: "the sequence number does not wrap
(by incrementing past 2^32-1) at any time prior to the completion of the
initial KEX phase". This party's first NEWKEYS is among its first 2^32
packets. -/
def StrictSendOk (side : Side) (t : Trace) : Prop :=
  strictAt side t = .on → ((sentMsgs t).takeWhile (fun m => !isNewkeysMsg m)).length < 2 ^ 32

/-- RFC 8308 §2.1: this party offered extension negotiation: the indicator
of its role is in "the SSH_MSG_KEXINIT message sent by the application in
the first key exchange". -/
def ownExtInfo (side : Side) (t : Trace) : Bool :=
  match ownKexinit t 0 with
  | some k => offersExtInfo side k
  | none => false

/-- RFC 8308 §2.1: the peer's first KEXINIT lists the indicator of its role. -/
def peerExtInfo (side : Side) (t : Trace) : Bool :=
  match peerKexinit t 0 with
  | some (_, k) => offersExtInfo (otherSide side) k
  | none => false

/-- RFC 8308 §2.4, in receive order: where the peer's EXT_INFO may come. "If
a client sends SSH_MSG_EXT_INFO, it MUST send it as the next packet following
the client's first SSH_MSG_NEWKEYS message to the server." A server "MAY send
it at zero, one, or both of the following opportunities: As the next packet
following the server's first SSH_MSG_NEWKEYS. ... Immediately preceding the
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

/-- RFC 8308 §2.2: "If a client or server offers "ext-info-c" or "ext-info-s"
respectively, it MUST be prepared to accept an SSH_MSG_EXT_INFO message from
the peer." §2.4: "A client that sent "ext-info-c" MUST accept a server's
SSH_MSG_EXT_INFO at both opportunities". The message received at position i
is the peer's EXT_INFO: number 7 (`SSH_MSG_EXT_INFO`), at a place of §2.4,
at a party that offered the indicator. Anywhere else number 7 is an
unrecognized message (RFC 4253 §11.4). -/
def extInfoRecvAt (side : Side) (t : Trace) (i : Nat) (m : Msg) : Bool :=
  ownExtInfo side t && extInfoRecvPlace side t i &&
    match m with
    | .unrecognized n _ => n == SSH_MSG_EXT_INFO
    | _ => false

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

/-- RFC 8308 §2.3: "A party that received the "ext-info-c" or "ext-info-s"
indicator MAY send the following message"; §2.4 fixes where; §2.3 its format
(`encExtInfo`, `ExtInfoSendValid`). Every message number 7 this party sends
is such an EXT_INFO. -/
def ExtInfoSendOk (side : Side) (t : Trace) : Prop :=
  ∀ (j : Nat) body, t[j]? = some (Ev.send (.unrecognized SSH_MSG_EXT_INFO body)) →
    peerExtInfo side (t.take j) = true ∧ extInfoSendPlace side t j = true ∧
    ∃ exts, body = encExtInfo exts ∧ ExtInfoSendValid exts

/-- RFC 8308 §2.2: "Implementations MUST NOT send an incorrect indicator name
for their role." -/
def IndicatorRoleOk (side : Side) (t : Trace) : Prop :=
  ∀ ki, Msg.kexinit ki ∈ sentMsgs t → extInfoIndicator (otherSide side) ∉ ki.kexAlgs

/-- Whether the peer could have sent `m`, received at position i, under the
rules of this spec as far as this party's trace shows: the role allows it
(`senderOf`); a KEXINIT starts an exchange only when the previous one has
ended on this party's side too (RFC 4253 §9: "Key re-exchange is started by
sending an SSH_MSG_KEXINIT packet when not already doing a key exchange";
§7.3: "Key exchange ends by each side sending an SSH_MSG_NEWKEYS message"; a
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
complete (RFC 4252 §6). The peer's EXT_INFO (`extInfoRecvAt`) is not an
unrecognized message: RFC 8308 §2.2 "MUST be prepared to accept" it. -/
def MustNotProcess (P : Prims) (c : Conn) (i : Nat) (m : Msg) : Prop :=
  (∃ d, m = .ignore d) ∨ (isUnrec m = true ∧ extInfoRecvAt c.side c.trace i m = false) ∨
  wrongGuessAt c.side c.trace i = true ∨
  DhValueBad c.side c.trace i m ∨
  (c.side = .client ∧ ∃ ks f sg, m = .kexdhReply ks f sg ∧ ¬ ClientAcceptsAt P c i ks f sg) ∨
  (c.side = .server ∧ 80 ≤ msgNum m ∧ beforeSuccessAt c.trace i)

/-- When each reason for refusing a received message applies. An
unrecognized message is never refused for its content or state: it is
answered with UNIMPLEMENTED (§11.4). The peer's EXT_INFO whose body is not
in the format of RFC 8308 §2.3 may be refused for its content; §2.5 requires
accepting only "well-formed SSH_MSG_EXT_INFO messages". With strict KEX on,
a message that breaks a rule of the initial exchange is refused
(`StrictViolation`). -/
def RefusalJustified (P : Prims) (c : Conn) (i : Nat) (m : Msg) : Refusal → Prop
  | .kexWindow => peerInKexWindow c.trace i = true ∧ kexAllowed (msgNum m) = false ∧ isUnrec m = false
  | .beforeAuth => c.side = .server ∧ 80 ≤ msgNum m ∧ beforeSuccessAt c.trace i
  | .content => (¬ m.SendValid ∧ isUnrec m = false) ∨
      (extInfoRecvAt c.side c.trace i m = true ∧
        ∃ n body e, m = .unrecognized n body ∧ decodeExtInfo body = .error e)
  | .dhValue => DhValueBad c.side c.trace i m
  | .kexFailed => c.side = .client ∧ ∃ ks f sg, m = .kexdhReply ks f sg ∧ ¬ ClientAcceptsAt P c i ks f sg
  | .outOfState => ¬ PeerConsistent c.side c.trace i m ∧ isUnrec m = false
  | .strictKex => StrictViolation c.side c.trace i m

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

/-- RFC 4253 §6.2-§6.6 require these algorithms, and RFC 9142 §4
(updating RFC 4253) "diffie-hellman-group14-sha256"; RFC 4252 §7
requires publickey authentication. RFC 4253 §8.1 and §8.2 required
"diffie-hellman-group1-sha1" and "diffie-hellman-group14-sha1"; RFC 9142 §4
changes them to SHOULD NOT and MAY ("The diffie-hellman-group14-sha1 key
exchange MAY be implemented"), so neither is required here. Every advertised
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
    DhExchangeOk E.P c k) ∧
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
    ServiceTraceOk E.services t) ∧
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

/-- §11.4 "An implementation MUST respond to all unrecognized messages with an
SSH_MSG_UNIMPLEMENTED message", carrying the "packet sequence number of
rejected message" (`recvSeqNo`). The peer's EXT_INFO (RFC 8308 §2.2,
`extInfoRecvAt`) is not unrecognized and is owed none. -/
def unimplementedObligation (side : Side) : Obligation where
  owed t i := ∃ s n b, t[i]? = some (Ev.recv s (.unrecognized n b) .ignored) ∧
    wrongGuessAt side t i = false ∧ extInfoRecvAt side t i (.unrecognized n b) = false
  met t i := ∃ s n b h k, t[i]? = some (Ev.recv s (.unrecognized n b) h) ∧ i < k ∧
    t[k]? = some (Ev.send (.unimplemented (UInt32.ofNat (recvSeqNo side t i s))))

/-- Strict KEX §3.2: "implementations MUST terminate the connection if they
receive a non-KEX message during the initial key exchange", and likewise for
the other rules of `StrictViolation`; recording the refusal alone is not
enough. -/
def strictKexObligation : Obligation where
  owed t i := ∃ s m, t[i]? = some (Ev.recv s m (.refused .strictKex))
  met t i := ∃ j, i < j ∧ isClosingAt t j = true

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
  Obliged T (authGateObligation side) ∧ Obliged T strictKexObligation ∧
  Obliged T (dhReplyObligation side) ∧ Obliged T (newkeysObligation side) ∧

  Obliged T (serviceObligation side) ∧ Obliged T (authObligation side Pr A) ∧
  Obliged T globalObligation ∧ Obliged T openObligation ∧
  Obliged T chanRequestObligation ∧ Obliged T closeObligation ∧ Obliged T exitStatusObligation


/-- RFC 4254 section 5.1's private channel example permits a private failure
code, while an unknown type still requires the unknown-channel reason. -/
example : OpenReplyOk (fun _ => true) ⟨false, []⟩ 7
      (.other (nm "example_session@example.com") [])
      (.channelOpenFailure 7 0xFE000001 [] []) := by unfold OpenReplyOk; decide
example : ¬ OpenReplyOk (fun _ => false) ⟨false, []⟩ 7
      (.other (nm "example_session@example.com") [])
      (.channelOpenFailure 7 0xFE000001 [] []) := by unfold OpenReplyOk; decide

namespace RfcExamples

/-- RFC 4254 section 4: a local reply-order check, without an established
connection. A forwarding refusal follows its request. -/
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

/-! The following checks cover the complete connection relation. -/

/-- RFC 4253 sections 11.4 and 11.1: answer an unknown transport message,
then close. Both packets use the initial cleartext epoch, before NEWKEYS.
Unlike a connection-service reply, UNIMPLEMENTED is allowed at this stage. -/
private def unknownMessageRun : Trace :=
  [.recv 0 (.unrecognized 10 []) .ignored, .send (.unimplemented 0), .closed]

private def exampleIdent : Ident := ⟨nm "2.0", nm "example", none⟩

private def unknownMessageConn : Conn where
  side := .client
  ownIdent := exampleIdent
  peerIdent := exampleIdent
  hostKeys := fun _ => none
  hostKeyTrusted := fun _ => false
  secrets := []
  trace := unknownMessageRun
  recvPayloads := [[10]]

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

private def unknownReplyPacket : Bytes :=
  unencryptedPacket (encodeMsg (.unimplemented 0)) [0, 0, 0, 0, 0, 0]

private def unknownInputPacket : Bytes :=
  unencryptedPacket [10] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private theorem unknownMessage_get (i : Nat) (e : Ev) :
    [Ev.recv 0 (.unrecognized 10 []) .ignored, .send (.unimplemented 0), .closed][i]? = some e ↔
      (i = 0 ∧ e = .recv 0 (.unrecognized 10 []) .ignored) ∨
      (i = 1 ∧ e = .send (.unimplemented 0)) ∨ (i = 2 ∧ e = .closed) := by
  rcases i with _ | _ | _ | i <;> simp [eq_comm]

private theorem unknownMessage_noChannel (ci : ChanInfo) :
    ¬ ChannelAt [.recv 0 (.unrecognized 10 []) .ignored, .send (.unimplemented 0), .closed] ci := by
  simp [ChannelAt, unknownMessage_get]

private theorem unknownMessage_closing (i : Nat) :
    isClosingAt [.recv 0 (.unrecognized 10 []) .ignored, .send (.unimplemented 0), .closed] i = true ↔ i = 2 := by
  rcases i with _ | _ | _ | i <;>
    simp [isClosingAt, isDisconnectSendAt, isDisconnectMsg]

/-- No KEXINIT is in the run, so strict KEX is off. -/
private theorem unknownMessage_strict :
    strictAt .client [.recv 0 (.unrecognized 10 []) .ignored, .send (.unimplemented 0), .closed] =
      .off := rfl

private theorem unknownMessage_noViolation (i : Nat) (m : Msg) :
    ¬ StrictViolation .client
      [.recv 0 (.unrecognized 10 []) .ignored, .send (.unimplemented 0), .closed] i m := by
  intro h
  have := h.1
  rw [unknownMessage_strict] at this
  cases this

/-- One packet has no second packet to share its sequence number. -/
private theorem seqNoWrapOk_singleton (strict : Strict) (ignored : List Nat) (p : Bytes) :
    SeqNoWrapOk strict ignored [p] := by
  intro i j hij hj
  simp only [List.length_singleton] at hj
  omega

attribute [local simp] unknownMessage_get unknownMessage_noChannel unknownMessage_closing
  unknownMessage_strict unknownMessage_noViolation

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

set_option maxHeartbeats 2000000 in
private theorem unknownMessageConn_ok (P : Prims) (A : AuthPolicy) :
    ConnOk (exampleEnv P A) unknownMessageConn
      (identLine exampleIdent ++ unknownReplyPacket)
      (identLine exampleIdent ++ unknownInputPacket) := by
  unfold ConnOk
  refine ⟨identLine exampleIdent, unknownReplyPacket, unknownInputPacket, rfl, ?_⟩
  dsimp only [unknownMessageConn, exampleEnv]
  dsimp [GreetingSendValid, ClientGreetingSendValid, Ident.SendValid, exampleIdent,
    PeerIdentOk, RecvLimits, defaultPeerLimits, CapabilitiesOk, sentMsgs,
    unknownMessageRun, Conn.kexOutputs, sendPositions, recvPositions, indexed,
    indexedFrom, isNewkeysMsg, takeSomes, unknownMessage_strict]
  repeat' apply And.intro
  all_goals try exact seqNoWrapOk_singleton _ _ _
  all_goals try dsimp [StrictSendOk, ExtInfoSendOk, IndicatorRoleOk, sentMsgs]
  all_goals try dsimp [RecvMatches, MaySendTraceOk, AuthKeyBlobsSendOk, KexWindowOk,
    BeforeFirstKexOk, DisconnectRule, HandlingOk, UnimplementedTraceOk,
    KexOrderOk, OwnGuessOk, PeerGuessOk, NegotiationFailOk, DhExchangeOk,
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
    rcases hn' with rfl | rfl | rfl | rfl <;> simp_all
  change ∀ k ki, ([] : List KexInit)[k]? = some ki → ki.cookie = P.randomCookie 0 k
  simp
  intro server
  cases server

/-- The finite conversation waits initially, answers, then closes. -/
private def unknownMessageParty : Party where
  traces := fun t => t <+: unknownMessageRun
  blocks := fun t => t = []

private theorem unknownMessageParty_wf : unknownMessageParty.Wf := by
  constructor
  · rintro t rfl
    exact ⟨by simp [unknownMessageParty], 0, .unrecognized 10 [], .ignored,
      by simp [unknownMessageParty, unknownMessageRun]⟩
  · intro t ht hopen
    have hlen := ht.length_le
    have heq := List.prefix_iff_eq_take.mp ht
    change t = unknownMessageRun.take t.length at heq
    have hlen : t.length ≤ 3 := hlen
    have cases : t.length = 0 ∨ t.length = 1 ∨ t.length = 2 ∨ t.length = 3 := by omega
    rcases cases with h | h | h | h <;> simp [h, unknownMessageRun] at heq
    · subst t; exact Or.inl rfl
    · subst t; exact Or.inr (Or.inl ⟨.unimplemented 0,
        by simp [unknownMessageParty, unknownMessageRun]⟩)
    · subst t; exact Or.inr (Or.inr (by simp [unknownMessageParty, unknownMessageRun]))
    · subst t; simp [NoDisconnect] at hopen

private theorem unknownMessageParty_noRun (r : Nat → Ev) : ¬ Run unknownMessageParty r := by
  intro hr
  have hlen := (hr 4).length_le
  simp [runPrefix, unknownMessageRun] at hlen

private theorem unknownMessageParty_obliged (o : Obligation)
    (h : ∀ i, ¬ o.owed [] i) : Obliged unknownMessageParty o := by
  constructor
  · rintro t ⟨rfl, _⟩ i hi
    exact False.elim (h i hi)
  · intro r hr
    exact False.elim (unknownMessageParty_noRun r hr)

private theorem unknownMessageParty_live (P : Prims) (A : AuthPolicy) :
    PartyLive .client P A unknownMessageParty := by
  refine ⟨unknownMessageParty_wf, ?_⟩
  repeat' first | apply unknownMessageParty_obliged | apply And.intro
  all_goals dsimp [unimplementedObligation, kexinitObligation, guessedPacketObligation,
    negotiationObligation, dhInitObligation, authGateObligation, dhReplyObligation,
    newkeysObligation, serviceObligation, authObligation, globalObligation,
    openObligation, chanRequestObligation, closeObligation, exitStatusObligation,
    strictKexObligation,
    pairKnownAt, ownWindow, peerWindow, sendPositions, recvPositions,
    indexed, indexedFrom, dhDoneAt, ChanOpenAt, ChannelAt]
  all_goals simp

/-- This run incurs a real response obligation and sends its matching reply
before closure; it does not rely on closure to discharge that obligation. -/
example : (unimplementedObligation .client).owed unknownMessageRun 0 ∧
    (unimplementedObligation .client).met unknownMessageRun 0 := by
  constructor
  · exact ⟨0, 10, [], rfl, by decide, by decide⟩
  · exact ⟨0, 10, [], .ignored, 1, rfl, by decide, rfl⟩


example (P : Prims) (A : AuthPolicy) :
    ConnOk (exampleEnv P A) unknownMessageConn
      (identLine exampleIdent ++ unknownReplyPacket)
      (identLine exampleIdent ++ unknownInputPacket) ∧
    PartyLive .client P A unknownMessageParty ∧
    unknownMessageParty.traces unknownMessageRun :=
  ⟨unknownMessageConn_ok P A, unknownMessageParty_live P A, by simp [unknownMessageParty]⟩

/-- The local forwarding example cannot be a conforming connection: its
REQUEST_FAILURE precedes NEWKEYS and service establishment. -/
private def prematureServiceConn : Conn :=
  { unknownMessageConn with
    trace := forwardingRun ++ [.closed]
    recvPayloads := [encodeMsg (.globalRequest true (.tcpipForward (nm "localhost") 8080))] }

private def prematureServiceParty : Party where
  traces := fun t => t <+: prematureServiceConn.trace
  blocks := fun t => t = []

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
