import SshConnection.Part4

namespace Ssh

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

end Ssh
