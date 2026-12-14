import SshConnection.Part5

namespace Ssh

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

end Ssh
