import SshConnection.Part1

namespace Ssh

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

end Ssh
