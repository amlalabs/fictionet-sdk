import SshProtoSpec.Tail2

namespace Ssh

/- RFC text (verbatim):
RFC 5656 4:
     The exchange hash H is computed as the hash of the concatenation of
     the following.

        string   V_C, client's identification string (CR and LF excluded)
        string   V_S, server's identification string (CR and LF excluded)
        string   I_C, payload of the client's SSH_MSG_KEXINIT
        string   I_S, payload of the server's SSH_MSG_KEXINIT
        string   K_S, server's public host key
        string   Q_C, client's ephemeral public key octet string
        string   Q_S, server's ephemeral public key octet string
        mpint    K,   shared secret

RFC 8731 3:
     The protocol flow, the SSH_MSG_KEX_ECDH_INIT and
     SSH_MSG_KEX_ECDH_REPLY messages, and the structure of the exchange
     hash are identical to Section 4 of [RFC5656].
-/
def ecdhExchangeHashInput (vC vS iC iS kS qC qS : Bytes) (K : Int) : Bytes :=
  encStr vC ++ encStr vS ++ encStr iC ++ encStr iS ++ encStr kS ++
  encStr qC ++ encStr qS ++ encMpint K

/- RFC text (verbatim): the RFC 5656 4 exchange hash above
`ecdhExchangeHashInput`; V_C and V_S are the identification strings "CR and
LF excluded". -/
def ecdhExchangeHash (hash : Bytes → Bytes) (vC vS : Ident) (iC iS kS qC qS : Bytes) (K : Int) :
    Bytes :=
  hash (ecdhExchangeHashInput (identBody vC) (identBody vS) iC iS kS qC qS K)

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
     The client sends:

        byte     SSH_MSG_KEX_ECDH_INIT
        string   Q_C, client's ephemeral public key octet string
-/
/-- The client's ephemeral key pair: private key d, and Q_C the encoding of
its public key. -/
def ClientEcdhOk (P : Prims) (C : EcdhCurve) (d : Nat) (qC : Bytes) : Prop :=
  ecdhPrivateOk P C d ∧ P.ecdhPublicOk C d qC = true

/- RFC text (verbatim):
RFC 5656 4:
     The server responds with:

        byte     SSH_MSG_KEX_ECDH_REPLY
        string   K_S, server's public host key
        string   Q_S, server's ephemeral public key octet string
        string   the signature on the exchange hash

RFC 5656 4:
     The Elliptic Curve Diffie-Hellman (ECDH) key exchange method
     generates a shared secret from an ephemeral local elliptic curve
     private key and ephemeral remote elliptic curve public key.  This key
     exchange method provides explicit server authentication as defined in
     [RFC4253] using a signature on the exchange hash.  Every compliant
     SSH ECC implementation MUST implement ECDH key exchange.

RFC 4253 8:
     The signature algorithm MUST be applied over H, not the original
     data.  Most signature algorithms include hashing and additional
     padding (e.g., "ssh-dss" specifies SHA-1 hashing).  In that case, the
     data is first hashed with HASH to compute H, and H is then hashed
     with SHA-1 as part of the signing operation.
-/
/-- The server's KEX_ECDH_REPLY to Q_C, with its ephemeral private key d:
Q_C passed validation and gives a shared secret K (RFC 5656 §4: "Verify
received key is valid", "Compute shared secret"); K_S is its host key for the negotiated
algorithm; Q_S encodes the public key of d; the signature is on
H = hash(V_C || V_S || I_C || I_S || K_S || Q_C || Q_S || K), at the length
RFC 8332 §3 requires. -/
def ServerEcdhReplyOk (P : Prims) (C : EcdhCurve) (vC vS : Ident) (iC iS : Bytes)
    (hostKeyAlg ownHostKey qC : Bytes) (d : Nat) : Msg → Prop
  | .kexEcdhReply kS qS sig =>
    kS = ownHostKey ∧ ecdhPrivateOk P C d ∧ P.ecdhPublicOk C d qS = true ∧
    SignatureSendValid hostKeyAlg kS sig ∧
    ∃ K, ecdhSecret P C d qC = some K ∧
      SignatureSendOk P hostKeyAlg kS sig (ecdhExchangeHash C.hash.run vC vS iC iS kS qC qS K)
  | _ => False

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
        *  It is RECOMMENDED that the client verify that the host key sent
           is the server's host key (for example, using a local database).
           The client MAY accept the host key without verification, but
           doing so will render the protocol insecure against active
           attacks; see the discussion in Section 4.1 of [RFC4251].
-/
/-- The client accepts a KEX_ECDH_REPLY (K_S, Q_S, signature) for its
private key d and Q_C: Q_S passes validation and gives a shared secret K,
the host key is accepted (`hostKeyTrusted`, the client's verification or
its choice to accept without it), and the signature verifies on H. -/
def ClientAcceptsEcdhReply (P : Prims) (hostKeyTrusted : Bytes → Bool) (C : EcdhCurve)
    (vC vS : Ident) (iC iS hostKeyAlg : Bytes) (d : Nat) (qC kS qS sig : Bytes) : Prop :=
  hostKeyTrusted kS = true ∧
  ∃ K, ecdhSecret P C d qS = some K ∧
    SignatureVerifies P hostKeyAlg kS sig (ecdhExchangeHash C.hash.run vC vS iC iS kS qC qS K)

/- States no RFC rule: checks of `ecdhCurveOf` and of the X25519 length rule. -/
example : ecdhCurveOf (nm "curve25519-sha256") = some .curve25519 ∧
    ecdhCurveOf (nm "ecdh-sha2-nistp384") = some .nistp384 ∧
    ecdhCurveOf (nm "curve25519-sha256@libssh.org") = none := by decide
example (P : Prims) : ecdhKeyValid P .curve25519 (List.replicate 31 1) = false := rfl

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

   Each key exchange method specifies a hash function that is used in
   the key exchange.  The same hash algorithm MUST be used in key
   derivation.  Here, we'll call it HASH.

   o  Initial IV client to server: HASH(K || H || "A" || session_id)
      (Here K is encoded as mpint and "A" as byte and session_id as raw
      data.  "A" means the single character A, ASCII 65).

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
/-- Kn+1 = HASH(K || H || K1 || ... || Kn), "K is encoded as mpint". -/
def extendKey (hash : Bytes → Bytes) (K : Int) (H : Bytes) (need : Nat) : Nat → Bytes → Bytes
  | 0, acc => acc
  | fuel + 1, acc =>
    if need ≤ acc.length then acc
    else extendKey hash K H need fuel (acc ++ hash (encMpint K ++ H ++ acc))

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

   Each key exchange method specifies a hash function that is used in
   the key exchange.  The same hash algorithm MUST be used in key
   derivation.  Here, we'll call it HASH.

   o  Initial IV client to server: HASH(K || H || "A" || session_id)
      (Here K is encoded as mpint and "A" as byte and session_id as raw
      data.  "A" means the single character A, ASCII 65).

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
/-- K1 = HASH(K || H || X || session_id), "K is encoded as mpint and 'A' as
byte and session_id as raw data"; "Key data MUST be taken from the beginning
of the hash output." -/
def deriveKey (hash : Bytes → Bytes) (K : Int) (H : Bytes) (X : UInt8) (sid : Bytes) (need : Nat) : Bytes :=
  (extendKey hash K H need need (hash (encMpint K ++ H ++ [X] ++ sid))).take need

/- RFC text (verbatim):
RFC 4253 7.2:
   o  Initial IV client to server: HASH(K || H || "A" || session_id)
-/
/-- The six keys: "A" IV c→s, "B" IV s→c, "C" key c→s, "D" key s→c, "E"
integrity c→s, "F" integrity s→c. -/
def ivC2S := (65 : UInt8)
/- RFC text (verbatim):
RFC 4253 7.2:
   o  Initial IV server to client: HASH(K || H || "B" || session_id)
-/
def ivS2C := (66 : UInt8)
/- RFC text (verbatim):
RFC 4253 7.2:
   o  Encryption key client to server: HASH(K || H || "C" || session_id)
-/
def encKeyC2S := (67 : UInt8)
/- RFC text (verbatim):
RFC 4253 7.2:
   o  Encryption key server to client: HASH(K || H || "D" || session_id)
-/
def encKeyS2C := (68 : UInt8)
/- RFC text (verbatim):
RFC 4253 7.2:
   o  Integrity key client to server: HASH(K || H || "E" || session_id)
-/
def macKeyC2S := (69 : UInt8)
/- RFC text (verbatim):
RFC 4253 7.2:
   o  Integrity key server to client: HASH(K || H || "F" || session_id)
-/
def macKeyS2C := (70 : UInt8)

/-! ## RFC 4253 §6.2-§6.4, §7.2, §7.3: algorithms, keys and key epochs -/

/- RFC text (verbatim):
RFC 4253 6.3:
   An encryption algorithm and a key will be negotiated during the key
   exchange.  When encryption is in effect, the packet length, padding
   length, payload, and padding fields of each packet MUST be encrypted
   with the given algorithm.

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

   The "3des-cbc" cipher is three-key triple-DES (encrypt-decrypt-
   encrypt), where the first 8 bytes of the key are used for the first
   encryption, the next 8 bytes for the decryption, and the following 8
   bytes for the final encryption.  This requires 24 bytes of key data
   (of which 168 bits are actually used).  To implement CBC mode, outer
   chaining MUST be used (i.e., there is only one initialization
   vector).  This is a block cipher with 8-byte blocks.  This algorithm
   is defined in [FIPS-46-3].  Note that since this algorithm only has
   an effective key length of 112 bits ([SCHNEIER]), it does not meet
   the specifications that SSH encryption algorithms should use keys of
   128 bits or more.  However, this algorithm is still REQUIRED for
   historical reasons; essentially, all known implementations at the
   time of this writing support this algorithm, and it is commonly used
   because it is the fundamental interoperable algorithm.  At some
   future time, it is expected that another algorithm, one with better
   strength, will become so prevalent and ubiquitous that the use of
   "3des-cbc" will be deprecated by another STANDARDS ACTION.

   The "blowfish-cbc" cipher is Blowfish in CBC mode, with 128-bit keys
   [SCHNEIER].  This is a block cipher with 8-byte blocks.

   The "twofish-cbc" or "twofish256-cbc" cipher is Twofish in CBC mode,
   with 256-bit keys as described [TWOFISH].  This is a block cipher
   with 16-byte blocks.

   The "twofish192-cbc" cipher is the same as above, but with a 192-bit
   key.

   The "twofish128-cbc" cipher is the same as above, but with a 128-bit
   key.

   The "aes256-cbc" cipher is AES (Advanced Encryption Standard)
   [FIPS-197], in CBC mode.  This version uses a 256-bit key.

   The "aes192-cbc" cipher is the same as above, but with a 192-bit key.

   The "aes128-cbc" cipher is the same as above, but with a 128-bit key.

   The "serpent256-cbc" cipher in CBC mode, with a 256-bit key as
   described in the Serpent AES submission.

   The "serpent192-cbc" cipher is the same as above, but with a 192-bit
   key.

   The "serpent128-cbc" cipher is the same as above, but with a 128-bit
   key.

   The "arcfour" cipher is the Arcfour stream cipher with 128-bit keys.
   The Arcfour cipher is believed to be compatible with the RC4 cipher
   [SCHNEIER].  Arcfour (and RC4) has problems with weak keys, and
   should be used with caution.

   The "idea-cbc" cipher is the IDEA cipher in CBC mode [SCHNEIER].

   The "cast128-cbc" cipher is the CAST-128 cipher in CBC mode with a
   128-bit key [RFC2144].

   The "none" algorithm specifies that no encryption is to be done.
   Note that this method provides no confidentiality protection, and it
   is NOT RECOMMENDED.  Some functionality (e.g., password
   authentication) may be disabled for security reasons if this cipher
   is chosen.

RFC 4344 4:
   This document describes the following new methods:

   The label <cipher>-ctr indicates that the block cipher <cipher> is to
   be used in "stateful-decryption counter" (SDCTR) mode.  Let L be the
   block length of <cipher> in bits.  In stateful-decryption counter
   mode, both the sender and the receiver maintain an internal L-bit
   counter X.  The initial value of X should be the initial IV (as
   computed in Section 7.2 of [RFC4253]) interpreted as an L-bit
   unsigned integer in network-byte-order.  If X=(2**L)-1, then
   "increment X" has the traditional semantics of "set X to 0."  We use
   the notation <X> to mean "convert X to an L-bit string in network-
   byte-order."  Naturally, implementations may differ in how the
   internal value X is stored.  For example, implementations may store X
   as multiple unsigned 32-bit counters.

   To encrypt a packet P=P1||P2||...||Pn (where P1, P2, ..., Pn are each
   blocks of length L), the encryptor first encrypts <X> with <cipher>
   to obtain a block B1.  The block B1 is then XORed with P1 to generate
   the ciphertext block C1.  The counter X is then incremented, and the
   process is repeated for each subsequent block in order to generate
   the entire ciphertext C=C1||C2||...||Cn corresponding to the packet
   P.  Note that the counter X is not included in the ciphertext.  Also
   note that the keystream can be pre-computed and that encryption is
   parallelizable.

   To decrypt a ciphertext C=C1||C2||...||Cn, the decryptor (who also
   maintains its own copy of X) first encrypts its copy of <X> with
   <cipher> to generate a block B1 and then XORs B1 to C1 to get P1.
   The decryptor then increments its copy of the counter X and repeats
   the above process for each block to obtain the plaintext packet
   P=P1||P2||...||Pn.  As before, the keystream can be pre-computed, and
   decryption is parallelizable.

   The "aes128-ctr" method uses AES (the Advanced Encryption Standard,
   formerly Rijndael) with 128-bit keys [AES].  The block size is 16
   bytes.

   The "aes192-ctr" method uses AES with 192-bit keys.

   The "aes256-ctr" method uses AES with 256-bit keys.

   The "3des-ctr" method uses three-key triple-DES (encrypt-decrypt-
   encrypt), where the first 8 bytes of the key are used for the first
   encryption, the next 8 bytes for the decryption, and the following 8
   bytes for the final encryption.  This requires 24 bytes of key data
   (of which 168 bits are actually used).  The block size is 8 bytes.
   This algorithm is defined in [DES].

   The "blowfish-ctr" method uses Blowfish with 256-bit keys [SCHNEIER].
   The block size is 8 bytes.  (Note that "blowfish-cbc" from [RFC4253]
   uses 128-bit keys.)

   The "twofish128-ctr" method uses Twofish with 128-bit keys [TWOFISH].
   The block size is 16 bytes.

   The "twofish192-ctr" method uses Twofish with 192-bit keys.

   The "twofish256-ctr" method uses Twofish with 256-bit keys.

   The "serpent128-ctr" method uses the Serpent block cipher [SERPENT]
   with 128-bit keys.  The block size is 16 bytes.

   The "serpent192-ctr" method uses Serpent with 192-bit keys.

   The "serpent256-ctr" method uses Serpent with 256-bit keys.

   The "idea-ctr" method uses the IDEA cipher [SCHNEIER].  The block
   size is 8 bytes.

   The "cast128-ctr" method uses the CAST-128 cipher with 128-bit keys
   [RFC2144].  The block size is 8 bytes.
-/
/-- §6.3 ciphers. `cbc b keyLen` is block algorithm `b` in CBC mode with a
`keyLen`-byte key. -/
inductive CipherAlg where
  | none
  | des3Cbc
  | cbc (b : BlockAlg) (keyLen : Nat)
  | arcfour
  /-- RFC 4344 §4: "The label <cipher>-ctr indicates that the block cipher
  <cipher> is to be used in "stateful-decryption counter" (SDCTR) mode." -/
  | ctr (b : BlockAlg) (keyLen : Nat)
  /-- RFC 4344 §4: "The "3des-ctr" method uses three-key triple-DES
  (encrypt-decrypt-encrypt), where the first 8 bytes of the key are used for
  the first encryption, the next 8 bytes for the decryption, and the
  following 8 bytes for the final encryption.  This requires 24 bytes of key
  data (of which 168 bits are actually used).  The block size is 8 bytes." -/
  | des3Ctr
  deriving DecidableEq, Repr

/- RFC 4344 §4, verbatim:
     aes128-ctr       RECOMMENDED       AES (Rijndael) in SDCTR mode,
                                        with 128-bit key
     aes192-ctr       RECOMMENDED       AES with 192-bit key
     aes256-ctr       RECOMMENDED       AES with 256-bit key
     3des-ctr         RECOMMENDED       Three-key 3DES in SDCTR mode
     blowfish-ctr     OPTIONAL          Blowfish in SDCTR mode
     twofish128-ctr   OPTIONAL          Twofish in SDCTR mode,
                                        with 128-bit key
     twofish192-ctr   OPTIONAL          Twofish with 192-bit key
     twofish256-ctr   OPTIONAL          Twofish with 256-bit key
     serpent128-ctr   OPTIONAL          Serpent in SDCTR mode, with
                                        128-bit key
     serpent192-ctr   OPTIONAL          Serpent with 192-bit key
     serpent256-ctr   OPTIONAL          Serpent with 256-bit key
     idea-ctr         OPTIONAL          IDEA in SDCTR mode
     cast128-ctr      OPTIONAL          CAST-128 in SDCTR mode,
                                        with 128-bit key

   The "aes128-ctr" method uses AES (the Advanced Encryption Standard,
   formerly Rijndael) with 128-bit keys [AES].  The block size is 16
   bytes.

   The "blowfish-ctr" method uses Blowfish with 256-bit keys [SCHNEIER].
   The block size is 8 bytes.  (Note that "blowfish-cbc" from [RFC4253]
   uses 128-bit keys.)
-/
/- IDEA's key is 128 bits by its definition. -/
/- RFC text (verbatim):
RFC 4344 4:
   This document describes the following new methods:

   The label <cipher>-ctr indicates that the block cipher <cipher> is to
   be used in "stateful-decryption counter" (SDCTR) mode.  Let L be the
   block length of <cipher> in bits.  In stateful-decryption counter
   mode, both the sender and the receiver maintain an internal L-bit
   counter X.  The initial value of X should be the initial IV (as
   computed in Section 7.2 of [RFC4253]) interpreted as an L-bit
   unsigned integer in network-byte-order.  If X=(2**L)-1, then
   "increment X" has the traditional semantics of "set X to 0."  We use
   the notation <X> to mean "convert X to an L-bit string in network-
   byte-order."  Naturally, implementations may differ in how the
   internal value X is stored.  For example, implementations may store X
   as multiple unsigned 32-bit counters.

   To encrypt a packet P=P1||P2||...||Pn (where P1, P2, ..., Pn are each
   blocks of length L), the encryptor first encrypts <X> with <cipher>
   to obtain a block B1.  The block B1 is then XORed with P1 to generate
   the ciphertext block C1.  The counter X is then incremented, and the
   process is repeated for each subsequent block in order to generate
   the entire ciphertext C=C1||C2||...||Cn corresponding to the packet
   P.  Note that the counter X is not included in the ciphertext.  Also
   note that the keystream can be pre-computed and that encryption is
   parallelizable.

   To decrypt a ciphertext C=C1||C2||...||Cn, the decryptor (who also
   maintains its own copy of X) first encrypts its copy of <X> with
   <cipher> to generate a block B1 and then XORs B1 to C1 to get P1.
   The decryptor then increments its copy of the counter X and repeats
   the above process for each block to obtain the plaintext packet
   P=P1||P2||...||Pn.  As before, the keystream can be pre-computed, and
   decryption is parallelizable.

   The "aes128-ctr" method uses AES (the Advanced Encryption Standard,
   formerly Rijndael) with 128-bit keys [AES].  The block size is 16
   bytes.

   The "aes192-ctr" method uses AES with 192-bit keys.

   The "aes256-ctr" method uses AES with 256-bit keys.

   The "3des-ctr" method uses three-key triple-DES (encrypt-decrypt-
   encrypt), where the first 8 bytes of the key are used for the first
   encryption, the next 8 bytes for the decryption, and the following 8
   bytes for the final encryption.  This requires 24 bytes of key data
   (of which 168 bits are actually used).  The block size is 8 bytes.
   This algorithm is defined in [DES].

   The "blowfish-ctr" method uses Blowfish with 256-bit keys [SCHNEIER].
   The block size is 8 bytes.  (Note that "blowfish-cbc" from [RFC4253]
   uses 128-bit keys.)

   The "twofish128-ctr" method uses Twofish with 128-bit keys [TWOFISH].
   The block size is 16 bytes.

   The "twofish192-ctr" method uses Twofish with 192-bit keys.

   The "twofish256-ctr" method uses Twofish with 256-bit keys.

   The "serpent128-ctr" method uses the Serpent block cipher [SERPENT]
   with 128-bit keys.  The block size is 16 bytes.

   The "serpent192-ctr" method uses Serpent with 192-bit keys.

   The "serpent256-ctr" method uses Serpent with 256-bit keys.

   The "idea-ctr" method uses the IDEA cipher [SCHNEIER].  The block
   size is 8 bytes.

   The "cast128-ctr" method uses the CAST-128 cipher with 128-bit keys
   [RFC2144].  The block size is 8 bytes.
-/
/-- RFC 4344 §4: the SDCTR cipher names and their key lengths in bytes. -/
def ctrAlgOf (n : Bytes) : Option CipherAlg :=
  if n = nm "aes128-ctr" then some (.ctr .aes 16)
  else if n = nm "aes192-ctr" then some (.ctr .aes 24)
  else if n = nm "aes256-ctr" then some (.ctr .aes 32)
  else if n = nm "3des-ctr" then some .des3Ctr
  else if n = nm "blowfish-ctr" then some (.ctr .blowfish 32)
  else if n = nm "twofish128-ctr" then some (.ctr .twofish 16)
  else if n = nm "twofish192-ctr" then some (.ctr .twofish 24)
  else if n = nm "twofish256-ctr" then some (.ctr .twofish 32)
  else if n = nm "serpent128-ctr" then some (.ctr .serpent 16)
  else if n = nm "serpent192-ctr" then some (.ctr .serpent 24)
  else if n = nm "serpent256-ctr" then some (.ctr .serpent 32)
  else if n = nm "idea-ctr" then some (.ctr .idea 16)
  else if n = nm "cast128-ctr" then some (.ctr .cast128 16)
  else none

/- RFC text (verbatim):
RFC 4253 6.3:
   An encryption algorithm and a key will be negotiated during the key
   exchange.  When encryption is in effect, the packet length, padding
   length, payload, and padding fields of each packet MUST be encrypted
   with the given algorithm.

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

   The "3des-cbc" cipher is three-key triple-DES (encrypt-decrypt-
   encrypt), where the first 8 bytes of the key are used for the first
   encryption, the next 8 bytes for the decryption, and the following 8
   bytes for the final encryption.  This requires 24 bytes of key data
   (of which 168 bits are actually used).  To implement CBC mode, outer
   chaining MUST be used (i.e., there is only one initialization
   vector).  This is a block cipher with 8-byte blocks.  This algorithm
   is defined in [FIPS-46-3].  Note that since this algorithm only has
   an effective key length of 112 bits ([SCHNEIER]), it does not meet
   the specifications that SSH encryption algorithms should use keys of
   128 bits or more.  However, this algorithm is still REQUIRED for
   historical reasons; essentially, all known implementations at the
   time of this writing support this algorithm, and it is commonly used
   because it is the fundamental interoperable algorithm.  At some
   future time, it is expected that another algorithm, one with better
   strength, will become so prevalent and ubiquitous that the use of
   "3des-cbc" will be deprecated by another STANDARDS ACTION.

   The "blowfish-cbc" cipher is Blowfish in CBC mode, with 128-bit keys
   [SCHNEIER].  This is a block cipher with 8-byte blocks.

   The "twofish-cbc" or "twofish256-cbc" cipher is Twofish in CBC mode,
   with 256-bit keys as described [TWOFISH].  This is a block cipher
   with 16-byte blocks.

   The "twofish192-cbc" cipher is the same as above, but with a 192-bit
   key.

   The "twofish128-cbc" cipher is the same as above, but with a 128-bit
   key.

   The "aes256-cbc" cipher is AES (Advanced Encryption Standard)
   [FIPS-197], in CBC mode.  This version uses a 256-bit key.

   The "aes192-cbc" cipher is the same as above, but with a 192-bit key.

   The "aes128-cbc" cipher is the same as above, but with a 128-bit key.

   The "serpent256-cbc" cipher in CBC mode, with a 256-bit key as
   described in the Serpent AES submission.

   The "serpent192-cbc" cipher is the same as above, but with a 192-bit
   key.

   The "serpent128-cbc" cipher is the same as above, but with a 128-bit
   key.

   The "arcfour" cipher is the Arcfour stream cipher with 128-bit keys.
   The Arcfour cipher is believed to be compatible with the RC4 cipher
   [SCHNEIER].  Arcfour (and RC4) has problems with weak keys, and
   should be used with caution.

   The "idea-cbc" cipher is the IDEA cipher in CBC mode [SCHNEIER].

   The "cast128-cbc" cipher is the CAST-128 cipher in CBC mode with a
   128-bit key [RFC2144].

   The "none" algorithm specifies that no encryption is to be done.
   Note that this method provides no confidentiality protection, and it
   is NOT RECOMMENDED.  Some functionality (e.g., password
   authentication) may be disabled for security reasons if this cipher
   is chosen.

RFC 4344 4:
   This document describes the following new methods:

   The label <cipher>-ctr indicates that the block cipher <cipher> is to
   be used in "stateful-decryption counter" (SDCTR) mode.  Let L be the
   block length of <cipher> in bits.  In stateful-decryption counter
   mode, both the sender and the receiver maintain an internal L-bit
   counter X.  The initial value of X should be the initial IV (as
   computed in Section 7.2 of [RFC4253]) interpreted as an L-bit
   unsigned integer in network-byte-order.  If X=(2**L)-1, then
   "increment X" has the traditional semantics of "set X to 0."  We use
   the notation <X> to mean "convert X to an L-bit string in network-
   byte-order."  Naturally, implementations may differ in how the
   internal value X is stored.  For example, implementations may store X
   as multiple unsigned 32-bit counters.

   To encrypt a packet P=P1||P2||...||Pn (where P1, P2, ..., Pn are each
   blocks of length L), the encryptor first encrypts <X> with <cipher>
   to obtain a block B1.  The block B1 is then XORed with P1 to generate
   the ciphertext block C1.  The counter X is then incremented, and the
   process is repeated for each subsequent block in order to generate
   the entire ciphertext C=C1||C2||...||Cn corresponding to the packet
   P.  Note that the counter X is not included in the ciphertext.  Also
   note that the keystream can be pre-computed and that encryption is
   parallelizable.

   To decrypt a ciphertext C=C1||C2||...||Cn, the decryptor (who also
   maintains its own copy of X) first encrypts its copy of <X> with
   <cipher> to generate a block B1 and then XORs B1 to C1 to get P1.
   The decryptor then increments its copy of the counter X and repeats
   the above process for each block to obtain the plaintext packet
   P=P1||P2||...||Pn.  As before, the keystream can be pre-computed, and
   decryption is parallelizable.

   The "aes128-ctr" method uses AES (the Advanced Encryption Standard,
   formerly Rijndael) with 128-bit keys [AES].  The block size is 16
   bytes.

   The "aes192-ctr" method uses AES with 192-bit keys.

   The "aes256-ctr" method uses AES with 256-bit keys.

   The "3des-ctr" method uses three-key triple-DES (encrypt-decrypt-
   encrypt), where the first 8 bytes of the key are used for the first
   encryption, the next 8 bytes for the decryption, and the following 8
   bytes for the final encryption.  This requires 24 bytes of key data
   (of which 168 bits are actually used).  The block size is 8 bytes.
   This algorithm is defined in [DES].

   The "blowfish-ctr" method uses Blowfish with 256-bit keys [SCHNEIER].
   The block size is 8 bytes.  (Note that "blowfish-cbc" from [RFC4253]
   uses 128-bit keys.)

   The "twofish128-ctr" method uses Twofish with 128-bit keys [TWOFISH].
   The block size is 16 bytes.

   The "twofish192-ctr" method uses Twofish with 192-bit keys.

   The "twofish256-ctr" method uses Twofish with 256-bit keys.

   The "serpent128-ctr" method uses the Serpent block cipher [SERPENT]
   with 128-bit keys.  The block size is 16 bytes.

   The "serpent192-ctr" method uses Serpent with 192-bit keys.

   The "serpent256-ctr" method uses Serpent with 256-bit keys.

   The "idea-ctr" method uses the IDEA cipher [SCHNEIER].  The block
   size is 8 bytes.

   The "cast128-ctr" method uses the CAST-128 cipher with 128-bit keys
   [RFC2144].  The block size is 8 bytes.
-/
/-- §6.3 cipher names. Key lengths: "This requires 24 bytes of key data"
(3des-cbc); "Blowfish in CBC mode, with 128-bit keys"; twofish256-cbc /
"twofish-cbc" ("alias for twofish256-cbc"), twofish192-cbc, twofish128-cbc;
aes256-cbc, aes192-cbc, aes128-cbc; serpent256-cbc, serpent192-cbc,
serpent128-cbc; "arcfour ... with 128-bit keys"; "cast128-cbc ... with a
128-bit key"; idea-cbc (IDEA's key is 128 bits by its definition). -/
def cipherAlgOf (n : Bytes) : Option CipherAlg :=
  if n = nm "3des-cbc" then some .des3Cbc
  else if n = nm "blowfish-cbc" then some (.cbc .blowfish 16)
  else if n = nm "twofish256-cbc" ∨ n = nm "twofish-cbc" then some (.cbc .twofish 32)
  else if n = nm "twofish192-cbc" then some (.cbc .twofish 24)
  else if n = nm "twofish128-cbc" then some (.cbc .twofish 16)
  else if n = nm "aes256-cbc" then some (.cbc .aes 32)
  else if n = nm "aes192-cbc" then some (.cbc .aes 24)
  else if n = nm "aes128-cbc" then some (.cbc .aes 16)
  else if n = nm "serpent256-cbc" then some (.cbc .serpent 32)
  else if n = nm "serpent192-cbc" then some (.cbc .serpent 24)
  else if n = nm "serpent128-cbc" then some (.cbc .serpent 16)
  else if n = nm "arcfour" then some .arcfour
  else if n = nm "idea-cbc" then some (.cbc .idea 16)
  else if n = nm "cast128-cbc" then some (.cbc .cast128 16)
  else if n = nm "none" then some .none
  else ctrAlgOf n



end Ssh
