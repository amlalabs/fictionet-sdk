import SshProtoSpec.Tail1

namespace Ssh

/- RFC text (verbatim):
RFC 4253 8:
   The Diffie-Hellman (DH) key exchange provides a shared secret that
   cannot be determined by either party alone.  The key exchange is
   combined with a signature with the host key to provide host
   authentication.  This key exchange method provides explicit server
   authentication as defined in Section 7.

   The following steps are used to exchange a key.  In this, C is the
   client; S is the server; p is a large safe prime; g is a generator
   for a subgroup of GF(p); q is the order of the subgroup; V_S is S's
   identification string; V_C is C's identification string; K_S is S's
   public host key; I_C is C's SSH_MSG_KEXINIT message and I_S is S's
   SSH_MSG_KEXINIT message that have been exchanged before this part
   begins.

   1. C generates a random number x (1 < x < q) and computes
      e = g^x mod p.  C sends e to S.

   2. S generates a random number y (0 < y < q) and computes
      f = g^y mod p.  S receives e.  It computes K = e^y mod p,
      H = hash(V_C || V_S || I_C || I_S || K_S || e || f || K)
      (these elements are encoded according to their types; see below),
      and signature s on H with its private host key.  S sends
      (K_S || f || s) to C.  The signing operation may involve a
      second hashing operation.

   3. C verifies that K_S really is the host key for S (e.g., using
      certificates or a local database).  C is also allowed to accept
      the key without verification; however, doing so will render the
      protocol insecure against active attacks (but may be desirable for
      practical reasons in the short term in many environments).  C then
      computes K = f^x mod p, H = hash(V_C || V_S || I_C || I_S || K_S
      || e || f || K), and verifies the signature s on H.

   Values of 'e' or 'f' that are not in the range [1, p-1] MUST NOT be
   sent or accepted by either side.  If this condition is violated, the
   key exchange fails.

   This is implemented with the following messages.  The hash algorithm
   for computing the exchange hash is defined by the method name, and is
   called HASH.  The public key algorithm for signing is negotiated with
   the SSH_MSG_KEXINIT messages.

RFC 8268 4:
      DH Public Key values MUST be checked and both conditions:
-/
/-- Step 1: "C generates a random number x (1 < x < q) and computes
e = g^x mod p." Step 2: "S generates a random number y (0 < y < q) and
computes f = g^y mod p ... K = e^y mod p". Step 3: "C then computes
K = f^x mod p". -/
def ClientDhOk (G : DhGroup) (x : Nat) (e : Int) : Prop :=
  1 < x ∧ x < G.q ∧ e = ((G.g ^ x % G.p : Nat) : Int) ∧ dhValueOk G e

/- RFC text (verbatim):
RFC 4253 8:
   The Diffie-Hellman (DH) key exchange provides a shared secret that
   cannot be determined by either party alone.  The key exchange is
   combined with a signature with the host key to provide host
   authentication.  This key exchange method provides explicit server
   authentication as defined in Section 7.

   The following steps are used to exchange a key.  In this, C is the
   client; S is the server; p is a large safe prime; g is a generator
   for a subgroup of GF(p); q is the order of the subgroup; V_S is S's
   identification string; V_C is C's identification string; K_S is S's
   public host key; I_C is C's SSH_MSG_KEXINIT message and I_S is S's
   SSH_MSG_KEXINIT message that have been exchanged before this part
   begins.

   1. C generates a random number x (1 < x < q) and computes
      e = g^x mod p.  C sends e to S.

   2. S generates a random number y (0 < y < q) and computes
      f = g^y mod p.  S receives e.  It computes K = e^y mod p,
      H = hash(V_C || V_S || I_C || I_S || K_S || e || f || K)
      (these elements are encoded according to their types; see below),
      and signature s on H with its private host key.  S sends
      (K_S || f || s) to C.  The signing operation may involve a
      second hashing operation.

   3. C verifies that K_S really is the host key for S (e.g., using
      certificates or a local database).  C is also allowed to accept
      the key without verification; however, doing so will render the
      protocol insecure against active attacks (but may be desirable for
      practical reasons in the short term in many environments).  C then
      computes K = f^x mod p, H = hash(V_C || V_S || I_C || I_S || K_S
      || e || f || K), and verifies the signature s on H.

   Values of 'e' or 'f' that are not in the range [1, p-1] MUST NOT be
   sent or accepted by either side.  If this condition is violated, the
   key exchange fails.

   This is implemented with the following messages.  The hash algorithm
   for computing the exchange hash is defined by the method name, and is
   called HASH.  The public key algorithm for signing is negotiated with
   the SSH_MSG_KEXINIT messages.

RFC 8268 4:
      DH Public Key values MUST be checked and both conditions:
-/
def ServerDhOk (G : DhGroup) (y : Nat) (e f : Int) (K : Int) : Prop :=
  0 < y ∧ y < G.q ∧ dhValueOk G e ∧ f = ((G.g ^ y % G.p : Nat) : Int) ∧ dhValueOk G f ∧
  K = ((e.toNat ^ y % G.p : Nat) : Int)

/- RFC text (verbatim):
RFC 4253 8:
   The Diffie-Hellman (DH) key exchange provides a shared secret that
   cannot be determined by either party alone.  The key exchange is
   combined with a signature with the host key to provide host
   authentication.  This key exchange method provides explicit server
   authentication as defined in Section 7.

   The following steps are used to exchange a key.  In this, C is the
   client; S is the server; p is a large safe prime; g is a generator
   for a subgroup of GF(p); q is the order of the subgroup; V_S is S's
   identification string; V_C is C's identification string; K_S is S's
   public host key; I_C is C's SSH_MSG_KEXINIT message and I_S is S's
   SSH_MSG_KEXINIT message that have been exchanged before this part
   begins.

   1. C generates a random number x (1 < x < q) and computes
      e = g^x mod p.  C sends e to S.

   2. S generates a random number y (0 < y < q) and computes
      f = g^y mod p.  S receives e.  It computes K = e^y mod p,
      H = hash(V_C || V_S || I_C || I_S || K_S || e || f || K)
      (these elements are encoded according to their types; see below),
      and signature s on H with its private host key.  S sends
      (K_S || f || s) to C.  The signing operation may involve a
      second hashing operation.

   3. C verifies that K_S really is the host key for S (e.g., using
      certificates or a local database).  C is also allowed to accept
      the key without verification; however, doing so will render the
      protocol insecure against active attacks (but may be desirable for
      practical reasons in the short term in many environments).  C then
      computes K = f^x mod p, H = hash(V_C || V_S || I_C || I_S || K_S
      || e || f || K), and verifies the signature s on H.

   Values of 'e' or 'f' that are not in the range [1, p-1] MUST NOT be
   sent or accepted by either side.  If this condition is violated, the
   key exchange fails.

   This is implemented with the following messages.  The hash algorithm
   for computing the exchange hash is defined by the method name, and is
   called HASH.  The public key algorithm for signing is negotiated with
   the SSH_MSG_KEXINIT messages.
-/
def ClientSharedSecret (G : DhGroup) (x : Nat) (f : Int) : Int := ((f.toNat ^ x % G.p : Nat) : Int)

/- RFC text (verbatim):
RFC 4253 8:
   The Diffie-Hellman (DH) key exchange provides a shared secret that
   cannot be determined by either party alone.  The key exchange is
   combined with a signature with the host key to provide host
   authentication.  This key exchange method provides explicit server
   authentication as defined in Section 7.

   The following steps are used to exchange a key.  In this, C is the
   client; S is the server; p is a large safe prime; g is a generator
   for a subgroup of GF(p); q is the order of the subgroup; V_S is S's
   identification string; V_C is C's identification string; K_S is S's
   public host key; I_C is C's SSH_MSG_KEXINIT message and I_S is S's
   SSH_MSG_KEXINIT message that have been exchanged before this part
   begins.

   1. C generates a random number x (1 < x < q) and computes
      e = g^x mod p.  C sends e to S.

   2. S generates a random number y (0 < y < q) and computes
      f = g^y mod p.  S receives e.  It computes K = e^y mod p,
      H = hash(V_C || V_S || I_C || I_S || K_S || e || f || K)
      (these elements are encoded according to their types; see below),
      and signature s on H with its private host key.  S sends
      (K_S || f || s) to C.  The signing operation may involve a
      second hashing operation.

   3. C verifies that K_S really is the host key for S (e.g., using
      certificates or a local database).  C is also allowed to accept
      the key without verification; however, doing so will render the
      protocol insecure against active attacks (but may be desirable for
      practical reasons in the short term in many environments).  C then
      computes K = f^x mod p, H = hash(V_C || V_S || I_C || I_S || K_S
      || e || f || K), and verifies the signature s on H.

   Values of 'e' or 'f' that are not in the range [1, p-1] MUST NOT be
   sent or accepted by either side.  If this condition is violated, the
   key exchange fails.

   This is implemented with the following messages.  The hash algorithm
   for computing the exchange hash is defined by the method name, and is
   called HASH.  The public key algorithm for signing is negotiated with
   the SSH_MSG_KEXINIT messages.

   The hash H is computed as the HASH hash of the concatenation of the
   following:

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
/-- The exchange hash input: "string V_C, the client's identification string
(CR and LF excluded); string V_S; string I_C, the payload of the client's
SSH_MSG_KEXINIT; string I_S; string K_S, the host key; mpint e; mpint f;
mpint K". -/
def exchangeHashInput (vC vS iC iS kS : Bytes) (e f K : Int) : Bytes :=
  encStr vC ++ encStr vS ++ encStr iC ++ encStr iS ++ encStr kS ++
  encMpint e ++ encMpint f ++ encMpint K

/- RFC text (verbatim):
RFC 4253 8:
   The Diffie-Hellman (DH) key exchange provides a shared secret that
   cannot be determined by either party alone.  The key exchange is
   combined with a signature with the host key to provide host
   authentication.  This key exchange method provides explicit server
   authentication as defined in Section 7.

   The following steps are used to exchange a key.  In this, C is the
   client; S is the server; p is a large safe prime; g is a generator
   for a subgroup of GF(p); q is the order of the subgroup; V_S is S's
   identification string; V_C is C's identification string; K_S is S's
   public host key; I_C is C's SSH_MSG_KEXINIT message and I_S is S's
   SSH_MSG_KEXINIT message that have been exchanged before this part
   begins.

   1. C generates a random number x (1 < x < q) and computes
      e = g^x mod p.  C sends e to S.

   2. S generates a random number y (0 < y < q) and computes
      f = g^y mod p.  S receives e.  It computes K = e^y mod p,
      H = hash(V_C || V_S || I_C || I_S || K_S || e || f || K)
      (these elements are encoded according to their types; see below),
      and signature s on H with its private host key.  S sends
      (K_S || f || s) to C.  The signing operation may involve a
      second hashing operation.

   3. C verifies that K_S really is the host key for S (e.g., using
      certificates or a local database).  C is also allowed to accept
      the key without verification; however, doing so will render the
      protocol insecure against active attacks (but may be desirable for
      practical reasons in the short term in many environments).  C then
      computes K = f^x mod p, H = hash(V_C || V_S || I_C || I_S || K_S
      || e || f || K), and verifies the signature s on H.

   Values of 'e' or 'f' that are not in the range [1, p-1] MUST NOT be
   sent or accepted by either side.  If this condition is violated, the
   key exchange fails.

   This is implemented with the following messages.  The hash algorithm
   for computing the exchange hash is defined by the method name, and is
   called HASH.  The public key algorithm for signing is negotiated with
   the SSH_MSG_KEXINIT messages.

   The hash H is computed as the HASH hash of the concatenation of the
   following:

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
/-- H = HASH(...), HASH being the method's hash (`DhGroup.hash`): SHA-1 for both
methods of §8.1 and §8.2, SHA-256 for "diffie-hellman-group14-sha256". -/
def exchangeHash (hash : Bytes → Bytes) (vC vS : Ident) (iC iS kS : Bytes) (e f K : Int) : Bytes :=
  hash (exchangeHashInput (identBody vC) (identBody vS) iC iS kS e f K)

/- RFC text (verbatim):
RFC 4253 8:
   The Diffie-Hellman (DH) key exchange provides a shared secret that
   cannot be determined by either party alone.  The key exchange is
   combined with a signature with the host key to provide host
   authentication.  This key exchange method provides explicit server
   authentication as defined in Section 7.

   The following steps are used to exchange a key.  In this, C is the
   client; S is the server; p is a large safe prime; g is a generator
   for a subgroup of GF(p); q is the order of the subgroup; V_S is S's
   identification string; V_C is C's identification string; K_S is S's
   public host key; I_C is C's SSH_MSG_KEXINIT message and I_S is S's
   SSH_MSG_KEXINIT message that have been exchanged before this part
   begins.

   1. C generates a random number x (1 < x < q) and computes
      e = g^x mod p.  C sends e to S.

   2. S generates a random number y (0 < y < q) and computes
      f = g^y mod p.  S receives e.  It computes K = e^y mod p,
      H = hash(V_C || V_S || I_C || I_S || K_S || e || f || K)
      (these elements are encoded according to their types; see below),
      and signature s on H with its private host key.  S sends
      (K_S || f || s) to C.  The signing operation may involve a
      second hashing operation.

   3. C verifies that K_S really is the host key for S (e.g., using
      certificates or a local database).  C is also allowed to accept
      the key without verification; however, doing so will render the
      protocol insecure against active attacks (but may be desirable for
      practical reasons in the short term in many environments).  C then
      computes K = f^x mod p, H = hash(V_C || V_S || I_C || I_S || K_S
      || e || f || K), and verifies the signature s on H.

   Values of 'e' or 'f' that are not in the range [1, p-1] MUST NOT be
   sent or accepted by either side.  If this condition is violated, the
   key exchange fails.

   This is implemented with the following messages.  The hash algorithm
   for computing the exchange hash is defined by the method name, and is
   called HASH.  The public key algorithm for signing is negotiated with
   the SSH_MSG_KEXINIT messages.

   The hash H is computed as the HASH hash of the concatenation of the
   following:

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

   The signature algorithm MUST be applied over H, not the original
   data.  Most signature algorithms include hashing and additional
   padding (e.g., "ssh-dss" specifies SHA-1 hashing).  In that case, the
   data is first hashed with HASH to compute H, and H is then hashed
   with SHA-1 as part of the signing operation.

RFC 8332 3:
   Since RSA keys are not dependent on the choice of hash function, the
   new public key algorithms reuse the "ssh-rsa" public key format as
   defined in [RFC4253]:

   The resulting signature is encoded as follows:

   The value for 'rsa_signature_blob' is encoded as a string that
   contains an octet string S (which is the output of RSASSA-PKCS1-v1_5)
   and that has the same length (in octets) as the RSA modulus.  When S
   contains leading zeros, there exist signers that will send a shorter
   encoding of S that omits them.  A verifier MAY accept shorter
   encodings of S with one or more leading zeros omitted.
-/
/-- Step 2 and the KEXDH_REPLY format: S "computes K = e^y mod p, H =
hash(V_C || V_S || I_C || I_S || K_S || e || f || K) ..., and signature s on
H with its private host key. S sends (K_S || f || s)". K_S is "S's public
host key", here `ownHostKey`, in the format of the negotiated host key
algorithm `hostKeyAlg`, and s is a §6.6 signature in that algorithm's format
which verifies under K_S (RFC 4253 §8: "The signature algorithm MUST be
applied over H, not the original data"), whichever group equation of RFC 8032 the verifier
checks (`SignatureSendOk`). HASH is the method's hash (`DhGroup.hash`).
`iC` and `iS` are the KEXINIT payloads exactly as exchanged, message number
byte included ("I_C, the payload of the client's SSH_MSG_KEXINIT"). `e` is
the received value and `y` the server's secret exponent. -/
def ServerKexdhReplyOk (P : Prims) (G : DhGroup) (vC vS : Ident) (iC iS : Bytes)
    (hostKeyAlg ownHostKey : Bytes) (e : Int) (y : Nat) : Msg → Prop
  | .kexdhReply kS f sig =>
    kS = ownHostKey ∧
    SignatureSendValid hostKeyAlg kS sig ∧
    ∃ K, ServerDhOk G y e f K ∧
      SignatureSendOk P hostKeyAlg kS sig (exchangeHash G.hash.run vC vS iC iS kS e f K)
  | _ => False

/- RFC text (verbatim):
RFC 4253 8:
   The Diffie-Hellman (DH) key exchange provides a shared secret that
   cannot be determined by either party alone.  The key exchange is
   combined with a signature with the host key to provide host
   authentication.  This key exchange method provides explicit server
   authentication as defined in Section 7.

   The following steps are used to exchange a key.  In this, C is the
   client; S is the server; p is a large safe prime; g is a generator
   for a subgroup of GF(p); q is the order of the subgroup; V_S is S's
   identification string; V_C is C's identification string; K_S is S's
   public host key; I_C is C's SSH_MSG_KEXINIT message and I_S is S's
   SSH_MSG_KEXINIT message that have been exchanged before this part
   begins.

   1. C generates a random number x (1 < x < q) and computes
      e = g^x mod p.  C sends e to S.

   2. S generates a random number y (0 < y < q) and computes
      f = g^y mod p.  S receives e.  It computes K = e^y mod p,
      H = hash(V_C || V_S || I_C || I_S || K_S || e || f || K)
      (these elements are encoded according to their types; see below),
      and signature s on H with its private host key.  S sends
      (K_S || f || s) to C.  The signing operation may involve a
      second hashing operation.

   3. C verifies that K_S really is the host key for S (e.g., using
      certificates or a local database).  C is also allowed to accept
      the key without verification; however, doing so will render the
      protocol insecure against active attacks (but may be desirable for
      practical reasons in the short term in many environments).  C then
      computes K = f^x mod p, H = hash(V_C || V_S || I_C || I_S || K_S
      || e || f || K), and verifies the signature s on H.

   Values of 'e' or 'f' that are not in the range [1, p-1] MUST NOT be
   sent or accepted by either side.  If this condition is violated, the
   key exchange fails.

   This is implemented with the following messages.  The hash algorithm
   for computing the exchange hash is defined by the method name, and is
   called HASH.  The public key algorithm for signing is negotiated with
   the SSH_MSG_KEXINIT messages.

RFC 8268 4:
      DH Public Key values MUST be checked and both conditions:
-/
/-- Step 3: "C verifies that K_S really is the host key for S (e.g., using
certificates or a local database). C is also allowed to accept the key
without verification" (`hostKeyTrusted` is the client's choice, possibly
constant TRUE); "C then computes K = f^x mod p, H = hash(V_C || V_S || I_C ||
I_S || K_S || e || f || K), and verifies the signature s on H", where `x`
and `e` are the client's own values. The client takes the keys into use
(sends NEWKEYS) only if this holds; otherwise the key exchange fails. -/
def ClientAcceptsReply (P : Prims) (hostKeyTrusted : Bytes → Bool) (G : DhGroup)
    (vC vS : Ident) (iC iS hostKeyAlg : Bytes) (x : Nat) (e : Int)
    (kS : Bytes) (f : Int) (sig : Bytes) : Prop :=
  dhValueOk G f ∧ hostKeyTrusted kS = true ∧
  SignatureVerifies P hostKeyAlg kS sig
    (exchangeHash G.hash.run vC vS iC iS kS e f (ClientSharedSecret G x f))

/-! ## RFC 4253 §7.2 key derivation -/

/-! ## Diffie-Hellman group exchange (RFC 4419, RFC 8270) -/

/- RFC text (verbatim):
RFC 4419 4:
     This document defines two new key exchange methods:
     "diffie-hellman-group-exchange-sha1" and
     "diffie-hellman-group-exchange-sha256".

RFC 4419 4.1:
     The "diffie-hellman-group-exchange-sha1" method specifies
     Diffie-Hellman Group and Key Exchange with SHA-1 [FIPS-180-2] as
     HASH.

RFC 4419 4.2:
     The "diffie-hellman-group-exchange-sha256" method specifies
     Diffie-Hellman Group and Key Exchange with SHA-256 [FIPS-180-2] as
     HASH.
-/
/-- The exchange hash of a group exchange method name. -/
def gexHashOf (kex : Bytes) : Option HashAlg :=
  if kex = nm "diffie-hellman-group-exchange-sha1" then some .sha1
  else if kex = nm "diffie-hellman-group-exchange-sha256" then some .sha256
  else none

/- RFC text (verbatim):
RFC 4419 3:
     First, the client sends:

RFC 4419 5:
     SSH_MSG_KEX_DH_GEX_REQUEST_OLD is used for backward compatibility.
     Instead of sending "min || n || max", the client only sends "n".  In
     addition, the hash is calculated using only "n" instead of "min || n
     || max".
-/
/-- The client's request: "min || n || max" (SSH_MSG_KEY_DH_GEX_REQUEST), or
"n" alone (SSH_MSG_KEX_DH_GEX_REQUEST_OLD). -/
inductive GexRequest where
  | old (n : UInt32)
  | sized (min n max : UInt32)
  deriving DecidableEq, Repr

/- RFC text (verbatim):
RFC 4419 5:
     SSH_MSG_KEX_DH_GEX_REQUEST_OLD is used for backward compatibility.
     Instead of sending "min || n || max", the client only sends "n".  In
     addition, the hash is calculated using only "n" instead of "min || n
     || max".

RFC 4419 3:
     The hash H is computed as the HASH hash of the concatenation of the
     following:
-/
/-- The request's part of the exchange hash: "uint32 min, uint32 n, uint32
max", or "only "n"" for the old request. -/
def GexRequest.hashFields : GexRequest → Bytes
  | .old n => encU32 n
  | .sized a n b => encU32 a ++ encU32 n ++ encU32 b

/- RFC text (verbatim):
RFC 4419 3:
     The hash H is computed as the HASH hash of the concatenation of the
     following:
-/
def gexExchangeHashInput (vC vS iC iS kS : Bytes) (r : GexRequest) (p g e f K : Int) : Bytes :=
  encStr vC ++ encStr vS ++ encStr iC ++ encStr iS ++ encStr kS ++ r.hashFields ++
  encMpint p ++ encMpint g ++ encMpint e ++ encMpint f ++ encMpint K

/-- H over the identification strings "CR and NL excluded". -/
def gexExchangeHash (hash : Bytes → Bytes) (vC vS : Ident) (iC iS kS : Bytes) (r : GexRequest)
    (p g e f K : Int) : Bytes :=
  hash (gexExchangeHashInput (identBody vC) (identBody vS) iC iS kS r p g e f K)

/- RFC text (verbatim):
RFC 4419 3:
     The server keeps a list of safe primes and corresponding generators
     that it can select from.  A prime p is safe if p = 2q + 1 and q is
     prime.  New primes can be generated in the background.
-/
/-- A prime, without a library: at least 2 and divisible only by 1 and itself. -/
def NatPrime (n : Nat) : Prop := 2 ≤ n ∧ ∀ d, d ∣ n → d = 1 ∨ d = n

/-- "A prime p is safe if p = 2q + 1 and q is prime." -/
def SafePrime (p : Nat) : Prop := NatPrime p ∧ NatPrime ((p - 1) / 2) ∧ p % 2 = 1

/- RFC text (verbatim):
RFC 4419 3:
     The client requests a modulus from the server indicating the
     preferred size.  In the following description (C is the client, S is
     the server, the modulus p is a large safe prime, and g is a generator
     for a subgroup of GF(p), min is the minimal size of p in bits that is
     acceptable to the client, n is the size of the modulus p in bits that
     the client would like to receive from the server, max is the maximal
     size of p in bits that the client can accept, V_S is S's version
     string, V_C is C's version string, K_S is S's public host key, I_C is
     C's KEXINIT message, and I_S is S's KEXINIT message that has been
     exchanged before this part begins):

RFC 4419 3:
     2.  S finds a group that best matches the client's request, and sends
         "p || g" to C.

RFC 4419 3:
     The server responds with
       byte    SSH_MSG_KEX_DH_GEX_GROUP
       mpint   p, safe prime
       mpint   g, generator for subgroup in GF(p)
-/
/-- The server's SSH_MSG_KEX_DH_GEX_GROUP: "p, safe prime", "g, generator for
subgroup in GF(p)". The choice of g (lower case "should", RFC 4419 §3) and how
well the group "best matches the client's request" are in `SshRecommended`
(`GexGeneratorOk`, `GexGroupSizeOk`). -/
def ServerGexGroupOk (p _g : Int) : Prop :=
  0 < p ∧ SafePrime p.toNat

/- RFC text (verbatim):
RFC 4419 3:
     Either side MUST NOT send or accept e or f values that are not in the
     range [1, p-1].  If this condition is violated, the key exchange
     fails.  To prevent confinement attacks, they MUST accept the shared
     secret K only if 1 < K < p - 1.
-/
/-- "Either side MUST NOT send or accept e or f values that are not in the
range [1, p-1]." -/
def gexValueOk (p v : Int) : Bool := 1 ≤ v && v ≤ p - 1

/-- "they MUST accept the shared secret K only if 1 < K < p - 1". -/
def gexSecretOk (p K : Int) : Bool := 1 < K && K < p - 1

/- RFC text (verbatim):
RFC 4419 3:
     3.  C generates a random number x, where 1 < x < (p-1)/2.  It
         computes e = g^x mod p, and sends "e" to S.

RFC 4419 3:
     The client responds with:
-/
/-- The client's KEX_DH_GEX_INIT for group (p, g): "C generates a random
number x, where 1 < x < (p-1)/2. It computes e = g^x mod p". -/
def ClientGexOk (p g : Int) (x : Nat) (e : Int) : Prop :=
  1 < x ∧ x < (p.toNat - 1) / 2 ∧ e = ((g.toNat ^ x % p.toNat : Nat) : Int) ∧ gexValueOk p e = true

/- RFC text (verbatim):
RFC 4419 3:
     4.  S generates a random number y, where 0 < y < (p-1)/2, and
         computes f = g^y mod p.  S receives "e".  It computes K = e^y mod
         p, H = hash(V_C || V_S || I_C || I_S || K_S || min || n || max ||
         p || g || e || f || K) (these elements are encoded according to
         their types; see below), and signature s on H with its private
         host key.  S sends "K_S || f || s" to C.  The signing operation
         may involve a second hashing operation.

RFC 4419 3:
       byte    SSH_MSG_KEX_DH_GEX_REPLY
       string  server public host key and certificates (K_S)
       mpint   f
       string  signature of H

RFC 4253 8:
     The signature algorithm MUST be applied over H, not the original
     data.  Most signature algorithms include hashing and additional
     padding (e.g., "ssh-dss" specifies SHA-1 hashing).  In that case, the
     data is first hashed with HASH to compute H, and H is then hashed
     with SHA-1 as part of the signing operation.
-/
/-- The server's KEX_DH_GEX_REPLY to e, for its request r and group (p, g)
and its exponent y: "S generates a random number y, where 0 < y < (p-1)/2,
and computes f = g^y mod p. S receives "e". It computes K = e^y mod p, H =
hash(V_C || V_S || I_C || I_S || K_S || min || n || max || p || g || e || f
|| K) ... and signature s on H with its private host key. S sends "K_S || f
|| s" to C." -/
def ServerGexReplyOk (P : Prims) (hash : HashAlg) (vC vS : Ident) (iC iS : Bytes) (r : GexRequest)
    (p g : Int) (hostKeyAlg ownHostKey : Bytes) (e : Int) (y : Nat) : Msg → Prop
  | .kexGexReply kS f sig =>
    kS = ownHostKey ∧ SignatureSendValid hostKeyAlg kS sig ∧
    0 < y ∧ y < (p.toNat - 1) / 2 ∧ gexValueOk p e = true ∧
    f = ((g.toNat ^ y % p.toNat : Nat) : Int) ∧ gexValueOk p f = true ∧
    ∃ K, K = ((e.toNat ^ y % p.toNat : Nat) : Int) ∧ gexSecretOk p K = true ∧
      SignatureSendOk P hostKeyAlg kS sig (gexExchangeHash hash.run vC vS iC iS kS r p g e f K)
  | _ => False

/- RFC text (verbatim):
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
-/
/-- The client accepts a KEX_DH_GEX_REPLY: f in range, K = f^x mod p in
(1, p-1), the host key accepted, and the signature on H valid. -/
def ClientAcceptsGexReply (P : Prims) (hostKeyTrusted : Bytes → Bool) (hash : HashAlg)
    (vC vS : Ident) (iC iS hostKeyAlg : Bytes) (r : GexRequest) (p g : Int) (x : Nat) (e : Int)
    (kS : Bytes) (f : Int) (sig : Bytes) : Prop :=
  gexValueOk p f = true ∧ hostKeyTrusted kS = true ∧
  gexSecretOk p ((f.toNat ^ x % p.toNat : Nat) : Int) = true ∧
  SignatureVerifies P hostKeyAlg kS sig
    (gexExchangeHash hash.run vC vS iC iS kS r p g e f ((f.toNat ^ x % p.toNat : Nat) : Int))

/- States no RFC rule: checks of `gexHashOf` and `SafePrime`. -/
example : gexHashOf (nm "diffie-hellman-group-exchange-sha256") = some .sha256 ∧
    gexHashOf (nm "diffie-hellman-group14-sha256") = none := by decide

/-! ## ECDH key exchange (RFC 5656 §4, RFC 8731 §3) -/

/- RFC text (verbatim):
RFC 5656 6.3:
     The Elliptic Curve Diffie-Hellman (ECDH) key exchange is defined by a
     family of method names.  Each method name is the concatenation of the
     string "ecdh-sha2-" with the elliptic curve domain parameter
     identifier as defined in Section 6.1.  A list of the required and
     recommended curves and their OIDs can be found in Section 10.

RFC 5656 10.1:
     *  For these three REQUIRED curves, the elliptic curve domain
        parameter identifier is the string in the first column of the
        table, the NIST name of the curve.  (See Section 6.1.)

RFC 8731 3:
     The method names registered by this document are "curve25519-sha256"
     and "curve448-sha512".
-/
/-- The curve of an ECDH key exchange method name. -/
def ecdhCurveOf (kex : Bytes) : Option EcdhCurve :=
  if kex = nm "ecdh-sha2-nistp256" then some .nistp256
  else if kex = nm "ecdh-sha2-nistp384" then some .nistp384
  else if kex = nm "ecdh-sha2-nistp521" then some .nistp521
  else if kex = nm "curve25519-sha256" then some .curve25519
  else if kex = nm "curve448-sha512" then some .curve448
  else none

/- RFC text (verbatim):
RFC 5656 6.2.1:
                      +----------------+----------------+
                      |   Curve Size   | Hash Algorithm |
                      +----------------+----------------+
                      |    b <= 256    |     SHA-256    |
                      |                |                |
                      | 256 < b <= 384 |     SHA-384    |
                      |                |                |
                      |     384 < b    |     SHA-512    |
                      +----------------+----------------+

RFC 5656 6.3:
     The hashing algorithm defined by this family of method names is the
     SHA2 family of hashing algorithms [FIPS-180-3].  The hashing
     algorithm is defined in the method name to allow room for other
     algorithms to be defined in future documents.  The algorithm from the
     SHA2 family that will be used is chosen based on the size of the
     named curve specified in the method name according to the table in
     Section 6.2.1.

RFC 8731 3:
     The hash used is SHA-256 for "curve25519-sha256" and SHA-512 for
     "curve448-sha512".
-/
/-- The exchange hash of each curve's method: nistp256 is 256 bits, nistp384
384 and nistp521 521. -/
def EcdhCurve.hash : EcdhCurve → HashAlg
  | .nistp256 => .sha256
  | .nistp384 => .sha384
  | .nistp521 => .sha512
  | .curve25519 => .sha256
  | .curve448 => .sha512

/- RFC text (verbatim):
RFC 5656 4:
     The primitive used for shared key generation is ECDH with cofactor
     multiplication, the full specification of which can be found in
     Section 3.3.2 of [SEC1].  The algorithm for key pair generation can
     be found in Section 3.2.1 of [SEC1].

RFC 5656 3.1:
     The algorithm for ECC key generation can be found in Section 3.2 of
     [SEC1].  Given some elliptic curve domain parameters, an ECC key pair
     can be generated containing a private key (an integer d), and a
     public key (an elliptic curve point Q).

RFC 8731 3:
     The methods are based on Curve25519 and Curve448 scalar
     multiplication, as described in [RFC7748].  Private and public keys
     are generated as described therein.  Public keys are defined as
     strings of 32 bytes for Curve25519 and 56 bytes for Curve448.
-/
/-- A private key: an integer d in [1, n-1] for a NIST curve (SEC 1
§3.2.1); the integer of 32 / 56 random bytes for Curve25519 / Curve448 (RFC
7748 §6.1, §6.2). -/
def ecdhPrivateOk (P : Prims) (C : EcdhCurve) (d : Nat) : Prop :=
  match C.publicLen with
  | some n => d < 2 ^ (8 * n)
  | none => 1 ≤ d ∧ d < P.ecdhOrder C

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
/-- A received public key passes validation: a NIST curve point that SEC 1
§3.2.2 validates; for Curve25519 / Curve448 a string of the expected
length. -/
def ecdhKeyValid (P : Prims) (C : EcdhCurve) (q : Bytes) : Bool :=
  match C.publicLen with
  | some n => q.length == n
  | none => P.ecdhPointValid C q

/- RFC text (verbatim):
RFC 5656 4:
     The elliptic curve public keys (points) that must be transmitted are
     encoded into octet strings before they are transmitted.  The
     transformation between elliptic curve points and octet strings is
     specified in Sections 2.3.3 and 2.3.4 of [SEC1]; point compression
     MAY be used.  The output of shared key generation is a field element
     xp.  The SSH framework requires that the shared key be an integer.
     The conversion between a field element and an integer is specified in
     Section 2.3.9 of [SEC1].

RFC 8731 3.1:
     The shared secret, K, is defined in [RFC4253] and [RFC5656] as an
     integer encoded as a multiple precision integer (mpint).
     Curve25519/448 outputs a binary string X, which is the 32- or 56-byte
     point obtained by scalar multiplication of the other side's public
     key and the local private key scalar.  The 32 or 56 bytes of X are
     converted into K by interpreting the octets as an unsigned fixed-
     length integer encoded in network byte order.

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
/-- The shared secret K of private key d and the peer's public key q, or
none when the key exchange fails: the peer key fails validation, the ECDH
primitive gives no field element, or (Curve25519 / Curve448) X is all zero.
K is the octets read as an unsigned big-endian integer (SEC 1 §2.3.9 for the
field element; RFC 8731 §3.1 for X). -/
def ecdhSecret (P : Prims) (C : EcdhCurve) (d : Nat) (q : Bytes) : Option Int :=
  if ecdhKeyValid P C q = false then none
  else match P.ecdhShared C d q with
    | none => none
    | some x =>
      if C.publicLen.isSome && x.all (· == 0) then none else some (beVal x : Int)


end Ssh
