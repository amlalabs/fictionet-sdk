module
public import CryptoSpec.Montgomery
public import CryptoSpec.Signature

@[expose] public section

/-! # RSA signatures (RFC 8017)

RSASSA-PSS (RFC 8017 8.1, with EMSA-PSS of 9.1 and MGF1 of B.2.1) and
RSASSA-PKCS1-v1_5 (8.2, with EMSA-PKCS1-v1_5 of 9.2), as the references an
implementation must equal (`CryptoImpl.Obligations`). TLS 1.3 uses both
(RFC 8446 4.2.3: rsa_pss_rsae_*, rsa_pss_pss_*, and rsa_pkcs1_* for
certificates); SSH uses RSASSA-PKCS1-v1_5 (RFC 4253 6.6 ssh-rsa, RFC 8332
rsa-sha2-256 and rsa-sha2-512).

Keys are octet strings holding big-endian integers, as DER INTEGERs and SSH
mpints carry them once the protocol has removed its own framing and sign
octet. A private key is the first representation of RFC 8017 3.2, (n, d),
with the public exponent e beside it (as in RSAPrivateKey, RFC 8017 A.1.2),
so its public key can be named. An implementation may compute with the
Chinese remainder theorem; for a valid key that gives the same s.

A verifier returns `false` for "invalid signature" and also for the errors
RFC 8017 8.1.2 and 8.2.2 can raise ("message too long", "RSA modulus too
short"): no signature is accepted in either case.

Choices RFC 8017 leaves open: verification takes the MGF1 hash apart
from the message hash, since an X.509 RSASSA-PSS-params value names both
(RFC 4055 3.1); `rsaPss` fixes them as TLS does: MGF1 uses the message hash
(RFC 8446 4.2.3; RFC 8017 B.1 recommends it), and the TLS schemes take a
salt as long as the digest (RFC 8446 4.2.3: "The length of the Salt MUST be
equal to the length of the output of the digest algorithm"). Signing uses
the message hash for MGF1. RFC 8017 9.2 note 2 allows a verifier that decodes the
DigestInfo as BER; it accepts signatures that are invalid under RFC 8017's
own verification, and is not offered. -/

namespace CryptoSpec

open Wire

/-! ## Integers and octet strings (RFC 8017 4, 5.2) -/

/-- The bit length of a nonnegative integer; 0 has none. -/
def bitLength (n : Nat) : Nat := if n = 0 then 0 else Nat.log2 n + 1

/-- `b ^ e % m`, by square and multiply over the bits of `e` (`expMod_eq`). -/
def expMod (m b e : Nat) : Nat := powMod m (bitLength e) b e

theorem lt_two_pow_bitLength (e : Nat) : e < 2 ^ bitLength e := by
  unfold bitLength
  split
  · subst_vars; decide
  · exact Nat.lt_log2_self

theorem expMod_eq (m b e : Nat) : expMod m b e = b ^ e % m :=
  powMod_eq m _ b e (lt_two_pow_bitLength e)

/-- RFC 8017 5.2.1 RSASP1 with the first form (n, d) of the key: "message
representative out of range" unless 0 ≤ m < n; else s = m^d mod n. -/
def rsasp1 (n d m : Nat) : Option Nat := if m < n then some (expMod n m d) else none

/-- RFC 8017 5.2.2 RSAVP1: "signature representative out of range" unless
0 ≤ s < n; else m = s^e mod n. -/
def rsavp1 (n e s : Nat) : Option Nat := if s < n then some (expMod n s e) else none

/-- RFC 8017 4.1 I2OSP: `none` ("integer too large") when x ≥ 256^xLen. -/
def i2osp (x xLen : Nat) : Option Bytes := if x < 256 ^ xLen then some (beBytes xLen x) else none

/-! ## Keys (RFC 8017 3) -/

/-- RFC 8017 3.1: an RSA public key (n, e), big-endian. -/
structure RsaPublicKey where
  n : Bytes
  e : Bytes
  deriving DecidableEq, Repr

/-- RFC 8017 3.2, first representation (n, d), with the public exponent e. -/
structure RsaPrivateKey where
  n : Bytes
  e : Bytes
  d : Bytes
  deriving DecidableEq, Repr

def RsaPrivateKey.publicKey (k : RsaPrivateKey) : RsaPublicKey := ⟨k.n, k.e⟩

/-- λ(n) = LCM(r_1 - 1, ..., r_u - 1) for the prime factors r_i (RFC 8017 3.1). -/
def carmichael (primes : List Nat) : Nat := primes.foldr (fun r acc => Nat.lcm (r - 1) acc) 1

/-- RFC 8017 3.1, 3.2: a valid key. n is the product of u ≥ 2 distinct odd
primes; 3 ≤ e ≤ n - 1; 0 < d < n and e * d ≡ 1 (mod λ(n)) (which makes e
coprime to λ(n), as 3.1 asks). -/
def RsaPrivateKey.Valid (k : RsaPrivateKey) : Prop :=
  ∃ primes : List Nat, 2 ≤ primes.length ∧ primes.Nodup ∧ (∀ r ∈ primes, r.Prime ∧ r ≠ 2) ∧
    beNat k.n = primes.prod ∧ 3 ≤ beNat k.e ∧ beNat k.e ≤ beNat k.n - 1 ∧
    0 < beNat k.d ∧ beNat k.d < beNat k.n ∧ beNat k.e * beNat k.d ≡ 1 [MOD carmichael primes]

/-- modBits and k of RFC 8017 8: the bit length of n and its length in
octets. -/
def rsaModBits (n : Bytes) : Nat := bitLength (beNat n)

def rsaModLen (n : Bytes) : Nat := (rsaModBits n + 7) / 8

/-! ## MGF1 (RFC 8017 B.2.1) -/

/-- MGF1(mgfSeed, maskLen): "mask too long" past 2^32 hLen; else the leading
maskLen octets of Hash(mgfSeed || C) for counter C = 0, 1, ... up to
ceil(maskLen / hLen) - 1, each C as four octets. -/
def mgf1 (H : HashFn) (seed : Bytes) (maskLen : Nat) : Option Bytes :=
  if 2 ^ 32 * H.outLen < maskLen then none
  else some (((List.range ((maskLen + H.outLen - 1) / H.outLen)).flatMap fun c =>
    H.digest (seed ++ beBytes 4 c)).take maskLen)

/-! ## EMSA-PSS (RFC 8017 9.1) -/

/-- Steps 11 and 9: set the leftmost `t` bits of the leftmost octet to zero. -/
def clearLeftBits (t : Nat) : Bytes → Bytes
  | [] => []
  | b :: rest => byte (b.val % 2 ^ (8 - t)) :: rest

/-- Step 6 of 9.1.2: the leftmost `t` bits of the leftmost octet are zero. -/
def leftBitsZero (t : Nat) : Bytes → Bool
  | [] => true
  | b :: _ => b.val < 2 ^ (8 - t)

/-- RFC 8017 9.1.1 EMSA-PSS-ENCODE(M, emBits) with the salt given (step 4's
random octets). "encoding error" when emLen < hLen + sLen + 2 (step 3) or
when the salt is not sLen octets. -/
def emsaPssEncode (H : HashFn) (sLen : Nat) (msg salt : Bytes) (emBits : Nat) : Option Bytes :=
  let hLen := H.outLen
  let emLen := (emBits + 7) / 8
  if emLen < hLen + sLen + 2 ∨ salt.length ≠ sLen then none
  else
    let h := H.digest (zeros 8 ++ H.digest msg ++ salt)
    let db := zeros (emLen - sLen - hLen - 2) ++ byte 1 :: salt
    match mgf1 H h (emLen - hLen - 1) with
    | none => none
    | some dbMask => some (clearLeftBits (8 * emLen - emBits) (xorBytes db dbMask) ++ h ++ [byte 0xbc])

/- RFC text (verbatim):
RFC 8017 9.1.2:
   EMSA-PSS-VERIFY (M, EM, emBits)

   Options:

      Hash     hash function (hLen denotes the length in octets of
               the hash function output)
      MGF      mask generation function
      sLen     intended length in octets of the salt
-/
/-- RFC 8017 9.1.2 EMSA-PSS-VERIFY(M, EM, emBits), for EM of emLen octets:
step 3, emLen ≥ hLen + sLen + 2; step 4, the last octet is 0xbc; step 6,
the top 8 emLen - emBits bits of maskedDB are zero; steps 7 to 9, DB;
step 10, DB starts with emLen - hLen - sLen - 2 zero octets and then 0x01;
steps 11 to 14, H = Hash(00 x 8 || mHash || salt). `H` is the option
Hash and `G` the hash of the option MGF, MGF1 (RFC 8017 B.2.1). -/
def emsaPssVerify (H G : HashFn) (sLen : Nat) (msg em : Bytes) (emBits : Nat) : Bool :=
  let hLen := H.outLen
  let emLen := (emBits + 7) / 8
  if emLen < hLen + sLen + 2 then false
  else if em.getLast? ≠ some (byte 0xbc) then false
  else
    let maskedDB := em.take (emLen - hLen - 1)
    let h := (em.drop (emLen - hLen - 1)).take hLen
    if !leftBitsZero (8 * emLen - emBits) maskedDB then false
    else
      match mgf1 G h (emLen - hLen - 1) with
      | none => false
      | some dbMask =>
        let db := clearLeftBits (8 * emLen - emBits) (xorBytes maskedDB dbMask)
        let psLen := emLen - hLen - sLen - 2
        if db.take psLen ≠ zeros psLen ∨ db.getD psLen (byte 0) ≠ byte 1 then false
        else decide (h = H.digest (zeros 8 ++ H.digest msg ++ db.drop (db.length - sLen)))

/-! ## EMSA-PKCS1-v1_5 (RFC 8017 9.2) -/

/-- RFC 8017 9.2 note 1: the DER encoding of the DigestInfo before H. -/
def SignatureHash.digestInfoPrefix : SignatureHash → Bytes
  | .sha1 => hex "3021300906052b0e03021a05000414"
  | .sha256 => hex "3031300d060960864801650304020105000420"
  | .sha384 => hex "3041300d060960864801650304020205000430"
  | .sha512 => hex "3051300d060960864801650304020305000440"

/-- RFC 8017 9.2 EMSA-PKCS1-v1_5-ENCODE(M, emLen): T = DigestInfo of
Hash(M); "intended encoded message length too short" when emLen < tLen +
11; EM = 0x00 || 0x01 || PS || 0x00 || T, PS being emLen - tLen - 3 octets
of 0xff. -/
def emsaPkcs1Encode (h : SignatureHash) (msg : Bytes) (emLen : Nat) : Option Bytes :=
  let t := h.digestInfoPrefix ++ h.fn.digest msg
  if emLen < t.length + 11 then none
  else some ([byte 0, byte 1] ++ List.replicate (emLen - t.length - 3) (byte 0xff) ++ byte 0 :: t)

/-! ## The signature schemes (RFC 8017 8) -/

/-- RFC 8017 8.1.1 RSASSA-PSS-SIGN(K, M) with the salt given: EM =
EMSA-PSS-ENCODE(M, modBits - 1), s = RSASP1(K, OS2IP(EM)), S = I2OSP(s, k). -/
def rsaPssSign (H : HashFn) (sLen : Nat) (key : RsaPrivateKey) (msg salt : Bytes) : Option Bytes :=
  match emsaPssEncode H sLen msg salt (rsaModBits key.n - 1) with
  | none => none
  | some em => (rsasp1 (beNat key.n) (beNat key.d) (beNat em)).bind fun s => i2osp s (rsaModLen key.n)

/-- RFC 8017 8.1.2 RSASSA-PSS-VERIFY((n, e), M, S): step 1, S has k octets;
step 2, m = RSAVP1((n, e), OS2IP(S)) and EM = I2OSP(m, emLen), emLen =
ceil((modBits - 1)/8), either error giving "invalid signature"; step 3,
EMSA-PSS-VERIFY(M, EM, modBits - 1), with the message hash `H` and the
MGF1 hash `G`. -/
def rsaPssVerify (H G : HashFn) (sLen : Nat) (key : RsaPublicKey) (msg sig : Bytes) : Bool :=
  let modBits := rsaModBits key.n
  if sig.length ≠ rsaModLen key.n then false
  else
    match rsavp1 (beNat key.n) (beNat key.e) (beNat sig) with
    | none => false
    | some m =>
      match i2osp m ((modBits - 1 + 7) / 8) with
      | none => false
      | some em => emsaPssVerify H G sLen msg em (modBits - 1)

/-- RFC 8017 8.2.1 RSASSA-PKCS1-V1_5-SIGN(K, M): EM =
EMSA-PKCS1-V1_5-ENCODE(M, k), s = RSASP1(K, OS2IP(EM)), S = I2OSP(s, k). -/
def rsaPkcs1Sign (h : SignatureHash) (key : RsaPrivateKey) (msg : Bytes) : Option Bytes :=
  match emsaPkcs1Encode h msg (rsaModLen key.n) with
  | none => none
  | some em => (rsasp1 (beNat key.n) (beNat key.d) (beNat em)).bind fun s => i2osp s (rsaModLen key.n)

/-- RFC 8017 8.2.2 RSASSA-PKCS1-V1_5-VERIFY((n, e), M, S): step 1, S has k
octets; step 2, m = RSAVP1((n, e), OS2IP(S)) and EM = I2OSP(m, k); step 3,
EM' = EMSA-PKCS1-V1_5-ENCODE(M, k); step 4, valid exactly when EM = EM'. -/
def rsaPkcs1Verify (h : SignatureHash) (key : RsaPublicKey) (msg sig : Bytes) : Bool :=
  let k := rsaModLen key.n
  if sig.length ≠ k then false
  else
    match rsavp1 (beNat key.n) (beNat key.e) (beNat sig) with
    | none => false
    | some m =>
      match i2osp m k, emsaPkcs1Encode h msg k with
      | some em, some em' => decide (em = em')
      | _, _ => false

/-- RSASSA-PSS as TLS 1.3 uses it (RFC 8446 4.2.3): MGF1 over the message
hash, a salt as long as the digest, taken from the random input. -/
def rsaPss (h : SignatureHash) : SignatureScheme RsaPrivateKey RsaPublicKey where
  PrivateKeyOk := RsaPrivateKey.Valid
  publicKey := RsaPrivateKey.publicKey
  sign key msg salt := rsaPssSign h.fn h.fn.outLen key msg salt
  verify := rsaPssVerify h.fn h.fn h.fn.outLen

/-- RSASSA-PKCS1-v1_5 (RFC 8446 4.2.3 rsa_pkcs1_*; RFC 4253 6.6; RFC 8332 3).
Signing is deterministic and ignores the random input. -/
def rsaPkcs1 (h : SignatureHash) : SignatureScheme RsaPrivateKey RsaPublicKey where
  PrivateKeyOk := RsaPrivateKey.Valid
  publicKey := RsaPrivateKey.publicKey
  sign key msg _ := rsaPkcs1Sign h key msg
  verify := rsaPkcs1Verify h

/-! ## Refusals every verifier inherits -/

/-- RFC 8017 8.1.2 step 1: a signature that is not k octets is invalid. -/
theorem rsaPssVerify_length {H G : HashFn} {sLen : Nat} {key : RsaPublicKey} {msg sig : Bytes}
    (h : sig.length ≠ rsaModLen key.n) : rsaPssVerify H G sLen key msg sig = false := by
  simp [rsaPssVerify, h]

/-- RFC 8017 8.2.2 step 1. -/
theorem rsaPkcs1Verify_length {h : SignatureHash} {key : RsaPublicKey} {msg sig : Bytes}
    (hl : sig.length ≠ rsaModLen key.n) : rsaPkcs1Verify h key msg sig = false := by
  simp [rsaPkcs1Verify, hl]

/-- RFC 8017 5.2.2 step 1 through 8.1.2 step 2b: a signature representative
of n or more is invalid. -/
theorem rsaPssVerify_range {H G : HashFn} {sLen : Nat} {key : RsaPublicKey} {msg sig : Bytes}
    (h : beNat key.n ≤ beNat sig) : rsaPssVerify H G sLen key msg sig = false := by
  have : ¬ beNat sig < beNat key.n := Nat.not_lt.mpr h
  simp [rsaPssVerify, rsavp1, this]

/-- RFC 8017 5.2.2 step 1 through 8.2.2 step 2b. -/
theorem rsaPkcs1Verify_range {h : SignatureHash} {key : RsaPublicKey} {msg sig : Bytes}
    (hn : beNat key.n ≤ beNat sig) : rsaPkcs1Verify h key msg sig = false := by
  have : ¬ beNat sig < beNat key.n := Nat.not_lt.mpr hn
  simp [rsaPkcs1Verify, rsavp1, this]

/-- RFC 8017 9.2: RSASSA-PKCS1-v1_5 accepts exactly the one encoded message
EMSA-PKCS1-v1_5 gives: a signature verifies only if s^e mod n, written in k
octets, is that encoding. -/
theorem rsaPkcs1Verify_true {h : SignatureHash} {key : RsaPublicKey} {msg sig : Bytes}
    (hv : rsaPkcs1Verify h key msg sig = true) :
    emsaPkcs1Encode h msg (rsaModLen key.n) =
      some (beBytes (rsaModLen key.n) (beNat sig ^ beNat key.e % beNat key.n)) := by
  have hlen : sig.length = rsaModLen key.n := by
    by_contra hc; rw [rsaPkcs1Verify_length hc] at hv; cases hv
  have hs : beNat sig < beNat key.n := by
    by_contra hc; rw [rsaPkcs1Verify_range (Nat.not_lt.mp hc)] at hv; cases hv
  have hm : beNat sig ^ beNat key.e % beNat key.n < 256 ^ rsaModLen key.n := by
    have h1 := Nat.mod_lt (beNat sig ^ beNat key.e) (by omega : 0 < beNat key.n)
    have h2 := lt_two_pow_bitLength (beNat key.n)
    have h3 : 2 ^ bitLength (beNat key.n) ≤ 256 ^ rsaModLen key.n := by
      rw [show (256 : Nat) = 2 ^ 8 by norm_num, ← Nat.pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by unfold rsaModLen rsaModBits; omega)
    omega
  simp only [rsaPkcs1Verify, hlen, ne_eq, not_true_eq_false, ite_false, rsavp1, hs, ite_true, i2osp,
    expMod_eq, hm] at hv
  cases he : emsaPkcs1Encode h msg (rsaModLen key.n) with
  | none => rw [he] at hv; cases hv
  | some em' => rw [he] at hv; rw [of_decide_eq_true hv]

end CryptoSpec
