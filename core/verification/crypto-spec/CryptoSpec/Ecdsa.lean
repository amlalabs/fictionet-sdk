module

public import CryptoSpec.KeyAgreement
public import CryptoSpec.Rsa

@[expose] public section

/-! # ECDSA on the NIST prime curves (FIPS 186-4 6, SEC 1 4.1)

ECDSA signing and verification as FIPS 186-4 6.3 and 6.4 adopt them from
ANS X9.62, written out in the steps of SEC 1 v2 4.1.3 and 4.1.4, over
secp256r1, secp384r1 and secp521r1 (`CryptoSpec.KeyAgreement`). These are
the references an implementation must equal (`CryptoImpl.Obligations`).
TLS 1.3 uses ecdsa_secp256r1_sha256, ecdsa_secp384r1_sha384 and
ecdsa_secp521r1_sha512 (RFC 8446 4.2.3); SSH uses ecdsa-sha2-nistp256,
-nistp384 and -nistp521 (RFC 5656 3.1, 6.2.1), with the same pairs.

Formats. The private key d is a `coordLen`-octet big-endian integer in
[1, n-1], as for ECDH (`nistGroup`). The public key is the uncompressed
point (SEC 1 2.3.3), which both RFC 8446 4.2.8.2 key shares and RFC 5656
3.1 public keys use. A signature is r || s, each the length of n in octets,
big-endian (the IEEE 1363 form). The protocols carry (r, s) in their own
encodings (RFC 8446 4.2.3: the DER ECDSA-Sig-Value; RFC 5656 3.1.2: two
mpints) and convert. The random input of signing is the per-message secret
k itself; how k is drawn (FIPS 186-4 B.5, or RFC 6979) is the caller's
choice. -/

namespace CryptoSpec

open Wire

/-- The length of n in octets: the length of r and of s in a signature. -/
def NistCurve.orderLen (c : NistCurve) : Nat := (bitLength c.n + 7) / 8

/-- The inverse modulo the prime order n, x^(n-2). Every n here is below
2^528. -/
def NistCurve.orderInv (c : NistCurve) (x : Nat) : Nat := powMod c.n 528 x (c.n - 2)

/-- [k]G, with k below 2^(8 coordLen). -/
def NistCurve.mulBase (c : NistCurve) (k : Nat) : EcPoint := c.mul (8 * c.coordLen) k (some (c.gx, c.gy))

/-- FIPS 186-4 6.4 (and 6.3): e is the leftmost min(N, outlen) bits of
Hash(M), N the bit length of n, as an integer (SEC 1 4.1.3 step 5). -/
def ecdsaDigestInt (c : NistCurve) (digest : Bytes) : Nat :=
  let N := bitLength c.n
  if 8 * digest.length ≤ N then beNat digest else beNat digest / 2 ^ (8 * digest.length - N)

/-- SEC 1 4.1.3 with the per-message secret k given (FIPS 186-4 6.3): refuse
unless d and k are in [1, n-1] at their lengths; R = [k]G, r = x_R mod n;
s = k^-1 (e + r d) mod n; refuse r = 0 or s = 0 ("a new value of k shall be
generated"). The output is r || s. -/
def ecdsaSignDigest (c : NistCurve) (d digest k : Bytes) : Option Bytes :=
  let dv := beNat d
  let kv := beNat k
  if ¬ (d.length = c.coordLen ∧ 1 ≤ dv ∧ dv < c.n ∧ k.length = c.orderLen ∧ 1 ≤ kv ∧ kv < c.n) then none
  else
    match c.mulBase kv with
    | none => none
    | some (x, _) =>
      let r := x % c.n
      let s := c.orderInv kv * (ecdsaDigestInt c digest + r * dv) % c.n
      if r = 0 ∨ s = 0 then none else some (beBytes c.orderLen r ++ beBytes c.orderLen s)

/-- SEC 1 4.1.4 (FIPS 186-4 6.4). The public key must be a valid point
(FIPS 186-4 6.4: the verifier has "assurance of the validity of the public
key"; SEC 1 3.2.2.1, which on these cofactor-1 curves is `NistCurve.decode`);
the signature r || s has twice the length of n; step 1, r and s are in
[1, n-1]; steps 2 to 4, e; step 5, u_1 = e w and u_2 = r w modulo n, w =
s^-1; step 5, R = [u_1]G + [u_2]Q, invalid if O; steps 6 to 8, valid
exactly when x_R mod n = r. -/
def ecdsaVerifyDigest (c : NistCurve) (pub digest sig : Bytes) : Bool :=
  if sig.length ≠ 2 * c.orderLen then false
  else
    let r := beNat (sig.take c.orderLen)
    let s := beNat (sig.drop c.orderLen)
    if ¬ (1 ≤ r ∧ r < c.n ∧ 1 ≤ s ∧ s < c.n) then false
    else
      match c.decode pub with
      | none => false
      | some Q =>
        let w := c.orderInv s
        let u1 := ecdsaDigestInt c digest * w % c.n
        let u2 := r * w % c.n
        match c.add (c.mulBase u1) (c.mul (8 * c.coordLen) u2 (some Q)) with
        | none => false
        | some (x, _) => decide (x % c.n = r)

/-- ECDSA on curve `c` with hash `h` as a signature scheme; the random input
is k. The key formats are ECDH's (`nistGroup`). -/
def ecdsa (c : NistCurve) (h : SignatureHash) : SignatureScheme Bytes Bytes where
  PrivateKeyOk := (nistGroup c).PrivateKeyOk
  publicKey := (nistGroup c).publicKey
  sign d msg k := ecdsaSignDigest c d (h.fn.digest msg) k
  verify q msg sig := ecdsaVerifyDigest c q (h.fn.digest msg) sig

/-- The curves ECDSA is used on (RFC 8446 4.2.3, RFC 5656 6.2.1). -/
inductive EcdsaCurve where
  | secp256r1 | secp384r1 | secp521r1
  deriving DecidableEq, Repr

def EcdsaCurve.curve : EcdsaCurve → NistCurve
  | .secp256r1 => CryptoSpec.secp256r1
  | .secp384r1 => CryptoSpec.secp384r1
  | .secp521r1 => CryptoSpec.secp521r1

/-! ## Refusals every verifier inherits -/

/-- SEC 1 4.1.4 step 1: r or s outside [1, n-1] is invalid. -/
theorem ecdsaVerifyDigest_range {c : NistCurve} {pub digest sig : Bytes}
    (h : ¬ (1 ≤ beNat (sig.take c.orderLen) ∧ beNat (sig.take c.orderLen) < c.n ∧
      1 ≤ beNat (sig.drop c.orderLen) ∧ beNat (sig.drop c.orderLen) < c.n)) :
    ecdsaVerifyDigest c pub digest sig = false := by
  unfold ecdsaVerifyDigest
  dsimp only
  by_cases hl : sig.length ≠ 2 * c.orderLen
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hl)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hl), ite_eq_left_of_eq_true _ _ (eq_true h)]

/-- FIPS 186-4 6.4: a public key that is not a valid point verifies nothing. -/
theorem ecdsaVerifyDigest_pub {c : NistCurve} {pub digest sig : Bytes} (h : c.decode pub = none) :
    ecdsaVerifyDigest c pub digest sig = false := by
  unfold ecdsaVerifyDigest
  dsimp only
  by_cases hl : sig.length ≠ 2 * c.orderLen
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hl)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hl), h]
    split <;> rfl

end CryptoSpec
