module

public import CryptoSpec.Hash
public import CryptoSpec.Montgomery
public import CryptoSpec.Signature

@[expose] public section

/-! # Ed25519 (RFC 8032 section 5.1)

Ed25519 as RFC 8032 5.1 defines it: the edwards25519 parameters (Table 1),
point encoding and decoding (5.1.2, 5.1.3), point addition (5.1.4), key
generation (5.1.5), signing (5.1.6) and verification (5.1.7). It is the
reference an implementation must equal (`CryptoImpl.Obligations`), so a
verifier that accepts a signature this one refuses does not meet the
specification. The verification equation has an RFC-allowed choice
(`cofactored`). Ed25519ctx and Ed25519ph are not used by TLS or SSH and are
not defined. -/

namespace CryptoSpec

open Wire

/-- RFC 8032 5.1, Table 1: d = -121665/121666 modulo p. -/
def edD : Nat := 37095705934669439343138083508754565189542113879843219016388785533085940283555

/-- RFC 8032 5.1, Table 1: L, the order of the base point. -/
def edL : Nat := 2 ^ 252 + 27742317777372353535851937790883648493

/-- RFC 8032 5.1, Table 1: the coordinates of the base point B. -/
def edBx : Nat := 15112221349535400772501151409588531511454012693041857206046113283949847762202
def edBy : Nat := 46316835694926478169428394003475163141307993866256225615783033603165251855960

/-- Subtraction modulo p25519 for residues. -/
def edFieldSub (a b : Nat) : Nat := (a % p25519 + (p25519 - b % p25519)) % p25519

/-- RFC 8032 5.1.4: a point in extended homogeneous coordinates (X, Y, Z, T),
x = X/Z, y = Y/Z, x * y = T/Z. -/
structure EdPoint where
  x : Nat
  y : Nat
  z : Nat
  t : Nat

/-- RFC 8032 5.1.4: the neutral point (0, 1). -/
def edZero : EdPoint := ⟨0, 1, 1, 0⟩

/-- An affine point (x, y) in extended coordinates. -/
def EdPoint.ofAffine (x y : Nat) : EdPoint := ⟨x, y, 1, x * y % p25519⟩

/-- RFC 8032 5.1, Table 1: the base point B. -/
def edBase : EdPoint := .ofAffine edBx edBy

/-- RFC 8032 5.1.4: point addition, complete for a = -1 (so it also doubles:
"one could just substitute equal points in the above"). -/
def edAdd (P Q : EdPoint) : EdPoint :=
  let p := p25519
  let a := edFieldSub P.y P.x * edFieldSub Q.y Q.x % p
  let b := (P.y + P.x) * (Q.y + Q.x) % p
  let c := P.t * 2 * edD * Q.t % p
  let d := P.z * 2 * Q.z % p
  let e := edFieldSub b a
  let f := edFieldSub d c
  let g := (d + c) % p
  let h := (b + a) % p
  ⟨e * f % p, g * h % p, f * g % p, e * h % p⟩

/-- [n]P by double and add over the low `bits` bits of `n`, most significant
first. -/
def edMul (bits n : Nat) (P : EdPoint) : EdPoint :=
  (List.range bits).reverse.foldl
    (fun Q i => let Q2 := edAdd Q Q; if n / 2 ^ i % 2 = 1 then edAdd Q2 P else Q2) edZero

/-- Points are equal when their affine coordinates are: X1 Z2 = X2 Z1 and
Y1 Z2 = Y2 Z1 modulo p. -/
def edEq (P Q : EdPoint) : Bool :=
  P.x * Q.z % p25519 == Q.x * P.z % p25519 && P.y * Q.z % p25519 == Q.y * P.z % p25519

/-- RFC 8032 5.1.1: the inverse x^(p-2) modulo p. -/
def edFieldInv (x : Nat) : Nat := powMod p25519 255 x (p25519 - 2)

/-- RFC 8032 5.1.2: the 32 octets of y, little-endian, with the least
significant bit of x in the most significant bit of the last octet. -/
def edEncode (P : EdPoint) : Bytes :=
  let zi := edFieldInv P.z
  let x := P.x * zi % p25519
  let y := P.y * zi % p25519
  leBytes 32 (y + 2 ^ 255 * (x % 2))

/-- RFC 8032 5.1.1: 2^((p-1)/4), a square root of -1 modulo p. -/
def edSqrtM1 : Nat := powMod p25519 255 2 ((p25519 - 1) / 4)

/-- RFC 8032 5.1.3: decoding a 32-octet string. It fails (`none`) when y is
not below p, when (y^2 - 1) / (d y^2 + 1) has no square root, and when x = 0
with x_0 = 1. -/
def edDecode (s : Bytes) : Option EdPoint :=
  if s.length ≠ 32 then none
  else
    let p := p25519
    let n := leNat s
    let x0 := n / 2 ^ 255 % 2
    let y := n % 2 ^ 255
    if p ≤ y then none
    else
      let u := edFieldSub (y * y) 1
      let v := (edD * y % p * y + 1) % p
      let v3 := v * v % p * v % p
      let v7 := v3 * v3 % p * v % p
      let x := u * v3 % p * powMod p 255 (u * v7 % p) ((p - 5) / 8) % p
      let vx2 := v * (x * x % p) % p
      let root : Option Nat :=
        if vx2 = u then some x
        else if vx2 = edFieldSub 0 u then some (x * edSqrtM1 % p)
        else none
      match root with
      | none => none
      | some x =>
        if x = 0 ∧ x0 = 1 then none
        else some (.ofAffine (if x0 ≠ x % 2 then p - x else x) y)

/-- RFC 8032 5.1.5 steps 1 to 3: the secret scalar s, from the lower 32
octets of SHA-512 of the private key, pruned. The pruning is the X25519
scalar clamping of RFC 7748 5. -/
def ed25519Scalar (priv : Bytes) : Nat := decodeScalar25519 ((sha512Digest priv).take 32)

/-- RFC 8032 5.1.6 step 1: prefix, the upper 32 octets of the hash. -/
def ed25519Prefix (priv : Bytes) : Bytes := (sha512Digest priv).drop 32

/-- RFC 8032 5.1.5: the public key, the encoding of [s]B. -/
def ed25519PublicKey (priv : Bytes) : Bytes := edEncode (edMul 256 (ed25519Scalar priv) edBase)

/-- RFC 8032 5.1.6: r from SHA-512(prefix || M); R = [r]B; k from
SHA-512(R || A || M); S = (r + k * s) mod L; the signature is R followed by
S, little-endian. -/
def ed25519Sign (priv msg : Bytes) : Bytes :=
  let r := leNat (sha512Digest (ed25519Prefix priv ++ msg)) % edL
  let R := edEncode (edMul 256 r edBase)
  let A := ed25519PublicKey priv
  let k := leNat (sha512Digest (R ++ A ++ msg)) % edL
  R ++ leBytes 32 ((r + k * ed25519Scalar priv) % edL)

/-- RFC 8032 5.1.7. Step 1: the signature is two 32-octet halves; R and the
public key A must decode, and S must be below L, else the signature is
invalid. Step 2: k is SHA-512(R || A || M) as a little-endian integer, not
reduced. Step 3: the group equation [8][S]B = [8]R + [8][k]A'; "It's
sufficient, but not required, to instead check [S]B = R + [k]A'" (the
choice `cofactored = false`). -/
def ed25519Verify (cofactored : Bool) (pub msg sig : Bytes) : Bool :=
  if sig.length ≠ 64 then false
  else
    let rs := sig.take 32
    let S := leNat (sig.drop 32)
    match edDecode rs, edDecode pub with
    | some R, some A =>
      if edL ≤ S then false
      else
        let k := leNat (sha512Digest (rs ++ pub ++ msg))
        let lhs := edMul 256 S edBase
        let rhs := edAdd R (edMul 512 k A)
        if cofactored then edEq (edMul 4 8 lhs) (edMul 4 8 rhs) else edEq lhs rhs
    | _, _ => false

/-- Ed25519 as a signature scheme. The private key is 32 octets (RFC 8032
5.1.5); signing refuses any other length. Signing is deterministic and
ignores the random input. -/
def ed25519 (cofactored : Bool) : SignatureScheme Bytes Bytes where
  PrivateKeyOk priv := priv.length = 32
  publicKey := ed25519PublicKey
  sign priv msg _ := if priv.length = 32 then some (ed25519Sign priv msg) else none
  verify := ed25519Verify cofactored

theorem length_edEncode (P : EdPoint) : (edEncode P).length = 32 := by simp [edEncode]

/-- The reference has the shape RFC 8032 5.1.5 to 5.1.7 fixes. -/
theorem ed25519_shape (cofactored : Bool) : (ed25519 cofactored).IsEd25519Shape where
  privateKeyOk _ := Iff.rfl
  length_publicKey _ _ := length_edEncode _
  sign_accepts _ _ _ h := by simp [ed25519, h]
  length_sign _ _ _ _ h := by
    simp only [ed25519] at h
    split at h
    · obtain rfl := (Option.some.inj h).symm; simp [ed25519Sign, length_edEncode]
    · cases h
  deterministic _ _ _ _ := rfl
  verify_length _ _ _ h := by simp [ed25519, ed25519Verify, h]

/-! ## RFC 8032 7.1 test data

TEST 1 to TEST 3, and three signatures derived from them that 5.1.7 makes
invalid. The checks are in `CryptoSpec.Examples`; the refusals are also
obligations (`CryptoImpl.Obligations.ed25519_rejects`). -/

def ed25519Test1Priv : Bytes := hex "9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60"
def ed25519Test1Pub : Bytes := hex "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a"
def ed25519Test1Sig : Bytes := hex ("e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e06522490155" ++
  "5fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b")
def ed25519Test2Priv : Bytes := hex "4ccd089b28ff96da9db6c346ec114e0f5b8a319f35aba624da8cf6ed4fb8a6fb"
def ed25519Test2Pub : Bytes := hex "3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c"
def ed25519Test2Msg : Bytes := hex "72"
def ed25519Test2Sig : Bytes := hex ("92a009a9f0d4cab8720e820b5f642540a2b27b5416503f8fb3762223ebdb69da" ++
  "085ac1e43e15996e458f3613d0f11d8c387b2eaeb4302aeeb00d291612bb0c00")
def ed25519Test3Priv : Bytes := hex "c5aa8df43f9f837bedb7442f31dcb7b166d38535076f094b85ce3a2e0b4458f7"
def ed25519Test3Pub : Bytes := hex "fc51cd8e6218a1a38da47ed00230f0580816ed13ba3303ac5deb911548908025"
def ed25519Test3Msg : Bytes := hex "af82"
def ed25519Test3Sig : Bytes := hex ("6291d657deec24024827e69c3abe01a30ce548a284743a445e3680d7db5ac3ac" ++
  "18ff9b538d16f290ae67f760984dc6594a7c15e9716ed28dc027beceea1ec40a")

/-- TEST 1's signature with the lowest bit of S flipped. -/
def ed25519Test1SigFlipped : Bytes :=
  ed25519Test1Sig.take 32 ++ (byte ((ed25519Test1Sig.getD 32 (byte 0)).val ^^^ 1) :: ed25519Test1Sig.drop 33)

/-- TEST 1's signature with S replaced by S + L: the group equation still
holds, and 5.1.7 step 1 ("in the range 0 <= s < L") refuses it. -/
def ed25519Test1SigSPlusL : Bytes :=
  ed25519Test1Sig.take 32 ++ leBytes 32 (leNat (ed25519Test1Sig.drop 32) + edL)

/-- TEST 2's message changed from 0x72 to 0x73. -/
def ed25519Test2MsgChanged : Bytes := hex "73"

/-- RFC 8032 5.1.7 step 1: an S of L or more is refused, whatever the rest. -/
theorem ed25519Verify_S_range (cofactored : Bool) (pub msg sig : Bytes) (h : edL ≤ leNat (sig.drop 32)) :
    ed25519Verify cofactored pub msg sig = false := by
  unfold ed25519Verify
  split
  · rfl
  · simp only
    cases edDecode (sig.take 32) <;> cases edDecode pub <;> simp [h]

end CryptoSpec
