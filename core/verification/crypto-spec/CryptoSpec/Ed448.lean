module
public import CryptoSpec.Keccak
public import CryptoSpec.Montgomery
public import CryptoSpec.Signature

@[expose] public section

/-! # Ed448 (RFC 8032 section 5.2)

Ed448 as RFC 8032 5.2 defines it: the edwards448 parameters (Table 2), point
encoding and decoding (5.2.2, 5.2.3), point addition (5.2.4), key
generation (5.2.5), signing (5.2.6) and verification (5.2.7), with phflag 0
and the empty context, the "PureEdDSA" form TLS 1.3 (RFC 8446 4.2.3) and
X.509 (RFC 8410 6) use. It is the reference an implementation must equal,
so a verifier that accepts a signature this one refuses does not meet the
specification. The verification equation has an RFC-allowed choice
(`cofactored`). Ed448ph is not used by TLS or X.509 and is not defined. -/

namespace CryptoSpec

open Wire

/- RFC text (verbatim):
RFC 8032 5.2:
   Ed448 is EdDSA instantiated with:

   +-----------+-------------------------------------------------------+
   | Parameter | Value                                                 |
   +-----------+-------------------------------------------------------+
   |     p     | p of edwards448 in [RFC7748] (i.e., 2^448 - 2^224 -   |
   |           | 1)                                                    |
   |     b     | 456                                                   |
   |  encoding | 455-bit little-endian encoding of {0, 1, ..., p-1}    |
   |  of GF(p) |                                                       |
   |    H(x)   | SHAKE256(dom4(phflag,context)||x, 114)                |
   |   phflag  | 0                                                     |
   |     c     | base 2 logarithm of cofactor of edwards448 in         |
   |           | [RFC7748] (i.e., 2)                                   |
   |     n     | 447                                                   |
   |     d     | d of edwards448 in [RFC7748] (i.e., -39081)           |
   |     a     | 1                                                     |
   |     B     | (X(P),Y(P)) of edwards448 in [RFC7748] (i.e., (224580 |
   |           | 04029592430018760433409989603624678964163256413424612 |
   |           | 54616869504154674060329090291928693579532825780320751 |
   |           | 46446173674602635247710, 2988192100784814926760179304 |
   |           | 43930673437544040154080242095928241372331506189835876 |
   |           | 00353687865541878473398230323350346250053154506283266 |
   |           | 0))                                                   |
   |     L     | order of edwards448 in [RFC7748] (i.e., 2^446 - 13818 |
   |           | 06680989511535200738674851542688033669247488217860989 |
   |           | 4547503885).                                          |
   |   PH(x)   | x (i.e., the identity function)                       |
   +-----------+-------------------------------------------------------+

                       Table 2: Parameters of Ed448
-/
/-- RFC 8032 5.2, Table 2: d = -39081 modulo p. -/
def ed448D : Nat := p448 - 39081

/- RFC text (verbatim):
RFC 8032 5.2:
   |     L     | order of edwards448 in [RFC7748] (i.e., 2^446 - 13818 |
   |           | 06680989511535200738674851542688033669247488217860989 |
   |           | 4547503885).                                          |
-/
/-- RFC 8032 5.2, Table 2: L, the order of the base point. -/
def ed448L : Nat := 2 ^ 446 - 13818066809895115352007386748515426880336692474882178609894547503885

/- RFC text (verbatim):
RFC 8032 5.2:
   |     B     | (X(P),Y(P)) of edwards448 in [RFC7748] (i.e., (224580 |
   |           | 04029592430018760433409989603624678964163256413424612 |
   |           | 54616869504154674060329090291928693579532825780320751 |
   |           | 46446173674602635247710, 2988192100784814926760179304 |
   |           | 43930673437544040154080242095928241372331506189835876 |
   |           | 00353687865541878473398230323350346250053154506283266 |
   |           | 0))                                                   |
-/
/-- RFC 8032 5.2, Table 2: the coordinates of the base point B. -/
def ed448Bx : Nat :=
  224580040295924300187604334099896036246789641632564134246125461686950415467406032909029192869357953282578032075146446173674602635247710
def ed448By : Nat :=
  298819210078481492676017930443930673437544040154080242095928241372331506189835876003536878655418784733982303233503462500531545062832660

/- No RFC rule: subtraction modulo p448 for residues -/
def ed448Sub (a b : Nat) : Nat := (a % p448 + (p448 - b % p448)) % p448

/- RFC text (verbatim):
RFC 8032 5.2.4:
   For point addition, the following method is recommended.  A point
   (x,y) is represented in projective coordinates (X, Y, Z), with
   x = X/Z, y = Y/Z.

   The neutral point is (0,1), or equivalently in projective coordinates
   (0, Z, Z) for any non-zero Z.
-/
/-- RFC 8032 5.2.4: a point in projective coordinates (X, Y, Z). -/
structure Ed448Point where
  x : Nat
  y : Nat
  z : Nat

/- RFC text (verbatim):
RFC 8032 5.2.4:
   The neutral point is (0,1), or equivalently in projective coordinates
   (0, Z, Z) for any non-zero Z.
-/
def ed448Zero : Ed448Point := ⟨0, 1, 1⟩

/- RFC text (verbatim):
RFC 8032 5.2:
   |     B     | (X(P),Y(P)) of edwards448 in [RFC7748] (i.e., (224580 |
-/
def ed448Base : Ed448Point := ⟨ed448Bx, ed448By, 1⟩

/- RFC text (verbatim):
RFC 8032 5.2.4:
   The following formulas for adding two points, (x3,y3) =
   (x1,y1)+(x2,y2) on untwisted Edwards curve (i.e., a=1) with non-
   square d, are described in Section 4 of [Faster-ECC] and in
   [EFD-ADD].  They are complete, i.e., they work for any pair of valid
   input points.

                 A = Z1*Z2
                 B = A^2
                 C = X1*X2
                 D = Y1*Y2
                 E = d*C*D
                 F = B-E
                 G = B+E
                 H = (X1+Y1)*(X2+Y2)
                 X3 = A*F*(H-C-D)
                 Y3 = A*G*(D-C)
                 Z3 = F*G

   Again, similar to the other curve, doubling formulas can be obtained
   by substituting equal points, turning four multiplications into
   squares.
-/
/-- RFC 8032 5.2.4: complete point addition (so it also doubles). -/
def ed448Add (P Q : Ed448Point) : Ed448Point :=
  let p := p448
  let a := P.z * Q.z % p
  let b := a * a % p
  let c := P.x * Q.x % p
  let d := P.y * Q.y % p
  let e := ed448D * c % p * d % p
  let f := ed448Sub b e
  let g := (b + e) % p
  let h := (P.x + P.y) * (Q.x + Q.y) % p
  ⟨a * f % p * ed448Sub (ed448Sub h c) d % p, a * g % p * ed448Sub d c % p, f * g % p⟩

/- No RFC rule: [n]P by double and add over the low `bits` bits of `n`, most significant first -/
def ed448Mul (bits n : Nat) (P : Ed448Point) : Ed448Point :=
  (List.range bits).reverse.foldl
    (fun Q i => let Q2 := ed448Add Q Q; if n / 2 ^ i % 2 = 1 then ed448Add Q2 P else Q2) ed448Zero

/- RFC text (verbatim):
RFC 8032 5.2.4:
   For point addition, the following method is recommended.  A point
   (x,y) is represented in projective coordinates (X, Y, Z), with
   x = X/Z, y = Y/Z.
-/
/-- Points are equal when their affine coordinates are: X1 Z2 = X2 Z1 and
Y1 Z2 = Y2 Z1 modulo p. -/
def ed448Eq (P Q : Ed448Point) : Bool :=
  P.x * Q.z % p448 == Q.x * P.z % p448 && P.y * Q.z % p448 == Q.y * P.z % p448

/- RFC text (verbatim):
RFC 8032 5.2.1:
   For inversion modulo p, it
   is recommended to use the identity x^-1 = x^(p-2) (mod p).
-/
def ed448Inv (x : Nat) : Nat := powMod p448 448 x (p448 - 2)

/- RFC text (verbatim):
RFC 8032 5.2.2:
   All values are coded as octet strings, and integers are coded using
   little-endian convention, i.e., a 57-octet string h h[0],...h[56]
   represents the integer h[0] + 2^8 * h[1] + ... + 2^448 * h[56].

   A curve point (x,y), with coordinates in the range 0 <= x,y < p, is
   coded as follows.  First, encode the y-coordinate as a little-endian
   string of 57 octets.  The final octet is always zero.  To form the
   encoding of the point, copy the least significant bit of the
   x-coordinate to the most significant bit of the final octet.
-/
def ed448Encode (P : Ed448Point) : Bytes :=
  let zi := ed448Inv P.z
  let x := P.x * zi % p448
  let y := P.y * zi % p448
  leBytes 57 (y + 2 ^ 455 * (x % 2))

/- RFC text (verbatim):
RFC 8032 5.2.3:
   Decoding a point, given as a 57-octet string, is a little more
   complicated.

   1.  First, interpret the string as an integer in little-endian
       representation.  Bit 455 of this number is the least significant
       bit of the x-coordinate, and denote this value x_0.  The
       y-coordinate is recovered simply by clearing this bit.  If the
       resulting value is >= p, decoding fails.

   2.  To recover the x-coordinate, the curve equation implies
       x^2 = (y^2 - 1) / (d y^2 - 1) (mod p).  The denominator is always
       non-zero mod p.  Let u = y^2 - 1 and v = d y^2 - 1.  To compute
       the square root of (u/v), the first step is to compute the
       candidate root x = (u/v)^((p+1)/4).  This can be done using the
       following trick, to use a single modular powering for both the
       inversion of v and the square root:

                          (p+1)/4    3            (p-3)/4
                 x = (u/v)        = u  v (u^5 v^3)         (mod p)

   3.  If v * x^2 = u, the recovered x-coordinate is x.  Otherwise, no
       square root exists, and the decoding fails.

   4.  Finally, use the x_0 bit to select the right square root.  If
       x = 0, and x_0 = 1, decoding fails.  Otherwise, if x_0 != x mod
       2, set x <-- p - x.  Return the decoded point (x,y).
-/
def ed448Decode (s : Bytes) : Option Ed448Point :=
  if s.length ≠ 57 then none
  else
    let p := p448
    let n := leNat s
    let x0 := n / 2 ^ 455 % 2
    let y := n % 2 ^ 455
    if p ≤ y then none
    else
      let u := ed448Sub (y * y % p) 1
      let v := ed448Sub (ed448D * (y * y % p) % p) 1
      let u3 := u * u % p * u % p
      let u5v3 := u3 * u % p * u % p * (v * v % p * v % p) % p
      let x := u3 * v % p * powMod p 448 u5v3 ((p - 3) / 4) % p
      if v * (x * x % p) % p ≠ u then none
      else if x = 0 ∧ x0 = 1 then none
      else some ⟨if x0 ≠ x % 2 then p - x else x, y, 1⟩

/- RFC text (verbatim):
RFC 8032 2:
   dom4(x, y)     The octet string "SigEd448" || octet(x) ||
                  octet(OLEN(y)) || y, where x is in range 0-255 and y
                  is an octet string of at most 255 octets.  "SigEd448"
                  is in ASCII (8 octets).

RFC 8032 5.2:
   |    H(x)   | SHAKE256(dom4(phflag,context)||x, 114)                |
   |   phflag  | 0                                                     |

   Value of context is set by signer and verifier (maximum of 255
   octets; the default is empty string) and has to match octet by octet
   for verification to be successful.
-/
/-- dom4(0, ""), the prefix of every Ed448 hash with the empty context. -/
def ed448Dom : Bytes := ascii "SigEd448" ++ [byte 0, byte 0]

/- RFC text (verbatim):
RFC 8032 5.2.5:
   1.  Hash the 57-byte private key using SHAKE256(x, 114), storing the
       digest in a 114-octet large buffer, denoted h.  Only the lower 57
       bytes are used for generating the public key.

   2.  Prune the buffer: The two least significant bits of the first
       octet are cleared, all eight bits the last octet are cleared, and
       the highest bit of the second to last octet is set.

   3.  Interpret the buffer as the little-endian integer, forming a
       secret scalar s.  Perform a known-base-point scalar
       multiplication [s]B.
-/
def ed448Scalar (priv : Bytes) : Nat :=
  let h := (shake256 priv 114).take 57
  let n := leNat h
  -- Clear the two low bits of octet 0, all of octet 56, then set bit 7 of octet 55.
  (n % 2 ^ 448 - n % 4) % 2 ^ 447 + 2 ^ 447

/- RFC text (verbatim):
RFC 8032 5.2.6:
   1.  Hash the private key, 57 octets, using SHAKE256(x, 114).  Let h
       denote the resulting digest.  Construct the secret scalar s from
       the first half of the digest, and the corresponding public key A,
       as described in the previous section.  Let prefix denote the
       second half of the hash digest, h[57],...,h[113].
-/
def ed448Prefix (priv : Bytes) : Bytes := (shake256 priv 114).drop 57

/- RFC text (verbatim):
RFC 8032 5.2.5:
   4.  The public key A is the encoding of the point [s]B.  First encode
       the y-coordinate (in the range 0 <= y < p) as a little-endian
       string of 57 octets.  The most significant bit of the final octet
       is always zero.  To form the encoding of the point [s]B, copy the
       least significant bit of the x coordinate to the most significant
       bit of the final octet.  The result is the public key.
-/
def ed448PublicKey (priv : Bytes) : Bytes := ed448Encode (ed448Mul 448 (ed448Scalar priv) ed448Base)

/- RFC text (verbatim):
RFC 8032 5.2.6:
   2.  Compute SHAKE256(dom4(F, C) || prefix || PH(M), 114), where M is
       the message to be signed, F is 1 for Ed448ph, 0 for Ed448, and C
       is the context to use.  Interpret the 114-octet digest as a
       little-endian integer r.

   3.  Compute the point [r]B.  For efficiency, do this by first
       reducing r modulo L, the group order of B.  Let the string R be
       the encoding of this point.

   4.  Compute SHAKE256(dom4(F, C) || R || A || PH(M), 114), and
       interpret the 114-octet digest as a little-endian integer k.

   5.  Compute S = (r + k * s) mod L.  For efficiency, again reduce k
       modulo L first.

   6.  Form the signature of the concatenation of R (57 octets) and the
       little-endian encoding of S (57 octets; the ten most significant
       bits of the final octets are always zero).
-/
def ed448Sign (priv msg : Bytes) : Bytes :=
  let r := leNat (shake256 (ed448Dom ++ ed448Prefix priv ++ msg) 114) % ed448L
  let R := ed448Encode (ed448Mul 448 r ed448Base)
  let A := ed448PublicKey priv
  let k := leNat (shake256 (ed448Dom ++ R ++ A ++ msg) 114) % ed448L
  R ++ leBytes 57 ((r + k * ed448Scalar priv) % ed448L)

/- RFC text (verbatim):
RFC 8032 5.2.7:
   1.  To verify a signature on a message M using context C and public
       key A, with F being 0 for Ed448 and 1 for Ed448ph, first split
       the signature into two 57-octet halves.  Decode the first half as
       a point R, and the second half as an integer S, in the range 0 <=
       s < L.  Decode the public key A as point A'.  If any of the
       decodings fail (including S being out of range), the signature is
       invalid.

   2.  Compute SHAKE256(dom4(F, C) || R || A || PH(M), 114), and
       interpret the 114-octet digest as a little-endian integer k.

   3.  Check the group equation [4][S]B = [4]R + [4][k]A'.  It's
       sufficient, but not required, to instead check [S]B = R + [k]A'.
-/
/-- RFC 8032 5.2.7 with F = 0 and the empty context C. A signature that is
not two 57-octet halves does not split and is invalid. k is not reduced
(it has 912 bits). `cofactored` chooses the step 3 equation: the group
equation with [4], or the sufficient check without it. -/
def ed448Verify (cofactored : Bool) (pub msg sig : Bytes) : Bool :=
  if sig.length ≠ 114 then false
  else
    let rs := sig.take 57
    let S := leNat (sig.drop 57)
    match ed448Decode rs, ed448Decode pub with
    | some R, some A =>
      if ed448L ≤ S then false
      else
        let k := leNat (shake256 (ed448Dom ++ rs ++ pub ++ msg) 114)
        let lhs := ed448Mul 448 S ed448Base
        let rhs := ed448Add R (ed448Mul 912 k A)
        if cofactored then ed448Eq (ed448Mul 3 4 lhs) (ed448Mul 3 4 rhs) else ed448Eq lhs rhs
    | _, _ => false

/- RFC text (verbatim):
RFC 8032 5.2.5:
   The private key is 57 octets (456 bits, corresponding to b) of
   cryptographically secure random data.
-/
/-- Ed448 as a signature scheme. The private key is 57 octets; signing
refuses any other length. Signing is deterministic and ignores the random
input. -/
def ed448 (cofactored : Bool) : SignatureScheme Bytes Bytes where
  PrivateKeyOk priv := priv.length = 57
  publicKey := ed448PublicKey
  sign priv msg _ := if priv.length = 57 then some (ed448Sign priv msg) else none
  verify := ed448Verify cofactored

/- RFC text (verbatim):
RFC 8032 5.2.7:
   1.  To verify a signature on a message M using context C and public
       key A, with F being 0 for Ed448 and 1 for Ed448ph, first split
       the signature into two 57-octet halves.
-/
/-- RFC 8032 5.2.7 step 1: a signature that is not 114 octets is invalid. -/
theorem ed448Verify_length (cofactored : Bool) (pub msg sig : Bytes) (h : sig.length ≠ 114) :
    ed448Verify cofactored pub msg sig = false := by
  simp [ed448Verify, h]

/- RFC text (verbatim):
RFC 8032 5.2.7:
   Decode the first half as
       a point R, and the second half as an integer S, in the range 0 <=
       s < L.  Decode the public key A as point A'.  If any of the
       decodings fail (including S being out of range), the signature is
       invalid.
-/
/-- RFC 8032 5.2.7 step 1: an S of L or more is refused, whatever the rest. -/
theorem ed448Verify_S_range (cofactored : Bool) (pub msg sig : Bytes)
    (h : ed448L ≤ leNat (sig.drop 57)) : ed448Verify cofactored pub msg sig = false := by
  unfold ed448Verify
  split
  · rfl
  · simp only
    cases ed448Decode (sig.take 57) <;> cases ed448Decode pub <;> simp [h]

/-! ## RFC 8032 7.4 test data -/

/- RFC text (verbatim):
RFC 8032 7.4:
   -----Blank

   ALGORITHM:
   Ed448

   SECRET KEY:
   6c82a562cb808d10d632be89c8513ebf
   6c929f34ddfa8c9f63c9960ef6e348a3
   528c8a3fcc2f044e39a3fc5b94492f8f
   032e7549a20098f95b

   PUBLIC KEY:
   5fd7449b59b461fd2ce787ec616ad46a
   1da1342485a70e1f8a0ea75d80e96778
   edf124769b46c7061bd6783df1e50f6c
   d1fa1abeafe8256180

   MESSAGE (length 0 bytes):

   SIGNATURE:
   533a37f6bbe457251f023c0d88f976ae
   2dfb504a843e34d2074fd823d41a591f
   2b233f034f628281f2fd7a22ddd47d78
   28c59bd0a21bfd3980ff0d2028d4b18a
   9df63e006c5d1c2d345b925d8dc00b41
   04852db99ac5c7cdda8530a113a0f4db
   b61149f05a7363268c71d95808ff2e65
   2600
-/
def ed448TestBlankPriv : Bytes := hex ("6c82a562cb808d10d632be89c8513ebf6c929f34ddfa8c9f63c9960ef6e348a3" ++
  "528c8a3fcc2f044e39a3fc5b94492f8f032e7549a20098f95b")
/- No RFC rule: an RFC 8032 7.4 test vector value -/
def ed448TestBlankPub : Bytes := hex ("5fd7449b59b461fd2ce787ec616ad46a1da1342485a70e1f8a0ea75d80e96778" ++
  "edf124769b46c7061bd6783df1e50f6cd1fa1abeafe8256180")
/- No RFC rule: an RFC 8032 7.4 test vector value -/
def ed448TestBlankSig : Bytes := hex ("533a37f6bbe457251f023c0d88f976ae2dfb504a843e34d2074fd823d41a591f" ++
  "2b233f034f628281f2fd7a22ddd47d7828c59bd0a21bfd3980ff0d2028d4b18a" ++
  "9df63e006c5d1c2d345b925d8dc00b4104852db99ac5c7cdda8530a113a0f4db" ++
  "b61149f05a7363268c71d95808ff2e652600")

/- RFC text (verbatim):
RFC 8032 7.4:
   -----1 octet

   ALGORITHM:
   Ed448

   SECRET KEY:
   c4eab05d357007c632f3dbb48489924d
   552b08fe0c353a0d4a1f00acda2c463a
   fbea67c5e8d2877c5e3bc397a659949e
   f8021e954e0a12274e

   PUBLIC KEY:
   43ba28f430cdff456ae531545f7ecd0a
   c834a55d9358c0372bfa0c6c6798c086
   6aea01eb00742802b8438ea4cb82169c
   235160627b4c3a9480

   MESSAGE (length 1 byte):
   03

   SIGNATURE:
   26b8f91727bd62897af15e41eb43c377
   efb9c610d48f2335cb0bd0087810f435
   2541b143c4b981b7e18f62de8ccdf633
   fc1bf037ab7cd779805e0dbcc0aae1cb
   cee1afb2e027df36bc04dcecbf154336
   c19f0af7e0a6472905e799f1953d2a0f
   f3348ab21aa4adafd1d234441cf807c0
   3a00
-/
def ed448Test1Priv : Bytes := hex ("c4eab05d357007c632f3dbb48489924d552b08fe0c353a0d4a1f00acda2c463a" ++
  "fbea67c5e8d2877c5e3bc397a659949ef8021e954e0a12274e")
/- No RFC rule: an RFC 8032 7.4 test vector value -/
def ed448Test1Pub : Bytes := hex ("43ba28f430cdff456ae531545f7ecd0ac834a55d9358c0372bfa0c6c6798c086" ++
  "6aea01eb00742802b8438ea4cb82169c235160627b4c3a9480")
/- No RFC rule: an RFC 8032 7.4 test vector value -/
def ed448Test1Msg : Bytes := hex "03"
/- No RFC rule: an RFC 8032 7.4 test vector value -/
def ed448Test1Sig : Bytes := hex ("26b8f91727bd62897af15e41eb43c377efb9c610d48f2335cb0bd0087810f435" ++
  "2541b143c4b981b7e18f62de8ccdf633fc1bf037ab7cd779805e0dbcc0aae1cb" ++
  "cee1afb2e027df36bc04dcecbf154336c19f0af7e0a6472905e799f1953d2a0f" ++
  "f3348ab21aa4adafd1d234441cf807c03a00")

end CryptoSpec
