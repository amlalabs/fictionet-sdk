module

public import CryptoSpec.Bytes

@[expose] public section

/-! # Hash functions

A hash function is a parameter of every construction in this package
(`HashFn`): HMAC, HKDF and the key derivations are stated, and proved, for any
hash that meets `HashFn.Valid`. The four hashes the protocols name are written
out after it (FIPS 180-4, as RFC 6234 reproduces it), so the RFC examples can
be evaluated and so an implementation can be required to equal one of them. -/

namespace CryptoSpec

open Wire

/-- A hash function H as RFC 2104 section 2 describes it: `digest` maps any
octet string to `outLen` octets (L, HashLen in RFC 5869 2.2), computed by
iterating a compression function on blocks of `blockLen` octets (B). -/
structure HashFn where
  digest : Bytes → Bytes
  outLen : Nat
  blockLen : Nat

/-- What every construction here needs of its hash. RFC 2104 section 2: the
output has L octets, and a key longer than B is replaced by its L-octet hash,
which then fits the block (L ≤ B; 20 ≤ 64 for SHA-1, 32 ≤ 64 and 48, 64 ≤ 128
for SHA-2). RFC 5869 2.3 divides by HashLen, so L is positive. -/
structure HashFn.Valid (H : HashFn) : Prop where
  outLen_pos : 0 < H.outLen
  outLen_le_blockLen : H.outLen ≤ H.blockLen
  length_digest : ∀ m, (H.digest m).length = H.outLen

/-! ## The FIPS 180-4 hashes (RFC 6234)

These are references, not implementations: they say which function each name
denotes. They are written for clarity and evaluated only on the RFC
examples. -/

/-- RFC 6234 4.1 and 4.2: append the bit "1" (the octet 0x80), the fewest zero
octets that leave room for the length, and the message length in bits as a
`lenBytes`-octet big-endian number, so the result is a whole number of
`blockLen`-octet blocks. -/
def mdPad (blockLen lenBytes : Nat) (msg : Bytes) : Bytes :=
  msg ++ [byte 0x80] ++ zeros ((2 * blockLen - lenBytes - 1 - msg.length % blockLen) % blockLen) ++
    beBytes lenBytes (8 * msg.length)

/-- Consecutive `n`-octet blocks of `l` (`fuel` bounds the recursion; the
callers pass the length). -/
def chunks (n : Nat) : Nat → Bytes → List Bytes
  | 0, _ => []
  | fuel + 1, l => if l.isEmpty then [] else l.take n :: chunks n fuel (l.drop n)

/-- A 32-bit word from four big-endian octets. -/
def word32 (b : Bytes) : UInt32 := (beNat b).toUInt32

/-- A 64-bit word from eight big-endian octets. -/
def word64 (b : Bytes) : UInt64 := (beNat b).toUInt64

namespace Sha1

/-- RFC 6234 5.1 constants K(t). -/
def k (t : Nat) : UInt32 :=
  if t < 20 then 0x5a827999 else if t < 40 then 0x6ed9eba1
  else if t < 60 then 0x8f1bbcdc else 0xca62c1d6

/-- RFC 6234 5.1 functions f(t; B, C, D): CH, PARITY, MAJ, PARITY. -/
def f (t : Nat) (b c d : UInt32) : UInt32 :=
  if t < 20 then (b &&& c) ^^^ ((~~~ b) &&& d)
  else if t < 40 then b ^^^ c ^^^ d
  else if t < 60 then (b &&& c) ^^^ (b &&& d) ^^^ (c &&& d)
  else b ^^^ c ^^^ d

def rotl (x n : UInt32) : UInt32 := (x <<< n) ||| (x >>> (32 - n))

/-- RFC 6234 6.1: H(0). -/
def h0 : List UInt32 := [0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476, 0xc3d2e1f0]

/-- RFC 6234 6.1 step 1: the message schedule W(0) to W(79). -/
def schedule (block : Bytes) : Array UInt32 :=
  let w := ((List.range 16).map fun i => word32 ((block.drop (4 * i)).take 4)).toArray
  (List.range 64).foldl (fun (w : Array UInt32) i =>
    let t := i + 16
    w.push (rotl (w.getD (t - 3) 0 ^^^ w.getD (t - 8) 0 ^^^ w.getD (t - 14) 0 ^^^
      w.getD (t - 16) 0) 1)) w

/-- RFC 6234 6.1 steps 2 to 4 on one block. -/
def compress (h : List UInt32) (block : Bytes) : List UInt32 :=
  let w := schedule block
  let r := (List.range 80).foldl (fun (s : UInt32 × UInt32 × UInt32 × UInt32 × UInt32) t =>
    let (a, b, c, d, e) := s
    (rotl a 5 + f t b c d + e + w.getD t 0 + k t, a, rotl b 30, c, d))
    (h.getD 0 0, h.getD 1 0, h.getD 2 0, h.getD 3 0, h.getD 4 0)
  let (a, b, c, d, e) := r
  List.zipWith (· + ·) h [a, b, c, d, e]

end Sha1

namespace Sha256

/-- RFC 6234 5.1 constants K0 to K63. -/
def k : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

def rotr (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

/-- RFC 6234 6.1: H(0) for SHA-256. -/
def h0 : List UInt32 :=
  [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

/-- RFC 6234 6.2 step 1: W0 to W63. -/
def schedule (block : Bytes) : Array UInt32 :=
  let w := ((List.range 16).map fun i => word32 ((block.drop (4 * i)).take 4)).toArray
  (List.range 48).foldl (fun (w : Array UInt32) i =>
    let t := i + 16
    let x := w.getD (t - 15) 0
    let y := w.getD (t - 2) 0
    let s0 := rotr x 7 ^^^ rotr x 18 ^^^ (x >>> 3)
    let s1 := rotr y 17 ^^^ rotr y 19 ^^^ (y >>> 10)
    w.push (s1 + w.getD (t - 7) 0 + s0 + w.getD (t - 16) 0)) w

/-- RFC 6234 6.2 steps 2 to 4 on one block. -/
def compress (h : List UInt32) (block : Bytes) : List UInt32 :=
  let w := schedule block
  let r := (List.range 64).foldl (fun (s : List UInt32) t =>
    let a := s.getD 0 0; let b := s.getD 1 0; let c := s.getD 2 0; let d := s.getD 3 0
    let e := s.getD 4 0; let f := s.getD 5 0; let g := s.getD 6 0; let hh := s.getD 7 0
    let t1 := hh + (rotr e 6 ^^^ rotr e 11 ^^^ rotr e 25) + ((e &&& f) ^^^ ((~~~ e) &&& g)) +
      k.getD t 0 + w.getD t 0
    let t2 := (rotr a 2 ^^^ rotr a 13 ^^^ rotr a 22) + ((a &&& b) ^^^ (a &&& c) ^^^ (b &&& c))
    [t1 + t2, a, b, c, d + t1, e, f, g]) h
  List.zipWith (· + ·) h r

end Sha256

namespace Sha512

/-- RFC 6234 5.2 constants K0 to K79. -/
def k : Array UInt64 := #[
  0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc,
  0x3956c25bf348b538, 0x59f111f1b605d019, 0x923f82a4af194f9b, 0xab1c5ed5da6d8118,
  0xd807aa98a3030242, 0x12835b0145706fbe, 0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2,
  0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235, 0xc19bf174cf692694,
  0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65,
  0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5,
  0x983e5152ee66dfab, 0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4,
  0xc6e00bf33da88fc2, 0xd5a79147930aa725, 0x06ca6351e003826f, 0x142929670a0e6e70,
  0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed, 0x53380d139d95b3df,
  0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b,
  0xa2bfe8a14cf10364, 0xa81a664bbc423001, 0xc24b8b70d0f89791, 0xc76c51a30654be30,
  0xd192e819d6ef5218, 0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8,
  0x19a4c116b8d2d0c8, 0x1e376c085141ab53, 0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8,
  0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb, 0x5b9cca4f7763e373, 0x682e6ff3d6b2b8a3,
  0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec,
  0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b,
  0xca273eceea26619c, 0xd186b8c721c0c207, 0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178,
  0x06f067aa72176fba, 0x0a637dc5a2c898a6, 0x113f9804bef90dae, 0x1b710b35131c471b,
  0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc, 0x431d67c49c100d4c,
  0x4cc5d4becb3e42b6, 0x597f299cfc657e2a, 0x5fcb6fab3ad6faec, 0x6c44198c4a475817]

def rotr (x n : UInt64) : UInt64 := (x >>> n) ||| (x <<< (64 - n))

/-- RFC 6234 6.3: H(0) for SHA-384. -/
def h0_384 : List UInt64 :=
  [0xcbbb9d5dc1059ed8, 0x629a292a367cd507, 0x9159015a3070dd17, 0x152fecd8f70e5939,
   0x67332667ffc00b31, 0x8eb44a8768581511, 0xdb0c2e0d64f98fa7, 0x47b5481dbefa4fa4]

/-- RFC 6234 6.3: H(0) for SHA-512. -/
def h0_512 : List UInt64 :=
  [0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
   0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179]

/-- RFC 6234 6.4 step 1: W0 to W79. -/
def schedule (block : Bytes) : Array UInt64 :=
  let w := ((List.range 16).map fun i => word64 ((block.drop (8 * i)).take 8)).toArray
  (List.range 64).foldl (fun (w : Array UInt64) i =>
    let t := i + 16
    let x := w.getD (t - 15) 0
    let y := w.getD (t - 2) 0
    let s0 := rotr x 1 ^^^ rotr x 8 ^^^ (x >>> 7)
    let s1 := rotr y 19 ^^^ rotr y 61 ^^^ (y >>> 6)
    w.push (s1 + w.getD (t - 7) 0 + s0 + w.getD (t - 16) 0)) w

/-- RFC 6234 6.4 steps 2 to 4 on one block. -/
def compress (h : List UInt64) (block : Bytes) : List UInt64 :=
  let w := schedule block
  let r := (List.range 80).foldl (fun (s : List UInt64) t =>
    let a := s.getD 0 0; let b := s.getD 1 0; let c := s.getD 2 0; let d := s.getD 3 0
    let e := s.getD 4 0; let f := s.getD 5 0; let g := s.getD 6 0; let hh := s.getD 7 0
    let t1 := hh + (rotr e 14 ^^^ rotr e 18 ^^^ rotr e 41) + ((e &&& f) ^^^ ((~~~ e) &&& g)) +
      k.getD t 0 + w.getD t 0
    let t2 := (rotr a 28 ^^^ rotr a 34 ^^^ rotr a 39) + ((a &&& b) ^^^ (a &&& c) ^^^ (b &&& c))
    [t1 + t2, a, b, c, d + t1, e, f, g]) h
  List.zipWith (· + ·) h r

end Sha512

/-- The digest octets of the final hash value: each word big-endian, the
first `n` words (SHA-384 keeps six of its eight). -/
def wordsOut32 (n : Nat) (h : List UInt32) : Bytes :=
  ((List.range n).map fun i => beBytes 4 (h.getD i 0).toNat).flatten

def wordsOut64 (n : Nat) (h : List UInt64) : Bytes :=
  ((List.range n).map fun i => beBytes 8 (h.getD i 0).toNat).flatten

/-- SHA-1 (RFC 6234 6.1): 20 octets, 64-octet blocks. -/
def sha1Digest (m : Bytes) : Bytes :=
  let p := mdPad 64 8 m
  wordsOut32 5 ((chunks 64 p.length p).foldl Sha1.compress Sha1.h0)

/-- SHA-256 (RFC 6234 6.2): 32 octets, 64-octet blocks. -/
def sha256Digest (m : Bytes) : Bytes :=
  let p := mdPad 64 8 m
  wordsOut32 8 ((chunks 64 p.length p).foldl Sha256.compress Sha256.h0)

/-- SHA-384 (RFC 6234 6.4, 6.3): SHA-512's rounds from H(0) for SHA-384,
truncated to 48 octets. -/
def sha384Digest (m : Bytes) : Bytes :=
  let p := mdPad 128 16 m
  wordsOut64 6 ((chunks 128 p.length p).foldl Sha512.compress Sha512.h0_384)

/-- SHA-512 (RFC 6234 6.4): 64 octets, 128-octet blocks. -/
def sha512Digest (m : Bytes) : Bytes :=
  let p := mdPad 128 16 m
  wordsOut64 8 ((chunks 128 p.length p).foldl Sha512.compress Sha512.h0_512)

def sha1 : HashFn := ⟨sha1Digest, 20, 64⟩
def sha256 : HashFn := ⟨sha256Digest, 32, 64⟩
def sha384 : HashFn := ⟨sha384Digest, 48, 128⟩
def sha512 : HashFn := ⟨sha512Digest, 64, 128⟩

theorem length_wordsOut32 (n : Nat) (h : List UInt32) : (wordsOut32 n h).length = 4 * n := by
  simp [wordsOut32, List.length_flatten, Function.comp_def, List.map_const', List.sum_replicate]
  omega

theorem length_wordsOut64 (n : Nat) (h : List UInt64) : (wordsOut64 n h).length = 8 * n := by
  simp [wordsOut64, List.length_flatten, Function.comp_def, List.map_const', List.sum_replicate]
  omega

theorem sha1_valid : sha1.Valid :=
  ⟨by decide, by decide, fun m => by simp [sha1, sha1Digest, length_wordsOut32]⟩
theorem sha256_valid : sha256.Valid :=
  ⟨by decide, by decide, fun m => by simp [sha256, sha256Digest, length_wordsOut32]⟩
theorem sha384_valid : sha384.Valid :=
  ⟨by decide, by decide, fun m => by simp [sha384, sha384Digest, length_wordsOut64]⟩
theorem sha512_valid : sha512.Valid :=
  ⟨by decide, by decide, fun m => by simp [sha512, sha512Digest, length_wordsOut64]⟩

end CryptoSpec
