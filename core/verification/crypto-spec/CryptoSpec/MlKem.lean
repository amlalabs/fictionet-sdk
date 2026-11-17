module
public import CryptoSpec.Keccak
public import CryptoSpec.KeyAgreement

@[expose] public section

/-! # ML-KEM (FIPS 203) and the X25519MLKEM768 group

ML-KEM, the module-lattice key-encapsulation mechanism of FIPS 203, for
every parameter set (Table 2), with ML-KEM-768 the one TLS uses, and the
hybrid TLS 1.3 group X25519MLKEM768 of draft-ietf-tls-ecdhe-mlkem-05 (4.1 to
4.3, codepoint 4588). Polynomials are arrays of 256 coefficients in
[0, q). These are references, evaluated on the NIST ACVP examples in
`CryptoSpec.MlKemExamples`.

FIPS 203 Appendix B lets an implementation bound SampleNTT's loop at 280
iterations or more, and says it should not bound it at all. The functions
here take the bound as a parameter (`Limit`): `some n` gives `none` when one
SampleNTT call needs more than `n` iterations, and `none` is the unbounded
algorithm. -/

/-!
| Rule | Definition |
| --- | --- |
| FIPS 203 Algorithms 19 to 21: key generation, encapsulation, decapsulation | `MlKem.keyGen`, `MlKem.encaps`, `MlKem.decaps` |
| FIPS 203 section 7.2: check encapsulation key length and coefficient encoding | `MlKem.EkCheck` |
| FIPS 203 section 7.3: check ciphertext and decapsulation key lengths and embedded key hash | `MlKem.DecapsCheck` |
| FIPS 203 Algorithm 18: implicit rejection on ciphertext mismatch | `MlKem.decapsInternal` |
| FIPS 203 Appendix B: optional sampling bound at least 280, uniform failure | `MlKem.Limit.Ok`, `MlKem.sampleNtt` |
| Hybrid draft sections 4.1 and 4.2: ML-KEM component precedes X25519 in each share | `X25519MlKem768.clientShare`, `X25519MlKem768.serverShare` |
| Hybrid draft section 4.3: ML-KEM secret precedes X25519 secret | `X25519MlKem768.answer`, `X25519MlKem768.finish` |
| Hybrid draft section 4: reject an all-zero X25519 result | `tlsX25519Group.agree` |

Randomness is explicit input. Entropy-source approval, destruction of secret
storage and TLS alerts belong to the caller and are outside this pure model.
-/

namespace CryptoSpec

open Wire

namespace MlKem

/-- FIPS 203 2.4: q = 3329. -/
def q : Nat := 3329

/-- FIPS 203 Table 2: k, η₁, η₂, d_u, d_v. -/
structure Params where
  k : Nat
  eta1 : Nat
  eta2 : Nat
  du : Nat
  dv : Nat
  deriving DecidableEq, Repr

/-- FIPS 203 Table 2: ML-KEM-512, ML-KEM-768, ML-KEM-1024. -/
def mlKem512 : Params := ⟨2, 3, 2, 10, 4⟩
def mlKem768 : Params := ⟨3, 2, 2, 10, 4⟩
def mlKem1024 : Params := ⟨4, 2, 2, 11, 5⟩

/-- FIPS 203 Table 3: encapsulation key 384k + 32, decapsulation key
768k + 96, ciphertext 32(d_u k + d_v) octets; the shared key is 32. -/
def Params.ekLen (p : Params) : Nat := 384 * p.k + 32
def Params.dkLen (p : Params) : Nat := 768 * p.k + 96
def Params.ctLen (p : Params) : Nat := 32 * (p.du * p.k + p.dv)

abbrev Poly := Array Nat

/-! ## Hash functions (FIPS 203 4.1) -/

/-- PRF_η(s, b) = SHAKE256(s ‖ b, 8·64·η). -/
def prf (eta : Nat) (s : Bytes) (b : Nat) : Bytes := shake256 (s ++ [byte b]) (64 * eta)
/-- H(s) = SHA3-256(s). -/
def hashH (s : Bytes) : Bytes := sha3_256 s
/-- J(s) = SHAKE256(s, 8·32). -/
def hashJ (s : Bytes) : Bytes := shake256 s 32
/-- G(c) = SHA3-512(c), split into two 32-octet halves. -/
def hashG (c : Bytes) : Bytes × Bytes := let g := sha3_512 c; (g.take 32, g.drop 32)

/-! ## Encoding (FIPS 203 4.2.1) -/

/-- Algorithm 4, BytesToBits: bits little-endian within each octet. -/
def bytesToBits (b : Bytes) : List Nat :=
  b.flatMap fun x => (List.range 8).map fun j => x.val / 2 ^ j % 2

/-- Algorithm 3, BitsToBytes. -/
def bitsToBytes (bits : List Nat) : Bytes :=
  (List.range (bits.length / 8)).map fun i =>
    byte ((List.range 8).foldl (fun acc j => acc + bits.getD (8 * i + j) 0 * 2 ^ j) 0)

/-- Algorithm 5, ByteEncode_d: each coefficient's d low bits, in order. -/
def byteEncode (d : Nat) (f : Poly) : Bytes :=
  bitsToBytes (f.toList.flatMap fun a => (List.range d).map fun j => a / 2 ^ j % 2)

/-- Algorithm 6, ByteDecode_d: modulo 2^d for d < 12, modulo q for d = 12. -/
def byteDecode (d : Nat) (b : Bytes) : Poly :=
  let bits := bytesToBits b
  let m := if d < 12 then 2 ^ d else q
  Array.ofFn (n := 256) fun i =>
    (List.range d).foldl (fun acc j => acc + bits.getD (i.val * d + j) 0 * 2 ^ j) 0 % m

/-- (4.7), Compress_d(x) = ⌈(2^d / q) x⌋ mod 2^d, rounding half up. -/
def compress (d x : Nat) : Nat := (2 ^ (d + 1) * x + q) / (2 * q) % 2 ^ d

/-- (4.8), Decompress_d(y) = ⌈(q / 2^d) y⌋. -/
def decompress (d y : Nat) : Nat := (2 * q * y + 2 ^ d) / 2 ^ (d + 1)

/-! ## Sampling (FIPS 203 4.2.2) -/

/-- Algorithm 7's loop on a byte stream: three octets per iteration, at
most `fuel` iterations; `none` when the stream or the fuel runs out first. -/
def sampleNttLoop : Nat → Bytes → Array Nat → Option Poly
  | fuel, s, acc =>
    if acc.size ≥ 256 then some acc
    else match fuel, s with
      | f + 1, c0 :: c1 :: c2 :: rest =>
        let d1 := c0.val + 256 * (c1.val % 16)
        let d2 := c1.val / 16 + 16 * c2.val
        let acc := if d1 < q then acc.push d1 else acc
        let acc := if d2 < q ∧ acc.size < 256 then acc.push d2 else acc
        sampleNttLoop f rest acc
      | _, _ => none

/-- Algorithm 7, SampleNTT, with at most `n` iterations: the XOF is
SHAKE128, and squeezing three octets at a time reads its output in order. -/
def sampleNttUpTo (n : Nat) (b : Bytes) : Option Poly := sampleNttLoop n (shake128 b (3 * n)) #[]

/-- A loop bound: `some n` stops SampleNTT after `n` iterations (FIPS 203
Appendix B allows n ≥ 280), `none` does not bound it. -/
abbrev Limit := Option Nat

/-- Appendix B: a bound, when there is one, is at least 280. -/
def Limit.Ok : Limit → Prop
  | none => True
  | some n => 280 ≤ n

open Classical in
/-- Algorithm 7, SampleNTT, under a loop bound. Without one, the result for
the least number of iterations that completes (`none` only if none does). -/
noncomputable def sampleNtt : Limit → Bytes → Option Poly
  | some n, b => sampleNttUpTo n b
  | none, b => if h : ∃ n, (sampleNttUpTo n b).isSome then sampleNttUpTo (Nat.find h) b else none

/-- Algorithm 8, SamplePolyCBD_η. -/
def samplePolyCbd (eta : Nat) (b : Bytes) : Poly :=
  let bits := bytesToBits b
  Array.ofFn (n := 256) fun i =>
    let x := (List.range eta).foldl (fun acc j => acc + bits.getD (2 * i.val * eta + j) 0) 0
    let y := (List.range eta).foldl (fun acc j => acc + bits.getD (2 * i.val * eta + eta + j) 0) 0
    (x + q - y) % q

/-! ## The NTT (FIPS 203 4.3) -/

/-- BitRev7: the seven-bit reversal. -/
def bitRev7 (i : Nat) : Nat := (List.range 7).foldl (fun acc j => acc + (i / 2 ^ j % 2) * 2 ^ (6 - j)) 0

/-- ζ^e mod q, with ζ = 17. -/
def zetaPow (e : Nat) : Nat := 17 ^ e % q

def get (f : Poly) (i : Nat) : Nat := f.getD i 0

/-- Algorithm 9, NTT. -/
def ntt (f : Poly) : Poly :=
  let lens := [128, 64, 32, 16, 8, 4, 2]
  (lens.foldl (fun (s : Poly × Nat) len =>
    (List.range (128 / len)).foldl (fun (s : Poly × Nat) blk =>
      let (f, i) := s
      let start := 2 * len * blk
      let z := zetaPow (bitRev7 i)
      let f := (List.range len).foldl (fun (f : Poly) o =>
        let j := start + o
        let t := z * get f (j + len) % q
        let f := f.set! (j + len) ((get f j + q - t) % q)
        f.set! j ((get f j + t) % q)) f
      (f, i + 1)) s) (f, 1)).1

/-- Algorithm 10, NTT⁻¹. -/
def nttInv (f : Poly) : Poly :=
  let lens := [2, 4, 8, 16, 32, 64, 128]
  let r := (lens.foldl (fun (s : Poly × Nat) len =>
    (List.range (128 / len)).foldl (fun (s : Poly × Nat) blk =>
      let (f, i) := s
      let start := 2 * len * blk
      let z := zetaPow (bitRev7 i)
      let f := (List.range len).foldl (fun (f : Poly) o =>
        let j := start + o
        let t := get f j
        let f := f.set! j ((t + get f (j + len)) % q)
        f.set! (j + len) (z * ((get f (j + len) + q - t) % q) % q)) f
      (f, i - 1)) s) (f, 127)).1
  r.map fun x => x * 3303 % q

/-- Algorithms 11 and 12, MultiplyNTTs with BaseCaseMultiply. -/
def multiplyNtts (f g : Poly) : Poly :=
  Array.ofFn (n := 256) fun idx =>
    let i := idx.val / 2
    let a0 := get f (2 * i)
    let a1 := get f (2 * i + 1)
    let b0 := get g (2 * i)
    let b1 := get g (2 * i + 1)
    if idx.val % 2 = 0 then (a0 * b0 + a1 * b1 % q * zetaPow (2 * bitRev7 i + 1)) % q
    else (a0 * b1 + a1 * b0) % q

def polyAdd (f g : Poly) : Poly := Array.ofFn (n := 256) fun i => (get f i + get g i) % q
def polySub (f g : Poly) : Poly := Array.ofFn (n := 256) fun i => (get f i + q - get g i) % q
def polyZero : Poly := Array.replicate 256 0

/-- Σ_j â_j ∘ b̂_j in T_q. -/
def dotNtt (a b : List Poly) : Poly :=
  (List.zipWith multiplyNtts a b).foldl polyAdd polyZero

/-! ## K-PKE (FIPS 203 5) -/

/-- Algorithms 13 and 14, steps generating Â: entry (i, j) is
SampleNTT(ρ ‖ j ‖ i); row i is the list. -/
def matrixA (p : Params) (sample : Bytes → Option Poly) (rho : Bytes) : Option (List (List Poly)) :=
  (List.range p.k).mapM fun i => (List.range p.k).mapM fun j => sample (rho ++ [byte j, byte i])

/-- The i-th 32d-octet piece of an octet string. -/
def piece (d i : Nat) (b : Bytes) : Bytes := (b.drop (32 * d * i)).take (32 * d)

/-- Algorithm 13, K-PKE.KeyGen(d). -/
def pkeKeyGen (p : Params) (sample : Bytes → Option Poly) (d : Bytes) : Option (Bytes × Bytes) := do
  let (rho, sigma) := hashG (d ++ [byte p.k])
  let a ← matrixA p sample rho
  let s := (List.range p.k).map fun i => samplePolyCbd p.eta1 (prf p.eta1 sigma i)
  let e := (List.range p.k).map fun i => samplePolyCbd p.eta1 (prf p.eta1 sigma (p.k + i))
  let sHat := s.map ntt
  let eHat := e.map ntt
  let tHat := (List.range p.k).map fun i => polyAdd (dotNtt (a.getD i []) sHat) (eHat.getD i polyZero)
  pure ((tHat.map (byteEncode 12)).flatten ++ rho, (sHat.map (byteEncode 12)).flatten)

/-- Algorithm 14, K-PKE.Encrypt(ek_PKE, m, r). -/
def pkeEncrypt (p : Params) (sample : Bytes → Option Poly) (ek m r : Bytes) : Option Bytes := do
  let tHat := (List.range p.k).map fun i => byteDecode 12 (piece 12 i ek)
  let rho := (ek.drop (384 * p.k)).take 32
  let a ← matrixA p sample rho
  let y := (List.range p.k).map fun i => samplePolyCbd p.eta1 (prf p.eta1 r i)
  let e1 := (List.range p.k).map fun i => samplePolyCbd p.eta2 (prf p.eta2 r (p.k + i))
  let e2 := samplePolyCbd p.eta2 (prf p.eta2 r (2 * p.k))
  let yHat := y.map ntt
  -- Âᵀ: row i of the transpose is column i of Â.
  let u := (List.range p.k).map fun i =>
    polyAdd (nttInv (dotNtt ((List.range p.k).map fun j => (a.getD j []).getD i polyZero) yHat))
      (e1.getD i polyZero)
  let mu := (byteDecode 1 m).map (decompress 1)
  let v := polyAdd (polyAdd (nttInv (dotNtt tHat yHat)) e2) mu
  let c1 := (u.map fun ui => byteEncode p.du (ui.map (compress p.du))).flatten
  let c2 := byteEncode p.dv (v.map (compress p.dv))
  pure (c1 ++ c2)

/-- Algorithm 15, K-PKE.Decrypt(dk_PKE, c). -/
def pkeDecrypt (p : Params) (dk c : Bytes) : Bytes :=
  let c1 := c.take (32 * p.du * p.k)
  let c2 := (c.drop (32 * p.du * p.k)).take (32 * p.dv)
  let u' := (List.range p.k).map fun i => (byteDecode p.du (piece p.du i c1)).map (decompress p.du)
  let v' := (byteDecode p.dv c2).map (decompress p.dv)
  let sHat := (List.range p.k).map fun i => byteDecode 12 (piece 12 i dk)
  let w := polySub v' (nttInv (dotNtt sHat (u'.map ntt)))
  byteEncode 1 (w.map (compress 1))

/-! ## ML-KEM (FIPS 203 6, 7) -/

/-- Algorithm 16, ML-KEM.KeyGen_internal(d, z): (ek, dk). -/
def keyGenInternal (p : Params) (sample : Bytes → Option Poly) (d z : Bytes) : Option (Bytes × Bytes) := do
  let (ekPke, dkPke) ← pkeKeyGen p sample d
  pure (ekPke, dkPke ++ ekPke ++ hashH ekPke ++ z)

/-- Algorithm 17, ML-KEM.Encaps_internal(ek, m): (K, c). -/
def encapsInternal (p : Params) (sample : Bytes → Option Poly) (ek m : Bytes) : Option (Bytes × Bytes) := do
  let (k, r) := hashG (m ++ hashH ek)
  let c ← pkeEncrypt p sample ek m r
  pure (k, c)

/-- Algorithm 18, ML-KEM.Decaps_internal(dk, c): K', with implicit
rejection. -/
def decapsInternal (p : Params) (sample : Bytes → Option Poly) (dk c : Bytes) : Option Bytes := do
  let dkPke := dk.take (384 * p.k)
  let ekPke := (dk.drop (384 * p.k)).take (384 * p.k + 32)
  let h := (dk.drop (768 * p.k + 32)).take 32
  let z := (dk.drop (768 * p.k + 64)).take 32
  let m' := pkeDecrypt p dkPke c
  let (k', r') := hashG (m' ++ h)
  let kBar := hashJ (z ++ c)
  let c' ← pkeEncrypt p sample ekPke m' r'
  pure (if c = c' then k' else kBar)

/-- FIPS 203 7.2, encapsulation key check: the type check (384k + 32
octets) and the modulus check ByteEncode₁₂(ByteDecode₁₂(ek[0 : 384k])) =
ek[0 : 384k]. -/
def EkCheck (p : Params) (ek : Bytes) : Prop :=
  ek.length = p.ekLen ∧
    ((List.range p.k).map fun i => byteEncode 12 (byteDecode 12 (piece 12 i ek))).flatten =
      ek.take (384 * p.k)

instance (p : Params) (ek : Bytes) : Decidable (EkCheck p ek) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- FIPS 203 7.3, decapsulation input check: the ciphertext and key type
checks and the hash check H(dk[384k : 768k + 32]) = dk[768k + 32 : 768k + 64]. -/
def DecapsCheck (p : Params) (dk c : Bytes) : Prop :=
  c.length = p.ctLen ∧ dk.length = p.dkLen ∧
    hashH ((dk.drop (384 * p.k)).take (384 * p.k + 32)) = (dk.drop (768 * p.k + 32)).take 32

instance (p : Params) (dk c : Bytes) : Decidable (DecapsCheck p dk c) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Algorithm 19, ML-KEM.KeyGen with its 32-octet randomness d and z given:
`none` only when a SampleNTT call exceeds the bound. -/
noncomputable def keyGen (p : Params) (lim : Limit) (d z : Bytes) : Option (Bytes × Bytes) :=
  keyGenInternal p (sampleNtt lim) d z

/-- Algorithm 20, ML-KEM.Encaps with its randomness m given, on a checked
key: `none` for a key that fails the 7.2 check ("shall not be run with an
encapsulation key that has not been checked"). -/
noncomputable def encaps (p : Params) (lim : Limit) (ek m : Bytes) : Option (Bytes × Bytes) :=
  if EkCheck p ek then encapsInternal p (sampleNtt lim) ek m else none

/-- Algorithm 21, ML-KEM.Decaps on checked inputs: `none` for inputs that
fail the 7.3 check. -/
noncomputable def decaps (p : Params) (lim : Limit) (dk c : Bytes) : Option Bytes :=
  if DecapsCheck p dk c then decapsInternal p (sampleNtt lim) dk c else none

/-- Evaluable forms, for a bounded loop. -/
theorem sampleNtt_some (n : Nat) (b : Bytes) : sampleNtt (some n) b = sampleNttUpTo n b := rfl

end MlKem

/-- A key-encapsulation mechanism as an implementation provides it, with
its randomness as inputs (FIPS 203 6, 7; the INTERFACE in `CryptoSpec`). -/
structure Kem where
  keyGen : (d z : Bytes) → Option (Bytes × Bytes)
  encaps : (ek m : Bytes) → Option (Bytes × Bytes)
  decaps : (dk c : Bytes) → Option Bytes

/-- ML-KEM with parameter set `p` and SampleNTT bound `lim`. -/
noncomputable def MlKem.kem (p : MlKem.Params) (lim : MlKem.Limit) : Kem where
  keyGen := MlKem.keyGen p lim
  encaps := MlKem.encaps p lim
  decaps := MlKem.decaps p lim

/-- ML-KEM with SampleNTT bounded at `n` iterations, in evaluable form. -/
def MlKem.kemUpTo (p : MlKem.Params) (n : Nat) : Kem where
  keyGen := MlKem.keyGenInternal p (MlKem.sampleNttUpTo n)
  encaps ek m := if MlKem.EkCheck p ek then MlKem.encapsInternal p (MlKem.sampleNttUpTo n) ek m
    else none
  decaps dk c := if MlKem.DecapsCheck p dk c then
    MlKem.decapsInternal p (MlKem.sampleNttUpTo n) dk c else none

theorem MlKem.kem_some (p : MlKem.Params) (n : Nat) : MlKem.kem p (some n) = MlKem.kemUpTo p n :=
  rfl

/-! ## X25519MLKEM768 (draft-ietf-tls-ecdhe-mlkem-05) -/

namespace X25519MlKem768

/-- 7.1: the TLS NamedGroup codepoint 4588 (0x11EC). -/
def codepoint : Nat := 4588

/-- 4.1: the client share is the ML-KEM-768 encapsulation key followed by the
X25519 share, 1184 + 32 = 1216 octets. -/
def clientShare (ek xPub : Bytes) : Bytes := ek ++ xPub

/-- 4.2: the server share is the ML-KEM ciphertext followed by the server's
X25519 share, 1088 + 32 = 1120 octets. -/
def serverShare (c yPub : Bytes) : Bytes := c ++ yPub

/-- Section 4.1: generate the client's ML-KEM key pair, retain its
decapsulation key, and send the encapsulation key followed by X25519. -/
def offer (kem : Kem) (d z x : Bytes) : Option (Bytes × Bytes) := do
  if x.length ≠ 32 then none
  let (ek, dk) ← kem.keyGen d z
  pure (dk, clientShare ek (tlsX25519Group.publicKey x))

/-- 4.2, 4.3: the server's share and the shared secret, from the client's
share, the encapsulation randomness `m` and the server's X25519 private key
`y`. The server MUST perform the encapsulation key check (`MlKem.encaps`
refuses a key that fails it), and processes the X25519 part as RFC 8446
4.2.8.2 and 7.4.2 say, including the all-zero check (`tlsX25519Group`). The
shared secret is the ML-KEM secret followed by the X25519 secret, 64
octets. -/
def answer (kem : Kem) (share m y : Bytes) : Option (Bytes × Bytes) := do
  if share.length ≠ 1216 then none
  let (k, c) ← kem.encaps (share.take 1184) m
  let x ← tlsX25519Group.agree y (share.drop 1184)
  pure (serverShare c (tlsX25519Group.publicKey y), k ++ x)

/-- 4.2, 4.3: the client's shared secret from its ML-KEM decapsulation key
`dk`, its X25519 private key `x` and the server's share. The client MUST
check that the ciphertext has the group's length; `MlKem.decaps` refuses
any other length, and the X25519 part has the checks of RFC 8446 7.4.2. -/
def finish (kem : Kem) (dk x share : Bytes) : Option Bytes := do
  if share.length ≠ 1120 then none
  let k ← kem.decaps dk (share.take 1088)
  let s ← tlsX25519Group.agree x (share.drop 1088)
  pure (k ++ s)

end X25519MlKem768

end CryptoSpec
