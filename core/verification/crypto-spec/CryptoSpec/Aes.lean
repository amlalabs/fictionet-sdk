module

public import CryptoSpec.Quic

@[expose] public section

/-! # AES (FIPS 197)

The AES forward cipher as FIPS 197 (2001) section 5.1 defines it, with the
key expansion of 5.2, for 128-bit and 256-bit keys (AES-192 is used by none
of the protocols here). It is the reference the AES block function of an
implementation must equal (`CryptoSpec.Obligations`); the GCM and CCM modes
(`CryptoSpec.AesModes`) and QUIC header protection (RFC 9001 5.4.3) use it.
Octets are numbers below 256 inside the cipher; the state is the 16 input
octets in order, so state[r, c] is octet r + 4c (FIPS 197 3.4). -/

namespace CryptoSpec

open Wire

/-- FIPS 197 4.2.1: multiplication by x in GF(2^8), modulo
m(x) = x^8 + x^4 + x^3 + x + 1 (0x11b). -/
def xtime (b : Nat) : Nat := if b < 128 then 2 * b else (2 * b) ^^^ 0x11b

/-- FIPS 197 4.2: multiplication in GF(2^8) by repeated `xtime`, over the
eight bits of `b`. -/
def gmulAux : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | n + 1, a, b, acc => gmulAux n (xtime a) (b / 2) (if b % 2 = 1 then acc ^^^ a else acc)

def gmul (a b : Nat) : Nat := gmulAux 8 a b 0

/-- a^e in GF(2^8), square and multiply over `fuel` bits of `e`. -/
def gpow : Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | fuel + 1, a, e => gmul (if e % 2 = 1 then a else 1) (gpow fuel (gmul a a) (e / 2))

/-- FIPS 197 5.1.1: the multiplicative inverse in GF(2^8), with 0 mapped to
0; a^254 is the inverse of a nonzero a, and 0^254 = 0. -/
def ginv (a : Nat) : Nat := gpow 8 a 254

/-- Bit `i` of `b`. -/
def bitOf (b i : Nat) : Nat := b / 2 ^ i % 2

/-- FIPS 197 5.1.1, equation (5.1): the affine transformation of the
inverse, b'_i = b_i ⊕ b_(i+4) ⊕ b_(i+5) ⊕ b_(i+6) ⊕ b_(i+7) ⊕ c_i (indices
modulo 8), c = 0x63. -/
def sboxOf (a : Nat) : Nat :=
  let b := ginv a
  (List.range 8).foldl (fun acc i => acc + 2 ^ i *
    (bitOf b i ^^^ bitOf b ((i + 4) % 8) ^^^ bitOf b ((i + 5) % 8) ^^^ bitOf b ((i + 6) % 8) ^^^
      bitOf b ((i + 7) % 8) ^^^ bitOf 0x63 i)) 0

/-- The S-box of FIPS 197 Figure 7, computed once from `sboxOf`. -/
def sbox : Array Nat := ((List.range 256).map sboxOf).toArray

def subByte (b : Nat) : Nat := sbox.getD b 0

/-- Octet-wise exclusive OR of octet values. -/
def xorNat (a b : List Nat) : List Nat := List.zipWith (· ^^^ ·) a b

/-- FIPS 197 5.2: SubWord, RotWord, and Rcon[i] = [x^(i-1), 0, 0, 0]. -/
def subWord (w : List Nat) : List Nat := w.map subByte

def rotWord : List Nat → List Nat
  | a :: rest => rest ++ [a]
  | [] => []

def xpow : Nat → Nat
  | 0 => 1
  | n + 1 => xtime (xpow n)

def rcon (i : Nat) : List Nat := [xpow (i - 1), 0, 0, 0]

/-- FIPS 197 5.2, Figure 11: the key schedule, Nb (Nr + 1) words, Nr = Nk + 6
(Figure 4). For i ≥ Nk: temp = w[i-1]; if i mod Nk = 0, temp =
SubWord(RotWord(temp)) xor Rcon[i/Nk]; else if Nk > 6 and i mod Nk = 4,
temp = SubWord(temp); w[i] = w[i-Nk] xor temp. -/
def keyExpansion (key : List Nat) : Array (List Nat) :=
  let nk := key.length / 4
  let nr := nk + 6
  let init : Array (List Nat) := ((List.range nk).map fun i => (key.drop (4 * i)).take 4).toArray
  (List.range (4 * (nr + 1) - nk)).foldl (fun w j =>
    let i := j + nk
    let prev := w.getD (i - 1) []
    let temp :=
      if i % nk = 0 then xorNat (subWord (rotWord prev)) (rcon (i / nk))
      else if 6 < nk ∧ i % nk = 4 then subWord prev
      else prev
    w.push (xorNat (w.getD (i - nk) []) temp)) init

/-- FIPS 197 5.1.4: AddRoundKey, the state XOR the round's four words, word
c on column c. -/
def addRoundKey (w : Array (List Nat)) (round : Nat) (s : List Nat) : List Nat :=
  xorNat s ((List.range 4).flatMap fun c => w.getD (4 * round + c) [])

/-- FIPS 197 5.1.1: SubBytes. -/
def subBytes (s : List Nat) : List Nat := s.map subByte

/-- FIPS 197 5.1.2: ShiftRows, s'[r, c] = s[r, (c + r) mod 4]. -/
def shiftRows (s : List Nat) : List Nat :=
  (List.range 16).map fun k => s.getD (k % 4 + 4 * ((k / 4 + k % 4) % 4)) 0

/-- FIPS 197 5.1.3: MixColumns, each column multiplied by
{03}x^3 + {01}x^2 + {01}x + {02}: s'[r, c] = 2 s[r, c] ⊕ 3 s[r+1, c] ⊕
s[r+2, c] ⊕ s[r+3, c] (rows modulo 4). -/
def mixColumns (s : List Nat) : List Nat :=
  (List.range 16).map fun k =>
    let r := k % 4
    let col := fun j => s.getD (j % 4 + 4 * (k / 4)) 0
    gmul 2 (col r) ^^^ gmul 3 (col (r + 1)) ^^^ col (r + 2) ^^^ col (r + 3)

/-- FIPS 197 5.1, Figure 5: Cipher. AddRoundKey with round key 0; rounds 1
to Nr - 1 of SubBytes, ShiftRows, MixColumns, AddRoundKey; a final round
without MixColumns. Nr = Nk + 6 with Nk the key length in words. -/
def aesCipher (key block : Bytes) : Bytes :=
  let w := keyExpansion (key.map (·.val))
  let nr := key.length / 4 + 6
  let s0 := addRoundKey w 0 (block.map (·.val))
  let s := (List.range (nr - 1)).foldl
    (fun s r => addRoundKey w (r + 1) (mixColumns (shiftRows (subBytes s)))) s0
  let s := addRoundKey w nr (shiftRows (subBytes s))
  (List.range 16).map fun i => byte (s.getD i 0)

/-- AES-128 (Nk = 4, Nr = 10) and AES-256 (Nk = 8, Nr = 14) as block
functions (FIPS 197 Figure 4). -/
def aes128 : BlockCipher := ⟨16, 16, aesCipher⟩
def aes256 : BlockCipher := ⟨32, 16, aesCipher⟩

theorem length_aesCipher (key block : Bytes) : (aesCipher key block).length = 16 := by
  simp [aesCipher]

theorem aes128_valid : aes128.Valid := fun _ _ _ _ => length_aesCipher _ _
theorem aes256_valid : aes256.Valid := fun _ _ _ _ => length_aesCipher _ _

end CryptoSpec
