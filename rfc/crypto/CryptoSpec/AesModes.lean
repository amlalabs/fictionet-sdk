module
public import CryptoSpec.Aes

@[expose] public section

/-! # AES-GCM and AES-CCM (RFC 5116 5.1 to 5.3, RFC 6655 3)

The AEAD algorithms TLS 1.3 and QUIC name over AES, as references an
implementation must equal (`CryptoSpec.Obligations`):

* GCM, NIST SP 800-38D sections 6 and 7 (RFC 5116 5.1, 5.2: 12-octet nonces,
  16-octet tags), over any block function; with AES-128 and AES-256 it is
  AEAD_AES_128_GCM and AEAD_AES_256_GCM.
* CCM, RFC 3610 section 2 and NIST SP 800-38C section 6 and Appendix A,
  over any block function, with the tag length M and the nonce length
  15 - L as parameters; RFC 5116 5.3 and RFC 6655 3 fix a 12-octet nonce
  (L = 3) and M = 16 (AEAD_AES_128_CCM) or M = 8 (AEAD_AES_128_CCM_8).

Each is an `Aead` through `aeadOf`: encryption is the mode's output on
admitted inputs, and decryption returns the plaintext whose encryption is
the given ciphertext (RFC 5116 2.2), which for these modes is the check of
the tag after the counter-mode decryption. -/

namespace CryptoSpec

open Wire

/-- Consecutive 16-octet blocks; the last may be shorter. -/
def blocks16 (l : Bytes) : List Bytes := chunks 16 l.length l

/-- Zeros to the next multiple of 16 octets (SP 800-38D 7.1: 0^v, 0^u;
RFC 3610 2.2: "padding the last block with zeroes if necessary"). -/
def pad16 (l : Bytes) : Bytes := l ++ zeros ((16 - l.length % 16) % 16)

/-! ## GCM (NIST SP 800-38D) -/

/-- SP 800-38D 6.3, Algorithm 1: the product of two blocks in GF(2^128), the
blocks read as 128-bit big-endian numbers whose most significant bit is bit
0; R = 11100001 || 0^120. -/
def gf128Mul (x y : Nat) : Nat :=
  ((List.range 128).foldl (fun (zv : Nat × Nat) i =>
    let z := if x / 2 ^ (127 - i) % 2 = 1 then zv.1 ^^^ zv.2 else zv.1
    let v := if zv.2 % 2 = 0 then zv.2 / 2 else (zv.2 / 2) ^^^ (0xe1 * 2 ^ 120)
    (z, v)) (0, y)).1

/-- SP 800-38D 6.4, Algorithm 2: GHASH_H of a whole number of blocks. -/
def ghash (h : Nat) (x : Bytes) : Nat := (blocks16 x).foldl (fun y b => gf128Mul (y ^^^ beNat b) h) 0

/-- SP 800-38D 6.2: inc_32, the low 32 bits of the block incremented modulo
2^32. -/
def inc32 (cb : Bytes) : Bytes := cb.take 12 ++ beBytes 4 ((beNat (cb.drop 12) + 1) % 2 ^ 32)

/-- SP 800-38D 6.5, Algorithm 3: GCTR_K(ICB, X), each block of X XOR the
cipher of successive counter blocks; the last, partial block takes the
leftmost octets. -/
def gctr (E : BlockCipher) (key : Bytes) : List Bytes → Bytes → Bytes
  | [], _ => []
  | b :: bs, cb => xorBytes b (E.encryptBlock key cb) ++ gctr E key bs (inc32 cb)

/-- SP 800-38D 7.1 step 2: J_0 = IV || 0^31 || 1 for a 96-bit IV. -/
def gcmJ0 (nonce : Bytes) : Bytes := nonce ++ beBytes 4 1

/-- SP 800-38D 7.1 steps 1, 3 to 6, with t = 128: H = CIPH_K(0^128);
C = GCTR_K(inc_32(J_0), P); S = GHASH_H(A || 0^v || C || 0^u || [len(A)]_64
|| [len(C)]_64); T = GCTR_K(J_0, S). The output is C || T (RFC 5116 5.1). -/
def gcmSeal (E : BlockCipher) (key nonce plaintext aad : Bytes) : Bytes :=
  let h := beNat (E.encryptBlock key (zeros 16))
  let j0 := gcmJ0 nonce
  let c := gctr E key (blocks16 plaintext) (inc32 j0)
  let s := ghash h (pad16 aad ++ pad16 c ++ beBytes 8 (8 * aad.length) ++ beBytes 8 (8 * c.length))
  c ++ gctr E key [beBytes 16 s] j0

/-- The counter-mode part of decryption: P = GCTR_K(inc_32(J_0), C)
(SP 800-38D 7.2 step 3). -/
def gcmRecover (E : BlockCipher) (key nonce ciphertext : Bytes) : Bytes :=
  gctr E key (blocks16 ciphertext) (inc32 (gcmJ0 nonce))

/-! ## CCM (RFC 3610, NIST SP 800-38C) -/

/-- RFC 3610 2.2, SP 800-38C A.2.2: the encoding of l(a) before the
associated data: two octets below 2^16 - 2^8, 0xff 0xfe and four octets
below 2^32, else 0xff 0xff and eight octets. -/
def ccmEncodeAadLen (n : Nat) : Bytes :=
  if n < 2 ^ 16 - 2 ^ 8 then beBytes 2 n
  else if n < 2 ^ 32 then [byte 0xff, byte 0xfe] ++ beBytes 4 n
  else [byte 0xff, byte 0xff] ++ beBytes 8 n

/-- RFC 3610 2.2, SP 800-38C A.2: the blocks B_0, B_1, ... the CBC-MAC
authenticates. B_0 is Flags || Nonce || l(m) with Flags = 64 Adata +
8 M' + L', M' = (M - 2)/2, L' = L - 1, l(m) in L octets; then l(a) || a
padded, when a is not empty; then m padded. -/
def ccmBlocks (tagLen : Nat) (nonce aad plaintext : Bytes) : Bytes :=
  let l := 15 - nonce.length
  let flags := 64 * (if aad.isEmpty then 0 else 1) + 8 * ((tagLen - 2) / 2) + (l - 1)
  let a := if aad.isEmpty then [] else pad16 (ccmEncodeAadLen aad.length ++ aad)
  (byte flags :: nonce ++ beBytes l plaintext.length) ++ a ++ pad16 plaintext

/-- RFC 3610 2.2: X_1 = E(K, B_0), X_(i+1) = E(K, X_i XOR B_i). -/
def cbcMac (E : BlockCipher) (key : Bytes) (x : Bytes) : Bytes :=
  (blocks16 x).foldl (fun y b => E.encryptBlock key (xorBytes y b)) (zeros 16)

/-- RFC 3610 2.3: A_i = Flags || Nonce || Counter i, Flags = L - 1, the
counter in L octets. -/
def ccmCounterBlock (nonce : Bytes) (i : Nat) : Bytes :=
  byte (15 - nonce.length - 1) :: nonce ++ beBytes (15 - nonce.length) i

/-- RFC 3610 2.3: message blocks XOR S_i = E(K, A_i) for i = 1, 2, ...; the
last block takes the leftmost octets. -/
def ccmCtr (E : BlockCipher) (key nonce : Bytes) : List Bytes → Nat → Bytes
  | [], _ => []
  | b :: bs, i => xorBytes b (E.encryptBlock key (ccmCounterBlock nonce i)) ++ ccmCtr E key nonce bs (i + 1)

/-- RFC 3610 2.2, 2.3: T = the first M octets of the CBC-MAC; U = T XOR the
first M octets of S_0; the output is the encrypted message followed by U. -/
def ccmSeal (E : BlockCipher) (tagLen : Nat) (key nonce plaintext aad : Bytes) : Bytes :=
  let t := (cbcMac E key (ccmBlocks tagLen nonce aad plaintext)).take tagLen
  ccmCtr E key nonce (blocks16 plaintext) 1 ++ xorBytes t (E.encryptBlock key (ccmCounterBlock nonce 0))

/-- RFC 3610 2.5: the message from the encrypted message. -/
def ccmRecover (E : BlockCipher) (key nonce ciphertext : Bytes) : Bytes :=
  ccmCtr E key nonce (blocks16 ciphertext) 1

/-! ## The AEADs -/

instance (p : AeadParams) (k n pt a : Bytes) : Decidable (p.Admits k n pt a) := by
  unfold AeadParams.Admits; infer_instance

/-- An AEAD of algorithm `alg` from its deterministic encryption `sealFn` and
the counter-mode recovery of the plaintext from the encrypted part
`recoverFn`. Encryption accepts exactly the inputs RFC 5116 4 admits.
Decryption (RFC 5116 2.2) returns the plaintext whose encryption is the
ciphertext, and FAIL otherwise. The implementation limits are the
algorithm's. -/
def aeadOf (alg : AeadAlg) (sealFn : (key nonce plaintext aad : Bytes) → Bytes)
    (recoverFn : (key nonce ciphertext : Bytes) → Bytes) : Aead where
  params := alg.params
  pLimit := alg.params.pMax
  aLimit := alg.params.aMax
  encrypt k n p a := if alg.params.Admits k n p a then some (sealFn k n p a) else none
  decrypt k n c a :=
    let p := recoverFn k n (c.take (c.length - alg.tagLen))
    if alg.params.Admits k n p a ∧ sealFn k n p a = c then some p else none

/-- RFC 5116 5.1: AEAD_AES_128_GCM. -/
def aes128GcmRef : Aead := aeadOf .aes128Gcm (gcmSeal aes128) (gcmRecover aes128)

/-- RFC 5116 5.2: AEAD_AES_256_GCM. -/
def aes256GcmRef : Aead := aeadOf .aes256Gcm (gcmSeal aes256) (gcmRecover aes256)

/-- RFC 5116 5.3: AEAD_AES_128_CCM, M = 16, 12-octet nonce. -/
def aes128CcmRef : Aead := aeadOf .aes128Ccm (ccmSeal aes128 16) (ccmRecover aes128)

/-- RFC 6655 3: AEAD_AES_128_CCM_8, as AEAD_AES_128_CCM with M = 8. -/
def aes128Ccm8Ref : Aead := aeadOf .aes128Ccm8 (ccmSeal aes128 8) (ccmRecover aes128)

end CryptoSpec
