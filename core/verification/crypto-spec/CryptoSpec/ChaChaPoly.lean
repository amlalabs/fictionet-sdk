module

public import CryptoSpec.AesModes

@[expose] public section

/-! # ChaCha20 and Poly1305 (RFC 8439)

The ChaCha20 block function and cipher (RFC 8439 2.1 to 2.4), Poly1305
(2.5), its key generation (2.6) and AEAD_CHACHA20_POLY1305 (2.8), as the
references an implementation must equal (`CryptoSpec.Obligations`). QUIC
header protection (RFC 9001 5.4.4) uses the raw cipher. -/

namespace CryptoSpec

open Wire

/-- RFC 8439 2.1: the quarter round on four words of the state, "+" modulo
2^32 and "<<<" a left rotation. -/
def chachaQuarter (s : Array UInt32) (a b c d : Nat) : Array UInt32 :=
  let rotl := fun (x : UInt32) (n : UInt32) => (x <<< n) ||| (x >>> (32 - n))
  let va := s.getD a 0
  let vb := s.getD b 0
  let vc := s.getD c 0
  let vd := s.getD d 0
  let va := va + vb
  let vd := rotl (vd ^^^ va) 16
  let vc := vc + vd
  let vb := rotl (vb ^^^ vc) 12
  let va := va + vb
  let vd := rotl (vd ^^^ va) 8
  let vc := vc + vd
  let vb := rotl (vb ^^^ vc) 7
  ((s.set! a va).set! b vb |>.set! c vc).set! d vd

/-- A 32-bit word from four little-endian octets. -/
def leWord (b : Bytes) : UInt32 := (leNat b).toUInt32

/-- RFC 8439 2.3: the block function. The state is the four constants
0x61707865, 0x3320646e, 0x79622d32, 0x6b206574, the key as eight
little-endian words, the block count, and the nonce as three little-endian
words; 20 rounds, alternating column and diagonal rounds (2.3.1
`inner_block`); the result is the initial state added word by word, written
little-endian. -/
def chachaBlock (key : Bytes) (counter : Nat) (nonce : Bytes) : Bytes :=
  let words := fun (l : Bytes) (n : Nat) => (List.range n).map fun i => leWord ((l.drop (4 * i)).take 4)
  let init : Array UInt32 :=
    (#[0x61707865, 0x3320646e, 0x79622d32, 0x6b206574] ++ (words key 8).toArray ++
      #[counter.toUInt32] ++ (words nonce 3).toArray)
  let double := fun (s : Array UInt32) =>
    let s := chachaQuarter s 0 4 8 12
    let s := chachaQuarter s 1 5 9 13
    let s := chachaQuarter s 2 6 10 14
    let s := chachaQuarter s 3 7 11 15
    let s := chachaQuarter s 0 5 10 15
    let s := chachaQuarter s 1 6 11 12
    let s := chachaQuarter s 2 7 8 13
    chachaQuarter s 3 4 9 14
  let s := (List.range 10).foldl (fun s _ => double s) init
  (List.range 16).flatMap fun i => leBytes 4 ((s.getD i 0 + init.getD i 0).toNat)

/-- RFC 8439 2.4: the j-th 64-octet block of plaintext XOR
chacha20_block(key, counter + j, nonce); the last, partial block uses the
leftmost octets of its key stream. -/
def chachaBlocks (key : Bytes) (nonce : Bytes) : List Bytes → Nat → Bytes
  | [], _ => []
  | b :: bs, ctr => xorBytes b (chachaBlock key ctr nonce) ++ chachaBlocks key nonce bs (ctr + 1)

def chacha20Encrypt (key : Bytes) (counter : Nat) (nonce plaintext : Bytes) : Bytes :=
  chachaBlocks key nonce (chunks 64 plaintext.length plaintext) counter

/-- RFC 8439 2.4 as the raw function RFC 9001 5.4.4 uses. -/
def chacha20 : ChaCha20 := ⟨chacha20Encrypt⟩

/-- RFC 8439 2.5: r is the first 16 octets, little-endian, clamped with
0x0ffffffc0ffffffc0ffffffc0fffffff; s the last 16. Each 16-octet block of
the message, with an 0x01 octet appended (shorter for the last block), is
added to the accumulator, which is multiplied by r modulo P = 2^130 - 5.
The tag is accumulator + s, the low 128 bits, little-endian. -/
def poly1305 (key msg : Bytes) : Bytes :=
  let r := leNat (key.take 16) &&& 0x0ffffffc0ffffffc0ffffffc0fffffff
  let s := leNat ((key.drop 16).take 16)
  let p := 2 ^ 130 - 5
  let acc := (blocks16 msg).foldl (fun acc b => (acc + leNat (b ++ [byte 1])) * r % p) 0
  leBytes 16 ((acc + s) % 2 ^ 128)

/-- RFC 8439 2.6: the one-time Poly1305 key, the first 32 octets of the block
function with counter 0. -/
def poly1305KeyGen (key nonce : Bytes) : Bytes := (chachaBlock key 0 nonce).take 32

/-- RFC 8439 2.8: the ciphertext is chacha20_encrypt with counter 1; the tag
is Poly1305 under the one-time key of AAD || pad16 || ciphertext || pad16 ||
the AAD length and the ciphertext length as 64-bit little-endian numbers;
the output is the ciphertext followed by the tag. -/
def chachaPolySeal (key nonce plaintext aad : Bytes) : Bytes :=
  let c := chacha20Encrypt key 1 nonce plaintext
  c ++ poly1305 (poly1305KeyGen key nonce)
    (pad16 aad ++ pad16 c ++ leBytes 8 aad.length ++ leBytes 8 c.length)

/-- RFC 8439 2.8: AEAD_CHACHA20_POLY1305. -/
def chacha20Poly1305Ref : Aead :=
  aeadOf .chacha20Poly1305 chachaPolySeal (fun key nonce c => chacha20Encrypt key 1 nonce c)

end CryptoSpec
