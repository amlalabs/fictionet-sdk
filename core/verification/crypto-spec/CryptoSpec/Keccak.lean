module
public import CryptoSpec.Hash

@[expose] public section

/-! # SHA-3 and SHAKE (FIPS 202)

Keccak-p[1600, 24] (FIPS 202 3.2, 3.3), the sponge construction (4) with
pad10*1 (5.1), and the four functions ML-KEM uses (FIPS 203 4.1): SHA3-256,
SHA3-512, SHAKE128 and SHAKE256 (6.1, 6.2). Messages are octet strings; the
domain bits and padding are applied octet-wise as FIPS 202 B.2 does (0x06
for SHA-3, 0x1F for SHAKE, and 0x80 on the last octet of the block). These
are references, evaluated only on the published examples. -/

namespace CryptoSpec

open Wire

namespace Keccak

/-- The state: 25 lanes of 64 bits, lane (x, y) at index x + 5 y (FIPS 202
3.1.2, with w = 64). -/
abbrev State := Array UInt64

def lane (a : State) (x y : Nat) : UInt64 := a.getD (x % 5 + 5 * (y % 5)) 0

def rotl (v : UInt64) (n : Nat) : UInt64 :=
  let n := n % 64
  if n = 0 then v else (v <<< n.toUInt64) ||| (v >>> (64 - n).toUInt64)

/-- FIPS 202 3.2.1, θ. -/
def theta (a : State) : State :=
  let c (x : Nat) : UInt64 := lane a x 0 ^^^ lane a x 1 ^^^ lane a x 2 ^^^ lane a x 3 ^^^ lane a x 4
  let d (x : Nat) : UInt64 := c ((x + 4) % 5) ^^^ rotl (c ((x + 1) % 5)) 1
  Array.ofFn (n := 25) fun i => a.getD i 0 ^^^ d (i.val % 5)

/-- FIPS 202 3.2.2, ρ: the offset of lane (x, y), from the walk (x, y) ←
(y, 2x + 3y mod 5) starting at (1, 0), with offset (t + 1)(t + 2)/2 at
step t; lane (0, 0) is not rotated. -/
def rhoOffsets : Array Nat :=
  let step := fun (s : Array Nat × Nat × Nat) (t : Nat) =>
    let (o, x, y) := s
    (o.set! (x + 5 * y) ((t + 1) * (t + 2) / 2 % 64), y, (2 * x + 3 * y) % 5)
  ((List.range 24).foldl step (Array.replicate 25 0, 1, 0)).1

def rho (a : State) : State :=
  Array.ofFn (n := 25) fun i => rotl (a.getD i 0) (rhoOffsets.getD i 0)

/-- FIPS 202 3.2.3, π: A'[x, y] = A[(x + 3y) mod 5, x]. -/
def pi (a : State) : State :=
  Array.ofFn (n := 25) fun i => lane a ((i.val % 5 + 3 * (i.val / 5)) % 5) (i.val % 5)

/-- FIPS 202 3.2.4, χ. -/
def chi (a : State) : State :=
  Array.ofFn (n := 25) fun i =>
    let x := i.val % 5
    let y := i.val / 5
    lane a x y ^^^ ((~~~ lane a (x + 1) y) &&& lane a (x + 2) y)

/-- FIPS 202 Algorithm 5, rc(t): the output bit of the LFSR. -/
def rcBit (t : Nat) : Bool :=
  let r := (List.range (t % 255)).foldl (fun (r : Nat) _ =>
    let r := 2 * r
    let b8 := r / 256 % 2
    let r := r ^^^ (b8 * (1 + 16 + 32 + 64))
    r % 256) 1
  r % 2 = 1

/-- FIPS 202 Algorithm 6: the round constant of round `ir`, with bits
2^j - 1 equal to rc(j + 7 ir). -/
def roundConstant (ir : Nat) : UInt64 :=
  (List.range 7).foldl (fun (rc : UInt64) j =>
    if rcBit (j + 7 * ir) then rc ||| ((1 : UInt64) <<< (2 ^ j - 1).toUInt64) else rc) 0

/-- FIPS 202 3.2.5, ι. -/
def iota (a : State) (ir : Nat) : State := a.modify 0 (· ^^^ roundConstant ir)

/-- FIPS 202 3.3, Rnd. -/
def round (a : State) (ir : Nat) : State := iota (chi (pi (rho (theta a)))) ir

/-- FIPS 202 3.4, Keccak-f[1600] = Keccak-p[1600, 24]: rounds 0 to 23. -/
def permute (a : State) : State := (List.range 24).foldl round a

/-- The little-endian lane of eight octets (FIPS 202 3.1.2, B.1). -/
def laneOf (b : Bytes) : UInt64 := (leNat b).toUInt64

/-- XOR a block of `rate` octets (a multiple of 8) into the first lanes. -/
def absorbBlock (a : State) (block : Bytes) : State :=
  Array.ofFn (n := 25) fun i =>
    if 8 * i.val < block.length then a.getD i 0 ^^^ laneOf ((block.drop (8 * i.val)).take 8)
    else a.getD i 0

/-- The octets of the state, lanes little-endian. -/
def stateBytes (a : State) : Bytes :=
  (a.toList.map fun l => leBytes 8 l.toNat).flatten

end Keccak

/-- FIPS 202 4 and B.2: the sponge on Keccak-f[1600] with a rate of `rate`
octets. The message gets the domain octet `domain`, zero octets, and 0x80
on the last octet of the block (pad10*1; when one octet is left, it is
`domain ||| 0x80`); `outLen` octets are squeezed. -/
def keccakSponge (rate : Nat) (domain : Nat) (msg : Bytes) (outLen : Nat) : Bytes :=
  let padLen := rate - msg.length % rate
  let pad : Bytes := if padLen = 1 then [byte (domain ||| 0x80)]
    else byte domain :: zeros (padLen - 2) ++ [byte 0x80]
  let p := msg ++ pad
  let absorbed := (chunks rate p.length p).foldl
    (fun a block => Keccak.permute (Keccak.absorbBlock a block)) (Array.replicate 25 0)
  let blocks := (outLen + rate - 1) / rate
  let squeezed := (List.range blocks).foldl
    (fun (s : Keccak.State × Bytes) _ =>
      (Keccak.permute s.1, s.2 ++ (Keccak.stateBytes s.1).take rate))
    (absorbed, [])
  squeezed.2.take outLen

/-- FIPS 202 6.1: SHA3-256 (rate 136 octets). -/
def sha3_256 (m : Bytes) : Bytes := keccakSponge 136 0x06 m 32

/-- FIPS 202 6.1: SHA3-512 (rate 72 octets). -/
def sha3_512 (m : Bytes) : Bytes := keccakSponge 72 0x06 m 64

/-- FIPS 202 6.2: SHAKE128 (rate 168 octets), `n` octets of output. -/
def shake128 (m : Bytes) (n : Nat) : Bytes := keccakSponge 168 0x1f m n

/-- FIPS 202 6.2: SHAKE256 (rate 136 octets), `n` octets of output. -/
def shake256 (m : Bytes) (n : Nat) : Bytes := keccakSponge 136 0x1f m n

end CryptoSpec
