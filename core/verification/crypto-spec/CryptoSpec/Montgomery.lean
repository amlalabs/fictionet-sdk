import CryptoSpec.Bytes

/-! # X25519 and X448 (RFC 7748 sections 5 and 6)

The two functions as RFC 7748 section 5 defines them: decoding of scalars
(clamping) and u-coordinates, the Montgomery ladder, and the encoding of the
result. They are the reference an implementation must equal on every input
of the right length. Diffie-Hellman over them is section 6, with its
optional all-zero check, which RFC 8446 7.4.2 makes mandatory for TLS. -/

namespace CryptoSpec

open Wire

-- The scalar-form proofs below evaluate powers of two up to 2^447.
set_option exponentiation.threshold 600

/-- RFC 7748 4.1: p = 2^255 - 19. -/
def p25519 : Nat := 2 ^ 255 - 19

/-- RFC 7748 4.2: p = 2^448 - 2^224 - 1. -/
def p448 : Nat := 2 ^ 448 - 2 ^ 224 - 1

/-- `l` with its last octet replaced by `f` of it. -/
def mapLast (f : Wire.Byte → Wire.Byte) (l : Bytes) : Bytes := l.dropLast ++ (l.getLast?.map f).toList

/-- RFC 7748 5, decodeScalar25519: "set the three least significant bits of
the first byte and the most significant bit of the last to zero, set the
second most significant bit of the last byte to 1". -/
def clamp25519 : Bytes → Bytes
  | [] => []
  | b :: rest => byte (b.val &&& 248) :: mapLast (fun x => byte ((x.val &&& 127) ||| 64)) rest

/-- RFC 7748 5, decodeScalar448: "set the two least significant bits of the
first byte to 0, and the most significant bit of the last byte to 1". -/
def clamp448 : Bytes → Bytes
  | [] => []
  | b :: rest => byte (b.val &&& 252) :: mapLast (fun x => byte (x.val ||| 128)) rest

/-- RFC 7748 5: the clamped scalar, decoded little-endian. -/
def decodeScalar25519 (k : Bytes) : Nat := leNat (clamp25519 k)

def decodeScalar448 (k : Bytes) : Nat := leNat (clamp448 k)

/-- RFC 7748 5: "When receiving such an array, implementations of X25519 (but
not X448) MUST mask the most significant bit in the final byte." -/
def decodeU25519 (u : Bytes) : Nat := leNat (mapLast (fun x => byte (x.val &&& 127)) u)

def decodeU448 (u : Bytes) : Nat := leNat u

/-- `b ^ e % m` by square and multiply, `fuel` bits of `e` at a time
(`powMod_eq`). -/
def powMod (m : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 1 % m
  | fuel + 1, b, e =>
    if e = 0 then 1 % m else (if e % 2 = 1 then b else 1) * powMod m fuel (b * b % m) (e / 2) % m

/-- The state of the RFC 7748 5 ladder. -/
structure LadderState where
  x2 : Nat
  z2 : Nat
  x3 : Nat
  z3 : Nat
  swap : Bool

/-- RFC 7748 5: one step of the ladder, for bit `t` of the scalar `k`. All
arithmetic is modulo `p`; a subtraction adds `p` first. -/
def ladderStep (p a24 x1 k : Nat) (s : LadderState) (t : Nat) : LadderState :=
  let kt := k / 2 ^ t % 2 == 1
  let swap := s.swap != kt
  let x2 := if swap then s.x3 else s.x2
  let x3 := if swap then s.x2 else s.x3
  let z2 := if swap then s.z3 else s.z2
  let z3 := if swap then s.z2 else s.z3
  let a := (x2 + z2) % p
  let aa := a * a % p
  let b := (x2 + p - z2) % p
  let bb := b * b % p
  let e := (aa + p - bb) % p
  let c := (x3 + z3) % p
  let d := (x3 + p - z3) % p
  let da := d * a % p
  let cb := c * b % p
  { x3 := (da + cb) * (da + cb) % p
    z3 := x1 * ((da + p - cb) * (da + p - cb) % p) % p
    x2 := aa * bb % p
    z2 := e * (aa + a24 * e) % p
    swap := kt }

/-- RFC 7748 5: x_1 = u, x_2 = 1, z_2 = 0, x_3 = u, z_3 = 1; the steps for
t = bits-1 down to 0; a final conditional swap; x_2 * z_2^(p - 2). The
input u is reduced modulo p first: "Implementations MUST accept
non-canonical values and process them as if they had been reduced modulo
the field prime." -/
def ladder (p a24 bits k u : Nat) : Nat :=
  let x1 := u % p
  let s := (List.range bits).reverse.foldl (ladderStep p a24 x1 k) ⟨1, 0, x1, 1, false⟩
  let x2 := if s.swap then s.x3 else s.x2
  let z2 := if s.swap then s.z3 else s.z2
  x2 * powMod p bits z2 (p - 2) % p

/-- RFC 7748 5: X25519(k, u), a 32-octet little-endian u-coordinate; a24 is
121665. -/
def x25519 (k u : Bytes) : Bytes :=
  leBytes 32 (ladder p25519 121665 255 (decodeScalar25519 k) (decodeU25519 u))

/-- RFC 7748 5: X448(k, u), 56 octets; a24 is 39081. -/
def x448 (k u : Bytes) : Bytes :=
  leBytes 56 (ladder p448 39081 448 (decodeScalar448 k) (decodeU448 u))

/-- RFC 7748 6.1: the base point u = 9, "encoded as a byte with value 9,
followed by 31 zero bytes". -/
def x25519Base : Bytes := byte 9 :: zeros 31

/-- RFC 7748 6.2: u = 5, followed by 55 zero bytes. -/
def x448Base : Bytes := byte 5 :: zeros 55

/-- RFC 7748 6.1: "ORing all the bytes together and checking whether the
result is zero". -/
def isAllZero (k : Bytes) : Bool := k.all fun b => b.val == 0

/-- RFC 7748 6: the shared secret K = X(a, peer public key). The functions
take `len`-octet strings (RFC 7748 5; RFC 8446 4.2.8.2: "32 bytes for X25519
and 56 bytes for X448"), so a peer value of another length is refused. Both
sides "MAY check ... whether K is the all-zero value and abort if so"
(`zeroCheck`); RFC 8446 7.4.2 requires the check ("MUST check ... and
abort"). -/
def montgomeryAgree (f : Bytes → Bytes → Bytes) (len : Nat) (zeroCheck : Bool) (priv peer : Bytes) :
    Option Bytes :=
  if peer.length ≠ len then none
  else
    let k := f priv peer
    if zeroCheck && isAllZero k then none else some k

/-- A key agreement group as TLS and SSH use one: a public key from a private
one, and the shared secret from a private key and the peer's public key, or
`none` when the peer's value is refused. `PeerOk` is the group's check of a
peer value: RFC 8446 4.2.8.1 (1 < Y < p - 1 for FFDHE), 4.2.8.2 (a valid curve
point for the NIST curves; 32 and 56 octets for X25519 and X448). -/
structure KeyAgreement where
  PeerOk : Bytes → Prop
  publicKey : Bytes → Bytes
  agree : (priv peer : Bytes) → Option Bytes
  sharedLen : Nat

/-- RFC 8446 4.2.8.1, 4.2.8.2: peers "MUST validate" each other's public
values, so a value that fails `PeerOk` is refused. RFC 8446 7.4.1 and 7.4.2:
the shared secret has the group's fixed length; leading zeros are kept ("MUST
NOT be truncated"). -/
structure KeyAgreement.Valid (g : KeyAgreement) : Prop where
  refuses : ∀ priv peer, ¬ g.PeerOk peer → g.agree priv peer = none
  length_agree : ∀ priv peer s, g.agree priv peer = some s → s.length = g.sharedLen

/-- X25519 as a key agreement group (RFC 7748 6.1, RFC 8446 7.4.2). -/
def x25519Group (zeroCheck : Bool) : KeyAgreement :=
  ⟨fun peer => peer.length = 32, fun a => x25519 a x25519Base, montgomeryAgree x25519 32 zeroCheck,
    32⟩

/-- X448 as a key agreement group (RFC 7748 6.2, RFC 8446 7.4.2). -/
def x448Group (zeroCheck : Bool) : KeyAgreement :=
  ⟨fun peer => peer.length = 56, fun a => x448 a x448Base, montgomeryAgree x448 56 zeroCheck, 56⟩

/-! ## Facts -/

theorem leNat_append : ∀ (a b : Bytes), leNat (a ++ b) = leNat a + 256 ^ a.length * leNat b
  | [], b => by simp [leNat]
  | x :: a, b => by
    simp only [List.cons_append, leNat, leNat_append a b, List.length_cons, Nat.pow_succ]
    ring

theorem leNat_singleton (x : Wire.Byte) : leNat [x] = x.val := by simp [leNat]

theorem mapLast_concat (f : Wire.Byte → Wire.Byte) (l : Bytes) (x : Wire.Byte) :
    mapLast f (l ++ [x]) = l ++ [f x] := by
  simp [mapLast]

theorem byte_val_of_lt {n : Nat} (h : n < 256) : (byte n).val = n := by
  rw [byte_val, Nat.mod_eq_of_lt h]

/-- `l` of length `n + 1` is its first `n` octets and its last. -/
theorem eq_concat_of_length {l : Bytes} {n : Nat} (h : l.length = n + 1) :
    ∃ m x, l = m ++ [x] ∧ m.length = n := by
  obtain ⟨m, x, rfl⟩ : ∃ m x, l = m ++ [x] := by
    rcases List.eq_nil_or_concat l with h0 | ⟨m, x, h1⟩
    · subst h0; simp at h
    · exact ⟨m, x, by rw [h1, List.concat_eq_append]⟩
  exact ⟨m, x, rfl, by simpa using h⟩

set_option maxRecDepth 20000 in
theorem and248 : ∀ b < 256, (b &&& 248) % 8 = 0 ∧ b &&& 248 < 256 := by decide
set_option maxRecDepth 20000 in
theorem and127or64 : ∀ b < 256, 64 ≤ (b &&& 127) ||| 64 ∧ (b &&& 127) ||| 64 < 128 := by decide
set_option maxRecDepth 20000 in
theorem and252 : ∀ b < 256, (b &&& 252) % 4 = 0 ∧ b &&& 252 < 256 := by decide
set_option maxRecDepth 20000 in
theorem or128 : ∀ b < 256, 128 ≤ b ||| 128 ∧ b ||| 128 < 256 := by decide
set_option maxRecDepth 20000 in
theorem and127 : ∀ b < 256, b &&& 127 = b % 128 := by decide

/-- RFC 7748 5: "the resulting integer is of the form 2^254 plus eight times a
value between 0 and 2^251 - 1 (inclusive)". -/
theorem decodeScalar25519_form {k : Bytes} (hk : k.length = 32) :
    ∃ m, m < 2 ^ 251 ∧ decodeScalar25519 k = 2 ^ 254 + 8 * m := by
  match k, hk with
  | b :: rest, hk =>
    obtain ⟨mid, x, rfl, hmid⟩ := eq_concat_of_length (n := 30) (by simpa using hk)
    have hM := leNat_lt mid
    rw [hmid] at hM
    obtain ⟨hA, hA'⟩ := and248 b.val (val_lt b)
    obtain ⟨hB, hB'⟩ := and127or64 x.val (val_lt x)
    simp only [decodeScalar25519, clamp25519, mapLast_concat, leNat, leNat_append, hmid,
      byte_val_of_lt hA', byte_val_of_lt (by omega : (x.val &&& 127) ||| 64 < 256)]
    generalize b.val &&& 248 = A at hA hA' ⊢
    generalize (x.val &&& 127) ||| 64 = B at hB hB' ⊢
    generalize leNat mid = M at hM ⊢
    refine ⟨A / 8 + 32 * M + 2 ^ 245 * (B - 64), ?_, ?_⟩ <;> norm_num at hM ⊢ <;> omega

/-- RFC 7748 5: the X448 scalar "is of the form 2^447 plus four times a value
between 0 and 2^445 - 1 (inclusive)". -/
theorem decodeScalar448_form {k : Bytes} (hk : k.length = 56) :
    ∃ m, m < 2 ^ 445 ∧ decodeScalar448 k = 2 ^ 447 + 4 * m := by
  match k, hk with
  | b :: rest, hk =>
    obtain ⟨mid, x, rfl, hmid⟩ := eq_concat_of_length (n := 54) (by simpa using hk)
    have hM := leNat_lt mid
    rw [hmid] at hM
    obtain ⟨hA, hA'⟩ := and252 b.val (val_lt b)
    obtain ⟨hB, hB'⟩ := or128 x.val (val_lt x)
    simp only [decodeScalar448, clamp448, mapLast_concat, leNat, leNat_append, hmid,
      byte_val_of_lt hA', byte_val_of_lt hB']
    generalize b.val &&& 252 = A at hA hA' ⊢
    generalize x.val ||| 128 = B at hB hB' ⊢
    generalize leNat mid = M at hM ⊢
    refine ⟨A / 4 + 64 * M + 2 ^ 438 * (B - 128), ?_, ?_⟩ <;> norm_num at hM ⊢ <;> omega

/-- RFC 7748 5: masking the most significant bit of the final byte of a
32-octet u-coordinate is reducing it modulo 2^255. -/
theorem decodeU25519_eq {u : Bytes} (hu : u.length = 32) : decodeU25519 u = leNat u % 2 ^ 255 := by
  obtain ⟨mid, x, rfl, hmid⟩ := eq_concat_of_length (n := 31) hu
  have hM := leNat_lt mid
  rw [hmid] at hM
  have hx := val_lt x
  have h127 := and127 x.val hx
  simp only [decodeU25519, mapLast_concat, leNat_append, hmid, leNat_singleton, h127,
    byte_val_of_lt (by omega : x.val % 128 < 256)]
  generalize x.val = B at hx ⊢
  generalize leNat mid = M at hM ⊢
  norm_num at hM ⊢
  omega

theorem ladder_lt {p : Nat} (hp : 0 < p) (a24 bits k u : Nat) : ladder p a24 bits k u < p := by
  unfold ladder; exact Nat.mod_lt _ hp

theorem ladder_mod (p a24 bits k u : Nat) : ladder p a24 bits k (u % p) = ladder p a24 bits k u := by
  simp [ladder]

theorem length_x25519 (k u : Bytes) : (x25519 k u).length = 32 := by simp [x25519]

theorem length_x448 (k u : Bytes) : (x448 k u).length = 56 := by simp [x448]

/-- RFC 7748 5: "For X25519, the unused, most significant bit MUST be zero":
the output, read little-endian, is below 2^255. -/
theorem x25519_msb_zero (k u : Bytes) : leNat (x25519 k u) < 2 ^ 255 := by
  have h := ladder_lt (p := p25519) (by decide) 121665 255 (decodeScalar25519 k) (decodeU25519 u)
  have hp : p25519 < 2 ^ 255 := by decide
  have h32 : (2 : Nat) ^ 255 < 256 ^ 32 := by norm_num
  rw [x25519, leNat_leBytes, Nat.mod_eq_of_lt (by omega)]
  omega

/-- RFC 7748 5: a non-canonical u-coordinate is processed "as if [it] had been
reduced modulo the field prime": the input u gives the same output as the
canonical encoding of its value modulo p. -/
theorem x25519_noncanonical (k u : Bytes) :
    x25519 k u = x25519 k (leBytes 32 (decodeU25519 u % p25519)) := by
  have hlt : decodeU25519 u % p25519 < p25519 := Nat.mod_lt _ (by decide)
  have hp : p25519 < 2 ^ 255 := by decide
  have hdec : decodeU25519 (leBytes 32 (decodeU25519 u % p25519)) = decodeU25519 u % p25519 := by
    rw [decodeU25519_eq (by simp), leNat_leBytes]
    have h1 : decodeU25519 u % p25519 < 256 ^ 32 := by norm_num at hlt hp ⊢; omega
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega)]
  simp only [x25519, hdec, ladder_mod]

/-- `powMod` is `b ^ e % m` when `e` has at most `fuel` bits. -/
theorem powMod_eq (m : Nat) : ∀ (fuel b e : Nat), e < 2 ^ fuel → powMod m fuel b e = b ^ e % m
  | 0, b, e, h => by
    simp at h; subst h; simp [powMod]
  | fuel + 1, b, e, h => by
    unfold powMod
    split
    · next he => subst he; simp
    · next he =>
      rw [powMod_eq m fuel (b * b % m) (e / 2) (by rw [Nat.pow_succ] at h; omega)]
      have hpow : b ^ e = (b * b) ^ (e / 2) * b ^ (e % 2) := by
        conv => lhs; rw [(Nat.div_add_mod e 2).symm]
        rw [Nat.pow_add, Nat.pow_mul, Nat.pow_two]
      rw [hpow, ← Nat.pow_mod]
      rcases Nat.mod_two_eq_zero_or_one e with h2 | h2
      · simp [h2]
      · simp only [h2, ↓reduceIte, Nat.pow_one, Nat.mul_mod_mod]
        rw [Nat.mul_comm]

theorem montgomeryAgree_some {f : Bytes → Bytes → Bytes} {len : Nat} {zeroCheck : Bool}
    {priv peer s : Bytes} (h : montgomeryAgree f len zeroCheck priv peer = some s) :
    s = f priv peer := by
  unfold montgomeryAgree at h
  split at h
  · cases h
  · simp only at h; split at h
    · cases h
    · exact (Option.some.inj h).symm

theorem montgomeryAgree_length {f : Bytes → Bytes → Bytes} {len : Nat} {zeroCheck : Bool}
    {priv peer : Bytes} (h : peer.length ≠ len) : montgomeryAgree f len zeroCheck priv peer = none := by
  simp [montgomeryAgree, h]

/-- X25519 refuses peer values of other than 32 octets, and its shared
secrets are 32 octets (RFC 8446 4.2.8.2, 7.4.2). -/
theorem x25519Group_valid (zeroCheck : Bool) : (x25519Group zeroCheck).Valid :=
  ⟨fun _ _ h => montgomeryAgree_length h,
    fun _ _ _ h => by rw [montgomeryAgree_some h, length_x25519]; rfl⟩

/-- X448: 56 octets (RFC 8446 4.2.8.2, 7.4.2). -/
theorem x448Group_valid (zeroCheck : Bool) : (x448Group zeroCheck).Valid :=
  ⟨fun _ _ h => montgomeryAgree_length h,
    fun _ _ _ h => by rw [montgomeryAgree_some h, length_x448]; rfl⟩

end CryptoSpec
