module

public import CryptoSpec.Hmac

@[expose] public section

/-! # HKDF (RFC 5869)

HKDF-Extract and HKDF-Expand of any hash, built on `hmac` as RFC 5869
section 2 builds them. The functions are total; `HkdfExpandOk` is the output
length RFC 5869 2.3 allows, and the obligations require an implementation to
agree inside it and reject outside it. -/

namespace CryptoSpec

open Wire

/-- RFC 5869 2.2: PRK = HMAC-Hash(salt, IKM). The salt is optional; "if not
provided, it is set to a string of HashLen zeros" (`none`). -/
def hkdfExtract (H : HashFn) (salt : Option Bytes) (ikm : Bytes) : Bytes :=
  hmac H (salt.getD (zeros H.outLen)) ikm

/-- RFC 5869 2.3: T(i) = HMAC-Hash(PRK, T(i-1) | info | i), with i a single
octet. -/
def hkdfNext (H : HashFn) (prk info prev : Bytes) (i : Nat) : Bytes :=
  hmac H prk (prev ++ info ++ [byte i])

/-- RFC 5869 2.3: the pair (T(n), T(1) | T(2) | ... | T(n)); T(0) is the
empty string. -/
def hkdfT (H : HashFn) (prk info : Bytes) : Nat → Bytes × Bytes
  | 0 => ([], [])
  | n + 1 =>
    let p := hkdfT H prk info n
    let t := hkdfNext H prk info p.1 (n + 1)
    (t, p.2 ++ t)

/-- RFC 5869 2.3: N = ceil(L / HashLen) blocks. -/
def hkdfBlockCount (H : HashFn) (l : Nat) : Nat := (l + H.outLen - 1) / H.outLen

/-- RFC 5869 2.3: OKM, the first L octets of T(1) | ... | T(N). -/
def hkdfExpand (H : HashFn) (prk info : Bytes) (l : Nat) : Bytes :=
  (hkdfT H prk info (hkdfBlockCount H l)).2.take l

/-- RFC 5869 2.3: "L length of output keying material in octets (<=
255*HashLen)". A longer output is not defined (the block counter is one
octet); an implementation refuses it. -/
def HkdfExpandOk (H : HashFn) (l : Nat) : Prop := l ≤ 255 * H.outLen

instance (H : HashFn) (l : Nat) : Decidable (HkdfExpandOk H l) :=
  inferInstanceAs (Decidable (_ ≤ _))

/-- RFC 5869 2.3: "PRK a pseudorandom key of at least HashLen octets". This
is what callers pass, not a check: the formula is defined for any PRK, and
the obligations constrain an implementation only on such PRKs. -/
def HkdfPrkOk (H : HashFn) (prk : Bytes) : Prop := H.outLen ≤ prk.length

theorem length_hkdfExtract {H : HashFn} (hv : H.Valid) (salt : Option Bytes) (ikm : Bytes) :
    (hkdfExtract H salt ikm).length = H.outLen := length_hmac hv _ _

/-- An absent salt and an empty salt give the same PRK (RFC 5869 2.2 with
RFC 2104 step (1)): both become B zero octets. RFC 5869 A.3 and A.6 use the
empty salt, A.7 the absent one. -/
theorem hkdfExtract_none {H : HashFn} (hv : H.Valid) (ikm : Bytes) :
    hkdfExtract H none ikm = hkdfExtract H (some []) ikm := by
  simp only [hkdfExtract, Option.getD_none, Option.getD_some, hmac]
  rw [hmacKey_zeros H hv.outLen_le_blockLen]

theorem length_hkdfT {H : HashFn} (hv : H.Valid) (prk info : Bytes) (n : Nat) :
    (hkdfT H prk info n).2.length = n * H.outLen := by
  induction n with
  | zero => simp [hkdfT]
  | succ n ih =>
    simp only [hkdfT, List.length_append, ih, hkdfNext, length_hmac hv]
    rw [Nat.succ_mul]

theorem hkdfT_prefix (H : HashFn) (prk info : Bytes) {n m : Nat} (h : n ≤ m) :
    (hkdfT H prk info n).2 <+: (hkdfT H prk info m).2 := by
  induction m with
  | zero => rw [Nat.le_zero.mp h]
  | succ m ih =>
    rcases Nat.lt_or_eq_of_le h with h | h
    · exact (ih (by omega)).trans (by simp [hkdfT])
    · rw [h]

theorem le_hkdfBlocks_mul {H : HashFn} (hv : H.Valid) (l : Nat) :
    l ≤ hkdfBlockCount H l * H.outLen := by
  have hpos := hv.outLen_pos
  have h1 := Nat.div_add_mod (l + H.outLen - 1) H.outLen
  have h2 := Nat.mod_lt (l + H.outLen - 1) hpos
  unfold hkdfBlockCount
  rw [Nat.mul_comm]
  omega

/-- HKDF-Expand returns exactly L octets (RFC 5869 2.3, "OKM output keying
material (of L octets)"), for any L. -/
theorem length_hkdfExpand {H : HashFn} (hv : H.Valid) (prk info : Bytes) (l : Nat) :
    (hkdfExpand H prk info l).length = l := by
  simp only [hkdfExpand, List.length_take, length_hkdfT hv]
  exact Nat.min_eq_left (le_hkdfBlocks_mul hv l)

theorem hkdfBlocks_mono (H : HashFn) {l l' : Nat} (h : l ≤ l') :
    hkdfBlockCount H l ≤ hkdfBlockCount H l' :=
  Nat.div_le_div_right (by omega)

/-- A shorter HKDF-Expand output is the start of a longer one with the same PRK
and info ("OKM = first L octets of T"). TLS 1.3 and QUIC put the length into
info (`hkdfLabel`) for this reason. -/
theorem hkdfExpand_prefix {H : HashFn} (hv : H.Valid) (prk info : Bytes) {l l' : Nat}
    (h : l ≤ l') : hkdfExpand H prk info l = (hkdfExpand H prk info l').take l := by
  obtain ⟨t, ht⟩ := hkdfT_prefix H prk info (hkdfBlocks_mono H h)
  have hlen : l ≤ (hkdfT H prk info (hkdfBlockCount H l)).2.length := by
    rw [length_hkdfT hv]; exact le_hkdfBlocks_mul hv l
  simp only [hkdfExpand, List.take_take, Nat.min_eq_left h, ← ht, List.take_append_of_le_length hlen]

end CryptoSpec
