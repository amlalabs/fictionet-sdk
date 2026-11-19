import HpackProtoSpec

namespace Http2Spec.Interface.Satisfiable

open Hpack (Bytes)

/-- RFC 7541 §5.1: the continuation octets of an integer, least significant
group first. -/
def contEnc (x : Nat) : Bytes :=
  if x < 128 then [UInt8.ofNat x] else UInt8.ofNat (x % 128 + 128) :: contEnc (x / 128)
termination_by x
decreasing_by omega

/-- RFC 7541 §5.1: an integer with an `n`-bit prefix under the high bits `hi`. -/
def intEnc (n hi v : Nat) : Bytes :=
  if v < 2 ^ n - 1 then [UInt8.ofNat (hi * 2 ^ n + v)]
  else UInt8.ofNat (hi * 2 ^ n + (2 ^ n - 1)) :: contEnc (v - (2 ^ n - 1))

/-- RFC 7541 §5.2: a raw string literal (H = 0). -/
def strEnc (s : Bytes) : Bytes := intEnc 7 0 s.length ++ s

theorem contEnc_ne_nil (x : Nat) : contEnc x ≠ [] := by
  unfold contEnc
  split <;> simp

/-- This encoder is the prefix-int continuation encoder. -/
theorem contEnc_eq (x : Nat) : contEnc x = PrefixInt.contEncode x := by
  induction x using Nat.strongRecOn with
  | _ x ih =>
    unfold contEnc
    by_cases hx : x < 128
    · simp only [hx, ↓reduceIte]
      exact (PrefixInt.contEncode_of_lt hx).symm
    · simp only [hx, ↓reduceIte]
      rw [PrefixInt.contEncode_of_ge (by omega), ih (x / 128) (by omega)]

theorem contEnc_spec (x : Nat) :
    Hpack.ContShape (contEnc x) ∧ Hpack.contValue (contEnc x) = x := by
  rw [contEnc_eq]
  exact PrefixInt.contEncode_spec x

theorem intEnc_wire (n hi v : Nat) (hn : 1 ≤ n) (fits : (hi + 1) * 2 ^ n ≤ 256) :
    Hpack.IntWire n hi v (intEnc n hi v) := by
  have h8 : n ≤ 8 := by
    rcases Nat.lt_or_ge 8 n with h | h
    · have big : 2 ^ 9 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) h
      have : 2 ^ n ≤ (hi + 1) * 2 ^ n := Nat.le_mul_of_pos_left _ (by omega)
      omega
    · exact h
  let N : PrefixInt.PrefixSize := ⟨n, hn, h8⟩
  have hfit : PrefixInt.FlagsFit N hi := by
    have whole : 2 ^ (8 - n) * 2 ^ n = 256 := by
      rw [← Nat.pow_add, Nat.sub_add_cancel h8]
    exact Nat.le_of_mul_le_mul_right (whole ▸ fits) (Nat.two_pow_pos n)
  have he : intEnc n hi v = PrefixInt.rfcEncode N hi v := by
    unfold intEnc PrefixInt.rfcEncode
    simp only [PrefixInt.PrefixSize.maxPrefix, contEnc_eq]
    rfl
  rw [he]
  exact (PrefixInt.encoderMayAt_iff N hi v _).mpr (PrefixInt.rfcEncode_allowed N hi v hfit).1

theorem strEnc_wire (s : Bytes) : Hpack.StrWire Hpack.anyInt s (strEnc s) :=
  ⟨false, s.length, intEnc 7 0 s.length, s, rfl,
    ⟨intEnc_wire 7 0 s.length (by decide) (by decide), trivial⟩, rfl, rfl⟩

end Http2Spec.Interface.Satisfiable
