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

theorem contEnc_spec (x : Nat) :
    Hpack.ContShape (contEnc x) ∧ Hpack.contValue (contEnc x) = x := by
  induction x using Nat.strongRecOn with
  | _ x ih =>
    unfold contEnc
    by_cases hx : x < 128
    · simp only [hx, ↓reduceIte, Hpack.ContShape, Hpack.contValue, PrefixInt.contValue,
        PrefixInt.contBits, UInt8.toNat_ofNat', Nat.reducePow]
      refine ⟨by omega, by omega⟩
    · simp only [hx, ↓reduceIte]
      have hlt : x / 128 < x := by omega
      obtain ⟨hs, hv⟩ := ih (x / 128) hlt
      have hne := contEnc_ne_nil (x / 128)
      constructor
      · rcases hc : contEnc (x / 128) with _ | ⟨d, ds⟩
        · exact absurd hc hne
        · rw [hc] at hs
          exact ⟨by simp only [UInt8.toNat_ofNat', Nat.reducePow]; omega, hs⟩
      · simp only [Hpack.contValue, PrefixInt.contValue, PrefixInt.contBits,
          UInt8.toNat_ofNat', Nat.reducePow] at hv ⊢
        rw [hv]
        omega

theorem intEnc_wire (n hi v : Nat) (hn : 1 ≤ n) (fits : (hi + 1) * 2 ^ n ≤ 256) :
    Hpack.IntWire n hi v (intEnc n hi v) := by
  have hp : 0 < 2 ^ n := Nat.two_pow_pos n
  have h2 : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  unfold intEnc
  by_cases hv : v < 2 ^ n - 1
  · simp only [hv, ↓reduceIte, Hpack.IntWire, UInt8.toNat_ofNat', Nat.reducePow]
    have hlt : hi * 2 ^ n + v < 256 := by
      have := Nat.add_mul hi 1 (2 ^ n); omega
    rw [Nat.mod_eq_of_lt hlt]
    refine ⟨?_, ?_, trivial⟩
    · rw [Nat.mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt (by omega)]; rfl
    · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  · simp only [hv, ↓reduceIte, Hpack.IntWire, UInt8.toNat_ofNat', Nat.reducePow]
    have hlt : hi * 2 ^ n + (2 ^ n - 1) < 256 := by
      have := Nat.add_mul hi 1 (2 ^ n); omega
    rw [Nat.mod_eq_of_lt hlt]
    obtain ⟨hs, hval⟩ := contEnc_spec (v - (2 ^ n - 1))
    refine ⟨?_, ?_, hs, hval⟩
    · rw [Nat.mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt (by omega)]; rfl
    · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

theorem strEnc_wire (s : Bytes) : Hpack.StrWire Hpack.anyInt s (strEnc s) :=
  ⟨false, s.length, intEnc 7 0 s.length, s, rfl,
    ⟨intEnc_wire 7 0 s.length (by decide) (by decide), trivial⟩, rfl, rfl⟩

end Http2Spec.Interface.Satisfiable
