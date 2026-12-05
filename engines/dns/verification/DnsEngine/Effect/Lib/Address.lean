import FictionetEngineDns

/-! # `Address::ZERO` and `Address::unspecified`, the one place proofs read them

`Address::ZERO` is the IPv4 address 0.0.0.0 (sixteen zero octets, not
wide). `unspecified` holds for an address whose octets in use (the first 4,
or 16 for IPv6) are all zero: 0.0.0.0 or `::`. Its value is
`addressUnspecified`. `address_unspecified_eq` is the only proof that unfolds
`Address.unspecified`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Lib

/-- The count of octets an address uses: 16 for IPv6, 4 for IPv4. -/
def addressOctetCount (a : Address) : Nat := if a.wide then 16 else 4

/-- The octets an address uses. -/
def addressOctets (a : Address) : List U8 := a.addr.val.take (addressOctetCount a)

/-- Whether an address is unspecified: every octet it uses is zero. -/
def addressUnspecified (a : Address) : Bool :=
  decide (addressOctets a = List.replicate (addressOctetCount a) 0#u8)

theorem address_zero_wide : Address.ZERO.wide = false := by
  unfold Address.ZERO; rfl

theorem address_zero_addr : Address.ZERO.addr = Array.repeat 16#usize 0#u8 := by
  unfold Address.ZERO; rfl

theorem address_zero_addr_val : Address.ZERO.addr.val = List.replicate 16 0#u8 := by
  rw [address_zero_addr, Array.repeat_val]; rfl

private theorem address_u8_or_eq_zero (x y : U8) : (x ||| y) = 0#u8 ↔ x = 0#u8 ∧ y = 0#u8 := by
  rw [UScalar.eq_equiv_bv_eq, UScalar.eq_equiv_bv_eq, UScalar.eq_equiv_bv_eq, UScalar.bv_or]
  have h0 : (0#u8).bv = 0#8 := rfl
  rw [h0]
  constructor
  · intro h
    exact BitVec.or_eq_zero_iff.mp h
  · rintro ⟨hx, hy⟩
    rw [hx, hy]; rfl

private theorem address_index (arr : Array U8 16#usize) (i : Usize) (h : i.val < 16) :
    Array.index_usize arr i = ok (arr.val.getD i.val 0#u8) := by
  have h' : i.val < arr.val.length := by rw [arr.property]; exact h
  rw [List.getD_eq_getElem _ _ h']
  simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_getElem h']

/-- The effect lemma of `Address::unspecified`. -/
theorem address_unspecified_eq (a : Address) :
    Address.unspecified a = ok (addressUnspecified a) := by
  obtain ⟨arr, w⟩ := a
  unfold Address.unspecified addressUnspecified addressOctets addressOctetCount
  simp (disch := decide) only [address_index, lift, bind_ok]
  have hl := arr.property
  generalize arr.val = l at hl ⊢
  rcases l with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7,
    _ | ⟨x8, _ | ⟨x9, _ | ⟨x10, _ | ⟨x11, _ | ⟨x12, _ | ⟨x13, _ | ⟨x14, _ | ⟨x15,
    _ | ⟨x16, l⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hl; done)
  cases w <;> simp [address_u8_or_eq_zero, and_assoc]

theorem addressUnspecified_iff (a : Address) :
    addressUnspecified a = true ↔ ∀ x ∈ addressOctets a, x = 0#u8 := by
  have hlen : (addressOctets a).length = addressOctetCount a := by
    have h16 : a.addr.val.length = 16 := a.addr.property
    unfold addressOctets addressOctetCount
    rw [List.length_take, h16]; split <;> rfl
  unfold addressUnspecified
  rw [decide_eq_true_iff, ← hlen, List.eq_replicate_iff]
  simp

theorem addressUnspecified_zero : addressUnspecified Address.ZERO = true := by
  unfold addressUnspecified addressOctets addressOctetCount
  rw [address_zero_wide, address_zero_addr_val]
  decide

end DnsEffect.Lib
