module
public import AddressesRoutes
@[expose] public section

/-! Facts about addresses and prefixes, independent of the translation. -/

namespace RoutesFacts

theorem width_le (a : AddressesRoutes.Address) : a.width ≤ 128 := by
  cases a <;> simp [AddressesRoutes.Address.width]

theorem prefix_ext {p q : AddressesRoutes.Prefix} (ha : p.address = q.address)
    (hl : p.length.val = q.length.val) : p = q := by
  obtain ⟨a, l⟩ := p
  obtain ⟨b, m⟩ := q
  simp only at ha
  subst ha
  simp only at hl
  rw [Fin.ext hl]

theorem class_beq (a b : AddressesRoutes.AddressClass) : (a == b) = decide (a = b) := by
  cases a <;> cases b <;> rfl

theorem limited_iff (a : BitVec 32) :
    AddressesRoutes.classify (.v4 a) = .limitedBroadcast ↔ a.toNat = 0xffffffff := by
  have := a.isLt
  simp only [AddressesRoutes.classify]
  split_ifs <;> simp_all <;> omega

end RoutesFacts
