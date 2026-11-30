import Link.Facts.Core

namespace LinkNdFacts

open Link.Nd

/-- The length restrictions shared by the Ethernet option formats. -/
def LengthForm (kind units : Nat) : Prop :=
  ((kind = optSourceLinkAddr ∨ kind = optTargetLinkAddr ∨ kind = optMtu) → units = 1)
    ∧ (kind = optPrefixInfo → units = 4)

instance (kind units : Nat) : Decidable (LengthForm kind units) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem sender_length_form (o : RawOption) (h : optionSenderOk o) :
    LengthForm o.type o.len := by
  rcases h with ⟨_, _, _, _, hlink, hprefix, _, hmtu⟩
  exact ⟨fun h => h.elim (fun h => (hlink (Or.inl h)).1)
    (fun h => h.elim (fun h => (hlink (Or.inr h)).1) (fun h => (hmtu h).1)),
    fun h => (hprefix h).1⟩

/-- A framed option with an incompatible fixed length is unusable under
the receive specification. An unused option never reaches this test. -/
theorem incompatible_length_unusable (o : RawOption) (hn : 0 < o.len)
    (hb : o.body.length = 8 * o.len - 2) (h : ¬ LengthForm o.type o.len) :
    unusableOnEthernet (interpret o) = true := by
  by_cases h1 : o.type = optSourceLinkAddr
  · have hu : o.len ≠ 1 := by
      intro he
      apply h
      simp [LengthForm, h1, he, optSourceLinkAddr, optTargetLinkAddr, optMtu, optPrefixInfo]
    simp [interpret, h1, unusableOnEthernet, ethLinkAddr, hb, show 8 * o.len - 2 ≠ 6 by omega]
  by_cases h2 : o.type = optTargetLinkAddr
  · have hu : o.len ≠ 1 := by
      intro he
      apply h
      simp [LengthForm, h2, he, optSourceLinkAddr, optTargetLinkAddr, optMtu, optPrefixInfo]
    simp [interpret, h2, optSourceLinkAddr, optTargetLinkAddr, unusableOnEthernet, ethLinkAddr, hb,
      show 8 * o.len - 2 ≠ 6 by omega]
  by_cases h3 : o.type = optPrefixInfo
  · have hu : o.len ≠ 4 := by
      intro he
      apply h
      simp [LengthForm, h3, he, optSourceLinkAddr, optTargetLinkAddr, optMtu, optPrefixInfo]
    simp [interpret, h3, optSourceLinkAddr, optTargetLinkAddr, optPrefixInfo, hu, unusableOnEthernet]
  by_cases h5 : o.type = optMtu
  · have hu : o.len ≠ 1 := by
      intro he
      apply h
      simp [LengthForm, h5, he, optSourceLinkAddr, optTargetLinkAddr, optMtu, optPrefixInfo]
    simp [interpret, h5, optSourceLinkAddr, optTargetLinkAddr, optPrefixInfo, optRedirectedHeader,
      optMtu, hu, unusableOnEthernet]
  · exact False.elim (h ⟨by simp [h1, h2, h5], by simp [h3]⟩)

end LinkNdFacts
