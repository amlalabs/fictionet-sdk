import Qpack.Facts.Delivery
import Qpack.Witnesses.Fixtures

section

set_option autoImplicit false
namespace Qpack.Properties.Exchange
open Qpack
end Qpack.Properties.Exchange
namespace Qpack.Properties.DoNothing
open Qpack
/-- Section 2.1: "An encoder MUST emit field representations in the order
they appear in the input field section": one representation per input line,
each standing for its line, and each encoded as the octets that follow. -/
theorem section_follows_lines {st : EncoderState} {sid : Nat} {lines : List FieldLine} {bytes : Bytes}
    {refs : List Nat} (h : EncodedSection st sid lines bytes refs) :
    ∃ (base : Nat) (reps : List Rep) (chunks : List Bytes) (prefixBytes : Bytes), reps.length = lines.length ∧
      (∀ p ∈ reps.zip lines, RepFor st.table base p.1 p.2) ∧
      (∀ p ∈ reps.zip chunks, RepOctets p.1 p.2) ∧ chunks.length = reps.length ∧
      bytes = prefixBytes ++ chunks.flatten := by
  obtain ⟨base, reps, chunks, prefixBytes, h1, h2, h3, h4, -, -, -, h8⟩ := h
  exact ⟨base, reps, chunks, prefixBytes, h1, h3, h4, h2, h8⟩

end Qpack.Properties.DoNothing

end

section

set_option autoImplicit false
namespace Qpack.Properties.Delivery
open Qpack
/-- The premises hold with dynamic references: Appendix B.4's section on
stream 8 (relative references to absolute 3 and 2, and a static one), sent
by the encoder after the duplicate and decoded by the decoder holding the same
table. -/
example : ∃ got, decodeSection floorLimits strictPolicy Exchange.d10 8 Exchange.s8 = .decoded 4 got ∧
    got.length = 3 := by
  have h := section_delivered floorLimits strictPolicy (st := Exchange.e9) (dst := Exchange.d10) (sid := 8)
    (lines := [Exchange.authority, Exchange.pathRoot, Exchange.custom]) (base := 4) (reps := Exchange.reps8)
    ⟨by unfold Fits; decide +kernel, by decide +kernel⟩ rfl ?_ ?_ (by decide +kernel) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · obtain ⟨got, hd, hl, -⟩ := h
    have r : requiredInsertCount (List.filterMap (repRef Exchange.e9.table 4) Exchange.reps8) = 4 := by
      decide +kernel
    have b : Exchange.sectionBytes Exchange.e9.maxTableCapacity 4 4 Exchange.reps8 = Exchange.s8 := rfl
    rw [r, b] at hd
    exact ⟨got, hd, hl⟩
  · intro p hp
    simp only [Exchange.reps8, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨rfl, ⟨ascii ":authority", ascii "www.example.com"⟩, some 3, by decide +kernel, rfl, rfl⟩
    · exact ⟨rfl, ⟨ascii ":path", ascii "/"⟩, none, by decide +kernel, rfl, rfl⟩
    · exact ⟨rfl, ⟨ascii "custom-key", ascii "custom-value"⟩, some 2, by decide +kernel, rfl, rfl⟩
  · intro r hr
    simp only [Exchange.reps8, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> exact Properties.intFits_floor _ _ _ (by decide)

end Qpack.Properties.Delivery

end
