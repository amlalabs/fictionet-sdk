import Charsets.Idna

/-!
# IDNA2008 labels: the rules can be met, and an A-label has one U-label

`Idna.Ucd.ULabel` and `Idna.Ucd.ALabelOf` are stated over `Ucd`, the
Unicode Character Database of the version an implementation uses (RFC 5892
2, RFC 5891 5.4). This package holds no instance of it. So what is proved
here is proved for every `Ucd`, or for every `Ucd` that gives the code
points used their published values; the values are named in `ResumeFacts`.
What the `Ucd` parameter leaves open is the whole database: no theorem here
says anything about a code point whose properties are not stated.

* `resume_aLabel`: "résumé" (RFC 3987 3.1) is a U-label and "xn--rsum-bpad"
  its A-label, in every `Ucd` with the published properties of U+0072,
  U+0073, U+0075, U+006D and U+00E9. `resumeFacts_consistent` shows those
  properties can hold together; its `Ucd` is a consistency witness only.
* `aLabelOf_unique`: an A-label is the A-label of one U-label (RFC 5890
  2.3.2.1, the symmetry constraint), in every `Ucd`.
* `not_uLabel_ascii`: no string of ASCII code points, the empty label
  included, is a U-label (RFC 5890 2.3.2.1: a U-label contains "at least one
  non-ASCII character").
-/

namespace Charsets.Idna

open Charsets.Punycode

/-- The code points of "résumé". -/
def resume : List Nat := [0x72, 0xE9, 0x73, 0x75, 0x6D, 0xE9]

/-- The published Unicode properties of the code points of "résumé" that the
U-label rules read: U+0072, U+0073, U+0075, U+006D LATIN SMALL LETTER R, S,
U, M and U+00E9 LATIN SMALL LETTER E WITH ACUTE are General_Category Ll and
Bidi_Class L (UnicodeData.txt); U+00E9 is not Join_Control, not
Default_Ignorable_Code_Point, not White_Space, not a noncharacter, in the
Latin-1 Supplement block (none of the blocks of RFC 5892 2.4), has
Hangul_Syllable_Type NA, and is stable under NFKC and case folding
(UnicodeData.txt, CaseFolding.txt: it has no decomposition other than its
canonical one, which NFKC recomposes, and no case folding). The string is
in NFC, since U+00E9 is the canonical composition of U+0065 U+0301. -/
structure ResumeFacts (U : Ucd) : Prop where
  category : ∀ c ∈ resume, U.generalCategory c = .Ll
  bidi : ∀ c ∈ resume, U.bidiClass c = .L
  joinControl : U.joinControl 0xE9 = false
  stable : U.toNFKC (U.toCaseFold (U.toNFKC [0xE9])) = [0xE9]
  ignorable : U.defaultIgnorableCodePoint 0xE9 = false
  whiteSpace : U.whiteSpace 0xE9 = false
  noncharacter : U.noncharacterCodePoint 0xE9 = false
  block : U.block 0xE9 = .other
  hangul : U.hangulSyllableType 0xE9 = .NA
  nfc : U.toNFC resume = resume

theorem derived_ldh (U : Ucd) {c : Nat} (hc : U.generalCategory c = .Ll) (hx : exceptions c = none)
    (hl : IsLdhCodePoint c) : U.derived c = .PVALID := by
  unfold Ucd.derived
  rw [hx]
  simp only [backwardCompatible]
  have hu : ¬ U.Unassigned c := by simp [Ucd.Unassigned, hc]
  simp [hu, hl]

theorem derived_e9 (U : Ucd) (h : ResumeFacts U) : U.derived 0xE9 = .PVALID := by
  have hc := h.category 0xE9 (by decide)
  unfold Ucd.derived
  have hx : exceptions 0xE9 = none := by decide
  rw [hx]
  simp only [backwardCompatible]
  have hu : ¬ U.Unassigned 0xE9 := by simp [Ucd.Unassigned, hc]
  have hl : ¬ IsLdhCodePoint 0xE9 := by decide
  have hj : ¬ U.JoinControl 0xE9 := by simp [Ucd.JoinControl, h.joinControl]
  have hs : ¬ U.Unstable 0xE9 := by simp [Ucd.Unstable, h.stable]
  have hi : ¬ U.IgnorableProperties 0xE9 := by
    simp [Ucd.IgnorableProperties, h.ignorable, h.whiteSpace, h.noncharacter]
  have hb : ¬ U.IgnorableBlocks 0xE9 := by simp [Ucd.IgnorableBlocks, h.block]
  have ho : ¬ U.OldHangulJamo 0xE9 := by simp [Ucd.OldHangulJamo, h.hangul]
  have hd : U.LetterDigits 0xE9 := by simp [Ucd.LetterDigits, hc]
  simp [hu, hl, hj, hs, hi, hb, ho, hd]

theorem derived_resume (U : Ucd) (h : ResumeFacts U) : ∀ c ∈ resume, U.derived c = .PVALID := by
  intro c hc
  have hcat := h.category c hc
  simp only [resume, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact derived_ldh U hcat (by decide) (by decide)
  · exact derived_e9 U h
  · exact derived_ldh U hcat (by decide) (by decide)
  · exact derived_ldh U hcat (by decide) (by decide)
  · exact derived_ldh U hcat (by decide) (by decide)
  · exact derived_e9 U h

/-- RFC 5891 4.2 to 4.4 and RFC 5890 2.3.2.1 can be met with real work:
"résumé" is a U-label and "xn--rsum-bpad" (RFC 3987 3.1) is its A-label,
in every `Ucd` with the published properties of its code points. -/
theorem resume_aLabel (U : Ucd) (h : ResumeFacts U) : U.ALabelOf resume (ascii "xn--rsum-bpad") := by
  have hder := derived_resume U h
  refine ⟨⟨⟨0xE9, by decide, by decide⟩, h.nfc, fun c hc => ?_, by simp [Ucd.HyphenOk, resume], ?_, ?_, ?_,
    ascii "xn--rsum-bpad", ace_resume, by decide, by decide⟩, ace_resume⟩
  · rw [hder c hc]; decide
  · rintro ⟨c, rest, hcr, hm⟩
    have hc : c ∈ resume := by rw [hcr]; simp
    rw [h.category c hc] at hm
    simp at hm
  · intro i c hi hcx
    have hc : c ∈ resume := List.mem_of_getElem? hi
    rw [hder c hc] at hcx
    simp at hcx
  · rintro ⟨c, hc, hb⟩
    rw [h.bidi c hc] at hb
    simp at hb

/-- The properties `ResumeFacts` names can hold together. The witness gives
the published values at the code points of "résumé" and is otherwise a
placeholder; it shows the hypothesis of `resume_aLabel` is not empty, and
nothing else. -/
theorem resumeFacts_consistent : ∃ U, ResumeFacts U :=
  ⟨{ generalCategory := fun _ => .Ll
     defaultIgnorableCodePoint := fun _ => false
     whiteSpace := fun _ => false
     noncharacterCodePoint := fun _ => false
     joinControl := fun _ => false
     block := fun _ => .other
     hangulSyllableType := fun _ => .NA
     canonicalCombiningClass := fun _ => 0
     script := fun _ => .other
     joiningType := fun _ => .U
     bidiClass := fun _ => .L
     toNFKC := id
     toCaseFold := id
     toNFC := id },
   { category := fun _ _ => rfl
     bidi := fun _ _ => rfl
     joinControl := rfl
     stable := rfl
     ignorable := rfl
     whiteSpace := rfl
     noncharacter := rfl
     block := rfl
     hangul := rfl
     nfc := rfl }⟩

/-- RFC 5890 2.3.2.1: an A-label and its U-label correspond one to one; an
A-label is the A-label of exactly one U-label, in every `Ucd`. -/
theorem aLabelOf_unique (U : Ucd) {u u' a : List Nat} (h : U.ALabelOf u a) (h' : U.ALabelOf u' a) :
    u = u' := by
  obtain ⟨⟨_, _, _, _, _, _, _, a0, ha0, _, hd⟩, ha⟩ := h
  obtain ⟨⟨_, _, _, _, _, _, _, a1, ha1, _, hd'⟩, ha'⟩ := h'
  rw [ha] at ha0
  rw [ha'] at ha1
  cases ha0
  cases ha1
  rw [hd] at hd'
  exact Option.some.inj hd'

/-- RFC 5890 2.3.2.1: a U-label contains at least one non-ASCII character,
so no ASCII string, the empty label included, is a U-label. -/
theorem not_uLabel_ascii (U : Ucd) {u : List Nat} (h : ∀ c ∈ u, IsBasic c) : ¬ U.ULabel u := by
  rintro ⟨⟨c, hc, hb⟩, _⟩
  exact hb (h c hc)

end Charsets.Idna
