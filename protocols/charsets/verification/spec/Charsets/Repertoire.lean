import Charsets.Table
import Charsets.Data.Ucs

/-!
# Repertoires of the ASN.1 character string types

Which characters each restricted character string type of ITU-T X.680 can
hold, for the types whose repertoire is a table of X.680 itself or ISO/IEC
10646. A character is a number: for the types coded as in ISO 646 its code,
for the ISO/IEC 10646 types its code position.

Clause numbers are those of X.680 (02/2021), which refers to ISO/IEC
10646:2003 (its clause 2.2, and the NOTE of clause 2: the Recommendation
"is based on ISO/IEC 10646:2003" and "cannot be applied using later versions").

## Allocated positions

ISO/IEC 10646:2003 clause 7 b): "Code positions to which a character is not
allocated, except for the positions reserved for private use characters or
for transformation formats, are reserved for future standardization and shall
not be used for any other purpose." X.680 41.7 says use of UniversalString
"invokes the conformance requirements specified in ISO/IEC 10646", and 41.6
admits "any of the characters allowed by ISO/IEC 10646". So a string holds
only allocated and private use positions of that edition.

The standard prints its code tables; the same repertoire is published as
data. ISO/IEC 10646:2003 clause 1, NOTE: "The Unicode Standard, Version 4.0
includes a set of characters, names, and coded representations that are
identical with those in this International Standard." `Data.assigned40` is
every position with an entry in `UnicodeData-4.0.0.txt`, surrogates left out.
Control positions (ISO/IEC 10646:2003 clause 15) and private use positions
(clause 10) have entries and are in the table.
-/

namespace Charsets

/-! ## Types defined by a table of X.680 or by ISO 646 -/

/-- NumericString (X.680 41.2, Table 9): the digits and SPACE. -/
def IsNumeric (c : Nat) : Prop := (0x30 ≤ c ∧ c ≤ 0x39) ∨ c = 0x20

/-- PrintableString (X.680 41.4, Table 10): Latin capital and small letters,
digits, SPACE, and `' ( ) + , - . / : = ?`. -/
def IsPrintable (c : Nat) : Prop :=
  (0x41 ≤ c ∧ c ≤ 0x5A) ∨ (0x61 ≤ c ∧ c ≤ 0x7A) ∨ (0x30 ≤ c ∧ c ≤ 0x39) ∨
  c ∈ [0x20, 0x27, 0x28, 0x29, 0x2B, 0x2C, 0x2D, 0x2E, 0x2F, 0x3A, 0x3D, 0x3F]

/-- IA5String (X.680 41, Table 8): registrations 1 and 6 with SPACE and
DELETE, the whole of ISO 646: 0/0 to 7/15. -/
def IsIa5 (c : Nat) : Prop := c < 0x80

/-- VisibleString (X.680 41, Table 8): registration 6 with SPACE: 2/0 to
7/14. -/
def IsVisible (c : Nat) : Prop := 0x20 ≤ c ∧ c ≤ 0x7E

instance (c : Nat) : Decidable (IsNumeric c) := by unfold IsNumeric; infer_instance
instance (c : Nat) : Decidable (IsPrintable c) := by unfold IsPrintable; infer_instance
instance (c : Nat) : Decidable (IsIa5 c) := by unfold IsIa5; infer_instance
instance (c : Nat) : Decidable (IsVisible c) := by unfold IsVisible; infer_instance

/-- NumericString is a part of PrintableString. -/
theorem IsNumeric.printable {c : Nat} (h : IsNumeric c) : IsPrintable c := by
  unfold IsNumeric at h
  unfold IsPrintable
  rcases h with h | rfl
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (by simp)))

/-- PrintableString is a part of VisibleString. -/
theorem IsPrintable.visible {c : Nat} (h : IsPrintable c) : IsVisible c := by
  unfold IsPrintable at h
  unfold IsVisible
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
  omega

/-- VisibleString is a part of IA5String. -/
theorem IsVisible.ia5 {c : Nat} (h : IsVisible c) : IsIa5 c := by
  unfold IsVisible at h
  unfold IsIa5
  omega

/-! ## ISO/IEC 10646:2003 -/

/-- A UCS scalar value: a code position up to 10FFFF outside the surrogate
positions D800 to DFFF (ISO/IEC 10646:2003 clause 9.1 and Annex C: the
positions UTF-16 can reach; RFC 3629 3). -/
def IsScalar (c : Nat) : Prop := c ≤ 0x10FFFF ∧ ¬ (0xD800 ≤ c ∧ c ≤ 0xDFFF)

/-- The positions that are never characters: FFFE and FFFF of every plane
("permanently reserved", ISO/IEC 10646:2003 clause 7 a)) and FDD0 to FDEF
(clause 8, NOTE 3: "guaranteed not to be coded characters"). -/
def IsNoncharacter (c : Nat) : Prop :=
  c % 0x10000 = 0xFFFE ∨ c % 0x10000 = 0xFFFF ∨ (0xFDD0 ≤ c ∧ c ≤ 0xFDEF)

/-- A character of ISO/IEC 10646:2003: an allocated or private use code
position (clause 7 b)). -/
def IsUcs (c : Nat) : Prop := Data.assigned40.Mem c

/-- The lookup for `IsUcs`. -/
def isUcs (c : Nat) : Bool := Data.assigned40.contains c

/-- A character of the Basic Multilingual Plane (X.680 41.15: BMPString
"contains only the characters in the Basic Multilingual Plane"). -/
def IsBmp (c : Nat) : Prop := IsUcs c ∧ c < 0x10000

instance (c : Nat) : Decidable (IsScalar c) := by unfold IsScalar; infer_instance
instance (c : Nat) : Decidable (IsNoncharacter c) := by unfold IsNoncharacter; infer_instance
instance (c : Nat) : Decidable (IsUcs c) := by unfold IsUcs; infer_instance
instance (c : Nat) : Decidable (IsBmp c) := by unfold IsBmp; infer_instance

/-- The lookup agrees with the table. -/
theorem isUcs_iff (c : Nat) : isUcs c = true ↔ IsUcs c :=
  Ranges.contains_iff _ _

/-- The surrogate positions and the positions that are never characters, as
ranges: what `IsScalar` and `IsNoncharacter` exclude. -/
def notCharacters : Ranges :=
  (0xD800, 0xDFFF) :: (0xFDD0, 0xFDEF) ::
    (List.range 17).map fun plane => (plane * 0x10000 + 0xFFFE, plane * 0x10000 + 0xFFFF)

/-- A character is a scalar value and is not reserved: the table holds
nothing above 10FFFF, no surrogate and no noncharacter. -/
theorem IsUcs.scalar {c : Nat} (h : IsUcs c) : IsScalar c ∧ ¬ IsNoncharacter c := by
  unfold IsUcs at h
  have hle : c ≤ 0x10FFFF := by
    have hsub : Ranges.subset Data.assigned40 [(0, 0x10FFFF)] = true := by decide +kernel
    obtain ⟨r, hr, _, h2⟩ := Ranges.subset_sound hsub c h
    simp only [List.mem_singleton] at hr
    subst hr
    exact h2
  have hdis : Ranges.disjoint Data.assigned40 notCharacters = true := by decide +kernel
  have hnot : ¬ notCharacters.Mem c := fun hn => Ranges.disjoint_sound hdis c ⟨h, hn⟩
  refine ⟨⟨hle, fun hs => hnot ⟨(0xD800, 0xDFFF), by simp [notCharacters], hs⟩⟩, ?_⟩
  intro hn
  apply hnot
  unfold IsNoncharacter at hn
  have plane : ((c / 0x10000) * 0x10000 + 0xFFFE, (c / 0x10000) * 0x10000 + 0xFFFF) ∈
      notCharacters := by
    simp only [notCharacters, List.mem_cons, List.mem_map, List.mem_range]
    exact .inr (.inr ⟨c / 0x10000, by omega, rfl⟩)
  rcases hn with hn | hn | hn
  · exact ⟨_, plane, by simp only; omega, by simp only; omega⟩
  · exact ⟨_, plane, by simp only; omega, by simp only; omega⟩
  · exact ⟨(0xFDD0, 0xFDEF), by simp [notCharacters], hn⟩

/-- Every ISO 646 position is a character of ISO/IEC 10646: the types coded
as in ISO 646 are parts of the ISO/IEC 10646 types. -/
theorem IsIa5.ucs {c : Nat} (h : IsIa5 c) : IsUcs c := by
  unfold IsUcs
  have hsub : Ranges.subset [(0, 0x7F)] Data.assigned40 = true := by decide +kernel
  refine Ranges.subset_sound hsub c ⟨(0, 0x7F), by simp, Nat.zero_le c, ?_⟩
  unfold IsIa5 at h
  simp only
  omega

/-! ## ISO/IEC 10646-1:2000

X.680 (07/2002), which RFC 5280, RFC 5958 and RFC 5915 cite, refers to
ISO/IEC 10646-1:2000 (its clause 2.2). That edition's clause 1, NOTE 1: "The
Unicode Standard, Version 3.0, provides a set of characters, names, and coded
representations that are identical with those in this Part 1 of this
International Standard." `Data.assigned30` is every position with an entry
in `UnicodeData-3.0.0.txt`, surrogates left out; it has the private use zone
E000 to F8FF of the Basic Multilingual Plane (clause 8).

The private use planes have no entries in that file and are taken from the
text. Clause 10.2: "The code positions of the 32 groups from Group 60 to
Group 7F shall be for private use. The code positions of Plane 0F and Plane
10, and of the 32 planes from Plane E0 to Plane FF, of Group 00 shall be for
private use." Clause 7 a): "On any plane, code positions FFFE and FFFF shall
not be used." Clause 7 b) is the rule of the 2003 edition word for word. The
2003 edition keeps only Planes 0F and 10 of these (its clause 10.2), so the
two editions differ above 10FFFF. -/

/-- A private use position outside the Basic Multilingual Plane in ISO/IEC
10646-1:2000 (clause 10.2, with 7 a)): Planes 0F and 10 and Planes E0 to FF
of Group 00, and Groups 60 to 7F, without FFFE and FFFF of each plane. -/
def IsPrivateUse2000 (c : Nat) : Prop :=
  c % 0x10000 < 0xFFFE ∧
  ((0xF0000 ≤ c ∧ c ≤ 0x10FFFF) ∨ (0xE00000 ≤ c ∧ c ≤ 0xFFFFFF) ∨
    (0x60000000 ≤ c ∧ c ≤ 0x7FFFFFFF))

/-- A character of ISO/IEC 10646-1:2000: an allocated or private use code
position (clause 7 b)). -/
def IsUcs2000 (c : Nat) : Prop := Data.assigned30.Mem c ∨ IsPrivateUse2000 c

/-- A character of the Basic Multilingual Plane of ISO/IEC 10646-1:2000. -/
def IsBmp2000 (c : Nat) : Prop := Data.assigned30.Mem c

instance (c : Nat) : Decidable (IsPrivateUse2000 c) := by
  unfold IsPrivateUse2000; infer_instance
instance (c : Nat) : Decidable (IsUcs2000 c) := by unfold IsUcs2000; infer_instance
instance (c : Nat) : Decidable (IsBmp2000 c) := by unfold IsBmp2000; infer_instance

/-- The 2000 edition allocates nothing outside the Basic Multilingual Plane:
a character there is private use. -/
theorem IsBmp2000.bmp {c : Nat} (h : IsBmp2000 c) : c < 0x10000 := by
  have hsub : Ranges.subset Data.assigned30 [(0, 0xFFFD)] = true := by decide +kernel
  obtain ⟨r, hr, _, h2⟩ := Ranges.subset_sound hsub c h
  simp only [List.mem_singleton] at hr
  subst hr
  simp only at h2
  omega

/-- Up to 10FFFF the 2003 edition keeps every character of the 2000 edition. -/
theorem IsUcs2000.ucs {c : Nat} (h : IsUcs2000 c) (hc : c ≤ 0x10FFFF) : IsUcs c := by
  unfold IsUcs
  rcases h with h | ⟨hlow, h⟩
  · exact Ranges.subset_sound (s := Data.assigned30) (by decide +kernel) c h
  · have hsub : Ranges.subset [(0xF0000, 0xFFFFD), (0x100000, 0x10FFFD)] Data.assigned40
        = true := by decide +kernel
    apply Ranges.subset_sound hsub c
    by_cases hp : c ≤ 0xFFFFF
    · exact ⟨(0xF0000, 0xFFFFD), by simp, by simp only; omega, by simp only; omega⟩
    · exact ⟨(0x100000, 0x10FFFD), by simp, by simp only; omega, by simp only; omega⟩

/-- The private use zone is in, a surrogate and a position the 2000 edition
leaves unallocated are out, and a private use plane above 10FFFF is in. -/
theorem ucs2000_examples :
    IsUcs2000 0xE000 ∧ ¬ IsUcs2000 0xD800 ∧ ¬ IsUcs2000 0x0220 ∧ ¬ IsUcs2000 0x10000 ∧
    IsUcs2000 0xE00000 ∧ ¬ IsUcs 0xE00000 ∧ ¬ IsUcs2000 0x10FFFE := by
  decide +kernel

end Charsets
