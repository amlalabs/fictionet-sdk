import FictionetProtoLink
import Library
import CodecMeaning.Equality

open Aeneas Aeneas.Std Result
open fictionet_proto_link

namespace LinkEthDerived

theorem header_clone (h : ethernet.Header) : ethernet.Header.Insts.CoreCloneClone.clone h = ok h := rfl
theorem tag_clone (h : ethernet.Tag) : ethernet.Tag.Insts.CoreCloneClone.clone h = ok h := rfl
theorem header_assert_fields (h : ethernet.Header) :
    ethernet.Header.Insts.CoreCmpEq.assert_fields_are_eq h = ok () := rfl
theorem tag_assert_fields (h : ethernet.Tag) :
    ethernet.Tag.Insts.CoreCmpEq.assert_fields_are_eq h = ok () := rfl

/-- A big-endian 16-bit field is equal to another when its octets are. -/
theorem u16_eq (a b : fictionet_pz.byteorder.U16) :
    ∃ same, fictionet_pz.byteorder.U16.Insts.CoreCmpPartialEqU16.eq a b = ok same ∧
      (same = true ↔ a = b) :=
  CodecMeaning.byte_array_eq a b

theorem tag_eq (a b : ethernet.Tag) :
    ∃ same, ethernet.Tag.Insts.CoreCmpPartialEqTag.eq a b = ok same ∧ (same = true ↔ a = b) := by
  obtain ⟨c, hc, hcv⟩ := u16_eq a.control b.control
  obtain ⟨l, hl, hlv⟩ := u16_eq a.length_type b.length_type
  simp only [ethernet.Tag.Insts.CoreCmpPartialEqTag.eq, hc, hl, bind_ok]
  cases c <;> cases l
  all_goals exact ⟨_, rfl, by cases a; cases b; simp_all⟩

theorem header_eq (a b : ethernet.Header) :
    ∃ same, ethernet.Header.Insts.CoreCmpPartialEqHeader.eq a b = ok same ∧ (same = true ↔ a = b) := by
  obtain ⟨d, hd, hdv⟩ := CodecMeaning.byte_array_eq a.destination b.destination
  obtain ⟨s, hs, hsv⟩ := CodecMeaning.byte_array_eq a.source b.source
  obtain ⟨l, hl, hlv⟩ := u16_eq a.length_type b.length_type
  simp only [ethernet.Header.Insts.CoreCmpPartialEqHeader.eq, hd, hs, hl, bind_ok]
  cases d <;> cases s <;> cases l
  all_goals exact ⟨_, rfl, by cases a; cases b; simp_all⟩

#print axioms header_eq
#print axioms tag_eq

end LinkEthDerived
