import LinkPz

/-! # The 802.1Q tag

The tag is a `fictionet-pz` struct (`protocols/link/src/ethernet.rs`): the tag
control field, then the length/type, both big-endian. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_link Wire LinkPz

namespace LinkEthTag

/-- The tag in the first 4 octets. -/
def tagValue (l : Bytes) : ethernet.Tag :=
  { control := Std.Array.make 2#usize [l[0]!, l[1]!],
    length_type := Std.Array.make 2#usize [l[2]!, l[3]!] }

theorem ofBytes_headOf (s : Slice U8) (h : ¬ s.length < (4#usize).val) :
    ethernet.Tag.ofBytes (Pz.headOf 4#usize s h) = tagValue s.val := by
  simp [ethernet.Tag.ofBytes, tagValue, Pz.headOf_val]

/-- `read_from_prefix` on every slice. -/
theorem read_spec (s : Slice U8) :
    ethernet.Tag.Insts.Fictionet_pzFromBytes.read_from_prefix s =
      ok (if s.val.length < 4 then .Err () else .Ok (tagValue s.val, s.drop 4#usize)) := by
  rw [ethernet.Tag.read_from_prefix_eq, LinkPz.readOf_eq]
  by_cases h : s.val.length < 4
  · simp [h]
  · simp only [show ¬ s.val.length < (4#usize).val by simpa using h, ↓reduceDIte, h, ↓reduceIte,
      ofBytes_headOf]

/-- The octets a tag writes: both fields big-endian. -/
def tagBytes (v : ethernet.Tag) : Bytes :=
  beBytes 2 (num16 v.control).val ++ beBytes 2 (num16 v.length_type).val

theorem bytes_eq (v : ethernet.Tag) : ethernet.Tag.bytes v = tagBytes v := by
  simp only [ethernet.Tag.bytes, tagBytes, ← bytes16]

#print axioms read_spec
#print axioms bytes_eq

end LinkEthTag
