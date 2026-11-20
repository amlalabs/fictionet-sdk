import LinkEthTag

/-! # The Ethernet MAC header, read from a slice

The header is a `fictionet-pz` struct (`protocols/link/src/ethernet.rs`): the
destination in the first 6 octets, the source in the next 6, the length/type
big-endian in the 2 after them. `ethernet::header` and `ethernet::tag` read
them with `read_from_prefix`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_link Wire LinkPz

namespace LinkEthRead

/-- The header in the first 14 octets. -/
def headerValue (l : Bytes) : ethernet.Header :=
  { destination := Std.Array.make 6#usize [l[0]!, l[1]!, l[2]!, l[3]!, l[4]!, l[5]!],
    source := Std.Array.make 6#usize [l[6]!, l[7]!, l[8]!, l[9]!, l[10]!, l[11]!],
    length_type := Std.Array.make 2#usize [l[12]!, l[13]!] }

theorem ofBytes_headOf (s : Slice U8) (h : ¬ s.length < (14#usize).val) :
    ethernet.Header.ofBytes (Pz.headOf 14#usize s h) = headerValue s.val := by
  simp [ethernet.Header.ofBytes, headerValue, Pz.headOf_val]

/-- `read_from_prefix` on every slice. -/
theorem read_spec (s : Slice U8) :
    ethernet.Header.Insts.Fictionet_pzFromBytes.read_from_prefix s =
      ok (if s.val.length < 14 then .Err () else .Ok (headerValue s.val, s.drop 14#usize)) := by
  rw [ethernet.Header.read_from_prefix_eq, LinkPz.readOf_eq]
  by_cases h : s.val.length < 14
  · simp [h]
  · simp only [show ¬ s.val.length < (14#usize).val by simpa using h, ↓reduceDIte, h, ↓reduceIte,
      ofBytes_headOf]

/-- The octets a header writes: the two addresses, then the length/type
big-endian. -/
def headerBytes (h : ethernet.Header) : Bytes :=
  h.destination.val ++ (h.source.val ++ beBytes 2 (num16 h.length_type).val)

theorem bytes_eq (h : ethernet.Header) : ethernet.Header.bytes h = headerBytes h := by
  simp only [ethernet.Header.bytes, headerBytes, ← bytes16]

theorem header_spec (sl : Slice U8) (hl : 14 ≤ sl.val.length) :
    ethernet.header sl = ok (.Ok (headerValue sl.val)) := by
  unfold ethernet.header
  rw [read_spec]
  simp [show ¬ sl.val.length < 14 by omega]

theorem tag_spec (sl : Slice U8) (hl : 4 ≤ sl.val.length) :
    ethernet.tag sl = ok (.Ok (LinkEthTag.tagValue sl.val)) := by
  unfold ethernet.tag
  rw [LinkEthTag.read_spec]
  simp [show ¬ sl.val.length < 4 by omega]

#print axioms header_spec
#print axioms tag_spec

end LinkEthRead
