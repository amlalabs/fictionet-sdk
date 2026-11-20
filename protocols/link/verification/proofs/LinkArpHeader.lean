import LinkPz

/-! # The ARP header

The header is a `fictionet-pz` struct (`protocols/link/src/arp.rs`): RFC 826's
fixed fields at fixed offsets. The derive's theorems say what
`read_from_prefix` and `pz_write` compute; this file names the header the
first 8 octets give and the octets a header writes. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_link Wire LinkPz

namespace LinkArpHeader

/-- The header in the first 8 octets. -/
def headerValue (l : Bytes) : arp.Header :=
  { hardware := Std.Array.make 2#usize [l[0]!, l[1]!],
    protocol := Std.Array.make 2#usize [l[2]!, l[3]!],
    hardware_len := l[4]!,
    protocol_len := l[5]!,
    operation := Std.Array.make 2#usize [l[6]!, l[7]!] }

/-- The first octets of a slice are the slice's. -/
theorem ofBytes_headOf (s : Slice U8) (h : ¬ s.length < (8#usize).val) :
    arp.Header.ofBytes (Pz.headOf 8#usize s h) = headerValue s.val := by
  simp [arp.Header.ofBytes, headerValue, Pz.headOf_val]

/-- `read_from_prefix` on every slice. -/
theorem read_spec (s : Slice U8) :
    arp.Header.Insts.Fictionet_pzFromBytes.read_from_prefix s =
      ok (if s.val.length < 8 then .Err () else .Ok (headerValue s.val, s.drop 8#usize)) := by
  rw [arp.Header.read_from_prefix_eq, LinkPz.readOf_eq]
  by_cases h : s.val.length < 8
  · simp [h]
  · simp only [show ¬ s.val.length < (8#usize).val by simpa using h, ↓reduceDIte, h, ↓reduceIte,
      ofBytes_headOf]

/-- The octets a header writes: each field in order, big-endian. -/
def headerBytes (v : arp.Header) : Bytes :=
  beBytes 2 (num16 v.hardware).val ++ (beBytes 2 (num16 v.protocol).val ++
    (beBytes 1 v.hardware_len.val ++ (beBytes 1 v.protocol_len.val ++
      beBytes 2 (num16 v.operation).val)))

theorem beBytes_one (x : U8) : beBytes 1 x.val = [x] := by
  simp [beBytes, byte_val_self]

theorem bytes_eq (v : arp.Header) : arp.Header.bytes v = headerBytes v := by
  simp only [arp.Header.bytes, headerBytes, ← bytes16, beBytes_one, List.cons_append]

/-- `pz_write` writes `headerBytes`. -/
theorem write_spec (v : arp.Header) :
    ∃ a, arp.Header.pz_write v = ok a ∧ a.val = headerBytes v :=
  ⟨_, arp.Header.pz_write_eq v, by rw [arp.Header.toBytes_val, bytes_eq]⟩

#print axioms read_spec
#print axioms write_spec

end LinkArpHeader
