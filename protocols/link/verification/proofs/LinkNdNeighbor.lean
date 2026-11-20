import CodecMeaning.Command
import FictionetProtoLink

/-! # The Neighbor Solicitation's and Advertisement's fixed fields

`layout_record` proves from `layout!`'s field list (`protocols/link/src/ndp/fixed.rs`)
what the parser and `Layout::read` do. -/

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_link CodecInputProofs Wire CodecMeaning

namespace LinkNdNeighbor

def number (l : Bytes) (i n : Nat) : Nat := beNat ((l.drop i).take n)

def wireValue (l : Bytes) (h : 24 ≤ l.length) : ndp.fixed.Neighbor :=
  ⟨uintOf .U8 (number l 0 1), uintOf .U8 (number l 1 1),
    uintOf .U16 (number l 2 2), uintOf .U32 (number l 4 4),
    Array.from ((l.drop 8).take 16) (by
      simp only [List.length_take, List.length_drop]
      have hv : (16#usize).val = 16 := by decide
      omega)⟩

def wireReads (l : Bytes) : Verdict ndp.fixed.Neighbor error.Flaw :=
  if h : 24 ≤ l.length then .last (wireValue l h) 24
  else .short (if l = [] then .nothing else .refuse .Cut)

layout_record neighbor : ndp.fixed.Neighbor reads wireReads {
  kind: u8,
  code: u8,
  checksum: u16 be,
  flags: u32 be,
  target: [u8; 16],
}

#print axioms neighbor_read_sound

#print axioms neighbor_shape
#print axioms neighbor_reads

end LinkNdNeighbor
