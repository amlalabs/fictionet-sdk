import CodecMeaning.Command
import FictionetProtoLink

/-! # The Redirect's fixed fields

`layout_record` proves from `layout!`'s field list (`protocols/link/src/ndp/fixed.rs`)
what the parser and `Layout::read` do. -/

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_link CodecInputProofs Wire CodecMeaning

namespace LinkNdRedirect

def number (l : Bytes) (i n : Nat) : Nat := beNat ((l.drop i).take n)

def wireArray (l : Bytes) (i : Nat) (h : i + 16 ≤ l.length) : Array U8 16#usize :=
  Array.from ((l.drop i).take 16) (by
    simp only [List.length_take, List.length_drop]
    have hv : (16#usize).val = 16 := by decide
    omega)

def wireValue (l : Bytes) (h : 40 ≤ l.length) : ndp.fixed.Redirect :=
  ⟨uintOf .U8 (number l 0 1), uintOf .U8 (number l 1 1),
    uintOf .U16 (number l 2 2), uintOf .U32 (number l 4 4),
    wireArray l 8 (by omega), wireArray l 24 (by omega)⟩

def wireReads (l : Bytes) : Verdict ndp.fixed.Redirect error.Flaw :=
  if h : 40 ≤ l.length then .last (wireValue l h) 40
  else .short (if l = [] then .nothing else .refuse .Cut)

layout_record redirect : ndp.fixed.Redirect reads wireReads {
  kind: u8,
  code: u8,
  checksum: u16 be,
  reserved: u32 be,
  target: [u8; 16],
  destination: [u8; 16],
}

#print axioms redirect_read_sound

#print axioms redirect_shape
#print axioms redirect_reads

end LinkNdRedirect
