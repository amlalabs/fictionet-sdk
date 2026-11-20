import CodecMeaning.Command
import FictionetProtoLink

/-! # The Router Solicitation's fixed fields

`layout_record` proves from `layout!`'s field list (`protocols/link/src/ndp/fixed.rs`)
what the parser and `Layout::read` do. -/

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_link CodecInputProofs Wire CodecMeaning

namespace LinkNdSolicitation

def number (l : Bytes) (i n : Nat) : Nat := beNat ((l.drop i).take n)

def wireValue (l : Bytes) : ndp.fixed.Solicitation :=
  ⟨uintOf .U8 (number l 0 1), uintOf .U8 (number l 1 1),
    uintOf .U16 (number l 2 2), uintOf .U32 (number l 4 4)⟩

def wireReads (l : Bytes) : Verdict ndp.fixed.Solicitation error.Flaw :=
  if 8 ≤ l.length then .last (wireValue l) 8
  else .short (if l = [] then .nothing else .refuse .Cut)

layout_record solicitation : ndp.fixed.Solicitation reads wireReads {
  kind: u8,
  code: u8,
  checksum: u16 be,
  reserved: u32 be,
}

#print axioms solicitation_read_sound

#print axioms solicitation_shape
#print axioms solicitation_reads

end LinkNdSolicitation
