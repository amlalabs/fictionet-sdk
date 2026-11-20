import CodecMeaning.Command
import FictionetProtoLink

/-! # The Router Advertisement's fixed fields

`layout_record` proves from `layout!`'s field list (`protocols/link/src/ndp/fixed.rs`)
what the parser and `Layout::read` do. -/

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_link CodecInputProofs Wire CodecMeaning

namespace LinkNdAdvertisement

def number (l : Bytes) (i n : Nat) : Nat := beNat ((l.drop i).take n)

def wireValue (l : Bytes) : ndp.fixed.Advertisement :=
  ⟨uintOf .U8 (number l 0 1), uintOf .U8 (number l 1 1),
    uintOf .U16 (number l 2 2), uintOf .U8 (number l 4 1),
    uintOf .U8 (number l 5 1), uintOf .U16 (number l 6 2),
    uintOf .U32 (number l 8 4), uintOf .U32 (number l 12 4)⟩

def wireReads (l : Bytes) : Verdict ndp.fixed.Advertisement error.Flaw :=
  if 16 ≤ l.length then .last (wireValue l) 16
  else .short (if l = [] then .nothing else .refuse .Cut)

layout_record advertisement : ndp.fixed.Advertisement reads wireReads {
  kind: u8,
  code: u8,
  checksum: u16 be,
  hop_limit: u8,
  flags: u8,
  lifetime: u16 be,
  reachable: u32 be,
  retrans: u32 be,
}

#print axioms advertisement_read_sound

#print axioms advertisement_shape
#print axioms advertisement_reads

end LinkNdAdvertisement
