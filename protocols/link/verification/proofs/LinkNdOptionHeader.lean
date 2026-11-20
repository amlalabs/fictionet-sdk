import CodecMeaning.Command
import FictionetProtoLink

/-! # A Neighbor Discovery option's header

`layout_record` proves from `layout!`'s field list
(`protocols/link/src/ndp/option_fixed.rs`) what the parser and `Layout::read` do:
the option's type, then its length in units of 8 octets. -/

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_link CodecInputProofs Wire CodecMeaning

namespace LinkNdOptionHeader

def wireValue (bytes : Bytes) : ndp.option_fixed.OptionHeader :=
  ⟨uintOf .U8 (beNat (bytes.take 1)), uintOf .U8 (beNat (bytes.drop 1 |>.take 1))⟩

def wireReads (bytes : Bytes) : Verdict ndp.option_fixed.OptionHeader error.Flaw :=
  if 2 ≤ bytes.length then .last (wireValue bytes) 2
  else .short (if bytes = [] then .nothing else .refuse .Cut)

layout_record header : ndp.option_fixed.OptionHeader reads wireReads {
  kind: u8,
  units: u8,
}

#print axioms header_shape

#print axioms header_read_sound

#print axioms header_reads

end LinkNdOptionHeader
