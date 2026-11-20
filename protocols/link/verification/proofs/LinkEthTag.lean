import CodecMeaning.Command
import FictionetProtoLink

/-! # The 802.1Q tag

`layout_record` proves from `layout!`'s field list (`protocols/link/src/ethernet.rs`)
what the parser, `Layout::read` and the emitter do: the tag control field, then the
length/type, both big-endian. -/

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_link CodecInputProofs Wire CodecMeaning

namespace LinkEthTag

def tagValue (l : Bytes) : ethernet.Tag :=
  ⟨uintOf .U16 (beNat (l.take 2)), uintOf .U16 (beNat ((l.drop 2).take 2))⟩

def tagReads (l : Bytes) : Verdict ethernet.Tag error.Flaw :=
  if 4 ≤ l.length then .last (tagValue l) 4
  else .short (if l = [] then .nothing else .refuse .Cut)

layout_record tag : ethernet.Tag reads tagReads {
  control: u16 be,
  length_type: u16 be,
}

def tagBytes (v : ethernet.Tag) : Bytes :=
  beBytes 2 v.control.val ++ beBytes 2 v.length_type.val

theorem tag_emitter (v : ethernet.Tag) (bytes : Slice U8) :
    EmitsAs (TagLayout).emitEmitInst ((TagLayout).emitter v bytes) (.Ok (tagBytes v)) :=
  tag_emits v bytes

#print axioms tag_read_sound
#print axioms tag_reads
#print axioms tag_emitter

end LinkEthTag
