import CodecMeaning.Command
import FictionetProtoLink

/-! # The ARP header

`layout_record` proves from `layout!`'s field list (`protocols/link/src/arp.rs`)
what the parser, `Layout::read` and the emitter do: RFC 826's fixed fields, read
one after another. -/

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_link CodecInputProofs Wire CodecMeaning

namespace LinkArpHeader

def num (l : Bytes) (i n : Nat) : Nat := beNat ((l.drop i).take n)

def headerValue (l : Bytes) : arp.Header :=
  ⟨uintOf .U16 (num l 0 2), uintOf .U16 (num l 2 2),
    uintOf .U8 (num l 4 1), uintOf .U8 (num l 5 1), uintOf .U16 (num l 6 2)⟩

def headerReads (l : Bytes) : Verdict arp.Header error.Flaw :=
  if 8 ≤ l.length then .last (headerValue l) 8
  else .short (if l = [] then .nothing else .refuse .Cut)

layout_record header : arp.Header reads headerReads {
  hardware: u16 be,
  protocol: u16 be,
  hardware_len: u8,
  protocol_len: u8,
  operation: u16 be,
}

#print axioms header_read_sound

#print axioms header_reads

def headerBytes (v : arp.Header) : Bytes :=
  beBytes 2 v.hardware.val ++ (beBytes 2 v.protocol.val ++
    (beBytes 1 v.hardware_len.val ++ (beBytes 1 v.protocol_len.val ++ beBytes 2 v.operation.val)))

theorem header_emitter (v : arp.Header) (bytes : Slice U8) :
    EmitsAs (HeaderLayout).emitEmitInst ((HeaderLayout).emitter v bytes)
      (.Ok (headerBytes v)) :=
  header_emits v bytes

#print axioms header_emitter

theorem header_clone (h : arp.Header) : arp.Header.Insts.CoreCloneClone.clone h = ok h := rfl

theorem seen_clone (s : Seen) : arp.Header.CODEC.Seen.Insts.CoreCloneClone.clone s = ok s := rfl

theorem header_assert_fields (h : arp.Header) :
    arp.Header.Insts.CoreCmpEq.assert_fields_are_eq h = ok () := rfl

theorem header_eq (a b : arp.Header) :
    ∃ same, arp.Header.Insts.CoreCmpPartialEqHeader.eq a b = ok same ∧ (same = true ↔ a = b) := by
  obtain ⟨ah, ap, al, aq, ao⟩ := a
  obtain ⟨bh, bp, bl, bq, bo⟩ := b
  unfold arp.Header.Insts.CoreCmpPartialEqHeader.eq
  repeat' split
  all_goals refine ⟨_, rfl, ?_⟩
  all_goals simp_all

#print axioms header_eq

end LinkArpHeader
