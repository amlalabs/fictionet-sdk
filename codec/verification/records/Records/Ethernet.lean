module

public import CodecMeaning.Command
public import CodecMeaning.List
public import FictionetProtoLink

@[expose] public section

/-! # The Ethernet MAC header

`layout_record` proves from `layout!`'s field list (`protocols/link/src/ethernet.rs`)
what the parser, `Layout::read` and the emitter do. A list of headers reads one
after another (`header_list_reads`). -/

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_link CodecInputProofs Wire

namespace CodecMeaning.Ethernet

local notation "Bytes6" => ArrayU8N.Insts.Fictionet_codecLayoutLayoutAArrayU8NFlawReadArrayPutArrayCut 6#usize
local notation "U16Be" =>
  layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError
    parse.Be.Insts.Fictionet_codecParseEndian

/-- The header in the first 14 bytes: destination the first 6, source the
next 6, length/type the big-endian number of the 2 after them. -/
def headerValue (l : Bytes) (h : 14 ≤ l.length) : ethernet.Header :=
  { destination := Array.from (l.take 6) (by simp; omega)
    source := Array.from ((l.drop 6).take 6) (by simp; omega)
    length_type := uintOf .U16 (beNat ((l.drop 12).take 2)) }

/-- Raw fields, or an incomplete header. -/
def headerReads (l : Bytes) : Verdict ethernet.Header error.Flaw :=
  if h : 14 ≤ l.length then .last (headerValue l h) 14
  else .short (if l = [] then .nothing else .refuse .Cut)

layout_record header : ethernet.Header reads headerReads {
  destination: [u8; 6],
  source: [u8; 6],
  length_type: u16 be,
}

/-! ## A list of headers -/

/-- The header's verdicts never give `more`. -/
theorem header_flat (l : Bytes) : (headerReads l).Flat := by
  unfold headerReads
  repeat' first | trivial | split

/-- The header's parts at their start, as `layout!`'s `parts` gives them. -/
theorem header_parts_eq : ethernet.Header.Insts.Fictionet_codecLayoutFieldsFlawSeenParts.parts =
    ok ((CodecMeaning.Parts.arrayStart 6#usize, (CodecMeaning.Parts.arrayStart 6#usize,
      (CodecMeaning.Parts.uintStart U16 2#usize, ()))) : Parts) :=
  header_parts

/-- Resetting the header's parts returns each field to its constructor. -/
theorem header_parts_reset (pt : Parts) :
    ethernet.Header.Insts.Fictionet_codecLayoutFieldsFlawSeenParts.PartsInst.reset pt =
    ok ((CodecMeaning.Parts.arrayStart 6#usize, (CodecMeaning.Parts.arrayStart 6#usize,
      (CodecMeaning.Parts.uintStart U16 2#usize, ()))) : Parts) := by
  rcases pt with ⟨a, b, c, u⟩
  simp only [ethernet.Header.CODEC.Parts.Insts.Fictionet_codecLayoutParts.reset, Std.bind_pure]
  apply pair_parts_reset (pa := (Bytes6).parseParseInst) (ba := (Bytes6).parseBytewiseInst)
  · exact (array_reset 6#usize a).trans rfl
  · apply pair_parts_reset (pa := (Bytes6).parseParseInst) (ba := (Bytes6).parseBytewiseInst)
    · exact (array_reset 6#usize b).trans rfl
    · apply pair_parts_reset (pa := (U16Be).parseParseInst) (ba := (U16Be).parseBytewiseInst)
      · exact (uint_reset 2#usize parse.Be.Insts.Fictionet_codecParseEndian
          U16.Insts.Fictionet_codecParseNumber c).trans rfl
      · exact tuple_parts_reset u

/-- The header parser's `reset` gives its start, from every state. -/
theorem header_reset (s t : layout.Record ethernet.Header error.Flaw Seen Parts)
    (hs : (HeaderLayout).parser = ok s) : (HeaderLayout).parseParseInst.reset t = ok s :=
  (record_reset _ t _ nothing (header_parts_reset t.parts) header_parts header_shape.nothing).trans hs

/-- `ListOf<Header>` (`list(Header)`), from its parser, reads Ethernet
headers one after another until the input ends, each as `headerReads`
says, with a rule's refusal refusing the list. -/
theorem header_list_reads (s : layout.Listed ethernet.Header
      (layout.Record ethernet.Header error.Flaw Seen Parts) error.Flaw)
    (hs : layout.ListOf.Insts.Fictionet_codecLayoutLayoutAListClause0_ErrorListedPutBytesClause0_Error.parser
      HeaderLayout = ok s) :
    (listedParser HeaderLayout).ReadsFrom s (listReads headerReads id id none) := by
  obtain ⟨s0, hs0⟩ : ∃ s0, (HeaderLayout).parser = ok s0 := header_shape.new_total
  exact listed_reads HeaderLayout (fun _ => rfl) (fun _ => rfl) s0 hs0 (header_reads s0 hs0)
    header_flat _ (Keeps.always _ _ s0 (fun t => header_reset s0 t hs0)) s hs

#print axioms header_reads
#print axioms header_read_sound
#print axioms header_list_reads

end CodecMeaning.Ethernet
