import Records.Ethernet
import LinkEthTag
import CodecMeaning.Pull

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_link CodecInputProofs Wire CodecMeaning

namespace LinkEthRead

local notation "HF" => ethernet.Header.Insts.Fictionet_codecLayoutFieldsFlawSeenParts
local notation "HL" =>
  ethernet.Header.Insts.Fictionet_codecLayoutLayoutAHeaderFlawRecordHeaderFlawSeenPartsSeqPutArray6SeqPutArray6PutUintBe2Flaw
local notation "TF" => ethernet.Tag.Insts.Fictionet_codecLayoutFieldsFlawSeenParts
local notation "TL" =>
  ethernet.Tag.Insts.Fictionet_codecLayoutLayoutATagFlawRecordTagFlawSeenPartsSeqPutUintBe2PutUintBe2Flaw

theorem header_start : ∃ s, (HL).parser = ok s := by
  refine ⟨⟨0#usize, 0#usize, 0#usize, 0#usize, Ethernet.nothing,
    (Ethernet.arrayStart, Ethernet.arrayStart, Ethernet.uintStart, ()), none⟩, ?_⟩
  show layout.Record.new HF = _
  unfold layout.Record.new
  rw [Ethernet.header_parts, bind_ok]
  erw [Ethernet.header_shape.nothing]
  simp only [bind_ok]

theorem header_spec (sl : Slice U8) (hl : 14 ≤ sl.val.length) :
    ethernet.header sl = ok (.Ok (Ethernet.headerValue sl.val hl)) := by
  unfold ethernet.header
  have hn : ¬ Slice.len sl < 14#usize := by scalar_tac
  simp only [hn, ↓reduceIte]
  obtain ⟨s, hs⟩ := header_start
  have hs' : ethernet.Header.Insts.Fictionet_codecLayoutLayoutAHeaderFlawRecordHeaderFlawSeenPartsSeqPutArray6SeqPutArray6PutUintBe2Flaw.parser = ok s := hs
  rw [hs', bind_ok]
  have hp : fictionet_core.piece.Piece.new parse.Borrowed.Insts.CoreConvertAsRefSliceU8 sl =
      ok ⟨sl, 0#usize, Slice.len sl⟩ := by
    simp [fictionet_core.piece.Piece.new, parse.Borrowed.Insts.CoreConvertAsRefSliceU8.as_ref]
  rw [hp, bind_ok]
  have hr := Ethernet.header_reads s hs
  have hfifo := piece_fifo (fun s : Slice U8 => s)
    parse.Borrowed.Insts.CoreConvertAsRefSliceU8 (fun _ => rfl)
  obtain ⟨tick, s1, i1, hpull, -, hfeed⟩ := (layoutParser HL).pull_from hr.lawful
    .start _ _ _ hfifo (0#u64) ⟨sl, 0#usize, Slice.len sl⟩ ⟨by simp, by simp⟩
  have hstep : layout.Record.Insts.Fictionet_coreSMU8.step HF
      (fictionet_core.piece.Piece.Insts.Fictionet_coreSourceU8
        parse.Borrowed.Insts.CoreConvertAsRefSliceU8) s 0#u64 ⟨sl, 0#usize, Slice.len sl⟩ =
      ok (tick, s1, i1) := hpull
  rw [hstep, bind_ok]
  have hheld : pieceHeld (fun s : Slice U8 => s) ⟨sl, 0#usize, Slice.len sl⟩ = sl.val := by
    simp [pieceHeld, List.slice]
  rw [hheld] at hfeed
  have hm := hr.meets sl.val
  simp only [Ethernet.headerReads, hl, ↓reduceDIte] at hm
  obtain ⟨-, s1', s2, hf', -, hnext⟩ := hm
  have he : s1 = s1' := (Prod.mk.inj (hfeed.symm.trans hf')).1
  subst he
  have hnext' : layout.Record.Insts.Fictionet_coreSourceResultFedClause0_Error.next HF s1 =
      ok (some (.Ok (.Last (Ethernet.headerValue sl.val hl))), s2) := hnext
  simp [hnext']

theorem tag_start : ∃ s, (TL).parser = ok s := by
  refine ⟨⟨0#usize, 0#usize, 0#usize, 0#usize, LinkEthTag.nothing,
    (Parts.uintStart U16 2#usize, Parts.uintStart U16 2#usize, ()), none⟩, ?_⟩
  show layout.Record.new TF = _
  unfold layout.Record.new
  rw [LinkEthTag.tag_parts, bind_ok]
  erw [LinkEthTag.tag_shape.nothing]
  simp only [bind_ok]

theorem tag_spec (sl : Slice U8) (hl : 4 ≤ sl.val.length) :
    ethernet.tag sl = ok (.Ok (LinkEthTag.tagValue sl.val)) := by
  unfold ethernet.tag
  have hn : ¬ Slice.len sl < 4#usize := by scalar_tac
  simp only [hn, ↓reduceIte]
  obtain ⟨s, hs⟩ := tag_start
  have hs' : ethernet.Tag.Insts.Fictionet_codecLayoutLayoutATagFlawRecordTagFlawSeenPartsSeqPutUintBe2PutUintBe2Flaw.parser = ok s := hs
  rw [hs', bind_ok]
  have hp : fictionet_core.piece.Piece.new parse.Borrowed.Insts.CoreConvertAsRefSliceU8 sl =
      ok ⟨sl, 0#usize, Slice.len sl⟩ := by
    simp [fictionet_core.piece.Piece.new, parse.Borrowed.Insts.CoreConvertAsRefSliceU8.as_ref]
  rw [hp, bind_ok]
  have hr := LinkEthTag.tag_reads s hs
  have hfifo := piece_fifo (fun s : Slice U8 => s)
    parse.Borrowed.Insts.CoreConvertAsRefSliceU8 (fun _ => rfl)
  obtain ⟨tick, s1, i1, hpull, -, hfeed⟩ := (layoutParser TL).pull_from hr.lawful
    .start _ _ _ hfifo (0#u64) ⟨sl, 0#usize, Slice.len sl⟩ ⟨by simp, by simp⟩
  have hstep : layout.Record.Insts.Fictionet_coreSMU8.step TF
      (fictionet_core.piece.Piece.Insts.Fictionet_coreSourceU8
        parse.Borrowed.Insts.CoreConvertAsRefSliceU8) s 0#u64 ⟨sl, 0#usize, Slice.len sl⟩ =
      ok (tick, s1, i1) := hpull
  rw [hstep, bind_ok]
  have hheld : pieceHeld (fun s : Slice U8 => s) ⟨sl, 0#usize, Slice.len sl⟩ = sl.val := by
    simp [pieceHeld, List.slice]
  rw [hheld] at hfeed
  have hm := hr.meets sl.val
  simp only [LinkEthTag.tagReads, hl, ↓reduceIte] at hm
  obtain ⟨-, s1', s2, hf', -, hnext⟩ := hm
  have he : s1 = s1' := (Prod.mk.inj (hfeed.symm.trans hf')).1
  subst he
  have hnext' : layout.Record.Insts.Fictionet_coreSourceResultFedClause0_Error.next TF s1 =
      ok (some (.Ok (.Last (LinkEthTag.tagValue sl.val))), s2) := hnext
  simp [hnext']


#print axioms header_spec
#print axioms tag_spec

end LinkEthRead
