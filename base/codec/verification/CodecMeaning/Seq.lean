module

public import CodecMeaning.Array
public import CodecMeaning.Uint
public import CodecMeaning.Until
public import Proofs
import all FictionetCodec.Groups.P_Insts_CoreOpsFunctionFnOnceTupleASeqError_call_once
import all FictionetCodec.Groups.P_Insts_CoreOpsFunctionFnOnceTupleBSeqError_call_once
import all FictionetCodec.Groups.P_Insts_CoreOpsFunctionFnOnceTupleYPart_call_once
import all FictionetCodec.Groups.parse_Fed_found
import all FictionetCodec.Groups.parse_Fed_is_last
import all FictionetCodec.Groups.parse_Fed_map
import all FictionetCodec.Groups.parse_Part_Second_constructor
import all FictionetCodec.Groups.parse_SeqError_First_constructor
import all FictionetCodec.Groups.parse_SeqError_Second_constructor
import all FictionetCodec.Groups.parse_Seq_Insts_Fictionet_codecParseBytewise_byte
import all FictionetCodec.Groups.parse_Seq_Insts_Fictionet_codecParseBytewise_full
import all FictionetCodec.Groups.parse_Seq_Insts_Fictionet_codecParseParsePartSeqError_end
import all FictionetCodec.Groups.parse_Seq_Insts_Fictionet_codecParseParsePartSeqError_next
import all FictionetCodec.Groups.parse_Seq_Insts_Fictionet_codecParseParsePartSeqError_reset
import all FictionetCodec.Groups.parse_Seq_new

@[expose] public section

/-! # `Seq`: one parser, then another

`Seq<A, B>` reads what `A` reads, giving each of `A`'s parts as
`Fed::More(Part::First v)`, then reads what `B` reads on the bytes after
`A`'s last part, giving `B`'s parts as `Part::Second`; `B`'s last part is
`Seq`'s last. A refusal of `A` or `B` is `SeqError::First` or
`SeqError::Second`. Ending the input while `B` reads gives what `B`'s ending
gives, and `SeqError::Cut` where `B` has started no value.

Two conditions on the parts, both stated in `seq_reads`:
* `A`'s verdicts never complete a value when the input ends
  (`Verdict.NoEndValue`). `Seq` would then give `A`'s value and go on to
  `B`'s ending, which an `Ending` cannot say.
* `B` keeps `Parser.EndsAgain`: `Seq` ends `B` once from `end` and again
  from `next`. -/

open Aeneas Aeneas.Std Result
open fictionet_codec CodecInputProofs Wire

namespace CodecMeaning

/-- A sequence starts with its two parts and no pending completion. -/
theorem seq_new {A B : Type} (first : A) (second : B) :
    parse.Seq.new first second = ok ⟨first, second, false, false, false⟩ := by rfl

#print axioms seq_new

section Verdicts

variable {α β ε φ : Type}

/-- What ending the input gives `Seq` while its second part reads. -/
def Ending.second : Ending β φ → Ending (parse.Part α β) (parse.SeqError ε φ)
  | .value w => .value (.Second w)
  | .refuse e => .refuse (.Second e)
  | .refuseAfter e => .refuseAfter (.Second e)
  | .nothing => .refuseAfter .Cut

/-- `Seq`'s verdict while its second part reads: the part's verdict, with
its values as `Part::Second` and its refusals as `SeqError::Second`. -/
def Verdict.second : Verdict β φ → Verdict (parse.Part α β) (parse.SeqError ε φ)
  | .last w n => .last (.Second w) n
  | .more w n rest => .more (.Second w) n rest.second
  | .refuse e n => .refuse (.Second e) n
  | .short e => .short e.second

/-- What ending the input gives `Seq` while its first part reads. An ending
that completes the first part's value is not covered (`seq_reads` rules it
out); it is given `nothing` here only to make the function total. -/
def Ending.first : Ending α ε → Ending (parse.Part α β) (parse.SeqError ε φ)
  | .value _ => .nothing
  | .refuse e => .refuse (.First e)
  | .refuseAfter e => .refuseAfter (.First e)
  | .nothing => .nothing

/-- `Seq`'s verdict on input `l`, given the first part's verdict on `l` and
the second part's verdict function: each of the first part's values as a
`Part::First` that is never last, then the second part's verdict on the
bytes after the first part's last value. -/
def Verdict.seq (DB : Bytes → Verdict β φ) :
    Verdict α ε → Bytes → Verdict (parse.Part α β) (parse.SeqError ε φ)
  | .last v n, l => .more (.First v) n (DB (l.drop n)).second
  | .more v n rest, l => .more (.First v) n (Verdict.seq DB rest (l.drop n))
  | .refuse e n, _ => .refuse (.First e) n
  | .short e, _ => .short e.first

/-- What `Seq<A, B>` reads, from what `A` and `B` read. -/
def seqReads (DA : Bytes → Verdict α ε) (DB : Bytes → Verdict β φ) (l : Bytes) :
    Verdict (parse.Part α β) (parse.SeqError ε φ) :=
  (DA l).seq DB l

end Verdicts

section Parser

variable {A B OA EA OB EB : Type} (PA : parse.Parse A OA EA) (BA : parse.Bytewise A)
  (PB : parse.Parse B OB EB) (BB : parse.Bytewise B)

/-- The translated `Seq<A, B>`. -/
def seqParser : Parser (parse.Seq A B) (parse.Part OA OB) (parse.SeqError EA EB) :=
  Parser.ofParse (parse.Seq.Insts.Fictionet_codecParseParsePartSeqError PA BA PB BB)
    (parse.Seq.Insts.Fictionet_codecParseBytewise PA BA PB BB)

theorem seq_full_first {a0 : A} (hA : (Parser.ofParse PA BA).LawfulFrom a0)
    (s : parse.Seq A B) (hr : (Parser.ofParse PA BA).Reach a0 s.first) (hg : s.given = false)
    (he : s.ended = false) (ho : s.on_second = false) :
    (seqParser PA BA PB BB).full s = (Parser.ofParse PA BA).full s.first := by
  have h := hA.full_eq _ hr
  simp only [Parser.ofParse] at h
  apply fullMeaning_of_eq
  simp [seqParser, Parser.ofParse, parse.Seq.Insts.Fictionet_codecParseBytewise.full, hg, he,
    ho, h]

theorem seq_full_second {b0 : B} (hB : (Parser.ofParse PB BB).LawfulFrom b0)
    (s : parse.Seq A B) (hr : (Parser.ofParse PB BB).Reach b0 s.second) (hg : s.given = false)
    (he : s.ended = false) (ho : s.on_second = true) :
    (seqParser PA BA PB BB).full s = (Parser.ofParse PB BB).full s.second := by
  have h := hB.full_eq _ hr
  simp only [Parser.ofParse] at h
  apply fullMeaning_of_eq
  simp [seqParser, Parser.ofParse, parse.Seq.Insts.Fictionet_codecParseBytewise.full, hg, he,
    ho, h]

theorem seq_byte_first {a0 : A} (hA : (Parser.ofParse PA BA).LawfulFrom a0)
    (s : parse.Seq A B) (hr : (Parser.ofParse PA BA).Reach a0 s.first) (b : U8)
    (hg : s.given = false) (he : s.ended = false) (ho : s.on_second = false)
    (hf : (Parser.ofParse PA BA).full s.first = false) :
    (seqParser PA BA PB BB).byte s b = { s with first := (Parser.ofParse PA BA).byte s.first b } := by
  have h1 := hA.full_eq _ hr
  have h2 := hA.byte_eq _ hr b
  simp only [Parser.ofParse] at h1 h2 hf
  apply byteMeaning_of_eq
  show parse.Seq.Insts.Fictionet_codecParseBytewise.byte PA BA PB BB s b = ok _
  simp [parse.Seq.Insts.Fictionet_codecParseBytewise.byte,
    parse.Seq.Insts.Fictionet_codecParseBytewise.full, hg, he, ho, h1, h2, hf, Parser.ofParse]

theorem seq_byte_second {b0 : B} (hB : (Parser.ofParse PB BB).LawfulFrom b0)
    (s : parse.Seq A B) (hr : (Parser.ofParse PB BB).Reach b0 s.second) (b : U8)
    (hg : s.given = false) (he : s.ended = false) (ho : s.on_second = true)
    (hf : (Parser.ofParse PB BB).full s.second = false) :
    (seqParser PA BA PB BB).byte s b =
      { s with second := (Parser.ofParse PB BB).byte s.second b } := by
  have h1 := hB.full_eq _ hr
  have h2 := hB.byte_eq _ hr b
  simp only [Parser.ofParse] at h1 h2 hf
  apply byteMeaning_of_eq
  show parse.Seq.Insts.Fictionet_codecParseBytewise.byte PA BA PB BB s b = ok _
  simp [parse.Seq.Insts.Fictionet_codecParseBytewise.byte,
    parse.Seq.Insts.Fictionet_codecParseBytewise.full, hg, he, ho, h1, h2, hf, Parser.ofParse]

/-- While the first part reads, `Seq` takes bytes as the first part does. -/
theorem seq_feed_first {a0 : A} (hA : (Parser.ofParse PA BA).LawfulFrom a0)
    (l : Bytes) : ∀ (s : parse.Seq A B), (Parser.ofParse PA BA).Reach a0 s.first →
      s.given = false → s.ended = false → s.on_second = false →
      (seqParser PA BA PB BB).feed s l =
        ({ s with first := ((Parser.ofParse PA BA).feed s.first l).1 },
          ((Parser.ofParse PA BA).feed s.first l).2) := by
  induction l with
  | nil => intro s _ _ _ _; simp [Parser.feed, feed]
  | cons b l ih =>
    intro s hr hg he ho
    by_cases hf : (Parser.ofParse PA BA).full s.first = true
    · have hs : (seqParser PA BA PB BB).full s = true := by
        rw [seq_full_first PA BA PB BB hA s hr hg he ho, hf]
      simp [Parser.feed, feed, hs, hf]
    · have hf' : (Parser.ofParse PA BA).full s.first = false := by simpa using hf
      have hs : (seqParser PA BA PB BB).full s = false := by
        rw [seq_full_first PA BA PB BB hA s hr hg he ho]; exact hf'
      simp only [Parser.feed, feed, hs, hf', Bool.false_eq_true, ↓reduceIte]
      rw [seq_byte_first PA BA PB BB hA s hr b hg he ho hf']
      exact ih _ (hr.byte b) hg he ho

/-- While the second part reads, `Seq` takes bytes as the second part does. -/
theorem seq_feed_second {b0 : B} (hB : (Parser.ofParse PB BB).LawfulFrom b0)
    (l : Bytes) : ∀ (s : parse.Seq A B), (Parser.ofParse PB BB).Reach b0 s.second →
      s.given = false → s.ended = false → s.on_second = true →
      (seqParser PA BA PB BB).feed s l =
        ({ s with second := ((Parser.ofParse PB BB).feed s.second l).1 },
          ((Parser.ofParse PB BB).feed s.second l).2) := by
  induction l with
  | nil => intro s _ _ _ _; simp [Parser.feed, feed]
  | cons b l ih =>
    intro s hr hg he ho
    by_cases hf : (Parser.ofParse PB BB).full s.second = true
    · have hs : (seqParser PA BA PB BB).full s = true := by
        rw [seq_full_second PA BA PB BB hB s hr hg he ho, hf]
      simp [Parser.feed, feed, hs, hf]
    · have hf' : (Parser.ofParse PB BB).full s.second = false := by simpa using hf
      have hs : (seqParser PA BA PB BB).full s = false := by
        rw [seq_full_second PA BA PB BB hB s hr hg he ho]; exact hf'
      simp only [Parser.feed, feed, hs, hf', Bool.false_eq_true, ↓reduceIte]
      rw [seq_byte_second PA BA PB BB hB s hr b hg he ho hf']
      exact ih _ (hr.byte b) hg he ho

/-- While the second part reads, `Seq` does what the second part's verdict
says, with its values as `Part::Second`. -/
theorem seq_meets_second {b0 : B} (hB : (Parser.ofParse PB BB).LawfulFrom b0)
    (again : (Parser.ofParse PB BB).EndsAgain) :
    ∀ (vb : Verdict OB EB) (s : parse.Seq A B) (l : Bytes),
      (Parser.ofParse PB BB).Reach b0 s.second → s.given = false →
      s.ended = false → s.on_second = true → (Parser.ofParse PB BB).MeetsAt s.second l vb →
      (seqParser PA BA PB BB).MeetsAt s l (vb.second (α := OA) (ε := EA)) := by
  intro vb
  induction vb with
  | last w n =>
    intro s l hr hg he ho h
    obtain ⟨hn, s1, s2, hfeed, hfull, hnext⟩ := h
    have hr1 := Parser.reach_of_feed _ hr hfeed
    simp only [Parser.ofParse] at hnext
    simp only [Verdict.second, Parser.MeetsAt]
    refine ⟨hn, { s with second := s1 }, { s with second := s2, given := true }, ?_, ?_, ?_⟩
    · rw [seq_feed_second PA BA PB BB hB l s hr hg he ho, hfeed]
    · rw [seq_full_second PA BA PB BB hB { s with second := s1 } hr1 hg he ho]; exact hfull
    · simp [seqParser, Parser.ofParse, parse.Seq.Insts.Fictionet_codecParseParsePartSeqError.next,
        hg, he, ho, hnext, parse.Fed.is_last, parse.Fed.map,
        P.Insts.CoreOpsFunctionFnOnceTupleYPart.call_once, parse.Part.Second.constructor]
  | more w n rest ih =>
    intro s l hr hg he ho h
    obtain ⟨hn, s1, s2, hfeed, hfull, hnext, hrest⟩ := h
    have hr1 := Parser.reach_of_feed _ hr hfeed
    have hr2 := hr1.more hnext
    simp only [Parser.ofParse] at hnext
    simp only [Verdict.second, Parser.MeetsAt]
    refine ⟨hn, { s with second := s1 }, { s with second := s2, given := false }, ?_, ?_, ?_,
      ih _ _ hr2 rfl he ho hrest⟩
    · rw [seq_feed_second PA BA PB BB hB l s hr hg he ho, hfeed]
    · rw [seq_full_second PA BA PB BB hB { s with second := s1 } hr1 hg he ho]; exact hfull
    · simp [seqParser, Parser.ofParse, parse.Seq.Insts.Fictionet_codecParseParsePartSeqError.next,
        hg, he, ho, hnext, parse.Fed.is_last, parse.Fed.map,
        P.Insts.CoreOpsFunctionFnOnceTupleYPart.call_once, parse.Part.Second.constructor]
  | refuse e n =>
    intro s l hr hg he ho h
    obtain ⟨hn, s1, s2, hfeed, hfull, hnext⟩ := h
    have hr1 := Parser.reach_of_feed _ hr hfeed
    simp only [Parser.ofParse] at hnext
    simp only [Verdict.second, Parser.MeetsAt]
    refine ⟨hn, { s with second := s1 }, { s with second := s2, given := true }, ?_, ?_, ?_⟩
    · rw [seq_feed_second PA BA PB BB hB l s hr hg he ho, hfeed]
    · rw [seq_full_second PA BA PB BB hB { s with second := s1 } hr1 hg he ho]; exact hfull
    · simp [seqParser, Parser.ofParse, parse.Seq.Insts.Fictionet_codecParseParsePartSeqError.next,
        hg, he, ho, hnext]
  | short e =>
    intro s l hr hg he ho h
    obtain ⟨s1, hfeed, hfull, hnext, hends⟩ := h
    have hr1 := Parser.reach_of_feed _ hr hfeed
    simp only [Parser.ofParse] at hnext
    simp only [Verdict.second, Parser.MeetsAt]
    refine ⟨{ s with second := s1 }, ?_, ?_, ?_, ?_⟩
    · rw [seq_feed_second PA BA PB BB hB l s hr hg he ho, hfeed]
    · rw [seq_full_second PA BA PB BB hB { s with second := s1 } hr1 hg he ho]; exact hfull
    · simp [seqParser, Parser.ofParse, parse.Seq.Insts.Fictionet_codecParseParsePartSeqError.next,
        hg, he, ho, hnext]
    · cases e with
      | value w =>
        obtain ⟨s2, s3, hstop, hnext2⟩ := hends
        have hagain := again s1 s2 hstop
        simp only [Parser.ofParse] at hstop hnext2 hagain
        refine ⟨{ s with second := s2, ended := true },
          { s with second := s3, ended := true, given := true }, ?_, ?_⟩
        · simp [seqParser, Parser.ofParse, parse.Seq.Insts.Fictionet_codecParseParsePartSeqError.end,
            hg, ho, hstop]
        · simp [seqParser, Parser.ofParse,
            parse.Seq.Insts.Fictionet_codecParseParsePartSeqError.next, hg, ho, hagain,
            hnext2, parse.Fed.is_last, parse.Fed.map,
            P.Insts.CoreOpsFunctionFnOnceTupleYPart.call_once, parse.Part.Second.constructor]
      | refuse e =>
        obtain ⟨s2, hstop⟩ := hends
        simp only [Parser.ofParse] at hstop
        refine ⟨{ s with second := s2, ended := true }, ?_⟩
        simp [seqParser, Parser.ofParse, parse.Seq.Insts.Fictionet_codecParseParsePartSeqError.end,
          hg, ho, hstop, P.Insts.CoreOpsFunctionFnOnceTupleBSeqError.call_once,
          parse.SeqError.Second.constructor]
      | refuseAfter e =>
        obtain ⟨s2, s3, hstop, hnext2⟩ := hends
        have hagain := again s1 s2 hstop
        simp only [Parser.ofParse] at hstop hnext2 hagain
        refine ⟨{ s with second := s2, ended := true },
          { s with second := s3, ended := true, given := true }, ?_, ?_⟩
        · simp [seqParser, Parser.ofParse, parse.Seq.Insts.Fictionet_codecParseParsePartSeqError.end,
            hg, ho, hstop]
        · simp [seqParser, Parser.ofParse,
            parse.Seq.Insts.Fictionet_codecParseParsePartSeqError.next, hg, ho, hagain,
            hnext2]
      | nothing =>
        obtain ⟨s2, s3, hstop, hnext2⟩ := hends
        have hagain := again s1 s2 hstop
        simp only [Parser.ofParse] at hstop hnext2 hagain
        refine ⟨{ s with second := s2, ended := true },
          { s with second := s3, ended := true, given := true }, ?_, ?_⟩
        · simp [seqParser, Parser.ofParse, parse.Seq.Insts.Fictionet_codecParseParsePartSeqError.end,
            hg, ho, hstop]
        · simp [seqParser, Parser.ofParse,
            parse.Seq.Insts.Fictionet_codecParseParsePartSeqError.next, hg, ho, hagain,
            hnext2]

/-- While the first part reads, with the second part at `b0`, `Seq` does
what `Verdict.seq` says. -/
theorem seq_meets_first {a0 : A} {b0 : B} (hA : (Parser.ofParse PA BA).LawfulFrom a0)
    (hB : (Parser.ofParse PB BB).LawfulFrom b0)
    (again : (Parser.ofParse PB BB).EndsAgain) (DB : Bytes → Verdict OB EB)
    (hb : ∀ l, (Parser.ofParse PB BB).MeetsAt b0 l (DB l)) :
    ∀ (va : Verdict OA EA) (s : parse.Seq A B) (l : Bytes),
      (Parser.ofParse PA BA).Reach a0 s.first → s.given = false →
      s.ended = false → s.on_second = false → s.second = b0 → va.NoEndValue →
      (Parser.ofParse PA BA).MeetsAt s.first l va →
      (seqParser PA BA PB BB).MeetsAt s l (va.seq DB l) := by
  intro va
  induction va with
  | last v n =>
    intro s l hr hg he ho hs _ h
    obtain ⟨hn, s1, s2, hfeed, hfull, hnext⟩ := h
    have hr1 := Parser.reach_of_feed _ hr hfeed
    simp only [Parser.ofParse] at hnext
    simp only [Verdict.seq, Parser.MeetsAt]
    refine ⟨hn, { s with first := s1 }, { s with first := s2, on_second := true }, ?_, ?_, ?_, ?_⟩
    · rw [seq_feed_first PA BA PB BB hA l s hr hg he ho, hfeed]
    · rw [seq_full_first PA BA PB BB hA { s with first := s1 } hr1 hg he ho]; exact hfull
    · simp [seqParser, Parser.ofParse, parse.Seq.Insts.Fictionet_codecParseParsePartSeqError.next,
        hg, ho, hnext, parse.Fed.is_last, parse.Fed.found]
    · have hb0 : (Parser.ofParse PB BB).Reach b0
          ({ s with first := s2, on_second := true } : parse.Seq A B).second := by
        show (Parser.ofParse PB BB).Reach b0 s.second
        rw [hs]; exact .start
      apply seq_meets_second PA BA PB BB hB again (DB (l.drop n))
        { s with first := s2, on_second := true } (l.drop n) hb0 hg he rfl
      rw [show ({ s with first := s2, on_second := true } : parse.Seq A B).second = b0 from hs]
      exact hb _
  | more v n rest ih =>
    intro s l hr hg he ho hs hv h
    obtain ⟨hn, s1, s2, hfeed, hfull, hnext, hrest⟩ := h
    have hr1 := Parser.reach_of_feed _ hr hfeed
    have hr2 := hr1.more hnext
    simp only [Parser.ofParse] at hnext
    simp only [Verdict.seq, Parser.MeetsAt]
    refine ⟨hn, { s with first := s1 }, { s with first := s2, on_second := false }, ?_, ?_, ?_,
      ih _ _ hr2 hg he rfl hs hv hrest⟩
    · rw [seq_feed_first PA BA PB BB hA l s hr hg he ho, hfeed]
    · rw [seq_full_first PA BA PB BB hA { s with first := s1 } hr1 hg he ho]; exact hfull
    · simp [seqParser, Parser.ofParse, parse.Seq.Insts.Fictionet_codecParseParsePartSeqError.next,
        hg, ho, hnext, parse.Fed.is_last, parse.Fed.found]
  | refuse e n =>
    intro s l hr hg he ho _ _ h
    obtain ⟨hn, s1, s2, hfeed, hfull, hnext⟩ := h
    have hr1 := Parser.reach_of_feed _ hr hfeed
    simp only [Parser.ofParse] at hnext
    simp only [Verdict.seq, Parser.MeetsAt]
    refine ⟨hn, { s with first := s1 }, { s with first := s2, given := true }, ?_, ?_, ?_⟩
    · rw [seq_feed_first PA BA PB BB hA l s hr hg he ho, hfeed]
    · rw [seq_full_first PA BA PB BB hA { s with first := s1 } hr1 hg he ho]; exact hfull
    · simp [seqParser, Parser.ofParse, parse.Seq.Insts.Fictionet_codecParseParsePartSeqError.next,
        hg, ho, hnext]
  | short e =>
    intro s l hr hg he ho _ hv h
    obtain ⟨s1, hfeed, hfull, hnext, hends⟩ := h
    have hr1 := Parser.reach_of_feed _ hr hfeed
    simp only [Parser.ofParse] at hnext
    simp only [Verdict.seq, Parser.MeetsAt]
    refine ⟨{ s with first := s1 }, ?_, ?_, ?_, ?_⟩
    · rw [seq_feed_first PA BA PB BB hA l s hr hg he ho, hfeed]
    · rw [seq_full_first PA BA PB BB hA { s with first := s1 } hr1 hg he ho]; exact hfull
    · simp [seqParser, Parser.ofParse, parse.Seq.Insts.Fictionet_codecParseParsePartSeqError.next,
        hg, ho, hnext]
    · cases e with
      | value w => exact hv.elim
      | refuse e =>
        obtain ⟨s2, hstop⟩ := hends
        simp only [Parser.ofParse] at hstop
        refine ⟨{ s with first := s2, ended := true }, ?_⟩
        simp [seqParser, Parser.ofParse, parse.Seq.Insts.Fictionet_codecParseParsePartSeqError.end,
          hg, ho, hstop, P.Insts.CoreOpsFunctionFnOnceTupleASeqError.call_once,
          parse.SeqError.First.constructor]
      | refuseAfter e =>
        obtain ⟨s2, s3, hstop, hnext2⟩ := hends
        simp only [Parser.ofParse] at hstop hnext2
        refine ⟨{ s with first := s2, ended := true },
          { s with first := s3, ended := true, given := true }, ?_, ?_⟩
        · simp [seqParser, Parser.ofParse, parse.Seq.Insts.Fictionet_codecParseParsePartSeqError.end,
            hg, ho, hstop]
        · simp [seqParser, Parser.ofParse,
            parse.Seq.Insts.Fictionet_codecParseParsePartSeqError.next, hg, ho, hnext2]
      | nothing =>
        obtain ⟨s2, s3, hstop, hnext2⟩ := hends
        simp only [Parser.ofParse] at hstop hnext2
        refine ⟨{ s with first := s2, ended := true }, { s with first := s3, ended := true }, ?_, ?_⟩
        · simp [seqParser, Parser.ofParse, parse.Seq.Insts.Fictionet_codecParseParsePartSeqError.end,
            hg, ho, hstop]
        · simp [seqParser, Parser.ofParse,
            parse.Seq.Insts.Fictionet_codecParseParsePartSeqError.next, hg, ho, hnext2]

/-- The states `Seq` reaches from `Seq::new(a0, b0)`: nothing has ended,
and either a value or refusal was given, or the first part reads from a
state it reaches with the second part still at `b0`, or the second part
reads from a state it reaches. -/
def SeqReached (a0 : A) (b0 : B) (t : parse.Seq A B) : Prop :=
  t.ended = false ∧ (t.given = true ∨
    (t.given = false ∧ t.on_second = false ∧ (Parser.ofParse PA BA).Reach a0 t.first ∧
      t.second = b0) ∨
    (t.given = false ∧ t.on_second = true ∧ (Parser.ofParse PB BB).Reach b0 t.second))

/-- On the states it reaches, `Seq`'s `full` is total and its `byte` is
total and stays among them. -/
theorem seq_reached_byte {a0 : A} {b0 : B} (hA : (Parser.ofParse PA BA).LawfulFrom a0)
    (hB : (Parser.ofParse PB BB).LawfulFrom b0) (t : parse.Seq A B)
    (ht : SeqReached PA BA PB BB a0 b0 t) :
    (∃ v, (seqParser PA BA PB BB).bytes.full t = ok v) ∧
      ∀ b, ∃ t', (seqParser PA BA PB BB).bytes.byte t b = ok t' ∧
        SeqReached PA BA PB BB a0 b0 t' := by
  obtain ⟨he, hg | ⟨hg, ho, hr, hs⟩ | ⟨hg, ho, hr⟩⟩ := ht
  · have hf : (seqParser PA BA PB BB).bytes.full t = ok true := by
      simp [seqParser, Parser.ofParse, parse.Seq.Insts.Fictionet_codecParseBytewise.full, hg]
    refine ⟨⟨true, hf⟩, fun b => ⟨t, ?_, he, Or.inl hg⟩⟩
    show parse.Seq.Insts.Fictionet_codecParseBytewise.byte PA BA PB BB t b = ok t
    simp [parse.Seq.Insts.Fictionet_codecParseBytewise.byte,
      parse.Seq.Insts.Fictionet_codecParseBytewise.full, hg]
  · have h1 := hA.full_eq _ hr
    simp only [Parser.ofParse] at h1
    have hf : (seqParser PA BA PB BB).bytes.full t =
        ok (Parser.full (Parser.ofParse PA BA) t.first) := by
      simp [seqParser, Parser.ofParse, parse.Seq.Insts.Fictionet_codecParseBytewise.full, hg, he,
        ho, h1]
    refine ⟨⟨_, hf⟩, fun b => ?_⟩
    cases hfa : (Parser.ofParse PA BA).full t.first
    · refine ⟨{ t with first := (Parser.ofParse PA BA).byte t.first b }, ?_,
        he, Or.inr (Or.inl ⟨hg, ho, hr.byte b, hs⟩)⟩
      have h2 := hA.byte_eq _ hr b
      simp only [Parser.ofParse] at h2 hfa
      show parse.Seq.Insts.Fictionet_codecParseBytewise.byte PA BA PB BB t b = ok _
      simp [parse.Seq.Insts.Fictionet_codecParseBytewise.byte,
        parse.Seq.Insts.Fictionet_codecParseBytewise.full, hg, he, ho, h1, h2, hfa, Parser.ofParse]
    · refine ⟨t, ?_, he, Or.inr (Or.inl ⟨hg, ho, hr, hs⟩)⟩
      simp only [Parser.ofParse] at hfa
      show parse.Seq.Insts.Fictionet_codecParseBytewise.byte PA BA PB BB t b = ok t
      simp [parse.Seq.Insts.Fictionet_codecParseBytewise.byte,
        parse.Seq.Insts.Fictionet_codecParseBytewise.full, hg, he, ho, h1, hfa]
  · have h1 := hB.full_eq _ hr
    simp only [Parser.ofParse] at h1
    have hf : (seqParser PA BA PB BB).bytes.full t =
        ok (Parser.full (Parser.ofParse PB BB) t.second) := by
      simp [seqParser, Parser.ofParse, parse.Seq.Insts.Fictionet_codecParseBytewise.full, hg, he,
        ho, h1]
    refine ⟨⟨_, hf⟩, fun b => ?_⟩
    cases hfb : (Parser.ofParse PB BB).full t.second
    · refine ⟨{ t with second := (Parser.ofParse PB BB).byte t.second b }, ?_,
        he, Or.inr (Or.inr ⟨hg, ho, hr.byte b⟩)⟩
      have h2 := hB.byte_eq _ hr b
      simp only [Parser.ofParse] at h2 hfb
      show parse.Seq.Insts.Fictionet_codecParseBytewise.byte PA BA PB BB t b = ok _
      simp [parse.Seq.Insts.Fictionet_codecParseBytewise.byte,
        parse.Seq.Insts.Fictionet_codecParseBytewise.full, hg, he, ho, h1, h2, hfb, Parser.ofParse]
    · refine ⟨t, ?_, he, Or.inr (Or.inr ⟨hg, ho, hr⟩)⟩
      simp only [Parser.ofParse] at hfb
      show parse.Seq.Insts.Fictionet_codecParseBytewise.byte PA BA PB BB t b = ok t
      simp [parse.Seq.Insts.Fictionet_codecParseBytewise.byte,
        parse.Seq.Insts.Fictionet_codecParseBytewise.full, hg, he, ho, h1, hfb]

/-- A part `Seq` gives with more to follow leaves it among the states it
reaches. -/
theorem seq_reached_more {a0 : A} {b0 : B} (t t' : parse.Seq A B) (v : parse.Part OA OB)
    (ht : SeqReached PA BA PB BB a0 b0 t)
    (hn : (seqParser PA BA PB BB).next t = ok (some (.Ok (.More v)), t')) :
    SeqReached PA BA PB BB a0 b0 t' := by
  obtain ⟨he, hg | ⟨hg, ho, hr, hs⟩ | ⟨hg, ho, hr⟩⟩ := ht
  · simp [seqParser, Parser.ofParse, parse.Seq.Insts.Fictionet_codecParseParsePartSeqError.next,
      hg] at hn
  · simp only [seqParser, Parser.ofParse,
      parse.Seq.Insts.Fictionet_codecParseParsePartSeqError.next, hg, ho,
      Bool.false_eq_true, ↓reduceIte] at hn
    cases hA : PA.next t.first with
    | vis i k => simp [hA, vis_not_ok] at hn
    | div => simp [hA] at hn
    | ret p =>
      obtain ⟨o, t1⟩ := p
      rw [hA] at hn
      cases o with
      | none => simp at hn
      | some r =>
        cases r with
        | Err e => simp at hn
        | Ok fed =>
          cases fed with
          | More w =>
            simp [parse.Fed.is_last, parse.Fed.found] at hn
            obtain ⟨_, rfl⟩ := hn
            exact ⟨he, Or.inr (Or.inl ⟨rfl, rfl, hr.more hA, hs⟩)⟩
          | Last w =>
            simp [parse.Fed.is_last, parse.Fed.found] at hn
            obtain ⟨_, rfl⟩ := hn
            refine ⟨he, Or.inr (Or.inr ⟨rfl, rfl, ?_⟩)⟩
            show (Parser.ofParse PB BB).Reach b0 t.second
            rw [hs]; exact .start
  · simp only [seqParser, Parser.ofParse,
      parse.Seq.Insts.Fictionet_codecParseParsePartSeqError.next, hg, ho, he,
      Bool.false_eq_true, ↓reduceIte] at hn
    cases hB : PB.next t.second with
    | vis i k => simp [hB, vis_not_ok] at hn
    | div => simp [hB] at hn
    | ret p =>
      obtain ⟨o, t1⟩ := p
      rw [hB] at hn
      cases o with
      | none => simp at hn
      | some r =>
        cases r with
        | Err e => simp at hn
        | Ok fed =>
          cases fed with
          | More w =>
            simp [parse.Fed.is_last, parse.Fed.map,
              P.Insts.CoreOpsFunctionFnOnceTupleYPart.call_once,
              parse.Part.Second.constructor] at hn
            obtain ⟨_, rfl⟩ := hn
            exact ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl, hr.more hB⟩)⟩
          | Last w =>
            simp [parse.Fed.is_last, parse.Fed.map,
              P.Insts.CoreOpsFunctionFnOnceTupleYPart.call_once,
              parse.Part.Second.constructor] at hn

/-- `Seq` keeps the laws on every state it reaches from `Seq::new(a0, b0)`
when each part keeps them on the states it reaches from its start. -/
theorem seq_lawful_from {a0 : A} {b0 : B} (hA : (Parser.ofParse PA BA).LawfulFrom a0)
    (hB : (Parser.ofParse PB BB).LawfulFrom b0) :
    (seqParser PA BA PB BB).LawfulFrom
      { first := a0, second := b0, on_second := false, given := false, ended := false } := by
  apply Parser.lawfulFrom_of_inv _ (SeqReached PA BA PB BB a0 b0)
    ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl, .start, rfl⟩)⟩
  · intro t b ht
    obtain ⟨t', hb, ht'⟩ := (seq_reached_byte PA BA PB BB hA hB t ht).2 b
    change SeqReached PA BA PB BB a0 b0 (byteMeaning (seqParser PA BA PB BB).bytes t b)
    rw [byteMeaning_of_eq _ _ _ _ hb]
    exact ht'
  · intro t t' v ht hn
    exact seq_reached_more PA BA PB BB t t' v ht hn
  · intro t ht
    obtain ⟨v, hv⟩ := (seq_reached_byte PA BA PB BB hA hB t ht).1
    change _ = ok (fullMeaning (seqParser PA BA PB BB).bytes t)
    rw [fullMeaning_of_eq _ _ _ hv]
    exact hv
  · intro t ht b
    obtain ⟨t', hb, _⟩ := (seq_reached_byte PA BA PB BB hA hB t ht).2 b
    change _ = ok (byteMeaning (seqParser PA BA PB BB).bytes t b)
    rw [byteMeaning_of_eq _ _ _ _ hb]
    exact hb
  · intro t _ _ r
    exact default_run_eq_byte _ _ t r

/-- `Seq<A, B>`, from `Seq::new(a0, b0)` with `A` reading `DA` from `a0` and
`B` reading `DB` from `b0`, reads `seqReads DA DB`: `A`'s values as
`Part::First` (never last), then `B`'s verdict on the bytes after `A`'s last
value, as `Part::Second`. `A` must never complete a value when the input
ends, and `B` must keep `EndsAgain`. -/
theorem seq_reads (a0 : A) (b0 : B) (DA : Bytes → Verdict OA EA) (DB : Bytes → Verdict OB EB)
    (ha : (Parser.ofParse PA BA).ReadsFrom a0 DA) (hb : (Parser.ofParse PB BB).ReadsFrom b0 DB)
    (hva : ∀ l, (DA l).NoEndValue) (again : (Parser.ofParse PB BB).EndsAgain)
    (s : parse.Seq A B) (hs : parse.Seq.new a0 b0 = ok s) :
    (seqParser PA BA PB BB).ReadsFrom s (seqReads DA DB) := by
  simp only [parse.Seq.new, ok.injEq] at hs
  subst hs
  refine ⟨seq_lawful_from PA BA PB BB ha.lawful hb.lawful, fun l => ?_⟩
  exact seq_meets_first PA BA PB BB ha.lawful hb.lawful again DB hb.meets (DA l) _ l .start rfl
    rfl rfl rfl (hva l) (ha.meets l)

/-- `Seq` keeps `EndsAgain` when both parts do. -/
theorem seq_ends_again (againA : (Parser.ofParse PA BA).EndsAgain)
    (againB : (Parser.ofParse PB BB).EndsAgain) : (seqParser PA BA PB BB).EndsAgain := by
  intro s s2 h
  simp only [seqParser, Parser.ofParse, parse.Seq.Insts.Fictionet_codecParseParsePartSeqError.end]
    at h ⊢
  by_cases hg : s.given = true
  · simp only [hg, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    simp [hg]
  · simp only [hg, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases ho : s.on_second
    · simp only [ho, Bool.false_eq_true, ↓reduceIte] at h
      cases hr : PA.«end» s.first with
      | vis i k => simp [hr, vis_not_ok] at h
      | div => simp [hr] at h
      | ret p =>
        obtain ⟨r, t⟩ := p
        cases r with
        | Err e => simp [hr, P.Insts.CoreOpsFunctionFnOnceTupleASeqError.call_once,
            parse.SeqError.First.constructor] at h
        | Ok u =>
          simp [hr, core.result.Result.map_err] at h
          subst h
          have := againA s.first t (by simpa [Parser.ofParse] using hr)
          simp only [Parser.ofParse] at this
          simp [this]
    · simp only [ho, ↓reduceIte] at h
      cases hr : PB.«end» s.second with
      | vis i k => simp [hr, vis_not_ok] at h
      | div => simp [hr] at h
      | ret p =>
        obtain ⟨r, t⟩ := p
        cases r with
        | Err e => simp [hr, P.Insts.CoreOpsFunctionFnOnceTupleBSeqError.call_once,
            parse.SeqError.Second.constructor] at h
        | Ok u =>
          simp [hr, core.result.Result.map_err] at h
          subst h
          have := againB s.second t (by simpa [Parser.ofParse] using hr)
          simp only [Parser.ofParse] at this
          simp [this]

/-- `Seq`'s `reset` gives `Seq::new` of its parts' start states, when each
part's `reset` gives its start state. -/
theorem seq_reset (a0 : A) (b0 : B) (hra : ∀ a, PA.reset a = ok a0) (hrb : ∀ b, PB.reset b = ok b0)
    (s : parse.Seq A B) :
    (parse.Seq.Insts.Fictionet_codecParseParsePartSeqError PA BA PB BB).reset s =
      parse.Seq.new a0 b0 := by
  simp [parse.Seq.Insts.Fictionet_codecParseParsePartSeqError.reset, hra, hrb, parse.Seq.new]

end Parser

/-- Two `ReadArray`s in a row: the parts' theorems plug into `seq_reads`. -/
example (N M : Usize) (a0 : parse.ReadArray N) (b0 : parse.ReadArray M)
    (ha : parse.ReadArray.new N = ok a0) (hb : parse.ReadArray.new M = ok b0)
    (s : parse.Seq (parse.ReadArray N) (parse.ReadArray M)) (hs : parse.Seq.new a0 b0 = ok s) :
    (seqParser (parse.ReadArray.Insts.Fictionet_codecParseParseArrayU8NCut N)
      (parse.ReadArray.Insts.Fictionet_codecParseBytewise N)
      (parse.ReadArray.Insts.Fictionet_codecParseParseArrayU8NCut M)
      (parse.ReadArray.Insts.Fictionet_codecParseBytewise M)).ReadsFrom s
      (seqReads (arrayReads N) (arrayReads M)) :=
  seq_reads _ _ _ _ a0 b0 _ _ (array_of_parse N ▸ (array_reads N a0 ha))
    (array_of_parse M ▸ (array_reads M b0 hb))
    (array_no_end_value N) (array_of_parse M ▸ array_ends_again M) s hs

/-- A line, then a big-endian `u16`. -/
example (D : U8) (a0 : parse.Until D) (ha : parse.Until.new D = ok a0)
    (b0 : parse.Uint parse.Be U16 2#usize)
    (hb : parse.Uint.new parse.Be U16 2#usize = ok b0)
    (s : parse.Seq (parse.Until D) (parse.Uint parse.Be U16 2#usize))
    (hs : parse.Seq.new a0 b0 = ok s) :
    (seqParser (parse.Until.Insts.Fictionet_codecParseParseSpanLineError D)
      (parse.Until.Insts.Fictionet_codecParseBytewise D)
      (parse.Uint.Insts.Fictionet_codecParseParseTUintError 2#usize
        parse.Be.Insts.Fictionet_codecParseEndian
        U16.Insts.Fictionet_codecParseNumber)
      (parse.Uint.Insts.Fictionet_codecParseBytewise 2#usize
        parse.Be.Insts.Fictionet_codecParseEndian U16.Insts.Fictionet_codecParseNumber)).ReadsFrom s
      (seqReads (untilReads D) (uintReads 2#usize beNat 65535 (uintOf .U16))) :=
  seq_reads (parse.Until.Insts.Fictionet_codecParseParseSpanLineError D)
    (parse.Until.Insts.Fictionet_codecParseBytewise D)
    (parse.Uint.Insts.Fictionet_codecParseParseTUintError 2#usize
      parse.Be.Insts.Fictionet_codecParseEndian U16.Insts.Fictionet_codecParseNumber)
    (parse.Uint.Insts.Fictionet_codecParseBytewise 2#usize
      parse.Be.Insts.Fictionet_codecParseEndian U16.Insts.Fictionet_codecParseNumber) a0 b0 _ _
    (until_reads D a0 ha)
    (uint_reads 2#usize _ _ be_push u16_number b0 hb)
    (until_no_end_value D) (uint_ends_again _ _ _) s hs

section UintSecond

/-! `N` bytes, then a number of each width and byte order. -/

local notation "RAP" N:max => parse.ReadArray.Insts.Fictionet_codecParseParseArrayU8NCut N
local notation "RAB" N:max => parse.ReadArray.Insts.Fictionet_codecParseBytewise N
local notation "UP" W:max e:max n:max => parse.Uint.Insts.Fictionet_codecParseParseTUintError W e n
local notation "UB" W:max e:max n:max => parse.Uint.Insts.Fictionet_codecParseBytewise W e n
local notation "BE" => parse.Be.Insts.Fictionet_codecParseEndian
local notation "LE" => parse.Le.Insts.Fictionet_codecParseEndian

variable (N : Usize) (a0 : parse.ReadArray N) (ha : parse.ReadArray.new N = ok a0)

example (b0 : parse.Uint parse.Be U8 1#usize)
    (hb : parse.Uint.new parse.Be U8 1#usize = ok b0)
    (s : parse.Seq (parse.ReadArray N) (parse.Uint parse.Be U8 1#usize))
    (hs : parse.Seq.new a0 b0 = ok s) :
    (seqParser (RAP N) (RAB N) (UP 1#usize BE U8.Insts.Fictionet_codecParseNumber)
      (UB 1#usize BE U8.Insts.Fictionet_codecParseNumber)).ReadsFrom s
      (seqReads (arrayReads N) (uintReads 1#usize beNat 255 (uintOf .U8))) :=
  seq_reads (RAP N) (RAB N) (UP 1#usize BE U8.Insts.Fictionet_codecParseNumber)
    (UB 1#usize BE U8.Insts.Fictionet_codecParseNumber) a0 b0 _ _ (array_reads N a0 ha)
    (uint_reads 1#usize _ _ be_push u8_number b0 hb)
    (array_no_end_value N) (uint_ends_again _ _ _) s hs

example (b0 : parse.Uint parse.Le U16 2#usize)
    (hb : parse.Uint.new parse.Le U16 2#usize = ok b0)
    (s : parse.Seq (parse.ReadArray N) (parse.Uint parse.Le U16 2#usize))
    (hs : parse.Seq.new a0 b0 = ok s) :
    (seqParser (RAP N) (RAB N) (UP 2#usize LE U16.Insts.Fictionet_codecParseNumber)
      (UB 2#usize LE U16.Insts.Fictionet_codecParseNumber)).ReadsFrom s
      (seqReads (arrayReads N) (uintReads 2#usize leNat 65535 (uintOf .U16))) :=
  seq_reads (RAP N) (RAB N) (UP 2#usize LE U16.Insts.Fictionet_codecParseNumber)
    (UB 2#usize LE U16.Insts.Fictionet_codecParseNumber) a0 b0 _ _ (array_reads N a0 ha)
    (uint_reads 2#usize _ _ le_push u16_number b0 hb)
    (array_no_end_value N) (uint_ends_again _ _ _) s hs

example (b0 : parse.Uint parse.Be U32 4#usize)
    (hb : parse.Uint.new parse.Be U32 4#usize = ok b0)
    (s : parse.Seq (parse.ReadArray N) (parse.Uint parse.Be U32 4#usize))
    (hs : parse.Seq.new a0 b0 = ok s) :
    (seqParser (RAP N) (RAB N) (UP 4#usize BE U32.Insts.Fictionet_codecParseNumber)
      (UB 4#usize BE U32.Insts.Fictionet_codecParseNumber)).ReadsFrom s
      (seqReads (arrayReads N) (uintReads 4#usize beNat 4294967295 (uintOf .U32))) :=
  seq_reads (RAP N) (RAB N) (UP 4#usize BE U32.Insts.Fictionet_codecParseNumber)
    (UB 4#usize BE U32.Insts.Fictionet_codecParseNumber) a0 b0 _ _ (array_reads N a0 ha)
    (uint_reads 4#usize _ _ be_push u32_number b0 hb)
    (array_no_end_value N) (uint_ends_again _ _ _) s hs

example (b0 : parse.Uint parse.Le U32 4#usize)
    (hb : parse.Uint.new parse.Le U32 4#usize = ok b0)
    (s : parse.Seq (parse.ReadArray N) (parse.Uint parse.Le U32 4#usize))
    (hs : parse.Seq.new a0 b0 = ok s) :
    (seqParser (RAP N) (RAB N) (UP 4#usize LE U32.Insts.Fictionet_codecParseNumber)
      (UB 4#usize LE U32.Insts.Fictionet_codecParseNumber)).ReadsFrom s
      (seqReads (arrayReads N) (uintReads 4#usize leNat 4294967295 (uintOf .U32))) :=
  seq_reads (RAP N) (RAB N) (UP 4#usize LE U32.Insts.Fictionet_codecParseNumber)
    (UB 4#usize LE U32.Insts.Fictionet_codecParseNumber) a0 b0 _ _ (array_reads N a0 ha)
    (uint_reads 4#usize _ _ le_push u32_number b0 hb)
    (array_no_end_value N) (uint_ends_again _ _ _) s hs

example (b0 : parse.Uint parse.Be U64 8#usize)
    (hb : parse.Uint.new parse.Be U64 8#usize = ok b0)
    (s : parse.Seq (parse.ReadArray N) (parse.Uint parse.Be U64 8#usize))
    (hs : parse.Seq.new a0 b0 = ok s) :
    (seqParser (RAP N) (RAB N) (UP 8#usize BE U64.Insts.Fictionet_codecParseNumber)
      (UB 8#usize BE U64.Insts.Fictionet_codecParseNumber)).ReadsFrom s
      (seqReads (arrayReads N) (uintReads 8#usize beNat 18446744073709551615 (uintOf .U64))) :=
  seq_reads (RAP N) (RAB N) (UP 8#usize BE U64.Insts.Fictionet_codecParseNumber)
    (UB 8#usize BE U64.Insts.Fictionet_codecParseNumber) a0 b0 _ _ (array_reads N a0 ha)
    (uint_reads 8#usize _ _ be_push u64_number b0 hb)
    (array_no_end_value N) (uint_ends_again _ _ _) s hs

example (b0 : parse.Uint parse.Le U64 8#usize)
    (hb : parse.Uint.new parse.Le U64 8#usize = ok b0)
    (s : parse.Seq (parse.ReadArray N) (parse.Uint parse.Le U64 8#usize))
    (hs : parse.Seq.new a0 b0 = ok s) :
    (seqParser (RAP N) (RAB N) (UP 8#usize LE U64.Insts.Fictionet_codecParseNumber)
      (UB 8#usize LE U64.Insts.Fictionet_codecParseNumber)).ReadsFrom s
      (seqReads (arrayReads N) (uintReads 8#usize leNat 18446744073709551615 (uintOf .U64))) :=
  seq_reads (RAP N) (RAB N) (UP 8#usize LE U64.Insts.Fictionet_codecParseNumber)
    (UB 8#usize LE U64.Insts.Fictionet_codecParseNumber) a0 b0 _ _ (array_reads N a0 ha)
    (uint_reads 8#usize _ _ le_push u64_number b0 hb)
    (array_no_end_value N) (uint_ends_again _ _ _) s hs

end UintSecond

#print axioms seq_lawful_from
#print axioms seq_reads
#print axioms seq_ends_again
#print axioms seq_reset

end CodecMeaning
