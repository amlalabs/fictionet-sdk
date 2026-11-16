import CodecMeaning.Array
import Proofs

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

theorem seq_full_first (lawA : Lawful BA (Parser.ofParse PA BA).full (Parser.ofParse PA BA).byte)
    (s : parse.Seq A B) (hg : s.given = false) (he : s.ended = false)
    (ho : s.on_second = false) :
    (seqParser PA BA PB BB).full s = (Parser.ofParse PA BA).full s.first := by
  apply fullMeaning_of_eq
  simp [seqParser, Parser.ofParse, parse.Seq.Insts.Fictionet_codecParseBytewise.full, hg, he,
    ho, lawA.full_eq]

theorem seq_full_second (lawB : Lawful BB (Parser.ofParse PB BB).full (Parser.ofParse PB BB).byte)
    (s : parse.Seq A B) (hg : s.given = false) (he : s.ended = false)
    (ho : s.on_second = true) :
    (seqParser PA BA PB BB).full s = (Parser.ofParse PB BB).full s.second := by
  apply fullMeaning_of_eq
  simp [seqParser, Parser.ofParse, parse.Seq.Insts.Fictionet_codecParseBytewise.full, hg, he,
    ho, lawB.full_eq]

theorem seq_byte_first (lawA : Lawful BA (Parser.ofParse PA BA).full (Parser.ofParse PA BA).byte)
    (s : parse.Seq A B) (b : U8) (hg : s.given = false) (he : s.ended = false)
    (ho : s.on_second = false) (hf : (Parser.ofParse PA BA).full s.first = false) :
    (seqParser PA BA PB BB).byte s b = { s with first := (Parser.ofParse PA BA).byte s.first b } := by
  apply byteMeaning_of_eq
  show parse.Seq.Insts.Fictionet_codecParseBytewise.byte PA BA PB BB s b = ok _
  simp [parse.Seq.Insts.Fictionet_codecParseBytewise.byte,
    parse.Seq.Insts.Fictionet_codecParseBytewise.full, hg, he, ho, lawA.full_eq, lawA.byte_eq,
    hf]

theorem seq_byte_second (lawB : Lawful BB (Parser.ofParse PB BB).full (Parser.ofParse PB BB).byte)
    (s : parse.Seq A B) (b : U8) (hg : s.given = false) (he : s.ended = false)
    (ho : s.on_second = true) (hf : (Parser.ofParse PB BB).full s.second = false) :
    (seqParser PA BA PB BB).byte s b =
      { s with second := (Parser.ofParse PB BB).byte s.second b } := by
  apply byteMeaning_of_eq
  show parse.Seq.Insts.Fictionet_codecParseBytewise.byte PA BA PB BB s b = ok _
  simp [parse.Seq.Insts.Fictionet_codecParseBytewise.byte,
    parse.Seq.Insts.Fictionet_codecParseBytewise.full, hg, he, ho, lawB.full_eq, lawB.byte_eq,
    hf]

/-- While the first part reads, `Seq` takes bytes as the first part does. -/
theorem seq_feed_first (lawA : Lawful BA (Parser.ofParse PA BA).full (Parser.ofParse PA BA).byte)
    (l : Bytes) : ∀ (s : parse.Seq A B), s.given = false → s.ended = false →
      s.on_second = false →
      (seqParser PA BA PB BB).feed s l =
        ({ s with first := ((Parser.ofParse PA BA).feed s.first l).1 },
          ((Parser.ofParse PA BA).feed s.first l).2) := by
  induction l with
  | nil => intro s _ _ _; simp [Parser.feed, feed]
  | cons b l ih =>
    intro s hg he ho
    by_cases hf : (Parser.ofParse PA BA).full s.first = true
    · have hs : (seqParser PA BA PB BB).full s = true := by
        rw [seq_full_first PA BA PB BB lawA s hg he ho, hf]
      simp [Parser.feed, feed, hs, hf]
    · have hf' : (Parser.ofParse PA BA).full s.first = false := by simpa using hf
      have hs : (seqParser PA BA PB BB).full s = false := by
        rw [seq_full_first PA BA PB BB lawA s hg he ho]; exact hf'
      simp only [Parser.feed, feed, hs, hf', Bool.false_eq_true, ↓reduceIte]
      rw [seq_byte_first PA BA PB BB lawA s b hg he ho hf']
      exact ih _ hg he ho

/-- While the second part reads, `Seq` takes bytes as the second part does. -/
theorem seq_feed_second (lawB : Lawful BB (Parser.ofParse PB BB).full (Parser.ofParse PB BB).byte)
    (l : Bytes) : ∀ (s : parse.Seq A B), s.given = false → s.ended = false →
      s.on_second = true →
      (seqParser PA BA PB BB).feed s l =
        ({ s with second := ((Parser.ofParse PB BB).feed s.second l).1 },
          ((Parser.ofParse PB BB).feed s.second l).2) := by
  induction l with
  | nil => intro s _ _ _; simp [Parser.feed, feed]
  | cons b l ih =>
    intro s hg he ho
    by_cases hf : (Parser.ofParse PB BB).full s.second = true
    · have hs : (seqParser PA BA PB BB).full s = true := by
        rw [seq_full_second PA BA PB BB lawB s hg he ho, hf]
      simp [Parser.feed, feed, hs, hf]
    · have hf' : (Parser.ofParse PB BB).full s.second = false := by simpa using hf
      have hs : (seqParser PA BA PB BB).full s = false := by
        rw [seq_full_second PA BA PB BB lawB s hg he ho]; exact hf'
      simp only [Parser.feed, feed, hs, hf', Bool.false_eq_true, ↓reduceIte]
      rw [seq_byte_second PA BA PB BB lawB s b hg he ho hf']
      exact ih _ hg he ho

/-- While the second part reads, `Seq` does what the second part's verdict
says, with its values as `Part::Second`. -/
theorem seq_meets_second
    (lawB : Lawful BB (Parser.ofParse PB BB).full (Parser.ofParse PB BB).byte)
    (again : (Parser.ofParse PB BB).EndsAgain) :
    ∀ (vb : Verdict OB EB) (s : parse.Seq A B) (l : Bytes), s.given = false →
      s.ended = false → s.on_second = true → (Parser.ofParse PB BB).MeetsAt s.second l vb →
      (seqParser PA BA PB BB).MeetsAt s l (vb.second (α := OA) (ε := EA)) := by
  intro vb
  induction vb with
  | last w n =>
    intro s l hg he ho h
    obtain ⟨hn, s1, s2, hfeed, hfull, hnext⟩ := h
    simp only [Parser.ofParse] at hnext
    simp only [Verdict.second, Parser.MeetsAt]
    refine ⟨hn, { s with second := s1 }, { s with second := s2, given := true }, ?_, ?_, ?_⟩
    · rw [seq_feed_second PA BA PB BB lawB l s hg he ho, hfeed]
    · rw [seq_full_second PA BA PB BB lawB { s with second := s1 } hg he ho]; exact hfull
    · simp [seqParser, Parser.ofParse, parse.Seq.Insts.Fictionet_coreSourceResultFedPartSeqError.next,
        hg, he, ho, hnext, parse.Fed.is_last, parse.Fed.map,
        P.Insts.CoreOpsFunctionFnOnceTupleYPart.call_once, parse.Part.Second.constructor]
  | more w n rest ih =>
    intro s l hg he ho h
    obtain ⟨hn, s1, s2, hfeed, hfull, hnext, hrest⟩ := h
    simp only [Parser.ofParse] at hnext
    simp only [Verdict.second, Parser.MeetsAt]
    refine ⟨hn, { s with second := s1 }, { s with second := s2, given := false }, ?_, ?_, ?_,
      ih _ _ rfl he ho hrest⟩
    · rw [seq_feed_second PA BA PB BB lawB l s hg he ho, hfeed]
    · rw [seq_full_second PA BA PB BB lawB { s with second := s1 } hg he ho]; exact hfull
    · simp [seqParser, Parser.ofParse, parse.Seq.Insts.Fictionet_coreSourceResultFedPartSeqError.next,
        hg, he, ho, hnext, parse.Fed.is_last, parse.Fed.map,
        P.Insts.CoreOpsFunctionFnOnceTupleYPart.call_once, parse.Part.Second.constructor]
  | refuse e n =>
    intro s l hg he ho h
    obtain ⟨hn, s1, s2, hfeed, hfull, hnext⟩ := h
    simp only [Parser.ofParse] at hnext
    simp only [Verdict.second, Parser.MeetsAt]
    refine ⟨hn, { s with second := s1 }, { s with second := s2, given := true }, ?_, ?_, ?_⟩
    · rw [seq_feed_second PA BA PB BB lawB l s hg he ho, hfeed]
    · rw [seq_full_second PA BA PB BB lawB { s with second := s1 } hg he ho]; exact hfull
    · simp [seqParser, Parser.ofParse, parse.Seq.Insts.Fictionet_coreSourceResultFedPartSeqError.next,
        hg, he, ho, hnext]
  | short e =>
    intro s l hg he ho h
    obtain ⟨s1, hfeed, hfull, hnext, hends⟩ := h
    simp only [Parser.ofParse] at hnext
    simp only [Verdict.second, Parser.MeetsAt]
    refine ⟨{ s with second := s1 }, ?_, ?_, ?_, ?_⟩
    · rw [seq_feed_second PA BA PB BB lawB l s hg he ho, hfeed]
    · rw [seq_full_second PA BA PB BB lawB { s with second := s1 } hg he ho]; exact hfull
    · simp [seqParser, Parser.ofParse, parse.Seq.Insts.Fictionet_coreSourceResultFedPartSeqError.next,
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
            parse.Seq.Insts.Fictionet_coreSourceResultFedPartSeqError.next, hg, ho, hagain,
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
            parse.Seq.Insts.Fictionet_coreSourceResultFedPartSeqError.next, hg, ho, hagain,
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
            parse.Seq.Insts.Fictionet_coreSourceResultFedPartSeqError.next, hg, ho, hagain,
            hnext2]

/-- While the first part reads, with the second part at `b0`, `Seq` does
what `Verdict.seq` says. -/
theorem seq_meets_first
    (lawA : Lawful BA (Parser.ofParse PA BA).full (Parser.ofParse PA BA).byte)
    (lawB : Lawful BB (Parser.ofParse PB BB).full (Parser.ofParse PB BB).byte)
    (again : (Parser.ofParse PB BB).EndsAgain) (b0 : B) (DB : Bytes → Verdict OB EB)
    (hb : ∀ l, (Parser.ofParse PB BB).MeetsAt b0 l (DB l)) :
    ∀ (va : Verdict OA EA) (s : parse.Seq A B) (l : Bytes), s.given = false →
      s.ended = false → s.on_second = false → s.second = b0 → va.NoEndValue →
      (Parser.ofParse PA BA).MeetsAt s.first l va →
      (seqParser PA BA PB BB).MeetsAt s l (va.seq DB l) := by
  intro va
  induction va with
  | last v n =>
    intro s l hg he ho hs _ h
    obtain ⟨hn, s1, s2, hfeed, hfull, hnext⟩ := h
    simp only [Parser.ofParse] at hnext
    simp only [Verdict.seq, Parser.MeetsAt]
    refine ⟨hn, { s with first := s1 }, { s with first := s2, on_second := true }, ?_, ?_, ?_, ?_⟩
    · rw [seq_feed_first PA BA PB BB lawA l s hg he ho, hfeed]
    · rw [seq_full_first PA BA PB BB lawA { s with first := s1 } hg he ho]; exact hfull
    · simp [seqParser, Parser.ofParse, parse.Seq.Insts.Fictionet_coreSourceResultFedPartSeqError.next,
        hg, ho, hnext, parse.Fed.is_last, parse.Fed.found]
    · apply seq_meets_second PA BA PB BB lawB again (DB (l.drop n))
        { s with first := s2, on_second := true } (l.drop n) hg he rfl
      rw [show ({ s with first := s2, on_second := true } : parse.Seq A B).second = b0 from hs]
      exact hb _
  | more v n rest ih =>
    intro s l hg he ho hs hv h
    obtain ⟨hn, s1, s2, hfeed, hfull, hnext, hrest⟩ := h
    simp only [Parser.ofParse] at hnext
    simp only [Verdict.seq, Parser.MeetsAt]
    refine ⟨hn, { s with first := s1 }, { s with first := s2, on_second := false }, ?_, ?_, ?_,
      ih _ _ hg he rfl hs hv hrest⟩
    · rw [seq_feed_first PA BA PB BB lawA l s hg he ho, hfeed]
    · rw [seq_full_first PA BA PB BB lawA { s with first := s1 } hg he ho]; exact hfull
    · simp [seqParser, Parser.ofParse, parse.Seq.Insts.Fictionet_coreSourceResultFedPartSeqError.next,
        hg, ho, hnext, parse.Fed.is_last, parse.Fed.found]
  | refuse e n =>
    intro s l hg he ho _ _ h
    obtain ⟨hn, s1, s2, hfeed, hfull, hnext⟩ := h
    simp only [Parser.ofParse] at hnext
    simp only [Verdict.seq, Parser.MeetsAt]
    refine ⟨hn, { s with first := s1 }, { s with first := s2, given := true }, ?_, ?_, ?_⟩
    · rw [seq_feed_first PA BA PB BB lawA l s hg he ho, hfeed]
    · rw [seq_full_first PA BA PB BB lawA { s with first := s1 } hg he ho]; exact hfull
    · simp [seqParser, Parser.ofParse, parse.Seq.Insts.Fictionet_coreSourceResultFedPartSeqError.next,
        hg, ho, hnext]
  | short e =>
    intro s l hg he ho _ hv h
    obtain ⟨s1, hfeed, hfull, hnext, hends⟩ := h
    simp only [Parser.ofParse] at hnext
    simp only [Verdict.seq, Parser.MeetsAt]
    refine ⟨{ s with first := s1 }, ?_, ?_, ?_, ?_⟩
    · rw [seq_feed_first PA BA PB BB lawA l s hg he ho, hfeed]
    · rw [seq_full_first PA BA PB BB lawA { s with first := s1 } hg he ho]; exact hfull
    · simp [seqParser, Parser.ofParse, parse.Seq.Insts.Fictionet_coreSourceResultFedPartSeqError.next,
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
            parse.Seq.Insts.Fictionet_coreSourceResultFedPartSeqError.next, hg, ho, hnext2]
      | nothing =>
        obtain ⟨s2, s3, hstop, hnext2⟩ := hends
        simp only [Parser.ofParse] at hstop hnext2
        refine ⟨{ s with first := s2, ended := true }, { s with first := s3, ended := true }, ?_, ?_⟩
        · simp [seqParser, Parser.ofParse, parse.Seq.Insts.Fictionet_codecParseParsePartSeqError.end,
            hg, ho, hstop]
        · simp [seqParser, Parser.ofParse,
            parse.Seq.Insts.Fictionet_coreSourceResultFedPartSeqError.next, hg, ho, hnext2]

/-- `Seq<A, B>`, from `Seq::new(a0, b0)` with `A` reading `DA` from `a0` and
`B` reading `DB` from `b0`, reads `seqReads DA DB`: `A`'s values as
`Part::First` (never last), then `B`'s verdict on the bytes after `A`'s last
value, as `Part::Second`. `A` must never complete a value when the input
ends, and `B` must keep `EndsAgain`. -/
theorem seq_reads (a0 : A) (b0 : B) (DA : Bytes → Verdict OA EA) (DB : Bytes → Verdict OB EB)
    (ha : (Parser.ofParse PA BA).Reads a0 DA) (hb : (Parser.ofParse PB BB).Reads b0 DB)
    (hva : ∀ l, (DA l).NoEndValue) (again : (Parser.ofParse PB BB).EndsAgain)
    (s : parse.Seq A B) (hs : parse.Seq.new a0 b0 = ok s) :
    (seqParser PA BA PB BB).Reads s (seqReads DA DB) := by
  simp only [parse.Seq.new, ok.injEq] at hs
  subst hs
  refine ⟨seq_lawful PA BA PB BB _ _ _ _ ha.lawful hb.lawful, fun l => ?_⟩
  exact seq_meets_first PA BA PB BB ha.lawful hb.lawful again b0 DB hb.meets (DA l) _ l rfl rfl
    rfl rfl (hva l) (ha.meets l)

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
      (parse.ReadArray.Insts.Fictionet_codecParseBytewise M)).Reads s
      (seqReads (arrayReads N) (arrayReads M)) :=
  seq_reads _ _ _ _ a0 b0 _ _ (array_of_parse N ▸ array_reads N a0 ha)
    (array_of_parse M ▸ array_reads M b0 hb)
    (array_no_end_value N) (array_of_parse M ▸ array_ends_again M) s hs

#print axioms seq_reads
#print axioms seq_ends_again
#print axioms seq_reset

end CodecMeaning
