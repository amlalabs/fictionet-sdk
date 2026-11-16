import CodecMeaning.Array
import Proofs

/-! # `Repeat`: a fixed count of values

`Repeat<P>` reads `count` values of `P`, one after another, each from `P`'s
start (its `reset`). Each of `P`'s parts is given as
`Fed::More(Item::Nth(i, v))`, `i` counting values from 0; after the last
value comes `Fed::Last(Item::End)`. A refusal of `P` is
`RepeatError::Item`. Ending the input before the first value is done gives
what `P`'s ending gives; after it, `P`'s refusal when `P`'s `end` refuses,
and `RepeatError::Cut` otherwise.

One condition on the part, stated in `repeat_reads`: `P`'s verdicts never
complete a value when the input ends (`Verdict.NoEndValue`). `Repeat` would
then give the value and go on reading the next one, which an `Ending`
cannot say. -/

open Aeneas Aeneas.Std Result
open fictionet_codec CodecInputProofs Library Wire

namespace CodecMeaning

/-- The index `i` as a `usize`. -/
def nth (i : Nat) : Usize := ⟨BitVec.ofNat _ i⟩

theorem nth_val_eq (d : Usize) : nth d.val = d := by
  cases d with
  | mk bv => simp [nth, UScalar.val]

section Verdicts

variable {α ε : Type}

/-- What ending the input gives `Repeat` while it reads a value: before any
value is done (`first`), the part's ending; after one, the part's refusal
when the part's `end` refuses, and `RepeatError::Cut` otherwise. An ending
that completes the first value is not covered (`repeat_reads` rules it
out); it is given `nothing` here only to make the function total. -/
def Ending.item (first : Bool) : Ending α ε → Ending (parse.Item α) (parse.RepeatError ε)
  | .refuse e => .refuse (.Item e)
  | .refuseAfter e => if first then .refuseAfter (.Item e) else .refuse .Cut
  | .nothing => if first then .nothing else .refuse .Cut
  | .value _ => if first then .nothing else .refuse .Cut

/-- `Repeat`'s verdict while it reads value `i`, given the part's verdict
on the input and `Repeat`'s verdict `after` on the bytes after the value:
each of the part's parts as `Item::Nth(i, v)`, never last. -/
def Verdict.item (i : Nat) (after : Bytes → Verdict (parse.Item α) (parse.RepeatError ε)) :
    Verdict α ε → Bytes → Verdict (parse.Item α) (parse.RepeatError ε)
  | .last v n, l => .more (.Nth (nth i) v) n (after (l.drop n))
  | .more v n rest, l => .more (.Nth (nth i) v) n (Verdict.item i after rest (l.drop n))
  | .refuse e n, _ => .refuse (.Item e) n
  | .short e, _ => .short (e.item (i == 0))

/-- `Repeat`'s verdict with `k` values left to read, the next being value
`i`, from the part's verdict function `D`. -/
def repeatFrom (D : Bytes → Verdict α ε) :
    Nat → Nat → Bytes → Verdict (parse.Item α) (parse.RepeatError ε)
  | 0, _, _ => .last .End 0
  | k + 1, i, l => (D l).item i (repeatFrom D k (i + 1)) l

/-- What `Repeat<P>` with count `count` reads, from what `P` reads: `count`
values of `P`, then `Item::End`. -/
def repeatReads (D : Bytes → Verdict α ε) (count : Usize) (l : Bytes) :
    Verdict (parse.Item α) (parse.RepeatError ε) :=
  repeatFrom D count.val 0 l

end Verdicts

section Parser

variable {P O E : Type} (PP : parse.Parse P O E) (BP : parse.Bytewise P)

/-- The translated `Repeat<P>`. -/
def repeatParser : Parser (parse.Repeat P) (parse.Item O) (parse.RepeatError E) :=
  Parser.ofParse (parse.Repeat.Insts.Fictionet_codecParseParseItemRepeatError PP BP)
    (parse.Repeat.Insts.Fictionet_codecParseBytewise PP BP)

theorem repeat_full_open (lawP : Lawful BP (Parser.ofParse PP BP).full (Parser.ofParse PP BP).byte)
    (r : parse.Repeat P) (hg : r.given = false) (hd : r.done.val < r.count.val) :
    (repeatParser PP BP).full r = (Parser.ofParse PP BP).full r.part := by
  have hn : ¬ (r.done ≥ r.count) := by scalar_tac
  apply fullMeaning_of_eq
  simp [repeatParser, Parser.ofParse, parse.Repeat.Insts.Fictionet_codecParseBytewise.full, hg,
    hn, lawP.full_eq]

theorem repeat_full_done (r : parse.Repeat P) (hd : r.count.val ≤ r.done.val) :
    (repeatParser PP BP).full r = true := by
  have hn : r.done ≥ r.count := by scalar_tac
  apply fullMeaning_of_eq
  simp [repeatParser, Parser.ofParse, parse.Repeat.Insts.Fictionet_codecParseBytewise.full, hn]

theorem repeat_byte_open (lawP : Lawful BP (Parser.ofParse PP BP).full (Parser.ofParse PP BP).byte)
    (r : parse.Repeat P) (b : U8) (hg : r.given = false) (hd : r.done.val < r.count.val)
    (hf : (Parser.ofParse PP BP).full r.part = false) :
    (repeatParser PP BP).byte r b = { r with part := (Parser.ofParse PP BP).byte r.part b } := by
  have hn : ¬ (r.done ≥ r.count) := by scalar_tac
  apply byteMeaning_of_eq
  show parse.Repeat.Insts.Fictionet_codecParseBytewise.byte PP BP r b = ok _
  simp [parse.Repeat.Insts.Fictionet_codecParseBytewise.byte,
    parse.Repeat.Insts.Fictionet_codecParseBytewise.full, hg, hn, lawP.full_eq, lawP.byte_eq, hf]

/-- While a value is being read, `Repeat` takes bytes as its part does. -/
theorem repeat_feed_open
    (lawP : Lawful BP (Parser.ofParse PP BP).full (Parser.ofParse PP BP).byte) (l : Bytes) :
    ∀ (r : parse.Repeat P), r.given = false → r.done.val < r.count.val →
      (repeatParser PP BP).feed r l =
        ({ r with part := ((Parser.ofParse PP BP).feed r.part l).1 },
          ((Parser.ofParse PP BP).feed r.part l).2) := by
  induction l with
  | nil => intro r _ _; simp [Parser.feed, feed]
  | cons b l ih =>
    intro r hg hd
    by_cases hf : (Parser.ofParse PP BP).full r.part = true
    · have hs : (repeatParser PP BP).full r = true := by
        rw [repeat_full_open PP BP lawP r hg hd, hf]
      simp [Parser.feed, feed, hs, hf]
    · have hf' : (Parser.ofParse PP BP).full r.part = false := by simpa using hf
      have hs : (repeatParser PP BP).full r = false := by
        rw [repeat_full_open PP BP lawP r hg hd]; exact hf'
      simp only [Parser.feed, feed, hs, hf', Bool.false_eq_true, ↓reduceIte]
      rw [repeat_byte_open PP BP lawP r b hg hd hf']
      exact ih _ hg hd

/-- A property `keep` of the part's states under which the part's `reset`
gives its start state `p0`: `p0` has it, and taking a byte or giving an
output keeps it. With `keep` true of every state this says `reset` always
gives `p0`; a `Repeat` as the part keeps its count (`repeat_keeps`). -/
structure Keeps (p0 : P) (keep : P → Prop) : Prop where
  start : keep p0
  byte : ∀ s b, keep s → keep ((Parser.ofParse PP BP).byte s b)
  next : ∀ s o t, keep s →
    PP.fictionet_coreSourceSelfResultFedSelf_ErrorInst.next s = ok (o, t) → keep t
  reset : ∀ s, keep s → PP.reset s = ok p0

theorem Keeps.feed {PP : parse.Parse P O E} {BP : parse.Bytewise P} {p0 : P} {keep : P → Prop}
    (hk : Keeps PP BP p0 keep) (l : Bytes) :
    ∀ s, keep s → keep ((Parser.ofParse PP BP).feed s l).1 := by
  induction l with
  | nil => intro s h; simpa [Parser.feed, CodecInputProofs.feed] using h
  | cons b l ih =>
    intro s h
    simp only [Parser.feed, CodecInputProofs.feed]
    split
    · exact h
    · exact ih _ (hk.byte s b h)

theorem Keeps.after_feed {PP : parse.Parse P O E} {BP : parse.Bytewise P} {p0 : P}
    {keep : P → Prop} (hk : Keeps PP BP p0 keep) (s : P) (l : Bytes) (s1 : P) (rest : Bytes)
    (s2 : P) (o : Option (core.result.Result (parse.Fed O) E)) (h : keep s)
    (hf : (Parser.ofParse PP BP).feed s l = (s1, rest))
    (hn : (Parser.ofParse PP BP).next s1 = ok (o, s2)) : keep s2 := by
  have := hk.feed l s h
  rw [hf] at this
  exact hk.next s1 o s2 this hn

/-- While `Repeat` reads value `i`, it does what `Verdict.item` says, given
that it does what `after` says from the part's start with value `i + 1`
next. -/
theorem repeat_meets_item
    (lawP : Lawful BP (Parser.ofParse PP BP).full (Parser.ofParse PP BP).byte)
    (p0 : P) (keep : P → Prop) (hk : Keeps PP BP p0 keep) (c : Usize) (i : Nat)
    (after : Bytes → Verdict (parse.Item O) (parse.RepeatError E))
    (hafter : ∀ (r : parse.Repeat P) l, r.given = false → r.done.val = i + 1 → r.count = c →
      r.part = p0 → (repeatParser PP BP).MeetsAt r l (after l)) :
    ∀ (vp : Verdict O E) (r : parse.Repeat P) (l : Bytes), r.given = false →
      r.done.val = i → r.count = c → i < c.val → vp.NoEndValue → keep r.part →
      (Parser.ofParse PP BP).MeetsAt r.part l vp →
      (repeatParser PP BP).MeetsAt r l (vp.item i after l) := by
  intro vp
  induction vp with
  | last v n =>
    intro r l hg hi hc hic _ hkr h
    obtain ⟨hn, s1, s2, hfeed, hfull, hnext⟩ := h
    have hk2 := hk.after_feed r.part l s1 _ s2 _ hkr hfeed hnext
    simp only [Parser.ofParse] at hnext
    have hd : r.done.val < r.count.val := by rw [hi, hc]; exact hic
    have hnd : ¬ (r.done ≥ r.count) := by scalar_tac
    have hsat : (core.num.Usize.saturating_add r.done 1#usize).val = i + 1 := by
      have := usize_sat_add_val r.done 1#usize
      scalar_tac
    have hidx : nth i = r.done := by rw [← hi, nth_val_eq]
    simp only [Verdict.item, Parser.MeetsAt]
    refine ⟨hn, { r with part := s1 },
      { r with part := p0, done := core.num.Usize.saturating_add r.done 1#usize }, ?_, ?_, ?_, ?_⟩
    · rw [repeat_feed_open PP BP lawP l r hg hd, hfeed]
    · rw [repeat_full_open PP BP lawP { r with part := s1 } hg hd]; exact hfull
    · simp [repeatParser, Parser.ofParse,
        parse.Repeat.Insts.Fictionet_coreSourceResultFedItemRepeatError.next, hg, hnd, hnext,
        parse.Fed.is_last, parse.Fed.found, lift, hk.reset s2 hk2, hidx]
    · exact hafter _ _ hg hsat hc rfl
  | more v n rest ih =>
    intro r l hg hi hc hic hv hkr h
    obtain ⟨hn, s1, s2, hfeed, hfull, hnext, hrest⟩ := h
    have hk2 := hk.after_feed r.part l s1 _ s2 _ hkr hfeed hnext
    simp only [Parser.ofParse] at hnext
    have hd : r.done.val < r.count.val := by rw [hi, hc]; exact hic
    have hnd : ¬ (r.done ≥ r.count) := by scalar_tac
    have hidx : nth i = r.done := by rw [← hi, nth_val_eq]
    simp only [Verdict.item, Parser.MeetsAt]
    refine ⟨hn, { r with part := s1 }, { r with part := s2 }, ?_, ?_, ?_,
      ih _ _ hg hi hc hic hv hk2 hrest⟩
    · rw [repeat_feed_open PP BP lawP l r hg hd, hfeed]
    · rw [repeat_full_open PP BP lawP { r with part := s1 } hg hd]; exact hfull
    · simp [repeatParser, Parser.ofParse,
        parse.Repeat.Insts.Fictionet_coreSourceResultFedItemRepeatError.next, hg, hnd, hnext,
        parse.Fed.is_last, parse.Fed.found, hidx]
  | refuse e n =>
    intro r l hg hi hc hic _ _ h
    obtain ⟨hn, s1, s2, hfeed, hfull, hnext⟩ := h
    simp only [Parser.ofParse] at hnext
    have hd : r.done.val < r.count.val := by rw [hi, hc]; exact hic
    have hnd : ¬ (r.done ≥ r.count) := by scalar_tac
    simp only [Verdict.item, Parser.MeetsAt]
    refine ⟨hn, { r with part := s1 }, { r with part := s2, given := true }, ?_, ?_, ?_⟩
    · rw [repeat_feed_open PP BP lawP l r hg hd, hfeed]
    · rw [repeat_full_open PP BP lawP { r with part := s1 } hg hd]; exact hfull
    · simp [repeatParser, Parser.ofParse,
        parse.Repeat.Insts.Fictionet_coreSourceResultFedItemRepeatError.next, hg, hnd, hnext]
  | short e =>
    intro r l hg hi hc hic hv _ h
    obtain ⟨s1, hfeed, hfull, hnext, hends⟩ := h
    simp only [Parser.ofParse] at hnext
    have hd : r.done.val < r.count.val := by rw [hi, hc]; exact hic
    have hnd : ¬ (r.done ≥ r.count) := by scalar_tac
    simp only [Verdict.item, Parser.MeetsAt]
    refine ⟨{ r with part := s1 }, ?_, ?_, ?_, ?_⟩
    · rw [repeat_feed_open PP BP lawP l r hg hd, hfeed]
    · rw [repeat_full_open PP BP lawP { r with part := s1 } hg hd]; exact hfull
    · simp [repeatParser, Parser.ofParse,
        parse.Repeat.Insts.Fictionet_coreSourceResultFedItemRepeatError.next, hg, hnd, hnext]
    · cases e with
      | value w => exact hv.elim
      | refuse e =>
        obtain ⟨s2, hstop⟩ := hends
        simp only [Parser.ofParse] at hstop
        refine ⟨{ r with part := s2 }, ?_⟩
        simp [repeatParser, Parser.ofParse,
          parse.Repeat.Insts.Fictionet_codecParseParseItemRepeatError.end, hg, hnd, hstop,
          core.result.Result.map_err,
          parse.ParseRepeatItemRepeatError.end.closure.Insts.CoreOpsFunctionFnOnceTupleClause0_ErrorRepeatError.call_once,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
      | refuseAfter e =>
        obtain ⟨s2, s3, hstop, hnext2⟩ := hends
        simp only [Parser.ofParse] at hstop hnext2
        by_cases h0 : i = 0
        · have hz : r.done = 0#usize := by scalar_tac
          have hc0 : ¬ (r.count.val = 0) := by omega
          simp only [Ending.item, h0, beq_self_eq_true, ↓reduceIte, Parser.Ends]
          refine ⟨{ r with part := s2 }, { r with part := s3, given := true }, ?_, ?_⟩
          · simp [repeatParser, Parser.ofParse,
              parse.Repeat.Insts.Fictionet_codecParseParseItemRepeatError.end, hg, hc0, hstop,
              core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, hz]
          · simp [repeatParser, Parser.ofParse,
              parse.Repeat.Insts.Fictionet_coreSourceResultFedItemRepeatError.next, hg, hnd,
              hnext2]
        · have hz : r.done ≠ 0#usize := by intro h; apply h0; rw [← hi, h]; rfl
          have hb : (i == 0) = false := by simpa using h0
          simp only [Ending.item, hb, Bool.false_eq_true, ↓reduceIte, Parser.Ends]
          refine ⟨{ r with part := s2 }, ?_⟩
          simp [repeatParser, Parser.ofParse,
            parse.Repeat.Insts.Fictionet_codecParseParseItemRepeatError.end, hg, hnd, hstop,
            core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, hz]
      | nothing =>
        obtain ⟨s2, s3, hstop, hnext2⟩ := hends
        simp only [Parser.ofParse] at hstop hnext2
        by_cases h0 : i = 0
        · have hz : r.done = 0#usize := by scalar_tac
          have hc0 : ¬ (r.count.val = 0) := by omega
          simp only [Ending.item, h0, beq_self_eq_true, ↓reduceIte, Parser.Ends]
          refine ⟨{ r with part := s2 }, { r with part := s3 }, ?_, ?_⟩
          · simp [repeatParser, Parser.ofParse,
              parse.Repeat.Insts.Fictionet_codecParseParseItemRepeatError.end, hg, hc0, hstop,
              core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, hz]
          · simp [repeatParser, Parser.ofParse,
              parse.Repeat.Insts.Fictionet_coreSourceResultFedItemRepeatError.next, hg, hnd,
              hnext2]
        · have hz : r.done ≠ 0#usize := by intro h; apply h0; rw [← hi, h]; rfl
          have hb : (i == 0) = false := by simpa using h0
          simp only [Ending.item, hb, Bool.false_eq_true, ↓reduceIte, Parser.Ends]
          refine ⟨{ r with part := s2 }, ?_⟩
          simp [repeatParser, Parser.ofParse,
            parse.Repeat.Insts.Fictionet_codecParseParseItemRepeatError.end, hg, hnd, hstop,
            core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, hz]

/-- From the part's start with `k` values left, `Repeat` does what
`repeatFrom` says. -/
theorem repeat_meets
    (lawP : Lawful BP (Parser.ofParse PP BP).full (Parser.ofParse PP BP).byte)
    (p0 : P) (D : Bytes → Verdict O E) (hp : ∀ l, (Parser.ofParse PP BP).MeetsAt p0 l (D l))
    (hv : ∀ l, (D l).NoEndValue) (keep : P → Prop) (hk : Keeps PP BP p0 keep) (k : Nat) :
    ∀ (r : parse.Repeat P) (l : Bytes), r.given = false → r.part = p0 →
      r.done.val + k = r.count.val →
      (repeatParser PP BP).MeetsAt r l (repeatFrom D k r.done.val l) := by
  induction k with
  | zero =>
    intro r l hg _ hkc
    have hfull := repeat_full_done PP BP r (by omega)
    have hd : r.done ≥ r.count := by scalar_tac
    simp only [repeatFrom, Parser.MeetsAt]
    refine ⟨by simp, r, { r with given := true }, ?_, hfull, ?_⟩
    · simp [Parser.feed, feed_full _ _ _ _ hfull]
    · simp [repeatParser, Parser.ofParse,
        parse.Repeat.Insts.Fictionet_coreSourceResultFedItemRepeatError.next, hg, hd]
  | succ k ih =>
    intro r l hg hp0 hkc
    simp only [repeatFrom]
    apply repeat_meets_item PP BP lawP p0 keep hk r.count r.done.val
      (repeatFrom D k (r.done.val + 1)) _ (D l) r l hg rfl rfl (by omega) (hv l)
      (by rw [hp0]; exact hk.start)
    · rw [hp0]; exact hp l
    · intro r' l' hg' hd' hc' hp'
      have := ih r' l' hg' hp' (by rw [hd', hc']; omega)
      rwa [hd'] at this

/-- `Repeat<P>`, from `Repeat::new(p0, count)` with `P` reading `D` from
`p0` and `P`'s `reset` giving `p0` on the states `P` keeps (`Keeps`), reads `repeatReads D count`: `count`
values of `P`, each part as `Item::Nth(i, v)`, then `Item::End`. `P` must
never complete a value when the input ends. -/
theorem repeat_reads (p0 : P) (D : Bytes → Verdict O E)
    (hp : (Parser.ofParse PP BP).Reads p0 D) (hv : ∀ l, (D l).NoEndValue)
    (keep : P → Prop) (hk : Keeps PP BP p0 keep) (count : Usize)
    (s : parse.Repeat P) (hs : parse.Repeat.new p0 count = ok s) :
    (repeatParser PP BP).Reads s (repeatReads D count) := by
  simp only [parse.Repeat.new, ok.injEq] at hs
  subst hs
  refine ⟨repeat_lawful PP BP _ _ hp.lawful, fun l => ?_⟩
  exact repeat_meets PP BP hp.lawful p0 D hp.meets hv keep hk count.val _ l rfl rfl (by simp)

/-- `Repeat` keeps `EndsAgain` when its part does. -/
theorem repeat_ends_again (againP : (Parser.ofParse PP BP).EndsAgain) :
    (repeatParser PP BP).EndsAgain := by
  intro r r2 h
  simp only [repeatParser, Parser.ofParse,
    parse.Repeat.Insts.Fictionet_codecParseParseItemRepeatError.end] at h ⊢
  by_cases hg : r.given = true
  · simp only [hg, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    simp [hg]
  · simp only [hg, Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases hd : r.done ≥ r.count
    · simp only [hd, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      simp [hd]
    · simp only [hd, ↓reduceIte] at h ⊢
      cases hr : PP.«end» r.part with
      | vis i k => simp [hr, vis_not_ok] at h
      | div => simp [hr] at h
      | ret p =>
        obtain ⟨res, t⟩ := p
        cases res with
        | Err e =>
          simp [hr, core.result.Result.map_err,
            parse.ParseRepeatItemRepeatError.end.closure.Insts.CoreOpsFunctionFnOnceTupleClause0_ErrorRepeatError.call_once,
            core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] at h
        | Ok u =>
          have := againP r.part t (by simpa [Parser.ofParse] using hr)
          simp only [Parser.ofParse] at this
          by_cases hz : r.done = 0#usize
          · simp [hr, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
              hz] at h
            subst h
            simp [this, core.result.Result.map_err,
              core.result.Result.Insts.CoreOpsTry.branch]
          · simp [hr, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
              hz] at h

/-- When the part's `reset` always gives `p0`, every state keeps `True`. -/
theorem Keeps.always (p0 : P) (hr : ∀ s, PP.reset s = ok p0) : Keeps PP BP p0 (fun _ => True) :=
  ⟨trivial, fun _ _ _ => trivial, fun _ _ _ _ _ => trivial, fun s _ => hr s⟩

/-- `Repeat`'s `reset` gives `Repeat::new` of the part's start state, with
the same count, when its part has a property under which the part's
`reset` gives the part's start state. -/
theorem repeat_reset (p0 : P) (keep : P → Prop) (hk : Keeps PP BP p0 keep) (s : parse.Repeat P)
    (hs : keep s.part) :
    (parse.Repeat.Insts.Fictionet_codecParseParseItemRepeatError PP BP).reset s =
      parse.Repeat.new p0 s.count := by
  simp [parse.Repeat.Insts.Fictionet_codecParseParseItemRepeatError.reset, hk.reset s.part hs,
    parse.Repeat.new]

/-- A `Repeat` as a part: keeping its count `c` (and its part's property),
its `reset` gives its start state `Repeat::new(p0, c)`. So `Repeat` can be
the part of a `Repeat`. -/
theorem repeat_keeps (lawP : Lawful BP (Parser.ofParse PP BP).full (Parser.ofParse PP BP).byte)
    (p0 : P) (keep : P → Prop) (hk : Keeps PP BP p0 keep) (c : Usize) (r0 : parse.Repeat P)
    (hr0 : parse.Repeat.new p0 c = ok r0) :
    Keeps (parse.Repeat.Insts.Fictionet_codecParseParseItemRepeatError PP BP)
      (parse.Repeat.Insts.Fictionet_codecParseBytewise PP BP) r0
      (fun r => r.count = c ∧ keep r.part) where
  start := by
    simp only [parse.Repeat.new, ok.injEq] at hr0
    subst hr0
    exact ⟨rfl, hk.start⟩
  byte := by
    intro r b ⟨hc, hkp⟩
    obtain ⟨f, hf⟩ := repeat_full_total PP BP _ _ lawP r
    cases f
    · have : (Parser.ofParse (parse.Repeat.Insts.Fictionet_codecParseParseItemRepeatError PP BP)
          (parse.Repeat.Insts.Fictionet_codecParseBytewise PP BP)).byte r b =
          { r with part := (Parser.ofParse PP BP).byte r.part b } := by
        apply byteMeaning_of_eq
        show parse.Repeat.Insts.Fictionet_codecParseBytewise.byte PP BP r b = ok _
        simp [parse.Repeat.Insts.Fictionet_codecParseBytewise.byte, hf, lawP.byte_eq]
      rw [this]
      exact ⟨hc, hk.byte _ _ hkp⟩
    · have : (Parser.ofParse (parse.Repeat.Insts.Fictionet_codecParseParseItemRepeatError PP BP)
          (parse.Repeat.Insts.Fictionet_codecParseBytewise PP BP)).byte r b = r := by
        apply byteMeaning_of_eq
        show parse.Repeat.Insts.Fictionet_codecParseBytewise.byte PP BP r b = ok _
        simp [parse.Repeat.Insts.Fictionet_codecParseBytewise.byte, hf]
      rw [this]
      exact ⟨hc, hkp⟩
  next := by
    intro r o t ⟨hc, hkp⟩ h
    simp only [parse.Repeat.Insts.Fictionet_coreSourceResultFedItemRepeatError.next] at h
    split at h
    · simp only [ok.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      exact ⟨hc, hkp⟩
    · split at h
      · simp only [ok.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl⟩ := h
        exact ⟨hc, hkp⟩
      · cases hn : PP.fictionet_coreSourceSelfResultFedSelf_ErrorInst.next r.part with
        | vis i k => simp [hn, vis_not_ok] at h
        | div => simp [hn] at h
        | ret p =>
          obtain ⟨o', t'⟩ := p
          have hkt := hk.next _ _ _ hkp hn
          rcases o' with _ | (fed | e)
          · simp [hn] at h
            obtain ⟨_, rfl⟩ := h
            exact ⟨hc, hkt⟩
          · cases fed with
            | More v =>
              simp [hn, parse.Fed.is_last, parse.Fed.found] at h
              obtain ⟨_, rfl⟩ := h
              exact ⟨hc, hkt⟩
            | Last v =>
              simp [hn, parse.Fed.is_last, parse.Fed.found, lift, hk.reset t' hkt] at h
              obtain ⟨_, rfl⟩ := h
              exact ⟨hc, hk.start⟩
          · simp [hn] at h
            obtain ⟨_, rfl⟩ := h
            exact ⟨hc, hkt⟩
  reset := by
    intro r ⟨hc, hkp⟩
    rw [repeat_reset PP BP p0 keep hk r hkp, hc, hr0]

end Parser

theorem item_no_end_value {α ε : Type} (i : Nat)
    (after : Bytes → Verdict (parse.Item α) (parse.RepeatError ε))
    (ha : ∀ l, (after l).NoEndValue) :
    ∀ (v : Verdict α ε) (l : Bytes), (v.item i after l).NoEndValue := by
  intro v
  induction v with
  | last v n => intro l; exact ha _
  | more v n rest ih => intro l; exact ih _
  | refuse e n => intro l; trivial
  | short e =>
    intro l
    cases e <;> simp only [Verdict.item, Ending.item, Verdict.NoEndValue] <;> split <;> trivial

/-- Ending the input never completes a `Repeat` value, whatever its part. -/
theorem repeat_no_end_value {α ε : Type} (D : Bytes → Verdict α ε) (count : Usize) (l : Bytes) :
    (repeatReads D count l).NoEndValue := by
  unfold repeatReads
  suffices h : ∀ k i l, (repeatFrom D k i l).NoEndValue from h _ _ _
  intro k
  induction k with
  | zero => intro i l; trivial
  | succ k ih => intro i l; exact item_no_end_value i _ (ih (i + 1)) _ l

/-- `count` arrays of `N` bytes: the part's theorems plug into
`repeat_reads`. -/
example (N count : Usize) (p0 : parse.ReadArray N) (hp : parse.ReadArray.new N = ok p0)
    (s : parse.Repeat (parse.ReadArray N)) (hs : parse.Repeat.new p0 count = ok s) :
    (repeatParser (parse.ReadArray.Insts.Fictionet_codecParseParseArrayU8NCut N)
      (parse.ReadArray.Insts.Fictionet_codecParseBytewise N)).Reads s
      (repeatReads (arrayReads N) count) :=
  repeat_reads _ _ p0 _ (array_of_parse N ▸ array_reads N p0 hp) (array_no_end_value N) _
    (Keeps.always _ _ p0 (fun t => (array_reset N t).trans hp)) count s hs

/-- `count` rows of `c` arrays of `N` bytes: a `Repeat` as the part of a
`Repeat`. -/
example (N c count : Usize) (p0 : parse.ReadArray N) (hp : parse.ReadArray.new N = ok p0)
    (r0 : parse.Repeat (parse.ReadArray N)) (hr0 : parse.Repeat.new p0 c = ok r0)
    (s : parse.Repeat (parse.Repeat (parse.ReadArray N))) (hs : parse.Repeat.new r0 count = ok s) :
    (repeatParser
      (parse.Repeat.Insts.Fictionet_codecParseParseItemRepeatError
        (parse.ReadArray.Insts.Fictionet_codecParseParseArrayU8NCut N)
        (parse.ReadArray.Insts.Fictionet_codecParseBytewise N))
      (parse.Repeat.Insts.Fictionet_codecParseBytewise
        (parse.ReadArray.Insts.Fictionet_codecParseParseArrayU8NCut N)
        (parse.ReadArray.Insts.Fictionet_codecParseBytewise N))).Reads s
      (repeatReads (repeatReads (arrayReads N) c) count) :=
  have hka := Keeps.always (parse.ReadArray.Insts.Fictionet_codecParseParseArrayU8NCut N)
    (parse.ReadArray.Insts.Fictionet_codecParseBytewise N) p0
    (fun t => (array_reset N t).trans hp)
  repeat_reads _ _ r0 _
    (repeat_reads _ _ p0 _ (array_of_parse N ▸ array_reads N p0 hp) (array_no_end_value N) _ hka
      c r0 hr0)
    (repeat_no_end_value _ c) _
    (repeat_keeps _ _ (array_of_parse N ▸ (array_reads N p0 hp).lawful) p0 _ hka c r0 hr0)
    count s hs

#print axioms repeat_reads
#print axioms repeat_ends_again
#print axioms repeat_reset
#print axioms repeat_keeps
#print axioms repeat_no_end_value

end CodecMeaning
