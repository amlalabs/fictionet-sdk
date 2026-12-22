module

public import CodecMeaning.Span
public import Proofs
import all FictionetCodec.Groups.parse_Until_Insts_Fictionet_codecParseBytewise_byte
import all FictionetCodec.Groups.parse_Until_Insts_Fictionet_codecParseBytewise_full
import all FictionetCodec.Groups.parse_Until_Insts_Fictionet_codecParseParseSpanLineError_end
import all FictionetCodec.Groups.parse_Until_Insts_Fictionet_codecParseParseSpanLineError_next
import all FictionetCodec.Groups.parse_Until_Insts_Fictionet_codecParseParseSpanLineError_reset
import all FictionetCodec.Groups.parse_Until_new

@[expose] public section

/-! # `Until<DELIM>`: the bytes before a delimiter

`Until<DELIM>` reads the bytes before the first `DELIM` and gives their
span; the delimiter is taken too. With no `DELIM`, it takes every byte and
wants more, and ending refuses with `Cut` unless no byte came. More than
`usize::MAX` bytes before a delimiter do not fit: the byte after the first
`usize::MAX` is refused with `Long`. -/

open Aeneas Aeneas.Std Result
open fictionet_codec CodecInputProofs Library Wire

namespace CodecMeaning

variable (D : U8)

/-- The translated `Until<DELIM>`. -/
def untilParser : Parser (parse.Until D) parse.Span parse.LineError where
  bytes := parse.Until.Insts.Fictionet_codecParseBytewise D
  next := parse.Until.Insts.Fictionet_codecParseParseSpanLineError.next
  stop := parse.Until.Insts.Fictionet_codecParseParseSpanLineError.end

/-- What `Until<DELIM>` reads. With `k` the count of bytes before the first
`DELIM` (all of them if there is none): past `usize::MAX`, a refusal; with
a `DELIM`, the span [0, k) after taking `k + 1` bytes; with none, every byte
and wanting more. -/
def untilReads (l : Bytes) : Verdict parse.Span parse.LineError :=
  let k := (l.takeWhile (fun b => b != D)).length
  if h : k ≤ Usize.max then
    if k < l.length then .last (spanOf ⟨0, k⟩ ⟨Nat.zero_le _, h⟩) (k + 1)
    else .short (if l = [] then .nothing else .refuse .Cut)
  else .refuse .Long (Usize.max + 1)

theorem until_full : (untilParser D).full = (·.given) :=
  funext fun _ => fullMeaning_of_eq _ _ _ rfl

theorem until_feed_eq (s : parse.Until D) (l : Bytes) :
    (untilParser D).feed s l =
      feed (·.given) (byteMeaning (parse.Until.Insts.Fictionet_codecParseBytewise D)) s l := by
  simp only [Parser.feed, until_full]
  rfl

/-- `DELIM` into an open `Until` gives the span before it. -/
theorem until_byte_delim (t : parse.Until D) (hg : t.given = false) :
    byteMeaning (parse.Until.Insts.Fictionet_codecParseBytewise D) t D =
      { t with given := true,
               out := some (.Ok (.Last { start := 0#usize, «end» := t.len })) } := by
  apply byteMeaning_of_eq
  simp [parse.Until.Insts.Fictionet_codecParseBytewise.byte,
    parse.Until.Insts.Fictionet_codecParseBytewise.full, hg]

/-- A byte other than `DELIM` after `usize::MAX` bytes is refused with
`Long`. -/
theorem until_byte_long (t : parse.Until D) (b : U8) (hg : t.given = false) (hb : b ≠ D)
    (hl : t.len.val = Usize.max) :
    byteMeaning (parse.Until.Insts.Fictionet_codecParseBytewise D) t b =
      { t with given := true, out := some (.Err .Long) } := by
  apply byteMeaning_of_eq
  simp [parse.Until.Insts.Fictionet_codecParseBytewise.byte,
    parse.Until.Insts.Fictionet_codecParseBytewise.full, hg, hb, lift,
    usize_add_one_max t.len hl]

theorem until_next_none (t : parse.Until D) (ho : t.out = none) :
    (untilParser D).next t = ok (none, t) := by
  rcases t with ⟨len, given, out⟩
  simp only at ho
  subst ho
  simp [untilParser, parse.Until.Insts.Fictionet_codecParseParseSpanLineError.next,
    core.option.Option.take]

theorem until_next_some (t : parse.Until D) (v) (ho : t.out = some v) :
    (untilParser D).next t = ok (some v, { t with out := none }) := by
  simp [untilParser, parse.Until.Insts.Fictionet_codecParseParseSpanLineError.next,
    core.option.Option.take, ho]

/-- `Until<DELIM>`, from `Until::new()`, reads `untilReads DELIM`: the span
before the first `DELIM`, taking the delimiter; with none, every byte, and
ending refuses with `Cut` unless no byte came; `Long` past `usize::MAX`
bytes before a delimiter. -/
theorem until_reads (s : parse.Until D) (hs : parse.Until.new D = ok s) :
    (untilParser D).ReadsFrom s (untilReads D) := by
  simp only [parse.Until.new, ok.injEq] at hs
  subst hs
  refine ⟨?_, fun l => ?_⟩
  · apply Parser.lawfulFrom_of_lawful
    show Lawful _ (untilParser D).full _
    rw [until_full]
    exact until_lawful D
  set p : Wire.Byte → Bool := fun b => b != D with hp
  change (untilParser D).MeetsAt _ l
    (if h : (l.takeWhile p).length ≤ Usize.max then
      if (l.takeWhile p).length < l.length then
        .last (spanOf ⟨0, (l.takeWhile p).length⟩ ⟨Nat.zero_le _, h⟩) ((l.takeWhile p).length + 1)
      else .short (if l = [] then .nothing else .refuse .Cut)
    else .refuse .Long (Usize.max + 1))
  have hsplit : l = l.takeWhile p ++ l.dropWhile p := (List.takeWhile_append_dropWhile).symm
  have hpre : ∀ b ∈ l.takeWhile p, b ≠ D := by
    intro b hb
    have := List.all_eq_true.mp (List.all_takeWhile (p := p) (l := l)) b hb
    simpa [hp] using this
  have hle : (l.takeWhile p).length ≤ l.length := (List.takeWhile_prefix p).length_le
  set tw := l.takeWhile p with htw
  by_cases h : tw.length ≤ Usize.max
  · by_cases hk : tw.length < l.length
    · -- A delimiter at position k.
      obtain ⟨x, rest, hxr⟩ : ∃ x rest, l.dropWhile p = x :: rest := by
        cases hd : l.dropWhile p with
        | nil =>
          rw [hd, List.append_nil] at hsplit
          rw [← hsplit] at hk
          omega
        | cons x rest => exact ⟨x, rest, rfl⟩
      have hx : x = D := by
        have := List.head?_dropWhile_not p l
        rw [hxr] at this
        simp only [List.head?_cons, hp] at this
        simpa using this
      rw [hx] at hxr
      obtain ⟨t, hf, hg, ho, hlen⟩ := until_feed { len := 0#usize, given := false, out := none }
        tw rfl hpre (by simpa using h)
      simp only at ho hlen
      have hdelim := until_byte_delim D t hg
      have hfeed := feed_stop_after (·.given)
        (byteMeaning (parse.Until.Insts.Fictionet_codecParseBytewise D)) _ t _ rest D hf hg
        (by rw [hdelim])
      rw [hxr] at hsplit
      rw [← hsplit, hdelim] at hfeed
      have hrest : l.drop (tw.length + 1) = rest := by
        conv_lhs => rw [hsplit]
        rw [List.drop_append]
        simp
      simp only [h, hk, ↓reduceDIte, ↓reduceIte, Parser.MeetsAt]
      rw [← eq_spanOf { start := 0#usize, «end» := t.len } ⟨0, tw.length⟩
        ⟨Nat.zero_le _, h⟩ (by simp) (by simp [hlen])]
      exact ⟨by omega, _, _, by rw [until_feed_eq, hfeed, hrest], by rw [until_full],
        until_next_some D _ _ rfl⟩
    · -- No delimiter: every byte is taken.
      have hall : tw = l := (List.takeWhile_prefix p).eq_of_length (by rw [← htw]; omega)
      obtain ⟨t, hf, hg, ho, hlen⟩ := until_feed { len := 0#usize, given := false, out := none }
        l rfl (by rw [← hall]; exact hpre) (by rw [← hall]; simpa using h)
      simp only at ho hlen
      simp only [h, hk, ↓reduceDIte, ↓reduceIte, Parser.MeetsAt]
      refine ⟨t, by rw [until_feed_eq]; exact hf, by rw [until_full]; exact hg,
        until_next_none D t ho, ?_⟩
      by_cases he : l = []
      · have h0 : t.len = 0#usize := by
          apply UScalar.eq_of_val_eq
          rw [he] at hlen
          simpa using hlen
        simp only [he, ↓reduceIte, Parser.Ends, untilParser,
          parse.Until.Insts.Fictionet_codecParseParseSpanLineError.end, hg, h0,
          Bool.false_eq_true]
        exact ⟨t, t, rfl, until_next_none D t ho⟩
      · have h0 : t.len ≠ 0#usize := by
          intro h0
          apply he
          rw [h0] at hlen
          simpa using hlen.symm
        simp only [he, ↓reduceIte, Parser.Ends, untilParser,
          parse.Until.Insts.Fictionet_codecParseParseSpanLineError.end, hg, h0,
          Bool.false_eq_true]
        exact ⟨t, rfl⟩
  · -- More than `usize::MAX` bytes before any delimiter.
    have hl : Usize.max < tw.length := by omega
    have hlt : Usize.max < l.length := by omega
    obtain ⟨b, rest, hbr⟩ : ∃ b rest, l.drop Usize.max = b :: rest := by
      cases hd : l.drop Usize.max with
      | nil => rw [List.drop_eq_nil_iff] at hd; omega
      | cons b rest => exact ⟨b, rest, rfl⟩
    have hl2 : l = l.take Usize.max ++ b :: rest := by
      rw [← hbr, List.take_append_drop]
    have hrest : l.drop (Usize.max + 1) = rest := by
      rw [← List.drop_drop, hbr]
      rfl
    -- The first `usize::MAX + 1` bytes are all before the delimiter.
    have hin : ∀ c ∈ l.take (Usize.max + 1), c ≠ D := by
      have hfront : l.take (Usize.max + 1) = tw.take (Usize.max + 1) := by
        conv_lhs => rw [hsplit]
        rw [List.take_append_of_le_length (by omega)]
      rw [hfront]
      exact fun c hc => hpre c (List.mem_of_mem_take hc)
    have htake : l.take (Usize.max + 1) = l.take Usize.max ++ [b] := by
      rw [List.take_add, hbr]
      rfl
    obtain ⟨t, hf, hg, ho, hlen⟩ := until_feed { len := 0#usize, given := false, out := none }
      (l.take Usize.max)
      rfl (fun c hc => hin c (by rw [htake]; exact List.mem_append_left _ hc)) (by simp)
    simp only [List.length_take, Nat.min_eq_left (Nat.le_of_lt hlt)] at hlen
    have hbD : b ≠ D := hin b (by rw [htake]; simp)
    have hlong := until_byte_long D t b hg hbD (by simpa using hlen)
    have hfeed := feed_stop_after (·.given)
      (byteMeaning (parse.Until.Insts.Fictionet_codecParseBytewise D)) _ t _ rest b hf hg
      (by rw [hlong])
    rw [← hl2, hlong] at hfeed
    simp only [h, ↓reduceDIte, Parser.MeetsAt]
    refine ⟨by omega, _, { t with given := true, out := none },
      by rw [until_feed_eq, hfeed, hrest], by rw [until_full], until_next_some D _ _ rfl⟩

#print axioms until_reads

/-- Ending the input never completes an `Until` value. -/
theorem until_no_end_value (l : Bytes) : (untilReads D l).NoEndValue := by
  simp only [untilReads]
  split
  · split
    · trivial
    · split <;> trivial
  · trivial

/-- `Until`'s `end` changes nothing, so ending it again is fine. -/
theorem until_ends_again : (untilParser D).EndsAgain := by
  intro s s2 h
  simp only [untilParser, parse.Until.Insts.Fictionet_codecParseParseSpanLineError.end] at h ⊢
  split at h
  · simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    simp [*]
  · split at h
    · simp only [ok.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      simp [*]
    · simp at h

/-- `Until`'s `reset` gives its start state. -/
theorem until_reset (s : parse.Until D) :
    parse.Until.Insts.Fictionet_codecParseParseSpanLineError.reset s = parse.Until.new D :=
  by rfl

end CodecMeaning
