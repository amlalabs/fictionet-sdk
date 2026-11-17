module

public import CodecMeaning.Span
public import Proofs

@[expose] public section

/-! # `Tail`: every byte to the end

`Tail`, the parser of `ToEnd`, takes every byte and wants more. Ending the
input gives the span from 0 to the count of bytes taken. A count past
`usize::MAX` does not fit: the byte after the first `usize::MAX` bytes is
refused with `Flaw::Long`. -/

open Aeneas Aeneas.Std Result
open fictionet_codec CodecInputProofs Library Wire

namespace CodecMeaning

/-- The translated `Tail`. -/
def tailParser : Parser layout.Tail parse.Span error.Flaw where
  bytes := layout.Tail.Insts.Fictionet_codecParseBytewise
  next := layout.Tail.Insts.Fictionet_coreSourceResultFedSpanFlaw.next
  stop := layout.Tail.Insts.Fictionet_codecParseParseSpanFlaw.end

/-- What `Tail` reads: every byte, and at the end their span; past
`usize::MAX` bytes, a refusal. -/
def tailReads (l : Bytes) : Verdict parse.Span error.Flaw :=
  if h : l.length ≤ Usize.max then
    .short (.value (spanOf ⟨0, l.length⟩ ⟨Nat.zero_le _, h⟩))
  else .refuse .Long (Usize.max + 1)

theorem tail_full : tailParser.full = (·.given) :=
  funext fun _ => fullMeaning_of_eq _ _ _ rfl

theorem tail_feed_eq (s : layout.Tail) (l : Bytes) :
    tailParser.feed s l =
      feed (·.given) (byteMeaning layout.Tail.Insts.Fictionet_codecParseBytewise) s l := by
  simp only [Parser.feed, tail_full]
  rfl

/-- The byte after `usize::MAX` bytes is refused with `Long`. -/
theorem tail_byte_long (t : layout.Tail) (b : U8) (hg : t.given = false)
    (hl : t.len.val = Usize.max) :
    byteMeaning layout.Tail.Insts.Fictionet_codecParseBytewise t b =
      { t with given := true, out := some (.Err .Long) } := by
  apply byteMeaning_of_eq
  simp [layout.Tail.Insts.Fictionet_codecParseBytewise.byte,
    layout.Tail.Insts.Fictionet_codecParseBytewise.full, hg, lift, usize_add_one_max t.len hl]

/-- `Tail`, from the state `ToEnd`'s `parser()` builds, reads `tailReads`:
every byte, ending with their span, and `Long` past `usize::MAX` bytes. -/
theorem tail_reads (s : layout.Tail)
    (hs : layout.ToEnd.Insts.Fictionet_codecLayoutLayoutASpanFlawTailPutBytesFlaw.parser = ok s) :
    tailParser.ReadsFrom s tailReads := by
  simp only [layout.ToEnd.Insts.Fictionet_codecLayoutLayoutASpanFlawTailPutBytesFlaw.parser,
    ok.injEq] at hs
  subst hs
  refine ⟨?_, fun l => ?_⟩
  · apply Parser.lawfulFrom_of_lawful
    show Lawful _ tailParser.full _
    rw [tail_full]
    exact tail_lawful
  by_cases h : l.length ≤ Usize.max
  · obtain ⟨t, hf, hg, ho, hlen⟩ := tail_feed { len := 0#usize, given := false, out := none } l
      rfl (by simpa using h)
    simp only at ho hlen
    have hnext : tailParser.next t = ok (none, t) := by
      rcases t with ⟨len, given, out⟩
      simp only at ho
      subst ho
      simp [tailParser, layout.Tail.Insts.Fictionet_coreSourceResultFedSpanFlaw.next,
        core.option.Option.take]
    simp only [tailReads, h, ↓reduceDIte, Parser.MeetsAt]
    refine ⟨t, by rw [tail_feed_eq]; exact hf, by rw [tail_full]; exact hg, hnext, ?_⟩
    refine ⟨{ t with given := true, out := some (.Ok (.Last { start := 0#usize, «end» := t.len })) },
      { t with given := true, out := none }, ?_, ?_⟩
    · simp [tailParser, layout.Tail.Insts.Fictionet_codecParseParseSpanFlaw.end, hg]
    · rw [eq_spanOf { start := 0#usize, «end» := t.len } ⟨0, l.length⟩ ⟨Nat.zero_le _, h⟩
        (by simp) (by simp [hlen])]
      rfl
  · have hl : Usize.max < l.length := by omega
    obtain ⟨b, rest, hbr⟩ : ∃ b rest, l.drop Usize.max = b :: rest := by
      cases hd : l.drop Usize.max with
      | nil => rw [List.drop_eq_nil_iff] at hd; omega
      | cons b rest => exact ⟨b, rest, rfl⟩
    have hsplit : l = l.take Usize.max ++ b :: rest := by
      rw [← hbr, List.take_append_drop]
    have hrest : l.drop (Usize.max + 1) = rest := by
      rw [← List.drop_drop, hbr]
      rfl
    obtain ⟨t, hf, hg, ho, hlen⟩ := tail_feed { len := 0#usize, given := false, out := none }
      (l.take Usize.max) rfl (by simp)
    simp only [List.length_take, Nat.min_eq_left (Nat.le_of_lt hl)] at hlen
    have hlong := tail_byte_long t b hg (by simpa using hlen)
    have hfeed := feed_stop_after (·.given)
      (byteMeaning layout.Tail.Insts.Fictionet_codecParseBytewise) _ t _ rest b hf hg
      (by rw [hlong])
    rw [← hsplit, hlong] at hfeed
    simp only [tailReads, h, ↓reduceDIte, Parser.MeetsAt]
    refine ⟨by omega, _, { t with given := true, out := none },
      by rw [tail_feed_eq, hfeed, hrest], by rw [tail_full], ?_⟩
    simp [tailParser, layout.Tail.Insts.Fictionet_coreSourceResultFedSpanFlaw.next,
      core.option.Option.take]

#print axioms tail_reads

/-- After a first `end`, `Tail` has given its value; ending it again is fine
and changes nothing. (`Tail` completes its value when the input ends, so it
can only be `Seq`'s second part.) -/
theorem tail_ends_again : tailParser.EndsAgain := by
  intro s s2 h
  simp only [tailParser, layout.Tail.Insts.Fictionet_codecParseParseSpanFlaw.end] at h ⊢
  split at h
  · simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    simp [*]
  · simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    simp

end CodecMeaning
