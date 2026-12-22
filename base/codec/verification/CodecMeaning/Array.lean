module

public import CodecMeaning
public import Proofs
import all FictionetCodec.Groups.parse_ReadArray_Insts_Fictionet_codecParseBytewise_byte
import all FictionetCodec.Groups.parse_ReadArray_Insts_Fictionet_codecParseBytewise_full
import all FictionetCodec.Groups.parse_ReadArray_Insts_Fictionet_codecParseParseArrayU8NCut_end
import all FictionetCodec.Groups.parse_ReadArray_Insts_Fictionet_codecParseParseArrayU8NCut_next
import all FictionetCodec.Groups.parse_ReadArray_Insts_Fictionet_codecParseParseArrayU8NCut_reset
import all FictionetCodec.Groups.parse_ReadArray_new

@[expose] public section

/-! # `ReadArray`: a fixed count of bytes

`ReadArray<N>` reads the first `N` bytes as they are. With fewer, it takes
them all and wants more; ending then refuses, unless no byte came. -/

open Aeneas Aeneas.Std Result
open fictionet_codec CodecInputProofs Library Wire

namespace CodecMeaning

variable (N : Usize)

theorem array_new :
    parse.ReadArray.new N = ok
      { held := Array.repeat N 0#u8, «have» := 0#usize, given := false, out := none } := by rfl

/-- The translated `ReadArray<N>`. -/
def arrayParser : Parser (parse.ReadArray N) (Array U8 N) error.Cut where
  bytes := parse.ReadArray.Insts.Fictionet_codecParseBytewise N
  next := parse.ReadArray.Insts.Fictionet_codecParseParseArrayU8NCut.next
  stop := parse.ReadArray.Insts.Fictionet_codecParseParseArrayU8NCut.end

/-- What `ReadArray<N>` reads: the first `N` bytes. -/
def arrayReads (l : Bytes) : Verdict (Array U8 N) error.Cut :=
  if h : N.val ≤ l.length then
    .last (Array.from (l.take N.val) (by rw [List.length_take]; omega)) N.val
  else .short (if l = [] then .nothing else .refuse ())

theorem array_full (s : parse.ReadArray N) :
    (arrayParser N).full s = (s.given || decide (s.have.val ≥ N.val)) := by
  apply fullMeaning_of_eq
  simp only [arrayParser, parse.ReadArray.Insts.Fictionet_codecParseBytewise,
    parse.ReadArray.Insts.Fictionet_codecParseBytewise.full]
  cases s.given <;> simp

theorem set_after (pre : List U8) (b : U8) (k : Nat) :
    (pre ++ List.replicate (k + 1) 0#u8).set pre.length b =
      (pre ++ [b]) ++ List.replicate k 0#u8 := by
  induction pre with
  | nil => simp [List.replicate_succ]
  | cons x pre ih => simp [ih]

/-- One byte into a `ReadArray` that is still filling: it goes into the next
place, and the value is given when the last place is filled. -/
theorem array_step (s : parse.ReadArray N) (b : U8) (hg : s.given = false)
    (ho : s.out = none) (hk : s.have.val < N.val) :
    ∃ t, parse.ReadArray.Insts.Fictionet_codecParseBytewise.byte s b = ok t ∧
      t.held.val = s.held.val.set s.have.val b ∧ t.have.val = s.have.val + 1 ∧
      (t.have.val < N.val → t.given = false ∧ t.out = none) ∧
      (N.val ≤ t.have.val → t.given = true ∧
        t.out = some (.Ok (.Last t.held))) := by
  have hlen : s.held.val.length = N.val := s.held.property
  have hsat : (core.num.Usize.saturating_add s.have 1#usize).val = s.have.val + 1 := by
    have := usize_sat_add_val s.have 1#usize
    scalar_tac
  have hn : ¬ (s.have ≥ N) := by scalar_tac
  have hget : (Array.to_slice s.held)[s.have]? = some (s.held.val[s.have.val]'(by omega)) := by
    simp [Slice.getElem?_Usize_eq, Array.val_to_slice]
  have hset : ∀ x : Array U8 N,
      (Array.from_slice x (Slice.set_opt (Array.to_slice s.held) s.have (some b))).val =
        s.held.val.set s.have.val b := by
    intro x
    rw [Array.from_slice_val] <;> simp [Array.val_to_slice, hlen, set_opt_some]
  simp only [parse.ReadArray.Insts.Fictionet_codecParseBytewise.byte,
    parse.ReadArray.Insts.Fictionet_codecParseBytewise.full, hg, hn,
    Bool.false_eq_true, ↓reduceIte, bind_ok, lift, Array.to_slice_mut,
    core.slice.Slice.get_mut, core.slice.index.Usize.get_mut, decide_false]
  show ∃ t, (match (Array.to_slice s.held)[s.have]? with
      | none => _ | some _ => _) = ok t ∧ _
  rw [hget]
  by_cases hd : core.num.Usize.saturating_add s.have 1#usize ≥ N
  · simp only [hd, ↓reduceIte]
    exact ⟨_, rfl, hset _, hsat, fun h => by scalar_tac, fun _ => ⟨rfl, rfl⟩⟩
  · simp only [hd, ↓reduceIte]
    exact ⟨_, rfl, hset _, hsat, fun _ => ⟨rfl, ho⟩, fun h => by scalar_tac⟩

/-- A `ReadArray` that has taken the bytes `pre` and is still filling. -/
structure ArrayFilling (s : parse.ReadArray N) (pre : List U8) : Prop where
  given : s.given = false
  out : s.out = none
  have_eq : s.have.val = pre.length
  short : pre.length < N.val
  held : s.held.val = pre ++ List.replicate (N.val - pre.length) 0#u8

theorem array_feed (l : List U8) : ∀ (s : parse.ReadArray N) (pre : List U8),
    ArrayFilling N s pre →
    if pre.length + l.length < N.val then
      ∃ t, (arrayParser N).feed s l = (t, []) ∧ ArrayFilling N t (pre ++ l)
    else
      ∃ t, (arrayParser N).feed s l = (t, l.drop (N.val - pre.length)) ∧
        t.given = true ∧ t.out = some (.Ok (.Last t.held)) ∧
        t.held.val = pre ++ l.take (N.val - pre.length) := by
  induction l with
  | nil =>
    intro s pre hs
    simp only [List.length_nil, Nat.add_zero, hs.short, ↓reduceIte, List.append_nil]
    exact ⟨s, by simp [Parser.feed, feed], hs⟩
  | cons b l ih =>
    intro s pre hs
    have hfull : (arrayParser N).full s = false := by
      rw [array_full, hs.given, hs.have_eq]
      simp [hs.short]
    obtain ⟨t, hb, hth, hta, hopen, hdone⟩ :=
      array_step N s b hs.given hs.out (by rw [hs.have_eq]; exact hs.short)
    have hbyte : (arrayParser N).byte s b = t := byteMeaning_of_eq _ _ _ _ hb
    have hfeed : (arrayParser N).feed s (b :: l) = (arrayParser N).feed t l := by
      simp only [Parser.feed, feed, hfull, Bool.false_eq_true, ↓reduceIte]
      rw [hbyte]
    have hk : N.val - pre.length = (N.val - pre.length - 1) + 1 := by
      have := hs.short; omega
    have hheld : t.held.val = (pre ++ [b]) ++ List.replicate (N.val - pre.length - 1) 0#u8 := by
      rw [hth, hs.held, hs.have_eq]
      conv_lhs => rw [hk]
      rw [set_after]
    by_cases hlast : pre.length + 1 < N.val
    · have ht : ArrayFilling N t (pre ++ [b]) := by
        obtain ⟨hg, ho⟩ := hopen (by rw [hta, hs.have_eq]; exact hlast)
        refine ⟨hg, ho, by rw [hta, hs.have_eq]; simp, by simpa using hlast, ?_⟩
        rw [hheld]
        simp only [List.length_append, List.length_singleton]
        congr 2
      have hi := ih t (pre ++ [b]) ht
      rw [show (pre ++ [b]).length = pre.length + 1 by simp] at hi
      rw [hfeed]
      have hsub : N.val - (pre.length + 1) = N.val - pre.length - 1 := by omega
      have hdrop : (b :: l).drop (N.val - pre.length) = l.drop (N.val - (pre.length + 1)) := by
        rw [hk, List.drop_succ_cons, hsub]
      have htake : pre ++ (b :: l).take (N.val - pre.length) =
          pre ++ [b] ++ l.take (N.val - (pre.length + 1)) := by
        rw [hk, List.take_succ_cons, hsub]
        simp
      by_cases hc : pre.length + 1 + l.length < N.val
      · have hc' : pre.length + (b :: l).length < N.val := by simp; omega
        simp only [hc, hc', ↓reduceIte] at hi ⊢
        simpa using hi
      · have hc' : ¬ pre.length + (b :: l).length < N.val := by simp; omega
        simp only [hc, hc', ↓reduceIte] at hi ⊢
        rw [hdrop, htake]
        exact hi
    · have hN : pre.length + 1 = N.val := by have := hs.short; omega
      obtain ⟨hg, ho⟩ := hdone (by rw [hta, hs.have_eq]; omega)
      have htfull : (arrayParser N).full t = true := by rw [array_full, hg]; rfl
      have hc' : ¬ pre.length + (b :: l).length < N.val := by simp; omega
      simp only [hc', ↓reduceIte]
      rw [hfeed]
      refine ⟨t, ?_, hg, ho, ?_⟩
      · rw [show N.val - pre.length = 1 by omega]
        simp [Parser.feed, feed_full _ _ _ _ htfull]
      · rw [hheld, show N.val - pre.length = 1 by omega]
        simp

/-- `ReadArray<N>`, from its start, reads `arrayReads N`: the first `N` bytes
and nothing else. -/
theorem array_reads (s : parse.ReadArray N) (hs : parse.ReadArray.new N = ok s) :
    (arrayParser N).ReadsFrom s (arrayReads N) := by
  simp only [parse.ReadArray.new, ok.injEq] at hs
  subst hs
  refine ⟨(arrayParser N).lawfulFrom_of_lawful (array_lawful N) _, fun l => ?_⟩
  by_cases hN : N.val = 0
  · have hfull : (arrayParser N).full
        { held := Array.repeat N 0#u8, «have» := 0#usize, given := false, out := none } = true := by
      rw [array_full]; simp [hN]
    have hz : N = 0#usize := by scalar_tac
    simp only [arrayReads, hN, Nat.zero_le, ↓reduceDIte, Parser.MeetsAt, List.drop_zero]
    refine ⟨by simp, _,
      { held := Array.repeat N 0#u8, «have» := 0#usize, given := true, out := none }, by simp [Parser.feed, feed_full _ _ _ _ hfull], hfull, ?_⟩
    simp only [arrayParser, parse.ReadArray.Insts.Fictionet_codecParseParseArrayU8NCut.next,
      hz, ↓reduceIte, Bool.false_eq_true]
    congr
    apply Aeneas.Std.Array.ext
    simp [Array.repeat_val, hz]
  · have hstart : ArrayFilling N
        { held := Array.repeat N 0#u8, «have» := 0#usize, given := false, out := none } [] :=
      ⟨rfl, rfl, by simp, by simp; omega, by simp [Array.repeat_val]⟩
    have hf := array_feed N l _ [] hstart
    simp only [List.length_nil, Nat.zero_add, List.nil_append, Nat.sub_zero] at hf
    by_cases hl : l.length < N.val
    · simp only [hl, ↓reduceIte] at hf
      obtain ⟨t, hft, ht⟩ := hf
      have hnext : (arrayParser N).next t = ok (none, t) := by
        have hz : N ≠ 0#usize := by intro h; apply hN; rw [h]; rfl
        have hg := ht.given
        have ho := ht.out
        rcases t with ⟨held, hv, g, o⟩
        simp only at hg ho
        subst hg ho
        simp [arrayParser, parse.ReadArray.Insts.Fictionet_codecParseParseArrayU8NCut.next,
          hz, core.option.Option.take]
      have hshort : ¬ N.val ≤ l.length := by omega
      simp only [arrayReads, hshort, ↓reduceDIte, Parser.MeetsAt]
      refine ⟨t, hft, by rw [array_full, ht.given, ht.have_eq]; simp [hl], hnext, ?_⟩
      by_cases he : l = []
      · subst he
        have h0 : t.have = 0#usize := by have := ht.have_eq; scalar_tac
        simp only [↓reduceIte, Parser.Ends, arrayParser,
          parse.ReadArray.Insts.Fictionet_codecParseParseArrayU8NCut.end, ht.given, h0,
          Bool.false_eq_true]
        exact ⟨t, t, rfl, hnext⟩
      · have h0 : t.have ≠ 0#usize := by
          intro h; apply he; have := ht.have_eq; rw [h] at this; simp at this
          exact this
        simp only [he, ↓reduceIte, Parser.Ends, arrayParser,
          parse.ReadArray.Insts.Fictionet_codecParseParseArrayU8NCut.end, ht.given, h0,
          Bool.false_eq_true]
        exact ⟨t, rfl⟩
    · simp only [hl, ↓reduceIte] at hf
      obtain ⟨t, hft, hg, ho, hheld⟩ := hf
      have hlong : N.val ≤ l.length := by omega
      simp only [arrayReads, hlong, ↓reduceDIte, Parser.MeetsAt]
      refine ⟨by simp, t, { t with out := none }, hft, by rw [array_full, hg]; rfl, ?_⟩
      simp only [arrayParser, parse.ReadArray.Insts.Fictionet_codecParseParseArrayU8NCut.next,
        hg, ↓reduceIte, core.option.Option.take, ho]
      show ok (some (core.result.Result.Ok (parse.Fed.Last t.held)),
        ({ held := t.held, «have» := t.have, given := true, out := none } : parse.ReadArray N)) = _
      congr
      apply Aeneas.Std.Array.ext
      simp [hheld]

#print axioms array_reads

/-- `arrayParser` is the parser of `ReadArray`'s `Parse` and `Bytewise`
instances, as combinators take it. -/
theorem array_of_parse : arrayParser N =
    Parser.ofParse (parse.ReadArray.Insts.Fictionet_codecParseParseArrayU8NCut N)
      (parse.ReadArray.Insts.Fictionet_codecParseBytewise N) := rfl

/-- Ending the input never completes a `ReadArray` value. -/
theorem array_no_end_value (l : Bytes) : (arrayReads N l).NoEndValue := by
  unfold arrayReads
  split
  · trivial
  · split <;> trivial

/-- `ReadArray`'s `end` changes nothing, so ending it again is fine. -/
theorem array_ends_again : (arrayParser N).EndsAgain := by
  intro s s2 h
  simp only [arrayParser, parse.ReadArray.Insts.Fictionet_codecParseParseArrayU8NCut.end] at h ⊢
  split at h
  · simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    simp [*]
  · split at h
    · simp only [ok.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      simp [*]
    · simp at h

/-- `ReadArray`'s `reset` gives its start state. -/
theorem array_reset (s : parse.ReadArray N) :
    parse.ReadArray.Insts.Fictionet_codecParseParseArrayU8NCut.reset s = parse.ReadArray.new N :=
  by rfl

theorem array_next_none_repeat (s t : parse.ReadArray N)
    (h : (arrayParser N).next s = ok (none, t)) :
    (arrayParser N).next t = ok (none, t) := by
  rcases s with ⟨held, count, given, out⟩
  simp only [arrayParser, parse.ReadArray.Insts.Fictionet_codecParseParseArrayU8NCut.next,
    Library.option_take] at h
  split at h
  · change ok (out, (⟨held, count, given, none⟩ : parse.ReadArray N)) = ok (none, t) at h
    simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨ho, ht⟩ := h
    subst t
    subst out
    simp [arrayParser, parse.ReadArray.Insts.Fictionet_codecParseParseArrayU8NCut.next, *]
  · split at h
    · simp at h
    · change ok (out, (⟨held, count, given, none⟩ : parse.ReadArray N)) = ok (none, t) at h
      simp only [ok.injEq, Prod.mk.injEq] at h
      obtain ⟨ho, ht⟩ := h
      subst t
      subst out
      simp [arrayParser, parse.ReadArray.Insts.Fictionet_codecParseParseArrayU8NCut.next, *]

#print axioms array_new
#print axioms array_next_none_repeat

