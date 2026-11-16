import CodecMeaning.Uint
import CodecMeaning.Span
import CodecMeaning.Seq
import CodecMeaning.Repeat

/-! # `Counted`: bytes after their length

`Counted<P>` is the parser of `Prefixed<P>`. It reads a length `L` with
the length parser `P`, then takes exactly `L` more bytes and gives their
span: from `head`, the length's size, to `head + L`. A refusal from the
length passes through as a `Flaw`; a length too large for a `usize`, or a
span whose end is, refuses `Long`. With fewer bytes it takes them all and
wants more; ending then refuses `Cut` inside the bytes, and gives what the
length parser's ending gives inside the length.

The theorem takes the length parser's theorem as a hypothesis, with what
its number type's `wide` and its error's `into` compute. The closing
theorems plug in codec's `u8` and `Int` layouts. -/

open Aeneas Aeneas.Std Result
open fictionet_codec CodecInputProofs Library Wire

namespace CodecMeaning

/-- A verdict that gives one value at most, and only from at least one
byte: never `more`, never a value from no bytes, and no value from
ending. Every fixed-width number's verdict is one. -/
def Verdict.Single {α ε : Type} : Verdict α ε → Prop
  | .last _ n => 0 < n
  | .more .. => False
  | .refuse .. => True
  | .short (.value _) => False
  | .short _ => True

theorem usize_le_max (x : Usize) : x.val ≤ Usize.max := by scalar_tac

theorem usize_of_val (n : Nat) (h : n ≤ Usize.max) : (uintOf .Usize n).val = n := by
  rw [uintOf_val]
  exact Nat.mod_eq_of_lt (lt_pow_of_le_max h)

/-- What `Counted` reads, given that its length parser reads `D`, the
length's size is `head`, the number of a length value `v` is `len v`, and
a length refusal `e` becomes `flaw e`. -/
def countedReads {V C : Type} (D : Bytes → Verdict V C) (head : Nat) (len : V → Nat)
    (flaw : C → error.Flaw) (l : Bytes) : Verdict parse.Span error.Flaw :=
  match D l with
  | .last v k =>
    if len v ≤ Usize.max then
      if k + len v ≤ l.length then
        if h : head + len v ≤ Usize.max then
          .last (spanOf ⟨head, head + len v⟩ ⟨Nat.le_trans (Nat.le_add_right _ _) h, h⟩) (k + len v)
        else .refuse .Long (k + len v)
      else .short (.refuse .Cut)
    else .refuse .Long k
  | .refuse e k => .refuse (flaw e) k
  | .short (.refuse e) => .short (.refuse (flaw e))
  | .short (.refuseAfter e) => .short (.refuseAfter (flaw e))
  | .short .nothing => .short .nothing
  -- Not `Single`: no length parser of codec's gives these.
  | .short (.value _) => .short .nothing
  | .more .. => .short .nothing

section Generic

variable {S V R Em C : Type} (L : layout.Layout S V error.Flaw R Em C)
  (number : parse.Number V)

local notation "PL" =>
  layout.Prefixed.Insts.Fictionet_codecLayoutLayoutASpanFlawCountedSeqClause0_EmitterPutBytesFlaw
    L number
local notation "BC" =>
  layout.Counted.Insts.Fictionet_codecParseBytewise L.parseParseInst L.coreconvertIntoInst
    L.parseBytewiseInst number
local notation "settleC" =>
  layout.Counted.settle L.parseParseInst L.coreconvertIntoInst L.parseBytewiseInst number

/-- A length parser that has taken bytes without finishing wants more:
`next` gives nothing and leaves it as it is. -/
theorem next_open {D : Bytes → Verdict V C} {s0 : R} (hR : (layoutParser L).ReadsFrom s0 D)
    (p : Bytes) (σ : R) (h : (layoutParser L).feed s0 p = (σ, []))
    (hf : (layoutParser L).full σ = false) :
    (layoutParser L).next σ = ok (none, σ) := by
  have hm := hR.meets p
  cases hD : D p with
  | last v n =>
    rw [hD] at hm
    obtain ⟨_, s1, _, hfeed, hfull, _⟩ := hm
    rw [h] at hfeed
    rw [← (Prod.mk.inj hfeed).1, hf] at hfull
    cases hfull
  | more v n rest =>
    rw [hD] at hm
    obtain ⟨_, s1, _, hfeed, hfull, _⟩ := hm
    rw [h] at hfeed
    rw [← (Prod.mk.inj hfeed).1, hf] at hfull
    cases hfull
  | refuse e n =>
    rw [hD] at hm
    obtain ⟨_, s1, _, hfeed, hfull, _⟩ := hm
    rw [h] at hfeed
    rw [← (Prod.mk.inj hfeed).1, hf] at hfull
    cases hfull
  | short e =>
    rw [hD] at hm
    obtain ⟨s1, hfeed, _, hnext, _⟩ := hm
    rw [h] at hfeed
    rw [(Prod.mk.inj hfeed).1]
    exact hnext

/-- While the length is read, `Counted` is full when the length parser is,
at a state the length parser reaches. -/
theorem counted_full_open {s0 : R} (hL : (layoutParser L).LawfulFrom s0) (c : layout.Counted R)
    (hr : (layoutParser L).Reach s0 c.length) (hg : c.given = false) (hl : c.left = none) :
    (BC).full c = ok ((layoutParser L).full c.length) := by
  simp only [layout.Counted.Insts.Fictionet_codecParseBytewise.full, hg, hl,
    Bool.false_eq_true, ↓reduceIte, bind_ok, core.option.Option.is_none]
  exact hL.full_eq _ hr

theorem counted_settle_none (c : layout.Counted R) (t : R) (hg : c.given = false)
    (hl : c.left = none) (hn : (layoutParser L).next c.length = ok (none, t)) :
    settleC c = ok { c with length := t } := by
  simp only [layoutParser] at hn
  rcases c with ⟨len, head, count, left, given, out⟩
  simp only at hg hl hn
  subst hg hl
  simp [layout.Counted.settle, hn, core.option.Option.is_none]

theorem counted_settle_err {flaw : C → error.Flaw}
    (hi : ∀ e, L.coreconvertIntoInst.into e = ok (flaw e))
    (c : layout.Counted R) (t : R) (e : C) (hg : c.given = false)
    (hl : c.left = none) (hn : (layoutParser L).next c.length = ok (some (.Err e), t)) :
    settleC c = ok { c with length := t, given := true, out := some (.Err (flaw e)) } := by
  simp only [layoutParser] at hn
  rcases c with ⟨len, head, count, left, given, out⟩
  simp only at hg hl hn
  subst hg hl
  simp [layout.Counted.settle, hn, hi, core.option.Option.is_none]

theorem count_of_eq (w : U64) :
    parse.count_of w = ok (if w.val ≤ Usize.max then some (uintOf .Usize w.val) else none) := by
  have hmax : (UScalar.cast .U64 core.num.Usize.MAX).val = Usize.max := by
    rw [UScalar.cast_val_eq]
    apply Nat.mod_eq_of_lt
    have : core.num.Usize.MAX.val = Usize.max := by scalar_tac
    have : Usize.max < 2 ^ 64 := by
      rw [Usize.max_def, Usize.numBits_def]
      rcases System.Platform.numBits_eq with h | h <;> simp [h]
    simp only [UScalarTy.numBits]
    omega
  simp only [parse.count_of, lift, bind_ok]
  by_cases h : w.val ≤ Usize.max
  · have hle : w ≤ UScalar.cast .U64 core.num.Usize.MAX := by scalar_tac
    simp only [hle, ↓reduceIte, h]
    congr 2
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq, uintOf_val]
  · have hle : ¬ w ≤ UScalar.cast .U64 core.num.Usize.MAX := by scalar_tac
    simp [hle, h]

/-- The length is read: with a count too large for a `usize` the bytes are
refused `Long`; with count 0 the span `[head, head)` is given; otherwise
the count is kept and the bytes after are counted. -/
theorem counted_settle_last {len : V → Nat}
    (hw : ∀ v, ∃ w : U64, number.wide v = ok w ∧ w.val = len v)
    (c : layout.Counted R) (t : R) (v : V) (hg : c.given = false)
    (hl : c.left = none) (hn : (layoutParser L).next c.length = ok (some (.Ok (.Last v)), t)) :
    settleC c = ok
      (if len v ≤ Usize.max then
        if len v = 0 then
          { c with
            length := t, count := uintOf .Usize 0, left := some (uintOf .Usize 0),
            given := true,
            out := some (.Ok (.Last (spanOf ⟨c.head.val, c.head.val⟩
              ⟨usize_le_max _, usize_le_max _⟩))) }
        else
          { c with
            length := t, count := uintOf .Usize (len v), left := some (uintOf .Usize (len v)) }
      else { c with length := t, given := true, out := some (.Err .Long) }) := by
  simp only [layoutParser] at hn
  obtain ⟨w, hwv, hwl⟩ := hw v
  rcases c with ⟨len', head, count, left, given, out⟩
  simp only at hg hl hn ⊢
  subst hg hl
  rw [← hwl]
  by_cases hm : w.val ≤ Usize.max
  · by_cases h0 : w.val = 0
    · have hz0 : (uintOf .Usize 0).val = 0 := usize_of_val 0 (by scalar_tac)
      have hc := Usize.checked_add_bv_spec head (uintOf .Usize 0)
      cases hca : head.checked_add (uintOf .Usize 0) with
      | none =>
        rw [hca, hz0] at hc
        have : head.val ≤ Usize.max := by scalar_tac
        omega
      | some z =>
        rw [hca] at hc
        obtain ⟨_, hzv, _⟩ := hc
        have hs := eq_spanOf { start := head, «end» := z } ⟨head.val, head.val⟩
          ⟨usize_le_max _, usize_le_max _⟩ rfl (by simp only; rw [hzv, hz0]; simp)
        simp [layout.Counted.settle, hn, hwv, count_of_eq, h0, core.option.Option.is_none,
          lift, hz0, hca, hs]
    · have hnz : (uintOf .Usize w.val).val ≠ 0 := by rw [usize_of_val _ hm]; exact h0
      obtain ⟨k, hk⟩ : ∃ k, (uintOf .Usize w.val).val = k + 1 :=
        ⟨(uintOf .Usize w.val).val - 1, by omega⟩
      simp [layout.Counted.settle, hn, hwv, count_of_eq, hm, h0, core.option.Option.is_none, hk]
  · simp [layout.Counted.settle, hn, hwv, count_of_eq, hm, core.option.Option.is_none]

/-- The last byte is counted: the span `[head, head + count)` is given, or
refused `Long` when its end is too large for a `usize`. -/
theorem counted_settle_done (c : layout.Counted R) (hg : c.given = false)
    (hl : c.left = some (uintOf .Usize 0)) :
    settleC c = ok
      { c with
        given := true,
        out := some (if h : c.head.val + c.count.val ≤ Usize.max then
          .Ok (.Last (spanOf ⟨c.head.val, c.head.val + c.count.val⟩ ⟨Nat.le_trans (Nat.le_add_right _ _) h, h⟩))
          else .Err .Long) } := by
  have hz0 : (uintOf .Usize 0).val = 0 := usize_of_val 0 (by scalar_tac)
  rcases c with ⟨len', head, count, left, given, out⟩
  simp only at hg hl ⊢
  subst hg hl
  have hc := Usize.checked_add_bv_spec head count
  cases hca : head.checked_add count with
  | none =>
    rw [hca] at hc
    have hgt : ¬ head.val + count.val ≤ Usize.max := by scalar_tac
    simp [layout.Counted.settle, core.option.Option.is_none, hz0, lift, hca, hgt]
  | some z =>
    rw [hca] at hc
    obtain ⟨_, hzv, _⟩ := hc
    have hle : head.val + count.val ≤ Usize.max := by scalar_tac
    have hs := eq_spanOf { start := head, «end» := z } ⟨head.val, head.val + count.val⟩
      ⟨Nat.le_trans (Nat.le_add_right _ _) hle, hle⟩ rfl hzv
    simp [layout.Counted.settle, core.option.Option.is_none, hz0, lift, hca, hle, hs]

theorem ok_inj {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by
  simpa using h

theorem counted_settle_given (c : layout.Counted R) (hg : c.given = true) : settleC c = ok c := by
  simp [layout.Counted.settle, hg]

/-- `next` settles the parser, then hands over and clears what it holds. -/
theorem counted_next_eq (c t : layout.Counted R) (h : settleC c = ok t) :
    (layoutParser PL).next c = ok (t.out, { t with out := none }) := by
  simp [layoutParser, layout.Counted.Insts.Fictionet_coreSourceResultFedSpanFlaw.next, h,
    core.option.Option.take]

/-- A byte into the length: the length parser takes it, then the parser
settles. -/
theorem counted_byte_open {s0 : R} (hL : (layoutParser L).LawfulFrom s0) (c : layout.Counted R)
    (hr : (layoutParser L).Reach s0 c.length) (b : U8) (hg : c.given = false)
    (hl : c.left = none) (hf : (layoutParser L).full c.length = false) :
    (BC).byte c b = settleC { c with length := (layoutParser L).byte c.length b } := by
  have hfull : layout.Counted.Insts.Fictionet_codecParseBytewise.full L.parseParseInst
      L.coreconvertIntoInst L.parseBytewiseInst number c = ok false := by
    have := counted_full_open L number hL c hr hg hl
    rw [hf] at this
    exact this
  have hb : L.parseBytewiseInst.byte c.length b = ok ((layoutParser L).byte c.length b) :=
    hL.byte_eq _ hr b
  rcases c with ⟨len', head, count, left, given, out⟩
  simp only at hl hfull hb ⊢
  subst hl
  simp [layout.Counted.Insts.Fictionet_codecParseBytewise.byte, hfull, hb]

variable
  (next_total : ∀ s, ∃ v,
    L.parseParseInst.fictionet_coreSourceSelfResultFedSelf_ErrorInst.next s = ok v)
  (wide_total : ∀ s, ∃ v, number.wide s = ok v)
  (into_total : ∀ e, ∃ v, L.coreconvertIntoInst.into e = ok v)

include next_total wide_total into_total in
/-- While the length parser takes bytes, the parser takes them with it: if
the length is still open it has taken them all, and once the length is
full the parser settles it and goes on from there with the bytes the
length left. -/
theorem counted_feed_length {D : Bytes → Verdict V C} {s0 : R}
    (hR : (layoutParser L).ReadsFrom s0 D) :
    ∀ (q p : Bytes) (c : layout.Counted R), c.given = false → c.left = none →
      (layoutParser L).feed s0 p = (c.length, []) → (layoutParser L).full c.length = false →
      ((layoutParser L).full ((layoutParser L).feed c.length q).1 = false →
        (layoutParser PL).feed c q =
          ({ c with length := ((layoutParser L).feed c.length q).1 }, [])) ∧
      ((layoutParser L).full ((layoutParser L).feed c.length q).1 = true →
        ∃ t, settleC { c with length := ((layoutParser L).feed c.length q).1 } = ok t ∧
          (layoutParser PL).feed c q =
            (layoutParser PL).feed t ((layoutParser L).feed c.length q).2) := by
  have hL := hR.lawful
  intro q
  induction q with
  | nil =>
    intro p c hg hl hp hf
    have h0 : (layoutParser L).feed c.length [] = (c.length, []) := rfl
    rw [h0]
    refine ⟨fun _ => rfl, fun h => ?_⟩
    rw [hf] at h
    cases h
  | cons b q ih =>
    intro p c hg hl hp hf
    have hfC : (layoutParser PL).full c = false :=
      fullMeaning_of_eq _ _ _ ((counted_full_open L number hL c (Parser.reach_of_feed _ .start hp)
        hg hl).trans (by rw [hf]))
    have hmf : (layoutParser L).feed c.length (b :: q) =
        (layoutParser L).feed ((layoutParser L).byte c.length b) q := by
      simp [Parser.feed, feed, hf]
    have hCf : (layoutParser PL).feed c (b :: q) =
        (layoutParser PL).feed ((layoutParser PL).byte c b) q := by
      simp [Parser.feed, feed, hfC]
    have hbyte := counted_byte_open L number hL c (Parser.reach_of_feed _ .start hp) b hg hl hf
    rw [hmf, hCf]
    have hp' : (layoutParser L).feed s0 (p ++ [b]) = ((layoutParser L).byte c.length b, []) := by
      simp only [Parser.feed]
      rw [feed_append _ _ _ _ _ _ hp]
      simp [feed, hf]
    by_cases hσ : (layoutParser L).full ((layoutParser L).byte c.length b) = true
    · have hσq : (layoutParser L).feed ((layoutParser L).byte c.length b) q =
          ((layoutParser L).byte c.length b, q) := feed_full _ _ _ _ hσ
      rw [hσq]
      refine ⟨fun h => by simp [hσ] at h, fun _ => ?_⟩
      obtain ⟨t, ht⟩ := counted_settle_total L number next_total wide_total into_total
        { c with length := (layoutParser L).byte c.length b }
      have hb : (layoutParser PL).byte c b = t := byteMeaning_of_eq _ _ _ _ (hbyte.trans ht)
      exact ⟨t, ht, by rw [hb]⟩
    · have hσf : (layoutParser L).full ((layoutParser L).byte c.length b) = false := by
        simpa using hσ
      have hn := next_open L hR (p ++ [b]) _ hp' hσf
      have hs := counted_settle_none L number { c with length := (layoutParser L).byte c.length b }
        _ hg hl hn
      have hb : (layoutParser PL).byte c b = { c with length := (layoutParser L).byte c.length b } :=
        byteMeaning_of_eq _ _ _ _ (hbyte.trans hs)
      rw [hb]
      exact ih (p ++ [b]) { c with length := (layoutParser L).byte c.length b } hg hl hp' hσf


theorem counted_full_given (c : layout.Counted R) (hg : c.given = true) :
    (layoutParser PL).full c = true :=
  fullMeaning_of_eq _ _ _ (by
    simp [layoutParser, layout.Counted.Insts.Fictionet_codecParseBytewise.full, hg])

/-- A parser that has given its verdict hands it over. -/
theorem counted_next_given (c : layout.Counted R) (hg : c.given = true) :
    (layoutParser PL).next c = ok (c.out, { c with out := none }) :=
  counted_next_eq L number c c (counted_settle_given L number c hg)

/-! ### The states `Counted` reaches -/

/-- The states `Counted` reaches from its start, with its length parser
starting at `s0`: a verdict was given (never a value with more to
follow); or nothing is held yet and either the length parser is at the
state some bytes leave it from `s0`, or some counted bytes are still
wanted. -/
def CountedReached (s0 : R) (c : layout.Counted R) : Prop :=
  (c.given = true ∧ ∀ v, c.out ≠ some (.Ok (.More v))) ∨
    (c.given = false ∧ c.out = none ∧
      ((c.left = none ∧ ∃ p, (layoutParser L).feed s0 p = (c.length, [])) ∨
        ∃ n : Usize, c.left = some n ∧ 0 < n.val))

/-- A length parser reading `Single` verdicts, full after bytes from its
start, gives a value or a refusal next. -/
theorem length_next_full {D : Bytes → Verdict V C} {s0 : R}
    (hR : (layoutParser L).ReadsFrom s0 D) (hD : ∀ l, (D l).Single) (p : Bytes) (σ : R)
    (h : (layoutParser L).feed s0 p = (σ, [])) (hf : (layoutParser L).full σ = true) :
    (∃ v t, (layoutParser L).next σ = ok (some (.Ok (.Last v)), t)) ∨
      ∃ e t, (layoutParser L).next σ = ok (some (.Err e), t) := by
  have hm := hR.meets p
  have hs := hD p
  cases hDp : D p with
  | last v n =>
    rw [hDp] at hm
    obtain ⟨_, s1, s2, hfeed, _, hnext⟩ := hm
    rw [h] at hfeed
    rw [(Prod.mk.inj hfeed).1]
    exact Or.inl ⟨v, s2, hnext⟩
  | more v n rest =>
    rw [hDp] at hs
    exact hs.elim
  | refuse e n =>
    rw [hDp] at hm
    obtain ⟨_, s1, s2, hfeed, _, hnext⟩ := hm
    rw [h] at hfeed
    rw [(Prod.mk.inj hfeed).1]
    exact Or.inr ⟨e, s2, hnext⟩
  | short e =>
    rw [hDp] at hm
    obtain ⟨s1, hfeed, hfull, _⟩ := hm
    rw [h] at hfeed
    rw [← (Prod.mk.inj hfeed).1, hf] at hfull
    cases hfull

/-- Settling while the length is read, at the state some bytes leave the
length parser from `s0`, stays among the states `Counted` reaches. -/
theorem counted_settle_reached {D : Bytes → Verdict V C} {len : V → Nat}
    {flaw : C → error.Flaw} {s0 : R} (hR : (layoutParser L).ReadsFrom s0 D)
    (hD : ∀ l, (D l).Single) (hw : ∀ v, ∃ w : U64, number.wide v = ok w ∧ w.val = len v)
    (hi : ∀ e, L.coreconvertIntoInst.into e = ok (flaw e)) (c : layout.Counted R)
    (hg : c.given = false) (hl : c.left = none) (ho : c.out = none) (p : Bytes)
    (hp : (layoutParser L).feed s0 p = (c.length, [])) :
    ∃ t, settleC c = ok t ∧ CountedReached L s0 t := by
  cases hf : (layoutParser L).full c.length
  · have hn := next_open L hR p _ hp hf
    refine ⟨_, counted_settle_none L number c _ hg hl hn, Or.inr ⟨hg, ho, Or.inl ⟨hl, p, hp⟩⟩⟩
  · rcases length_next_full L hR hD p _ hp hf with ⟨v, t, hn⟩ | ⟨e, t, hn⟩
    · refine ⟨_, counted_settle_last L number hw c t v hg hl hn, ?_⟩
      by_cases hm : len v ≤ Usize.max
      · by_cases hz : len v = 0
        · simp only [hz, ↓reduceIte]
          exact Or.inl ⟨rfl, by simp⟩
        · simp only [hm, hz, ↓reduceIte]
          refine Or.inr ⟨hg, ho, Or.inr ⟨_, rfl, ?_⟩⟩
          rw [usize_of_val _ hm]
          omega
      · simp only [hm, ↓reduceIte]
        exact Or.inl ⟨rfl, by simp⟩
    · exact ⟨_, counted_settle_err L number hi c t e hg hl hn, Or.inl ⟨rfl, by simp⟩⟩

/-- On the states it reaches, `Counted`'s `full` returns, and its `byte`
returns and stays among them. -/
theorem counted_reached_byte {D : Bytes → Verdict V C} {len : V → Nat}
    {flaw : C → error.Flaw} {s0 : R} (hR : (layoutParser L).ReadsFrom s0 D)
    (hD : ∀ l, (D l).Single) (hw : ∀ v, ∃ w : U64, number.wide v = ok w ∧ w.val = len v)
    (hi : ∀ e, L.coreconvertIntoInst.into e = ok (flaw e)) (c : layout.Counted R)
    (hc : CountedReached L s0 c) :
    (∃ f, (BC).full c = ok f) ∧ ∀ b, ∃ c', (BC).byte c b = ok c' ∧ CountedReached L s0 c' := by
  rcases hc with ⟨hg, hno⟩ | ⟨hg, ho, ⟨hl, p, hp⟩ | ⟨n, hl, hn⟩⟩
  · have hf : layout.Counted.Insts.Fictionet_codecParseBytewise.full L.parseParseInst
        L.coreconvertIntoInst L.parseBytewiseInst number c = ok true := by
      simp [layout.Counted.Insts.Fictionet_codecParseBytewise.full, hg]
    refine ⟨⟨true, hf⟩, fun b => ⟨c, ?_, Or.inl ⟨hg, hno⟩⟩⟩
    show layout.Counted.Insts.Fictionet_codecParseBytewise.byte L.parseParseInst
      L.coreconvertIntoInst L.parseBytewiseInst number c b = ok c
    simp [layout.Counted.Insts.Fictionet_codecParseBytewise.byte, hf]
  · have hr := Parser.reach_of_feed _ .start hp
    have hf := counted_full_open L number hR.lawful c hr hg hl
    refine ⟨⟨_, hf⟩, fun b => ?_⟩
    cases hfl : (layoutParser L).full c.length
    · have hp' : (layoutParser L).feed s0 (p ++ [b]) = ((layoutParser L).byte c.length b, []) := by
        simp only [Parser.feed]
        rw [feed_append _ _ _ _ _ _ hp]
        simp [feed, hfl]
      obtain ⟨t, ht, htr⟩ := counted_settle_reached L number hR hD hw hi
        { c with length := (layoutParser L).byte c.length b } hg hl ho (p ++ [b]) hp'
      exact ⟨t, (counted_byte_open L number hR.lawful c hr b hg hl hfl).trans ht, htr⟩
    · refine ⟨c, ?_, Or.inr ⟨hg, ho, Or.inl ⟨hl, p, hp⟩⟩⟩
      have hf' : layout.Counted.Insts.Fictionet_codecParseBytewise.full L.parseParseInst
          L.coreconvertIntoInst L.parseBytewiseInst number c = ok true := by
        rw [← hfl]; exact hf
      show layout.Counted.Insts.Fictionet_codecParseBytewise.byte L.parseParseInst
        L.coreconvertIntoInst L.parseBytewiseInst number c b = ok c
      simp [layout.Counted.Insts.Fictionet_codecParseBytewise.byte, hf']
  · have hf := counted_full_payload L number c n hg hl hn
    refine ⟨⟨false, hf⟩, fun b => ?_⟩
    let n1 := core.num.Usize.saturating_sub n 1#usize
    have hn1 : n1.val = n.val - 1 := by simp [n1, usize_sat_sub_val]
    have hb : (BC).byte c b = settleC { c with left := some n1 } := by
      show layout.Counted.Insts.Fictionet_codecParseBytewise.byte L.parseParseInst
        L.coreconvertIntoInst L.parseBytewiseInst number c b = _
      simp [layout.Counted.Insts.Fictionet_codecParseBytewise.byte, hf, hl, lift, n1]
    by_cases hpos : 0 < n1.val
    · exact ⟨_, hb.trans (counted_settle_positive L number _ n1 hg rfl hpos),
        Or.inr ⟨hg, ho, Or.inr ⟨n1, rfl, hpos⟩⟩⟩
    · have hz : n1 = uintOf .Usize 0 := by
        apply UScalar.eq_of_val_eq
        rw [usize_of_val 0 (by scalar_tac)]
        omega
      refine ⟨_, hb.trans (counted_settle_done L number { c with left := some n1 } hg
        (by rw [hz])), Or.inl ⟨rfl, ?_⟩⟩
      intro v
      split <;> simp

/-- `Counted` gives no value with more to follow from a state it reaches. -/
theorem counted_reached_more {D : Bytes → Verdict V C} {len : V → Nat}
    {flaw : C → error.Flaw} {s0 : R} (hR : (layoutParser L).ReadsFrom s0 D)
    (hD : ∀ l, (D l).Single) (hw : ∀ v, ∃ w : U64, number.wide v = ok w ∧ w.val = len v)
    (hi : ∀ e, L.coreconvertIntoInst.into e = ok (flaw e)) (c c' : layout.Counted R)
    (v : parse.Span) (hc : CountedReached L s0 c)
    (hn : (layoutParser PL).next c = ok (some (.Ok (.More v)), c')) : False := by
  rcases hc with ⟨hg, hno⟩ | ⟨hg, ho, ⟨hl, p, hp⟩ | ⟨n, hl, hpos⟩⟩
  · rw [counted_next_given L number c hg] at hn
    simp only [ok.injEq, Prod.mk.injEq] at hn
    exact hno v hn.1
  · obtain ⟨t, ht, htr⟩ := counted_settle_reached L number hR hD hw hi c hg hl ho p hp
    rw [counted_next_eq L number c t ht] at hn
    simp only [ok.injEq, Prod.mk.injEq] at hn
    rcases htr with ⟨_, htno⟩ | ⟨_, hto, _⟩
    · exact htno v hn.1
    · rw [hto] at hn
      cases hn.1
  · rw [counted_next_eq L number c c (counted_settle_positive L number c n hg hl hpos), ho] at hn
    simp at hn

/-- `Counted` keeps the laws on every state it reaches, when its length
parser reads `Single` verdicts from `s0`. -/
theorem counted_lawful_from {D : Bytes → Verdict V C} {len : V → Nat}
    {flaw : C → error.Flaw} {s0 : R} (hR : (layoutParser L).ReadsFrom s0 D)
    (hD : ∀ l, (D l).Single) (hw : ∀ v, ∃ w : U64, number.wide v = ok w ∧ w.val = len v)
    (hi : ∀ e, L.coreconvertIntoInst.into e = ok (flaw e)) (c0 : layout.Counted R)
    (hc0 : CountedReached L s0 c0) : (layoutParser PL).LawfulFrom c0 := by
  apply Parser.lawfulFrom_of_inv _ (CountedReached L s0) hc0
  · intro c b hc
    obtain ⟨c', hb, hc'⟩ := (counted_reached_byte L number hR hD hw hi c hc).2 b
    change CountedReached L s0 (byteMeaning (BC) c b)
    rw [byteMeaning_of_eq _ _ _ _ hb]
    exact hc'
  · intro c c' v hc hn
    exact (counted_reached_more L number hR hD hw hi c c' v hc hn).elim
  · intro c hc
    obtain ⟨f, hf⟩ := (counted_reached_byte L number hR hD hw hi c hc).1
    change _ = ok (fullMeaning (BC) c)
    rw [fullMeaning_of_eq _ _ _ hf]
    exact hf
  · intro c hc b
    obtain ⟨c', hb, _⟩ := (counted_reached_byte L number hR hD hw hi c hc).2 b
    change _ = ok (byteMeaning (BC) c b)
    rw [byteMeaning_of_eq _ _ _ _ hb]
    exact hb
  · intro c hc _ r
    exact counted_run_eq_byte L number c (counted_reached_byte L number hR hD hw hi c hc).1 r

/-- `Counted`, from `Prefixed`'s parser, reads `countedReads D head len
flaw`: given that its length parser, from its start `s0`, reads `D`, a
`Single` verdict; that a length value `v` is the number `len v` and a
length refusal `e` becomes `flaw e`; and that the length's size is
`head`. -/
theorem counted_reads {D : Bytes → Verdict V C} {len : V → Nat} {flaw : C → error.Flaw}
    (s0 : R) (hpar : L.parser = ok s0) (hR : (layoutParser L).ReadsFrom s0 D)
    (hD : ∀ l, (D l).Single)
    (hnext : ∀ t, ∃ v, (layoutParser L).next t = ok v)
    (hw : ∀ v, ∃ w : U64, number.wide v = ok w ∧ w.val = len v)
    (hi : ∀ e, L.coreconvertIntoInst.into e = ok (flaw e))
    (head : Usize) (hh : ∃ e, L.EMPTY = ok e ∧ L.size e = ok head)
    (s : layout.Counted R) (hs : (PL).parser = ok s) :
    (layoutParser PL).ReadsFrom s (countedReads D head.val len flaw) := by
  obtain ⟨e0, he, hsz⟩ := hh
  simp only [layout.Prefixed.Insts.Fictionet_codecLayoutLayoutASpanFlawCountedSeqClause0_EmitterPutBytesFlaw.parser,
    hpar, he, hsz, bind_ok, ok.injEq] at hs
  subst hs
  have hL := hR.lawful
  have next_total : ∀ s, ∃ v,
      L.parseParseInst.fictionet_coreSourceSelfResultFedSelf_ErrorInst.next s = ok v := hnext
  have wide_total : ∀ v, ∃ w, number.wide v = ok w := fun v => by
    obtain ⟨w, hw', _⟩ := hw v
    exact ⟨w, hw'⟩
  have into_total : ∀ e, ∃ f, L.coreconvertIntoInst.into e = ok f := fun e => ⟨_, hi e⟩
  refine ⟨counted_lawful_from L number hR hD hw hi _ (Or.inr ⟨rfl, rfl, Or.inl ⟨rfl, [], rfl⟩⟩),
    fun l => ?_⟩
  -- The parser at the start.
  let c0 : layout.Counted R :=
    { length := s0, head := head, count := 0#usize, left := none, given := false, out := none }
  show (layoutParser PL).MeetsAt c0 l (countedReads D head.val len flaw l)
  have hm := hR.meets l
  have hDl := hD l
  by_cases h0 : (layoutParser L).full s0 = true
  · -- The length parser is full at once: it gives its verdict on no bytes.
    have hCfull : (layoutParser PL).full c0 = true :=
      fullMeaning_of_eq _ _ _
        ((counted_full_open L number hL c0 .start rfl rfl).trans (by simp [c0, h0]))
    have hCfeed : (layoutParser PL).feed c0 l = (c0, l) := feed_full _ _ _ _ hCfull
    have hmfeed : (layoutParser L).feed s0 l = (s0, l) := feed_full _ _ _ _ h0
    cases hDv : D l with
    | last v n =>
      rw [hDv] at hm hDl
      obtain ⟨hn, s1, s2, hf, -, -⟩ := hm
      rw [hmfeed] at hf
      have := congrArg List.length (Prod.mk.inj hf).2
      simp only [List.length_drop] at this
      simp only [Verdict.Single] at hDl
      omega
    | more v n rest =>
      rw [hDv] at hDl
      simp [Verdict.Single] at hDl
    | refuse e n =>
      rw [hDv] at hm
      obtain ⟨hn, s1, s2, hf, -, hnext1⟩ := hm
      rw [hmfeed] at hf
      have hs1 := (Prod.mk.inj hf).1
      have hl := congrArg List.length (Prod.mk.inj hf).2
      simp only [List.length_drop] at hl
      have hn0 : n = 0 := by omega
      subst hs1 hn0
      have hset := counted_settle_err L number hi c0 s2 e rfl rfl hnext1
      simp only [countedReads, hDv, Parser.MeetsAt, List.drop_zero]
      exact ⟨hn, c0, _, hCfeed, hCfull, by rw [counted_next_eq L number _ _ hset]⟩
    | short en =>
      rw [hDv] at hm
      obtain ⟨s1, hf, hfull1, -, -⟩ := hm
      rw [hmfeed] at hf
      rw [← (Prod.mk.inj hf).1, h0] at hfull1
      cases hfull1
  · have h0' : (layoutParser L).full s0 = false := by simpa using h0
    have hph := counted_feed_length L number next_total wide_total into_total hR l [] c0 rfl rfl
      rfl h0'
    cases hDv : D l with
    | more v n rest =>
      rw [hDv] at hDl
      simp [Verdict.Single] at hDl
    | short en =>
      rw [hDv] at hm
      obtain ⟨s1, hf, hfull1, hnext1, hends⟩ := hm
      have hf' : (layoutParser L).feed c0.length l = (s1, []) := hf
      rw [hf'] at hph
      simp only at hph
      have hC := hph.1 hfull1
      let c1 : layout.Counted R := { c0 with length := s1 }
      have hc1full : (layoutParser PL).full c1 = false :=
        fullMeaning_of_eq _ _ _ ((counted_full_open L number hL c1
          (Parser.reach_of_feed _ .start hf') rfl rfl).trans (by rw [hfull1]))
      have hc1next : (layoutParser PL).next c1 = ok (none, c1) := by
        rw [counted_next_eq L number _ _ (counted_settle_none L number c1 s1 rfl rfl hnext1)]
      cases en with
      | value v =>
        rw [hDv] at hDl
        simp [Verdict.Single] at hDl
      | nothing =>
        simp only [countedReads, hDv, Parser.MeetsAt]
        refine ⟨c1, hC, hc1full, hc1next, ?_⟩
        obtain ⟨s2, s3, hstop, hnext2⟩ := hends
        simp only [layoutParser] at hstop
        have hA : (layoutParser PL).stop c1 = ok (.Ok (), { c1 with length := s2 }) := by
          simp [layoutParser, layout.Counted.Insts.Fictionet_codecParseParseSpanFlaw.end, c1, c0,
            hstop, core.option.Option.is_some, core.result.Result.map_err]
        exact ⟨_, _, hA, counted_next_eq L number _ _
          (counted_settle_none L number { c1 with length := s2 } s3 rfl rfl hnext2)⟩
      | refuse e =>
        simp only [countedReads, hDv, Parser.MeetsAt]
        refine ⟨c1, hC, hc1full, hc1next, ?_⟩
        obtain ⟨s2, hstop⟩ := hends
        simp only [layoutParser] at hstop
        refine ⟨{ c1 with length := s2 }, ?_⟩
        simp [layoutParser, layout.Counted.Insts.Fictionet_codecParseParseSpanFlaw.end, c1, c0,
            hstop, core.option.Option.is_some, core.result.Result.map_err,
            layout.ParseCountedSpanFlaw.end.closure.Insts.CoreOpsFunctionFnOnceTupleClause0_ErrorFlaw.call_once,
          hi]
      | refuseAfter e =>
        simp only [countedReads, hDv, Parser.MeetsAt]
        refine ⟨c1, hC, hc1full, hc1next, ?_⟩
        obtain ⟨s2, s3, hstop, hnext2⟩ := hends
        simp only [layoutParser] at hstop
        have hA : (layoutParser PL).stop c1 = ok (.Ok (), { c1 with length := s2 }) := by
          simp [layoutParser, layout.Counted.Insts.Fictionet_codecParseParseSpanFlaw.end, c1, c0,
            hstop, core.option.Option.is_some, core.result.Result.map_err]
        exact ⟨_, _, hA, counted_next_eq L number _ _
          (counted_settle_err L number hi { c1 with length := s2 } s3 e rfl rfl hnext2)⟩
    | refuse e k =>
      rw [hDv] at hm
      obtain ⟨hk, s1, s2, hf, hfull1, hnext1⟩ := hm
      have hf' : (layoutParser L).feed c0.length l = (s1, l.drop k) := hf
      rw [hf'] at hph
      simp only at hph
      obtain ⟨t, ht, hCf⟩ := hph.2 hfull1
      have hset := counted_settle_err L number hi { c0 with length := s1 } s2 e rfl rfl hnext1
      have htv := ok_inj (ht.symm.trans hset)
      have htg : t.given = true := by rw [htv]
      have htfull := counted_full_given L number t htg
      simp only [countedReads, hDv, Parser.MeetsAt]
      refine ⟨hk, t, { t with out := none }, by rw [hCf]; exact feed_full _ _ _ _ htfull, htfull, ?_⟩
      rw [counted_next_given L number t htg, htv]
    | last v k =>
      rw [hDv] at hm hDl
      obtain ⟨hk, s1, s2, hf, hfull1, hnext1⟩ := hm
      have hf' : (layoutParser L).feed c0.length l = (s1, l.drop k) := hf
      rw [hf'] at hph
      simp only at hph
      obtain ⟨t, ht, hCf⟩ := hph.2 hfull1
      have hset := counted_settle_last L number hw { c0 with length := s1 } s2 v rfl rfl hnext1
      have htv := ok_inj (ht.symm.trans hset)
      by_cases hmax : len v ≤ Usize.max
      · by_cases hz : len v = 0
        · simp only [hz, Nat.zero_le, ↓reduceIte] at htv
          have htg : t.given = true := by rw [htv]
          have htfull := counted_full_given L number t htg
          have hhead : head.val ≤ Usize.max := by scalar_tac
          simp only [countedReads, hDv, hz, Nat.zero_le, Nat.add_zero, hk, hhead, ↓reduceIte,
           ↓reduceDIte,
            Parser.MeetsAt]
          refine ⟨trivial, t, { t with out := none }, by rw [hCf]; exact feed_full _ _ _ _ htfull, htfull, ?_⟩
          rw [counted_next_given L number t htg, htv]
        · simp only [hmax, hz, ↓reduceIte] at htv
          have hcnt : (uintOf .Usize (len v)).val = len v := usize_of_val _ hmax
          have hpos : (uintOf .Usize (len v)).val > 0 := by omega
          have htg : t.given = false := by rw [htv]
          have htl : t.left = some (uintOf .Usize (len v)) := by rw [htv]
          have hth : t.head = head := by rw [htv]
          have htc : t.count = uintOf .Usize (len v) := by rw [htv]
          have hto : t.out = none := by rw [htv]
          by_cases hlong : k + len v ≤ l.length
          · -- The bytes are all there: count them and give the span.
            have hA : ((l.drop k).take (len v)).length = len v := by
              simp only [List.length_take, List.length_drop]
              omega
            obtain ⟨t', hfA, hset'⟩ := counted_feed_payload L number t (uintOf .Usize (len v))
              (uintOf .Usize (len v)) ((l.drop k).take (len v)) htg htl hpos (by rw [hcnt, hA])
              le_rfl
            have hsub : core.num.Usize.saturating_sub (uintOf .Usize (len v))
                (uintOf .Usize (len v)) = uintOf .Usize 0 := by
              apply UScalar.eq_of_val_eq
              rw [usize_sat_sub_val, usize_of_val 0 (by scalar_tac)]
              simp
            rw [hsub, counted_settle_done L number { t with left := some (uintOf .Usize 0) } htg rfl] at hset'
            have ht'v := (ok_inj hset').symm
            have ht'g : t'.given = true := by rw [ht'v]
            have ht'o : t'.out = some (if h : head.val + len v ≤ Usize.max then
                .Ok (.Last (spanOf ⟨head.val, head.val + len v⟩ ⟨Nat.le_trans (Nat.le_add_right _ _) h, h⟩)) else .Err .Long) := by
              rw [ht'v]
              simp only [hth, htc, hcnt]
            have ht'full := counted_full_given L number t' ht'g
            have hfeed : (layoutParser PL).feed c0 l = (t', l.drop (k + len v)) := by
              have hfA' : (layoutParser PL).feed t ((l.drop k).take (len v)) = (t', []) := hfA
              rw [hCf, ← List.take_append_drop (len v) (l.drop k)]
              simp only [Parser.feed] at hfA' ⊢
              rw [feed_append _ _ _ _ _ _ hfA', feed_full _ _ _ _ ht'full, List.drop_drop,
                Nat.add_comm]
            have hnext' := counted_next_given L number t' ht'g
            rw [ht'o] at hnext'
            by_cases hend : head.val + len v ≤ Usize.max
            · simp only [countedReads, hDv, hmax, hlong, hend, ↓reduceIte, ↓reduceDIte, Parser.MeetsAt]
              simp only [hend, ↓reduceDIte] at hnext'
              exact ⟨trivial, t', _, hfeed, ht'full, hnext'⟩
            · simp only [countedReads, hDv, hmax, hlong, hend, ↓reduceIte, ↓reduceDIte, Parser.MeetsAt]
              simp only [hend, ↓reduceDIte] at hnext'
              exact ⟨trivial, t', _, hfeed, ht'full, hnext'⟩
          · -- Fewer bytes than the length says: take them all and want more.
            have hrest : (l.drop k).length < len v := by simp only [List.length_drop]; omega
            have hnv : (uintOf .Usize (l.drop k).length).val = (l.drop k).length :=
              usize_of_val _ (by omega)
            obtain ⟨t', hfR, hset'⟩ := counted_feed_payload L number t (uintOf .Usize (len v))
              (uintOf .Usize (l.drop k).length) (l.drop k) htg htl hpos hnv (by omega)
            have hleft : (core.num.Usize.saturating_sub (uintOf .Usize (len v))
                (uintOf .Usize (l.drop k).length)).val > 0 := by
              rw [usize_sat_sub_val, hnv, hcnt]
              omega
            rw [counted_settle_positive L number { t with left := some (core.num.Usize.saturating_sub
              (uintOf .Usize (len v)) (uintOf .Usize (l.drop k).length)) } _ htg rfl hleft] at hset'
            have ht'v := (ok_inj hset').symm
            have ht'g : t'.given = false := by rw [ht'v]; exact htg
            have ht'l : t'.left = some (core.num.Usize.saturating_sub (uintOf .Usize (len v))
                (uintOf .Usize (l.drop k).length)) := by rw [ht'v]
            have ht'o : t'.out = none := by rw [ht'v]; exact hto
            simp only [countedReads, hDv, hmax, hlong, ↓reduceIte, Parser.MeetsAt]
            refine ⟨t', by rw [hCf]; exact hfR,
              fullMeaning_of_eq _ _ _ (counted_full_payload L number _ _ ht'g ht'l hleft), ?_, ?_⟩
            · rw [counted_next_eq L number _ _ (counted_settle_positive L number _ _ ht'g ht'l hleft),
                ht'o]
              rcases t' with ⟨a1, a2, a3, a4, a5, a6⟩
              simp only at ht'o
              subst ht'o
              rfl
            · refine ⟨t', ?_⟩
              simp [layoutParser, layout.Counted.Insts.Fictionet_codecParseParseSpanFlaw.end, ht'g,
                ht'l, core.option.Option.is_some]
      · simp only [hmax, ↓reduceIte] at htv
        have htg : t.given = true := by rw [htv]
        have htfull := counted_full_given L number t htg
        simp only [countedReads, hDv, hmax, ↓reduceIte, Parser.MeetsAt]
        refine ⟨hk, t, { t with out := none }, by rw [hCf]; exact feed_full _ _ _ _ htfull, htfull, ?_⟩
        rw [counted_next_given L number t htg, htv]

end Generic

/-! ## The prefixed layouts codec has -/

/-- A fixed-width number's refusals as flaws: `Large` is `Long`, `Cut` is
`Cut`. -/
def uintFlaw : parse.UintError → error.Flaw
  | .Large => .Long
  | .Cut => .Cut

/-- A fixed-width number's verdict gives one value at most, from at least
one byte. -/
theorem uint_single {T : Type} (N : Usize) (wire : Bytes → Nat) (max : Nat) (ofNat : Nat → T)
    (l : Bytes) : (uintReads N wire max ofNat l).Single := by
  unfold uintReads
  by_cases hbad : N.val = 0 ∨ 8 < N.val
  · simp [hbad, Verdict.Single]
  · simp only [hbad, ↓reduceIte]
    split
    · split
      · simp only [Verdict.Single]; omega
      · simp only [Verdict.Single]
    · split <;> simp [Verdict.Single]

/-- A `Uint`'s `next` always returns. -/
theorem uint_next_total {E T : Type} (N : Usize) (t : parse.Uint E T N) :
    ∃ v, parse.Uint.Insts.Fictionet_coreSourceResultFedUintError.next t = ok v := by
  unfold parse.Uint.Insts.Fictionet_coreSourceResultFedUintError.next
  repeat' first | exact ⟨_, rfl⟩ | split

/-- `Prefixed<u8>` reads a one-byte length `L`, then `L` bytes, and gives
their span `[1, 1 + L)`. -/
theorem prefixed_u8_reads (s : layout.Counted (parse.Uint parse.Be U8 1#usize))
    (hs : (layout.Prefixed.Insts.Fictionet_codecLayoutLayoutASpanFlawCountedSeqClause0_EmitterPutBytesFlaw
      U8.Insts.Fictionet_codecLayoutLayoutAU8FlawUintBeU81PutUintBe1UintError
      U8.Insts.Fictionet_codecParseNumber).parser = ok s) :
    (layoutParser
      (layout.Prefixed.Insts.Fictionet_codecLayoutLayoutASpanFlawCountedSeqClause0_EmitterPutBytesFlaw
        U8.Insts.Fictionet_codecLayoutLayoutAU8FlawUintBeU81PutUintBe1UintError
        U8.Insts.Fictionet_codecParseNumber)).ReadsFrom s
      (countedReads (uintReads 1#usize beNat 255 (uintOf .U8)) 1 (fun v => v.val) uintFlaw) := by
  have hpar : U8.Insts.Fictionet_codecLayoutLayoutAU8FlawUintBeU81PutUintBe1UintError.parser =
      ok { so_far := 0#u64, «have» := 0#usize, given := false, out := none, kind := () } := rfl
  exact counted_reads _ _ _ hpar (u8_reads _ hpar).reads_from (uint_single _ _ _ _)
    (fun t => uint_next_total _ t) (fun v => ⟨_, rfl, by simp⟩) (fun e => by cases e <;> rfl)
    1#usize ⟨_, rfl, rfl⟩ s hs

/-- `Prefixed<Int<u16, Be>>` reads a two-byte big-endian length `L`, then
`L` bytes, and gives their span `[2, 2 + L)`. -/
theorem prefixed_u16_be_reads (s : layout.Counted (parse.Uint parse.Be U16 2#usize))
    (hs : (layout.Prefixed.Insts.Fictionet_codecLayoutLayoutASpanFlawCountedSeqClause0_EmitterPutBytesFlaw
      (layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError
        parse.Be.Insts.Fictionet_codecParseEndian)
      U16.Insts.Fictionet_codecParseNumber).parser = ok s) :
    (layoutParser
      (layout.Prefixed.Insts.Fictionet_codecLayoutLayoutASpanFlawCountedSeqClause0_EmitterPutBytesFlaw
        (layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError
          parse.Be.Insts.Fictionet_codecParseEndian)
        U16.Insts.Fictionet_codecParseNumber)).ReadsFrom s
      (countedReads (uintReads 2#usize beNat 65535 (uintOf .U16)) 2 (fun v => v.val) uintFlaw) := by
  have hpar : (layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError
        parse.Be.Insts.Fictionet_codecParseEndian).parser =
      ok { so_far := 0#u64, «have» := 0#usize, given := false, out := none, kind := () } := rfl
  exact counted_reads _ _ _ hpar (u16_be_reads _ hpar).reads_from (uint_single _ _ _ _)
    (fun t => uint_next_total _ t) (fun v => ⟨_, rfl, by simp⟩) (fun e => by cases e <;> rfl)
    2#usize ⟨_, rfl, rfl⟩ s hs

#print axioms counted_lawful_from
#print axioms counted_reads
#print axioms prefixed_u8_reads
#print axioms prefixed_u16_be_reads

/-! ## `Counted` as a part of `Seq` and `Repeat` -/

/-- Ending the input never completes a `Counted` value, whatever its length
parser reads. -/
theorem counted_no_end_value {V C : Type} (D : Bytes → Verdict V C) (head : Nat) (len : V → Nat)
    (flaw : C → error.Flaw) (l : Bytes) : (countedReads D head len flaw l).NoEndValue := by
  unfold countedReads
  split
  · split
    · split
      · split <;> trivial
      · trivial
    · trivial
  all_goals trivial

section Parts

variable {S V R Em C : Type} (L : layout.Layout S V error.Flaw R Em C)
  (number : parse.Number V)

local notation "PL" =>
  layout.Prefixed.Insts.Fictionet_codecLayoutLayoutASpanFlawCountedSeqClause0_EmitterPutBytesFlaw
    L number

/-- `Counted`'s `settle` never changes where the bytes start. -/
theorem counted_settle_head (c t : layout.Counted R)
    (h : layout.Counted.settle L.parseParseInst L.coreconvertIntoInst L.parseBytewiseInst number c =
      ok t) : t.head = c.head := by
  unfold layout.Counted.settle at h
  split at h
  · simp only [ok.injEq] at h
    rw [← h]
  · obtain ⟨⟨t1, i, o, b1, o1⟩, _, h⟩ := bind_eq_ok h
    simp only [uncurry_apply_pair] at h
    split at h
    · simp only [ok.injEq] at h
      rw [← h]
    · obtain ⟨b2, _, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨o2, _, h⟩ := bind_eq_ok h
        split at h <;> (simp only [ok.injEq] at h; rw [← h])
      · simp only [ok.injEq] at h
        rw [← h]

/-- `Counted`'s `end` keeps `EndsAgain` when its length parser does. -/
theorem counted_ends_again (againL : (layoutParser L).EndsAgain) :
    (layoutParser PL).EndsAgain := by
  intro c c2 h
  simp only [layoutParser, layout.Counted.Insts.Fictionet_codecParseParseSpanFlaw.end] at h ⊢
  split at h
  · simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    simp [*]
  · split at h
    · simp at h
    · rename_i hl
      have hl' : c.left = none := by
        revert hl
        cases c.left <;> simp [core.option.Option.is_some]
      obtain ⟨⟨r, t⟩, hr, h⟩ := bind_eq_ok h
      obtain ⟨r1, hr1, h⟩ := bind_eq_ok h
      simp only [ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hro : r = .Ok () := by
        revert hr1
        rcases r with u | e
        · intro _; rfl
        · intro hr1
          try simp only [core.result.Result.map_err] at hr1
          obtain ⟨m, _, hm⟩ := bind_eq_ok hr1
          simp at hm
      subst hro
      have := againL c.length t (by simpa [layoutParser] using hr)
      simp only [layoutParser] at this
      simp [*, core.result.Result.map_err]

/-- A `Counted` keeps where its bytes start, and with a length parser whose
`reset` gives its start state, its `reset` gives its start state on every
state that starts its bytes there. So `Counted` can be the part of a
`Repeat`. -/
theorem counted_keeps (s0 : R) (hpar : L.parser = ok s0)
    (hr : ∀ t, L.parseParseInst.reset t = ok s0) (s : layout.Counted R)
    (hs : (PL).parser = ok s) :
    Keeps (PL).parseParseInst (PL).parseBytewiseInst s (fun c => c.head = s.head) where
  start := rfl
  byte := by
    intro c b hc
    have key : ∀ t, layout.Counted.Insts.Fictionet_codecParseBytewise.byte L.parseParseInst
        L.coreconvertIntoInst L.parseBytewiseInst number c b = ok t → t.head = c.head := by
      intro t hb
      unfold layout.Counted.Insts.Fictionet_codecParseBytewise.byte at hb
      obtain ⟨f, _, hb⟩ := bind_eq_ok hb
      split at hb
      · simp only [ok.injEq] at hb
        rw [← hb]
      · obtain ⟨⟨t1, o⟩, _, hb⟩ := bind_eq_ok hb
        simp only [uncurry_apply_pair] at hb
        have := counted_settle_head L number _ t hb
        exact this
    show (byteMeaning _ c b).head = s.head
    unfold byteMeaning
    split
    · rename_i t ht
      rw [key t (Result.match.isOk.mp ht), hc]
    · exact hc
  next := by
    intro c o t hc h
    have h' : layout.Counted.Insts.Fictionet_coreSourceResultFedSpanFlaw.next L.parseParseInst
        L.coreconvertIntoInst L.parseBytewiseInst number c = ok (o, t) := h
    unfold layout.Counted.Insts.Fictionet_coreSourceResultFedSpanFlaw.next at h'
    obtain ⟨c1, hc1, h'⟩ := bind_eq_ok h'
    have ht : t.head = c1.head := by
      revert h'
      cases c1.out <;> simp [core.option.Option.take] <;> rintro _ rfl <;> rfl
    rw [ht, counted_settle_head L number _ _ hc1, hc]
  reset := by
    intro c hc
    have hs' := hs
    simp only [layout.Prefixed.Insts.Fictionet_codecLayoutLayoutASpanFlawCountedSeqClause0_EmitterPutBytesFlaw.parser,
      hpar, bind_ok] at hs'
    obtain ⟨e0, _, hs'⟩ := bind_eq_ok hs'
    obtain ⟨h0, _, hs'⟩ := bind_eq_ok hs'
    simp only [ok.injEq] at hs'
    subst hs'
    show layout.Counted.Insts.Fictionet_codecParseParseSpanFlaw.reset L.parseParseInst
      L.coreconvertIntoInst L.parseBytewiseInst number c = _
    simp only [layout.Counted.Insts.Fictionet_codecParseParseSpanFlaw.reset, hr, bind_ok]
    cases c
    simp_all

end Parts

section Examples

local notation "P8" =>
  layout.Prefixed.Insts.Fictionet_codecLayoutLayoutASpanFlawCountedSeqClause0_EmitterPutBytesFlaw
    U8.Insts.Fictionet_codecLayoutLayoutAU8FlawUintBeU81PutUintBe1UintError
    U8.Insts.Fictionet_codecParseNumber
local notation "P16" =>
  layout.Prefixed.Insts.Fictionet_codecLayoutLayoutASpanFlawCountedSeqClause0_EmitterPutBytesFlaw
    (layout.IntU16E.Insts.Fictionet_codecLayoutLayoutAU16FlawUintEU162PutUintE2UintError
      parse.Be.Insts.Fictionet_codecParseEndian)
    U16.Insts.Fictionet_codecParseNumber

/-- A one-byte-length string, then a two-byte-length string. -/
example (a0 : layout.Counted (parse.Uint parse.Be U8 1#usize)) (ha : (P8).parser = ok a0)
    (b0 : layout.Counted (parse.Uint parse.Be U16 2#usize)) (hb : (P16).parser = ok b0)
    (s : parse.Seq _ _) (hs : parse.Seq.new a0 b0 = ok s) :
    (seqParser (P8).parseParseInst (P8).parseBytewiseInst (P16).parseParseInst
      (P16).parseBytewiseInst).ReadsFrom s
      (seqReads
        (countedReads (uintReads 1#usize beNat 255 (uintOf .U8)) 1 (fun v => v.val) uintFlaw)
        (countedReads (uintReads 2#usize beNat 65535 (uintOf .U16)) 2 (fun v => v.val) uintFlaw)) :=
  seq_reads (P8).parseParseInst (P8).parseBytewiseInst (P16).parseParseInst
    (P16).parseBytewiseInst a0 b0 _ _ (prefixed_u8_reads a0 ha)
    (prefixed_u16_be_reads b0 hb)
    (counted_no_end_value _ _ _ _)
    (counted_ends_again _ _ (uint_ends_again 2#usize parse.Be.Insts.Fictionet_codecParseEndian
      U16.Insts.Fictionet_codecParseNumber)) s hs

/-- `count` one-byte-length strings. -/
example (p0 : layout.Counted (parse.Uint parse.Be U8 1#usize)) (hp : (P8).parser = ok p0)
    (count : Usize) (s : parse.Repeat _) (hs : parse.Repeat.new p0 count = ok s) :
    (repeatParser (P8).parseParseInst (P8).parseBytewiseInst).ReadsFrom s
      (repeatReads
        (countedReads (uintReads 1#usize beNat 255 (uintOf .U8)) 1 (fun v => v.val) uintFlaw)
        count) :=
  repeat_reads (P8).parseParseInst (P8).parseBytewiseInst p0 _
    (prefixed_u8_reads p0 hp)
    (counted_no_end_value _ _ _ _) _
    (counted_keeps _ _ _ rfl (fun t => uint_reset 1#usize parse.Be.Insts.Fictionet_codecParseEndian
      U8.Insts.Fictionet_codecParseNumber t) p0 hp) count s hs

end Examples

#print axioms counted_ends_again
#print axioms counted_keeps
#print axioms counted_no_end_value

end CodecMeaning
