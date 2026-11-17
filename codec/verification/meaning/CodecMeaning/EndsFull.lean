module

public import CodecMeaning.Record
public import CodecMeaning.Array
public import CodecMeaning.Tail

@[expose] public section

/-! # Ending a full part

A field a length covers is ended when the length's bytes run out, which
can be on the byte that fills its part. Each of codec's parts, ended on a
full state it reaches, is fine and keeps what it holds: the value or
refusal it is about to give. `Record` proves it for itself
(`record_ends_full`); this file proves it for `ReadArray`, `Uint`, `Tail`
and `Counted`. -/

open Aeneas Aeneas.Std Result
open fictionet_codec CodecInputProofs Library Wire

namespace CodecMeaning

namespace Parser

variable {P α ε : Type} (m : Parser P α ε)

/-- `EndsFull` from a set of states that holds the start, that bytes and
parts with more to follow stay in, and on whose full states `end` keeps the
state. -/
theorem endsFull_of_inv {s : P} (inv : P → Prop) (hs : inv s)
    (hbyte : ∀ t b t', inv t → m.bytes.byte t b = ok t' → inv t')
    (hmore : ∀ t t' (v : α), inv t → m.next t = ok (some (.Ok (.More v)), t') → inv t')
    (hstop : ∀ t, inv t → m.full t = true → m.stop t = ok (.Ok (), t)) :
    m.EndsFull s := by
  intro t ht hfull
  have hinv : inv t := by
    clear hfull
    induction ht with
    | start => exact hs
    | byte b _ ih =>
      rename_i t0 _
      show inv (byteMeaning m.bytes t0 b)
      unfold byteMeaning
      split
      · rename_i t' ht'
        exact hbyte t0 b t' ih (Result.match.isOk.mp ht')
      · exact ih
    | more _ hn ih => exact hmore _ _ _ ih hn
  exact hstop t hinv hfull

end Parser


/-! ## `ReadArray` -/

section Array

variable (N : Usize)

/-- What a `ReadArray` reaches: it has given its value, it is still
filling, or it has taken nothing. -/
def ArrayKeeps (s : parse.ReadArray N) : Prop :=
  s.given = true ∨ s.have.val < N.val ∨ s.have.val = 0

theorem array_keeps_of (s t : parse.ReadArray N) (hs : ArrayKeeps N s) (hh : t.have = s.have)
    (hg : s.given = true → t.given = true) : ArrayKeeps N t := by
  rcases hs with h1 | h1 | h1
  · exact Or.inl (hg h1)
  · exact Or.inr (Or.inl (by rw [hh]; exact h1))
  · exact Or.inr (Or.inr (by rw [hh]; exact h1))

theorem array_byte_keeps (s t : parse.ReadArray N) (b : U8) (hs : ArrayKeeps N s)
    (h : parse.ReadArray.Insts.Fictionet_codecParseBytewise.byte s b = ok t) : ArrayKeeps N t := by
  unfold parse.ReadArray.Insts.Fictionet_codecParseBytewise.byte at h
  simp only [parse.ReadArray.Insts.Fictionet_codecParseBytewise.full] at h
  cases hg : s.given with
  | true =>
    simp only [hg, ↓reduceIte, bind_ok, ok.injEq] at h
    subst h; exact hs
  | false =>
    by_cases hN : s.have ≥ N
    · simp only [hg, hN, Bool.false_eq_true, ↓reduceIte, bind_ok, decide_true, ok.injEq] at h
      subst h; exact hs
    · simp only [hg, hN, Bool.false_eq_true, ↓reduceIte, bind_ok, decide_false] at h
      obtain ⟨⟨sl, back⟩, _, h⟩ := bind_eq_ok h
      obtain ⟨⟨o, gback⟩, _, h⟩ := bind_eq_ok h
      rcases o with _ | v
      · simp at h; subst h; exact Or.inl rfl
      · simp only [lift, bind_ok] at h
        by_cases hi : core.num.Usize.saturating_add s.have 1#usize ≥ N
        · simp [hi] at h; subst h; exact Or.inl rfl
        · simp [hi] at h; subst h
          exact Or.inr (Or.inl (by simp only; scalar_tac))

theorem array_next_keeps (s t : parse.ReadArray N) (o : Option (core.result.Result
    (parse.Fed (Array U8 N)) error.Cut)) (hs : ArrayKeeps N s)
    (h : parse.ReadArray.Insts.Fictionet_coreSourceResultFedArrayU8NCut.next s = ok (o, t)) :
    ArrayKeeps N t := by
  unfold parse.ReadArray.Insts.Fictionet_coreSourceResultFedArrayU8NCut.next at h
  cases hg : s.given with
  | true =>
    simp [hg, core.option.Option.take] at h
    obtain ⟨_, rfl⟩ := h; exact Or.inl rfl
  | false =>
    by_cases hN : N = 0#usize
    · simp [hg, hN] at h
      obtain ⟨_, rfl⟩ := h; exact Or.inl rfl
    · simp [hg, hN, core.option.Option.take] at h
      obtain ⟨_, rfl⟩ := h
      exact array_keeps_of N s _ hs rfl (by simp [hg])

/-- A `ReadArray`, ended on a full state it reaches, keeps it. -/
theorem array_ends_full (s : parse.ReadArray N) (hs : parse.ReadArray.new N = ok s) :
    (arrayParser N).EndsFull s := by
  have hs0 : s.have.val = 0 := by
    simp only [parse.ReadArray.new, ok.injEq] at hs; subst hs; rfl
  apply Parser.endsFull_of_inv _ (ArrayKeeps N) (Or.inr (Or.inr hs0))
  · exact fun t b t' ht h => array_byte_keeps N t t' b ht h
  · exact fun t t' v ht h => array_next_keeps N t t' _ ht h
  · intro t ht hfull
    rw [array_full] at hfull
    show parse.ReadArray.Insts.Fictionet_codecParseParseArrayU8NCut.end t = _
    unfold parse.ReadArray.Insts.Fictionet_codecParseParseArrayU8NCut.end
    cases hg : t.given with
    | true => rfl
    | false =>
      simp only [hg, Bool.false_or, decide_eq_true_eq] at hfull
      have h0 : t.have.val = 0 := by
        rcases ht with h1 | h1 | h1
        · rw [hg] at h1; cases h1
        · omega
        · exact h1
      have : t.have = 0#usize := by scalar_tac
      simp [this]

end Array

/-! ## `Uint` -/

section Uint

variable {E T : Type} (N : Usize) (endian : parse.Endian E) (number : parse.Number T)

/-- What a `Uint` reaches: when its width is no number's (0, or more than
8 bytes), it has taken nothing. -/
def UintKeeps (s : parse.Uint E T N) : Prop :=
  N.val = 0 ∨ 8 < N.val → s.have.val = 0

theorem uint_full_odd (s : parse.Uint E T N) (hN : N.val = 0 ∨ 8 < N.val) :
    parse.Uint.Insts.Fictionet_codecParseBytewise.full endian number s = ok true := by
  simp only [parse.Uint.Insts.Fictionet_codecParseBytewise.full]
  cases s.given with
  | true => rfl
  | false =>
    rcases hN with h0 | h8
    · have : N = 0#usize := by scalar_tac
      simp [this]
    · have h1 : N ≠ 0#usize := by intro h0; rw [h0] at h8; simp at h8
      have h2 : N > 8#usize := by scalar_tac
      simp [h1, h2]

theorem uint_byte_keeps (s t : parse.Uint E T N) (b : U8) (hs : UintKeeps N s)
    (h : parse.Uint.Insts.Fictionet_codecParseBytewise.byte endian number s b = ok t) :
    UintKeeps N t := by
  intro hN
  unfold parse.Uint.Insts.Fictionet_codecParseBytewise.byte at h
  simp only [uint_full_odd N endian number s hN, bind_ok, ↓reduceIte, ok.injEq] at h
  subst h
  exact hs hN

theorem uint_next_keeps (s t : parse.Uint E T N) (o : Option (core.result.Result
    (parse.Fed T) parse.UintError)) (hs : UintKeeps N s)
    (h : parse.Uint.Insts.Fictionet_coreSourceResultFedUintError.next s = ok (o, t)) :
    UintKeeps N t := by
  have ht : t.have = s.have := by
    unfold parse.Uint.Insts.Fictionet_coreSourceResultFedUintError.next at h
    split at h
    · simp [core.option.Option.take] at h
      obtain ⟨_, rfl⟩ := h; rfl
    · split at h
      · simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h; rfl
      · split at h
        · simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h; rfl
        · simp [core.option.Option.take] at h
          obtain ⟨_, rfl⟩ := h; rfl
  intro hN
  rw [ht]
  exact hs hN

/-- A `Uint`, ended on a full state it reaches from a state with nothing
taken, keeps it. -/
theorem uint_ends_full (s : parse.Uint E T N) (hs : s.have.val = 0) :
    (uintParser N endian number).EndsFull s := by
  apply Parser.endsFull_of_inv _ (UintKeeps N) (fun _ => hs)
  · exact fun t b t' ht h => uint_byte_keeps N endian number t t' b ht h
  · exact fun t t' v ht h => uint_next_keeps N t t' _ ht h
  · intro t ht hfull
    rw [uint_full] at hfull
    show parse.Uint.Insts.Fictionet_codecParseParseTUintError.end endian number t = _
    unfold parse.Uint.Insts.Fictionet_codecParseParseTUintError.end
    cases hg : t.given with
    | true => rfl
    | false =>
      simp only [hg, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at hfull
      have : t.have = 0#usize := by have := ht hfull; scalar_tac
      simp [this]

end Uint

/-! ## `Tail` -/

/-- A `Tail` is full only once it has given its verdict: ending it then
keeps it. -/
theorem tail_ends_full (s : layout.Tail) : tailParser.EndsFull s := by
  intro t _ hfull
  rw [tail_full] at hfull
  show layout.Tail.Insts.Fictionet_codecParseParseSpanFlaw.end t = _
  unfold layout.Tail.Insts.Fictionet_codecParseParseSpanFlaw.end
  simp [hfull]

/-! ## `Counted` -/

section Counted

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

/-- Counting the bytes, some left: settling changes nothing. -/
theorem counted_settle_counting (c : layout.Counted R) (hg : c.given = false) (k : Usize)
    (hl : c.left = some k) (hk : k.val ≠ 0) : settleC c = ok c := by
  obtain ⟨j, hj⟩ : ∃ j, k.val = j + 1 := ⟨k.val - 1, by omega⟩
  rcases c with ⟨len, head, count, left, given, out⟩
  simp only at hg hl
  subst hg hl
  simp [layout.Counted.settle, core.option.Option.is_none, hj]

theorem counted_full_counting (c : layout.Counted R) (hg : c.given = false) (k : Usize)
    (hl : c.left = some k) (hk : k.val ≠ 0) : (layoutParser PL).full c = false := by
  obtain ⟨j, hj⟩ : ∃ j, k.val = j + 1 := ⟨k.val - 1, by omega⟩
  apply fullMeaning_of_eq
  rcases c with ⟨len, head, count, left, given, out⟩
  simp only at hg hl
  subst hg hl
  simp [layoutParser, layout.Counted.Insts.Fictionet_codecParseBytewise.full,
    core.option.Option.is_none, hj]

/-- A byte while counting: one fewer left, then the parser settles. -/
theorem counted_byte_counting (c : layout.Counted R) (b : U8) (hg : c.given = false) (k : Usize)
    (hl : c.left = some k) (hk : k.val ≠ 0) :
    (BC).byte c b = settleC { c with left := some (core.num.Usize.saturating_sub k 1#usize) } := by
  have hfull := counted_full_counting L number c hg k hl hk
  have hf : (BC).full c = ok false := by
    obtain ⟨j, hj⟩ : ∃ j, k.val = j + 1 := ⟨k.val - 1, by omega⟩
    rcases c with ⟨len, head, count, left, given, out⟩
    simp only at hg hl
    subst hg hl
    simp [layout.Counted.Insts.Fictionet_codecParseBytewise.full, core.option.Option.is_none, hj]
  rcases c with ⟨len, head, count, left, given, out⟩
  simp only at hl hf ⊢
  subst hl
  simp [layout.Counted.Insts.Fictionet_codecParseBytewise.byte, hf, lift]

/-- What a `Counted` reaches from its start: it has given its verdict, it
is reading a length that has not filled, or it is counting with bytes
left. -/
def CountedKeeps (s0 : R) (c : layout.Counted R) : Prop :=
  c.given = true ∨
    (c.left = none ∧ ∃ p, (layoutParser L).feed s0 p = (c.length, []) ∧
      (layoutParser L).full c.length = false) ∨
    (∃ k : Usize, c.left = some k ∧ k.val ≠ 0)

/-- A `Counted`, ended on a full state it reaches, keeps it: given that its
length parser reads `D`, a `Single` verdict that wants a byte at the start,
that a length value `v` is the number `len v`, and a length refusal `e`
becomes `flaw e`. -/
theorem counted_ends_full {D : Bytes → Verdict V C} {len : V → Nat} {flaw : C → error.Flaw}
    (s0 : R) (hpar : L.parser = ok s0) (hR : (layoutParser L).ReadsFrom s0 D)
    (hD : ∀ l, (D l).Single) (hopen : ∃ e, D [] = .short e)
    (hw : ∀ v, ∃ w : U64, number.wide v = ok w ∧ w.val = len v)
    (hi : ∀ e, L.coreconvertIntoInst.into e = ok (flaw e))
    (s : layout.Counted R) (hs : (PL).parser = ok s) :
    (layoutParser PL).EndsFull s := by
  have lawP := hR.lawful
  have hstart : s.given = false ∧ s.left = none ∧ s.length = s0 := by
    simp only [layout.Prefixed.Insts.Fictionet_codecLayoutLayoutASpanFlawCountedSeqClause0_EmitterPutBytesFlaw.parser,
      hpar, bind_ok] at hs
    obtain ⟨e0, _, hs⟩ := bind_eq_ok hs
    obtain ⟨h0, _, hs⟩ := bind_eq_ok hs
    simp only [ok.injEq] at hs
    subst hs
    exact ⟨rfl, rfl, rfl⟩
  obtain ⟨hg0, hl0, hlen0⟩ := hstart
  have hfull0 : (layoutParser L).full s0 = false := by
    obtain ⟨e, he⟩ := hopen
    have hm := hR.meets []
    rw [he] at hm
    obtain ⟨s1, hfeed, hfull, _, _⟩ := hm
    simp only [Parser.feed, CodecInputProofs.feed, Prod.mk.injEq] at hfeed
    rw [hfeed.1]; exact hfull
  -- Settling a state it reaches changes nothing.
  have settle_keeps : ∀ c, CountedKeeps L s0 c → settleC c = ok c := by
    intro c hc
    rcases hc with hg | ⟨hl, p, hp, hf⟩ | ⟨k, hl, hk⟩
    · exact counted_settle_given L number c hg
    · cases hg : c.given with
      | true => exact counted_settle_given L number c hg
      | false =>
        have := counted_settle_none L number c c.length hg hl (next_open L hR p _ hp hf)
        rw [this]
    · cases hg : c.given with
      | true => exact counted_settle_given L number c hg
      | false => exact counted_settle_counting L number c hg k hl hk
  apply Parser.endsFull_of_inv _ (CountedKeeps L s0)
    (Or.inr (Or.inl ⟨hl0, [], by rw [hlen0]; rfl, by rw [hlen0]; exact hfull0⟩))
  · intro c b c' hc hb
    cases hg : c.given with
    | true =>
      have hfc : layout.Counted.Insts.Fictionet_codecParseBytewise.full L.parseParseInst
          L.coreconvertIntoInst L.parseBytewiseInst number c = ok true := by
        simp [layout.Counted.Insts.Fictionet_codecParseBytewise.full, hg]
      have : (BC).byte c b = ok c := by
        simp [layout.Counted.Insts.Fictionet_codecParseBytewise.byte, hfc]
      change (BC).byte c b = ok c' at hb
      rw [this, ok.injEq] at hb
      subst hb
      exact hc
    | false =>
      change (BC).byte c b = ok c' at hb
      rcases hc with hg' | ⟨hl, p, hp, hf⟩ | ⟨k, hl, hk⟩
      · rw [hg] at hg'; cases hg'
      · rw [counted_byte_open L number lawP c ((layoutParser L).reach_of_feed .start hp) b hg hl hf] at hb
        have hp' : (layoutParser L).feed s0 (p ++ [b]) = ((layoutParser L).byte c.length b, []) := by
          simp only [Parser.feed]
          rw [feed_append _ _ _ _ _ _ hp]
          simp [feed, hf]
        cases hσ : (layoutParser L).full ((layoutParser L).byte c.length b) with
        | false =>
          have hn := next_open L hR (p ++ [b]) _ hp' hσ
          rw [counted_settle_none L number { c with length := (layoutParser L).byte c.length b }
            _ hg hl hn, ok.injEq] at hb
          subst hb
          exact Or.inr (Or.inl ⟨hl, p ++ [b], hp', hσ⟩)
        | true =>
          have hm := hR.meets (p ++ [b])
          have hD' := hD (p ++ [b])
          cases hv : D (p ++ [b]) with
          | more w n rest => rw [hv] at hD'; exact hD'.elim
          | short e =>
            rw [hv] at hm
            obtain ⟨s1, hfeed, hfull, _, _⟩ := hm
            rw [hp'] at hfeed
            rw [← (Prod.mk.inj hfeed).1, hσ] at hfull
            cases hfull
          | last v n =>
            rw [hv] at hm
            obtain ⟨_, s1, s2, hfeed, _, hnext⟩ := hm
            rw [hp'] at hfeed
            rw [← (Prod.mk.inj hfeed).1] at hnext
            rw [counted_settle_last L number hw { c with length := (layoutParser L).byte c.length b }
              s2 v hg hl hnext] at hb
            have hlv := hw v
            split at hb
            · split at hb
              · simp only [ok.injEq] at hb; subst hb; exact Or.inl rfl
              · rename_i hle hnz
                simp only [ok.injEq] at hb; subst hb
                exact Or.inr (Or.inr ⟨_, rfl, by rw [usize_of_val _ hle]; exact hnz⟩)
            · simp only [ok.injEq] at hb; subst hb; exact Or.inl rfl
          | refuse e n =>
            rw [hv] at hm
            obtain ⟨_, s1, s2, hfeed, _, hnext⟩ := hm
            rw [hp'] at hfeed
            rw [← (Prod.mk.inj hfeed).1] at hnext
            rw [counted_settle_err L number hi { c with length := (layoutParser L).byte c.length b }
              s2 e hg hl hnext, ok.injEq] at hb
            subst hb
            exact Or.inl rfl
      · rw [counted_byte_counting L number c b hg k hl hk] at hb
        have hsub := usize_sat_sub_val k 1#usize
        by_cases h1 : k.val = 1
        · have hz : core.num.Usize.saturating_sub k 1#usize = uintOf .Usize 0 := by
            apply UScalar.eq_of_val_eq
            rw [hsub, usize_of_val 0 (by scalar_tac), h1]; rfl
          rw [hz, counted_settle_done L number { c with left := some (uintOf .Usize 0) } hg rfl,
            ok.injEq] at hb
          subst hb
          exact Or.inl rfl
        · have hk' : (core.num.Usize.saturating_sub k 1#usize).val ≠ 0 := by
            rw [hsub]; simp; omega
          rw [counted_settle_counting L number { c with left := some (core.num.Usize.saturating_sub k 1#usize) }
            hg _ rfl hk', ok.injEq] at hb
          subst hb
          exact Or.inr (Or.inr ⟨_, rfl, hk'⟩)
  · intro c c' v hc hn
    rw [counted_next_eq L number c c (settle_keeps c hc), ok.injEq, Prod.mk.injEq] at hn
    obtain ⟨_, rfl⟩ := hn
    rcases hc with hg | ⟨hl, p, hp, hf⟩ | ⟨k, hl, hk⟩
    · exact Or.inl hg
    · exact Or.inr (Or.inl ⟨hl, p, hp, hf⟩)
    · exact Or.inr (Or.inr ⟨k, hl, hk⟩)
  · intro c hc hfull
    have hg : c.given = true := by
      rcases hc with hg | ⟨hl, p, hp, hf⟩ | ⟨k, hl, hk⟩
      · exact hg
      · cases hg : c.given with
        | true => rfl
        | false =>
          have := fullMeaning_of_eq _ _ _ ((counted_full_open L number lawP c ((layoutParser L).reach_of_feed .start hp) hg hl).trans
            (by rw [hf]))
          change (layoutParser PL).full c = false at this
          rw [this] at hfull; cases hfull
      · cases hg : c.given with
        | true => rfl
        | false =>
          rw [counted_full_counting L number c hg k hl hk] at hfull; cases hfull
    show layout.Counted.Insts.Fictionet_codecParseParseSpanFlaw.end L.parseParseInst
      L.coreconvertIntoInst L.parseBytewiseInst number c = _
    simp [layout.Counted.Insts.Fictionet_codecParseParseSpanFlaw.end, hg]

end Counted

#print axioms array_ends_full
#print axioms uint_ends_full
#print axioms tail_ends_full
#print axioms counted_ends_full

end CodecMeaning
