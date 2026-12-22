module

public import CodecMeaning.Checksum.Blocks
public import CodecMeaning.Effect.AddCarry
public import CodecMeaning.Effect.AddWords
public import CodecMeaning.Effect.LePair
public import CodecMeaning.Effect.LeWordAt
public import CodecMeaning.Effect.SumRest
public import CodecMeaning.Effect.SumShort
public import CodecMeaning.Effect.SumTail
public import CodecMeaning.Effect.WithCarry
import all FictionetCodec.Groups.checksum_Run

@[expose] public section

/-! # Internet checksum short-run chains and total-sum dispatch -/

open Aeneas Aeneas.Std Result
open fictionet_codec CodecInputProofs Library Wire

namespace CodecMeaning

/-! ## Short runs -/

/-- The bytes up to `a + n` are those up to `a` and the `n` after them. -/
theorem leSum_take_add (l : Bytes) (a n : Nat) (ha : a % 2 = 0) (hn : n % 2 = 0)
    (h : a + n ≤ l.length) :
    leSum (l.take (a + n)) = leSum (l.take a) + leSum ((l.drop a).take n) := by
  rw [List.take_add, leSum_append _ _ (by simp; omega)]

/-- `le_word_at` reads the eight bytes from `at` as one little-endian number. -/
theorem le_word_at_spec (span : Slice U8) (pos : Usize) (h : pos.val + 8 ≤ span.val.length) :
    checksum.le_word_at span pos ⦃ x => x.val = leNat ((span.val.drop pos.val).take 8) ⦄ := by
  obtain ⟨o, ho, hpost⟩ := ok_of_spec (span_at_spec span pos 8#usize)
  have hrs := CodecEffect.span_at_to_run ho
  have h8 : (8#usize : Usize).val = 8 := by simp
  rcases o with _ | word
  · simp only at hpost
    rw [h8] at hpost
    omega
  · simp only at hpost
    obtain ⟨_, hword⟩ := hpost
    rw [h8] at hword
    have hwl : word.val.length = 8 := by rw [hword]; simp; omega
    obtain ⟨x, hxok, hx⟩ := ok_of_spec (le_word_spec word hwl)
    have hrw := CodecEffect.le_word_to_run hxok
    have hok := CodecEffect.le_word_at_of_run (.hit hrs hrw)
    rw [hok, WP.spec_ok, hx, hword]

/-- A carry as the number it adds. -/
def carryNat (c : Bool) : Nat := if c then 1 else 0

/-- `add_carry` is one step of a chain of adds with carry: the sum and the
carry out weigh what the two words and the carry in do. A carry out comes
with a sum below all ones, so a step whose carry is set never starts from
all ones, and the carry added back at the end never wraps. -/
theorem add_carry_spec (a w : U64) (c : Bool)
    (hc : c = true → a.val < 18446744073709551615) :
    checksum.add_carry a w c ⦃ p =>
      (p.2 = true → p.1.val < 18446744073709551615) ∧
        p.1.val + carryNat p.2 * 18446744073709551616 = a.val + carryNat c + w.val ⦄ := by
  have hm : UScalar.max UScalarTy.U64 = 18446744073709551615 := by scalar_tac
  have hs : UScalar.size UScalarTy.U64 = 18446744073709551616 := by scalar_tac
  have ha : a.val ≤ 18446744073709551615 := by scalar_tac
  have hw : w.val ≤ 18446744073709551615 := by scalar_tac
  have hs2 : U64.size = 18446744073709551616 := by scalar_tac
  have h0 : (0#u64 : U64).val = 0 := by simp
  have h1 : (1#u64 : U64).val = 1 := by simp
  have hsp1 := core.num.U64.overflowing_add_eq a w
  dsimp only at hsp1
  cases hfirst : core.num.U64.overflowing_add a w with
  | mk first over =>
    rw [hfirst] at hsp1
    dsimp only at hsp1
    cases c with
    | false =>
      have hsp2 := core.num.U64.overflowing_add_eq first 0#u64
      dsimp only at hsp2
      cases htotal : core.num.U64.overflowing_add first 0#u64 with
      | mk total again =>
        rw [htotal] at hsp2
        dsimp only at hsp2
        have hok := CodecEffect.add_carry_of_run (.carryFalse rfl hfirst htotal)
        rw [hok, WP.spec_ok]
        split_ifs at hsp1 hsp2 <;>
          (obtain ⟨e1, rfl⟩ := hsp1; obtain ⟨e2, rfl⟩ := hsp2) <;>
          simp only [carryNat, Bool.or_true, Bool.or_false, ↓reduceIte, Bool.false_eq_true] <;>
          scalar_tac
    | true =>
      have hsp2 := core.num.U64.overflowing_add_eq first 1#u64
      dsimp only at hsp2
      cases htotal : core.num.U64.overflowing_add first 1#u64 with
      | mk total again =>
        rw [htotal] at hsp2
        dsimp only at hsp2
        have hok := CodecEffect.add_carry_of_run (.carryTrue rfl hfirst htotal)
        rw [hok, WP.spec_ok]
        split_ifs at hsp1 hsp2 <;>
          (obtain ⟨e1, rfl⟩ := hsp1; obtain ⟨e2, rfl⟩ := hsp2) <;>
          simp only [carryNat, Bool.or_true, Bool.or_false, ↓reduceIte, Bool.false_eq_true] <;>
          scalar_tac

/-- `with_carry` adds the carry back; with a carry the sum is below all
ones, so it does not wrap. -/
theorem with_carry_spec (s : U64) (c : Bool)
    (hc : c = true → s.val < 18446744073709551615) :
    checksum.with_carry s c ⦃ r => r.val = s.val + carryNat c ⦄ := by
  have hsz : UScalar.size UScalarTy.U64 = 18446744073709551616 := by scalar_tac
  have hv : s.val < 18446744073709551616 := by scalar_tac
  have h0 : (0#u64 : U64).val = 0 := by simp
  have h1 : (1#u64 : U64).val = 1 := by simp
  cases c with
  | false =>
    have hok := CodecEffect.with_carry_of_run (.carryFalse (sum := s) rfl)
    rw [hok, WP.spec_ok, carryNat]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [core.num.U64.wrapping_add_val_eq, h0, hsz, Nat.mod_eq_of_lt (by omega)]
  | true =>
    have hok := CodecEffect.with_carry_of_run (.carryTrue (sum := s) rfl)
    rw [hok, WP.spec_ok, carryNat]
    simp only [↓reduceIte]
    have h := hc rfl
    rw [core.num.U64.wrapping_add_val_eq, h1, hsz, Nat.mod_eq_of_lt (by omega)]

/-- A carry out of the low 64 bits weighs one, so a step of the chain folds
as its sum and carry do. -/
theorem chain_fold {s c s' c' w : Nat} (h : s' + c' * 18446744073709551616 = s + c + w) :
    foldCarries (s' + c') = foldCarries ((s + c) + w) := by
  rw [← foldCarries_carry64, h]

/-- One more word of a chain: a sum and carry that fold as `acc` and the
bytes of `span` before `j`, after the word at `j`, fold as `acc` and the
bytes before `j + 8`. -/
theorem chain_word (span : Bytes) (j : Nat) (acc x y v : Nat) (hj : j % 2 = 0)
    (hfit : j + 8 ≤ span.length) (hv : v = leNat ((span.drop j).take 8))
    (hy : foldCarries y = foldCarries (x + v))
    (hx : foldCarries x = foldCarries (acc + leSum (span.take j))) :
    foldCarries y = foldCarries (acc + leSum (span.take (j + 8))) := by
  rw [hy, leSum_take_add _ _ _ hj (by norm_num) hfit, ← Nat.add_assoc]
  exact foldCarries_add_congr hx (by rw [hv]; exact leNat_eight _ (by simp; omega))

/-- `add_words`'s loop: one word at a time into the chain, the carry kept
between words. -/
theorem add_words_loop_run_spec (span : Slice U8) (count : Usize) (acc : Nat) (total : U64)
    (carry : Bool) (word : Usize) (hc : 8 * count.val ≤ span.val.length)
    (hw : word.val ≤ count.val) (hcarry : carry = true → total.val < 18446744073709551615)
    (hs : foldCarries (total.val + carryNat carry) =
      foldCarries (acc + leSum (span.val.take (8 * word.val)))) :
    ∃ (outT : U64) (outC : Bool),
      CodecEffect.AddWordsLoopRun span count total carry word (outT, outC) ∧
        (outC = true → outT.val < 18446744073709551615) ∧
        foldCarries (outT.val + carryNat outC) =
          foldCarries (acc + leSum (span.val.take (8 * count.val))) := by
  have hlen : span.val.length ≤ Usize.max := by scalar_tac
  let Inv : Usize → U64 × Bool → Prop := fun w s =>
    w.val ≤ count.val ∧
      (s.2 = true → s.1.val < 18446744073709551615) ∧
      foldCarries (s.1.val + carryNat s.2) =
        foldCarries (acc + leSum (span.val.take (8 * w.val)))
  let Post : U64 × Bool → Prop := fun s =>
    (s.2 = true → s.1.val < 18446744073709551615) ∧
      foldCarries (s.1.val + carryNat s.2) =
        foldCarries (acc + leSum (span.val.take (8 * count.val)))
  obtain ⟨out, hrun, hpost⟩ :=
    Loop.LoopFold.exists_of_invariant (n := count)
      (Step := fun i a a' => CodecEffect.AddWordsStep span a.1 a.2 i a')
      Inv Post (i := word) (s := (total, carry)) ⟨hw, hcarry, hs⟩
      (fun w w1 s hlt hinc hinv => by
        have hw1 : w1.val = w.val + 1 := by
          obtain ⟨w2, hw2, hv⟩ := Loop.loopIndex_next w count hlt
          rw [hinc] at hw2
          cases Library.ok_inj hw2
          exact hv
        obtain ⟨_, hcs, hss⟩ := hinv
        obtain ⟨i, hiok, hi⟩ := ok_of_spec (Usize.mul_spec (x := 8#usize) (y := w) (by scalar_tac))
        simp only [UScalar.ofNatCore_val_eq] at hi
        obtain ⟨v, hvok, hv⟩ := ok_of_spec (le_word_at_spec span i (by omega))
        have hrw := CodecEffect.le_word_at_to_run hvok
        obtain ⟨⟨t1, c1⟩, haok, hc1, heq⟩ := ok_of_spec (add_carry_spec s.1 v s.2 hcs)
        have hra := CodecEffect.add_carry_to_run haok
        have hs1 : foldCarries (t1.val + carryNat c1) =
            foldCarries (acc + leSum (span.val.take (8 * w1.val))) := by
          rw [hw1, show 8 * (w.val + 1) = 8 * w.val + 8 by ring]
          exact chain_word span.val (8 * w.val) acc _ _ v.val (by omega) (by omega)
            (by rw [hv, hi]) (chain_fold heq) hss
        exact ⟨(t1, c1), .mk hiok hrw hra, ⟨by omega, hc1, hs1⟩⟩)
      (fun w s hge hinv => by
        obtain ⟨hwb, hcs, hss⟩ := hinv
        have he : w.val = count.val := by omega
        exact ⟨hcs, by rw [← he]; exact hss⟩)
  exact ⟨out.1, out.2, ⟨hrun, hpost⟩⟩

/-- `add_words` adds the first `count` 8-byte words of `span` to `sum` in
one chain, folding as the sum and those bytes do. -/
theorem add_words_spec (sum : U64) (span : Slice U8) (count : Usize)
    (hc : 8 * count.val ≤ span.val.length) :
    checksum.add_words sum span count ⦃ r =>
      foldCarries r.val = foldCarries (sum.val + leSum (span.val.take (8 * count.val))) ⦄ := by
  obtain ⟨t, c, hloop, hc1, hs1⟩ :=
    add_words_loop_run_spec span count sum.val sum false 0#usize hc (by simp) (by simp)
      (by simp [carryNat, leSum])
  obtain ⟨r, hrok, hr⟩ := ok_of_spec (with_carry_spec t c hc1)
  have hrc := CodecEffect.with_carry_to_run hrok
  have hok := CodecEffect.add_words_of_run (.mk hloop hrc)
  rw [hok, WP.spec_ok, hr]
  exact hs1

/-- One block of `sum_rest`: when the `n` bytes from `pos` are there, their
`n / 8` words go into the sum and the position moves past them. -/
theorem block_run_spec (bytes : Slice U8) (sum : U64) (pos n k : Usize) (hn : n.val = 8 * k.val)
    (hpos : pos.val ≤ bytes.val.length) (hpe : pos.val % 2 = 0)
    (hs : foldCarries sum.val = foldCarries (leSum (bytes.val.take pos.val))) :
    ∃ (s' : U64) (p' : Usize),
      CodecEffect.SumRestBlock bytes n k sum pos (s', p') ∧
        p'.val ≤ bytes.val.length ∧ p'.val % 2 = 0 ∧
        foldCarries s'.val = foldCarries (leSum (bytes.val.take p'.val)) ∧
        ((p'.val = pos.val ∧ bytes.val.length < pos.val + n.val) ∨
          p'.val = pos.val + n.val) := by
  have hlen : bytes.val.length ≤ Usize.max := by scalar_tac
  obtain ⟨o, ho, hpost⟩ := ok_of_spec (span_at_spec bytes pos n)
  have hrs := CodecEffect.span_at_to_run ho
  rcases o with _ | span
  · simp only at hpost
    exact ⟨sum, pos, .skip hrs, hpos, hpe, hs, Or.inl ⟨rfl, hpost⟩⟩
  · simp only at hpost
    obtain ⟨hfit, hspan⟩ := hpost
    have hsl : span.val.length = n.val := by rw [hspan]; simp; omega
    obtain ⟨s, hsok, hs1⟩ := ok_of_spec (add_words_spec sum span k (by omega))
    have hrw := CodecEffect.add_words_to_run hsok
    obtain ⟨a, haok, ha⟩ := ok_of_spec (Usize.add_spec (x := pos) (y := n) (by scalar_tac))
    refine ⟨s, a, .take hrs hrw haok, by omega, by omega, ?_, Or.inr ha⟩
    rw [ha, hs1, leSum_take_add _ _ _ hpe (by omega) hfit, ← hspan, ← hn,
      List.take_of_length_le (by omega)]
    exact foldCarries_add_congr hs rfl

/-- `le_pair` reads two bytes as one little-endian number. -/
theorem le_pair_spec (pair : Slice U8) (h : pair.val.length = 2) :
    checksum.le_pair pair ⦃ x => x.val = leSum pair.val ∧ x.val < 65536 ⦄ := by
  have hb0 := byte_in_spec pair 0#usize (by simp [h])
  have hb1 := byte_in_spec pair 1#usize (by simp [h])
  rw [CodecEffect.le_pair_eq, hb0, bind_ok, hb1, bind_ok, WP.spec_ok]
  unfold CodecEffect.lePairValue
  rw [core.convert.num.FromU64U16.from_val_eq]
  have hw : (core.num.U16.from_le_bytes (Array.make 2#usize [pair.val[0], pair.val[1]])).val =
      leSum pair.val := by
    rw [u16_from_le_bytes]
    obtain ⟨a, b, hab⟩ : ∃ a b, pair.val = [a, b] := by
      match pair.val, h with
      | [a, b], _ => exact ⟨a, b, rfl⟩
    simp only [Array.make, hab, List.getElem_cons_zero, List.getElem_cons_succ, leSum,
      Array.from_val, leNat]
    ring
  refine ⟨hw, ?_⟩
  scalar_tac

/-- `sum_tail` adds to `sum`, which folds as the bytes before `pos`, the
little-endian 16-bit words of the fewer than 8 bytes from `pos`, an odd
last byte left out: 4 and then 2 bytes. -/
theorem sum_tail_spec (bytes : Slice U8) (s4 : U64) (a4 : Usize)
    (ha4 : a4.val ≤ bytes.val.length) (ha4e : a4.val % 2 = 0)
    (hs4 : foldCarries s4.val = foldCarries (leSum (bytes.val.take a4.val)))
    (h8 : bytes.val.length < a4.val + 8) :
    checksum.sum_tail bytes s4 a4 ⦃ s =>
      foldCarries s.val = foldCarries (leSum (evenPart bytes.val)) ⦄ := by
  have hlen : bytes.val.length ≤ Usize.max := by scalar_tac
  have h4 : (4#usize : Usize).val = 4 := by simp
  have h2 : (2#usize : Usize).val = 2 := by simp
  obtain ⟨o4, ho4, hpost4⟩ := ok_of_spec (span_at_spec bytes a4 4#usize)
  have hrs4 := CodecEffect.span_at_to_run ho4
  rcases o4 with _ | quad
  · simp only at hpost4
    rw [h4] at hpost4
    obtain ⟨o5, ho5, hpost5⟩ := ok_of_spec (span_at_spec bytes a4 2#usize)
    have hrs2 := CodecEffect.span_at_to_run ho5
    rcases o5 with _ | pair
    · simp only at hpost5
      rw [h2] at hpost5
      have hok := CodecEffect.sum_tail_of_run (.noneNone (sum := s4) hrs4 hrs2)
      rw [hok, WP.spec_ok]
      unfold evenPart
      rw [show bytes.val.length - bytes.val.length % 2 = a4.val by omega]
      exact hs4
    · simp only at hpost5
      obtain ⟨hfit, hpair⟩ := hpost5
      rw [h2] at hfit hpair
      have hpl : pair.val.length = 2 := by rw [hpair]; simp; omega
      have hp0 : (0#usize).val < pair.val.length := by simp [hpl]
      have hp1 : (1#usize).val < pair.val.length := by simp [hpl]
      have hb0 := byte_in_spec pair 0#usize hp0
      have hb1 := byte_in_spec pair 1#usize hp1
      have hrb0 := CodecEffect.byte_in_to_run hb0
      have hrb1 := CodecEffect.byte_in_to_run hb1
      have hxspec := le_pair_spec pair hpl
      rw [CodecEffect.le_pair_eq, hb0, bind_ok, hb1, bind_ok, WP.spec_ok] at hxspec
      obtain ⟨hx, _⟩ := hxspec
      obtain ⟨r, hrok, hr⟩ := ok_of_spec
        (add_wide_spec s4 (CodecEffect.lePairValue pair.val[(0#usize).val] pair.val[(1#usize).val]))
      have hrw := CodecEffect.add_wide_to_run hrok
      have hok := CodecEffect.sum_tail_of_run (.nonePair hrs4 hrs2 hrb0 hrb1 hrw)
      rw [hok, WP.spec_ok, hr, hx]
      unfold evenPart
      rw [show bytes.val.length - bytes.val.length % 2 = a4.val + 2 by omega,
        leSum_take_add _ _ _ ha4e (by norm_num) hfit, ← hpair]
      exact foldCarries_add_congr hs4 rfl
  · simp only at hpost4
    obtain ⟨hfit4, hquad⟩ := hpost4
    rw [h4] at hfit4 hquad
    have hql : quad.val.length = 4 := by rw [hquad]; simp; omega
    obtain ⟨q, hqok, hq⟩ := ok_of_spec (le_quad_spec quad hql)
    have hrq := CodecEffect.le_quad_to_run hqok
    obtain ⟨i, hiok, hi⟩ := ok_of_spec (Usize.add_spec (x := a4) (y := 4#usize) (by scalar_tac))
    have hqlt : q.val < 4294967296 := by rw [hq]; exact leNat_four_lt _ hql
    have hquad4 : foldCarries (leSum (bytes.val.take (a4.val + 4))) =
        foldCarries (leSum (bytes.val.take a4.val) + q.val) := by
      rw [leSum_take_add _ _ _ ha4e (by norm_num) hfit4, ← hquad, hq]
      exact foldCarries_add_congr rfl (leNat_four _ hql).symm
    obtain ⟨o5, ho5, hpost5⟩ := ok_of_spec (span_at_spec bytes i 2#usize)
    have hrs2 := CodecEffect.span_at_to_run ho5
    rcases o5 with _ | pair
    · simp only at hpost5
      rw [h2] at hpost5
      obtain ⟨r, hrok, hr⟩ := ok_of_spec (add_wide_spec s4 q)
      have hrw := CodecEffect.add_wide_to_run hrok
      have hok := CodecEffect.sum_tail_of_run (.quad hrs4 (.mk hrq hiok (.none hrs2)) hrw)
      rw [hok, WP.spec_ok, hr]
      unfold evenPart
      rw [show bytes.val.length - bytes.val.length % 2 = a4.val + 4 by omega, hquad4]
      exact foldCarries_add_congr hs4 rfl
    · simp only at hpost5
      obtain ⟨hfit, hpair⟩ := hpost5
      rw [h2] at hfit hpair
      have hpl : pair.val.length = 2 := by rw [hpair]; simp; omega
      have hp0 : (0#usize).val < pair.val.length := by simp [hpl]
      have hp1 : (1#usize).val < pair.val.length := by simp [hpl]
      have hb0 := byte_in_spec pair 0#usize hp0
      have hb1 := byte_in_spec pair 1#usize hp1
      have hrb0 := CodecEffect.byte_in_to_run hb0
      have hrb1 := CodecEffect.byte_in_to_run hb1
      have hxspec := le_pair_spec pair hpl
      rw [CodecEffect.le_pair_eq, hb0, bind_ok, hb1, bind_ok, WP.spec_ok] at hxspec
      obtain ⟨hx, hxlt⟩ := hxspec
      obtain ⟨t, htok, ht⟩ := ok_of_spec
        (U64.add_spec (x := q)
          (y := CodecEffect.lePairValue pair.val[(0#usize).val] pair.val[(1#usize).val])
          (by scalar_tac))
      obtain ⟨r, hrok, hr⟩ := ok_of_spec (add_wide_spec s4 t)
      have hrw := CodecEffect.add_wide_to_run hrok
      have hok := CodecEffect.sum_tail_of_run (.quad hrs4 (.mk hrq hiok (.some hrs2 hrb0 hrb1 htok)) hrw)
      rw [hok, WP.spec_ok, hr, ht, hx]
      unfold evenPart
      rw [show bytes.val.length - bytes.val.length % 2 = i.val + 2 by omega,
        leSum_take_add _ _ _ (by omega) (by norm_num) hfit, ← hpair, hi]
      calc foldCarries (s4.val + (q.val + leSum pair.val))
          = foldCarries ((s4.val + q.val) + leSum pair.val) := by rw [Nat.add_assoc]
        _ = foldCarries ((leSum (bytes.val.take a4.val) + q.val) + leSum pair.val) :=
          foldCarries_add_congr (foldCarries_add_congr hs4 rfl) rfl
        _ = foldCarries (leSum (bytes.val.take (a4.val + 4)) + leSum pair.val) :=
          foldCarries_add_congr hquad4.symm rfl

/-- `sum_rest` adds to `sum`, which folds as the bytes before `pos`, the
little-endian 16-bit words of the fewer than 64 bytes from `pos`, an odd
last byte left out: blocks of 32, 16 and 8 bytes, each one chain of adds
with carry, then 4 and 2 bytes. -/
theorem sum_rest_spec (bytes : Slice U8) (s1 : U64) (a1 : Usize)
    (ha1 : a1.val ≤ bytes.val.length) (ha1e : a1.val % 2 = 0)
    (hs1 : foldCarries s1.val = foldCarries (leSum (bytes.val.take a1.val)))
    (hrest : bytes.val.length < a1.val + 64) :
    checksum.sum_rest bytes s1 a1 ⦃ s =>
      foldCarries s.val = foldCarries (leSum (evenPart bytes.val)) ⦄ := by
  obtain ⟨s2, a2, h32, ha2, ha2e, hs2, hb2⟩ :=
    block_run_spec bytes s1 a1 32#usize 4#usize (by simp) ha1 ha1e hs1
  obtain ⟨s3, a3, h16, ha3, ha3e, hs3, hb3⟩ :=
    block_run_spec bytes s2 a2 16#usize 2#usize (by simp) ha2 ha2e hs2
  obtain ⟨s4, a4, h8r, ha4, ha4e, hs4, hb4⟩ :=
    block_run_spec bytes s3 a3 8#usize 1#usize (by simp) ha3 ha3e hs3
  simp only [UScalar.ofNatCore_val_eq] at hb2 hb3 hb4
  have h8 : bytes.val.length < a4.val + 8 := by omega
  obtain ⟨s, hsok, hs⟩ := ok_of_spec (sum_tail_spec bytes s4 a4 ha4 ha4e hs4 h8)
  have hrt := CodecEffect.sum_tail_to_run hsok
  have hok := CodecEffect.sum_rest_of_run (.mk h32 h16 h8r hrt)
  rw [hok, WP.spec_ok]
  exact hs

/-- `sum_short` adds the little-endian 16-bit words of a run shorter than
128 bytes, an odd last byte left out, into a number that folds as their sum
does: 64 bytes in one chain of adds with carry when they are there, then
fewer than 8 by `sum_tail` and more by `sum_rest`; or else 40 and a run of
exactly 40 done there, then the rest by `sum_rest`. -/
theorem sum_short_spec (bytes : Slice U8) (hshort : bytes.val.length < 128) :
    checksum.sum_short bytes ⦃ s =>
      foldCarries s.val = foldCarries (leSum (evenPart bytes.val)) ⦄ := by
  have hlen : bytes.val.length ≤ Usize.max := by scalar_tac
  have h64 : (64#usize : Usize).val = 64 := by simp
  obtain ⟨o64, ho64, hpost64⟩ := ok_of_spec (span_at_spec bytes 0#usize 64#usize)
  have hr64 := CodecEffect.span_at_to_run ho64
  rcases o64 with _ | span64
  · simp only at hpost64
    rw [h64] at hpost64
    obtain ⟨o, ho, hpost⟩ := ok_of_spec (span_at_spec bytes 0#usize 40#usize)
    have hr40 := CodecEffect.span_at_to_run ho
    have h40 : (40#usize : Usize).val = 40 := by simp
    have h0 : (0#usize : Usize).val = 0 := by simp
    rcases o with _ | span
    · simp only at hpost
      rw [h40, h0] at hpost
      obtain ⟨s, hsok, hs⟩ := ok_of_spec
        (sum_rest_spec bytes 0#u64 0#usize (by simp) (by simp) (by simp [leSum]) (by simp; omega))
      have hrr := CodecEffect.sum_rest_to_run hsok
      have hok := CodecEffect.sum_short_of_run (.lt40 hr64 hr40 hrr)
      rw [hok, WP.spec_ok]
      exact hs
    · simp only at hpost
      obtain ⟨hfit, hspan⟩ := hpost
      rw [h40, h0] at hfit hspan
      have hsl : span.val.length = 40 := by rw [hspan]; simp; omega
      obtain ⟨s, hsok, hs⟩ := ok_of_spec (add_words_spec 0#u64 span 5#usize (by simp [hsl]))
      have hrw := CodecEffect.add_words_to_run hsok
      have hs40 : foldCarries s.val = foldCarries (leSum (bytes.val.take 40)) := by
        simp only [UScalar.ofNatCore_val_eq] at hs
        rw [hs, Nat.zero_add, show 8 * 5 = 40 by rfl, List.take_of_length_le (by omega), hspan,
          List.drop_zero]
      by_cases he : Slice.len bytes = 40#usize
      · have hok := CodecEffect.sum_short_of_run (.ge40 hr64 hr40 hrw (.eq40 he))
        rw [hok, WP.spec_ok]
        have hl : bytes.val.length = 40 := by
          have := congrArg (fun x : Usize => x.val) he
          simpa using this
        rw [evenPart_even _ (by omega), hs40, List.take_of_length_le (by omega)]
      · have hl : bytes.val.length ≠ 40 := by
          intro hl
          apply he
          scalar_tac
        obtain ⟨out, houtok, hout⟩ := ok_of_spec
          (sum_rest_spec bytes s 40#usize (by simp; omega) (by simp)
            (by rw [h40]; exact hs40) (by simp; omega))
        have hrr := CodecEffect.sum_rest_to_run houtok
        have hok := CodecEffect.sum_short_of_run (.ge40 hr64 hr40 hrw (.gt40 he hrr))
        rw [hok, WP.spec_ok]
        exact hout
  · simp only at hpost64
    obtain ⟨hfit, hspan⟩ := hpost64
    rw [h64] at hfit hspan
    have hsl : span64.val.length = 64 := by rw [hspan]; simp; omega
    obtain ⟨s, hsok, hs⟩ := ok_of_spec (add_words_spec 0#u64 span64 8#usize (by simp [hsl]))
    have hrw := CodecEffect.add_words_to_run hsok
    have hs64 : foldCarries s.val = foldCarries (leSum (bytes.val.take (64#usize : Usize).val)) := by
      simp only [UScalar.ofNatCore_val_eq] at hs
      rw [h64, hs, Nat.zero_add, show 8 * 8 = 64 by rfl, List.take_of_length_le (by omega), hspan]
      simp
    by_cases ht : Slice.len bytes < 72#usize
    · obtain ⟨out, houtok, hout⟩ := ok_of_spec
        (sum_tail_spec bytes s 64#usize (by simp; omega) (by simp) hs64 (by simp; scalar_tac))
      have hrt := CodecEffect.sum_tail_to_run houtok
      have hok := CodecEffect.sum_short_of_run (.ge64 hr64 hrw (.lt72 ht hrt))
      rw [hok, WP.spec_ok]
      exact hout
    · obtain ⟨out, houtok, hout⟩ := ok_of_spec
        (sum_rest_spec bytes s 64#usize (by simp; omega) (by simp) hs64 (by simp; omega))
      have hrr := CodecEffect.sum_rest_to_run houtok
      have hok := CodecEffect.sum_short_of_run (.ge64 hr64 hrw (.ge72 ht hrr))
      rw [hok, WP.spec_ok]
      exact hout

/-- A way `total_le` may sum `bytes`: in blocks always, and by `sum_short`
when they are below `SHORT_BYTES`. -/
def RunFits (bytes : Slice U8) : checksum.Run → Prop
  | .Short => bytes.val.length < 128
  | .Blocks => True

/-- A way that fits a run fits every run no longer. -/
theorem RunFits.of_le {a b : Slice U8} (hab : a.val.length ≤ b.val.length) :
    ∀ {how : checksum.Run}, RunFits b how → RunFits a how
  | .Short, h => by simp only [RunFits] at h ⊢; omega
  | .Blocks, _ => trivial

/-- `total_le` adds the little-endian 16-bit words of any number of bytes,
an odd last byte left out, into a number that folds as their sum does:
short runs by `sum_short`, any run by blocks. -/
theorem total_le_spec (bytes : Slice U8) (how : checksum.Run) (fits : RunFits bytes how) :
    checksum.total_le bytes how ⦃ t =>
      foldCarries t.val = foldCarries (leSum (evenPart bytes.val)) ⦄ := by
  unfold checksum.total_le
  cases how with
  | Short => exact sum_short_spec bytes fits
  | Blocks =>
    apply WP.spec_mono (total_blocks_spec bytes)
    intro t ht
    exact ht.1

end CodecMeaning
