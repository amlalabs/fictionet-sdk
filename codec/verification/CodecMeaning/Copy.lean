module

public import CodecMeaning.Checksum

@[expose] public section

/-! # `checksum::Internet::copy`: copy and checksum in one pass

`copy_spec`: `Internet::copy` copies `from` into `to`, which is as long,
and leaves the state `run(from)` leaves, which is the state `byte` leaves
taking the bytes one at a time (`run_spec`), for a slice at least eight
short of the largest `usize` (`copy_rest` works out `at + 8`). Its kernel
`copy_total_le` copies whole 128-byte blocks, adding each one's
little-endian words as it goes (`add_words`), then 64, 32, 16 and 8 bytes
the same way, then the last 4, 2 and 1 (`copy_tail`); `CopyInv` is what
each step keeps. -/

open Aeneas Aeneas.Std Result
open fictionet_codec CodecInputProofs Library Wire

set_option linter.unusedVariables false

namespace CodecMeaning

/-! ## Copying in blocks -/

theorem setSlice_eq {α : Type} (l s : List α) (i : Nat) (h : i + s.length ≤ l.length) :
    l.setSlice! i s = l.take i ++ s ++ l.drop (i + s.length) := by
  unfold List.setSlice!
  have : min s.length (l.length - i) = s.length := by omega
  simp only [this, List.take_of_length_le (le_refl _)]

theorem take_mid {α : Type} (a b c : List α) (n : Nat) (ha : a.length = n) :
    (a ++ b ++ c).take (n + b.length) = a ++ b := by
  rw [List.append_assoc, List.take_append, ha, show n + b.length - n = b.length by omega,
    List.take_of_length_le (by omega), List.take_append, List.take_of_length_le (by omega),
    show b.length - b.length = 0 by omega, List.take_zero, List.append_nil]

theorem drop_past {α : Type} (a b c : List α) (n k : Nat) (hab : (a ++ b).length = n) :
    (a ++ b ++ c).drop (n + k) = c.drop k := by
  rw [List.drop_append, hab]
  simp only [show n + k - n = k by omega]
  rw [List.drop_eq_nil_of_le (by omega), List.nil_append]

/-- `copy_total_le`'s loop: each whole block is copied to its place and its
words added to the total. -/
theorem copy_total_le_loop_spec (bs : List (Slice U8)) (rem : Slice U8) (dst : Slice U8)
    (total : U64) (pos : Usize) (acc : Nat)
    (hb : ∀ x ∈ bs, x.val.length = 128)
    (hpos : pos.val + 128 * bs.length ≤ dst.val.length)
    (hs : foldCarries total.val = foldCarries acc) :
    checksum.copy_total_le_loop { chunks := bs, remainder := rem } dst total pos ⦃ r =>
      r.2.2.val = pos.val + 128 * bs.length ∧
      r.1.val = dst.val.take pos.val ++ (bs.map Slice.val).flatten ++
        dst.val.drop (pos.val + 128 * bs.length) ∧
      foldCarries r.2.1.val = foldCarries (acc + leSum (bs.map Slice.val).flatten) ⦄ := by
  induction bs generalizing dst total pos acc with
  | nil =>
    rw [checksum.copy_total_le_loop]
    simp only [core.slice.iter.IteratorChunksExact.next, bind_ok, uncurry_apply_pair, WP.spec_ok]
    simp [hs, leSum]
  | cons b bs ih =>
    rw [checksum.copy_total_le_loop]
    simp only [core.slice.iter.IteratorChunksExact.next, bind_ok, uncurry_apply_pair]
    have hl : b.val.length = 128 := hb b (by simp)
    simp only [List.length_cons] at hpos
    have hlen : dst.val.length ≤ Usize.max := by scalar_tac
    have htry : core.array.TryFromArrayCopySlice.try_from 128#usize core.marker.CopyU8 b =
        ok (.Ok (Array.from b.val (by simp [hl]))) := by
      unfold core.array.TryFromArrayCopySlice.try_from
      have hl' : b.length = 128#usize := by simp [Slice.length, hl]
      simp only [hl', ↓reduceDIte]
    rw [htry, bind_ok]
    simp only
    step as ⟨i, hi⟩
    step with core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec as
      ⟨slb, hsl, hsll, hback⟩
    · obtain ⟨sl, back⟩ := slb
      simp only [lift, bind_ok, uncurry_apply_pair] at hsl hsll hback ⊢
      step with core.slice.Slice.copy_from_slice.step_spec as ⟨s2, hs2⟩
      step with add_words_spec total b 16#usize (by simp [hl]) as ⟨t1, ht1⟩
      step as ⟨p1, hp1⟩
      have hto1 : (back s2).val = dst.val.take pos.val ++ b.val ++ dst.val.drop (pos.val + 128) := by
        have hv2 : s2.val = b.val := by rw [hs2, Array.val_to_slice, Array.from_val]
        rw [hback, Slice.setSlice!_val, hv2, setSlice_eq _ _ _ (by rw [hl]; omega), hl]
      have hto1l : (back s2).val.length = dst.val.length := by
        rw [hback]; simp
      apply WP.spec_mono (ih (back s2) t1 p1 (acc + leSum b.val) (fun x hx => hb x (by simp [hx]))
        (by rw [hto1l, hp1]; omega)
        (by rw [ht1, show 8 * 16 = 128 by rfl,
          List.take_of_length_le (by omega)]; exact foldCarries_add_congr hs rfl))
      rintro ⟨r1, r2, r3⟩ ⟨h1, h2, h3⟩
      refine ⟨by rw [h1, hp1]; simp only [List.length_cons]; omega, ?_, ?_⟩
      · rw [h2, hto1, hp1]
        have ha : (dst.val.take pos.val).length = pos.val := by simp; omega
        have tm := take_mid (dst.val.take pos.val) b.val (dst.val.drop (pos.val + 128)) pos.val ha
        rw [hl] at tm
        rw [tm, drop_past _ _ _ (pos.val + 128) (128 * bs.length) (by simp [hl]; omega),
          List.drop_drop]
        simp only [List.map_cons, List.flatten_cons, List.length_cons, List.append_assoc]
        congr 3
        ring_nf
      · rw [h3]
        simp only [List.map_cons, List.flatten_cons]
        rw [leSum_append _ _ (by simp [hl]), Nat.add_assoc]

/-- What `copy_total_le` has done by `pos`: the bytes of `src` before it
copied into `dst`, as long, and their words summed. -/
def CopyInv (src dst : List U8) (sum : U64) (pos : Nat) : Prop :=
  dst.length = src.length ∧ dst.take pos = src.take pos ∧ pos ≤ src.length ∧ pos % 2 = 0 ∧
    foldCarries sum.val = foldCarries (leSum (src.take pos))

/-- Copying the `n` bytes of `src` from `pos` keeps the invariant. -/
theorem copyInv_step (src dst : List U8) (sum sum' : U64) (pos n : Nat) (span : List U8)
    (hi : CopyInv src dst sum pos) (hfit : pos + n ≤ src.length) (hn : n % 2 = 0)
    (hspan : span = (src.drop pos).take n)
    (hs : foldCarries sum'.val = foldCarries (sum.val + leSum span)) :
    CopyInv src (dst.setSlice! pos span) sum' (pos + n) := by
  obtain ⟨hl, ht, hp, he, hsum⟩ := hi
  have hsl : span.length = n := by rw [hspan]; simp; omega
  refine ⟨by simp [hl], ?_, by omega, by omega, ?_⟩
  · have tm := take_mid (dst.take pos) span (dst.drop (pos + span.length)) pos (by simp; omega)
    rw [setSlice_eq _ _ _ (by omega), ← hsl, tm, ht, hspan, ← List.take_add]
    simp only [List.length_take, List.length_drop]
    congr 1; omega
  · rw [hs, leSum_take_add _ _ _ he hn hfit, ← hspan]
    exact foldCarries_add_congr hsum rfl

/-- One fixed block of `copy_total_le`, `copy_rest` and `copy_tail`'s
steps: when the `n` bytes from `pos` are there, they are copied and their
`n / 8` words summed, and the position moves past them. -/
theorem copy_block_spec (src dst : Slice U8) (sum : U64) (pos n k : Usize)
    (hn : n.val = 8 * k.val) (hi : CopyInv src.val dst.val sum pos.val)
    (o : Option (Slice U8))
    (ho : match o with
      | none => src.val.length < pos.val + n.val
      | some p => pos.val + n.val ≤ src.val.length ∧ p.val = (src.val.drop pos.val).take n.val) :
    (match o with
      | none => ok (dst, sum, pos)
      | some span => do
        let i ← pos + n
        let (s, index_mut_back) ←
          core.slice.index.Slice.index_mut
            (core.slice.index.SliceIndexRangeUsizeSlice U8) dst { start := pos, «end» := i }
        let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s span
        let sum' ← checksum.add_words sum span k
        let to3 := index_mut_back s1
        ok (to3, sum', i)) ⦃ r =>
      CopyInv src.val r.1.val r.2.1 r.2.2.val ∧
        ((r.2.2.val = pos.val ∧ src.val.length < pos.val + n.val) ∨
          r.2.2.val = pos.val + n.val) ⦄ := by
  have hlen : src.val.length ≤ Usize.max := by scalar_tac
  rcases o with _ | span
  · simp only [WP.spec_ok] at ho ⊢
    exact ⟨hi, Or.inl ⟨trivial, ho⟩⟩
  · simp only at ho ⊢
    obtain ⟨hfit, hspan⟩ := ho
    have hsl : span.val.length = n.val := by rw [hspan]; simp; omega
    have hl := hi.1
    step as ⟨i, hiv⟩
    obtain ⟨⟨sm, back⟩, hsm, hsmv, hsml, hback⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec { start := pos, «end» := i } dst
        (by show pos.val ≤ i.val; omega) (by show i.val ≤ dst.val.length; omega))
    rw [hsm, bind_ok]
    simp only [uncurry_apply_pair]
    obtain ⟨s1, hs1, hs1v⟩ := ok_of_spec (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8
      sm span (by simp only at hsml; rw [hsml]; simp only [Slice.length]; omega))
    rw [hs1, bind_ok]
    step with add_words_spec sum span k (by omega) as ⟨t, ht⟩
    have hback' : ∀ s', (back s').val = dst.val.setSlice! pos.val s'.val := fun s' => by rw [hback s', Slice.setSlice!_val]
    refine ⟨?_, Or.inr hiv⟩
    rw [hback', hs1v, hiv]
    exact copyInv_step _ _ _ _ _ _ _ hi hfit (by omega) hspan
      (by rw [ht, List.take_of_length_le (by omega)])

theorem take_step (src dst span : List U8) (pos n : Nat) (hl : dst.length = src.length)
    (ht : dst.take pos = src.take pos) (hfit : pos + n ≤ src.length)
    (hspan : span = (src.drop pos).take n) :
    (dst.setSlice! pos span).length = src.length ∧
      (dst.setSlice! pos span).take (pos + n) = src.take (pos + n) := by
  have hsl : span.length = n := by rw [hspan]; simp; omega
  refine ⟨by simp [hl], ?_⟩
  have tm := take_mid (dst.take pos) span (dst.drop (pos + span.length)) pos (by simp; omega)
  rw [setSlice_eq _ _ _ (by omega), ← hsl, tm, ht, hspan, ← List.take_add]
  simp only [List.length_take, List.length_drop]
  congr 1; omega

theorem copy_piece (src dst span : Slice U8) (pos i n : Usize) (hi : i.val = pos.val + n.val)
    (hl : dst.val.length = src.val.length) (hfit : pos.val + n.val ≤ src.val.length)
    (hspan : span.val = (src.val.drop pos.val).take n.val) :
    ∃ sm back, core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice U8) dst { start := pos, «end» := i } =
        ok (sm, back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 sm span = ok span ∧
      (back span).val = dst.val.setSlice! pos.val span.val := by
  have hsl : span.val.length = n.val := by rw [hspan]; simp; omega
  obtain ⟨⟨sm, back⟩, hsm, hsmv, hsml, hback⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec { start := pos, «end» := i } dst
      (by show pos.val ≤ i.val; omega) (by show i.val ≤ dst.val.length; omega))
  obtain ⟨s1, hs1, hs1v⟩ := ok_of_spec (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8
    sm span (by simp only at hsml; rw [hsml]; simp only [Slice.length]; omega))
  refine ⟨sm, back, hsm, by rw [hs1, hs1v], ?_⟩
  rw [hback span, Slice.setSlice!_val]

/-- `copy_tail`: the fewer than eight bytes from `pos` copied, and their
words added: the copy is all of `src`, and the sum folds as `src`'s whole
words. -/
theorem copy_tail_spec (src dst : Slice U8) (sum : U64) (pos : Usize)
    (hi : CopyInv src.val dst.val sum pos.val) (h8 : src.val.length < pos.val + 8) :
    checksum.copy_tail src dst sum pos ⦃ r =>
      foldCarries r.1.val = foldCarries (leSum (evenPart src.val)) ∧ r.2.val = src.val ⦄ := by
  obtain ⟨hl, ht, hp, he, hsum⟩ := hi
  unfold checksum.copy_tail
  have hlen : src.val.length ≤ Usize.max := by scalar_tac
  have h4 : (4#usize : Usize).val = 4 := by simp
  have h2 : (2#usize : Usize).val = 2 := by simp
  -- The quad.
  obtain ⟨o4, ho4, hpost4⟩ := ok_of_spec (span_at_spec src pos 4#usize)
  rw [ho4, bind_ok]
  apply WP.spec_bind (Pₘ := fun r =>
      r.1.val.length = src.val.length ∧ r.1.val.take r.2.2.val = src.val.take r.2.2.val ∧
      r.2.2.val % 2 = 0 ∧
      foldCarries (sum.val + r.2.1.val) = foldCarries (leSum (src.val.take r.2.2.val)) ∧
      r.2.1.val < 4294967296 ∧ r.2.2.val ≤ src.val.length ∧
      ((r.2.2.val = pos.val ∧ src.val.length < pos.val + 4) ∨ r.2.2.val = pos.val + 4))
  · rcases o4 with _ | quad
    · simp only at hpost4
      rw [h4] at hpost4
      simp only [WP.spec_ok]
      exact ⟨hl, ht, he, by simpa using hsum, by simp, hp, Or.inl ⟨trivial, hpost4⟩⟩
    · simp only at hpost4
      obtain ⟨hfit, hquad⟩ := hpost4
      rw [h4] at hfit hquad
      have hql : quad.val.length = 4 := by rw [hquad]; simp; omega
      obtain ⟨i, hi, hiv⟩ := ok_of_spec (UScalar.add_spec (x := pos) (y := 4#usize) (by scalar_tac))
      obtain ⟨sm, back, hsm, hcp, hbv⟩ := copy_piece src dst quad pos i 4#usize (by rw [hiv]) hl
        (by rw [h4]; exact hfit) (by rw [h4]; exact hquad)
      obtain ⟨q, hqq, hqv⟩ := ok_of_spec (le_quad_spec quad hql)
      obtain ⟨tl, tt⟩ := take_step src.val dst.val quad.val pos.val 4 hl ht hfit hquad
      simp only [hi, bind_ok, hsm, uncurry_apply_pair, hcp, hqq, WP.spec_ok]
      refine ⟨?_, ?_, ?_, ?_, ?_, by rw [hiv, h4]; exact hfit, Or.inr (by rw [hiv]; simp)⟩
      · rw [hbv]; exact tl
      · rw [hbv, hiv, h4]; exact tt
      · rw [hiv, h4]; omega
      · rw [hiv, h4, hqv, leSum_take_add _ _ _ he (by norm_num) hfit, ← hquad]
        exact foldCarries_add_congr hsum (leNat_four _ hql)
      · rw [hqv]; exact leNat_four_lt _ hql
  rintro ⟨to1, tail, at1⟩ ⟨hl1, ht1, ha1, hs1, htl, ha1l, hat1⟩
  simp only [uncurry_apply_pair] at *
  have hr4 : src.val.length < at1.val + 4 := by omega
  obtain ⟨o2, ho2, hpost2⟩ := ok_of_spec (span_at_spec src at1 2#usize)
  rw [ho2, bind_ok]
  apply WP.spec_bind (Pₘ := fun r =>
      r.1.val.length = src.val.length ∧ r.1.val.take r.2.2.val = src.val.take r.2.2.val ∧
      r.2.2.val % 2 = 0 ∧ r.2.2.val ≤ src.val.length ∧
      foldCarries (sum.val + r.2.1.val) = foldCarries (leSum (src.val.take r.2.2.val)) ∧
      r.2.1.val < 8589934592 ∧ src.val.length < r.2.2.val + 2)
  · rcases o2 with _ | pair
    · simp only at hpost2
      rw [h2] at hpost2
      simp only [WP.spec_ok]
      exact ⟨hl1, ht1, ha1, ha1l, hs1, by omega, hpost2⟩
    · simp only at hpost2
      obtain ⟨hfit, hpair⟩ := hpost2
      rw [h2] at hfit hpair
      have hpl : pair.val.length = 2 := by rw [hpair]; simp; omega
      obtain ⟨i, hi, hiv⟩ := ok_of_spec (UScalar.add_spec (x := at1) (y := 2#usize) (by scalar_tac))
      obtain ⟨sm, back, hsm, hcp, hbv⟩ := copy_piece src to1 pair at1 i 2#usize (by rw [hiv]) hl1
        (by rw [h2]; exact hfit) (by rw [h2]; exact hpair)
      obtain ⟨x, hx, hxv, hxlt⟩ := ok_of_spec (le_pair_spec pair hpl)
      obtain ⟨tl, tt⟩ := take_step src.val to1.val pair.val at1.val 2 hl1 ht1 hfit hpair
      obtain ⟨t2, ht2, ht2v⟩ := ok_of_spec (UScalar.add_spec (x := tail) (y := x) (by scalar_tac))
      simp only [hi, bind_ok, hsm, uncurry_apply_pair, hcp, hx, ht2, WP.spec_ok]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hbv]; exact tl
      · rw [hbv, hiv, h2]; exact tt
      · rw [hiv, h2]; omega
      · rw [hiv, h2]; omega
      · rw [hiv, h2, ht2v, hxv, leSum_take_add _ _ _ ha1 (by norm_num) hfit, ← hpair,
          ← Nat.add_assoc]
        exact foldCarries_add_congr hs1 rfl
      · rw [ht2v]; omega
      · rw [hiv, h2]; omega
  rintro ⟨to2, tail1, at2⟩ ⟨hl2, ht2, ha2, ha2l, hs2, htl2, hr2⟩
  simp only [uncurry_apply_pair] at *
  rw [get_usize, bind_ok]
  have hev : evenPart src.val = src.val.take at2.val := by
    unfold evenPart; congr 1; omega
  apply WP.spec_bind (Pₘ := fun t => t.val = src.val)
  · split
    · rename_i hn
      simp only [WP.spec_ok]
      have : src.val.length ≤ at2.val := by
        by_contra hc; rw [List.getElem?_eq_getElem (by omega)] at hn; simp at hn
      calc to2.val = to2.val.take at2.val := (List.take_of_length_le (by omega)).symm
        _ = src.val.take at2.val := ht2
        _ = src.val := List.take_of_length_le (by omega)
    · rename_i byte hb
      have hlt : at2.val < src.val.length := by
        by_contra hc; rw [List.getElem?_eq_none (by omega)] at hb; simp at hb
      obtain ⟨u, hu, huv⟩ := ok_of_spec (Slice.update_spec to2 at2 byte (by simp only [Slice.length]; omega))
      rw [hu]
      simp only [WP.spec_ok]
      rw [huv, Slice.set_val_eq]
      have hb' : src.val[at2.val] = byte := by
        rw [List.getElem?_eq_getElem hlt] at hb; exact Option.some.inj hb
      apply List.ext_getElem (by simp [hl2])
      intro j hj1 hj2
      rw [List.getElem_set]
      split
      · rename_i hj; subst hj; exact hb'.symm
      · have hjl : j < at2.val := by simp at hj1; omega
        have := congrArg (fun l => l[j]?) ht2
        simp only [List.getElem?_take, hjl, ↓reduceIte] at this
        rw [List.getElem?_eq_getElem (by simp at hj1; omega),
          List.getElem?_eq_getElem hj2] at this
        exact Option.some.inj this
  intro to3 hto3
  step with add_wide_spec sum tail1 as ⟨r, hr⟩
  exact ⟨by rw [hr, hs2, hev], hto3⟩

/-- `copy_rest`: the fewer than 64 bytes from `pos` copied and summed. -/
theorem copy_rest_spec (src dst : Slice U8) (sum : U64) (pos : Usize)
    (hi : CopyInv src.val dst.val sum pos.val) (h64 : src.val.length < pos.val + 64)
    (hsz : src.val.length + 8 ≤ Usize.max) :
    checksum.copy_rest src dst sum pos ⦃ r =>
      foldCarries r.1.val = foldCarries (leSum (evenPart src.val)) ∧ r.2.val = src.val ⦄ := by
  unfold checksum.copy_rest
  have hlen : src.val.length ≤ Usize.max := by scalar_tac
  have hp := hi.2.2.1
  obtain ⟨i, hi8, hiv⟩ := ok_of_spec (UScalar.add_spec (x := pos) (y := 8#usize) (by scalar_tac))
  rw [hi8, bind_ok]
  apply WP.spec_bind (Pₘ := fun r => CopyInv src.val r.1.val r.2.1 r.2.2.val ∧
    src.val.length < r.2.2.val + 8)
  · split
    · rename_i hle
      obtain ⟨o1, ho1, hp1⟩ := ok_of_spec (span_at_spec src pos 32#usize)
      rw [ho1, bind_ok]
      apply WP.spec_bind (Pₘ := fun r => CopyInv src.val r.1.val r.2.1 r.2.2.val ∧
        ((r.2.2.val = pos.val ∧ src.val.length < pos.val + 32) ∨ r.2.2.val = pos.val + 32))
      · exact copy_block_spec src dst sum pos 32#usize 4#usize (by simp) hi o1 hp1
      rintro ⟨to2, sum2, at2⟩ ⟨hi2, h2⟩
      simp only [uncurry_apply_pair] at *
      obtain ⟨o2, ho2, hp2⟩ := ok_of_spec (span_at_spec src at2 16#usize)
      rw [ho2, bind_ok]
      apply WP.spec_bind (Pₘ := fun r => CopyInv src.val r.1.val r.2.1 r.2.2.val ∧
        ((r.2.2.val = at2.val ∧ src.val.length < at2.val + 16) ∨ r.2.2.val = at2.val + 16))
      · exact copy_block_spec src to2 sum2 at2 16#usize 2#usize (by simp) hi2 o2 hp2
      rintro ⟨to3, sum3, at3⟩ ⟨hi3, h3⟩
      simp only [uncurry_apply_pair] at *
      obtain ⟨o3, ho3, hp3⟩ := ok_of_spec (span_at_spec src at3 8#usize)
      rw [ho3, bind_ok]
      apply WP.spec_mono (copy_block_spec src to3 sum3 at3 8#usize 1#usize (by simp) hi3 o3 hp3)
      rintro ⟨to4, sum4, at4⟩ ⟨hi4, h4⟩
      simp only at *
      refine ⟨hi4, ?_⟩
      have : (32#usize : Usize).val = 32 := by simp
      have : (16#usize : Usize).val = 16 := by simp
      have : (8#usize : Usize).val = 8 := by simp
      omega
    · rename_i hle
      simp only [WP.spec_ok]
      refine ⟨hi, ?_⟩
      have : ¬ i.val ≤ src.val.length := by simpa using hle
      have : (8#usize : Usize).val = 8 := by simp
      omega
  rintro ⟨to1, sum1, at1⟩ ⟨hi1, h1⟩
  exact copy_tail_spec src to1 sum1 at1 hi1 h1

/-- `copy_total_le` copies `src` into `dst`, which is as long, and answers
a number that folds as the little-endian words of `src` do, an odd last
byte left out. -/
theorem copy_total_le_spec (src dst : Slice U8) (h : src.val.length = dst.val.length)
    (hsz : src.val.length + 8 ≤ Usize.max) :
    checksum.copy_total_le src dst ⦃ r =>
      foldCarries r.1.val = foldCarries (leSum (evenPart src.val)) ∧ r.2.val = src.val ⦄ := by
  unfold checksum.copy_total_le
  obtain ⟨blocks, hw, hflat, hb, hrem⟩ := ok_of_spec
    (chunks_exact_spec src 128#usize (by simp))
  rcases blocks with ⟨bs, rem⟩
  simp only at hflat hb hrem
  have h128 : (128#usize : Usize).val = 128 := by simp
  rw [h128] at hb hrem
  rw [hw, bind_ok]
  have hlen := flatten_length bs 128 hb
  have hlen2 : (bs.map Slice.val).flatten.length + rem.val.length = src.val.length := by
    rw [← List.length_append, hflat]
  have z : (0#usize : Usize).val = 0 := by simp
  obtain ⟨⟨to1, total, pos⟩, hl, h1, h2, h3⟩ := ok_of_spec
    (copy_total_le_loop_spec bs rem dst 0#u64 0#usize 0 hb (by rw [z]; omega) rfl)
  rw [hl, bind_ok]
  simp only [uncurry_apply_pair] at h1 h2 h3 ⊢
  rw [z, Nat.zero_add] at h1 h2
  rw [Nat.zero_add] at h3
  rw [List.take_zero, List.nil_append] at h2
  have hpos : pos.val = (bs.map Slice.val).flatten.length := by rw [h1, hlen]; ring
  have hpre : src.val.take pos.val = (bs.map Slice.val).flatten := by
    rw [← hflat, hpos, List.take_left]
  have hinv : CopyInv src.val to1.val total pos.val := by
    have heven : ∀ x ∈ bs.map Slice.val, x.length % 2 = 0 := fun x hx => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx; rw [hb c hc]
    refine ⟨?_, ?_, by omega, by rw [h1]; omega, by rw [hpre]; exact h3⟩
    · rw [h2, List.length_append, List.length_drop]; omega
    · rw [hpre, h2, ← h1, List.take_left' hpos.symm]
  obtain ⟨o, ho, hpo⟩ := ok_of_spec (span_at_spec src pos 64#usize)
  rw [ho, bind_ok]
  apply WP.spec_bind (Pₘ := fun r => CopyInv src.val r.1.val r.2.1 r.2.2.val ∧
    ((r.2.2.val = pos.val ∧ src.val.length < pos.val + 64) ∨ r.2.2.val = pos.val + 64))
  · exact copy_block_spec src to1 total pos 64#usize 8#usize (by simp) hinv o hpo
  rintro ⟨to2, total1, at1⟩ ⟨hi2, h64⟩
  simp only at hi2 h64
  exact copy_rest_spec src to2 total1 at1 hi2 (by have : (64#usize : Usize).val = 64 := by simp
                                                  omega) hsz

/-! ## `copy` -/

/-- What `copy` does once a pending byte is paired: `run_tail` with the
rest copied as it is summed. -/
theorem copy_run_tail (s1 : checksum.Internet) (src to1 : Slice U8) (i : Usize)
    (hi : i.val ≤ src.val.length) (hs : s1.odd = none ∨ src.val.length ≤ i.val)
    (hlen : to1.val.length = src.val.length) (hpre : to1.val.take i.val = src.val.take i.val)
    (hsz : src.val.length + 8 ≤ Usize.max) :
    (do
      let rest ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice U8) src { start := i }
      let (s, index_mut_back) ←
        core.slice.index.Slice.index_mut
          (core.slice.index.SliceIndexRangeFromUsizeSlice U8) to1 { start := i }
      let (i2, s1') ← checksum.copy_total_le rest s
      let i3 ← checksum.fold_to_16 i2
      let i4 ← checksum.swapped i3
      let i5 ← checksum.add s1.sum i4
      let i6 := Slice.len rest
      let i7 := Slice.len rest
      let i8 ← i7 % 2#usize
      let i9 ← i6 - i8
      let o ← core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8) rest i9
      let (self2, to2) ←
        match o with
        | none => let to3 := index_mut_back s1'
                  ok ({ s1 with sum := i5 }, to3)
        | some byte =>
          do
          let self3 ←
            checksum.Internet.Insts.Fictionet_codecParseBytewise.byte { s1 with sum := i5 } byte
          let to3 := index_mut_back s1'
          ok (self3, to3)
      let i10 := Slice.len src
      ok (i10, self2, to2)) ⦃ p =>
        p.1.val = src.val.length ∧ p.2.1 = (src.val.drop i.val).foldl ibyte s1 ∧
          p.2.2.val = src.val ⦄ := by
  obtain ⟨rest, hr, hrv, hrl⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec { start := i } src hi)
  rw [Slice.index_SliceIndexRangeFromUsizeSliceInst, hr, bind_ok]
  obtain ⟨⟨sm, back⟩, hsm, hsmv, hsml, hback⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec { start := i } to1
      (by simp only [Slice.length]; omega))
  rw [Slice.index_mut_SliceIndexRangeFromUsizeSliceInst, hsm, bind_ok]
  simp only [uncurry_apply_pair]
  have hrv' : rest.val = src.val.drop i.val := hrv
  have hback' : ∀ s', (back s').val = to1.val.setSlice! i.val s'.val := hback
  obtain ⟨⟨t, cp⟩, hcp, ht, hcpv⟩ := ok_of_spec
    (copy_total_le_spec rest sm (by rw [hrv', hsmv]; simp; omega) (by rw [hrv']; simp; omega))
  rw [hcp, bind_ok]
  simp only [uncurry_apply_pair] at ht hcpv ⊢
  have hto2 : (back cp).val = src.val := by
    have hd0 : to1.val.drop (i.val + (src.val.drop i.val).length) = [] :=
      List.drop_eq_nil_of_le (by simp; omega)
    rw [hback', hcpv, hrv', setSlice_eq _ _ _ (by simp; omega), hpre, hd0, List.append_nil,
      List.take_append_drop]
  step with fold_to_16_spec as ⟨f, hf⟩
  rw [(swapped_spec f).1, bind_ok]
  have hrot := fold_swap t.val (evenPart rest.val) ht f hf
  step with add_spec as ⟨a, ha⟩
  have hlenr : rest.val.length ≤ Usize.max := by scalar_tac
  step as ⟨m, hm⟩
  step as ⟨e, he⟩
  rw [get_usize]
  have h16 : s1.sum.val < 65536 := by scalar_tac
  rcases Nat.mod_two_eq_zero_or_one rest.val.length with heven | hodd
  · rw [List.getElem?_eq_none (by simp at hm he ⊢; omega), bind_ok]
    simp only [bind_ok, uncurry_apply_pair, WP.spec_ok, Slice.len, ← hrv']
    refine ⟨by simp, ?_, hto2⟩
    rw [evenPart_even _ heven] at hrot
    rcases hs with hs | hs
    · obtain ⟨ho, hv⟩ := foldl_words rest.val s1 hs heven
      apply internet_ext
      · simp only [hv, ha, hrot, foldCarries_add_fold]
      · rw [ho, hs]
    · have hnil : rest.val = [] := by rw [hrv']; exact List.drop_eq_nil_of_le hs
      rw [hnil] at hrot ⊢
      apply internet_ext
      · simp only [words16, List.sum_nil, foldCarries_of_lt (show 0 < 65536 by norm_num)] at hrot
        simp only [List.foldl_nil]
        rw [ha, hrot, Nat.add_zero, foldCarries_of_lt h16]
      · rfl
  · have hlast : e.val < rest.val.length := by simp at hm he; omega
    rw [List.getElem?_eq_getElem hlast, bind_ok]
    have hs1 : s1.odd = none := by
      rcases hs with hs | hs
      · exact hs
      · exfalso
        have : rest.val = [] := by rw [hrv']; exact List.drop_eq_nil_of_le hs
        rw [this] at hodd; simp at hodd
    have hev := evenPart_last rest.val hodd
    have hevl : (evenPart rest.val).length % 2 = 0 := by
      unfold evenPart; simp; omega
    obtain ⟨ho, hv⟩ := foldl_words (evenPart rest.val) s1 hs1 hevl
    have hmid : (evenPart rest.val).foldl ibyte s1 = { s1 with sum := a } := by
      apply internet_ext
      · simp only [hv, ha, hrot, foldCarries_add_fold]
      · rw [ho, hs1]
    have he' : e.val = rest.val.length - 1 := by simp at hm he; omega
    simp only [byte_ok, bind_ok, uncurry_apply_pair, WP.spec_ok, Slice.len]
    refine ⟨by simp, ?_, hto2⟩
    rw [← hrv']
    conv_rhs => rw [hev]
    rw [List.foldl_append, hmid]
    simp only [List.foldl_cons, List.foldl_nil]
    congr 2

/-- `Internet::copy` copies `src` into `dst`, which is as long, and leaves
the state `byte` leaves taking the bytes one at a time, the state `run`
leaves (`run_spec`). -/
theorem copy_spec (s : checksum.Internet) (src dst : Slice U8)
    (h : src.val.length = dst.val.length) (hsz : src.val.length + 8 ≤ Usize.max) :
    checksum.Internet.copy s src dst ⦃ p =>
      p.1.val = src.val.length ∧ p.2.1 = src.val.foldl ibyte s ∧ p.2.2.val = src.val ⦄ := by
  unfold checksum.Internet.copy
  have hne : ¬ (Slice.len src != Slice.len dst) = true := by
    simp only [bne_iff_ne, ne_eq, not_not]
    apply UScalar.eq_of_val_eq; simpa using h
  simp only [hne, Bool.false_eq_true, ↓reduceIte, core.slice.Slice.is_empty, bind_ok]
  have hz : (0#usize : Usize).val = 0 := by simp
  by_cases hemp : src.length = 0
  · simp only [hemp, decide_true, ↓reduceIte, WP.spec_ok]
    have hs0 : src.val = [] := List.eq_nil_of_length_eq_zero hemp
    have hd0 : dst.val = [] := List.eq_nil_of_length_eq_zero (by rw [← h]; exact hemp)
    refine ⟨?_, by rw [hs0]; rfl, by rw [hd0, hs0]⟩
    simp
  simp only [hemp, decide_false, Bool.false_eq_true, ↓reduceIte]
  rcases hs : s.odd with _ | hb
  · simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      bind_ok, uncurry_apply_pair]
    apply WP.spec_mono (copy_run_tail s src dst 0#usize (by simp) (Or.inl hs) h.symm (by simp) hsz)
    rintro ⟨n, t, o⟩ ⟨h1, h2, h3⟩
    exact ⟨h1, by rw [h2, hz, List.drop_zero], h3⟩
  · simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte]
    rw [get_usize, bind_ok]
    rcases hr : src.val with _ | ⟨x, rest⟩
    · simp only [hz, List.getElem?_nil, bind_ok, uncurry_apply_pair]
      apply WP.spec_mono (copy_run_tail s src dst 0#usize (by simp) (Or.inr (by simp [hr]))
        h.symm (by simp) hsz)
      rintro ⟨n, t, o⟩ ⟨h1, h2, h3⟩
      exact ⟨by rw [h1, hr], by rw [h2, hr]; rfl, by rw [h3, hr]⟩
    · simp only [hz, List.getElem?_cons_zero]
      have hdl : 0 < dst.length := by simp only [Slice.length]; rw [← h, hr]; simp
      obtain ⟨u, hu, huv⟩ := ok_of_spec (Slice.update_spec dst 0#usize x (by rw [hz]; exact hdl))
      rw [hu, bind_ok, byte_ok, bind_ok, bind_ok]
      simp only [uncurry_apply_pair]
      have hul : u.val.length = src.val.length := by rw [huv, Slice.set_val_eq]; simp [h]
      have hut : u.val.take (1#usize : Usize).val = src.val.take (1#usize : Usize).val := by
        have h1 : (1#usize : Usize).val = 1 := by simp
        rw [h1, huv, Slice.set_val_eq, hz, hr]
        rcases hd : dst.val with _ | ⟨y, ys⟩
        · simp [hd] at hdl
        · simp
      apply WP.spec_mono (copy_run_tail (ibyte s x) src u 1#usize (by simp [hr])
        (Or.inl (ibyte_some s x hb hs).1) hul hut hsz)
      rintro ⟨n, t, o⟩ ⟨h1, h2, h3⟩
      exact ⟨by rw [h1, hr], by rw [h2, hr]; rfl, by rw [h3, hr]⟩

end CodecMeaning

#print axioms CodecMeaning.copy_spec
