module

public import CodecMeaning.Checksum

@[expose] public section

/-! # `checksum::Internet::copy`: copy and checksum in one pass

`copy_spec`: `Internet::copy` copies `from` into `to`, which is as long,
and leaves the state `run(from)` leaves, which is the state `byte` leaves
taking the bytes one at a time (`run_spec`). Its kernel `copy_total_le`
copies whole 64-byte blocks, adding each one's little-endian words as it
goes (`add_words`), then copies the rest and adds its words (`sum_rest`). -/

open Aeneas Aeneas.Std Result
open fictionet_codec CodecInputProofs Library Wire

set_option linter.unusedVariables false

namespace CodecMeaning

/-! ## `sum_rest` from any running total -/

/-- `block_spec` with a running total `acc` already in the sum. -/
theorem block_acc_spec (bytes : Slice U8) (sum : U64) (pos n k : Usize) (acc : Nat)
    (hn : n.val = 8 * k.val)
    (hpos : pos.val ≤ bytes.val.length) (hpe : pos.val % 2 = 0)
    (hs : foldCarries sum.val = foldCarries (acc + leSum (bytes.val.take pos.val)))
    (o : Option (Slice U8))
    (ho : match o with
      | none => bytes.val.length < pos.val + n.val
      | some p => pos.val + n.val ≤ bytes.val.length ∧
          p.val = (bytes.val.drop pos.val).take n.val) :
    (match o with
      | none => ok (sum, pos)
      | some span => do
        let s ← checksum.add_words sum span k
        let a ← pos + n
        ok (s, a)) ⦃ p =>
      p.2.val ≤ bytes.val.length ∧ p.2.val % 2 = 0 ∧
        foldCarries p.1.val = foldCarries (acc + leSum (bytes.val.take p.2.val)) ∧
        ((p.2.val = pos.val ∧ bytes.val.length < pos.val + n.val) ∨
          p.2.val = pos.val + n.val) ⦄ := by
  have hlen : bytes.val.length ≤ Usize.max := by scalar_tac
  rcases o with _ | span
  · simp only [WP.spec_ok] at ho ⊢
    refine ⟨hpos, hpe, hs, ?_⟩
    simp_all
  · simp only at ho ⊢
    obtain ⟨hfit, hspan⟩ := ho
    have hsl : span.val.length = n.val := by rw [hspan]; simp; omega
    step with add_words_spec sum span k (by omega) as ⟨s, hs1⟩
    step as ⟨a, ha⟩
    refine ⟨by omega, by omega, ?_, Or.inr ha⟩
    rw [ha, hs1, leSum_take_add _ _ _ hpe (by omega) hfit, ← hspan, ← hn,
      List.take_of_length_le (by omega), ← Nat.add_assoc]
    exact foldCarries_add_congr hs rfl

/-- `sum_rest_spec` with a running total `acc` already in the sum. -/
theorem sum_rest_acc_spec (bytes : Slice U8) (s1 : U64) (a1 : Usize) (acc : Nat)
    (ha1 : a1.val ≤ bytes.val.length) (ha1e : a1.val % 2 = 0)
    (hs1 : foldCarries s1.val = foldCarries (acc + leSum (bytes.val.take a1.val)))
    (hrest : bytes.val.length < a1.val + 64) :
    checksum.sum_rest bytes s1 a1 ⦃ s =>
      foldCarries s.val = foldCarries (acc + leSum (evenPart bytes.val)) ⦄ := by
  unfold checksum.sum_rest
  have hlen : bytes.val.length ≤ Usize.max := by scalar_tac
  obtain ⟨o1, ho1, hpost1⟩ := ok_of_spec (span_at_spec bytes a1 32#usize)
  rw [ho1, bind_ok]
  step with block_acc_spec bytes s1 a1 32#usize 4#usize acc (by simp) ha1 ha1e hs1 o1 hpost1
    as ⟨s2, a2, ha2, ha2e, hs2, hb2⟩
  obtain ⟨o2, ho2, hpost2⟩ := ok_of_spec (span_at_spec bytes a2 16#usize)
  rw [ho2, bind_ok]
  step with block_acc_spec bytes s2 a2 16#usize 2#usize acc (by simp) ha2 ha2e hs2 o2 hpost2
    as ⟨s3, a3, ha3, ha3e, hs3, hb3⟩
  obtain ⟨o3, ho3, hpost3⟩ := ok_of_spec (span_at_spec bytes a3 8#usize)
  rw [ho3, bind_ok]
  step with block_acc_spec bytes s3 a3 8#usize 1#usize acc (by simp) ha3 ha3e hs3 o3 hpost3
    as ⟨s4, a4, ha4, ha4e, hs4, hb4⟩
  have h8 : bytes.val.length < a4.val + 8 := by omega
  have h4 : (4#usize : Usize).val = 4 := by simp
  have h2 : (2#usize : Usize).val = 2 := by simp
  obtain ⟨o4, ho4, hpost4⟩ := ok_of_spec (span_at_spec bytes a4 4#usize)
  rw [ho4, bind_ok]
  rcases o4 with _ | quad
  · simp only at hpost4
    rw [h4] at hpost4
    simp only
    obtain ⟨o5, ho5, hpost5⟩ := ok_of_spec (span_at_spec bytes a4 2#usize)
    rw [ho5, bind_ok]
    rcases o5 with _ | pair
    · simp only [WP.spec_ok] at hpost5 ⊢
      rw [h2] at hpost5
      unfold evenPart
      rw [show bytes.val.length - bytes.val.length % 2 = a4.val by omega]
      exact hs4
    · simp only at hpost5 ⊢
      obtain ⟨hfit, hpair⟩ := hpost5
      rw [h2] at hfit hpair
      have hpl : pair.val.length = 2 := by rw [hpair]; simp; omega
      step with le_pair_spec pair hpl as ⟨x, hx, _⟩
      apply WP.spec_mono (add_wide_spec s4 x)
      intro r hr
      rw [hr, hx]
      unfold evenPart
      rw [show bytes.val.length - bytes.val.length % 2 = a4.val + 2 by omega,
        leSum_take_add _ _ _ ha4e (by norm_num) hfit, ← hpair, ← Nat.add_assoc]
      exact foldCarries_add_congr hs4 rfl
  · simp only at hpost4
    obtain ⟨hfit4, hquad⟩ := hpost4
    rw [h4] at hfit4 hquad
    have hql : quad.val.length = 4 := by rw [hquad]; simp; omega
    simp only
    step with le_quad_spec quad hql as ⟨q, hq⟩
    step as ⟨i, hi⟩
    have hqlt : q.val < 4294967296 := by rw [hq]; exact leNat_four_lt _ hql
    have hquad4 : foldCarries (acc + leSum (bytes.val.take (a4.val + 4))) =
        foldCarries ((acc + leSum (bytes.val.take a4.val)) + q.val) := by
      rw [leSum_take_add _ _ _ ha4e (by norm_num) hfit4, ← hquad, hq, ← Nat.add_assoc]
      exact foldCarries_add_congr rfl (leNat_four _ hql).symm
    obtain ⟨o5, ho5, hpost5⟩ := ok_of_spec (span_at_spec bytes i 2#usize)
    rw [ho5, bind_ok]
    rcases o5 with _ | pair
    · simp only [bind_ok] at hpost5 ⊢
      rw [h2] at hpost5
      apply WP.spec_mono (add_wide_spec s4 q)
      intro r hr
      rw [hr]
      unfold evenPart
      rw [show bytes.val.length - bytes.val.length % 2 = a4.val + 4 by omega, hquad4]
      exact foldCarries_add_congr hs4 rfl
    · simp only at hpost5 ⊢
      obtain ⟨hfit, hpair⟩ := hpost5
      rw [h2] at hfit hpair
      have hpl : pair.val.length = 2 := by rw [hpair]; simp; omega
      step with le_pair_spec pair hpl as ⟨x, hx, hxlt⟩
      step as ⟨t, ht⟩
      apply WP.spec_mono (add_wide_spec s4 t)
      intro r hr
      rw [hr, ht, hx]
      unfold evenPart
      rw [show bytes.val.length - bytes.val.length % 2 = i.val + 2 by omega,
        leSum_take_add _ _ _ (by omega) (by norm_num) hfit, ← hpair, hi]
      calc foldCarries (s4.val + (q.val + leSum pair.val))
          = foldCarries ((s4.val + q.val) + leSum pair.val) := by rw [Nat.add_assoc]
        _ = foldCarries (((acc + leSum (bytes.val.take a4.val)) + q.val) + leSum pair.val) :=
          foldCarries_add_congr (foldCarries_add_congr hs4 rfl) rfl
        _ = foldCarries ((acc + leSum (bytes.val.take (a4.val + 4))) + leSum pair.val) :=
          foldCarries_add_congr hquad4.symm rfl
        _ = foldCarries (acc + (leSum (bytes.val.take (a4.val + 4)) + leSum pair.val)) := by
          rw [Nat.add_assoc]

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
    (hb : ∀ x ∈ bs, x.val.length = 64)
    (hpos : pos.val + 64 * bs.length ≤ dst.val.length)
    (hs : foldCarries total.val = foldCarries acc) :
    checksum.copy_total_le_loop { chunks := bs, remainder := rem } dst total pos ⦃ r =>
      r.2.2.val = pos.val + 64 * bs.length ∧
      r.1.val = dst.val.take pos.val ++ (bs.map Slice.val).flatten ++
        dst.val.drop (pos.val + 64 * bs.length) ∧
      foldCarries r.2.1.val = foldCarries (acc + leSum (bs.map Slice.val).flatten) ⦄ := by
  induction bs generalizing dst total pos acc with
  | nil =>
    rw [checksum.copy_total_le_loop]
    simp only [core.slice.iter.IteratorChunksExact.next, bind_ok, uncurry_apply_pair, WP.spec_ok]
    simp [hs, leSum]
  | cons b bs ih =>
    rw [checksum.copy_total_le_loop]
    simp only [core.slice.iter.IteratorChunksExact.next, bind_ok, uncurry_apply_pair]
    have hl : b.val.length = 64 := hb b (by simp)
    simp only [List.length_cons] at hpos
    have hlen : dst.val.length ≤ Usize.max := by scalar_tac
    have htry : core.array.TryFromArrayCopySlice.try_from 64#usize core.marker.CopyU8 b =
        ok (.Ok (Array.from b.val (by simp [hl]))) := by
      unfold core.array.TryFromArrayCopySlice.try_from
      have hl' : b.length = 64#usize := by simp [Slice.length, hl]
      simp only [hl', ↓reduceDIte]
    rw [htry, bind_ok]
    simp only
    step as ⟨i, hi⟩
    step with core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec as
      ⟨slb, hsl, hsll, hback⟩
    · obtain ⟨sl, back⟩ := slb
      simp only [lift, bind_ok, uncurry_apply_pair] at hsl hsll hback ⊢
      step with core.slice.Slice.copy_from_slice.step_spec as ⟨s2, hs2⟩
      step with add_words_spec total b 8#usize (by simp [hl]) as ⟨t1, ht1⟩
      step as ⟨p1, hp1⟩
      have hto1 : (back s2).val = dst.val.take pos.val ++ b.val ++ dst.val.drop (pos.val + 64) := by
        have hv2 : s2.val = b.val := by rw [hs2, Array.val_to_slice, Array.from_val]
        rw [hback, Slice.setSlice!_val, hv2, setSlice_eq _ _ _ (by rw [hl]; omega), hl]
      have hto1l : (back s2).val.length = dst.val.length := by
        rw [hback]; simp
      apply WP.spec_mono (ih (back s2) t1 p1 (acc + leSum b.val) (fun x hx => hb x (by simp [hx]))
        (by rw [hto1l, hp1]; omega)
        (by rw [ht1, show 8 * 8 = 64 by rfl,
          List.take_of_length_le (by omega)]; exact foldCarries_add_congr hs rfl))
      rintro ⟨r1, r2, r3⟩ ⟨h1, h2, h3⟩
      refine ⟨by rw [h1, hp1]; simp only [List.length_cons]; omega, ?_, ?_⟩
      · rw [h2, hto1, hp1]
        have ha : (dst.val.take pos.val).length = pos.val := by simp; omega
        have tm := take_mid (dst.val.take pos.val) b.val (dst.val.drop (pos.val + 64)) pos.val ha
        rw [hl] at tm
        rw [tm, drop_past _ _ _ (pos.val + 64) (64 * bs.length) (by simp [hl]; omega),
          List.drop_drop]
        simp only [List.map_cons, List.flatten_cons, List.length_cons, List.append_assoc]
        congr 3
        ring_nf
      · rw [h3]
        simp only [List.map_cons, List.flatten_cons]
        rw [leSum_append _ _ (by simp [hl]), Nat.add_assoc]

/-- `copy_total_le` copies `src` into `dst`, which is as long, and answers
a number that folds as the little-endian words of `src` do, an odd last
byte left out. -/
theorem copy_total_le_spec (src dst : Slice U8) (h : src.val.length = dst.val.length) :
    checksum.copy_total_le src dst ⦃ r =>
      foldCarries r.1.val = foldCarries (leSum (evenPart src.val)) ∧ r.2.val = src.val ⦄ := by
  unfold checksum.copy_total_le
  obtain ⟨blocks, hw, hflat, hb, hrem⟩ := ok_of_spec
    (chunks_exact_spec src 64#usize (by simp))
  rcases blocks with ⟨bs, rem⟩
  simp only at hflat hb hrem
  have h64 : (64#usize : Usize).val = 64 := by simp
  rw [h64] at hb hrem
  rw [hw, bind_ok]
  have hlen := flatten_length bs 64 hb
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
  have hpos : pos.val = (bs.map Slice.val).flatten.length := by rw [h1, hlen]; omega
  have hposle : pos.val ≤ src.val.length := by omega
  have hsrc : src.val.drop pos.val = rem.val := by
    rw [← hflat, hpos, List.drop_left]
  have hpre : src.val.take pos.val = (bs.map Slice.val).flatten := by
    rw [← hflat, hpos, List.take_left]
  have hto1 : to1.val = (bs.map Slice.val).flatten ++ dst.val.drop pos.val := by
    rw [h2, h1]
  have hto1l : to1.val.length = src.val.length := by
    rw [hto1, List.length_append, List.length_drop]; omega
  obtain ⟨to2, hto2, hto2v⟩ : ∃ to2,
      (if pos < Slice.len src then do
          let (s, index_mut_back) ←
            core.slice.index.Slice.index_mut
              (core.slice.index.SliceIndexRangeFromUsizeSlice U8) to1 { start := pos }
          let s1 ← core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeFromUsizeSlice U8) src { start := pos }
          let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
          ok (index_mut_back s2)
        else ok to1) = ok to2 ∧ to2.val = src.val := by
    split
    · have hp : pos.val ≤ to1.length := by simp only [Slice.length]; omega
      obtain ⟨⟨sm, back⟩, hsm, hsmv, hsml, hback⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec { start := pos } to1 hp)
      obtain ⟨s1, hs1, hs1v, hs1l⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec { start := pos } src
          (by simp only [Slice.length]; omega))
      have hcp : core.slice.Slice.copy_from_slice core.marker.CopyU8 sm s1 = ok s1 := by
        obtain ⟨s2, hs2, hs2v⟩ := ok_of_spec
          (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 sm s1
            (by rw [hsml, hs1l]; simp only [Slice.length]; omega))
        rw [hs2, hs2v]
      refine ⟨back s1, ?_, ?_⟩
      · simp only [Slice.index_mut_SliceIndexRangeFromUsizeSliceInst,
          Slice.index_SliceIndexRangeFromUsizeSliceInst, hsm, hs1, bind_ok, uncurry_apply_pair, hcp]
      · have hfl : (bs.map Slice.val).flatten.length = pos.val := hpos.symm
        have hdl : (src.val.drop pos.val).length = src.val.length - pos.val := by simp
        have hback' : ∀ s', (back s').val = to1.val.setSlice! pos.val s'.val := hback
        have hs1v' : s1.val = src.val.drop pos.val := hs1v
        have hd0 : to1.val.drop (pos.val + (src.val.length - pos.val)) = [] :=
          List.drop_eq_nil_of_le (by rw [hto1l]; omega)
        rw [hback', hs1v', setSlice_eq _ _ _ (by rw [hdl, hto1l]; omega), hdl, hd0,
          List.append_nil, hto1,
          List.take_left' hfl, ← hpre, List.take_append_drop]
    · rename_i hge
      refine ⟨to1, rfl, ?_⟩
      have hpe : pos.val = src.val.length := by
        have : ¬ pos.val < src.val.length := by simpa using hge
        omega
      rw [hto1, List.drop_eq_nil_of_le (by omega), List.append_nil, ← hpre, hpe,
        List.take_length]
  rw [hto2, bind_ok]
  obtain ⟨sr, hsr, hsrv, hsrl⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec { start := pos } src
      (by simp only [Slice.length]; omega))
  rw [Slice.index_SliceIndexRangeFromUsizeSliceInst, hsr, bind_ok]
  rw [hsrc] at hsrv
  step with sum_rest_acc_spec sr total 0#usize (leSum (bs.map Slice.val).flatten)
    (by simp) (by simp) (by rw [z, List.take_zero]; simpa [leSum] using h3)
    (by rw [hsrv, z]; omega) as ⟨r, hr⟩
  refine ⟨?_, hto2v⟩
  rw [hr, hsrv, ← hflat]
  have heven : ∀ x ∈ bs.map Slice.val, x.length % 2 = 0 := fun x hx => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx; rw [hb c hc]
  rw [evenPart_append _ _ (flatten_even _ heven), leSum_append _ _ (flatten_even _ heven)]

/-! ## `copy` -/

/-- What `copy` does once a pending byte is paired: `run_tail` with the
rest copied as it is summed. -/
theorem copy_tail (s1 : checksum.Internet) (src to1 : Slice U8) (i : Usize)
    (hi : i.val ≤ src.val.length) (hs : s1.odd = none ∨ src.val.length ≤ i.val)
    (hlen : to1.val.length = src.val.length) (hpre : to1.val.take i.val = src.val.take i.val) :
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
    (copy_total_le_spec rest sm (by rw [hrv', hsmv]; simp; omega))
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
    (h : src.val.length = dst.val.length) :
    checksum.Internet.copy s src dst ⦃ p =>
      p.1.val = src.val.length ∧ p.2.1 = src.val.foldl ibyte s ∧ p.2.2.val = src.val ⦄ := by
  unfold checksum.Internet.copy
  have hne : ¬ (Slice.len src != Slice.len dst) = true := by
    simp only [bne_iff_ne, ne_eq, not_not]
    apply UScalar.eq_of_val_eq; simpa using h
  simp only [hne]
  have hz : (0#usize : Usize).val = 0 := by simp
  rcases hs : s.odd with _ | hb
  · simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      bind_ok, uncurry_apply_pair]
    apply WP.spec_mono (copy_tail s src dst 0#usize (by simp) (Or.inl hs) h.symm (by simp))
    rintro ⟨n, t, o⟩ ⟨h1, h2, h3⟩
    exact ⟨h1, by rw [h2, hz, List.drop_zero], h3⟩
  · simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte]
    rw [get_usize, bind_ok]
    rcases hr : src.val with _ | ⟨x, rest⟩
    · simp only [hz, List.getElem?_nil, bind_ok, uncurry_apply_pair]
      apply WP.spec_mono (copy_tail s src dst 0#usize (by simp) (Or.inr (by simp [hr]))
        h.symm (by simp))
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
      apply WP.spec_mono (copy_tail (ibyte s x) src u 1#usize (by simp [hr])
        (Or.inl (ibyte_some s x hb hs).1) hul hut)
      rintro ⟨n, t, o⟩ ⟨h1, h2, h3⟩
      exact ⟨by rw [h1, hr], by rw [h2, hr]; rfl, by rw [h3, hr]⟩

end CodecMeaning

#print axioms CodecMeaning.copy_spec
