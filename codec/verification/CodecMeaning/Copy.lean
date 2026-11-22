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
    simp only [core.slice.iter.IteratorChunksExact.next, bind_ok, WP.spec_ok]
    simp [hs, leSum]
  | cons b bs ih =>
    rw [checksum.copy_total_le_loop]
    simp only [core.slice.iter.IteratorChunksExact.next, bind_ok]
    have hl : b.val.length = 64 := hb b (by simp)
    simp only [List.length_cons] at hpos
    have hlen : dst.val.length ≤ Usize.max := by scalar_tac
    have htry : core.array.TryFromArrayCopySlice.try_from 64#usize core.marker.CopyU8 b =
        ok (.Ok (Array.from b.val (by simp [hl]))) := by
      unfold core.array.TryFromArrayCopySlice.try_from
      rw [dif_pos (by simp [Slice.length, hl])]
    rw [htry, bind_ok]
    simp only
    step as ⟨i, hi⟩
    step with core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec as
      ⟨sl, back, hsl, hsll, hback⟩
    · simp only [lift, bind_ok]
      step with core.slice.Slice.copy_from_slice.step_spec as ⟨s2, hs2⟩
      · simp only [Slice.length, Array.to_slice] at hsll ⊢
        rw [hsll, hi]; simp [hl]
      step with add_words_spec total b 8#usize (by simp [hl]) as ⟨t1, ht1⟩
      step as ⟨p1, hp1⟩
      have hto1 : (back s2).val = dst.val.take pos.val ++ b.val ++ dst.val.drop (pos.val + 64) := by
        rw [hback, Slice.setSlice!_val, hs2]
        simp only [Array.to_slice, Array.from]
        rw [setSlice_eq _ _ _ (by rw [hl]; omega), hl]
      have hto1l : (back s2).val.length = dst.val.length := by
        rw [hback]; simp
      apply WP.spec_mono (ih (back s2) t1 p1 (acc + leSum b.val) (fun x hx => hb x (by simp [hx]))
        (by rw [hto1l, hp1]; omega)
        (by rw [ht1, show 8 * (8#usize : Usize).val = 64 by simp,
          List.take_of_length_le (by omega)]; exact foldCarries_add_congr hs rfl))
      rintro ⟨r1, r2, r3⟩ ⟨h1, h2, h3⟩
      refine ⟨by rw [h1, hp1]; simp only [List.length_cons]; ring, ?_, ?_⟩
      · rw [h2, hto1, hp1]
        have ha : (dst.val.take pos.val).length = pos.val := by simp; omega
        rw [take_mid _ _ _ _ ha, hl]
        rw [show pos.val + 64 + 64 * bs.length = (pos.val + 64) + 64 * bs.length by ring]
        rw [drop_past _ _ _ (pos.val + 64) (64 * bs.length) (by simp [hl]; omega),
          List.drop_drop]
        simp only [List.map_cons, List.flatten_cons, List.length_cons, List.append_assoc]
        congr 3
        ring
      · rw [h3]
        simp only [List.map_cons, List.flatten_cons]
        rw [leSum_append _ _ (by simp [hl]), Nat.add_assoc]

end CodecMeaning
