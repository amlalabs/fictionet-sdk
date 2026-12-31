module

public import CodecMeaning.Checksum.Folding
public import CodecMeaning.Effect.AddWide
public import CodecMeaning.Effect.LeQuad
public import CodecMeaning.Effect.SumLe
public import CodecMeaning.Effect.SumLeHalves
public import CodecMeaning.Effect.TotalBlocks
import all FictionetCodec.Groups.checksum_sum_le_widened_loop0
public import CodecMeaning.Constants

@[expose] public section

/-! # Internet checksum word loops, block sums, and wide addition -/

open Aeneas Aeneas.Std Result
open fictionet_codec CodecInputProofs Library Wire

namespace CodecMeaning

/-! ## Words eight bytes at a time -/

theorem toChunksExact_parts {α : Type} (n : Nat) (hn : 0 < n) (l : List α) :
    (List.toChunksExact n hn l).1.flatten ++ (List.toChunksExact n hn l).2 = l ∧
      (∀ c ∈ (List.toChunksExact n hn l).1, c.length = n) ∧
      (List.toChunksExact n hn l).2.length < n := by
  induction hk : l.length using Nat.strong_induction_on generalizing l with
  | _ k ih =>
    unfold List.toChunksExact
    by_cases hl : l.length < n
    · simp [hl]
    · simp only [hl, ↓reduceDIte]
      obtain ⟨h1, h2, h3⟩ := ih (l.drop n).length (by simp; omega) (l.drop n) rfl
      refine ⟨?_, ?_, h3⟩
      · rw [List.flatten_cons, List.append_assoc, h1, List.take_append_drop]
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · simp; omega
        · exact h2 c hc
theorem chunks_exact_spec (s : Slice U8) (n : Usize) (hn : n.val > 0) :
    core.slice.Slice.chunks_exact s n ⦃ c =>
      (c.chunks.map Slice.val).flatten ++ c.remainder.val = s.val ∧
        (∀ x ∈ c.chunks, x.val.length = n.val) ∧ c.remainder.val.length < n.val ⦄ := by
  unfold core.slice.Slice.chunks_exact
  simp only [hn, ↓reduceDIte, WP.spec_ok, Slice.from_val]
  obtain ⟨h1, h2, h3⟩ := toChunksExact_parts n.val hn s.val
  have hmap : ((List.toChunksExact n.val hn s.val).1.attach.map
      (fun x => match x with
        | ⟨c, hc⟩ => Slice.from c (by
            have := List.toChunksExact_chunk_length hn s.val c hc
            scalar_tac))).map Slice.val =
      (List.toChunksExact n.val hn s.val).1 := by
    rw [List.map_map]
    conv_rhs => rw [← List.attach_map_subtype_val (List.toChunksExact _ hn s.val).1]
    apply List.map_congr_left
    intro x _
    simp
  refine ⟨by rw [hmap, h1], ?_, h3⟩
  intro x hx
  obtain ⟨⟨c, hc⟩, _, rfl⟩ := List.mem_map.mp hx
  simp only [Slice.from_val]
  rw [h2 c hc]

theorem sum_le_loop0_run_spec (cs : List (Slice U8)) (rem : Slice U8) (full high : U64)
    (h8 : ∀ x ∈ cs, x.val.length = 8)
    (hb : high.val + cs.length * 4294967295 < 18446744073709551616) :
    ∃ (f g : U64),
      CodecEffect.SumLeHalvesLoop0Run { chunks := cs, remainder := rem } full high (f, g) ∧
        f.val = (full.val + (cs.map fun c => leNat c.val).sum) % 18446744073709551616 ∧
        g.val = high.val + (cs.map fun c => leNat c.val / 4294967296).sum := by
  induction cs generalizing full high with
  | nil =>
    have hlt : full.val < 18446744073709551616 := by scalar_tac
    have hnext := Library.chunks_exact_next_nil
      ({ chunks := [], remainder := rem } : core.slice.iter.ChunksExact U8) rfl
    exact ⟨full, high, .done hnext, by simp [Nat.mod_eq_of_lt hlt], by simp⟩
  | cons c cs ih =>
    have hnext := Library.chunks_exact_next_cons
      ({ chunks := c :: cs, remainder := rem } : core.slice.iter.ChunksExact U8) c cs rfl
    have hc : c.val.length = 8 := h8 c (by simp)
    have hv := leNat_eight_lt c.val hc
    obtain ⟨v, hvw, hv1⟩ := ok_of_spec (le_word_spec c hc)
    have hrw := CodecEffect.le_word_to_run hvw
    obtain ⟨i, hi, hiv0, _⟩ := ok_of_spec
      (UScalar.ShiftRight_IScalar_spec (x := v) (y := 32#i32) (by scalar_tac) (by scalar_tac))
    have hu : UScalar.size UScalarTy.U64 = 18446744073709551616 := by scalar_tac
    have hiv : i.val = leNat c.val / 4294967296 := by
      rw [hiv0, hv1, Nat.shiftRight_eq_div_pow]
      rfl
    have hilt : i.val ≤ 4294967295 := by omega
    simp only [List.length_cons] at hb
    obtain ⟨f, g, hrest, h2, h3⟩ :=
      ih (core.num.U64.wrapping_add full v) (core.num.U64.wrapping_add high i)
        (fun x hx => h8 x (by simp [hx])) (by
          rw [core.num.U64.wrapping_add_val_eq, hu, Nat.mod_eq_of_lt (by omega)]; omega)
    refine ⟨f, g, .step hnext (.mk hrw hi) hrest, ?_, ?_⟩
    · rw [h2, core.num.U64.wrapping_add_val_eq, hu, hv1]
      simp only [List.map_cons, List.sum_cons]
      rw [Nat.mod_add_mod]
      congr 1
      ring
    · rw [h3, core.num.U64.wrapping_add_val_eq, hu, Nat.mod_eq_of_lt (by omega), hiv]
      simp only [List.map_cons, List.sum_cons]
      ring

/-- `byte_in` gives the byte at `i` of a span that long. -/
theorem byte_in_step (span : Slice U8) (i : Usize) (h : i.val < span.val.length) :
    checksum.byte_in span i ⦃ b => b = span.val[i.val] ⦄ := by
  rw [byte_in_spec span i h]
  simp

theorem sum_le_loop1_run_spec (ps : List (Slice U8)) (rem : Slice U8) (sum : U64)
    (h2 : ∀ x ∈ ps, x.val.length = 2)
    (hb : sum.val + ps.length * 65535 < 18446744073709551616) :
    ∃ (s : U64),
      CodecEffect.SumLeHalvesLoop1Run { chunks := ps, remainder := rem } sum s ∧
        s.val = sum.val + (ps.map fun p => leSum p.val).sum := by
  induction ps generalizing sum with
  | nil =>
    have hnext := Library.chunks_exact_next_nil
      ({ chunks := [], remainder := rem } : core.slice.iter.ChunksExact U8) rfl
    exact ⟨sum, .done hnext, by simp⟩
  | cons p ps ih =>
    have hnext := Library.chunks_exact_next_cons
      ({ chunks := p :: ps, remainder := rem } : core.slice.iter.ChunksExact U8) p ps rfl
    have hp : p.val.length = 2 := h2 p (by simp)
    have hb0ok := byte_in_spec p 0#usize (by simp [hp])
    have hb1ok := byte_in_spec p 1#usize (by simp [hp])
    have hrb0 := CodecEffect.byte_in_to_run hb0ok
    have hrb1 := CodecEffect.byte_in_to_run hb1ok
    have hw : (core.num.U16.from_le_bytes (Array.make 2#usize [p.val[0], p.val[1]])).val =
        leSum p.val := by
      rw [u16_from_le_bytes]
      obtain ⟨a, b, hab⟩ : ∃ a b, p.val = [a, b] := by
        match p.val, hp with
        | [a, b], _ => exact ⟨a, b, rfl⟩
      simp only [Array.make, hab, List.getElem_cons_zero, List.getElem_cons_succ, leSum, Array.from_val, leNat]
      ring
    have hwlt : leSum p.val ≤ 65535 := by
      rw [← hw]; scalar_tac
    have hf := core.convert.num.FromU64U16.from_val_eq
      (core.num.U16.from_le_bytes (Array.make 2#usize [p.val[0], p.val[1]]))
    simp only [List.length_cons] at hb
    obtain ⟨s1, hs1ok, hs1⟩ := ok_of_spec
      (U64.add_spec (x := sum)
        (y := core.convert.num.FromU64U16.from
          (core.num.U16.from_le_bytes (Array.make 2#usize [p.val[0], p.val[1]])))
        (by scalar_tac))
    obtain ⟨s, hrest, hs⟩ := ih s1 (fun x hx => h2 x (by simp [hx])) (by rw [hs1, hf, hw]; omega)
    refine ⟨s, .step hnext (.mk hrb0 hrb1 hs1ok) hrest, ?_⟩
    rw [hs, hs1, hf, hw]
    simp only [List.map_cons, List.sum_cons]
    ring


theorem wrap_sub (S L H : Nat) (hS : S = L + 4294967296 * H) (hL : L < 18446744073709551616) :
    (S % 18446744073709551616 + (18446744073709551616 - H * 4294967296 % 18446744073709551616)) %
      18446744073709551616 = L := by
  have ha := Nat.div_add_mod (H * 4294967296) 18446744073709551616
  have hr := Nat.mod_lt (H * 4294967296) (show 0 < 18446744073709551616 by norm_num)
  generalize H * 4294967296 % 18446744073709551616 = r at ha hr
  generalize H * 4294967296 / 18446744073709551616 = q at ha
  have hS' : S = L + r + 18446744073709551616 * q := by omega
  subst hS'
  rw [show L + r + 18446744073709551616 * q = (L + r) + q * 18446744073709551616 by ring,
    Nat.add_mul_mod_self_right]
  by_cases hc : L + r < 18446744073709551616
  · rw [Nat.mod_eq_of_lt hc,
      show L + r + (18446744073709551616 - r) = L + 1 * 18446744073709551616 by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hL]
  · rw [Nat.mod_eq_sub_mod (by omega : 18446744073709551616 ≤ L + r),
      Nat.mod_eq_of_lt (by omega : L + r - 18446744073709551616 < 18446744073709551616),
      show L + r - 18446744073709551616 + (18446744073709551616 - r) = L by omega,
      Nat.mod_eq_of_lt hL]

theorem flatten_length (cs : List (Slice U8)) (n : Nat) (h : ∀ x ∈ cs, x.val.length = n) :
    (cs.map Slice.val).flatten.length = cs.length * n := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
    rw [h c (by simp), ih (fun x hx => h x (by simp [hx]))]
    ring

/-- `sum_le_halves` adds the little-endian 16-bit words of up to 2^30 bytes,
an odd last byte left out, into a number that folds as their sum does. -/
theorem sum_le_halves_spec (bytes : Slice U8) (h : bytes.val.length ≤ 1073741824) :
    checksum.sum_le_halves bytes ⦃ s =>
      foldCarries s.val = foldCarries (leSum (evenPart bytes.val)) ∧
        s.val < 2305843009213693952 ⦄ := by
  obtain ⟨words, hw, hflat, h8, hrem⟩ := ok_of_spec (chunks_exact_spec bytes 8#usize (by simp))
  rcases words with ⟨cs, rem⟩
  simp only at hflat h8 hrem
  have hlen := flatten_length cs 8 (by simpa using h8)
  have hlen2 : (cs.map Slice.val).flatten.length + rem.val.length = bytes.val.length := by
    rw [← List.length_append, hflat]
  have hn : cs.length ≤ 134217728 := by omega
  have hlt : ∀ c ∈ cs, leNat c.val < 18446744073709551616 :=
    fun c hc => leNat_eight_lt c.val (by simpa using h8 c hc)
  have hS := sum_div_mod (fun c : Slice U8 => leNat c.val) 4294967296 cs
  have hL := sum_le_of_lt (fun c : Slice U8 => leNat c.val % 4294967296) 4294967296 cs
    (fun c _ => Nat.mod_lt _ (by norm_num))
  have hH := sum_le_of_lt (fun c : Slice U8 => leNat c.val / 4294967296) 4294967296 cs
    (fun c hc => by have := hlt c hc; omega)
  obtain ⟨full, high, hloop0, hfull, hhigh⟩ :=
    sum_le_loop0_run_spec cs rem 0#u64 0#u64 (fun x hx => by simpa using h8 x hx) (by simp; omega)
  simp only [UScalar.ofNatCore_val_eq, Nat.zero_add] at hfull hhigh
  rw [hS] at hfull
  have hfold : foldCarries (cs.map fun c => leNat c.val).sum =
      foldCarries ((cs.map Slice.val).flatten |> leSum) := by
    rw [leSum_flatten _ (fun x hx => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx; rw [h8 c hc]; rfl), List.map_map]
    exact foldCarries_sum_congr _ _ cs (fun c hc => leNat_eight c.val (by simpa using h8 c hc))
  rw [hS] at hfold
  generalize (cs.map fun c => leNat c.val % 4294967296).sum = L at hS hL hfull hfold
  generalize (cs.map fun c => leNat c.val / 4294967296).sum = H at hS hH hfull hhigh hfold
  have hu : UScalar.size UScalarTy.U64 = 18446744073709551616 := by scalar_tac
  obtain ⟨i, hiok, hi, _⟩ := ok_of_spec
    (U64.ShiftLeft_IScalar_spec high 32#i32 (by decide) (by decide))
  have hi1 : (core.num.U64.wrapping_sub full i).val = L := by
    have hsz : U64.size = 18446744073709551616 := by scalar_tac
    have h32 : (2 : Nat) ^ (32#i32 : I32).toNat = 4294967296 := by decide
    rw [core.num.U64.wrapping_sub_val_eq, hu, hfull, hi, hhigh, hsz, Nat.shiftLeft_eq, h32]
    exact wrap_sub _ L H rfl (by omega)
  obtain ⟨sum, hsumok, hsum⟩ := ok_of_spec
    (U64.add_spec (x := core.num.U64.wrapping_sub full i) (y := high) (by scalar_tac))
  have hremok : core.slice.iter.ChunksExact.getRemainder
      ({ chunks := [], remainder := rem } : core.slice.iter.ChunksExact U8) = ok rem := rfl
  obtain ⟨pw, hpw, hpflat, hp2, hprem⟩ := ok_of_spec (chunks_exact_spec rem 2#usize (by simp))
  rcases pw with ⟨ps, r2⟩
  simp only at hpflat hp2 hprem
  have hplen := flatten_length ps 2 (by simpa using hp2)
  have hplen2 : (ps.map Slice.val).flatten.length + r2.val.length = rem.val.length := by
    rw [← List.length_append, hpflat]
  have hpn : ps.length ≤ 3 := by simp at hrem; omega
  rw [hi1] at hsum
  obtain ⟨s, hloop1, hs⟩ :=
    sum_le_loop1_run_spec ps r2 sum (fun x hx => by simpa using hp2 x hx) (by omega)
  have hrun : CodecEffect.SumLeHalvesRun bytes s :=
    .mk (.mk hw hloop0 hiok hsumok) (.mk hremok hpw hloop1)
  have hok := CodecEffect.sum_le_halves_of_run hrun
  rw [hok, WP.spec_ok]
  have hP := sum_le_of_lt (fun p : Slice U8 => leSum p.val) 65536 ps (fun p hp => by
    obtain ⟨a, b, hab⟩ : ∃ a b, p.val = [a, b] := by
      match p.val, (by simpa using hp2 p hp : p.val.length = 2) with
      | [a, b], _ => exact ⟨a, b, rfl⟩
    rw [hab]; simp only [leSum]; scalar_tac)
  refine ⟨?_, by omega⟩
  have heven : ∀ x ∈ ps.map Slice.val, x.length % 2 = 0 := fun x hx => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    have := hp2 c hc
    simp only [UScalar.ofNatCore_val_eq] at this
    omega
  have heven8 : ∀ x ∈ cs.map Slice.val, x.length % 2 = 0 := fun x hx => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    have := h8 c hc
    simp only [UScalar.ofNatCore_val_eq] at this
    omega
  have hsplit : evenPart bytes.val = (cs.map Slice.val).flatten ++ (ps.map Slice.val).flatten := by
    rw [← hflat, ← hpflat, evenPart_append _ _ (flatten_even _ heven8),
      evenPart_append _ _ (flatten_even _ heven), evenPart_short _ (by simpa using hprem),
      List.append_nil]
  rw [hsplit, leSum_append _ _ (flatten_even _ heven8), leSum_flatten _ heven, List.map_map,
    hs, hsum, hhigh]
  have hcomp : (ps.map (leSum ∘ Slice.val)).sum = (ps.map fun p => leSum p.val).sum := rfl
  rw [hcomp]
  generalize (ps.map fun p => leSum p.val).sum = P
  rw [show L + H + P = (L + P) + H by ring, ← foldCarries_carry32,
    show L + P + H * 4294967296 = (L + 4294967296 * H) + P by ring]
  exact foldCarries_add_congr hfold rfl


/-! ## Words four bytes at a time (aarch64) -/

theorem u32_from_le_bytes (a : Array U8 4#usize) :
    (core.num.U32.from_le_bytes a).val = leNat a.val := by
  rw [← UScalar.bv_toNat]
  unfold core.num.U32.from_le_bytes
  dsimp only
  rw [BitVec.toNat_cast, fromLEBytes_toNat, leBits_map]

private theorem read_quad (quad : Slice U8) (h : quad.val.length = 4) :
    ∃ word : Array U8 4#usize,
      core.array.TryFromArrayCopySlice.try_from 4#usize core.marker.CopyU8 quad = ok (.Ok word) ∧
      (core.convert.num.FromU64U32.from (core.num.U32.from_le_bytes word)).val = leNat quad.val := by
  have hfl : quad.length = (4#usize : Usize).val := by simpa [Slice.length] using h
  simp only [core.array.TryFromArrayCopySlice.try_from, hfl, ↓reduceDIte]
  refine ⟨_, rfl, ?_⟩
  rw [core.convert.num.FromU64U32.from_val_eq, u32_from_le_bytes]
  simp

/-- `le_quad` reads four bytes as one little-endian number. -/
theorem le_quad_spec (quad : Slice U8) (h : quad.val.length = 4) :
    checksum.le_quad quad ⦃ x => x.val = leNat quad.val ⦄ := by
  obtain ⟨word, htr, hval⟩ := read_quad quad h
  rw [CodecEffect.le_quad_of_run (.ok htr), WP.spec_ok]
  exact hval

/-- Four bytes read as one little-endian number fold as their two
little-endian 16-bit words do. -/
theorem leNat_four (l : Bytes) (h : l.length = 4) :
    foldCarries (leNat l) = foldCarries (leSum l) := by
  match l, h with
  | [b0, b1, b2, b3], _ =>
    simp only [leNat, leSum]
    exact foldCarries_congr (by omega) (by omega)


theorem sum_le_widened_loop1_spec (ps : List (Slice U8)) (rem : Slice U8) (sum : U64)
    (h2 : ∀ x ∈ ps, x.val.length = 2)
    (hb : sum.val + ps.length * 65535 < 18446744073709551616) :
    checksum.sum_le_widened_loop1 { chunks := ps, remainder := rem } sum ⦃ s =>
      s.val = sum.val + (ps.map fun p => leSum p.val).sum ⦄ := by
  induction ps generalizing sum with
  | nil =>
    rw [checksum.sum_le_widened_loop1]
    simp [core.slice.iter.IteratorChunksExact.next]
  | cons p ps ih =>
    rw [checksum.sum_le_widened_loop1]
    simp only [core.slice.iter.IteratorChunksExact.next, bind_ok]
    have hp : p.val.length = 2 := h2 p (by simp)
    step with byte_in_step p 0#usize (by simp [hp]) as ⟨b0, hb0⟩
    step with byte_in_step p 1#usize (by simp [hp]) as ⟨b1, hb1⟩
    subst hb0 hb1
    simp only [bind_ok, lift]
    have hw : (core.num.U16.from_le_bytes (Array.make 2#usize [p.val[0], p.val[1]])).val =
        leSum p.val := by
      rw [u16_from_le_bytes]
      obtain ⟨a, b, hab⟩ : ∃ a b, p.val = [a, b] := by
        match p.val, hp with
        | [a, b], _ => exact ⟨a, b, rfl⟩
      simp only [Array.make, hab, List.getElem_cons_zero, List.getElem_cons_succ, leSum, Array.from_val, leNat]
      ring
    have hwlt : leSum p.val ≤ 65535 := by
      rw [← hw]; scalar_tac
    have hf := core.convert.num.FromU64U16.from_val_eq
      (core.num.U16.from_le_bytes (Array.make 2#usize [p.val[0], p.val[1]]))
    simp only [List.length_cons] at hb
    step as ⟨s1, hs1⟩
    apply WP.spec_mono (ih s1 (fun x hx => h2 x (by simp [hx])) (by rw [hs1, hf, hw]; omega))
    intro s hs
    rw [hs, hs1, hf, hw]
    simp only [List.map_cons, List.sum_cons]
    ring



theorem leNat_four_lt (l : Bytes) (h : l.length = 4) : leNat l < 4294967296 := by
  match l, h with
  | [b0, b1, b2, b3], _ =>
    simp only [leNat]
    have := b0.hBounds; have := b1.hBounds; have := b2.hBounds; have := b3.hBounds
    scalar_tac

/-- `sum_le_widened`'s word loop: each four bytes added as one number. -/
theorem sum_le_widened_loop0_spec (qs : List (Slice U8)) (rem : Slice U8) (sum : U64)
    (h4 : ∀ x ∈ qs, x.val.length = 4)
    (hb : sum.val + qs.length * 4294967295 < 18446744073709551616) :
    checksum.sum_le_widened_loop0 { chunks := qs, remainder := rem } sum ⦃ p =>
      p.1.remainder = rem ∧ p.2.val = sum.val + (qs.map fun q => leNat q.val).sum ⦄ := by
  induction qs generalizing sum with
  | nil =>
    rw [checksum.sum_le_widened_loop0]
    simp [core.slice.iter.IteratorChunksExact.next]
  | cons q qs ih =>
    rw [checksum.sum_le_widened_loop0]
    simp only [core.slice.iter.IteratorChunksExact.next, bind_ok]
    have hq : q.val.length = 4 := h4 q (by simp)
    have hv := leNat_four_lt q.val hq
    obtain ⟨word, htr, hv1⟩ := read_quad q hq
    let v := core.convert.num.FromU64U32.from (core.num.U32.from_le_bytes word)
    simp only [uncurry_apply_pair, htr, lift, bind_ok]
    have hu : UScalar.size UScalarTy.U64 = 18446744073709551616 := by scalar_tac
    simp only [List.length_cons] at hb
    have hw : (core.num.U64.wrapping_add sum v).val = sum.val + leNat q.val := by
      rw [core.num.U64.wrapping_add_val_eq, hu, hv1, Nat.mod_eq_of_lt (by omega)]
    apply WP.spec_mono (ih (core.num.U64.wrapping_add sum v) (fun x hx => h4 x (by simp [hx]))
      (by rw [hw]; omega))
    rintro ⟨w, s⟩ ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [h2, hw]
    simp only [List.map_cons, List.sum_cons]
    ring

/-- `sum_le_widened` adds the little-endian 16-bit words of up to 2^30
bytes, an odd last byte left out, into a number that folds as their sum
does. -/
theorem sum_le_widened_spec (bytes : Slice U8) (h : bytes.val.length ≤ 1073741824) :
    checksum.sum_le_widened bytes ⦃ s =>
      foldCarries s.val = foldCarries (leSum (evenPart bytes.val)) ∧
        s.val < 2305843009213693952 ⦄ := by
  unfold checksum.sum_le_widened
  obtain ⟨quads, hw, hflat, h4, hrem⟩ := ok_of_spec (chunks_exact_spec bytes 4#usize (by simp))
  rcases quads with ⟨qs, rem⟩
  simp only at hflat h4 hrem
  rw [hw, bind_ok]
  have hlen := flatten_length qs 4 (by simpa using h4)
  have hlen2 : (qs.map Slice.val).flatten.length + rem.val.length = bytes.val.length := by
    rw [← List.length_append, hflat]
  have hn : qs.length ≤ 268435456 := by omega
  have hQ := sum_le_of_lt (fun q : Slice U8 => leNat q.val) 4294967296 qs
    (fun q hq => leNat_four_lt q.val (by simpa using h4 q hq))
  have hfold : foldCarries (qs.map fun q => leNat q.val).sum =
      foldCarries (leSum (qs.map Slice.val).flatten) := by
    have heven4 : ∀ x ∈ qs.map Slice.val, x.length % 2 = 0 := fun x hx => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
      have := h4 c hc
      simp only [UScalar.ofNatCore_val_eq] at this
      omega
    rw [leSum_flatten _ heven4, List.map_map]
    exact foldCarries_sum_congr _ _ qs (fun q hq => leNat_four q.val (by simpa using h4 q hq))
  step with sum_le_widened_loop0_spec qs rem 0#u64 (fun x hx => by simpa using h4 x hx)
    (by simp; omega) as ⟨w1, sum, hr, hsum⟩
  simp only [core.slice.iter.ChunksExact.getRemainder, bind_ok, hr]
  obtain ⟨pw, hpw, hpflat, hp2, hprem⟩ := ok_of_spec (chunks_exact_spec rem 2#usize (by simp))
  rcases pw with ⟨ps, r2⟩
  simp only at hpflat hp2 hprem
  rw [hpw, bind_ok]
  have hplen := flatten_length ps 2 (by simpa using hp2)
  have hplen2 : (ps.map Slice.val).flatten.length + r2.val.length = rem.val.length := by
    rw [← List.length_append, hpflat]
  have hpn : ps.length ≤ 1 := by simp at hrem; omega
  generalize hS : (qs.map fun q => leNat q.val).sum = S at hQ hfold hsum
  simp only [Nat.zero_add] at hsum
  apply WP.spec_mono (sum_le_widened_loop1_spec ps r2 sum (fun x hx => by simpa using hp2 x hx)
    (by omega))
  intro s hs
  have hP := sum_le_of_lt (fun p : Slice U8 => leSum p.val) 65536 ps (fun p hp => by
    obtain ⟨a, b, hab⟩ : ∃ a b, p.val = [a, b] := by
      match p.val, (by simpa using hp2 p hp : p.val.length = 2) with
      | [a, b], _ => exact ⟨a, b, rfl⟩
    rw [hab]; simp only [leSum]; scalar_tac)
  refine ⟨?_, by omega⟩
  have heven : ∀ x ∈ ps.map Slice.val, x.length % 2 = 0 := fun x hx => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    have := hp2 c hc
    simp only [UScalar.ofNatCore_val_eq] at this
    omega
  have heven4 : ∀ x ∈ qs.map Slice.val, x.length % 2 = 0 := fun x hx => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    have := h4 c hc
    simp only [UScalar.ofNatCore_val_eq] at this
    omega
  have hsplit : evenPart bytes.val = (qs.map Slice.val).flatten ++ (ps.map Slice.val).flatten := by
    rw [← hflat, ← hpflat, evenPart_append _ _ (flatten_even _ heven4),
      evenPart_append _ _ (flatten_even _ heven), evenPart_short _ (by simpa using hprem),
      List.append_nil]
  rw [hsplit, leSum_append _ _ (flatten_even _ heven4), leSum_flatten _ heven, List.map_map,
    hs, hsum]
  have hcomp : (ps.map (leSum ∘ Slice.val)).sum = (ps.map fun p => leSum p.val).sum := rfl
  rw [hcomp]
  exact foldCarries_add_congr hfold rfl

/-- Either choice of loop gives the same folded sum and keeps the raw sum below 2^61. -/
theorem sum_le_spec (bytes : Slice U8) (h : bytes.val.length ≤ 1073741824) :
    checksum.sum_le bytes ⦃ s =>
      foldCarries s.val = foldCarries (leSum (evenPart bytes.val)) ∧
        s.val < 2305843009213693952 ⦄ := by
  rw [CodecEffect.sum_le_eq]
  generalize checksum.USE_WIDENED = wide
  cases wide
  · exact sum_le_halves_spec bytes h
  · exact sum_le_widened_spec bytes h

/-! ## Any number of bytes -/

/-- `total_le`'s loop over whole blocks: each block's folded sum added to
the total. -/
theorem total_blocks_loop_run_spec (bs : List (Slice U8)) (rem : Slice U8) (total : U64)
    (hb : ∀ x ∈ bs, x.val.length = 1073741824)
    (hlt : total.val + bs.length * 65535 < 18446744073709551616) :
    ∃ (t : U64),
      CodecEffect.TotalBlocksLoopRun { chunks := bs, remainder := rem } total t ∧
        foldCarries t.val = foldCarries (total.val + (bs.map fun b => leSum b.val).sum) ∧
        t.val ≤ total.val + bs.length * 65535 := by
  induction bs generalizing total with
  | nil =>
    have hnext := Library.chunks_exact_next_nil
      ({ chunks := [], remainder := rem } : core.slice.iter.ChunksExact U8) rfl
    exact ⟨total, .done hnext, by simp, by simp⟩
  | cons b bs ih =>
    have hnext := Library.chunks_exact_next_cons
      ({ chunks := b :: bs, remainder := rem } : core.slice.iter.ChunksExact U8) b bs rfl
    have hl : b.val.length = 1073741824 := hb b (by simp)
    obtain ⟨s, hso, hs, _⟩ := ok_of_spec (sum_le_spec b (by omega))
    have hf := fold_to_16_spec s
    rw [CodecEffect.fold_to_16_eq, WP.spec_ok] at hf
    have hc := core.convert.num.FromU64U16.from_val_eq (CodecEffect.foldTo16Value s)
    have hflt : (CodecEffect.foldTo16Value s).val ≤ 65535 := by scalar_tac
    simp only [List.length_cons] at hlt
    obtain ⟨t1, ht1ok, ht1⟩ := ok_of_spec
      (U64.add_spec (x := total)
        (y := core.convert.num.FromU64U16.from (CodecEffect.foldTo16Value s)) (by scalar_tac))
    obtain ⟨t, hrest, h1, h2⟩ := ih t1 (fun x hx => hb x (by simp [hx])) (by rw [ht1, hc]; omega)
    refine ⟨t, .step hnext (.mk hso ht1ok) hrest, ?_,
      by rw [ht1, hc] at h2; simp only [List.length_cons]; omega⟩
    rw [h1, ht1, hc, hf, List.map_cons, List.sum_cons, ← Nat.add_assoc]
    refine foldCarries_add_congr (foldCarries_add_congr rfl ?_) rfl
    rw [foldCarries_of_lt (foldCarries_lt _), hs, evenPart_even _ (by omega)]

/-- `total_blocks` adds the little-endian 16-bit words of any number of bytes,
an odd last byte left out, into a number below 2^62 that folds as their
sum does. -/
theorem total_blocks_spec (bytes : Slice U8) :
    checksum.total_blocks bytes ⦃ t =>
      foldCarries t.val = foldCarries (leSum (evenPart bytes.val)) ∧
        t.val < 4611686018427387904 ⦄ := by
  have hblock : checksum.BLOCK_BYTES.val = 1073741824 := by
    rw [checksum_BLOCK_BYTES_eq]; rfl
  obtain ⟨blocks, hw, hflat, hb, hrem⟩ := ok_of_spec
    (chunks_exact_spec bytes checksum.BLOCK_BYTES (by rw [hblock]; norm_num))
  rcases blocks with ⟨bs, rem⟩
  simp only at hflat hb hrem
  rw [hblock] at hb hrem
  have hremok : core.slice.iter.ChunksExact.getRemainder
      ({ chunks := bs, remainder := rem } : core.slice.iter.ChunksExact U8) = ok rem := rfl
  have hlen := flatten_length bs 1073741824 hb
  have hmax : bytes.val.length ≤ Usize.max := by scalar_tac
  have hmax2 : Usize.max < 18446744073709551616 := by
    rw [Usize.max_def]
    cases System.Platform.numBits_eq <;> simp [Usize.numBits, *]
  have hlen2 : (bs.map Slice.val).flatten.length + rem.val.length = bytes.val.length := by
    rw [← List.length_append, hflat]
  have hn : bs.length < 17179869184 := by omega
  obtain ⟨s, hso, hs, hslt⟩ := ok_of_spec (sum_le_spec rem (by omega))
  obtain ⟨t, hloop, h1, h2⟩ := total_blocks_loop_run_spec bs rem s hb (by omega)
  have hok := CodecEffect.total_blocks_of_run (.mk hw hremok hso hloop)
  rw [hok, WP.spec_ok]
  refine ⟨?_, by omega⟩
  have heven : ∀ x ∈ bs.map Slice.val, x.length % 2 = 0 := fun x hx => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx; rw [hb c hc]
  rw [h1, ← hflat, evenPart_append _ _ (flatten_even _ heven),
    leSum_append _ _ (flatten_even _ heven), leSum_flatten _ heven, List.map_map,
    Nat.add_comm (List.map (leSum ∘ Slice.val) bs).sum]
  exact foldCarries_add_congr hs rfl

/-- A carry out of the low 64 bits weighs one too. -/
theorem foldCarries_carry64 (a x : Nat) :
    foldCarries (a + x * 18446744073709551616) = foldCarries (a + x) := by
  rw [show x * 18446744073709551616 = (x * 4294967296) * 4294967296 by ring,
    foldCarries_carry32, foldCarries_carry32]

/-- `add_wide` is one's-complement addition of 64-bit words: the sum with
its carry added back, which folds to what the plain sum folds to. -/
theorem add_wide_spec (a w : U64) :
    checksum.add_wide a w ⦃ r => foldCarries r.val = foldCarries (a.val + w.val) ⦄ := by
  have hm : UScalar.max UScalarTy.U64 = 18446744073709551615 := by scalar_tac
  have hs : UScalar.size UScalarTy.U64 = 18446744073709551616 := by scalar_tac
  have hmax : U64.max = 18446744073709551615 := by scalar_tac
  have ha : a.val ≤ 18446744073709551615 := by scalar_tac
  have hw : w.val ≤ 18446744073709551615 := by scalar_tac
  have hspec := core.num.U64.overflowing_add_eq a w
  dsimp only at hspec
  cases hadd : core.num.U64.overflowing_add a w with
  | mk total flag =>
    rw [hadd] at hspec
    dsimp only at hspec
    split_ifs at hspec with hc
    · obtain ⟨ht, rfl⟩ := hspec
      obtain ⟨r, hr, hrv⟩ := ok_of_spec
        (U64.add_spec (x := total) (y := 1#u64) (by simp only [UScalar.ofNatCore_val_eq]; omega))
      simp only [UScalar.ofNatCore_val_eq] at hrv
      have hok := CodecEffect.add_wide_of_run (.carry hadd hr)
      rw [hok, WP.spec_ok, hrv, show a.val + w.val = (total.val + 1) + (1 : Nat) * 18446744073709551616 - 1 by
        omega]
      rw [show (total.val + 1) + (1 : Nat) * 18446744073709551616 - 1 =
        total.val + 1 * 18446744073709551616 by omega, foldCarries_carry64]
    · obtain ⟨ht, rfl⟩ := hspec
      have hok := CodecEffect.add_wide_of_run (.noCarry hadd)
      rw [hok, WP.spec_ok, ht]

end CodecMeaning
