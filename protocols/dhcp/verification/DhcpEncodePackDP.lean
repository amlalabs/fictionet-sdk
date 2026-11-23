import DhcpEncode

open Aeneas Aeneas.Std Result
open fictionet_proto_dhcp DhcpArea DhcpSpecFacts DhcpRead DhcpDecode DhcpOptionKind

namespace DhcpEncode

/-! ## Packer DP exactness and backtracking specification

Proves that `dhcp.dp_prefix`, `dhcp.find_win`, `dhcp.find_prev`, and
`dhcp.try_pack_with_skip_loop` compute exact DP reachability and reconstruct
valid per-option allocations for every reachable winning state. -/

private theorem bind_ok₂ {α β γ : Type} (a : α) (b : β) (f : α → β → Result γ) :
    (do let (x, y) ← ok (a, b); f x y) = f a b := by
  rw [bind_ok]; rfl

theorem array_copy_ok {n : Usize} (dst src : Array U8 n) :
    ∃ r, (do
      let (s, back) ← lift (Array.to_slice_mut dst)
      let s1 ← lift (Array.to_slice src)
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
      ok (back s2)) = ok r ∧ r.val = src.val := by
  have hlen : (Array.to_slice dst).val.length = (Array.to_slice src).val.length := by
    rw [Array.val_to_slice, Array.val_to_slice, dst.property, src.property]
  refine ⟨Array.from_slice dst (Array.to_slice src), ?_, ?_⟩
  · rw [Array.to_slice_mut, lift, bind_ok₂, lift, bind_ok, copy_from_slice_ok _ _ hlen, bind_ok]
  · rw [Array.from_slice_val dst (Array.to_slice src) (by rw [Array.val_to_slice, src.property]), Array.val_to_slice]

theorem array_fill_ok {n : Usize} (dst : Array U8 n) (v : U8) :
    ∃ r, (do
      let (s, back) ← lift (Array.to_slice_mut dst)
      let s1 ← core.slice.Slice.fill core.clone.CloneU8 s v
      ok (back s1)) = ok r ∧ r.val = List.replicate n.val v := by
  obtain ⟨s1, hs1, hs1v⟩ := slice_fill_ok (Array.to_slice dst) v
  have hsl : s1.val.length = n.val := by
    rw [hs1v, List.length_replicate, Array.val_to_slice, dst.property]
  refine ⟨Array.from_slice dst s1, ?_, ?_⟩
  · rw [Array.to_slice_mut, lift, bind_ok₂, hs1, bind_ok]
  · rw [Array.from_slice_val dst s1 hsl, hs1v, Array.val_to_slice, dst.property]

/-! ### `chunk_rem` and `dp_idx` -/

def chunkRem (n : Nat) : Nat :=
  if n = 0 then 0 else (n - 1) % 255 + 1

theorem chunkRem_le (n : Nat) : chunkRem n ≤ 255 := by
  unfold chunkRem; split <;> omega

theorem chunkRem_le_self (n : Nat) : chunkRem n ≤ n := by
  unfold chunkRem
  split
  · omega
  · have : (n - 1) % 255 ≤ n - 1 := Nat.mod_le _ _
    omega

theorem chunkRem_pos {n : Nat} (h : 0 < n) : 1 ≤ chunkRem n ∧ chunkRem n ≤ 255 := by
  unfold chunkRem; simp [Nat.ne_of_gt h]; omega

theorem chunk_rem_spec (len : Usize) :
    ∃ r, dhcp.chunk_rem len = ok r ∧ r.val = chunkRem len.val := by
  unfold dhcp.chunk_rem chunkRem
  by_cases h0 : len = 0#usize
  · have hv0 : len.val = 0 := by simp [h0]
    exact ⟨0#usize, by simp [h0], by simp [hv0]⟩
  · have hv0 : len.val ≠ 0 := fun h => h0 ((usize_eq_iff _ _).mpr (by simpa using h))
    obtain ⟨i, hi, hiv⟩ := Library.ok_of_spec (Usize.sub_spec (x := len) (y := 1#usize) (by scalar_tac))
    have hiv' : i.val = len.val - 1 := by simpa using hiv.1
    obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (Usize.rem_spec (x := i) (y := 255#usize) (by scalar_tac))
    have hi1v' : i1.val = (len.val - 1) % 255 := by simpa [hiv'] using hi1v
    have hi1_lt : i1.val < 255 := by rw [hi1v']; exact Nat.mod_lt _ (by omega)
    obtain ⟨r, hr, hrv⟩ := Library.ok_of_spec (Usize.add_spec (x := i1) (y := 1#usize) (by scalar_tac))
    refine ⟨r, ?_, by simpa [hv0, hi1v'] using hrv⟩
    simp only [h0, ↓reduceIte, hi, bind_ok, hi1, hr]

def bitOr1 (a b : Nat) : Nat :=
  if a = 1 ∨ b = 1 then 1 else 0

theorem bitOr1_lt (a b : Nat) : bitOr1 a b < 2 := by
  unfold bitOr1; split <;> omega

theorem bitOr1_usize_val (a b : Usize) (ha : a.val < 2) (hb : b.val < 2) :
    (a ||| b).val = bitOr1 a.val b.val := by
  have ha' : a = 0#usize ∨ a = 1#usize := by
    by_cases h : a.val = 0
    · exact Or.inl ((usize_eq_iff _ _).mpr (by simpa using h))
    · exact Or.inr ((usize_eq_iff _ _).mpr (by simp; omega))
  have hb' : b = 0#usize ∨ b = 1#usize := by
    by_cases h : b.val = 0
    · exact Or.inl ((usize_eq_iff _ _).mpr (by simpa using h))
    · exact Or.inr ((usize_eq_iff _ _).mpr (by simp; omega))
  rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> decide

theorem cast_fromBool_usize_val (b : Bool) :
    (UScalar.cast_fromBool .Usize b).val = if b then 1 else 0 := by
  rw [UScalar.cast_fromBool_val_eq]; cases b <;> rfl

theorem cast_u8_of_usize_val (x : Usize) (hx : x.val < 256) :
    (UScalar.cast .U8 x).val = x.val := by
  scalar_tac

theorem cast_usize_of_u8_val (x : U8) :
    (UScalar.cast .Usize x).val = x.val := by
  scalar_tac

def dpIdx (ef es f s : Nat) : Nat :=
  ((ef * 2 + es) * 128 + f) * 64 + s

theorem dpIdx_lt (ef es f s : Nat) (hef : ef < 2) (hes : es < 2) (hf : f < 128) (hs : s < 64) :
    dpIdx ef es f s < 32768 := by
  unfold dpIdx; omega

theorem dpIdx_decode (ef es f s : Nat) (_hef : ef < 2) (hes : es < 2) (hf : f < 128) (hs : s < 64) :
    let idx := dpIdx ef es f s
    idx % 64 = s ∧ (idx / 64) % 128 = f ∧ (idx / 8192) % 2 = es ∧ idx / 16384 = ef := by
  unfold dpIdx; omega

theorem dpIdx_of_nat (idx : Nat) (h : idx < 32768) :
    dpIdx (idx / 16384) ((idx / 8192) % 2) ((idx / 64) % 128) (idx % 64) = idx := by
  unfold dpIdx; omega

theorem dpIdx_inj {ef1 es1 f1 s1 ef2 es2 f2 s2 : Nat}
    (_hef1 : ef1 < 2) (hes1 : es1 < 2) (hf1 : f1 < 128) (hs1 : s1 < 64)
    (_hef2 : ef2 < 2) (hes2 : es2 < 2) (hf2 : f2 < 128) (hs2 : s2 < 64)
    (h : dpIdx ef1 es1 f1 s1 = dpIdx ef2 es2 f2 s2) :
    ef1 = ef2 ∧ es1 = es2 ∧ f1 = f2 ∧ s1 = s2 := by
  unfold dpIdx at h; omega

theorem dp_idx_spec (ef es f s : Usize)
    (hef : ef.val < 2) (hes : es.val < 2) (hf : f.val < 128) (hs : s.val < 64) :
    ∃ r, dhcp.dp_idx ef es f s = ok r ∧ r.val = dpIdx ef.val es.val f.val s.val := by
  unfold dhcp.dp_idx dpIdx
  obtain ⟨i, hi, hiv⟩ := Library.ok_of_spec (Usize.mul_spec (x := ef) (y := 2#usize) (by scalar_tac))
  obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (Usize.add_spec (x := i) (y := es) (by scalar_tac))
  obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec (Usize.mul_spec (x := i1) (y := 128#usize) (by scalar_tac))
  obtain ⟨i3, hi3, hi3v⟩ := Library.ok_of_spec (Usize.add_spec (x := i2) (y := f) (by scalar_tac))
  obtain ⟨i4, hi4, hi4v⟩ := Library.ok_of_spec (Usize.mul_spec (x := i3) (y := 64#usize) (by scalar_tac))
  obtain ⟨r, hr, hrv⟩ := Library.ok_of_spec (Usize.add_spec (x := i4) (y := s) (by scalar_tac))
  refine ⟨r, by rw [hi, bind_ok, hi1, bind_ok, hi2, bind_ok, hi3, bind_ok, hi4, bind_ok, hr], ?_⟩
  simp [hrv, hi4v, hi3v, hi2v, hi1v, hiv]

/-! ### Exact DP reachability and `dp_prefix` -/

/-- Exact reachability after processing the first `k` options (skipping `skip` and code 52). -/
def DpReach (options : Slice dhcp.OptionEntry) (skip f_cap s_cap : Nat) :
    Nat → Nat → Nat → Nat → Nat → Prop
  | 0, ef, es, f, s => ef = 0 ∧ es = 0 ∧ f = 0 ∧ s = 0
  | k + 1, ef, es, f, s =>
    DpReach options skip f_cap s_cap k ef es f s ∨
    ∃ (hk : k < options.val.length),
      let oe := options.val[k]'hk
      k ≠ skip ∧ oe.code ≠ 52#u8 ∧
      let w := chunkRem oe.len.val + 2
      let exp := if oe.len.val > 255 then 1 else 0
      ((∃ ef0, ef0 < 2 ∧ bitOr1 ef0 exp = ef ∧ w ≤ f ∧ f ≤ f_cap ∧ s ≤ s_cap ∧
          DpReach options skip f_cap s_cap k ef0 es (f - w) s) ∨
       (∃ es0, es0 < 2 ∧ bitOr1 es0 exp = es ∧ w ≤ s ∧ f ≤ f_cap ∧ s ≤ s_cap ∧
          DpReach options skip f_cap s_cap k ef es0 f (s - w)))

theorem dpReach_bounds (options : Slice dhcp.OptionEntry) (skip f_cap s_cap : Nat) :
    ∀ k ef es f s,
      DpReach options skip f_cap s_cap k ef es f s →
      ef < 2 ∧ es < 2 ∧ f ≤ f_cap ∧ s ≤ s_cap := by
  intro k
  induction k with
  | zero =>
    intro ef es f s h
    unfold DpReach at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    omega
  | succ k ih =>
    intro ef es f s h
    rcases h with h0 | ⟨hk, -, -, htr⟩
    · exact ih ef es f s h0
    · rcases htr with ⟨ef0, -, hbor, -, hff, hss, hprev⟩ | ⟨es0, -, hbor, -, hff, hss, hprev⟩
      · have hp := ih ef0 es (f - (chunkRem (options.val[k]'hk).len.val + 2)) s hprev
        exact ⟨hbor ▸ bitOr1_lt _ _, hp.2.1, hff, hss⟩
      · have hp := ih ef es0 f (s - (chunkRem (options.val[k]'hk).len.val + 2)) hprev
        exact ⟨hp.1, hbor ▸ bitOr1_lt _ _, hff, hss⟩

/-- A DP table matches predicate `P` when every reachable state stores `f + s` and
every unreachable state stores `255`. -/
def DpMatches (dp : Array U8 32768#usize) (P : Nat → Nat → Nat → Nat → Prop) : Prop :=
  ∀ ef es f s (hef : ef < 2) (hes : es < 2) (hf : f < 128) (hs : s < 64),
    let v := dp.val[dpIdx ef es f s]'(by rw [dp.property]; simp; have := dpIdx_lt ef es f s hef hes hf hs; omega)
    (P ef es f s → v.val = f + s) ∧ (¬ P ef es f s → v = 255#u8)

theorem dpMatches_of_ne_255 {dp : Array U8 32768#usize} {P : Nat → Nat → Nat → Nat → Prop}
    (hm : DpMatches dp P) {ef es f s : Nat}
    (hef : ef < 2) (hes : es < 2) (hf : f < 128) (hs : s < 64)
    (hne : dp.val[dpIdx ef es f s]'(by rw [dp.property]; simp; have := dpIdx_lt ef es f s hef hes hf hs; omega) ≠ 255#u8) :
    P ef es f s ∧ (dp.val[dpIdx ef es f s]'(by rw [dp.property]; simp; have := dpIdx_lt ef es f s hef hes hf hs; omega)).val = f + s := by
  have h := hm ef es f s hef hes hf hs
  have hp : P ef es f s := by
    by_contra hn; exact hne (h.2 hn)
  exact ⟨hp, h.1 hp⟩

private theorem relax_matches (table : Array U8 32768#usize)
    (P : Nat → Nat → Nat → Nat → Prop) (hm : DpMatches table P)
    (ef0 es0 f0 s0 : Nat) (hef0 : ef0 < 2) (hes0 : es0 < 2) (hf0 : f0 < 128) (hs0 : s0 < 64)
    (idx : Usize) (hidx : idx.val = dpIdx ef0 es0 f0 s0)
    (val : U8) (hval : val.val = f0 + s0) :
    ∃ table', dhcp.relax table idx val = ok table' ∧
      DpMatches table' (fun ef es f s => P ef es f s ∨ (ef = ef0 ∧ es = es0 ∧ f = f0 ∧ s = s0)) := by
  have hlt : idx.val < 32768 := by rw [hidx]; exact dpIdx_lt _ _ _ _ hef0 hes0 hf0 hs0
  unfold dhcp.relax
  rw [array_idx table idx (by simp; omega), bind_ok]
  set cur := table.val[idx.val]'(by rw [table.property]; simp; omega)
  have hcur_eq : cur = table.val[dpIdx ef0 es0 f0 s0]'(by rw [table.property]; simp; exact dpIdx_lt _ _ _ _ hef0 hes0 hf0 hs0) := by
    simp only [cur, hidx]
  by_cases hcond : (cur = 255#u8) || (val > cur)
  · simp only [hcond, ↓reduceIte]
    obtain ⟨t', ht', ht'v⟩ := array_update_ok table idx val (by simp; omega)
    refine ⟨t', ht', ?_⟩
    intro ef es f s hef hes hf hs
    by_cases hsame : dpIdx ef es f s = idx.val
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := dpIdx_inj hef hes hf hs hef0 hes0 hf0 hs0 (hsame.trans hidx)
      have hget : t'.val[dpIdx ef es f s]'(by rw [t'.property]; simp; exact dpIdx_lt _ _ _ _ hef hes hf hs) = val := by
        simp only [ht'v, hidx, List.getElem_set_self]
      refine ⟨fun _ => by rw [hget, hval], fun hnot => absurd (Or.inr ⟨rfl, rfl, rfl, rfl⟩) hnot⟩
    · have hne : idx.val ≠ dpIdx ef es f s := Ne.symm hsame
      have hget : t'.val[dpIdx ef es f s]'(by rw [t'.property]; simp; exact dpIdx_lt _ _ _ _ hef hes hf hs) =
          table.val[dpIdx ef es f s]'(by rw [table.property]; simp; exact dpIdx_lt _ _ _ _ hef hes hf hs) := by
        simp only [ht'v]; exact List.getElem_set_ne hne _
      have hnot0 : ¬ (ef = ef0 ∧ es = es0 ∧ f = f0 ∧ s = s0) := by
        rintro ⟨rfl, rfl, rfl, rfl⟩; exact hsame hidx.symm
      have hold := hm ef es f s hef hes hf hs
      rw [hget]
      refine ⟨fun hp => hold.1 (hp.resolve_right hnot0), fun hn => hold.2 (fun hp => hn (Or.inl hp))⟩
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    refine ⟨table, rfl, ?_⟩
    have hcur_ne : cur ≠ 255#u8 := by
      intro h; simp [h] at hcond
    have hp0 : P ef0 es0 f0 s0 := (dpMatches_of_ne_255 hm hef0 hes0 hf0 hs0 (hcur_eq ▸ hcur_ne)).1
    intro ef es f s hef hes hf hs
    have hold := hm ef es f s hef hes hf hs
    refine ⟨fun hp => ?_, fun hn => hold.2 (fun hp => hn (Or.inl hp))⟩
    rcases hp with hp | ⟨rfl, rfl, rfl, rfl⟩
    · exact hold.1 hp
    · exact hold.1 hp0

private def StepPartial (P : Nat → Nat → Nat → Nat → Prop) (f_cap s_cap w exp lim : Nat)
    (ef es f s : Nat) : Prop :=
  P ef es f s ∨
  (∃ ef0, ef0 < 2 ∧ bitOr1 ef0 exp = ef ∧ w ≤ f ∧ f ≤ f_cap ∧ s ≤ s_cap ∧
    dpIdx ef0 es (f - w) s < lim ∧ P ef0 es (f - w) s) ∨
  (∃ es0, es0 < 2 ∧ bitOr1 es0 exp = es ∧ w ≤ s ∧ f ≤ f_cap ∧ s ≤ s_cap ∧
    dpIdx ef es0 f (s - w) < lim ∧ P ef es0 f (s - w))

private theorem dp_step_loop_spec (dp : Array U8 32768#usize)
    (P : Nat → Nat → Nat → Nat → Prop)
    (hm_dp : DpMatches dp P)
    (_hP_bnd : ∀ ef es f s, P ef es f s → ef < 2 ∧ es < 2 ∧ f ≤ 127 ∧ s ≤ 63)
    (f_cap s_cap weight exp : Usize)
    (hf_cap : f_cap.val ≤ 127) (hs_cap : s_cap.val ≤ 63)
    (hw_le : weight.val ≤ 257) (hexp : exp.val < 2) :
    ∀ rem (next : Array U8 32768#usize) (idx : Usize),
      32768 - idx.val = rem → idx.val ≤ 32768 →
      DpMatches next (StepPartial P f_cap.val s_cap.val weight.val exp.val idx.val) →
      ∃ next', dhcp.dp_step_loop dp next f_cap s_cap weight exp idx = ok next' ∧
        DpMatches next' (StepPartial P f_cap.val s_cap.val weight.val exp.val 32768) := by
  intro rem
  induction rem with
  | zero =>
    intro next idx hrem hle hm
    rw [dhcp.dp_step_loop]
    have heq : idx.val = 32768 := by omega
    have hnot : ¬ (idx < 32768#usize) := by change ¬ (idx.val < (32768#usize).val); simp; omega
    simp only [hnot, ↓reduceIte]
    exact ⟨next, rfl, by simpa [heq] using hm⟩
  | succ rem ih =>
    intro next idx hrem hle hm
    have hlt : idx.val < 32768 := by omega
    have hlt_u : idx < 32768#usize := by change idx.val < (32768#usize).val; simp; omega
    rw [dhcp.dp_step_loop]
    simp only [hlt_u, ↓reduceIte, array_idx dp idx (by simp; omega), bind_ok]
    obtain ⟨sname_used, hsu, hsuv⟩ := Library.ok_of_spec (Usize.rem_spec (x := idx) (y := 64#usize) (by scalar_tac))
    obtain ⟨i_div, hidiv, hidivv⟩ := Library.ok_of_spec (Usize.div_spec (x := idx) (y := 64#usize) (by scalar_tac))
    obtain ⟨file_used, hfu, hfuv⟩ := Library.ok_of_spec (Usize.rem_spec (x := i_div) (y := 128#usize) (by scalar_tac))
    obtain ⟨i1_div, hi1div, hi1divv⟩ := Library.ok_of_spec (Usize.div_spec (x := idx) (y := 8192#usize) (by scalar_tac))
    obtain ⟨es, hes_ok, hesv⟩ := Library.ok_of_spec (Usize.rem_spec (x := i1_div) (y := 2#usize) (by scalar_tac))
    obtain ⟨ef, hef_ok, hefv⟩ := Library.ok_of_spec (Usize.div_spec (x := idx) (y := 16384#usize) (by scalar_tac))
    have hsuv' : sname_used.val = idx.val % 64 := by simpa using hsuv
    have hfuv' : file_used.val = (idx.val / 64) % 128 := by simpa [hidivv] using hfuv
    have hesv' : es.val = (idx.val / 8192) % 2 := by simpa [hi1divv] using hesv
    have hefv' : ef.val = idx.val / 16384 := by simpa using hefv
    have hef_lt : ef.val < 2 := by omega
    have hes_lt : es.val < 2 := by omega
    have hf_lt : file_used.val < 128 := by omega
    have hs_lt : sname_used.val < 64 := by omega
    have hidx_eq : dpIdx ef.val es.val file_used.val sname_used.val = idx.val := by
      rw [hefv', hesv', hfuv', hsuv']; exact dpIdx_of_nat idx.val hlt
    rw [hsu, bind_ok, hidiv, bind_ok, hfu, bind_ok, hi1div, bind_ok, hes_ok, bind_ok, hef_ok, bind_ok]
    set gain := dp.val[idx.val]'(by rw [dp.property]; simp; omega)
    have hgain_idx : gain = dp.val[dpIdx ef.val es.val file_used.val sname_used.val]'(by
        rw [dp.property]; simp; exact dpIdx_lt _ _ _ _ hef_lt hes_lt hf_lt hs_lt) := by
      simp only [gain, hidx_eq]
    obtain ⟨idx1, hidx1, hidx1v⟩ := Library.ok_of_spec (Usize.add_spec (x := idx) (y := 1#usize) (by scalar_tac))
    have hidx1v' : idx1.val = idx.val + 1 := by simpa using hidx1v
    -- Helper: advancing StepPartial from `idx` to `idx + 1`
    have hstep_next : ∃ next1,
        (if ((gain != 255#u8) && (file_used <= f_cap)) && (sname_used <= s_cap) then do
          let i2 ← f_cap - file_used
          let next2 ← if weight <= i2 then do
              let i3 ← lift (ef ||| exp)
              let i4 ← file_used + weight
              let i5 ← dhcp.dp_idx i3 es i4 sname_used
              let i6 ← lift (UScalar.cast .U8 weight)
              let i7 ← gain + i6
              dhcp.relax next i5 i7
            else ok next
          let i3 ← s_cap - sname_used
          if weight <= i3 then do
            let i4 ← lift (es ||| exp)
            let i5 ← sname_used + weight
            let i6 ← dhcp.dp_idx ef i4 file_used i5
            let i7 ← lift (UScalar.cast .U8 weight)
            let i8 ← gain + i7
            dhcp.relax next2 i6 i8
          else ok next2
        else ok next) = ok next1 ∧
        DpMatches next1 (StepPartial P f_cap.val s_cap.val weight.val exp.val (idx.val + 1)) := by
      set Q0 := StepPartial P f_cap.val s_cap.val weight.val exp.val idx.val
      by_cases hact : ((gain != 255#u8) && (file_used <= f_cap)) && (sname_used <= s_cap)
      · simp only [hact, ↓reduceIte]
        have hact' : gain ≠ 255#u8 ∧ file_used.val ≤ f_cap.val ∧ sname_used.val ≤ s_cap.val := by
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hact
          exact ⟨hact.1.1, hact.1.2, hact.2⟩
        obtain ⟨hP_cur, hgain_val⟩ := dpMatches_of_ne_255 hm_dp hef_lt hes_lt hf_lt hs_lt (hgain_idx ▸ hact'.1)
        have hgain_val' : gain.val = file_used.val + sname_used.val := by
          rw [hgain_idx]; exact hgain_val
        obtain ⟨rf, hrf, hrfv⟩ := Library.ok_of_spec (Usize.sub_spec (x := f_cap) (y := file_used) (by scalar_tac))
        have hrfv' : rf.val = f_cap.val - file_used.val := by simpa using hrfv.1
        rw [hrf, bind_ok]
        -- File branch
        set Q1 := fun ef' es' f' s' =>
          Q0 ef' es' f' s' ∨
          (weight.val ≤ rf.val ∧ ef' = bitOr1 ef.val exp.val ∧ es' = es.val ∧
            f' = file_used.val + weight.val ∧ s' = sname_used.val)
        have hfile_step : ∃ next2,
            (if weight <= rf then do
              let i3 ← lift (ef ||| exp)
              let i4 ← file_used + weight
              let i5 ← dhcp.dp_idx i3 es i4 sname_used
              let i6 ← lift (UScalar.cast .U8 weight)
              let i7 ← gain + i6
              dhcp.relax next i5 i7
            else ok next) = ok next2 ∧ DpMatches next2 Q1 := by
          by_cases hwf : weight <= rf
          · have hwf' : weight.val ≤ rf.val := hwf
            have hfw_le : file_used.val + weight.val ≤ f_cap.val := by omega
            have hw_u8 : weight.val < 256 := by omega
            simp only [hwf, ↓reduceIte, lift, bind_ok]
            obtain ⟨i4, hi4, hi4v⟩ := Library.ok_of_spec (Usize.add_spec (x := file_used) (y := weight) (by scalar_tac))
            have hi4v' : i4.val = file_used.val + weight.val := by simpa using hi4v
            have hi3v : (ef ||| exp).val = bitOr1 ef.val exp.val := bitOr1_usize_val ef exp hef_lt hexp
            obtain ⟨i5, hi5, hi5v⟩ := dp_idx_spec (ef ||| exp) es i4 sname_used
              (by rw [hi3v]; exact bitOr1_lt _ _) hes_lt (by omega) hs_lt
            have hi6v : (UScalar.cast .U8 weight).val = weight.val := cast_u8_of_usize_val weight hw_u8
            obtain ⟨i7, hi7, hi7v⟩ := Library.ok_of_spec (U8.add_spec (x := gain) (y := UScalar.cast .U8 weight) (by scalar_tac))
            have hi7v' : i7.val = (file_used.val + weight.val) + sname_used.val := by
              have : i7.val = gain.val + (UScalar.cast .U8 weight).val := by simpa using hi7v
              omega
            rw [hi4, bind_ok, hi5, bind_ok, hi7, bind_ok]
            obtain ⟨next2, hrel, hm2⟩ := relax_matches next Q0 hm
              (bitOr1 ef.val exp.val) es.val (file_used.val + weight.val) sname_used.val
              (bitOr1_lt _ _) hes_lt (by omega) hs_lt i5 (by rw [hi5v, hi3v, hi4v']) i7 hi7v'
            refine ⟨next2, hrel, ?_⟩
            intro a b c d ha hb hc hd
            have := hm2 a b c d ha hb hc hd
            simpa [Q1, hwf'] using this
          · have hwf' : ¬ (weight.val ≤ rf.val) := hwf
            simp only [hwf, ↓reduceIte]
            refine ⟨next, rfl, ?_⟩
            intro a b c d ha hb hc hd
            have := hm a b c d ha hb hc hd
            simpa [Q1, hwf'] using this
        obtain ⟨next2, hnext2, hm2⟩ := hfile_step
        rw [hnext2, bind_ok]
        obtain ⟨rs, hrs, hrsv⟩ := Library.ok_of_spec (Usize.sub_spec (x := s_cap) (y := sname_used) (by scalar_tac))
        have hrsv' : rs.val = s_cap.val - sname_used.val := by simpa using hrsv.1
        rw [hrs, bind_ok]
        -- Sname branch
        set Q2 := fun ef' es' f' s' =>
          Q1 ef' es' f' s' ∨
          (weight.val ≤ rs.val ∧ ef' = ef.val ∧ es' = bitOr1 es.val exp.val ∧
            f' = file_used.val ∧ s' = sname_used.val + weight.val)
        have hsname_step : ∃ next1,
            (if weight <= rs then do
              let i4 ← lift (es ||| exp)
              let i5 ← sname_used + weight
              let i6 ← dhcp.dp_idx ef i4 file_used i5
              let i7 ← lift (UScalar.cast .U8 weight)
              let i8 ← gain + i7
              dhcp.relax next2 i6 i8
            else ok next2) = ok next1 ∧ DpMatches next1 Q2 := by
          by_cases hws : weight <= rs
          · have hws' : weight.val ≤ rs.val := hws
            have hsw_le : sname_used.val + weight.val ≤ s_cap.val := by omega
            have hw_u8 : weight.val < 256 := by omega
            simp only [hws, ↓reduceIte, lift, bind_ok]
            obtain ⟨i5, hi5, hi5v⟩ := Library.ok_of_spec (Usize.add_spec (x := sname_used) (y := weight) (by scalar_tac))
            have hi5v' : i5.val = sname_used.val + weight.val := by simpa using hi5v
            have hi4v : (es ||| exp).val = bitOr1 es.val exp.val := bitOr1_usize_val es exp hes_lt hexp
            obtain ⟨i6, hi6, hi6v⟩ := dp_idx_spec ef (es ||| exp) file_used i5
              hef_lt (by rw [hi4v]; exact bitOr1_lt _ _) hf_lt (by omega)
            have hi7v : (UScalar.cast .U8 weight).val = weight.val := cast_u8_of_usize_val weight hw_u8
            obtain ⟨i8, hi8, hi8v⟩ := Library.ok_of_spec (U8.add_spec (x := gain) (y := UScalar.cast .U8 weight) (by scalar_tac))
            have hi8v' : i8.val = file_used.val + (sname_used.val + weight.val) := by
              have : i8.val = gain.val + (UScalar.cast .U8 weight).val := by simpa using hi8v
              omega
            rw [hi5, bind_ok, hi6, bind_ok, hi8, bind_ok]
            obtain ⟨next1, hrel, hm1⟩ := relax_matches next2 Q1 hm2
              ef.val (bitOr1 es.val exp.val) file_used.val (sname_used.val + weight.val)
              hef_lt (bitOr1_lt _ _) hf_lt (by omega) i6 (by rw [hi6v, hi4v, hi5v']) i8 hi8v'
            refine ⟨next1, hrel, ?_⟩
            intro a b c d ha hb hc hd
            have := hm1 a b c d ha hb hc hd
            simpa [Q2, hws'] using this
          · have hws' : ¬ (weight.val ≤ rs.val) := hws
            simp only [hws, ↓reduceIte]
            refine ⟨next2, rfl, ?_⟩
            intro a b c d ha hb hc hd
            have := hm2 a b c d ha hb hc hd
            simpa [Q2, hws'] using this
        obtain ⟨next1, hnext1, hm1⟩ := hsname_step
        refine ⟨next1, hnext1, ?_⟩
        intro a b c d ha hb hc hd
        have heqv : Q2 a b c d ↔ StepPartial P f_cap.val s_cap.val weight.val exp.val (idx.val + 1) a b c d := by
          constructor
          · intro h
            rcases h with (hq0 | ⟨hwf', rfl, rfl, rfl, rfl⟩) | ⟨hws', rfl, rfl, rfl, rfl⟩
            · rcases hq0 with hp | ⟨e0, he0, hb, hw, hfc, hsc, hlt0, hp⟩ | ⟨e0, he0, hb, hw, hfc, hsc, hlt0, hp⟩
              · exact Or.inl hp
              · exact Or.inr (Or.inl ⟨e0, he0, hb, hw, hfc, hsc, by omega, hp⟩)
              · exact Or.inr (Or.inr ⟨e0, he0, hb, hw, hfc, hsc, by omega, hp⟩)
            · exact Or.inr (Or.inl ⟨ef.val, hef_lt, rfl, by omega, by omega, hact'.2.2,
                by rw [Nat.add_sub_cancel, hidx_eq]; omega, by rw [Nat.add_sub_cancel]; exact hP_cur⟩)
            · exact Or.inr (Or.inr ⟨es.val, hes_lt, rfl, by omega, hact'.2.1, by omega,
                by rw [Nat.add_sub_cancel, hidx_eq]; omega, by rw [Nat.add_sub_cancel]; exact hP_cur⟩)
          · intro h
            rcases h with hp | ⟨e0, he0, hb0, hw, hfc, hsc, hlt1, hp⟩ | ⟨e0, he0, hb0, hw, hfc, hsc, hlt1, hp⟩
            · exact Or.inl (Or.inl (Or.inl hp))
            · by_cases hlt0 : dpIdx e0 b (c - weight.val) d < idx.val
              · exact Or.inl (Or.inl (Or.inr (Or.inl ⟨e0, he0, hb0, hw, hfc, hsc, hlt0, hp⟩)))
              · have heq_i : dpIdx e0 b (c - weight.val) d = dpIdx ef.val es.val file_used.val sname_used.val := by omega
                obtain ⟨rfl, rfl, hc_sub, rfl⟩ := dpIdx_inj he0 hb (by omega) hd hef_lt hes_lt hf_lt hs_lt heq_i
                exact Or.inl (Or.inr ⟨by omega, hb0.symm, rfl, by omega, rfl⟩)
            · by_cases hlt0 : dpIdx a e0 c (d - weight.val) < idx.val
              · exact Or.inl (Or.inl (Or.inr (Or.inr ⟨e0, he0, hb0, hw, hfc, hsc, hlt0, hp⟩)))
              · have heq_i : dpIdx a e0 c (d - weight.val) = dpIdx ef.val es.val file_used.val sname_used.val := by omega
                obtain ⟨rfl, rfl, rfl, hd_sub⟩ := dpIdx_inj ha he0 hc (by omega) hef_lt hes_lt hf_lt hs_lt heq_i
                exact Or.inr ⟨by omega, rfl, hb0.symm, rfl, by omega⟩
        have h1 := hm1 a b c d ha hb hc hd
        exact ⟨fun h => h1.1 (heqv.mpr h), fun h => h1.2 (fun hq => h (heqv.mp hq))⟩
      · simp only [hact, Bool.false_eq_true, ↓reduceIte]
        have hnot_act : ¬ (P ef.val es.val file_used.val sname_used.val ∧
            file_used.val ≤ f_cap.val ∧ sname_used.val ≤ s_cap.val) := by
          rintro ⟨hp, hff, hss⟩
          apply hact
          have hgv := (hm_dp ef.val es.val file_used.val sname_used.val hef_lt hes_lt hf_lt hs_lt).1 hp
          have hne : gain ≠ 255#u8 := by
            intro h255
            have hv255 : gain.val = 255 := by simp [h255]
            rw [hgain_idx] at hv255; omega
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
          exact ⟨⟨hne, hff⟩, hss⟩
        refine ⟨next, rfl, ?_⟩
        intro a b c d ha hb hc hd
        have heqv : Q0 a b c d ↔ StepPartial P f_cap.val s_cap.val weight.val exp.val (idx.val + 1) a b c d := by
          constructor
          · intro h
            rcases h with hp | ⟨e0, he0, hb0, hw, hfc, hsc, hlt0, hp⟩ | ⟨e0, he0, hb0, hw, hfc, hsc, hlt0, hp⟩
            · exact Or.inl hp
            · exact Or.inr (Or.inl ⟨e0, he0, hb0, hw, hfc, hsc, by omega, hp⟩)
            · exact Or.inr (Or.inr ⟨e0, he0, hb0, hw, hfc, hsc, by omega, hp⟩)
          · intro h
            rcases h with hp | ⟨e0, he0, hb0, hw, hfc, hsc, hlt1, hp⟩ | ⟨e0, he0, hb0, hw, hfc, hsc, hlt1, hp⟩
            · exact Or.inl hp
            · by_cases hlt0 : dpIdx e0 b (c - weight.val) d < idx.val
              · exact Or.inr (Or.inl ⟨e0, he0, hb0, hw, hfc, hsc, hlt0, hp⟩)
              · exfalso
                have heq_i : dpIdx e0 b (c - weight.val) d = dpIdx ef.val es.val file_used.val sname_used.val := by omega
                obtain ⟨rfl, rfl, hc_sub, rfl⟩ := dpIdx_inj he0 hb (by omega) hd hef_lt hes_lt hf_lt hs_lt heq_i
                exact hnot_act ⟨hc_sub ▸ hp, by omega, hsc⟩
            · by_cases hlt0 : dpIdx a e0 c (d - weight.val) < idx.val
              · exact Or.inr (Or.inr ⟨e0, he0, hb0, hw, hfc, hsc, hlt0, hp⟩)
              · exfalso
                have heq_i : dpIdx a e0 c (d - weight.val) = dpIdx ef.val es.val file_used.val sname_used.val := by omega
                obtain ⟨rfl, rfl, rfl, hd_sub⟩ := dpIdx_inj ha he0 hc (by omega) hef_lt hes_lt hf_lt hs_lt heq_i
                exact hnot_act ⟨hd_sub ▸ hp, hfc, by omega⟩
        have h0 := hm a b c d ha hb hc hd
        exact ⟨fun h => h0.1 (heqv.mpr h), fun h => h0.2 (fun hq => h (heqv.mp hq))⟩
    obtain ⟨next1, hnext1, hm1⟩ := hstep_next
    rw [hnext1, bind_ok, hidx1, bind_ok]
    exact ih next1 idx1 (by omega) (by omega) (by simpa [hidx1v'] using hm1)

theorem dp_step_spec (dp next : Array U8 32768#usize)
    (P : Nat → Nat → Nat → Nat → Prop)
    (hm_dp : DpMatches dp P)
    (hP_bnd : ∀ ef es f s, P ef es f s → ef < 2 ∧ es < 2 ∧ f ≤ 127 ∧ s ≤ 63)
    (len f_cap s_cap : Usize) (hf_cap : f_cap.val ≤ 127) (hs_cap : s_cap.val ≤ 63) :
    ∃ next', dhcp.dp_step dp next len f_cap s_cap = ok next' ∧
      DpMatches next' (fun ef es f s =>
        P ef es f s ∨
        let w := chunkRem len.val + 2
        let exp := if len.val > 255 then 1 else 0
        (∃ ef0, ef0 < 2 ∧ bitOr1 ef0 exp = ef ∧ w ≤ f ∧ f ≤ f_cap.val ∧ s ≤ s_cap.val ∧ P ef0 es (f - w) s) ∨
        (∃ es0, es0 < 2 ∧ bitOr1 es0 exp = es ∧ w ≤ s ∧ f ≤ f_cap.val ∧ s ≤ s_cap.val ∧ P ef es0 f (s - w))) := by
  unfold dhcp.dp_step
  have hlen : (Array.to_slice next).val.length = (Array.to_slice dp).val.length := by
    rw [Array.val_to_slice, Array.val_to_slice, next.property, dp.property]
  rw [Array.to_slice_mut, lift, bind_ok₂, lift, bind_ok, copy_from_slice_ok _ _ hlen, bind_ok]
  obtain ⟨r, hr, hrv⟩ := chunk_rem_spec len
  have hr_le : r.val ≤ 255 := by rw [hrv]; exact chunkRem_le _
  obtain ⟨w, hw, hwv⟩ := Library.ok_of_spec (Usize.add_spec (x := r) (y := 2#usize) (by scalar_tac))
  have hwv' : w.val = chunkRem len.val + 2 := by simpa [hrv] using hwv
  rw [hr, bind_ok, hw, bind_ok]
  set next1 := Array.from_slice next (Array.to_slice dp)
  have hnext1v : next1.val = dp.val := by
    rw [Array.from_slice_val next (Array.to_slice dp) (by rw [Array.val_to_slice, dp.property]), Array.val_to_slice]
  set exp : Usize := UScalar.cast_fromBool .Usize (decide (len > 255#usize))
  have hexpv : exp.val = if len.val > 255 then 1 else 0 := by
    rw [cast_fromBool_usize_val]
    by_cases h : len.val > 255
    · have h' : len > 255#usize := h; simp [h, h']
    · have h' : ¬ (len > 255#usize) := h; simp [h, h']
  rw [lift, bind_ok]
  have hm0 : DpMatches next1 (StepPartial P f_cap.val s_cap.val w.val exp.val 0) := by
    intro ef es f s hef hes hf hs
    have hsp : StepPartial P f_cap.val s_cap.val w.val exp.val 0 ef es f s ↔ P ef es f s := by
      unfold StepPartial; simp
    have hdp := hm_dp ef es f s hef hes hf hs
    simp only [hnext1v]
    exact ⟨fun h => hdp.1 (hsp.mp h), fun h => hdp.2 (fun hp => h (hsp.mpr hp))⟩
  obtain ⟨next', hloop, hm'⟩ := dp_step_loop_spec dp P hm_dp hP_bnd f_cap s_cap w exp
    hf_cap hs_cap (by omega) (by rw [hexpv]; split <;> omega) 32768 next1 0#usize (by simp) (by simp) hm0
  refine ⟨next', hloop, ?_⟩
  intro ef es f s hef hes hf hs
  have heqv : StepPartial P f_cap.val s_cap.val w.val exp.val 32768 ef es f s ↔
      (P ef es f s ∨
        (∃ ef0, ef0 < 2 ∧ bitOr1 ef0 (if len.val > 255 then 1 else 0) = ef ∧
          chunkRem len.val + 2 ≤ f ∧ f ≤ f_cap.val ∧ s ≤ s_cap.val ∧ P ef0 es (f - (chunkRem len.val + 2)) s) ∨
        (∃ es0, es0 < 2 ∧ bitOr1 es0 (if len.val > 255 then 1 else 0) = es ∧
          chunkRem len.val + 2 ≤ s ∧ f ≤ f_cap.val ∧ s ≤ s_cap.val ∧ P ef es0 f (s - (chunkRem len.val + 2)))) := by
    unfold StepPartial
    rw [hwv', hexpv]
    constructor
    · rintro (hp | ⟨e0, he0, hb, hw1, hfc, hsc, -, hp⟩ | ⟨e0, he0, hb, hw1, hfc, hsc, -, hp⟩)
      · exact Or.inl hp
      · exact Or.inr (Or.inl ⟨e0, he0, hb, hw1, hfc, hsc, hp⟩)
      · exact Or.inr (Or.inr ⟨e0, he0, hb, hw1, hfc, hsc, hp⟩)
    · rintro (hp | ⟨e0, he0, hb, hw1, hfc, hsc, hp⟩ | ⟨e0, he0, hb, hw1, hfc, hsc, hp⟩)
      · exact Or.inl hp
      · exact Or.inr (Or.inl ⟨e0, he0, hb, hw1, hfc, hsc, dpIdx_lt _ _ _ _ he0 hes (by omega) hs, hp⟩)
      · exact Or.inr (Or.inr ⟨e0, he0, hb, hw1, hfc, hsc, dpIdx_lt _ _ _ _ hef he0 hf (by omega), hp⟩)
  have h1 := hm' ef es f s hef hes hf hs
  exact ⟨fun h => h1.1 (heqv.mpr h), fun h => h1.2 (fun hs' => h (heqv.mp hs'))⟩

private theorem dp_prefix_loop_spec (options : Slice dhcp.OptionEntry)
    (skip count f_cap s_cap : Usize)
    (hcnt : count.val ≤ options.val.length)
    (hf_cap : f_cap.val ≤ 127) (hs_cap : s_cap.val ≤ 63) :
    ∀ rem (dp next : Array U8 32768#usize) (i : Usize),
      count.val - i.val = rem → i.val ≤ count.val →
      DpMatches dp (DpReach options skip.val f_cap.val s_cap.val i.val) →
      ∃ dp' next', dhcp.dp_prefix_loop options skip count f_cap s_cap dp next i = ok (dp', next') ∧
        DpMatches dp' (DpReach options skip.val f_cap.val s_cap.val count.val) := by
  intro rem
  induction rem with
  | zero =>
    intro dp next i hrem hi hm
    rw [dhcp.dp_prefix_loop]
    have heq : i.val = count.val := by omega
    have hnot : ¬ (i < count) := by change ¬ (i.val < count.val); omega
    simp only [hnot, ↓reduceIte]
    exact ⟨dp, next, rfl, by simpa [heq] using hm⟩
  | succ rem ih =>
    intro dp next i hrem hi hm
    have hlt : i.val < count.val := by omega
    have hlt_u : i < count := hlt
    have hlt_o : i.val < options.val.length := by omega
    rw [dhcp.dp_prefix_loop]
    simp only [hlt_u, ↓reduceIte, slice_idx options i hlt_o, bind_ok]
    set oe := options.val[i.val]'hlt_o
    obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have hi1v' : i1.val = i.val + 1 := by simpa using hi1v
    have hstep : ∃ dp1 next1,
        (if (i != skip) && (oe.code != 52#u8) then do
          let next2 ← dhcp.dp_step dp next oe.len f_cap s_cap
          let (s, back) ← lift (Array.to_slice_mut dp)
          let s1 ← lift (Array.to_slice next2)
          let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
          ok (back s2, next2)
        else ok (dp, next)) = ok (dp1, next1) ∧
        DpMatches dp1 (DpReach options skip.val f_cap.val s_cap.val (i.val + 1)) := by
      by_cases hact : (i != skip) && (oe.code != 52#u8)
      · have hact' : i.val ≠ skip.val ∧ oe.code ≠ 52#u8 := by
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hact
          exact ⟨fun h => hact.1 ((usize_eq_iff _ _).mpr h), hact.2⟩
        simp only [hact, ↓reduceIte]
        have hbnd : ∀ ef es f s, DpReach options skip.val f_cap.val s_cap.val i.val ef es f s →
            ef < 2 ∧ es < 2 ∧ f ≤ 127 ∧ s ≤ 63 := by
          intro ef es f s hr
          have := dpReach_bounds options skip.val f_cap.val s_cap.val i.val ef es f s hr
          omega
        obtain ⟨next2, hst, hm2⟩ := dp_step_spec dp next _ hm hbnd oe.len f_cap s_cap hf_cap hs_cap
        rw [hst, bind_ok]
        have hlen : (Array.to_slice dp).val.length = (Array.to_slice next2).val.length := by
          rw [Array.val_to_slice, Array.val_to_slice, dp.property, next2.property]
        rw [Array.to_slice_mut, lift, bind_ok₂, lift, bind_ok, copy_from_slice_ok _ _ hlen, bind_ok]
        set dp2 := Array.from_slice dp (Array.to_slice next2)
        have hdp2v : dp2.val = next2.val := by
          rw [Array.from_slice_val dp (Array.to_slice next2) (by rw [Array.val_to_slice, next2.property]), Array.val_to_slice]
        refine ⟨dp2, next2, rfl, ?_⟩
        intro ef es f s hef hes hf hs
        have h1 := hm2 ef es f s hef hes hf hs
        simp only [hdp2v]
        have heqv : DpReach options skip.val f_cap.val s_cap.val (i.val + 1) ef es f s ↔
            (DpReach options skip.val f_cap.val s_cap.val i.val ef es f s ∨
              (∃ ef0, ef0 < 2 ∧ bitOr1 ef0 (if oe.len.val > 255 then 1 else 0) = ef ∧
                chunkRem oe.len.val + 2 ≤ f ∧ f ≤ f_cap.val ∧ s ≤ s_cap.val ∧
                DpReach options skip.val f_cap.val s_cap.val i.val ef0 es (f - (chunkRem oe.len.val + 2)) s) ∨
              (∃ es0, es0 < 2 ∧ bitOr1 es0 (if oe.len.val > 255 then 1 else 0) = es ∧
                chunkRem oe.len.val + 2 ≤ s ∧ f ≤ f_cap.val ∧ s ≤ s_cap.val ∧
                DpReach options skip.val f_cap.val s_cap.val i.val ef es0 f (s - (chunkRem oe.len.val + 2)))) := by
          conv_lhs => unfold DpReach
          constructor
          · rintro (h0 | ⟨_, -, -, htr⟩)
            · exact Or.inl h0
            · exact Or.inr htr
          · rintro (h0 | htr)
            · exact Or.inl h0
            · exact Or.inr ⟨hlt_o, hact'.1, hact'.2, htr⟩
        exact ⟨fun h => h1.1 (heqv.mp h), fun h => h1.2 (fun h' => h (heqv.mpr h'))⟩
      · have hnot' : i.val = skip.val ∨ oe.code = 52#u8 := by
          by_contra h
          push Not at h
          apply hact
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
          exact ⟨fun he => h.1 (congrArg UScalar.val he), h.2⟩
        simp only [hact, Bool.false_eq_true, ↓reduceIte]
        refine ⟨dp, next, rfl, ?_⟩
        intro ef es f s hef hes hf hs
        have heqv : DpReach options skip.val f_cap.val s_cap.val (i.val + 1) ef es f s ↔
            DpReach options skip.val f_cap.val s_cap.val i.val ef es f s := by
          conv_lhs => unfold DpReach
          constructor
          · rintro (h0 | ⟨_, hns, hn52, -⟩)
            · exact h0
            · rcases hnot' with hs' | h52'
              · exact absurd hs' hns
              · exact absurd h52' hn52
          · exact Or.inl
        have h0 := hm ef es f s hef hes hf hs
        exact ⟨fun h => h0.1 (heqv.mp h), fun h => h0.2 (fun h' => h (heqv.mpr h'))⟩
    obtain ⟨dp1, next1, hst, hm1⟩ := hstep
    rw [hst, bind_ok₂, hi1, bind_ok]
    exact ih dp1 next1 i1 (by omega) (by omega) (by simpa [hi1v'] using hm1)

theorem dp_prefix_spec (options : Slice dhcp.OptionEntry)
    (skip count f_cap s_cap : Usize) (dp next : Array U8 32768#usize)
    (hcnt : count.val ≤ options.val.length)
    (hf_cap : f_cap.val ≤ 127) (hs_cap : s_cap.val ≤ 63) :
    ∃ dp' next', dhcp.dp_prefix options skip count f_cap s_cap dp next = ok (dp', next') ∧
      DpMatches dp' (DpReach options skip.val f_cap.val s_cap.val count.val) := by
  unfold dhcp.dp_prefix
  obtain ⟨s1, hs1, hs1v⟩ := slice_fill_ok (Array.to_slice dp) 255#u8
  have hsl : s1.val.length = (32768#usize).val := by
    rw [hs1v, List.length_replicate, Array.val_to_slice, dp.property]
  obtain ⟨i0, hi0, hi0v⟩ := dp_idx_spec 0#usize 0#usize 0#usize 0#usize (by simp) (by simp) (by simp) (by simp)
  have hi0v' : i0.val = 0 := by simpa [dpIdx] using hi0v
  set dp1 := Array.from_slice dp s1
  have hdp1v : dp1.val = List.replicate 32768 255#u8 := by
    rw [Array.from_slice_val dp s1 hsl, hs1v, Array.val_to_slice, dp.property]; rfl
  obtain ⟨dp2, hdp2, hdp2v⟩ := array_update_ok dp1 i0 0#u8 (by simp; omega)
  rw [Array.to_slice_mut, lift, bind_ok₂, hs1, bind_ok, hi0, bind_ok]
  dsimp only
  rw [hdp2, bind_ok]
  have hm0 : DpMatches dp2 (DpReach options skip.val f_cap.val s_cap.val 0) := by
    intro ef es f s hef hes hf hs
    by_cases h0 : dpIdx ef es f s = 0
    · have hzeros : ef = 0 ∧ es = 0 ∧ f = 0 ∧ s = 0 := by unfold dpIdx at h0; omega
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hzeros
      have hget : dp2.val[dpIdx 0 0 0 0]'(by rw [dp2.property]; simp [dpIdx]) = 0#u8 := by
        simp only [hdp2v, hi0v', dpIdx, List.getElem_set_self]
      refine ⟨fun _ => by simp [hget], fun hn => absurd ⟨rfl, rfl, rfl, rfl⟩ hn⟩
    · have hne : i0.val ≠ dpIdx ef es f s := by omega
      have hget : dp2.val[dpIdx ef es f s]'(by rw [dp2.property]; simp; exact dpIdx_lt _ _ _ _ hef hes hf hs) = 255#u8 := by
        simp only [hdp2v]
        rw [List.getElem_set_ne hne _]
        have h := congrArg (fun l => l[dpIdx ef es f s]?) hdp1v
        simp only [List.getElem?_eq_getElem (by rw [dp1.property]; simp; exact dpIdx_lt _ _ _ _ hef hes hf hs),
          List.getElem?_replicate, dpIdx_lt _ _ _ _ hef hes hf hs, ↓reduceIte, Option.some.injEq] at h
        exact h
      have hnot : ¬ DpReach options skip.val f_cap.val s_cap.val 0 ef es f s := by
        rintro ⟨rfl, rfl, rfl, rfl⟩; exact h0 rfl
      exact ⟨fun hp => absurd hp hnot, fun _ => hget⟩
  exact dp_prefix_loop_spec options skip count f_cap s_cap hcnt hf_cap hs_cap
    count.val dp2 next 0#usize (by simp) (by simp) hm0

/-! ### `split_item_alloc`, `state_total_gain`, `find_win` -/

def splitItemAlloc (len rem_f rem_s : Nat) (ef es : Bool) : Option (Nat × Nat) :=
  let r := chunkRem len
  if r > (rem_f - 2) + (rem_s - 2) then none
  else if ef && !es then
    if rem_s ≥ r + 2 then some (0, r + 2)
    else if rem_s ≥ 2 ∧ rem_f ≥ 2 then
      let bf := r + 4 - rem_s
      if bf ≤ rem_f then some (bf, rem_s) else none
    else none
  else
    if rem_f ≥ r + 2 then some (r + 2, 0)
    else if rem_f ≥ 2 ∧ rem_s ≥ 2 then
      let bs := r + 4 - rem_f
      if bs ≤ rem_s then some (rem_f, bs) else none
    else none

theorem splitItemAlloc_bounds {len rem_f rem_s bf bs : Nat} {ef es : Bool}
    (h : splitItemAlloc len rem_f rem_s ef es = some (bf, bs)) :
    bf ≤ rem_f ∧ bs ≤ rem_s ∧
    (bf = 0 ∨ 2 ≤ bf) ∧ (bs = 0 ∨ 2 ≤ bs) ∧
    (bf - 2) + (bs - 2) = chunkRem len ∧
    (2 ≤ bf ∨ 2 ≤ bs) := by
  unfold splitItemAlloc at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hle
    split at h
    · split at h
      · injection h with h; cases h; omega
      · split at h
        · split at h
          · injection h with h; cases h; omega
          · cases h
        · cases h
    · split at h
      · injection h with h; cases h; omega
      · split at h
        · split at h
          · injection h with h; cases h; omega
          · cases h
        · cases h

theorem split_item_alloc_spec (len rem_f rem_s : Usize) (ef es : Bool)
    (hrf : rem_f.val ≤ 127) (hrs : rem_s.val ≤ 63) :
    ∃ o, dhcp.split_item_alloc len rem_f rem_s ef es = ok o ∧
      o.map (fun p => (p.1.val, p.2.val)) = splitItemAlloc len.val rem_f.val rem_s.val ef es := by
  unfold dhcp.split_item_alloc splitItemAlloc
  obtain ⟨r, hr, hrv⟩ := chunk_rem_spec len
  obtain ⟨i, hi, hiv⟩ := area_cap_spec rem_f
  obtain ⟨i1, hi1, hi1v⟩ := area_cap_spec rem_s
  obtain ⟨cs, hcs, hcsv⟩ := Library.ok_of_spec (Usize.add_spec (x := i) (y := i1) (by scalar_tac))
  have hcsv' : cs.val = (rem_f.val - 2) + (rem_s.val - 2) := by simpa [hiv, hi1v] using hcsv
  rw [hr, bind_ok, hi, bind_ok, hi1, bind_ok, hcs, bind_ok]
  dsimp only
  by_cases hgt : r > cs
  · have hgt' : chunkRem len.val > (rem_f.val - 2) + (rem_s.val - 2) := by
      have : r.val > cs.val := hgt; omega
    simp only [hgt, hgt', ↓reduceIte]
    exact ⟨none, rfl, rfl⟩
  · have hle' : ¬ (chunkRem len.val > (rem_f.val - 2) + (rem_s.val - 2)) := by
      have : ¬ (r.val > cs.val) := hgt; omega
    have hr_small : r.val ≤ 186 := by omega
    simp only [hgt, hle', ↓reduceIte]
    obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec (Usize.add_spec (x := r) (y := 2#usize) (by scalar_tac))
    have hi2v' : i2.val = chunkRem len.val + 2 := by simpa [hrv] using hi2v
    by_cases he : ef = true ∧ es = false
    · obtain ⟨rfl, rfl⟩ := he
      simp only [Bool.not_false, Bool.and_self, ↓reduceIte, hi2, bind_ok]
      by_cases hge : rem_s >= i2
      · have hge' : rem_s.val ≥ chunkRem len.val + 2 := by have : rem_s.val ≥ i2.val := hge; omega
        simp only [hge, hge', ↓reduceIte]
        exact ⟨some (0#usize, i2), rfl, by simp [hi2v']⟩
      · have hlt' : ¬ (rem_s.val ≥ chunkRem len.val + 2) := by have : ¬ (rem_s.val ≥ i2.val) := hge; omega
        simp only [hge, hlt', ↓reduceIte]
        by_cases h2 : rem_s.val ≥ 2 ∧ rem_f.val ≥ 2
        · have h2b : (decide (rem_s >= 2#usize) && decide (rem_f >= 2#usize)) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨by change 2 ≤ rem_s.val; omega, by change 2 ≤ rem_f.val; omega⟩
          simp only [h2b, h2, ↓reduceIte]
          obtain ⟨i3, hi3, hi3v⟩ := Library.ok_of_spec (Usize.add_spec (x := r) (y := 4#usize) (by scalar_tac))
          have hi3v' : i3.val = chunkRem len.val + 4 := by simpa [hrv] using hi3v
          obtain ⟨bf, hbf, hbfv⟩ := Library.ok_of_spec (Usize.sub_spec (x := i3) (y := rem_s) (by scalar_tac))
          have hbfv' : bf.val = chunkRem len.val + 4 - rem_s.val := by simpa [hi3v'] using hbfv.1
          rw [hi3, bind_ok, hbf, bind_ok]
          by_cases hbfle : bf <= rem_f
          · have hbfle' : chunkRem len.val + 4 - rem_s.val ≤ rem_f.val := by have : bf.val ≤ rem_f.val := hbfle; omega
            simp only [hbfle, hbfle', ↓reduceIte]
            exact ⟨some (bf, rem_s), rfl, by simp [hbfv']⟩
          · have hbfgt' : ¬ (chunkRem len.val + 4 - rem_s.val ≤ rem_f.val) := by have : ¬ (bf.val ≤ rem_f.val) := hbfle; omega
            simp only [hbfle, hbfgt', ↓reduceIte]
            exact ⟨none, rfl, rfl⟩
        · have h2b : (decide (rem_s >= 2#usize) && decide (rem_f >= 2#usize)) = false := by
            rw [Bool.eq_false_iff]; intro ht
            simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
            exact h2 ⟨ht.1, ht.2⟩
          simp only [h2b, h2, Bool.false_eq_true, ↓reduceIte]
          exact ⟨none, rfl, rfl⟩
    · have hef_f : (ef && !es) = false := by
        cases ef <;> cases es <;> simp_all
      have hef_f' : (ef && decide (¬ es = true)) = false := by
        cases ef <;> cases es <;> simp_all
      simp only [hef_f, hef_f', Bool.false_eq_true, ↓reduceIte, hi2, bind_ok]
      by_cases hge : rem_f >= i2
      · have hge' : rem_f.val ≥ chunkRem len.val + 2 := by have : rem_f.val ≥ i2.val := hge; omega
        simp only [hge, hge', ↓reduceIte]
        exact ⟨some (i2, 0#usize), rfl, by simp [hi2v']⟩
      · have hlt' : ¬ (rem_f.val ≥ chunkRem len.val + 2) := by have : ¬ (rem_f.val ≥ i2.val) := hge; omega
        simp only [hge, hlt', ↓reduceIte]
        by_cases h2 : rem_f.val ≥ 2 ∧ rem_s.val ≥ 2
        · have h2b : (decide (rem_f >= 2#usize) && decide (rem_s >= 2#usize)) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨by change 2 ≤ rem_f.val; omega, by change 2 ≤ rem_s.val; omega⟩
          simp only [h2b, h2, ↓reduceIte]
          obtain ⟨i3, hi3, hi3v⟩ := Library.ok_of_spec (Usize.add_spec (x := r) (y := 4#usize) (by scalar_tac))
          have hi3v' : i3.val = chunkRem len.val + 4 := by simpa [hrv] using hi3v
          obtain ⟨bs, hbs, hbsv⟩ := Library.ok_of_spec (Usize.sub_spec (x := i3) (y := rem_f) (by scalar_tac))
          have hbsv' : bs.val = chunkRem len.val + 4 - rem_f.val := by simpa [hi3v'] using hbsv.1
          rw [hi3, bind_ok, hbs, bind_ok]
          by_cases hbsle : bs <= rem_s
          · have hbsle' : chunkRem len.val + 4 - rem_f.val ≤ rem_s.val := by have : bs.val ≤ rem_s.val := hbsle; omega
            simp only [hbsle, hbsle', ↓reduceIte]
            exact ⟨some (rem_f, bs), rfl, by simp [hbsv']⟩
          · have hbsgt' : ¬ (chunkRem len.val + 4 - rem_f.val ≤ rem_s.val) := by have : ¬ (bs.val ≤ rem_s.val) := hbsle; omega
            simp only [hbsle, hbsgt', ↓reduceIte]
            exact ⟨none, rfl, rfl⟩
        · have h2b : (decide (rem_f >= 2#usize) && decide (rem_s >= 2#usize)) = false := by
            rw [Bool.eq_false_iff]; intro ht
            simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
            exact h2 ⟨ht.1, ht.2⟩
          simp only [h2b, h2, Bool.false_eq_true, ↓reduceIte]
          exact ⟨none, rfl, rfl⟩

def stateTotalGain (g ef es rem_f rem_s : Nat) (split_len : Option Nat) : Nat :=
  match split_len with
  | none =>
    let add_f := if ef = 1 then rem_f else rem_f - 2
    let add_s := if es = 1 then rem_s else rem_s - 2
    g + add_f + add_s
  | some len =>
    match splitItemAlloc len rem_f rem_s (ef == 1) (es == 1) with
    | none => 0
    | some (bf, bs) =>
      let left_f := rem_f - bf
      let left_s := rem_s - bs
      let add_f := if ef = 1 ∨ (bf ≥ 2 ∧ len > 255) then left_f else left_f - 2
      let add_s := if es = 1 ∨ (bs ≥ 2 ∧ len > 255) then left_s else left_s - 2
      g + (chunkRem len + 2) + add_f + add_s

theorem state_total_gain_spec (g ef es rem_f rem_s : Usize) (split_len : Option Usize)
    (hg : g.val ≤ 255) (hrf : rem_f.val ≤ 127) (hrs : rem_s.val ≤ 63) :
    ∃ r, dhcp.state_total_gain g ef es rem_f rem_s split_len = ok r ∧
      r.val = stateTotalGain g.val ef.val es.val rem_f.val rem_s.val (split_len.map UScalar.val) := by
  unfold dhcp.state_total_gain stateTotalGain
  cases split_len with
  | none =>
    simp only [Option.map_none]
    have haf : ∃ af, (if ef = 1#usize then ok rem_f else dhcp.area_cap rem_f) = ok af ∧
        af.val = if ef.val = 1 then rem_f.val else rem_f.val - 2 := by
      by_cases h1 : ef = 1#usize
      · have h1' : ef.val = 1 := by simp [h1]
        exact ⟨rem_f, by simp [h1], by simp [h1']⟩
      · have h1' : ef.val ≠ 1 := fun h => h1 ((usize_eq_iff _ _).mpr (by simpa using h))
        obtain ⟨af, haf, hafv⟩ := area_cap_spec rem_f
        exact ⟨af, by simp [h1, haf], by simp [h1', hafv]⟩
    have has : ∃ as_, (if es = 1#usize then ok rem_s else dhcp.area_cap rem_s) = ok as_ ∧
        as_.val = if es.val = 1 then rem_s.val else rem_s.val - 2 := by
      by_cases h1 : es = 1#usize
      · have h1' : es.val = 1 := by simp [h1]
        exact ⟨rem_s, by simp [h1], by simp [h1']⟩
      · have h1' : es.val ≠ 1 := fun h => h1 ((usize_eq_iff _ _).mpr (by simpa using h))
        obtain ⟨as_, has, hasv⟩ := area_cap_spec rem_s
        exact ⟨as_, by simp [h1, has], by simp [h1', hasv]⟩
    obtain ⟨af, haf, hafv⟩ := haf
    obtain ⟨as_, has, hasv⟩ := has
    have haf_le : af.val ≤ 127 := by rw [hafv]; split <;> omega
    have has_le : as_.val ≤ 63 := by rw [hasv]; split <;> omega
    obtain ⟨i, hi, hiv⟩ := Library.ok_of_spec (Usize.add_spec (x := g) (y := af) (by scalar_tac))
    obtain ⟨r, hr, hrv⟩ := Library.ok_of_spec (Usize.add_spec (x := i) (y := as_) (by scalar_tac))
    refine ⟨r, by rw [haf, bind_ok, has, bind_ok, hi, bind_ok, hr], ?_⟩
    simp only [hrv, hiv, hafv, hasv]
  | some len =>
    simp only [Option.map_some]
    have hef_eq : decide (ef = 1#usize) = (ef.val == 1) := by
      rw [Bool.eq_iff_iff]; simp [usize_eq_iff]
    have hes_eq : decide (es = 1#usize) = (es.val == 1) := by
      rw [Bool.eq_iff_iff]; simp [usize_eq_iff]
    obtain ⟨o, ho, hov⟩ := split_item_alloc_spec len rem_f rem_s (decide (ef = 1#usize)) (decide (es = 1#usize)) hrf hrs
    rw [hef_eq, hes_eq] at hov
    rw [ho, bind_ok]
    cases o with
    | none =>
      simp only [Option.map_none] at hov
      rw [← hov]
      exact ⟨0#usize, rfl, rfl⟩
    | some p =>
      obtain ⟨bf, bs⟩ := p
      simp only [Option.map_some] at hov
      rw [← hov]
      have hbd := splitItemAlloc_bounds hov.symm
      obtain ⟨lf, hlf, hlfv⟩ := Library.ok_of_spec (Usize.sub_spec (x := rem_f) (y := bf) (by scalar_tac))
      obtain ⟨ls, hls, hlsv⟩ := Library.ok_of_spec (Usize.sub_spec (x := rem_s) (y := bs) (by scalar_tac))
      have hlfv' : lf.val = rem_f.val - bf.val := by simpa using hlfv.1
      have hlsv' : ls.val = rem_s.val - bs.val := by simpa using hlsv.1
      have haf : ∃ af,
          (if (decide (ef = 1#usize) || (decide (bf >= 2#usize) && decide (len > 255#usize))) = true
            then ok lf else dhcp.area_cap lf) = ok af ∧
          af.val = if ef.val = 1 ∨ (bf.val ≥ 2 ∧ len.val > 255) then lf.val else lf.val - 2 := by
        by_cases hc : ef.val = 1 ∨ (bf.val ≥ 2 ∧ len.val > 255)
        · have hcb : (decide (ef = 1#usize) || (decide (bf >= 2#usize) && decide (len > 255#usize))) = true := by
            simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, usize_eq_iff]
            simpa using hc
          exact ⟨lf, by simp only [hcb, ↓reduceIte], by simp only [hc, ↓reduceIte]⟩
        · have hcb : (decide (ef = 1#usize) || (decide (bf >= 2#usize) && decide (len > 255#usize))) = false := by
            rw [Bool.eq_false_iff]; intro ht
            simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, usize_eq_iff] at ht
            exact hc (by simpa using ht)
          obtain ⟨af, haf, hafv⟩ := area_cap_spec lf
          exact ⟨af, by simp only [hcb, Bool.false_eq_true, ↓reduceIte, haf], by simp only [hc, ↓reduceIte, hafv]⟩
      have has : ∃ as_,
          (if (decide (es = 1#usize) || (decide (bs >= 2#usize) && decide (len > 255#usize))) = true
            then ok ls else dhcp.area_cap ls) = ok as_ ∧
          as_.val = if es.val = 1 ∨ (bs.val ≥ 2 ∧ len.val > 255) then ls.val else ls.val - 2 := by
        by_cases hc : es.val = 1 ∨ (bs.val ≥ 2 ∧ len.val > 255)
        · have hcb : (decide (es = 1#usize) || (decide (bs >= 2#usize) && decide (len > 255#usize))) = true := by
            simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, usize_eq_iff]
            simpa using hc
          exact ⟨ls, by simp only [hcb, ↓reduceIte], by simp only [hc, ↓reduceIte]⟩
        · have hcb : (decide (es = 1#usize) || (decide (bs >= 2#usize) && decide (len > 255#usize))) = false := by
            rw [Bool.eq_false_iff]; intro ht
            simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, usize_eq_iff] at ht
            exact hc (by simpa using ht)
          obtain ⟨as_, has, hasv⟩ := area_cap_spec ls
          exact ⟨as_, by simp only [hcb, Bool.false_eq_true, ↓reduceIte, has], by simp only [hc, ↓reduceIte, hasv]⟩
      obtain ⟨af, haf, hafv⟩ := haf
      obtain ⟨as_, has, hasv⟩ := has
      obtain ⟨cr, hcr, hcrv⟩ := chunk_rem_spec len
      have hcr_le : cr.val ≤ 255 := by rw [hcrv]; exact chunkRem_le _
      have haf_le : af.val ≤ 127 := by rw [hafv]; split <;> omega
      have has_le : as_.val ≤ 63 := by rw [hasv]; split <;> omega
      obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (Usize.add_spec (x := cr) (y := 2#usize) (by scalar_tac))
      obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec (Usize.add_spec (x := g) (y := i1) (by scalar_tac))
      obtain ⟨i3, hi3, hi3v⟩ := Library.ok_of_spec (Usize.add_spec (x := i2) (y := af) (by scalar_tac))
      obtain ⟨r, hr, hrv⟩ := Library.ok_of_spec (Usize.add_spec (x := i3) (y := as_) (by scalar_tac))
      refine ⟨r, ?_, ?_⟩
      · change (do
          let left_file ← rem_f - bf
          let left_sname ← rem_s - bs
          let add_f ← if (decide (ef = 1#usize) || (decide (bf >= 2#usize) && decide (len > 255#usize))) = true
            then ok left_file else dhcp.area_cap left_file
          let add_s ← if (decide (es = 1#usize) || (decide (bs >= 2#usize) && decide (len > 255#usize))) = true
            then ok left_sname else dhcp.area_cap left_sname
          let i ← dhcp.chunk_rem len
          let i1 ← i + 2#usize
          let i2 ← g + i1
          let i3 ← i2 + add_f
          i3 + add_s) = ok r
        rw [hlf, bind_ok, hls, bind_ok, haf, bind_ok, has, bind_ok, hcr, bind_ok, hi1, bind_ok, hi2, bind_ok, hi3, bind_ok, hr]
      · have hi1v' : i1.val = chunkRem len.val + 2 := by simpa [hcrv] using hi1v
        simp only [hrv, hi3v, hi2v, hi1v', hafv, hasv, hlfv', hlsv']

private theorem find_win_loop_spec (dp : Array U8 32768#usize)
    (P : Nat → Nat → Nat → Nat → Prop) (hm : DpMatches dp P)
    (f_cap s_cap need : Usize) (split_len : Option Usize)
    (hf_cap : f_cap.val ≤ 127) (hs_cap : s_cap.val ≤ 63) :
    ∀ rem (idx : Usize), 32768 - idx.val = rem → idx.val ≤ 32768 →
      ∃ o, dhcp.find_win_loop dp f_cap s_cap need split_len idx = ok o ∧
        (match o with
         | some w =>
           w.ef.val < 2 ∧ w.es.val < 2 ∧ w.f.val ≤ f_cap.val ∧ w.s.val ≤ s_cap.val ∧
           P w.ef.val w.es.val w.f.val w.s.val ∧
           w.g.val = w.f.val + w.s.val ∧
           need.val ≤ stateTotalGain (w.f.val + w.s.val) w.ef.val w.es.val
             (f_cap.val - w.f.val) (s_cap.val - w.s.val) (split_len.map UScalar.val)
         | none =>
           ∀ ef es f s, ef < 2 → es < 2 → f ≤ f_cap.val → s ≤ s_cap.val →
             idx.val ≤ dpIdx ef es f s → P ef es f s →
             stateTotalGain (f + s) ef es (f_cap.val - f) (s_cap.val - s) (split_len.map UScalar.val) < need.val) := by
  intro rem
  induction rem with
  | zero =>
    intro idx hrem hle
    rw [dhcp.find_win_loop]
    have hnot : ¬ (idx < 32768#usize) := by change ¬ (idx.val < (32768#usize).val); simp; omega
    simp only [hnot, ↓reduceIte]
    refine ⟨none, rfl, ?_⟩
    intro ef es f s hef hes hf hs hge _
    have := dpIdx_lt ef es f s hef hes (by omega) (by omega); omega
  | succ rem ih =>
    intro idx hrem hle
    have hlt : idx.val < 32768 := by omega
    have hlt_u : idx < 32768#usize := by change idx.val < (32768#usize).val; simp; omega
    rw [dhcp.find_win_loop]
    simp only [hlt_u, ↓reduceIte, array_idx dp idx (by simp; omega), bind_ok]
    obtain ⟨sname_used, hsu, hsuv⟩ := Library.ok_of_spec (Usize.rem_spec (x := idx) (y := 64#usize) (by scalar_tac))
    obtain ⟨i_div, hidiv, hidivv⟩ := Library.ok_of_spec (Usize.div_spec (x := idx) (y := 64#usize) (by scalar_tac))
    obtain ⟨file_used, hfu, hfuv⟩ := Library.ok_of_spec (Usize.rem_spec (x := i_div) (y := 128#usize) (by scalar_tac))
    obtain ⟨i1_div, hi1div, hi1divv⟩ := Library.ok_of_spec (Usize.div_spec (x := idx) (y := 8192#usize) (by scalar_tac))
    obtain ⟨es, hes_ok, hesv⟩ := Library.ok_of_spec (Usize.rem_spec (x := i1_div) (y := 2#usize) (by scalar_tac))
    obtain ⟨ef, hef_ok, hefv⟩ := Library.ok_of_spec (Usize.div_spec (x := idx) (y := 16384#usize) (by scalar_tac))
    have hsuv' : sname_used.val = idx.val % 64 := by simpa using hsuv
    have hfuv' : file_used.val = (idx.val / 64) % 128 := by simpa [hidivv] using hfuv
    have hesv' : es.val = (idx.val / 8192) % 2 := by simpa [hi1divv] using hesv
    have hefv' : ef.val = idx.val / 16384 := by simpa using hefv
    have hef_lt : ef.val < 2 := by omega
    have hes_lt : es.val < 2 := by omega
    have hf_lt : file_used.val < 128 := by omega
    have hs_lt : sname_used.val < 64 := by omega
    have hidx_eq : dpIdx ef.val es.val file_used.val sname_used.val = idx.val := by
      rw [hefv', hesv', hfuv', hsuv']; exact dpIdx_of_nat idx.val hlt
    rw [hsu, bind_ok, hidiv, bind_ok, hfu, bind_ok, hi1div, bind_ok, hes_ok, bind_ok, hef_ok, bind_ok]
    set gain := dp.val[idx.val]'(by rw [dp.property]; simp; omega)
    have hgain_idx : gain = dp.val[dpIdx ef.val es.val file_used.val sname_used.val]'(by
        rw [dp.property]; simp; exact dpIdx_lt _ _ _ _ hef_lt hes_lt hf_lt hs_lt) := by
      simp only [gain, hidx_eq]
    obtain ⟨idx1, hidx1, hidx1v⟩ := Library.ok_of_spec (Usize.add_spec (x := idx) (y := 1#usize) (by scalar_tac))
    have hidx1v' : idx1.val = idx.val + 1 := by simpa using hidx1v
    by_cases hact : ((gain != 255#u8) && (file_used <= f_cap)) && (sname_used <= s_cap)
    · simp only [hact, ↓reduceIte, lift, bind_ok]
      have hact' : gain ≠ 255#u8 ∧ file_used.val ≤ f_cap.val ∧ sname_used.val ≤ s_cap.val := by
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hact
        exact ⟨hact.1.1, hact.1.2, hact.2⟩
      obtain ⟨hP_cur, hgain_val⟩ := dpMatches_of_ne_255 hm hef_lt hes_lt hf_lt hs_lt (hgain_idx ▸ hact'.1)
      have hgain_val' : gain.val = file_used.val + sname_used.val := by rw [hgain_idx]; exact hgain_val
      obtain ⟨i3, hi3, hi3v⟩ := Library.ok_of_spec (Usize.sub_spec (x := f_cap) (y := file_used) (by scalar_tac))
      obtain ⟨i4, hi4, hi4v⟩ := Library.ok_of_spec (Usize.sub_spec (x := s_cap) (y := sname_used) (by scalar_tac))
      have hi3v' : i3.val = f_cap.val - file_used.val := by simpa using hi3v.1
      have hi4v' : i4.val = s_cap.val - sname_used.val := by simpa using hi4v.1
      have hg_u : (UScalar.cast .Usize gain).val = file_used.val + sname_used.val := by
        rw [cast_usize_of_u8_val, hgain_val']
      obtain ⟨tot, htot, htotv⟩ := state_total_gain_spec (UScalar.cast .Usize gain) ef es i3 i4 split_len
        (by omega) (by omega) (by omega)
      rw [hg_u, hi3v', hi4v'] at htotv
      rw [hi3, bind_ok, hi4, bind_ok, htot, bind_ok]
      by_cases hwin : tot >= need
      · have hwin' : need.val ≤ tot.val := hwin
        simp only [hwin, ↓reduceIte]
        refine ⟨some { ef, es, f := file_used, s := sname_used, g := gain }, rfl, ?_⟩
        refine ⟨hef_lt, hes_lt, hact'.2.1, hact'.2.2, hP_cur, hgain_val', ?_⟩
        dsimp only; omega
      · have hlt_w : tot.val < need.val := by have : ¬ (tot.val ≥ need.val) := hwin; omega
        simp only [hwin, ↓reduceIte, hidx1, bind_ok]
        obtain ⟨o, ho, hov⟩ := ih idx1 (by omega) (by omega)
        refine ⟨o, ho, ?_⟩
        cases o with
        | some w => exact hov
        | none =>
          intro a b c d ha hb hc hd hge hp
          by_cases heq : dpIdx a b c d = idx.val
          · obtain ⟨rfl, rfl, rfl, rfl⟩ := dpIdx_inj ha hb (by omega) (by omega) hef_lt hes_lt hf_lt hs_lt (heq.trans hidx_eq.symm)
            omega
          · exact hov a b c d ha hb hc hd (by omega) hp
    · simp only [hact, Bool.false_eq_true, ↓reduceIte, hidx1, bind_ok]
      have hnot_act : ¬ (P ef.val es.val file_used.val sname_used.val ∧
          file_used.val ≤ f_cap.val ∧ sname_used.val ≤ s_cap.val) := by
        rintro ⟨hp, hff, hss⟩
        apply hact
        have hgv := (hm ef.val es.val file_used.val sname_used.val hef_lt hes_lt hf_lt hs_lt).1 hp
        have hne : gain ≠ 255#u8 := by
          intro h255; have hv : gain.val = 255 := by simp [h255]
          rw [hgain_idx] at hv; omega
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
        exact ⟨⟨hne, hff⟩, hss⟩
      obtain ⟨o, ho, hov⟩ := ih idx1 (by omega) (by omega)
      refine ⟨o, ho, ?_⟩
      cases o with
      | some w => exact hov
      | none =>
        intro a b c d ha hb hc hd hge hp
        by_cases heq : dpIdx a b c d = idx.val
        · exfalso
          obtain ⟨rfl, rfl, rfl, rfl⟩ := dpIdx_inj ha hb (by omega) (by omega) hef_lt hes_lt hf_lt hs_lt (heq.trans hidx_eq.symm)
          exact hnot_act ⟨hp, hc, hd⟩
        · exact hov a b c d ha hb hc hd (by omega) hp

theorem find_win_spec (dp : Array U8 32768#usize)
    (P : Nat → Nat → Nat → Nat → Prop) (hm : DpMatches dp P)
    (f_cap s_cap need : Usize) (split_len : Option Usize)
    (hf_cap : f_cap.val ≤ 127) (hs_cap : s_cap.val ≤ 63) :
    ∃ o, dhcp.find_win dp f_cap s_cap need split_len = ok o ∧
      (match o with
       | some w =>
         w.ef.val < 2 ∧ w.es.val < 2 ∧ w.f.val ≤ f_cap.val ∧ w.s.val ≤ s_cap.val ∧
         P w.ef.val w.es.val w.f.val w.s.val ∧
         w.g.val = w.f.val + w.s.val ∧
         need.val ≤ stateTotalGain (w.f.val + w.s.val) w.ef.val w.es.val
           (f_cap.val - w.f.val) (s_cap.val - w.s.val) (split_len.map UScalar.val)
       | none =>
         ∀ ef es f s, ef < 2 → es < 2 → f ≤ f_cap.val → s ≤ s_cap.val →
           P ef es f s →
           stateTotalGain (f + s) ef es (f_cap.val - f) (s_cap.val - s) (split_len.map UScalar.val) < need.val) := by
  unfold dhcp.find_win
  obtain ⟨o, ho, hov⟩ := find_win_loop_spec dp P hm f_cap s_cap need split_len hf_cap hs_cap 32768 0#usize (by simp) (by simp)
  refine ⟨o, ho, ?_⟩
  cases o with
  | some w => exact hov
  | none => intro ef es f s hef hes hf hs hp; exact hov ef es f s hef hes hf hs (by simp) hp

/-! ### `find_prev` and `try_pack_with_skip_loop` -/

private theorem find_prev_loop0_spec (dp : Array U8 32768#usize)
    (P : Nat → Nat → Nat → Nat → Prop) (hm : DpMatches dp P)
    (ef es f s w exp : Usize) (need_g : U8)
    (hes : es.val < 2) (hf : f.val < 128) (hs : s.val < 64)
    (hwf : w.val ≤ f.val) (hexp : exp.val < 2) (hng : need_g.val = (f.val - w.val) + s.val) :
    ∀ rem (ef0 : Usize), 2 - ef0.val = rem → ef0.val ≤ 2 →
      ∃ o, dhcp.find_prev_loop0 dp ef es f s w exp need_g ef0 = ok o ∧
        (match o with
         | some prev =>
           prev.ef.val < 2 ∧ prev.es = es ∧ prev.f.val = f.val - w.val ∧ prev.s = s ∧
           bitOr1 prev.ef.val exp.val = ef.val ∧
           P prev.ef.val es.val (f.val - w.val) s.val ∧
           prev.g.val = prev.f.val + prev.s.val
         | none =>
           ∀ e, ef0.val ≤ e → e < 2 → bitOr1 e exp.val = ef.val →
             ¬ P e es.val (f.val - w.val) s.val) := by
  intro rem
  induction rem with
  | zero =>
    intro ef0 hrem hle
    rw [dhcp.find_prev_loop0]
    have hnot : ¬ (ef0 < 2#usize) := by change ¬ (ef0.val < (2#usize).val); simp; omega
    simp only [hnot, ↓reduceIte]
    exact ⟨none, rfl, fun e h1 h2 => by omega⟩
  | succ rem ih =>
    intro ef0 hrem hle
    have hlt : ef0.val < 2 := by omega
    have hlt_u : ef0 < 2#usize := by change ef0.val < (2#usize).val; simp; omega
    rw [dhcp.find_prev_loop0]
    simp only [hlt_u, ↓reduceIte, lift, bind_ok]
    obtain ⟨ef01, hef01, hef01v⟩ := Library.ok_of_spec (Usize.add_spec (x := ef0) (y := 1#usize) (by scalar_tac))
    have hef01v' : ef01.val = ef0.val + 1 := by simpa using hef01v
    have hbor : (ef0 ||| exp).val = bitOr1 ef0.val exp.val := bitOr1_usize_val ef0 exp hlt hexp
    by_cases hmatch : (ef0 ||| exp) = ef
    · have hmatch' : bitOr1 ef0.val exp.val = ef.val := by rw [← hbor, hmatch]
      simp only [hmatch, ↓reduceIte]
      obtain ⟨i5, hi5, hi5v⟩ := Library.ok_of_spec (Usize.sub_spec (x := f) (y := w) (by scalar_tac))
      have hi5v' : i5.val = f.val - w.val := by simpa using hi5v.1
      obtain ⟨i6, hi6, hi6v⟩ := dp_idx_spec ef0 es i5 s hlt hes (by omega) hs
      have hi6_lt : i6.val < 32768 := by rw [hi6v]; exact dpIdx_lt _ _ _ _ hlt hes (by omega) hs
      rw [hi5, bind_ok, hi6, bind_ok, array_idx dp i6 (by simp; omega), bind_ok]
      set pg := dp.val[i6.val]'(by rw [dp.property]; simp; omega)
      have hpg_idx : pg = dp.val[dpIdx ef0.val es.val (f.val - w.val) s.val]'(by
          rw [dp.property]; simp; exact dpIdx_lt _ _ _ _ hlt hes (by omega) hs) := by
        simp only [pg, hi6v, hi5v']
      by_cases hok : (pg != 255#u8) && (pg >= need_g)
      · simp only [hok, ↓reduceIte]
        have hne : pg ≠ 255#u8 := by simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hok; exact hok.1
        obtain ⟨hp, hpgv⟩ := dpMatches_of_ne_255 hm hlt hes (by omega) hs (hpg_idx ▸ hne)
        refine ⟨some { ef := ef0, es, f := i5, s, g := pg }, rfl, ?_⟩
        refine ⟨hlt, rfl, hi5v', rfl, hmatch', hp, ?_⟩
        rw [hpg_idx, hpgv, hi5v']
      · simp only [hok, Bool.false_eq_true, ↓reduceIte, hef01, bind_ok]
        have hnot_p : ¬ P ef0.val es.val (f.val - w.val) s.val := by
          intro hp
          apply hok
          have hgv := (hm ef0.val es.val (f.val - w.val) s.val hlt hes (by omega) hs).1 hp
          have hpgv : pg.val = (f.val - w.val) + s.val := by rw [hpg_idx]; exact hgv
          have hne : pg ≠ 255#u8 := by
            intro h
            have hv255 : pg.val = 255 := by simp [h]
            omega
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
          exact ⟨hne, by change need_g.val ≤ pg.val; omega⟩
        obtain ⟨o, ho, hov⟩ := ih ef01 (by omega) (by omega)
        refine ⟨o, ho, ?_⟩
        cases o with
        | some prev => exact hov
        | none =>
          intro e he1 he2 hbe
          by_cases heeq : e = ef0.val
          · subst heeq; exact hnot_p
          · exact hov e (by omega) he2 hbe
    · have hnm : bitOr1 ef0.val exp.val ≠ ef.val := fun h => hmatch ((usize_eq_iff _ _).mpr (by rw [hbor, h]))
      simp only [hmatch, ↓reduceIte, hef01, bind_ok]
      obtain ⟨o, ho, hov⟩ := ih ef01 (by omega) (by omega)
      refine ⟨o, ho, ?_⟩
      cases o with
      | some prev => exact hov
      | none =>
        intro e he1 he2 hbe
        by_cases heeq : e = ef0.val
        · subst heeq; exact absurd hbe hnm
        · exact hov e (by omega) he2 hbe

private theorem find_prev_loop1_spec (dp : Array U8 32768#usize)
    (P : Nat → Nat → Nat → Nat → Prop) (hm : DpMatches dp P)
    (ef es f s w exp : Usize) (need_g : U8)
    (hef : ef.val < 2) (hf : f.val < 128) (hs : s.val < 64)
    (hws : w.val ≤ s.val) (hexp : exp.val < 2) (hng : need_g.val = f.val + (s.val - w.val)) :
    ∀ rem (es0 : Usize), 2 - es0.val = rem → es0.val ≤ 2 →
      ∃ o, dhcp.find_prev_loop1 dp ef es f s w exp need_g es0 = ok o ∧
        (match o with
         | some prev =>
           prev.ef = ef ∧ prev.es.val < 2 ∧ prev.f = f ∧ prev.s.val = s.val - w.val ∧
           bitOr1 prev.es.val exp.val = es.val ∧
           P ef.val prev.es.val f.val (s.val - w.val) ∧
           prev.g.val = prev.f.val + prev.s.val
         | none =>
           ∀ e, es0.val ≤ e → e < 2 → bitOr1 e exp.val = es.val →
             ¬ P ef.val e f.val (s.val - w.val)) := by
  intro rem
  induction rem with
  | zero =>
    intro es0 hrem hle
    rw [dhcp.find_prev_loop1]
    have hnot : ¬ (es0 < 2#usize) := by change ¬ (es0.val < (2#usize).val); simp; omega
    simp only [hnot, ↓reduceIte]
    exact ⟨none, rfl, fun e h1 h2 => by omega⟩
  | succ rem ih =>
    intro es0 hrem hle
    have hlt : es0.val < 2 := by omega
    have hlt_u : es0 < 2#usize := by change es0.val < (2#usize).val; simp; omega
    rw [dhcp.find_prev_loop1]
    simp only [hlt_u, ↓reduceIte, lift, bind_ok]
    obtain ⟨es01, hes01, hes01v⟩ := Library.ok_of_spec (Usize.add_spec (x := es0) (y := 1#usize) (by scalar_tac))
    have hes01v' : es01.val = es0.val + 1 := by simpa using hes01v
    have hbor : (es0 ||| exp).val = bitOr1 es0.val exp.val := bitOr1_usize_val es0 exp hlt hexp
    by_cases hmatch : (es0 ||| exp) = es
    · have hmatch' : bitOr1 es0.val exp.val = es.val := by rw [← hbor, hmatch]
      simp only [hmatch, ↓reduceIte]
      obtain ⟨i5, hi5, hi5v⟩ := Library.ok_of_spec (Usize.sub_spec (x := s) (y := w) (by scalar_tac))
      have hi5v' : i5.val = s.val - w.val := by simpa using hi5v.1
      obtain ⟨i6, hi6, hi6v⟩ := dp_idx_spec ef es0 f i5 hef hlt hf (by omega)
      have hi6_lt : i6.val < 32768 := by rw [hi6v]; exact dpIdx_lt _ _ _ _ hef hlt hf (by omega)
      rw [hi5, bind_ok, hi6, bind_ok, array_idx dp i6 (by simp; omega), bind_ok]
      set pg := dp.val[i6.val]'(by rw [dp.property]; simp; omega)
      have hpg_idx : pg = dp.val[dpIdx ef.val es0.val f.val (s.val - w.val)]'(by
          rw [dp.property]; simp; exact dpIdx_lt _ _ _ _ hef hlt hf (by omega)) := by
        simp only [pg, hi6v, hi5v']
      by_cases hok : (pg != 255#u8) && (pg >= need_g)
      · simp only [hok, ↓reduceIte]
        have hne : pg ≠ 255#u8 := by simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hok; exact hok.1
        obtain ⟨hp, hpgv⟩ := dpMatches_of_ne_255 hm hef hlt hf (by omega) (hpg_idx ▸ hne)
        refine ⟨some { ef, es := es0, f, s := i5, g := pg }, rfl, ?_⟩
        refine ⟨rfl, hlt, rfl, hi5v', hmatch', hp, ?_⟩
        rw [hpg_idx, hpgv, hi5v']
      · simp only [hok, Bool.false_eq_true, ↓reduceIte, hes01, bind_ok]
        have hnot_p : ¬ P ef.val es0.val f.val (s.val - w.val) := by
          intro hp
          apply hok
          have hgv := (hm ef.val es0.val f.val (s.val - w.val) hef hlt hf (by omega)).1 hp
          have hpgv : pg.val = f.val + (s.val - w.val) := by rw [hpg_idx]; exact hgv
          have hne : pg ≠ 255#u8 := by
            intro h
            have hv255 : pg.val = 255 := by simp [h]
            omega
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
          exact ⟨hne, by change need_g.val ≤ pg.val; omega⟩
        obtain ⟨o, ho, hov⟩ := ih es01 (by omega) (by omega)
        refine ⟨o, ho, ?_⟩
        cases o with
        | some prev => exact hov
        | none =>
          intro e he1 he2 hbe
          by_cases heeq : e = es0.val
          · subst heeq; exact hnot_p
          · exact hov e (by omega) he2 hbe
    · have hnm : bitOr1 es0.val exp.val ≠ es.val := fun h => hmatch ((usize_eq_iff _ _).mpr (by rw [hbor, h]))
      simp only [hmatch, ↓reduceIte, hes01, bind_ok]
      obtain ⟨o, ho, hov⟩ := ih es01 (by omega) (by omega)
      refine ⟨o, ho, ?_⟩
      cases o with
      | some prev => exact hov
      | none =>
        intro e he1 he2 hbe
        by_cases heeq : e = es0.val
        · subst heeq; exact absurd hbe hnm
        · exact hov e (by omega) he2 hbe

theorem find_prev_spec (dp : Array U8 32768#usize)
    (P : Nat → Nat → Nat → Nat → Prop) (hm : DpMatches dp P)
    (win : dhcp.DpWin) (len : Usize) (in_file : Bool)
    (hef : win.ef.val < 2) (hes : win.es.val < 2)
    (hf : win.f.val < 128) (hs : win.s.val < 64)
    (hg : win.g.val = win.f.val + win.s.val) :
    ∃ o, dhcp.find_prev dp win len in_file = ok o ∧
      let w := chunkRem len.val + 2
      let exp := if len.val > 255 then 1 else 0
      if in_file then
        match o with
        | some prev =>
          prev.ef.val < 2 ∧ prev.es = win.es ∧ prev.f.val = win.f.val - w ∧ prev.s = win.s ∧
          w ≤ win.f.val ∧ bitOr1 prev.ef.val exp = win.ef.val ∧
          P prev.ef.val win.es.val (win.f.val - w) win.s.val ∧
          prev.g.val = prev.f.val + prev.s.val
        | none =>
          ∀ e, e < 2 → bitOr1 e exp = win.ef.val → w ≤ win.f.val →
            ¬ P e win.es.val (win.f.val - w) win.s.val
      else
        match o with
        | some prev =>
          prev.ef = win.ef ∧ prev.es.val < 2 ∧ prev.f = win.f ∧ prev.s.val = win.s.val - w ∧
          w ≤ win.s.val ∧ bitOr1 prev.es.val exp = win.es.val ∧
          P win.ef.val prev.es.val win.f.val (win.s.val - w) ∧
          prev.g.val = prev.f.val + prev.s.val
        | none =>
          ∀ e, e < 2 → bitOr1 e exp = win.es.val → w ≤ win.s.val →
            ¬ P win.ef.val e win.f.val (win.s.val - w) := by
  unfold dhcp.find_prev
  obtain ⟨r, hr, hrv⟩ := chunk_rem_spec len
  have hr_le : r.val ≤ 255 := by rw [hrv]; exact chunkRem_le _
  obtain ⟨w, hw, hwv⟩ := Library.ok_of_spec (Usize.add_spec (x := r) (y := 2#usize) (by scalar_tac))
  have hwv' : w.val = chunkRem len.val + 2 := by simpa [hrv] using hwv
  rw [hr, bind_ok, hw, bind_ok]
  simp only [lift, bind_ok]
  have hgu : (UScalar.cast .Usize win.g).val = win.g.val := cast_usize_of_u8_val win.g
  by_cases hlt_g : UScalar.cast .Usize win.g < w
  · have hlt_g' : win.f.val + win.s.val < w.val := by have : (UScalar.cast .Usize win.g).val < w.val := hlt_g; omega
    simp only [hlt_g, ↓reduceIte]
    refine ⟨none, rfl, ?_⟩
    cases in_file <;> simp <;> intro e _ _ hle <;> omega
  · have hge_g : w.val ≤ win.f.val + win.s.val := by have : ¬ ((UScalar.cast .Usize win.g).val < w.val) := hlt_g; omega
    have hw_u8 : w.val < 256 := by omega
    simp only [hlt_g, ↓reduceIte]
    have hexp_ok : ∃ exp : Usize, (if len > 255#usize then ok 1#usize else ok 0#usize) = ok exp ∧
        exp.val = if len.val > 255 then 1 else 0 := by
      by_cases hgt : len > 255#usize
      · have hgt' : len.val > 255 := hgt
        exact ⟨1#usize, by simp [hgt], by simp [hgt']⟩
      · have hle' : ¬ (len.val > 255) := hgt
        exact ⟨0#usize, by simp [hgt], by simp [hle']⟩
    obtain ⟨exp, hexp_r, hexpv⟩ := hexp_ok
    rw [hexp_r, bind_ok]
    have hw8v : (UScalar.cast .U8 w).val = w.val := cast_u8_of_usize_val w hw_u8
    obtain ⟨ng, hng, hngv⟩ := Library.ok_of_spec (U8.sub_spec (x := win.g) (y := UScalar.cast .U8 w) (by scalar_tac))
    have hngv' : ng.val = win.f.val + win.s.val - w.val := by
      have : ng.val = win.g.val - (UScalar.cast .U8 w).val := by simpa using hngv.1
      omega
    rw [hng, bind_ok]
    cases in_file with
    | true =>
      simp only [↓reduceIte]
      by_cases hlt_f : win.f < w
      · have hlt_f' : win.f.val < w.val := hlt_f
        simp only [hlt_f, ↓reduceIte]
        exact ⟨none, rfl, fun e _ _ hle => by omega⟩
      · have hge_f : w.val ≤ win.f.val := by have : ¬ (win.f.val < w.val) := hlt_f; omega
        simp only [hlt_f, ↓reduceIte]
        obtain ⟨o, ho, hov⟩ := find_prev_loop0_spec dp P hm win.ef win.es win.f win.s w exp ng
          hes hf hs hge_f (by rw [hexpv]; split <;> omega) (by omega) 2 0#usize (by simp) (by simp)
        refine ⟨o, ho, ?_⟩
        cases o with
        | some prev =>
          obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hov
          exact ⟨h1, h2, by omega, h4, by omega, by rwa [← hexpv], by simpa [hwv'] using h6, h7⟩
        | none =>
          intro e he hbe _
          simpa [hwv'] using hov e (by simp) he (by rw [hexpv]; exact hbe)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hlt_s : win.s < w
      · have hlt_s' : win.s.val < w.val := hlt_s
        simp only [hlt_s, ↓reduceIte]
        exact ⟨none, rfl, fun e _ _ hle => by omega⟩
      · have hge_s : w.val ≤ win.s.val := by have : ¬ (win.s.val < w.val) := hlt_s; omega
        simp only [hlt_s, ↓reduceIte]
        obtain ⟨o, ho, hov⟩ := find_prev_loop1_spec dp P hm win.ef win.es win.f win.s w exp ng
          hef hf hs hge_s (by rw [hexpv]; split <;> omega) (by omega) 2 0#usize (by simp) (by simp)
        refine ⟨o, ho, ?_⟩
        cases o with
        | some prev =>
          obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hov
          exact ⟨h1, h2, h3, by omega, by omega, by rwa [← hexpv], by simpa [hwv'] using h6, h7⟩
        | none =>
          intro e he hbe _
          simpa [hwv'] using hov e (by simp) he (by rw [hexpv]; exact hbe)

/-- Sum of `a[j].val` for `j < n`. -/
def sumPrefix (a : Array U8 256#usize) (n : Nat) : Nat :=
  (List.range n).foldl (fun acc j => acc + (a.val.getD j 0#u8).val) 0

theorem sumPrefix_zero (a : Array U8 256#usize) : sumPrefix a 0 = 0 := rfl

theorem sumPrefix_succ (a : Array U8 256#usize) (n : Nat) :
    sumPrefix a (n + 1) = sumPrefix a n + (a.val.getD n 0#u8).val := by
  unfold sumPrefix; rw [List.range_succ, List.foldl_append]; rfl

theorem sumPrefix_eq_of_eq (a b : Array U8 256#usize) (n : Nat)
    (h : ∀ j < n, a.val.getD j 0#u8 = b.val.getD j 0#u8) :
    sumPrefix a n = sumPrefix b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumPrefix_succ, sumPrefix_succ, ih (fun j hj => h j (by omega)), h n (by omega)]

theorem sumPrefix_update_lt (a a' : Array U8 256#usize) (k : Usize) (v : U8) (n : Nat)
    (hk : k.val < n) (hn : n ≤ 256)
    (ha' : a'.val = a.val.set k.val v) :
    sumPrefix a' n + (a.val.getD k.val 0#u8).val = sumPrefix a n + v.val := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sumPrefix_succ, sumPrefix_succ]
    by_cases hkn : k.val = n
    · have hget' : a'.val.getD n 0#u8 = v := by
        rw [List.getD_eq_getElem _ _ (by rw [a'.property]; simp; omega)]
        simp [ha', hkn]
      have hpre : sumPrefix a' n = sumPrefix a n := by
        apply sumPrefix_eq_of_eq; intro j hj
        rw [List.getD_eq_getElem _ _ (by rw [a'.property]; simp; omega),
            List.getD_eq_getElem _ _ (by rw [a.property]; simp; omega)]
        simp only [ha']; exact List.getElem_set_ne (by omega) _
      rw [hpre, hget', hkn]; omega
    · have hget' : a'.val.getD n 0#u8 = a.val.getD n 0#u8 := by
        rw [List.getD_eq_getElem _ _ (by rw [a'.property]; simp; omega),
            List.getD_eq_getElem _ _ (by rw [a.property]; simp; omega)]
        simp only [ha']; exact List.getElem_set_ne (by omega) _
      have := ih (by omega) (by omega)
      rw [hget']; omega

/-- Postcondition of `try_pack_with_skip_loop` on indices `< n`. -/
structure BacktrackOk (options : Slice dhcp.OptionEntry) (skip : Nat)
    (cur : dhcp.DpWin) (af as_ : Array U8 256#usize) (n : Nat) : Prop where
  items : ∀ j (_hj : j < n) (hjo : j < options.val.length),
    let oe := options.val[j]'hjo
    let fj := (af.val.getD j 0#u8).val
    let sj := (as_.val.getD j 0#u8).val
    if j = skip ∨ oe.code = 52#u8 then fj = 0 ∧ sj = 0
    else
      (fj = 0 ∧ sj = 0) ∨
      (fj = chunkRem oe.len.val + 2 ∧ sj = 0) ∨
      (fj = 0 ∧ sj = chunkRem oe.len.val + 2)
  sum_f : sumPrefix af n = cur.f.val
  sum_s : sumPrefix as_ n = cur.s.val
  ef_wit : cur.ef.val = 1 →
    ∃ (j : Nat) (_hj : j < n) (hjo : j < options.val.length),
      (options.val[j]'hjo).code ≠ 52#u8 ∧ j ≠ skip ∧
      (options.val[j]'hjo).len.val > 255 ∧ 2 ≤ (af.val.getD j 0#u8).val
  es_wit : cur.es.val = 1 →
    ∃ (j : Nat) (_hj : j < n) (hjo : j < options.val.length),
      (options.val[j]'hjo).code ≠ 52#u8 ∧ j ≠ skip ∧
      (options.val[j]'hjo).len.val > 255 ∧ 2 ≤ (as_.val.getD j 0#u8).val

theorem try_pack_with_skip_loop_spec (options : Slice dhcp.OptionEntry)
    (skip f_cap s_cap : Usize)
    (hn : options.val.length ≤ 256)
    (hf_cap : f_cap.val ≤ 127) (hs_cap : s_cap.val ≤ 63) :
    ∀ k (i : Usize) (af as_ : Array U8 256#usize) (dp next : Array U8 32768#usize) (cur : dhcp.DpWin),
      i.val = k → k ≤ options.val.length →
      (∀ j < k, af.val.getD j 0#u8 = 0#u8 ∧ as_.val.getD j 0#u8 = 0#u8) →
      DpReach options skip.val f_cap.val s_cap.val k cur.ef.val cur.es.val cur.f.val cur.s.val →
      cur.g.val = cur.f.val + cur.s.val →
      ∃ af' as_',
        dhcp.try_pack_with_skip_loop options skip f_cap s_cap af as_ dp next cur i = ok (af', as_') ∧
        (∀ j, k ≤ j → j < 256 → af'.val.getD j 0#u8 = af.val.getD j 0#u8 ∧ as_'.val.getD j 0#u8 = as_.val.getD j 0#u8) ∧
        BacktrackOk options skip.val cur af' as_' k := by
  intro k
  induction k with
  | zero =>
    intro i af as_ dp next cur hi _ _ hreach _
    unfold DpReach at hreach
    obtain ⟨hef, hes, hf, hs⟩ := hreach
    rw [dhcp.try_pack_with_skip_loop]
    have hnot : ¬ (i > 0#usize) := by change ¬ (i.val > 0); omega
    simp only [hnot, ↓reduceIte]
    refine ⟨af, as_, rfl, fun j _ _ => ⟨rfl, rfl⟩,
      ⟨fun j hj => by omega, by rw [sumPrefix_zero, hf], by rw [sumPrefix_zero, hs],
       fun h => by omega, fun h => by omega⟩⟩
  | succ k ih =>
    intro i af as_ dp next cur hi hkle hzero hreach hcurg
    have hpos : i > 0#usize := by change 0 < i.val; omega
    have hko : k < options.val.length := by omega
    have hbnd := dpReach_bounds options skip.val f_cap.val s_cap.val (k + 1) _ _ _ _ hreach
    rw [dhcp.try_pack_with_skip_loop]
    simp only [hpos, ↓reduceIte]
    obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (Usize.sub_spec (x := i) (y := 1#usize) (by scalar_tac))
    have hi1v' : i1.val = k := by have := hi1v.1; simp only [UScalar.ofNatCore_val_eq] at this; omega
    rw [hi1, bind_ok, slice_idx options i1 (by omega), bind_ok]
    set oe := options.val[i1.val]'(by omega)
    have hoe_eq : oe = options.val[k]'hko := by simp only [oe, hi1v']
    have hzero_k : ∀ j < k, af.val.getD j 0#u8 = 0#u8 ∧ as_.val.getD j 0#u8 = 0#u8 :=
      fun j hj => hzero j (by omega)
    have hzero_at_k := hzero k (by omega)
    by_cases hskip_c : (i1 = skip) || (oe.code = 52#u8)
    · simp only [hskip_c, ↓reduceIte]
      have hsk' : k = skip.val ∨ (options.val[k]'hko).code = 52#u8 := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, usize_eq_iff] at hskip_c
        simpa [hi1v', hoe_eq] using hskip_c
      have hreach_k : DpReach options skip.val f_cap.val s_cap.val k cur.ef.val cur.es.val cur.f.val cur.s.val := by
        rcases hreach with h0 | ⟨_, hns, hn52, -⟩
        · exact h0
        · rcases hsk' with h1 | h2
          · exact absurd h1 hns
          · exact absurd h2 hn52
      obtain ⟨af', as_', hrec, hpres, hbt⟩ := ih i1 af as_ dp next cur hi1v' (by omega) hzero_k hreach_k hcurg
      have hpk := hpres k (by omega) (by omega)
      refine ⟨af', as_', hrec, fun j hj1 hj2 => hpres j (by omega) hj2, ?_⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro j hj hjo
        by_cases hjk : j = k
        · subst hjk
          dsimp only
          rw [hpk.1, hpk.2, hzero_at_k.1, hzero_at_k.2]
          simp [hsk']
        · exact hbt.items j (by omega) hjo
      · rw [sumPrefix_succ, hbt.sum_f, hpk.1, hzero_at_k.1]; simp
      · rw [sumPrefix_succ, hbt.sum_s, hpk.2, hzero_at_k.2]; simp
      · intro h; obtain ⟨j, hj, hjo, hc, hs, hl, ha⟩ := hbt.ef_wit h; exact ⟨j, by omega, hjo, hc, hs, hl, ha⟩
      · intro h; obtain ⟨j, hj, hjo, hc, hs, hl, ha⟩ := hbt.es_wit h; exact ⟨j, by omega, hjo, hc, hs, hl, ha⟩
    · simp only [hskip_c, Bool.false_eq_true, ↓reduceIte]
      have hact' : k ≠ skip.val ∧ (options.val[k]'hko).code ≠ 52#u8 := by
        constructor
        · intro he; apply hskip_c; simp [usize_eq_iff, hi1v', he]
        · intro he; apply hskip_c; simp [hoe_eq, he]
      obtain ⟨dp1, next1, hdp1, hm1⟩ := dp_prefix_spec options skip i1 f_cap s_cap dp next (by omega) hf_cap hs_cap
      rw [hdp1, bind_ok₂]
      obtain ⟨i2, hi2, hi2v⟩ := dp_idx_spec cur.ef cur.es cur.f cur.s hbnd.1 hbnd.2.1 (by omega) (by omega)
      have hi2_lt : i2.val < 32768 := by rw [hi2v]; exact dpIdx_lt _ _ _ _ hbnd.1 hbnd.2.1 (by omega) (by omega)
      rw [hi2, bind_ok, array_idx dp1 i2 (by simp; omega), bind_ok]
      set stay := dp1.val[i2.val]'(by rw [dp1.property]; simp; omega)
      have hstay_idx : stay = dp1.val[dpIdx cur.ef.val cur.es.val cur.f.val cur.s.val]'(by
          rw [dp1.property]; simp; exact dpIdx_lt _ _ _ _ hbnd.1 hbnd.2.1 (by omega) (by omega)) := by
        simp only [stay, hi2v]
      by_cases hstay : (stay != 255#u8) && (stay >= cur.g)
      · simp only [hstay, ↓reduceIte]
        have hne : stay ≠ 255#u8 := by simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hstay; exact hstay.1
        have hreach_k : DpReach options skip.val f_cap.val s_cap.val k cur.ef.val cur.es.val cur.f.val cur.s.val := by
          simpa [hi1v'] using (dpMatches_of_ne_255 hm1 hbnd.1 hbnd.2.1 (by omega) (by omega) (hstay_idx ▸ hne)).1
        obtain ⟨af', as_', hrec, hpres, hbt⟩ := ih i1 af as_ dp1 next1 cur hi1v' (by omega) hzero_k hreach_k hcurg
        have hpk := hpres k (by omega) (by omega)
        refine ⟨af', as_', hrec, fun j hj1 hj2 => hpres j (by omega) hj2, ?_⟩
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro j hj hjo
          by_cases hjk : j = k
          · rcases hjk with rfl
            have hnot_sk : ¬ (j = skip.val ∨ (options.val[j]'hjo).code = 52#u8) := by
              rintro (h1 | h2); exact hact'.1 h1; exact hact'.2 h2
            dsimp only
            rw [hpk.1, hpk.2, hzero_at_k.1, hzero_at_k.2]
            simp [hnot_sk]
          · exact hbt.items j (by omega) hjo
        · rw [sumPrefix_succ, hbt.sum_f, hpk.1, hzero_at_k.1]; simp
        · rw [sumPrefix_succ, hbt.sum_s, hpk.2, hzero_at_k.2]; simp
        · intro h; obtain ⟨j, hj, hjo, hc, hs, hl, ha⟩ := hbt.ef_wit h; exact ⟨j, by omega, hjo, hc, hs, hl, ha⟩
        · intro h; obtain ⟨j, hj, hjo, hc, hs, hl, ha⟩ := hbt.es_wit h; exact ⟨j, by omega, hjo, hc, hs, hl, ha⟩
      · simp only [hstay, Bool.false_eq_true, ↓reduceIte]
        have hnot_stay : ¬ DpReach options skip.val f_cap.val s_cap.val k cur.ef.val cur.es.val cur.f.val cur.s.val := by
          intro hr
          apply hstay
          have hr' : DpReach options skip.val f_cap.val s_cap.val i1.val cur.ef.val cur.es.val cur.f.val cur.s.val := by
            rwa [hi1v']
          have hsv := (hm1 cur.ef.val cur.es.val cur.f.val cur.s.val hbnd.1 hbnd.2.1 (by omega) (by omega)).1 hr'
          have hsv' : stay.val = cur.f.val + cur.s.val := by rw [hstay_idx]; exact hsv
          have hne : stay ≠ 255#u8 := by
            intro h
            have hv255 : stay.val = 255 := by simp [h]
            omega
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
          exact ⟨hne, by change cur.g.val ≤ stay.val; omega⟩
        obtain ⟨i3, hi3, hi3v⟩ := chunk_rem_spec oe.len
        have hi3_le : i3.val ≤ 255 := by rw [hi3v]; exact chunkRem_le _
        obtain ⟨w, hw, hwv⟩ := Library.ok_of_spec (Usize.add_spec (x := i3) (y := 2#usize) (by scalar_tac))
        have hwv' : w.val = chunkRem oe.len.val + 2 := by simpa [hi3v] using hwv
        rw [hi3, bind_ok, hw, bind_ok]
        obtain ⟨of1, hof1, hof1_spec⟩ := find_prev_spec dp1 _ hm1 cur oe.len true
          hbnd.1 hbnd.2.1 (by omega) (by omega) hcurg
        rw [hof1, bind_ok]
        cases of1 with
        | some prev =>
          simp only [↓reduceIte] at hof1_spec
          obtain ⟨hpef, hpes, hpf, hps, hwf, hbor, hpr, hpg⟩ := hof1_spec
          have hw_u8 : w.val < 256 := by omega
          have hw8v : (UScalar.cast .U8 w).val = w.val := cast_u8_of_usize_val w hw_u8
          obtain ⟨af1, haf1, haf1v⟩ := array_update_ok af i1 (UScalar.cast .U8 w) (by simp; omega)
          simp only [lift, bind_ok, haf1]
          have hzero1 : ∀ j < k, af1.val.getD j 0#u8 = 0#u8 ∧ as_.val.getD j 0#u8 = 0#u8 := by
            intro j hj
            refine ⟨?_, (hzero_k j hj).2⟩
            rw [List.getD_eq_getElem _ _ (by rw [af1.property]; simp; omega)]
            simp only [haf1v]
            rw [List.getElem_set_ne (by omega) _, ← List.getD_eq_getElem _ _ (by rw [af.property]; simp; omega)]
            exact (hzero_k j hj).1
          have hpr' : DpReach options skip.val f_cap.val s_cap.val k prev.ef.val prev.es.val prev.f.val prev.s.val := by
            rw [hpes, hpf, hps]; simpa [hi1v'] using hpr
          obtain ⟨af', as_', hrec, hpres, hbt⟩ := ih i1 af1 as_ dp1 next1 prev hi1v' (by omega) hzero1 hpr' hpg
          have hpk := hpres k (by omega) (by omega)
          have haf1_k : af1.val.getD k 0#u8 = UScalar.cast .U8 w := by
            rw [List.getD_eq_getElem _ _ (by rw [af1.property]; simp; omega)]
            simp [haf1v, hi1v']
          refine ⟨af', as_', hrec, ?_, ?_⟩
          · intro j hj1 hj2
            have hpj := hpres j (by omega) hj2
            refine ⟨?_, hpj.2⟩
            rw [hpj.1, List.getD_eq_getElem _ _ (by rw [af1.property]; simp; omega),
                List.getD_eq_getElem _ _ (by rw [af.property]; simp; omega)]
            simp only [haf1v]; exact List.getElem_set_ne (by omega) _
          · refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · intro j hj hjo
              by_cases hjk : j = k
              · rcases hjk with rfl
                have hnot_sk : ¬ (j = skip.val ∨ (options.val[j]'hjo).code = 52#u8) := by
                  rintro (h1 | h2); exact hact'.1 h1; exact hact'.2 h2
                dsimp only
                rw [hpk.1, hpk.2, haf1_k, hzero_at_k.2]
                simp only [hnot_sk, ↓reduceIte, hw8v, hwv', hoe_eq]
                exact Or.inr (Or.inl ⟨trivial, by simp⟩)
              · exact hbt.items j (by omega) hjo
            · rw [sumPrefix_succ, hbt.sum_f, hpk.1, haf1_k, hw8v, hpf, hwv']; omega
            · rw [sumPrefix_succ, hbt.sum_s, hpk.2, hzero_at_k.2, hps]; simp
            · intro hef1
              by_cases hpef1 : prev.ef.val = 1
              · obtain ⟨j, hj, hjo, hc, hs, hl, ha⟩ := hbt.ef_wit hpef1
                exact ⟨j, by omega, hjo, hc, hs, hl, ha⟩
              · have hgt255 : oe.len.val > 255 := by
                  by_contra hle
                  simp [bitOr1, hle, hpef1, hef1] at hbor
                refine ⟨k, by omega, hko, hact'.2, hact'.1, by rwa [← hoe_eq], ?_⟩
                rw [hpk.1, haf1_k, hw8v, hwv']; omega
            · intro hes1
              obtain ⟨j, hj, hjo, hc, hs, hl, ha⟩ := hbt.es_wit (by rwa [hpes])
              exact ⟨j, by omega, hjo, hc, hs, hl, ha⟩
        | none =>
          simp only [↓reduceIte] at hof1_spec
          obtain ⟨os1, hos1, hos1_spec⟩ := find_prev_spec dp1 _ hm1 cur oe.len false
            hbnd.1 hbnd.2.1 (by omega) (by omega) hcurg
          dsimp only
          rw [hos1, bind_ok]
          cases os1 with
          | some prev =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hos1_spec
            obtain ⟨hpef, hpes, hpf, hps, hws, hbor, hpr, hpg⟩ := hos1_spec
            have hw_u8 : w.val < 256 := by omega
            have hw8v : (UScalar.cast .U8 w).val = w.val := cast_u8_of_usize_val w hw_u8
            obtain ⟨as1, has1, has1v⟩ := array_update_ok as_ i1 (UScalar.cast .U8 w) (by simp; omega)
            simp only [lift, bind_ok, has1]
            have hzero1 : ∀ j < k, af.val.getD j 0#u8 = 0#u8 ∧ as1.val.getD j 0#u8 = 0#u8 := by
              intro j hj
              refine ⟨(hzero_k j hj).1, ?_⟩
              rw [List.getD_eq_getElem _ _ (by rw [as1.property]; simp; omega)]
              simp only [has1v]
              rw [List.getElem_set_ne (by omega) _, ← List.getD_eq_getElem _ _ (by rw [as_.property]; simp; omega)]
              exact (hzero_k j hj).2
            have hpr' : DpReach options skip.val f_cap.val s_cap.val k prev.ef.val prev.es.val prev.f.val prev.s.val := by
              rw [hpef, hpf, hps]; simpa [hi1v'] using hpr
            obtain ⟨af', as_', hrec, hpres, hbt⟩ := ih i1 af as1 dp1 next1 prev hi1v' (by omega) hzero1 hpr' hpg
            have hpk := hpres k (by omega) (by omega)
            have has1_k : as1.val.getD k 0#u8 = UScalar.cast .U8 w := by
              rw [List.getD_eq_getElem _ _ (by rw [as1.property]; simp; omega)]
              simp [has1v, hi1v']
            refine ⟨af', as_', hrec, ?_, ?_⟩
            · intro j hj1 hj2
              have hpj := hpres j (by omega) hj2
              refine ⟨hpj.1, ?_⟩
              rw [hpj.2, List.getD_eq_getElem _ _ (by rw [as1.property]; simp; omega),
                  List.getD_eq_getElem _ _ (by rw [as_.property]; simp; omega)]
              simp only [has1v]; exact List.getElem_set_ne (by omega) _
            · refine ⟨?_, ?_, ?_, ?_, ?_⟩
              · intro j hj hjo
                by_cases hjk : j = k
                · rcases hjk with rfl
                  have hnot_sk : ¬ (j = skip.val ∨ (options.val[j]'hjo).code = 52#u8) := by
                    rintro (h1 | h2); exact hact'.1 h1; exact hact'.2 h2
                  dsimp only
                  rw [hpk.1, hpk.2, has1_k, hzero_at_k.1]
                  simp only [hnot_sk, ↓reduceIte, hw8v, hwv', hoe_eq]
                  exact Or.inr (Or.inr ⟨by simp, trivial⟩)
                · exact hbt.items j (by omega) hjo
              · rw [sumPrefix_succ, hbt.sum_f, hpk.1, hzero_at_k.1, hpf]; simp
              · rw [sumPrefix_succ, hbt.sum_s, hpk.2, has1_k, hw8v, hps, hwv']; omega
              · intro hef1
                obtain ⟨j, hj, hjo, hc, hs, hl, ha⟩ := hbt.ef_wit (by rwa [hpef])
                exact ⟨j, by omega, hjo, hc, hs, hl, ha⟩
              · intro hes1
                by_cases hpes1 : prev.es.val = 1
                · obtain ⟨j, hj, hjo, hc, hs, hl, ha⟩ := hbt.es_wit hpes1
                  exact ⟨j, by omega, hjo, hc, hs, hl, ha⟩
                · have hgt255 : oe.len.val > 255 := by
                    by_contra hle
                    simp [bitOr1, hle, hpes1, hes1] at hbor
                  refine ⟨k, by omega, hko, hact'.2, hact'.1, by rwa [← hoe_eq], ?_⟩
                  rw [hpk.2, has1_k, hw8v, hwv']; omega
          | none =>
            exfalso
            simp only [Bool.false_eq_true, ↓reduceIte] at hos1_spec
            rcases hreach with h0 | ⟨_, -, -, htr⟩
            · exact hnot_stay h0
            · rcases htr with ⟨ef0, hef0, hbor, hwf, -, -, hp⟩ | ⟨es0, hes0, hbor, hws, -, -, hp⟩
              · exact hof1_spec ef0 hef0 (by simpa [hoe_eq] using hbor) (by simpa [hoe_eq] using hwf)
                  (by simpa [hi1v', hoe_eq] using hp)
              · exact hos1_spec es0 hes0 (by simpa [hoe_eq] using hbor) (by simpa [hoe_eq] using hws)
                  (by simpa [hi1v', hoe_eq] using hp)

end DhcpEncode
