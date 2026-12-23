import DhcpEncode.ZeroCap

open Aeneas Aeneas.Std Result
open fictionet_proto_dhcp DhcpArea DhcpSpecFacts DhcpRead DhcpDecode DhcpOptionKind

namespace DhcpEncode


namespace DhcpEncodePackDPInternal
/-! ## Packer DP exactness and backtracking specification

Proves that `dhcp.dp_prefix`, `dhcp.find_win`, `dhcp.find_prev`, and
`dhcp.try_pack_with_skip_loop` compute exact DP reachability and reconstruct
valid per-option allocations for every reachable winning state. -/

theorem bind_ok₂ {α β γ : Type} (a : α) (b : β) (f : α → β → Result γ) :
    (do let (x, y) ← ok (a, b); f x y) = f a b := by
  rw [bind_ok]; rfl


end DhcpEncodePackDPInternal
open DhcpEncodePackDPInternal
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
  rw [relax_eq]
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


end DhcpEncode
