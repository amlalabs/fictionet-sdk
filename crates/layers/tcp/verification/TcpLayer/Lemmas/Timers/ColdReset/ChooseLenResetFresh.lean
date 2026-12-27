import TcpLayer.Lemmas.Timers.ColdReset.ChooseLenResetFacts

/-! # Below the clock's ceiling a reset `choose_len` offers is not deferred

`choose_len_reset_fresh`: when `choose_len` (`crates/layers/tcp/src/lib.rs`)
answers the owed head reset at a time `eff` below `FAR - 1`, the head is not
marked deferred (`DEFERRED_OWED` clear). With the mark set at `eff` the head
waits (`Prepared::Nothing`) unless the cold walk offers a row; a reset a
row's `offer_reset` queues comes only with the ring empty, and then no mark
is set (`deferred_owed_imp`), `maybe_clear_deferred` clears the marks or
keeps them, and the walk keeps them (`choose_len_loop0_reset_readback`). At
`FAR - 1` the deferred head is offered again, and `deferred` drops it as
`unsent` does (`no_hangs.rs`, `deferred_reset_at_far_clock_ends`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerStepClock (effNow effNow_val stepped stepped_clock)
open TcpLayerScoreboard (ok_inj bind_ok_inv)

set_option autoImplicit false

namespace TcpLayerTopTimersColdReset

variable {M Bf Rn Rw Ow : Type}

private theorem zero_owed : (0#u8 &&& DEFERRED_OWED) = 0#u8 := by
  rewrite [DEFERRED_OWED_eq]; decide

/-- **Below the clock's ceiling, a reset `choose_len` offers is not deferred.** -/
theorem choose_len_reset_fresh
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s s' : Tcp M Bf Rn Rw Ow) (now : U64) (len count : Usize)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (howed : (s.deferred_mask &&& DEFERRED_OWED) ≠ 0#u8 → 0 < s.owed_len.val)
    (below : (effNow s now).val < seq.FAR.val - 1)
    (hcl : Tcp.choose_len mem s now = ok (some len, s'))
    (hreset : s'.prepared = .Reset) :
    (s'.deferred_mask &&& DEFERRED_OWED) = 0#u8 := by
  simp only [TcpEffect.Tcp.choose_len_eq] at hcl
  rw [TcpLayerStepClock.clock_at_eq, bind_ok] at hcl
  by_cases hcond : ((s.owed_len > 0#usize) || (s.deferred_mask != 0#u8)) = true
  · simp only [hcond, ↓reduceIte] at hcl
    rw [TcpLayerStepClock.step_clock_clockAt, bind_ok] at hcl
    simp only [uncurry_apply_pair] at hcl
    have hst_rows : (stepped s now).rows = s.rows := by unfold stepped; split <;> rfl
    have hst_owed : (stepped s now).owed_len = s.owed_len := by unfold stepped; split <;> rfl
    have hst_dm : (stepped s now).deferred_mask = s.deferred_mask := by
      unfold stepped; split <;> rfl
    obtain ⟨s2, hs2, hcl⟩ := bind_ok_inv hcl
    -- `maybe_clear_deferred` keeps the ring and clears the marks or keeps them.
    have hs2f : s2.owed_len = s.owed_len ∧
        (s2.deferred_mask = s.deferred_mask ∨ s2.deferred_mask = 0#u8) := by
      by_cases hdm : ((stepped s now).deferred_mask != 0#u8) = true
      · simp only [hdm, ↓reduceIte, TcpEffect.Tcp.maybe_clear_deferred_eq] at hs2
        by_cases hne : ((stepped s now).deferred_at != effNow s now) = true
        · simp only [hne, ↓reduceIte] at hs2
          obtain ⟨t', ht', _, _⟩ :=
            TcpLayerTopTimersDeferred.clear_deferred_spec mem laws.rows (stepped s now)
              (fun _ => ⟨count, by rw [hst_rows]; exact hcnt⟩)
          rw [ht'] at hs2
          obtain rfl := ok_inj hs2
          exact ⟨hst_owed, Or.inr rfl⟩
        · have hne_f : ((stepped s now).deferred_at != effNow s now) = false :=
            Bool.eq_false_iff.mpr hne
          simp only [hne_f, Bool.false_eq_true, ↓reduceIte] at hs2
          obtain rfl := ok_inj hs2
          exact ⟨hst_owed, Or.inl hst_dm⟩
      · have hdm_f : ((stepped s now).deferred_mask != 0#u8) = false := Bool.eq_false_iff.mpr hdm
        simp only [hdm_f, Bool.false_eq_true, ↓reduceIte] at hs2
        obtain rfl := ok_inj hs2
        exact ⟨hst_owed, Or.inl hst_dm⟩
    by_cases how2 : s2.owed_len > 0#usize
    · simp only [how2, ↓reduceIte] at hcl
      simp only [lift, bind_ok] at hcl
      by_cases hdowed : ((s2.deferred_mask &&& DEFERRED_OWED) != 0#u8) = true
      · simp only [hdowed, ↓reduceIte] at hcl
        obtain ⟨⟨o3, s3⟩, _, hcl⟩ := bind_ok_inv hcl
        simp only [uncurry_apply_pair] at hcl
        cases o3 with
        | some _ =>
          obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hcl)
          cases hreset
        | none =>
          have farOne : seq.FAR - 1#u64 = ok 18446744073709551614#u64 := by
            rw [seq.FAR_eq]; rfl
          have farOneVal : (18446744073709551614#u64 : U64).val = seq.FAR.val - 1 := by
            rw [seq.FAR_val]; rfl
          simp only [farOne, bind_ok] at hcl
          have lt : effNow s now < 18446744073709551614#u64 := by
            change (effNow s now).val < (18446744073709551614#u64 : U64).val
            omega
          simp only [lt, ↓reduceIte] at hcl
          obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hcl)
          cases hreset
      · have hdowed_f : ((s2.deferred_mask &&& DEFERRED_OWED) != 0#u8) = false :=
          Bool.eq_false_iff.mpr hdowed
        simp only [hdowed_f, Bool.false_eq_true, ↓reduceIte] at hcl
        rw [(owedLaw laws).as_ref, bind_ok] at hcl
        obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl
        rw [TcpEffect.owed_wire_len_eq, bind_ok] at hcl
        obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hcl)
        by_contra hne
        exact hdowed (bne_iff_ne.mpr hne)
    · simp only [how2, ↓reduceIte] at hcl
      have hz : s.owed_len.val = 0 := by
        have : ¬ 0 < s2.owed_len.val := how2
        rw [hs2f.1] at this
        omega
      have hs0 : (s.deferred_mask &&& DEFERRED_OWED) = 0#u8 := by
        by_contra hne
        have := howed hne
        omega
      obtain ⟨cnt2, _, hcl⟩ := bind_ok_inv hcl
      split at hcl
      · rename_i hpos
        obtain ⟨at2, hat2, hcl⟩ := bind_ok_inv hcl
        have hslt := TcpEffect.Tcp.chooseLenStart_lt hpos hat2
        obtain ⟨_, _, hdm', _, _⟩ :=
          choose_len_loop0_reset_readback mem laws cnt2.val s2 s' now cnt2 at2 at2 len
            hslt hslt (Nat.le_of_eq (TcpEffect.Tcp.chooseLenRem_self hslt)) hcl hreset
        rw [hdm']
        rcases hs2f.2 with e | e
        · rw [e]; exact hs0
        · rw [e]; exact zero_owed
      · cases (Prod.mk.inj (ok_inj hcl)).1
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hcl
    have hdm0 : s.deferred_mask = 0#u8 := by
      by_contra hne
      have : ((s.owed_len > 0#usize) || (s.deferred_mask != 0#u8)) = true := by
        rw [bne_iff_ne.mpr hne, Bool.or_true]
      exact hcond this
    obtain ⟨cnt, _, hcl⟩ := bind_ok_inv hcl
    split at hcl
    · rename_i hpos
      obtain ⟨at_, hat_, hcl⟩ := bind_ok_inv hcl
      have hslt := TcpEffect.Tcp.chooseLenStart_lt hpos hat_
      rw [TcpLayerTopTimersProgress.choose_len_loop1_eq_loop0 mem s now cnt at_ at_ hslt hslt] at hcl
      obtain ⟨_, _, hdm', _, _⟩ :=
        choose_len_loop0_reset_readback mem laws cnt.val s s' now cnt at_ at_ len
          hslt hslt (Nat.le_of_eq (TcpEffect.Tcp.chooseLenRem_self hslt)) hcl hreset
      rw [hdm', hdm0]
      exact zero_owed
    · cases (Prod.mk.inj (ok_inj hcl)).1

#print axioms choose_len_reset_fresh

end TcpLayerTopTimersColdReset
