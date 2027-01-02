import TcpLayer.Lemmas.NoHangs.Prepare.Host.Walk
import TcpLayer.Lemmas.NoHangs.Prepare.Host.ClearDeferred
import TcpLayer.Effect.Tcp.ChooseLen
import TcpLayer.Effect.Tcp.MaybeClearDeferred

/-! # `choose_len` does not raise `nhSilent`

`choose_len_silent_le`: with replies owed or rows deferred, `choose_len`
steps the clock to `effAt now` (`nhSilent` reads that time already), clears
marks set at another time (`clear_deferred_silent_le`), and then takes a
reply that does not wait, walks the rows coldly when all wait
(`choose_rows_cold_loop_silent_le`, run at the effective time itself), or
walks them all (`choose_len_loop0_silent_le`); otherwise it walks the rows
at `now`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersBurst
open TcpLayerStepClock (stepped effNow)
open TcpLayerScoreboard (ok_inj bind_ok_inv)

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- A host at the effective time of `now`: `nhSilent` at `now` is
`nhSilent` at that time. -/
theorem nhSilent_at_eff {now : U64} {s : Tcp M Bf Rn Rw Ow}
    (h1 : (TcpLayerStepClock.clockAt now).val ≤ s.clock.val) (hfar : s.clock.val < seq.FAR.val) :
    nhSilent mem now s = nhSilent mem s.clock s := by
  have he : effAt now s = effAt s.clock s := by
    rw [effAt_eq, effAt_eq, TcpLayerStepClock.effNow_val,
      TcpLayerStepClock.effNow_val]
    rw [TcpLayerStepClock.clockAt_val] at h1
    unfold Machines.callTime at h1 ⊢
    have hmax : U64.max = 18446744073709551615 := U64.max_eq
    have hf : seq.FAR.val = 18446744073709551615 := seq.FAR_val
    omega
  unfold nhSilent; rw [he]

/-- **`choose_len` does not raise `nhSilent`.** -/
theorem choose_len_silent_le (laws : TcpStorageLaws mem)
    (s s1 : Tcp M Bf Rn Rw Ow) (now : U64) (n : Usize) (o : Option Usize)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (hfar : s.clock.val < seq.FAR.val)
    (hwf : ∀ i row, i.val < n.val →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row) →
      RowPre (runsLaw laws) s.clock row)
    (h : Tcp.choose_len mem s now = ok (o, s1)) :
    nhSilent mem now s1 ≤ nhSilent mem now s := by
  simp only [TcpEffect.Tcp.choose_len_eq] at h
  rw [TcpLayerStepClock.clock_at_eq, bind_ok] at h
  split at h
  · rw [TcpLayerStepClock.step_clock_clockAt, bind_ok] at h; simp only [uncurry_apply_pair] at h
    let eff := effNow s now
    let s_st := stepped s now
    have hclk_st : s_st.clock = eff := TcpLayerStepClock.stepped_clock s now
    have steppedRows : s_st.rows = s.rows := by unfold s_st stepped; split <;> rfl
    have steppedOwed : s_st.owed_len = s.owed_len := by unfold s_st stepped; split <;> rfl
    have steppedAt : s_st.deferred_at = s.deferred_at := by unfold s_st stepped; split <;> rfl
    have hclk_ge : s.clock.val ≤ eff.val := by
      rw [TcpLayerStepClock.effNow_val]; exact Nat.le_max_right _ _
    have heff_st : effAt now s_st = effAt now s := by
      apply effAt_of_clock <;> rw [hclk_st]
      · exact hclk_ge
      · rw [TcpLayerStepClock.effNow_val, TcpLayerStepClock.clockAt_val]
    have hb_st : nhSilent mem now s_st = nhSilent mem now s :=
      nhSilent_eq_of_rows (by rw [steppedRows]) (fun j => by rw [steppedRows]) heff_st steppedOwed
        steppedAt (by unfold s_st stepped; split <;> rfl)
    have hfar_st : s_st.clock.val < seq.FAR.val := by
      rw [hclk_st]; exact TcpLayerStepClock.effNow_lt_far s now hfar
    have hwf_st : ∀ i row, i.val < n.val →
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s_st.rows i = ok (some row) →
        RowPre (runsLaw laws) s_st.clock row := by
      intro i row hi hr
      rw [steppedRows] at hr
      exact (hwf i row hi hr).mono (by rw [hclk_st]; exact hclk_ge)
    have heffAt : effAt now s = eff.val := effAt_eq now s
    obtain ⟨s2, hs2, h⟩ := bind_ok_inv h
    have hs2_props : nhSilent mem now s2 ≤ nhSilent mem now s ∧
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s2.rows = ok n ∧
        s2.clock = eff ∧
        (∀ i row, i.val < n.val →
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows i = ok (some row) →
          RowPre (runsLaw laws) s2.clock row) := by
      have base : nhSilent mem now s_st ≤ nhSilent mem now s ∧
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s_st.rows = ok n ∧
          s_st.clock = eff ∧
          (∀ i row, i.val < n.val →
            mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s_st.rows i = ok (some row) →
            RowPre (runsLaw laws) s_st.clock row) :=
        ⟨le_of_eq hb_st, by rw [steppedRows]; exact hcnt, hclk_st, hwf_st⟩
      split at hs2
      · simp only [TcpEffect.Tcp.maybe_clear_deferred_eq] at hs2
        split at hs2
        · rename_i _ hne_at
          have hne_v : s_st.deferred_at.val ≠ effAt now s_st := by
            rw [heff_st, heffAt]
            intro hv
            have : (stepped s now).deferred_at = effNow s now := UScalar.eq_of_val_eq hv
            simp [this] at hne_at
          obtain ⟨le, cnt, clk, _, pre⟩ := clear_deferred_silent_le laws s_st now n base.2.1 hfar_st
            hne_v hwf_st hs2
          exact ⟨le.trans base.1, cnt, clk.trans hclk_st, pre⟩
        · obtain rfl := ok_inj hs2; exact base
      · obtain rfl := ok_inj hs2; exact base
    obtain ⟨hb2, hcnt2, hclk2, hwf2⟩ := hs2_props
    have hfar2 : s2.clock.val < seq.FAR.val := by
      rw [hclk2]; exact TcpLayerStepClock.effNow_lt_far s now hfar
    have heff2 : eff.val < seq.FAR.val := by rw [← hclk2]; exact hfar2
    split at h
    · refine (TcpEffect.Tcp.chooseOwing_run h).keeps (P := fun t => nhSilent mem now t ≤ nhSilent mem now s)
        (fun _ _ _ passed le => (nhSilent_le_of_ahead passed.ahead).trans le)
        (fun t reply row s3 le rows clock hc3 => ?_) hb2
      have hcnt3 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t.rows = ok n := rows ▸ hcnt2
      have hclkt : t.clock = eff := clock.trans hclk2
      have hfart : t.clock.val < seq.FAR.val := by rw [hclkt]; exact heff2
      obtain ⟨at_, hat_lt, hc3⟩ := TcpLayerColdWalk.of_run hcnt3 hc3
      rw [← TcpLayerStepClock.clockAt_effNow now hfar] at hc3
      obtain ⟨hb3, f3⟩ := choose_rows_cold_loop_silent_le laws n.val t s3 eff reply n at_ 0#usize row
        (by omega) hcnt3 hat_lt hfart
        (fun j r hj _ hr => by rw [clock]; exact hwf2 j r hj (rows ▸ hr)) hc3
      /- The cold walk runs at the effective time itself. -/
      have hclk3 : s3.clock = eff := by
        have a := f3.clock_ge; have b := f3.clock_le
        rw [hclkt] at a b; rw [TcpLayerStepClock.clockAt_effNow now hfar] at b
        exact UScalar.eq_of_val_eq (Nat.le_antisymm (b.trans (max_self _).le) a)
      have hnow_le : (TcpLayerStepClock.clockAt now).val ≤ eff.val := by
        rw [TcpLayerStepClock.effNow_val, TcpLayerStepClock.clockAt_val]; exact Nat.le_max_left _ _
      rw [nhSilent_at_eff (by rw [hclk3]; exact hnow_le) (by rw [hclk3]; exact heff2), hclk3]
      refine hb3.trans (le_trans ?_ le)
      rw [nhSilent_at_eff (now := now) (by rw [hclkt]; exact hnow_le) hfart, hclkt]
    · obtain ⟨count, hcount, h⟩ := bind_ok_inv h
      rw [hcnt2] at hcount; obtain rfl := ok_inj hcount
      split at h
      · rename_i hpos
        obtain ⟨at_, hat_, h⟩ := bind_ok_inv h
        have hslt := TcpEffect.Tcp.chooseLenStart_lt hpos hat_
        exact (choose_len_loop0_silent_le laws n.val s2 s1 now n at_ at_ o hslt hslt
          (Nat.le_of_eq (TcpEffect.Tcp.chooseLenRem_self hslt)) hcnt2
          (fun j row hj _ hr => hwf2 j row hj hr) h).trans hb2
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
        exact hb2
  · obtain ⟨count, hcount, h⟩ := bind_ok_inv h
    rw [hcnt] at hcount; obtain rfl := ok_inj hcount
    split at h
    · rename_i hpos
      obtain ⟨at_, hat_, h⟩ := bind_ok_inv h
      have hslt := TcpEffect.Tcp.chooseLenStart_lt hpos hat_
      rw [TcpLayerTopTimersProgress.choose_len_loop1_eq_loop0 mem s now n at_ at_ hslt hslt] at h
      exact choose_len_loop0_silent_le laws n.val s s1 now n at_ at_ o hslt hslt
        (Nat.le_of_eq (TcpEffect.Tcp.chooseLenRem_self hslt)) hcnt
        (fun j row hj _ hr => hwf j row hj hr) h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
      exact le_refl _

end TcpLayerNoHangs
