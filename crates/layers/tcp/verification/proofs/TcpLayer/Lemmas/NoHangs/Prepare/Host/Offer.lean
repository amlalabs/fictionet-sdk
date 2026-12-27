import TcpLayer.Lemmas.NoHangs.Prepare.Host.OfferTail
import TcpLayer.Lemmas.NoHangs.Prepare.Tick.Tick
import TcpLayer.Lemmas.Timers.Burst.Rows.TickIfNotDeferredBurstLe
import TcpLayer.Lemmas.Timers.Quiet.UnvisitedQuietWfStep
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff

/-! # One offer does not raise `nhSilent`

`offer_silent_le`: `Tcp.offer` at `now` on a row that is `RowPre`
(`QuietRowWf` at the host clock, `SeatReady`) does not raise `nhSilent now`.
A row due at the effective time is ticked first (`tick_weight`; a row marked
deferred is ticked only at its user timeout, which closes it), at the effective time `effAt now`, and is then
planned (`offerTail_silent_le`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersBurst TcpLayerTopTimersBurstRows
open TcpLayerScoreboard (ok_inj bind_ok_inv)

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- What an offer needs of the row it reads. -/
def RowPre {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    (lwE : PoolProofs.Lawful eR eM) (clk : U64) (row : conn.Conn Bf Rn) : Prop :=
  TcpLayerTopTimersQuiet.QuietRowWf lwE clk row ∧ SeatReady row

theorem RowPre.mono {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {c1 c2 : U64} {row : conn.Conn Bf Rn}
    (h : RowPre lwE c1 row) (hle : c1.val ≤ c2.val) : RowPre lwE c2 row :=
  ⟨TcpLayerTopTimersQuiet.quietRowWf_mono h.1 hle, h.2⟩

/-- A row weighs at most its weight with no deferral mark plus 1. -/
theorem rowSilent_le_weight {Bf Rn : Type} (e : Nat) (m : Bool) (row : conn.Conn Bf Rn) :
    rowSilent e m row ≤ 1 + rowWeight e row := by
  have hd : (if row.owes = true ∨ coldAt m row = false then 1 else 0) ≤ 1 := by split <;> omega
  have ht : tickingAt e (coldAt m row) row ≤ tickingAt e false row := by
    cases coldAt m row
    · exact le_refl _
    · exact tickingAt_marked_le e false row
  have hf : flightPart e (coldAt m row) row ≤ flightPart e false row := by
    rw [flightPart_eq, flightPart_eq]
    split
    · unfold fpBody cursorRto
      cases coldAt m row <;> simp
    · exact le_refl _
  unfold rowSilent rowWeight
  omega

/-- **An offer after a tick does not raise `nhSilent`.** -/
theorem offer_after_tick_silent_le
    (laws : TcpStorageLaws mem)
    (s0 s1 : Tcp M Bf Rn Rw Ow) (at_ n : Usize) (now : U64) (o : Option Usize)
    (row : conn.Conn Bf Rn)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s0.rows = ok n)
    (hat : at_.val < n.val)
    (hrow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s0.rows at_ = ok (some row))
    (hwf : RowPre (runsLaw laws) s0.clock row)
    (hwake : TcpLayerTier1.offerWakeActive row = true)
    (h : Tcp.offer_after_tick mem s0 at_ (TcpLayerStepClock.clockAt now)
      (TcpLayerStepClock.effNow s0 now) = ok (o, s1)) :
    nhSilent mem now s1 ≤ nhSilent mem now s0 ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows = ok n ∧
      (o = none → ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s0.rows j) := by
  let hRows := laws.rows
  let eff := TcpLayerStepClock.effNow s0 now
  obtain ⟨o0, back0, hrow0, hmut0⟩ := hRows.1 s0.rows at_
  rw [hrow] at hrow0; obtain rfl := ok_inj hrow0
  have h0 := h
  simp only [TcpEffect.Tcp.offer_after_tick_eq] at h0
  rw [hmut0, bind_ok] at h0; simp only [uncurry_apply_pair] at h0
  obtain ⟨⟨⟨reported, advised⟩, row1⟩, htk, -⟩ := bind_ok_inv h0
  rw [TcpLayerTopTimersProgress.offer_after_tick_tail mem s0 at_ _ eff _ row1 back0 reported advised
    hmut0 htk] at h
  have heffAt : effAt now s0 = eff.val := effAt_eq now s0
  /- The tick lowers the row. -/
  have tick : (∀ m, rowSilent (effAt now s0) m row1 ≤ rowSilent (effAt now s0) m row) ∧
      SeatReady row1 := by
    have hft : HasFourTuple row.state := by
      rcases TcpLayerTier1.offerWakeActive_iff.mp hwake with finite | ⟨state, _⟩
      · by_contra absent
        have far : row.timers.wake = seq.FAR := by
          cases hs : row.state <;> simp [HasFourTuple, hs] at absent
          · exact hwf.1.burst.closed_wake hs
          · exact hwf.1.burst.listen_wake hs
        exact (lt_irrefl seq.FAR) (far ▸ finite)
      · rcases state with timeWait | finWait2
        · rw [show row.state = .TimeWait from timeWait]; trivial
        · rw [show row.state = .FinWait2 from finWait2]; trivial
    by_cases hnd : (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0
    · have hto := (tick_if_not_deferred_ticked _ _ _ _ eff row row1 _ (Or.inl hnd) htk).1
      have hlive : row.incarnation.state ≠ .Closed := by
        intro hc; change row.state = .Closed at hc; rw [hc] at hft; exact hft
      obtain ⟨_, _, _, _, ordered, _, _, hcfg, hbnd, _, hmin, hka_le, hidle, _, _⟩ := hwf.1.burst.ft hft
      have hclk : s0.clock.val ≤ eff.val := by
        rw [TcpLayerStepClock.effNow_val]; exact Nat.le_max_right _ _
      obtain ⟨w, seat⟩ := tick_weight _ _ _ _ eff row row1 hlive (le_trans hka_le hclk) hidle hcfg hbnd
        hmin (hwf.1.burst.rto_cap hft) ordered hnd hto
      refine ⟨fun m => ?_, seat hwf.2⟩
      rw [rowSilent_of_clear _ m hnd, heffAt]
      have := rowSilent_le_weight eff.val m row1
      omega
    · by_cases runs : TcpEffect.TickRuns row eff
      · rcases tick_if_not_deferred_timed_out _ _ _ _ eff row row1 _ hnd runs
          (fun runs => unanswered_of_timeout hwf.1.burst.idle_exact.2 runs) htk with
          rfl | ⟨probe, clear, state, timers⟩
        · exact ⟨fun _ => le_refl _, hwf.2.of_same rfl rfl rfl (Or.inr rfl)⟩
        · refine ⟨fun m => ?_, SeatReady.of_state
            ⟨(by rw [state]; intro h; cases h), (by rw [state]; intro h; cases h)⟩⟩
          -- The reached idle timer is the row's, and the closed row weighs less.
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hidle, _, _⟩ := hwf.1.burst.ft hft
          have reached := runs.resolve_left hnd
          have counted : 1 ≤ tickingAt eff.val (coldAt m row) row := by
            refine le_trans ?_ (tickingAt_marked_le eff.val _ row)
            have idle := hidle.1
            unfold tickingAt reachedAt
            simp only [↓reduceIte]
            rw [ite_eq_left ⟨by omega, by omega⟩]
          have := resetBit_le row1
          rw [rowSilent_of_clear _ m clear, heffAt, rowWeight_closed eff.val state timers]
          unfold rowSilent
          omega
      · obtain ⟨_, rfl⟩ := tick_if_not_deferred_deferred _ _ _ _ eff row row1 _ runs htk
        exact ⟨fun _ => le_refl _, hwf.2⟩
  obtain ⟨hclk1, hown1, hdm1, hda1, _, hc1, hoth1, hat1⟩ :=
    TcpLayerTopTimersProgress.afterTick_facts mem hRows s0 at_ eff row row1 back0 reported advised hmut0
  set self1 := TcpLayerTopTimersProgress.afterTick s0 back0 row1 reported advised eff
  have heff1 : effAt now self1 = effAt now s0 := by
    apply effAt_of_clock <;> rw [hclk1]
    · rw [TcpLayerStepClock.effNow_val]; exact Nat.le_max_right _ _
    · rw [TcpLayerStepClock.effNow_val, TcpLayerStepClock.clockAt_val]
  have first : nhSilent mem now self1 ≤ nhSilent mem now s0 :=
    nhSilent_le_of_row hcnt (hc1.trans hcnt) hat hrow hat1 hoth1 heff1 hown1 hda1 hdm1 (tick.1 _)
  obtain ⟨o2, back2, hrow2, hmut2⟩ := hRows.1 self1.rows at_
  rw [hmut2, bind_ok] at h; simp only [uncurry_apply_pair] at h
  rw [hat1] at hrow2; obtain rfl := ok_inj hrow2
  obtain ⟨le, cnt, oth⟩ := offerTail_silent_le hRows self1 s1 at_ n now o row1 back2 (hc1.trans hcnt)
    hat hmut2 tick.2 h
  exact ⟨le.trans first, cnt, fun ho j hj => (oth ho j hj).trans (hoth1 j hj)⟩

/-- **One offer does not raise `nhSilent`.** -/
theorem offer_silent_le
    (laws : TcpStorageLaws mem)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ n : Usize) (now : U64) (o : Option Usize)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (hat : at_.val < n.val)
    (hwf : ∀ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row) →
      RowPre (runsLaw laws) s.clock row)
    (h : Tcp.offer mem s at_ (TcpLayerStepClock.clockAt now) = ok (o, s1)) :
    nhSilent mem now s1 ≤ nhSilent mem now s ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows = ok n ∧
      (o = none → ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) := by
  let hRows := laws.rows
  obtain ⟨o0, back0, hrow0, hmut0⟩ := hRows.1 s.rows at_
  cases o0 with
  | none =>
    have hbn : back0 none = s.rows := hRows.2.2.2 s.rows at_ back0 hmut0
    simp only [TcpEffect.Tcp.offer_eq] at h
    rw [hmut0, bind_ok] at h; simp only [uncurry_apply_pair] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
    have hs : ({ s with rows := back0 none } : Tcp M Bf Rn Rw Ow) = s := by rw [hbn]
    rw [hs]
    exact ⟨le_refl _, hcnt, fun _ _ _ => rfl⟩
  | some row =>
    have pre := hwf row hrow0
    by_cases hdue : TcpLayerTier1.offerWakeActive row = true ∧
        row.incarnation.timers.wake ≤ TcpLayerStepClock.effNow s now
    · rw [TcpLayerTopTimersProgress.offer_of_active_wake mem now hmut0 hdue.2 hdue.1] at h
      obtain ⟨hc0, hread0⟩ := hRows.2.1 s.rows at_ row back0 hmut0 row
      have same : ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back0 (some row)) j =
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := by
        intro j
        rw [hread0 j]
        split
        · rename_i hj; subst hj; exact hrow0.symm
        · rfl
      have mid : nhSilent mem now { s with rows := back0 (some row) } = nhSilent mem now s :=
        nhSilent_eq_of_rows hc0 same rfl rfl rfl rfl
      obtain ⟨le, cnt, oth⟩ := offer_after_tick_silent_le laws { s with rows := back0 (some row) } s1
        at_ n now o row (hc0.trans hcnt) hat ((same at_).trans hrow0) pre hdue.1 h
      exact ⟨le.trans (le_of_eq mid), cnt, fun ho j hj => (oth ho j hj).trans (same j)⟩
    · have notDue : TcpLayerTier1.offerWakeActive row = true →
          TcpLayerStepClock.effNow s now < row.incarnation.timers.wake := fun ha => by
        have hn : ¬ (row.incarnation.timers.wake.val ≤ (TcpLayerStepClock.effNow s now).val) :=
          fun hle => hdue ⟨ha, hle⟩
        show (TcpLayerStepClock.effNow s now).val < row.incarnation.timers.wake.val
        omega
      rw [TcpLayerTopTimersProgress.offer_of_not_due mem now hmut0 notDue] at h
      exact offerTail_silent_le hRows s s1 at_ n now o row back0 hcnt hat hmut0 pre.2 h

end TcpLayerNoHangs
