import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Timers.Deferred.UnblockedStep
import TcpLayer.Lemmas.Timers.Deferred.WalkRowColdMaskSound
import TcpLayer.Lemmas.Timers.Progress.OfferFreshRecords
import TcpLayer.Lemmas.Timers.Progress.OfferReplanFacts
import TcpLayer.Lemmas.Timers.Progress.ProgressClause3
import TcpLayer.Lemmas.Timers.Quiet.OfferNoneOwed
import TcpLayer.Lemmas.Timers.Quiet.OfferNonePreservesDeferred
import TcpLayer.Lemmas.Timers.Quiet.QuietRowWfOfRel
import TcpLayer.Lemmas.Timers.Quiet.TickQuietTimers
import TcpLayer.Lemmas.Timers.Quiet.UnvisitedQuietWfStep
import TcpLayer.Lemmas.Timers.Wake
import TcpLayer.Lemmas.Timers.Wake.Step.RecoverableOfRelDueAtSync

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRecoverable TcpLayerTopTimersWake TcpLayerTopTimersChosen
open TcpLayerStepClock
  TcpLayerTopTimersWakeStep TcpLayerTopTimersProgress TcpLayerTopTimersBurstRows
  TcpLayerTopTimersBurstHost TcpLayerTopTimersReset TcpLayerTopTimersDeferred
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec min64_val max64_val sub0_val)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersQuiet

section QuietHost

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

private theorem tick_if_not_deferred_ticked {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (row row' : conn.Conn B E) (res : Bool × Bool × Bool)
    (hnodef : (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (h : tick_if_not_deferred iR iM eR eM row now = ok (res, row')) :
    output.Conn.tick iR iM eR eM row now = ok row' := by
  have hzero : row.incarnation.cold_mask &&& conn.COLD_DEFERRED = 0#u8 :=
    UScalar.eq_of_val_eq hnodef
  unfold tick_if_not_deferred at h
  simp only [lift, bind_ok, hzero, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨⟨state, _⟩, selected, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have same : state = row.incarnation.state := by
    cases hs : row.incarnation.state <;> simp only [hs] at selected <;>
      exact (Prod.mk.inj (ok_inj selected)).1.symm
  have before : ({ row with incarnation.state := state } : conn.Conn B E) = row := by
    rw [same]
  rw [before] at h
  obtain ⟨after, ticked, h⟩ := bind_ok_inv h
  obtain ⟨⟨state', _⟩, selected', h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have same' : state' = after.incarnation.state := by
    cases hs : after.incarnation.state <;> simp only [hs] at selected' <;>
      exact (Prod.mk.inj (ok_inj selected')).1.symm
  have afterEq : ({ after with incarnation.state := state' } : conn.Conn B E) = after := by
    rw [same']
  rw [afterEq] at h
  rw [← (Prod.mk.inj (ok_inj h)).2]
  exact ticked

/-- `Tcp.offer_after_tick` returning `none` on a non-deferred well-formed row (nothing owed
on the host, room for it) leaves a row at `at_` that owes nothing and is quiet past `eff`,
whether or not `settle_listen` closed it. -/
private theorem offer_after_tick_none_quiet
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (lwE : PoolProofs.Lawful mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst)
    (s0 s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now eff : U64) (row : conn.Conn Bf Rn)
    (howed : s0.owed_len = 0#usize)
    (hcap : ∀ sl, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s0.owed = ok sl → 0 < sl.length)
    (hrow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s0.rows at_ = ok (some row))
    (hnotdef : (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (hwf : QuietRowWf lwE s0.clock row)
    (heff : s0.clock.val ≤ eff.val)
    (hnow : callTime now ≤ eff.val)
    (h : Tcp.offer_after_tick mem s0 at_ (TcpLayerStepClock.clockAt now) eff = ok (none, s1)) :
    ∃ row', mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows at_ = ok (some row') ∧
      row'.owes = false ∧
      (eff.val < seq.FAR.val → eff.val < row'.incarnation.timers.wake.val) ∧
      (row'.incarnation.timers.ack ≠ seq.FAR → eff.val < row'.incarnation.timers.ack.val) := by
  unfold Tcp.offer_after_tick at h
  obtain ⟨o0, back0, hrow0, hmut0⟩ := hRows.1 s0.rows at_
  rw [hmut0, bind_ok] at h; simp only [uncurry_apply_pair] at h
  rw [hrow] at hrow0; obtain rfl := ok_inj hrow0
  obtain ⟨⟨⟨reported, advised, relisten⟩, row1⟩, htk, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨⟨t, b⟩, ht, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have htb : t = back0 (some row1) := by
    split at ht <;> exact (Prod.mk.inj (ok_inj ht)).1.symm
  subst htb
  obtain ⟨b1, _, h⟩ := bind_ok_inv h
  obtain ⟨self1, hself1, h⟩ := bind_ok_inv h
  have hto := tick_if_not_deferred_ticked _ _ _ _ eff row row1 _ hnotdef htk
  have hq1 : TickedQuiet mem eff row1 :=
    tick_quiet_timers _ _ _ _ lwE s0.clock eff row row1 hwf heff hto
  obtain ⟨_, hread_t⟩ := hRows.2.1 s0.rows at_ row back0 hmut0 row1
  have hat_t : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back0 (some row1)) at_ = ok (some row1) := by
    rw [hread_t at_]; simp
  have hself : self1.clock = eff ∧ self1.owed_len = s0.owed_len ∧ self1.owed = s0.owed ∧
      ∃ row2, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row self1.rows at_ = ok (some row2) ∧
        TickedQuiet mem eff row2 := by
    split at hself1
    · obtain ⟨⟨_, self2⟩, hset, hself1⟩ := bind_ok_inv hself1
      simp only [uncurry_apply_pair] at hself1
      obtain rfl := ok_inj hself1
      obtain ⟨hs2, _, _, hat2⟩ := TcpLayerTopTimersProgress.settle_listen_facts mem hRows _ _ at_ _ hset
      have e1 : self2.clock = eff := by rw [hs2]
      have e2 : self2.owed_len = s0.owed_len := by rw [hs2]
      have e3 : self2.owed = s0.owed := by rw [hs2]
      refine ⟨e1, e2, e3, ?_⟩
      rcases hat2 with hsame | ⟨r0, r1, hr0, hcl, hr1⟩
      · exact ⟨row1, hsame.trans hat_t, hq1⟩
      · change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back0 (some row1)) at_ = _ at hr0
        rw [hat_t] at hr0
        obtain rfl := Option.some.inj (ok_inj hr0)
        exact ⟨r1, hr1, closed_tickedQuiet mem eff _ r1 hcl⟩
    · obtain rfl := ok_inj hself1
      exact ⟨rfl, rfl, rfl, row1, hat_t, hq1⟩
  obtain ⟨hclk1, hown1, howd1, row2, hr2, hq2⟩ := hself
  obtain ⟨o2, back2, hrow2, hmut2⟩ := hRows.1 self1.rows at_
  rw [hmut2, bind_ok] at h; simp only [uncurry_apply_pair] at h
  rw [hr2] at hrow2; obtain rfl := ok_inj hrow2
  exact offerTail_none_quiet mem hRows self1 s1 at_ now eff row2 back2 (hown1.trans howed)
    (fun sl hsl => hcap sl (by rw [← howd1]; exact hsl)) hmut2 (by rw [hclk1]; omega) hq2 h

/-- Core single-slot quietness theorem: when `Tcp.offer` returns `none` on a non-deferred
well-formed row at `at_` with `s.owed_len = 0` and `0 < cap`, the updated row has `owes = false`,
`timers.wake > max s.clock now` (when `< FAR`), and `timers.ack ≠ FAR → timers.ack > max s.clock now`. -/
private theorem offer_none_quiet
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (lwE : PoolProofs.Lawful mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64) (row : conn.Conn Bf Rn)
    (howed : s.owed_len = 0#usize)
    (hcap : ∀ sl, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed = ok sl → 0 < sl.length)
    (hrow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
    (hnotdef : (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (hwf : QuietRowWf lwE s.clock row)
    (h : Tcp.offer mem s at_ (TcpLayerStepClock.clockAt now) = ok (none, s1)) :
    ∃ row', mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows at_ = ok (some row') ∧
      row'.owes = false ∧
      (max s.clock.val (callTime now) < seq.FAR.val → max s.clock.val (callTime now) < row'.incarnation.timers.wake.val) ∧
      (row'.incarnation.timers.ack ≠ seq.FAR → max s.clock.val (callTime now) < row'.incarnation.timers.ack.val) := by
  let eff := effNow s now
  have heff_v : eff.val = max s.clock.val (callTime now) := by rw [effNow_val, Nat.max_comm]
  suffices hsuf : ∃ row', mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows at_ = ok (some row') ∧
      row'.owes = false ∧
      (eff.val < seq.FAR.val → eff.val < row'.incarnation.timers.wake.val) ∧
      (row'.incarnation.timers.ack ≠ seq.FAR → eff.val < row'.incarnation.timers.ack.val) by
    obtain ⟨row', h1, h2, h3, h4⟩ := hsuf
    exact ⟨row', h1, h2, fun hlt => by rw [← heff_v]; exact h3 (heff_v ▸ hlt),
      fun hne => by rw [← heff_v]; exact h4 hne⟩
  unfold Tcp.offer at h
  simp only [TcpLayerTier1.offer_time_wait_read, bind_ok, TcpLayerTier1.offer_wake_active_read] at h
  obtain ⟨o0, back0, hrow0, hmut0⟩ := hRows.1 s.rows at_
  rw [hrow] at hrow0; obtain rfl := ok_inj hrow0
  rw [hmut0, bind_ok] at h; simp only [uncurry_apply_pair] at h
  by_cases hwfar : TcpLayerTier1.offerWakeActive row = true
  · simp only [hwfar, ↓reduceIte] at h
    obtain ⟨eff1, heff1, h⟩ := bind_ok_inv h
    have heff1_eq : eff1 = eff := by
      apply UScalar.eq_of_val_eq; rw [heff_v]
      split at heff1
      · rename_i hlt; obtain rfl := ok_inj heff1; have : (TcpLayerStepClock.clockAt now).val < s.clock.val := hlt; have := TcpLayerStepClock.clockAt_val now; omega
      · rename_i hge; obtain rfl := ok_inj heff1; have : ¬ (TcpLayerStepClock.clockAt now).val < s.clock.val := hge; have := TcpLayerStepClock.clockAt_val now; omega
    subst heff1_eq
    by_cases hle : row.incarnation.timers.wake <= eff
    · simp only [hle, ↓reduceIte] at h
      obtain ⟨_, hread0⟩ := hRows.2.1 s.rows at_ row back0 hmut0 row
      exact offer_after_tick_none_quiet mem hRows lwE ({ s with rows := back0 (some row) } : Tcp M Bf Rn Rw Ow) s1 at_ now eff row howed hcap
        (by change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back0 (some row)) at_ = _
            rw [hread0 at_]; simp)
        hnotdef hwf (by rw [heff_v]; exact Nat.le_max_left _ _) (by rw [heff_v]; exact Nat.le_max_right _ _) h
    · simp only [hle, ↓reduceIte] at h
      have hw_gt : eff.val < row.incarnation.timers.wake.val := by
        have : ¬ row.incarnation.timers.wake.val ≤ eff.val := hle; omega
      have hweq := hwf.wake_eq
      exact offerTail_none_quiet mem hRows s s1 at_ now eff row back0 howed hcap hmut0 (le_of_eq heff_v)
        ⟨fun _ => by omega, fun _ => ⟨by omega, by omega, by omega, by omega, Or.inl (by omega)⟩,
          fun hft => (hwf.burst.ft hft).2.2.2.2.2.2.2.2.2.1,
          fun hft hns _ => hwf.send_mss_le hft hns, hwf.live_no_reset, hweq⟩ h
  · simp only [hwfar, ↓reduceIte] at h
    have hw_far : row.incarnation.timers.wake.val = seq.FAR.val := by
      have hle : row.incarnation.timers.wake.val ≤ seq.FAR.val := by rw [far_val]; scalar_tac
      have : ¬ row.incarnation.timers.wake.val < seq.FAR.val :=
        fun finite => hwfar (TcpLayerTier1.offerWakeActive_of_finite finite)
      omega
    have hweq := hwf.wake_eq
    have hack_far : row.incarnation.timers.ack = seq.FAR := by
      have hle : row.incarnation.timers.ack.val ≤ seq.FAR.val := by rw [far_val]; scalar_tac
      exact UScalar.eq_of_val_eq (by omega)
    exact offerTail_none_quiet mem hRows s s1 at_ now eff row back0 howed hcap hmut0 (le_of_eq heff_v)
      ⟨fun hne => absurd hack_far hne, fun hlt => ⟨by omega, by omega, by omega, by omega, Or.inl (by omega)⟩,
        fun hft => (hwf.burst.ft hft).2.2.2.2.2.2.2.2.2.1,
        fun hft hns _ => hwf.send_mss_le hft hns, hwf.live_no_reset, hweq⟩ h

/-- Every slot in the unvisited window `cycDist count at_ j < count - seen` whose final row
has `COLD_DEFERRED = 0` becomes quiet after `choose_len_loop0` returns `none`. -/
private theorem choose_len_loop0_none_quiet
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (lwE : PoolProofs.Lawful mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst) :
    ∀ (fuel : Nat) (s s1 : Tcp M Bf Rn Rw Ow) (now : U64) (count at_ seen : Usize),
      count.val - seen.val ≤ fuel →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count →
      (seen.val < count.val → at_.val < count.val) →
      s.owed_len = 0#usize →
      (∀ sl, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed = ok sl → 0 < sl.length) →
      UnvisitedQuietWf mem lwE s count at_ seen →
      Tcp.choose_len_loop0 mem s (TcpLayerStepClock.clockAt now) count at_ seen = ok (none, s1) →
      ∀ j row, j.val < count.val → cycDist count.val at_.val j.val < count.val - seen.val →
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows j = ok (some row) →
        ((row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∨
         ∀ r0, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some r0) →
           (r0.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0) →
        row.owes = false ∧
        (max s.clock.val (callTime now) < seq.FAR.val → max s.clock.val (callTime now) < row.incarnation.timers.wake.val) ∧
        (row.incarnation.timers.ack ≠ seq.FAR → max s.clock.val (callTime now) < row.incarnation.timers.ack.val) := by
  intro fuel
  induction fuel with
  | zero =>
    intro s s1 now count at_ seen hfuel _ _ _ _ _ _ j row _ hdist _ _
    omega
  | succ k ih =>
    intro s s1 now count at_ seen hfuel hcnt hat howed hcap huv hloop j row hj hdist hrow1 hnd_row
    rw [Tcp.choose_len_loop0] at hloop
    by_cases hlt : seen.val < count.val
    · have hlt' : seen < count := hlt
      simp only [hlt', ↓reduceIte] at hloop
      obtain ⟨⟨o1, s2⟩, hoff, hloop⟩ := bind_ok_inv hloop; simp only [uncurry_apply_pair] at hloop
      cases o1 with
      | some len => cases (Prod.mk.inj (ok_inj hloop)).1
      | none =>
        obtain ⟨hclk2_ge, hclk2_le, howed2, _, _, _, hcnt2, hother2, _⟩ := offer_none_facts mem hRows s s2 at_ now hoff
        have hcnt2' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s2.rows = ok count := hcnt2.trans hcnt
        have hcap2 : ∀ sl, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s2.owed = ok sl → 0 < sl.length := by
          have howed_eq : s2.owed = s.owed := offer_none_owed mem hRows s s2 at_ now hoff
          rw [howed_eq]; exact hcap
        obtain ⟨seen1, hseen1, hloop⟩ := bind_ok_inv hloop
        obtain ⟨at1, hat1, hloop⟩ := bind_ok_inv hloop
        have hseen1v : seen1.val = seen.val + 1 := by simpa using add_ok seen 1#usize seen1 hseen1
        have hat1v : at1.val = at_.val + 1 := by simpa using add_ok at_ 1#usize at1 hat1
        let nextAt : Usize := if at1 = count then 0#usize else at1
        have ⟨hnext_lt, huv2⟩ := unvisitedQuietWf_step mem lwE hlt (hat hlt) hseen1v hat1v hclk2_ge hother2 huv
        have hnv : nextAt.val = if at_.val + 1 = count.val then 0 else at_.val + 1 := by
          dsimp [nextAt]; split
          · rename_i heq; have h1 : at_.val + 1 = count.val := by have := congrArg UScalar.val heq; omega
            simp [h1]
          · rename_i hne1; have h1 : at_.val + 1 ≠ count.val := fun he => hne1 (UScalar.eq_of_val_eq (by omega))
            simp [h1, hat1v]
        have hloop' : Tcp.choose_len_loop0 mem s2 (TcpLayerStepClock.clockAt now) count nextAt seen1 = ok (none, s1) := by
          dsimp [nextAt]; split at hloop <;> (rename_i he; simp only [he, ↓reduceIte]; exact hloop)
        by_cases hjeq : j = at_
        · subst hjeq
          have hrow_same : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows j =
              mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows j := by
            have hcd : cycDist count.val nextAt.val j.val = count.val - 1 := by
              unfold cycDist; rw [hnv]; split <;> (split <;> omega)
            have huntouched : ∀ (f : Nat) (sa sb : Tcp M Bf Rn Rw Ow) (a0 s0 : Usize),
                count.val - s0.val ≤ f →
                mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count sa.rows = ok count →
                (s0.val < count.val → a0.val < count.val) →
                count.val - s0.val ≤ cycDist count.val a0.val j.val →
                Tcp.choose_len_loop0 mem sa (TcpLayerStepClock.clockAt now) count a0 s0 = ok (none, sb) →
                mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row sb.rows j =
                  mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row sa.rows j := by
              intro f
              induction f with
              | zero =>
                intro sa sb a0 s0 hf _ _ _ hl
                rw [Tcp.choose_len_loop0] at hl
                have hge : ¬ (s0 < count) := fun h => by have : s0.val < count.val := h; omega
                simp only [hge, ↓reduceIte] at hl
                obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hl); rfl
              | succ m ihm =>
                intro sa sb a0 s0 hf hc ha hcd' hl
                rw [Tcp.choose_len_loop0] at hl
                by_cases hltm : s0.val < count.val
                · have hltm' : s0 < count := hltm
                  simp only [hltm', ↓reduceIte] at hl
                  obtain ⟨⟨om, sc⟩, hofm, hl⟩ := bind_ok_inv hl; simp only [uncurry_apply_pair] at hl
                  cases om with
                  | some _ => cases (Prod.mk.inj (ok_inj hl)).1
                  | none =>
                    obtain ⟨_, _, _, _, _, _, hcm, hothm, _⟩ := offer_none_facts mem hRows sa sc a0 now hofm
                    obtain ⟨s0', hs0', hl⟩ := bind_ok_inv hl
                    obtain ⟨a0', ha0', hl⟩ := bind_ok_inv hl
                    have hs0'v : s0'.val = s0.val + 1 := by simpa using add_ok s0 1#usize s0' hs0'
                    have ha0'v : a0'.val = a0.val + 1 := by simpa using add_ok a0 1#usize a0' ha0'
                    have hne_m : j ≠ a0 := by
                      intro he; subst he; unfold cycDist at hcd'; simp at hcd'; omega
                    have hne_mv : j.val ≠ a0.val := fun hv => hne_m (UScalar.eq_of_val_eq hv)
                    let na : Usize := if a0' = count then 0#usize else a0'
                    have hnav : na.val = if a0.val + 1 = count.val then 0 else a0.val + 1 := by
                      dsimp [na]; split
                      · rename_i he; have : a0.val + 1 = count.val := by have := congrArg UScalar.val he; omega
                        simp [this]
                      · rename_i hn; have : a0.val + 1 ≠ count.val := fun he => hn (UScalar.eq_of_val_eq (by omega))
                        simp [this, ha0'v]
                    have ⟨hna_lt, hds_m⟩ := cycDist_step_q count.val a0.val na.val j.val (ha hltm) hj hne_mv hnav
                    have hl' : Tcp.choose_len_loop0 mem sc (TcpLayerStepClock.clockAt now) count na s0' = ok (none, sb) := by
                      dsimp [na]; split at hl <;> (rename_i he; simp only [he, ↓reduceIte]; exact hl)
                    exact (ihm sc sb na s0' (by omega) (hcm.trans hc) (fun _ => hna_lt) (by omega) hl').trans (hothm j hne_m)
                · have hge : ¬ (s0 < count) := hltm
                  simp only [hge, ↓reduceIte] at hl
                  obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hl); rfl
            exact huntouched (count.val - seen1.val) s2 s1 nextAt seen1 (le_refl _) hcnt2' (fun _ => hnext_lt) (by omega) hloop'
          rw [hrow_same] at hrow1
          obtain ⟨o0, _, hrow0, hmut0⟩ := hRows.1 s.rows j
          cases o0 with
          | none =>
            exfalso
            unfold Tcp.offer at hoff
            simp only [TcpLayerTier1.offer_time_wait_read, bind_ok, TcpLayerTier1.offer_wake_active_read] at hoff
            rw [hmut0, bind_ok] at hoff; simp only [uncurry_apply_pair] at hoff
            obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hoff)
            rw [hRows.2.2.2 s.rows j _ hmut0, hrow0] at hrow1; cases ok_inj hrow1
          | some r0 =>
            have hwf0 := huv j r0 hj (by unfold cycDist; simp; omega) hrow0
            have hnd0 : (r0.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 := by
              rcases hnd_row with hnd_f | hnd_i
              · by_contra hne
                exact offer_none_preserves_deferred mem hRows s s2 j now r0 row howed hcap hrow0 hrow1 hne hoff hnd_f
              · exact hnd_i r0 hrow0
            obtain ⟨row', hrow', how', hw', ha'⟩ := offer_none_quiet mem hRows lwE s s2 j now r0 howed hcap hrow0 hnd0 hwf0 hoff
            rw [hrow'] at hrow1; obtain rfl := Option.some.inj (ok_inj hrow1)
            exact ⟨how', hw', ha'⟩
        · have hne_v : j.val ≠ at_.val := fun hv => hjeq (UScalar.eq_of_val_eq hv)
          have ⟨_, hds⟩ := cycDist_step_q count.val at_.val nextAt.val j.val (hat hlt) hj hne_v hnv
          have hnd_next : (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∨
              ∀ r0, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows j = ok (some r0) →
                (r0.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 := by
            rcases hnd_row with h1 | h2
            · exact Or.inl h1
            · exact Or.inr fun r0 hr0 => h2 r0 (by rw [← hother2 j hjeq]; exact hr0)
          have hih := ih s2 s1 now count nextAt seen1 (by omega) hcnt2' (fun _ => hnext_lt)
            (howed2.trans howed) hcap2 huv2 hloop' j row hj (by omega) hrow1 hnd_next
          have hmax_eq : max s2.clock.val (callTime now) = max s.clock.val (callTime now) := by omega
          rw [hmax_eq] at hih
          exact hih
    · omega

private theorem choose_len_loop1_none_quiet
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (lwE : PoolProofs.Lawful mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst) :
    ∀ (fuel : Nat) (s s1 : Tcp M Bf Rn Rw Ow) (now : U64) (count at_ seen : Usize),
      count.val - seen.val ≤ fuel →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count →
      (seen.val < count.val → at_.val < count.val) →
      s.owed_len = 0#usize →
      (∀ sl, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed = ok sl → 0 < sl.length) →
      UnvisitedQuietWf mem lwE s count at_ seen →
      (∀ j row, j.val < count.val → cycDist count.val at_.val j.val < count.val - seen.val →
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some row) →
        (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0) →
      Tcp.choose_len_loop1 mem s (TcpLayerStepClock.clockAt now) count at_ seen = ok (none, s1) →
      ∀ j row, j.val < count.val → cycDist count.val at_.val j.val < count.val - seen.val →
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows j = ok (some row) →
        row.owes = false ∧
        (max s.clock.val (callTime now) < seq.FAR.val → max s.clock.val (callTime now) < row.incarnation.timers.wake.val) ∧
        (row.incarnation.timers.ack ≠ seq.FAR → max s.clock.val (callTime now) < row.incarnation.timers.ack.val) := by
  -- Identical body to `choose_len_loop0`!
  intro fuel
  induction fuel with
  | zero =>
    intro s s1 now count at_ seen hfuel _ _ _ _ _ _ _ j row _ hdist _
    omega
  | succ k ih =>
    intro s s1 now count at_ seen hfuel hcnt hat howed hcap huv hnd hloop j row hj hdist hrow1
    rw [Tcp.choose_len_loop1] at hloop
    by_cases hlt : seen.val < count.val
    · have hlt' : seen < count := hlt
      simp only [hlt', ↓reduceIte] at hloop
      obtain ⟨⟨o1, s2⟩, hoff, hloop⟩ := bind_ok_inv hloop; simp only [uncurry_apply_pair] at hloop
      cases o1 with
      | some len => cases (Prod.mk.inj (ok_inj hloop)).1
      | none =>
        obtain ⟨hclk2_ge, hclk2_le, howed2, _, _, _, hcnt2, hother2, _⟩ := offer_none_facts mem hRows s s2 at_ now hoff
        have hcnt2' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s2.rows = ok count := hcnt2.trans hcnt
        have hcap2 : ∀ sl, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s2.owed = ok sl → 0 < sl.length := by
          have howed_eq : s2.owed = s.owed := offer_none_owed mem hRows s s2 at_ now hoff
          rw [howed_eq]; exact hcap
        obtain ⟨seen1, hseen1, hloop⟩ := bind_ok_inv hloop
        obtain ⟨at1, hat1, hloop⟩ := bind_ok_inv hloop
        have hseen1v : seen1.val = seen.val + 1 := by simpa using add_ok seen 1#usize seen1 hseen1
        have hat1v : at1.val = at_.val + 1 := by simpa using add_ok at_ 1#usize at1 hat1
        let nextAt : Usize := if at1 = count then 0#usize else at1
        have ⟨hnext_lt, huv2⟩ := unvisitedQuietWf_step mem lwE hlt (hat hlt) hseen1v hat1v hclk2_ge hother2 huv
        have hnv : nextAt.val = if at_.val + 1 = count.val then 0 else at_.val + 1 := by
          dsimp [nextAt]; split
          · rename_i heq; have h1 : at_.val + 1 = count.val := by have := congrArg UScalar.val heq; omega
            simp [h1]
          · rename_i hne1; have h1 : at_.val + 1 ≠ count.val := fun he => hne1 (UScalar.eq_of_val_eq (by omega))
            simp [h1, hat1v]
        have hloop' : Tcp.choose_len_loop1 mem s2 (TcpLayerStepClock.clockAt now) count nextAt seen1 = ok (none, s1) := by
          dsimp [nextAt]; split at hloop <;> (rename_i he; simp only [he, ↓reduceIte]; exact hloop)
        have hnd2 : ∀ j' r', j'.val < count.val → cycDist count.val nextAt.val j'.val < count.val - seen1.val →
            mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows j' = ok (some r') →
            (r'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 := by
          intro j' r' hj' hd' hr'
          have hne' : j' ≠ at_ := by
            intro heq; subst heq
            have hcd : cycDist count.val nextAt.val j'.val = count.val - 1 := by
              unfold cycDist; rw [hnv]; split <;> (split <;> omega)
            omega
          rw [hother2 j' hne'] at hr'
          have hne_v : j'.val ≠ at_.val := fun hv => hne' (UScalar.eq_of_val_eq hv)
          have ⟨_, hds⟩ := cycDist_step_q count.val at_.val nextAt.val j'.val (hat hlt) hj' hne_v hnv
          exact hnd j' r' hj' (by omega) hr'
        by_cases hjeq : j = at_
        · subst hjeq
          have hrow_same : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows j =
              mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows j := by
            have hcd : cycDist count.val nextAt.val j.val = count.val - 1 := by
              unfold cycDist; rw [hnv]; split <;> (split <;> omega)
            have huntouched : ∀ (f : Nat) (sa sb : Tcp M Bf Rn Rw Ow) (a0 s0 : Usize),
                count.val - s0.val ≤ f →
                mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count sa.rows = ok count →
                (s0.val < count.val → a0.val < count.val) →
                count.val - s0.val ≤ cycDist count.val a0.val j.val →
                Tcp.choose_len_loop1 mem sa (TcpLayerStepClock.clockAt now) count a0 s0 = ok (none, sb) →
                mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row sb.rows j =
                  mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row sa.rows j := by
              intro f
              induction f with
              | zero =>
                intro sa sb a0 s0 hf _ _ _ hl
                rw [Tcp.choose_len_loop1] at hl
                have hge : ¬ (s0 < count) := fun h => by have : s0.val < count.val := h; omega
                simp only [hge, ↓reduceIte] at hl
                obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hl); rfl
              | succ m ihm =>
                intro sa sb a0 s0 hf hc ha hcd' hl
                rw [Tcp.choose_len_loop1] at hl
                by_cases hltm : s0.val < count.val
                · have hltm' : s0 < count := hltm
                  simp only [hltm', ↓reduceIte] at hl
                  obtain ⟨⟨om, sc⟩, hofm, hl⟩ := bind_ok_inv hl; simp only [uncurry_apply_pair] at hl
                  cases om with
                  | some _ => cases (Prod.mk.inj (ok_inj hl)).1
                  | none =>
                    obtain ⟨_, _, _, _, _, _, hcm, hothm, _⟩ := offer_none_facts mem hRows sa sc a0 now hofm
                    obtain ⟨s0', hs0', hl⟩ := bind_ok_inv hl
                    obtain ⟨a0', ha0', hl⟩ := bind_ok_inv hl
                    have hs0'v : s0'.val = s0.val + 1 := by simpa using add_ok s0 1#usize s0' hs0'
                    have ha0'v : a0'.val = a0.val + 1 := by simpa using add_ok a0 1#usize a0' ha0'
                    have hne_m : j ≠ a0 := by
                      intro he; subst he; unfold cycDist at hcd'; simp at hcd'; omega
                    have hne_mv : j.val ≠ a0.val := fun hv => hne_m (UScalar.eq_of_val_eq hv)
                    let na : Usize := if a0' = count then 0#usize else a0'
                    have hnav : na.val = if a0.val + 1 = count.val then 0 else a0.val + 1 := by
                      dsimp [na]; split
                      · rename_i he; have : a0.val + 1 = count.val := by have := congrArg UScalar.val he; omega
                        simp [this]
                      · rename_i hn; have : a0.val + 1 ≠ count.val := fun he => hn (UScalar.eq_of_val_eq (by omega))
                        simp [this, ha0'v]
                    have ⟨hna_lt, hds_m⟩ := cycDist_step_q count.val a0.val na.val j.val (ha hltm) hj hne_mv hnav
                    have hl' : Tcp.choose_len_loop1 mem sc (TcpLayerStepClock.clockAt now) count na s0' = ok (none, sb) := by
                      dsimp [na]; split at hl <;> (rename_i he; simp only [he, ↓reduceIte]; exact hl)
                    exact (ihm sc sb na s0' (by omega) (hcm.trans hc) (fun _ => hna_lt) (by omega) hl').trans (hothm j hne_m)
                · have hge : ¬ (s0 < count) := hltm
                  simp only [hge, ↓reduceIte] at hl
                  obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hl); rfl
            exact huntouched (count.val - seen1.val) s2 s1 nextAt seen1 (le_refl _) hcnt2' (fun _ => hnext_lt) (by omega) hloop'
          rw [hrow_same] at hrow1
          obtain ⟨o0, _, hrow0, hmut0⟩ := hRows.1 s.rows j
          cases o0 with
          | none =>
            exfalso
            unfold Tcp.offer at hoff
            simp only [TcpLayerTier1.offer_time_wait_read, bind_ok, TcpLayerTier1.offer_wake_active_read] at hoff
            rw [hmut0, bind_ok] at hoff; simp only [uncurry_apply_pair] at hoff
            obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hoff)
            rw [hRows.2.2.2 s.rows j _ hmut0, hrow0] at hrow1; cases ok_inj hrow1
          | some r0 =>
            have hwf0 := huv j r0 hj (by unfold cycDist; simp; omega) hrow0
            have hnd0 := hnd j r0 hj (by unfold cycDist; simp; omega) hrow0
            obtain ⟨row', hrow', how', hw', ha'⟩ := offer_none_quiet mem hRows lwE s s2 j now r0 howed hcap hrow0 hnd0 hwf0 hoff
            rw [hrow'] at hrow1; obtain rfl := Option.some.inj (ok_inj hrow1)
            exact ⟨how', hw', ha'⟩
        · have hne_v : j.val ≠ at_.val := fun hv => hjeq (UScalar.eq_of_val_eq hv)
          have ⟨_, hds⟩ := cycDist_step_q count.val at_.val nextAt.val j.val (hat hlt) hj hne_v hnv
          have hih := ih s2 s1 now count nextAt seen1 (by omega) hcnt2' (fun _ => hnext_lt)
            (howed2.trans howed) hcap2 huv2 hnd2 hloop' j row hj (by omega) hrow1
          have hmax_eq : max s2.clock.val (callTime now) = max s.clock.val (callTime now) := by omega
          rw [hmax_eq] at hih
          exact hih
    · omega

/-- Master post-`none` quietness theorem for `Layer.prepare`:
when `prepare s now = ok (none, s')` from a `TcpTopRel` state `s`, every non-deferred row
in `s'` has `owes = false` (so `¬ Hot row p` for every `p`), `timers.wake > max s.clock now`
(when `< FAR`), and `timers.ack ≠ FAR → timers.ack > max s.clock now`. -/
theorem prepare_none_quiet {laws : TcpStorageLaws mem} {config : memory.Config}
    {key : Std.Array U8 32#usize} {s s' : Tcp M Bf Rn Rw Ow}
    {l : List (CallsEv Msg)} {h : List LayerEv} (now : U64)
    (hRel : TcpTopRel mem laws config key s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (none, s')) :
    ∀ (j : Usize) (row : conn.Conn Bf Rn),
      SlotSome mem s' j row →
      ¬ isDefRow ((s'.deferred_mask &&& DEFERRED_ROWS) != 0#u8) row →
      row.owes = false ∧
      (max s.clock.val (callTime now) < seq.FAR.val → max s.clock.val (callTime now) < row.incarnation.timers.wake.val) ∧
      (row.incarnation.timers.ack ≠ seq.FAR → max s.clock.val (callTime now) < row.incarnation.timers.ack.val) := by
  obtain ⟨cs, _, hRows, _, _⟩ := hRel.witness
  obtain ⟨count, hcnt, _⟩ := hRows.count_ok
  have hcl := prepare_none_inv mem laws.rows s s' now count hcnt hRel.clock_inv.clock_lt_far hprep
  have hcap : ∀ sl, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed = ok sl → 0 < sl.length := by
    intro sl hsl
    have hview := (owedLaw laws).as_ref s.owed
    rw [hsl] at hview; obtain rfl := ok_inj hview
    exact hRel.clock_inv.owed_cap_pos
  have hwf_all : ∀ i r, i.val < count.val →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some r) →
      QuietRowWf (runsLaw laws) s.clock r :=
    fun i r hi hr => quietRowWf_of_rel hRel ⟨count, hcnt, hi, hr⟩
  have hnd_of_zero : (s.deferred_mask &&& DEFERRED_ROWS) = 0#u8 →
      ∀ i r, i.val < count.val → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some r) →
      (r.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 := by
    intro hzero i r hi hr
    by_cases hcl_st : r.incarnation.state = .Closed
    · exact ((hRows.slot_wf i r ⟨count, hcnt, hi, hr⟩).closed hcl_st).2.2
    · by_contra hne
      exact hRel.host_queue.deferred_rows_sync ⟨i, r, ⟨count, hcnt, hi, hr⟩, hcl_st, hne⟩ hzero
  intro j row hslot hnotdef
  obtain ⟨n', hn', hj', hrow'⟩ := hslot
  unfold Tcp.choose_len at hcl
  rw [TcpLayerStepClock.clock_at_eq, bind_ok] at hcl
  split at hcl
  · -- `s.owed_len > 0 ∨ s.deferred_mask ≠ 0`
    rw [TcpLayerStepClock.step_clock_clockAt, bind_ok] at hcl; simp only [uncurry_apply_pair] at hcl
    let eff := effNow s now
    let s_st := stepped s now
    have hclk_st : s_st.clock = eff := stepped_clock s now
    have heff_v : eff.val = max s.clock.val (callTime now) := by rw [effNow_val, Nat.max_comm]
    have hst_rows : s_st.rows = s.rows := by unfold s_st stepped; split <;> rfl
    have hst_owed : s_st.owed = s.owed := by unfold s_st stepped; split <;> rfl
    have hst_olen : s_st.owed_len = s.owed_len := by unfold s_st stepped; split <;> rfl
    have hst_dm : s_st.deferred_mask = s.deferred_mask := by unfold s_st stepped; split <;> rfl
    have hcnt_st : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s_st.rows = ok count := by rw [hst_rows]; exact hcnt
    have hwf_st : ∀ i r, i.val < count.val →
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s_st.rows i = ok (some r) →
        QuietRowWf (runsLaw laws) s_st.clock r := by
      intro i r hi hr; rw [hst_rows] at hr
      exact quietRowWf_mono (hwf_all i r hi hr) (by rw [hclk_st, heff_v]; omega)
    obtain ⟨s2, hs2, hcl⟩ := bind_ok_inv hcl
    -- `s2` has `s2.owed_len = 0` (else `choose_len` returns `some`, contradicting `none`!)
    have hs2_props : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s2.rows = ok count ∧
        s2.clock = eff ∧ s2.owed = s.owed ∧
        (∀ i r, i.val < count.val → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows i = ok (some r) →
          QuietRowWf (runsLaw laws) s2.clock r) ∧
        (s2.deferred_mask = 0#u8 → ∀ i r, i.val < count.val →
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows i = ok (some r) →
          (r.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0) ∧
        (s2.deferred_mask ≠ 0#u8 → s2 = s_st) := by
      split at hs2
      · unfold Tcp.maybe_clear_deferred at hs2
        split at hs2
        · obtain ⟨t', ht', hc', hrows'⟩ := clear_deferred_spec mem laws.rows s_st (fun _ => ⟨count, hcnt_st⟩)
          rw [ht'] at hs2; obtain rfl := ok_inj hs2
          refine ⟨hc'.trans hcnt_st, hclk_st, hst_owed, fun i r hi hr => ?_, fun _ i r hi hr => ?_, fun hne => absurd rfl hne⟩
          · obtain ⟨r0, hr0, heq_r⟩ := (hrows' i r).1 ⟨count, hc'.trans hcnt_st, hi, hr⟩
            obtain ⟨_, _, _, hr0'⟩ := hr0
            rw [heq_r]; exact walkRow_preserves_quiet_wf mem s_st.clock _ r0 (hwf_st i r0 hi hr0')
          · obtain ⟨r0, hr0, heq_r⟩ := (hrows' i r).1 ⟨count, hc'.trans hcnt_st, hi, hr⟩
            rw [heq_r]
            have hb_rows : ((s_st.deferred_mask &&& DEFERRED_ROWS) != 0#u8) = true ∨
                ((s_st.deferred_mask &&& DEFERRED_ROWS) = 0#u8) := by
              cases h : ((s_st.deferred_mask &&& DEFERRED_ROWS) != 0#u8)
              · right; exact bne_eq_false_iff_eq.mp h
              · left; rfl
            rcases hb_rows with ht | hf
            · rw [ht]; exact walkRow_clears_deferred r0
            · have hf_b : ((s_st.deferred_mask &&& DEFERRED_ROWS) != 0#u8) = false := by rw [hf]; rfl
              rw [hf_b]; unfold TcpLayerTopTimersDeferred.walkRow; simp only [Bool.false_eq_true, ↓reduceIte]
              obtain ⟨_, _, _, hr0'⟩ := hr0; rw [hst_rows] at hr0'
              exact hnd_of_zero (hst_dm ▸ hf) i r0 hi hr0'
        · obtain rfl := ok_inj hs2
          refine ⟨hcnt_st, hclk_st, hst_owed, hwf_st, fun h0 i r hi hr => ?_, fun _ => rfl⟩
          rw [hst_rows] at hr
          exact hnd_of_zero (by rw [← hst_dm, h0]; apply UScalar.eq_of_val_eq; rw [UScalar.val_and]; change (0 &&& DEFERRED_ROWS.val) = 0; simp) i r hi hr
      · rename_i hdm0
        obtain rfl := ok_inj hs2
        have h0 : s.deferred_mask = 0#u8 := by
          rw [← hst_dm]; apply UScalar.eq_of_val_eq; simpa [bne_iff_ne] using hdm0
        refine ⟨hcnt_st, hclk_st, hst_owed, hwf_st, fun _ i r hi hr => ?_, fun hne => absurd (hst_dm ▸ h0) hne⟩
        rw [hst_rows] at hr
        exact hnd_of_zero (by rw [h0]; apply UScalar.eq_of_val_eq; rw [UScalar.val_and]; change (0 &&& DEFERRED_ROWS.val) = 0; simp) i r hi hr
    obtain ⟨hcnt2, hclk2, how2, hwf2, hnd2_z, hnd2_nz⟩ := hs2_props
    split at hcl
    · -- `s2.owed_len > 0` ALWAYS returns `some`, contradicting `none`!
      simp only [lift, bind_ok] at hcl
      split at hcl
      · obtain ⟨⟨o3, _⟩, _, hcl⟩ := bind_ok_inv hcl; simp only [uncurry_apply_pair] at hcl
        cases o3 with
        | none =>
          obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl
          obtain ⟨o1, _, hcl⟩ := bind_ok_inv hcl
          split at hcl
          · obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl; cases (Prod.mk.inj (ok_inj hcl)).1
          · cases (Prod.mk.inj (ok_inj hcl)).1
        | some _ => cases (Prod.mk.inj (ok_inj hcl)).1
      · obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl
        obtain ⟨o1, _, hcl⟩ := bind_ok_inv hcl
        split at hcl
        · obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl; cases (Prod.mk.inj (ok_inj hcl)).1
        · cases (Prod.mk.inj (ok_inj hcl)).1
    · rename_i howed2_not_pos
      have howed2 : s2.owed_len = 0#usize := by
        apply UScalar.eq_of_val_eq
        have : ¬ (0#usize).val < s2.owed_len.val := howed2_not_pos
        have : (0#usize).val = 0 := rfl; omega
      obtain ⟨c2, hc2, hcl⟩ := bind_ok_inv hcl
      rw [hcnt2] at hc2; obtain rfl := ok_inj hc2
      obtain ⟨at_, hat_, hcl⟩ := bind_ok_inv hcl
      have hat_lt : 0 < count.val → at_.val < count.val := by
        intro hpos; split at hat_
        · rename_i hlt; obtain rfl := ok_inj hat_; exact hlt
        · obtain rfl := ok_inj hat_; exact hpos
      have hf0 := choose_len_loop0_facts mem laws.rows count.val s2 s' now count at_ 0#usize none
        (by simp) hcl
      have hcnt'_eq : n' = count := by rw [hf0.2.1.trans hcnt2] at hn'; exact (ok_inj hn').symm
      have hj_lt : j.val < count.val := by rw [← hcnt'_eq]; exact hj'
      have hdm'_eq : s'.deferred_mask = s2.deferred_mask := (hf0.2.2.2 rfl).2.2.1
      have hnd_row : (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∨
          ∀ r0, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows j = ok (some r0) →
            (r0.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 := by
        by_cases hdm_r : ((s'.deferred_mask &&& DEFERRED_ROWS) != 0#u8) = true
        · left; by_contra hne; exact hnotdef ⟨hdm_r, hne⟩
        · right
          have hdm_r0 : (s2.deferred_mask &&& DEFERRED_ROWS) = 0#u8 := by
            rw [← hdm'_eq]; exact bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hdm_r)
          by_cases hdm2 : s2.deferred_mask = 0#u8
          · exact fun r0 hr0 => hnd2_z hdm2 j r0 hj_lt hr0
          · have hs2_eq := hnd2_nz hdm2
            intro r0 hr0; rw [hs2_eq, hst_rows] at hr0
            rw [hs2_eq, hst_dm] at hdm_r0
            exact hnd_of_zero hdm_r0 j r0 hj_lt hr0
      have hdist_j : cycDist count.val at_.val j.val < count.val - (0#usize).val := by
        have : (0#usize).val = 0 := rfl
        have := hat_lt (by omega)
        unfold cycDist; split <;> omega
      have hres := choose_len_loop0_none_quiet mem laws.rows (runsLaw laws) count.val s2 s' now count at_ 0#usize
        (by simp) hcnt2 (fun h => hat_lt (by omega)) howed2 (by rw [how2]; exact hcap)
        (fun i r hi _ hr => hwf2 i r hi hr) hcl j row hj_lt hdist_j hrow' hnd_row
      have hmax2 : max s2.clock.val (callTime now) = max s.clock.val (callTime now) := by rw [hclk2, heff_v]; omega
      rw [hmax2] at hres
      exact hres
  · -- `s.owed_len = 0 ∧ s.deferred_mask = 0`: `choose_len_loop1`
    rename_i hfast
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, not_or] at hfast
    have howed0 : s.owed_len = 0#usize := by
      apply UScalar.eq_of_val_eq
      have : ¬ (0#usize).val < s.owed_len.val := hfast.1
      have : (0#usize).val = 0 := rfl; omega
    have hdm0 : s.deferred_mask = 0#u8 := by
      by_contra hne; exact hfast.2 hne
    have hdm_r0 : (s.deferred_mask &&& DEFERRED_ROWS) = 0#u8 := by
      rw [hdm0]; apply UScalar.eq_of_val_eq; rw [UScalar.val_and]
      change (0 &&& DEFERRED_ROWS.val) = 0; simp
    obtain ⟨c2, hc2, hcl⟩ := bind_ok_inv hcl
    rw [hcnt] at hc2; obtain rfl := ok_inj hc2
    obtain ⟨at_, hat_, hcl⟩ := bind_ok_inv hcl
    have hat_lt : 0 < count.val → at_.val < count.val := by
      intro hpos; split at hat_
      · rename_i hlt; obtain rfl := ok_inj hat_; exact hlt
      · obtain rfl := ok_inj hat_; exact hpos
    have hcnt'_eq : n' = count := by
      have hf := choose_len_loop1_facts mem laws.rows count.val s s' now count at_ 0#usize none
        (by simp) hcl
      rw [hf.2.1.trans hcnt] at hn'; exact (ok_inj hn').symm
    have hj_lt : j.val < count.val := by rw [← hcnt'_eq]; exact hj'
    have hdist_j : cycDist count.val at_.val j.val < count.val - (0#usize).val := by
      have : (0#usize).val = 0 := rfl
      have := hat_lt (by omega)
      unfold cycDist; split <;> omega
    exact choose_len_loop1_none_quiet mem laws.rows (runsLaw laws) count.val s s' now count at_ 0#usize
      (by simp) hcnt (fun h => hat_lt (by omega)) howed0 hcap
      (fun i r hi _ hr => hwf_all i r hi hr) (fun i r hi _ hr => hnd_of_zero hdm_r0 i r hi hr)
      hcl j row hj_lt hdist_j hrow'

end QuietHost

/-! ## 4. Clause 4 (`progress_clause4_quiet`) and `o = none` `OnTime` / `¬ Due` -/

variable {M Bf Rn Rw Ow : Type}

/-- Discharges `hquiet` of `progress_clause4_advance` completely from `prepare_none_quiet`. -/
theorem progress_clause4_quiet {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now w : U64)
    (hRel : TcpTopRel mem laws config key s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (none, s'))
    (hwake : (tcpTakes mem).LayerInst.wake s' = ok w)
    (hw_ne : w.val ≠ U64.max)
    (hclk_lt : (tcpHostForm config.receive_bytes key).clock l now < U64.max / 2)
    (hplan_s' : ∀ (j : Usize) (row : conn.Conn Bf Rn),
      SlotSome mem s' j row → ∃ p, planOf mem row = ok p) :
    let r := tcpHostForm config.receive_bytes key
    r.clock l now < w.val ∧
      ∀ o'' s3, (tcpTakes mem).LayerInst.prepare s' w = ok (o'', s3) →
        o''.isSome = true ∨ rank s3 < rank s' := by
  have hmax_lt : max s.clock.val (callTime now) < seq.FAR.val := by
    unfold Machines.Rfc.clock at hclk_lt
    rw [← hRel.clock_inv.clock_eq] at hclk_lt
    rw [far_val]
    have : U64.max = 18446744073709551615 := by simp [U64.max, UScalar.max, U64.numBits]
    omega
  exact progress_clause4_advance now w hRel hprep hwake hw_ne hclk_lt hplan_s'
    (fun j row p hslot hnd _ => by
      obtain ⟨how, hw, _⟩ := prepare_none_quiet mem now hRel hprep j row hslot hnd
      exact ⟨fun hhot => (by have h1 := hhot.1; rw [how] at h1; cases h1), hw hmax_lt⟩)

#print axioms prepare_none_quiet
#print axioms progress_clause4_quiet
end TcpLayerTopTimersQuiet
