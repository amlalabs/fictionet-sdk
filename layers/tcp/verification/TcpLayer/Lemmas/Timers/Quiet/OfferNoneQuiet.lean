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
import TcpLayer.Lemmas.Timers.Burst.Rows.TickIfNotDeferredBurstLe
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Timers.Deferred.UnblockedStep
import TcpLayer.Lemmas.Timers.Deferred.WalkRowColdMaskSound
import TcpLayer.Lemmas.Timers.Progress.OfferReplanFacts
import TcpLayer.Lemmas.Timers.Progress.ProgressClause3
import TcpLayer.Lemmas.Timers.Quiet.OfferNoneOwed
import TcpLayer.Lemmas.Timers.Quiet.OfferNonePreservesDeferred
import TcpLayer.Lemmas.Timers.Quiet.QuietRowWfOfRel
import TcpLayer.Lemmas.Timers.Quiet.TickQuietTimers
import TcpLayer.Lemmas.Timers.Quiet.UnvisitedQuietWfStep
import TcpLayer.Lemmas.Timers.Wake
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Tcp.MaybeClearDeferred
import TcpLayer.Effect.Tcp.Offer
import TcpLayer.Effect.Tcp.OfferAfterTick
import TcpLayer.Effect.Tcp.ChooseLen
import TcpLayer.Effect.Tcp.ChooseLenFirstLoop
import TcpLayer.Effect.Tcp.ChooseLenSecondLoop
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerStepClock TcpLayerTopTimersProgress TcpLayerTopTimersBurstRows
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec sub0_val)

/-! # One offer answering `none` leaves its row quiet

What `Tcp.offer` leaves of the row it reads when it answers `none`: quiet past the
time it asks, owing nothing or, with the owed ring full, still owing its abort reset. A row it
may not tick, one put off below, owes no more either; only its timers may be over. -/

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersQuiet

section QuietHost

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- A well-formed row whose timers are after `eff` is as a tick at `eff` leaves one. -/
private theorem QuietRowWf.ticked {lwE : PoolProofs.Lawful mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst} {clk eff : U64} {row : conn.Conn Bf Rn}
    (wf : QuietRowWf lwE clk row)
    (later : eff.val < seq.FAR.val → eff.val < row.incarnation.timers.wake.val) : TickedQuiet mem eff row := by
  have wakes := wf.wake_eq
  exact ⟨fun early _ => by have := later early; omega,
    fun early => by have := later early; exact ⟨by omega, by omega, by omega, by omega, .inl (by omega)⟩,
    fun four => (wf.burst.ft four).2.2.2.2.2.2.2.2.2.1, wf.send_mss_le, wf.live_no_reset, wakes, wf.waits_open⟩

/-- `Tcp.offer_after_tick` returning `none` on a well-formed row leaves a row at `at_` that
owes nothing, or still owes its abort reset (CLOSED, the owed ring of `s0` having no free
place). A row it ticks is quiet past `eff`. -/
theorem offer_after_tick_none_quiet
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (lwE : PoolProofs.Lawful mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst)
    (s0 s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now eff : U64) (row : conn.Conn Bf Rn)
    (hrow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s0.rows at_ = ok (some row))
    (hwf : QuietRowWf lwE s0.clock row)
    (heff : s0.clock.val ≤ eff.val)
    (hnow : callTime now ≤ eff.val)
    (h : Tcp.offer_after_tick mem s0 at_ (TcpLayerStepClock.clockAt now) eff = ok (none, s1)) :
    ∃ row', mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows at_ = ok (some row') ∧
      (row'.owes = false ∨
        (row'.reset ≠ conn.Reset.None ∧ row'.incarnation.state = .Closed ∧
          ∃ sl, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s0.owed = ok sl ∧
            sl.length ≤ s0.owed_len.val)) ∧
      (TcpEffect.TickRuns row eff →
        (eff.val < seq.FAR.val → eff.val < row'.incarnation.timers.wake.val) ∧
        (eff.val < seq.FAR.val → row'.incarnation.timers.ack ≠ seq.FAR →
          eff.val < row'.incarnation.timers.ack.val)) := by
  obtain ⟨o0, back0, hrow0, hmut0⟩ := hRows.1 s0.rows at_
  rw [hrow] at hrow0; obtain rfl := ok_inj hrow0
  by_cases hruns : TcpEffect.TickRuns row eff
  swap
  · -- No tick: the row is planned as it is, whatever its timers say.
    obtain ⟨_, hread⟩ := hRows.2.1 s0.rows at_ row back0 hmut0 row
    obtain ⟨_, back, hrow1, hmut1⟩ := hRows.1 (back0 (some row)) at_
    rw [hread at_, ite_eq_left rfl] at hrow1; obtain rfl := ok_inj hrow1
    rw [offer_after_tick_of_deferred_row mem hmut0 hruns hmut1] at h
    have past : ¬ (seq.FAR.val < seq.FAR.val) := lt_irrefl _
    obtain ⟨row', hr', how', -⟩ := offerTail_none_quiet mem hRows _ s1 at_ now seq.FAR row back hmut1
      (absurd · past) (hwf.ticked mem (absurd · past)) h
    exact ⟨row', hr', how', (absurd · hruns)⟩
  have h0 := h
  simp only [TcpEffect.Tcp.offer_after_tick_eq] at h0
  rw [hmut0, bind_ok] at h0; simp only [uncurry_apply_pair] at h0
  obtain ⟨⟨⟨reported, advised⟩, row1⟩, htk, -⟩ := bind_ok_inv h0
  rw [TcpLayerTopTimersProgress.offer_after_tick_tail mem s0 at_ _ eff _ row1 back0 reported advised
    hmut0 htk] at h
  set self1 := TcpLayerTopTimersProgress.afterTick s0 back0 row1 reported advised eff
  have hto := (TcpLayerTopTimersBurstRows.tick_if_not_deferred_ticked _ _ _ _ eff row row1 _ hruns htk).1
  have hq1 : TickedQuiet mem eff row1 :=
    tick_quiet_timers _ _ _ _ lwE s0.clock eff row row1 hwf heff hruns hto
  obtain ⟨_, hread_t⟩ := hRows.2.1 s0.rows at_ row back0 hmut0 row1
  have hat_t : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back0 (some row1)) at_ = ok (some row1) := by
    rw [hread_t at_]; simp
  have hself : self1.clock = eff ∧ self1.owed_len = s0.owed_len ∧ self1.owed = s0.owed ∧
      ∃ row2, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row self1.rows at_ = ok (some row2) ∧
        TickedQuiet mem eff row2 := by
    exact ⟨rfl, rfl, rfl, row1, hat_t, hq1⟩
  obtain ⟨hclk1, hown1, howd1, row2, hr2, hq2⟩ := hself
  obtain ⟨o2, back2, hrow2, hmut2⟩ := hRows.1 self1.rows at_
  rw [hmut2, bind_ok] at h; simp only [uncurry_apply_pair] at h
  rw [hr2] at hrow2; obtain rfl := ok_inj hrow2
  obtain ⟨row', hr', how', hw', ha'⟩ :=
    offerTail_none_quiet mem hRows self1 s1 at_ now eff row2 back2 hmut2 (fun _ => by rw [hclk1]; omega) hq2 h
  refine ⟨row', hr', ?_, fun _ => ⟨hw', ha'⟩⟩
  rcases how' with how' | ⟨hres, hcl, sl, hsl, hlen⟩
  · exact Or.inl how'
  · exact Or.inr ⟨hres, hcl, sl, by rw [← howd1]; exact hsl, by rw [← hown1]; exact hlen⟩

/-- Core single-slot quietness theorem: when `Tcp.offer` returns `none` on a well-formed row at `at_`, the
updated row has `owes = false` (or still owes its abort reset, CLOSED, the owed ring of `s` having no free place).
When a due offer ticks the row, `timers.wake > max s.clock now` (when `< FAR`), and
`timers.ack ≠ FAR → timers.ack > max s.clock now`. -/
theorem offer_none_quiet
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (lwE : PoolProofs.Lawful mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64) (row : conn.Conn Bf Rn)
    (hrow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
    (hwf : QuietRowWf lwE s.clock row)
    (h : Tcp.offer mem s at_ (TcpLayerStepClock.clockAt now) = ok (none, s1)) :
    ∃ row', mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows at_ = ok (some row') ∧
      (row'.owes = false ∨
        (row'.reset ≠ conn.Reset.None ∧ row'.incarnation.state = .Closed ∧
          ∃ sl, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed = ok sl ∧
            sl.length ≤ s.owed_len.val)) ∧
      (TcpEffect.TickRuns row (effNow s now) →
        (max s.clock.val (callTime now) < seq.FAR.val →
          max s.clock.val (callTime now) < row'.incarnation.timers.wake.val) ∧
        (max s.clock.val (callTime now) < seq.FAR.val → row'.incarnation.timers.ack ≠ seq.FAR →
          max s.clock.val (callTime now) < row'.incarnation.timers.ack.val)) := by
  let eff := effNow s now
  have heff_v : eff.val = max s.clock.val (callTime now) := by rw [effNow_val, Nat.max_comm]
  rw [← heff_v]
  simp only [TcpEffect.Tcp.offer_eq] at h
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
      exact offer_after_tick_none_quiet mem hRows lwE ({ s with rows := back0 (some row) } : Tcp M Bf Rn Rw Ow) s1 at_ now eff row
        (by change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back0 (some row)) at_ = _
            rw [hread0 at_]; simp)
        hwf (by rw [heff_v]; exact Nat.le_max_left _ _) (by rw [heff_v]; exact Nat.le_max_right _ _) h
    · simp only [hle, ↓reduceIte] at h
      have hw_gt : eff.val < row.incarnation.timers.wake.val := Nat.not_le.mp hle
      obtain ⟨row', hr', how', quiet⟩ := offerTail_none_quiet mem hRows s s1 at_ now eff row back0 hmut0
        (fun _ => le_of_eq heff_v) (hwf.ticked mem fun _ => hw_gt) h
      exact ⟨row', hr', how', fun _ => quiet⟩
  · simp only [hwfar, ↓reduceIte] at h
    have hw_far : row.incarnation.timers.wake.val = seq.FAR.val := by
      have hle : row.incarnation.timers.wake.val ≤ seq.FAR.val := by rw [seq.FAR_val]; scalar_tac
      have : ¬ row.incarnation.timers.wake.val < seq.FAR.val :=
        fun finite => hwfar (TcpLayerTier1.offerWakeActive_of_finite finite)
      omega
    obtain ⟨row', hr', how', quiet⟩ := offerTail_none_quiet mem hRows s s1 at_ now eff row back0 hmut0
      (fun _ => le_of_eq heff_v) (hwf.ticked mem (hw_far.symm ▸ ·)) h
    exact ⟨row', hr', how', fun _ => quiet⟩

end QuietHost
end TcpLayerTopTimersQuiet
