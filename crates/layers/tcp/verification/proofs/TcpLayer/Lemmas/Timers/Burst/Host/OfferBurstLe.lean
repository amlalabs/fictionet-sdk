import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Frame.Rows.Same
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Timers.Burst.Host.RetransmitTimeoutPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Lex6Le
import TcpLayer.Lemmas.Timers.Burst.Host.OfferResetMss
import TcpLayer.Lemmas.Timers.Burst.Rows.RefreshColdMaskSpec
import TcpLayer.Lemmas.Timers.Burst.Rows.TickIfNotDeferredBurstLe
import TcpLayer.Lemmas.Timers.Burst.TakeOwedBurstLt
import TcpLayer.Lemmas.Timers.Deferred.UnblockedStep
import TcpLayer.Lemmas.Timers.Progress.OfferAfterTickNoneFacts
import TcpLayer.Lemmas.Timers.Progress.OfferReplanFacts
import TcpLayer.Effect.Tcp.Offer
import TcpLayer.Effect.Tcp.OfferAfterTick
import TcpLayer.Effect.Output.Options
import TcpLayer.Lemmas.Timers.Burst.Host.PlanRowReadyOrRetry

/-! # `offer` never raises `burst`

`offerTail_burst_le`, `offer_after_tick_burst_le` and `offer_burst_le`: the plan step
of `Tcp.offer` and `Tcp.offer_after_tick` on a well-formed row never raises the row's
`burst`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopTimersBurst
open TcpLayerStepClock
  TcpLayerTopTimersBurstRows TcpLayerTopTimersBurstSent TcpLayerTopTimersProgress

open TcpLayerTopTimersDeferred (clear_deferred_spec)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersBurstHost

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
section HostBurst

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- A row whose SYN has not gone has SND.NXT at SND.UNA. -/
private theorem unsent_next_le {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)} {lwE : PoolProofs.Lawful eR eM} {clk : U64}
    {row : conn.Conn Bf Rn} (wf : BurstRowWf lwE clk row)
    (state : row.incarnation.state = .SynSent ∨ row.incarnation.state = .SynReceived)
    (unsent : row.incarnation.send.max = row.incarnation.send.iss) :
    row.incarnation.send.next.val ≤ row.incarnation.send.una.val := by
  obtain ⟨_, iss, _, _, next, _⟩ := wf.ft (by
    change HasFourTuple row.incarnation.state
    rcases state with st | st <;> rw [st] <;> trivial)
  exact next.trans ((congrArg UScalar.val unsent).le.trans iss)

/-- `offerTail` (the plan step of `Tcp.offer` and `Tcp.offer_after_tick`) on a
well-formed row never raises `burst`. -/
theorem offerTail_burst_le
    (laws : TcpStorageLaws mem)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ n : Usize) (now : U64) (o : Option Usize)
    (row : conn.Conn Bf Rn) (back0 : Option (conn.Conn Bf Rn) → Rw)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (hat : at_.val < n.val)
    (hmut0 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back0))
    (hwf1 : BurstRowWf (runsLaw laws) s.clock row)
    (h : offerTail mem s at_ (TcpLayerStepClock.clockAt now) row back0 = ok (o, s1)) :
    (RowsPlanningFlightWf laws s → RowsPlanningFlightWf laws s1) ∧
    retryBurst mem s1 ≤ retryBurst mem s ∧
    mssBudget mem s1 ≤ mssBudget mem s ∧
    s.clock.val ≤ s1.clock.val ∧
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows = ok n ∧
    (o = none → ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) ∧
    (∀ len, o = some len →
      s1.prepared = Prepared.Reset ∨
      (s1.prepared = Prepared.Row at_ ∧
        ∃ c, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows at_ = ok (some c) ∧
          PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst c s1.built len)) := by
  let hRows := laws.rows
  let lwE := runsLaw laws
  have hrow0 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row) := by
    obtain ⟨o', back', hr', hm'⟩ := hRows.1 s.rows at_
    rw [hmut0] at hm'
    obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj hm')
    exact hr'
  unfold offerTail at h
  split at h
  · obtain ⟨⟨r_rst, b1_rst⟩, hrst, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    have hrst_eq : r_rst = row.reset := by
      cases hr : row.reset <;> rw [hr] at hrst <;> exact (Prod.mk.inj (ok_inj hrst)).1.symm
    cases b1_rst with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hr1_eq : { row with reset := r_rst } = row := by rw [hrst_eq]
      rw [hr1_eq] at h
      let s_mid : Tcp M Bf Rn Rw Ow := { s with rows := back0 (some row) }
      obtain ⟨hcnt_mid, hread_mid⟩ := hRows.2.1 s.rows at_ row back0 hmut0 row
      have hcnt_m : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s_mid.rows = ok n := hcnt_mid.trans hcnt
      have hb_rst := (offer_reset_burst_and_retry_le mem hRows s_mid s1 at_ (TcpLayerStepClock.clockAt now)
        o n hcnt_m hat h).2
      obtain ⟨flightReset, hc_rst, _, hcnt_rst, hprep_rst, hoth_rst⟩ :=
        offer_reset_facts_at_with_flight mem hRows s_mid s1 at_ (TcpLayerStepClock.clockAt now) o h
      have hread_mid_eq : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s_mid.rows at_ = ok (some row) := by
        change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back0 (some row)) at_ = _
        rw [hread_mid at_]; simp
      have hothers_mid j (different : j ≠ at_) :
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s_mid.rows j =
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := by
        change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back0 (some row)) j = _
        rw [hread_mid j]; simp [different]
      have hburst_mid : retryBurst mem s_mid ≤ retryBurst mem s := by
        have previous := burst_le_of_row_update mem (s := s) (s' := s_mid)
          rfl (le_refl _) (le_refl _) hcnt hcnt_m hat hrow0 hread_mid_eq hothers_mid (rowBurstLe_refl s.clock row)
        have mss := mssBudget_update mem (s := s) (s' := s_mid) hcnt hcnt_m hat hrow0 hread_mid_eq hothers_mid
        have work := sumRows_update mem s.rows s_mid.rows (fun row => TcpLayerFlight.flightRetryWork row.flight)
          n at_ row row hcnt hcnt_m hat hrow0 hread_mid_eq hothers_mid
        exact retryBurst_le mem previous (by omega) (by unfold repairBudget; omega)
      have hmss_rst := offer_reset_mssBudget_le mem hRows s_mid s1 at_ (TcpLayerStepClock.clockAt now)
        o n hcnt_m hat h
      have hmss_mid : mssBudget mem s_mid ≤ mssBudget mem s := by
        have := mssBudget_update mem (s := s) (s' := s_mid) hcnt hcnt_m hat hrow0 hread_mid_eq hothers_mid
        omega
      refine ⟨fun keep => flightReset laws
        (TcpLayerTopFrameRows.RowsPlanningFlightWf.write_row_mut keep hmut0 rfl (keep at_ row)),
        le_trans hb_rst hburst_mid, le_trans hmss_rst hmss_mid, hc_rst, hcnt_rst.trans hcnt_m,
        fun ho j hj => ((hoth_rst ho).2.2.2.2 j hj).trans (by change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back0 _) j = _; rw [hread_mid j]; simp [hj]),
        fun len ho => Or.inl (hprep_rst len ho)⟩
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨⟨i_clk, eff2⟩, hieff, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      have hi_ge : s.clock.val ≤ i_clk.val := by
        split at hieff
        · rename_i hgt; obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hieff); have : s.clock.val < (TcpLayerStepClock.clockAt now).val := hgt; have := TcpLayerStepClock.clockAt_val now; omega
        · obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hieff); exact le_refl _
      have hr1_eq : { row with reset := r_rst } = row := by rw [hrst_eq]
      obtain ⟨⟨res, row3, b5_built⟩, hplan, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      rw [hr1_eq] at hplan
      obtain ⟨firstRank, firstMss, firstFlight⟩ :=
        plan_row_burst_and_mss _ _ _ _ eff2 s.key row row3 s.built b5_built res (unsent_next_le hwf1)
          (fun live => (hwf1.ft live).2.2.2.2.2.2.2.2.2.1) hplan
      have effective : eff2 = i_clk := by
        split at hieff <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hieff) <;> rfl
      have firstReady := plan_row_ready_or_retry _ _ _ _ lwE eff2 eff2 s.key
        row row3 s.built b5_built res (Nat.le_refl _) (burstRowWf_mono hwf1 (by rw [effective]; exact hi_ge)) hplan
      obtain ⟨⟨finalBuilt, row4, finalCode⟩, selected, h⟩ := bind_ok_inv h
      change (if res = PLAN_AGAIN then do
        let (code, next, built) ←
          plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst row3 s.key s.micros b5_built eff2
        ok (built, next, code)
      else ok (b5_built, row3, res)) = ok (finalBuilt, row4, finalCode) at selected
      simp only [uncurry_apply_pair] at h
      have finalFacts : rowBurstLe eff2 row row4 ∧ rowMssBudget row4 = rowMssBudget row ∧
          PlanRowFlightFrame row row4 ∧
          (finalCode = 1#u8 → ∀ len, output.Built.length finalBuilt = ok len →
            PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
              mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst
              mem.coreconvertAsMutSelf_RunsSliceRunInst row4 finalBuilt len) := by
        by_cases retry : res = PLAN_AGAIN
        · rw [ite_eq_left retry] at selected
          obtain ⟨⟨code, row5, retryBuilt⟩, retried, selected⟩ := bind_ok_inv selected
          simp only [uncurry_apply_pair] at selected
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (ok_inj selected)
          obtain ⟨secondRank, secondMss, secondFlight⟩ :=
            plan_row_burst_and_mss _ _ _ _ eff2 s.key row3 row4 b5_built retryBuilt finalCode
              (unsent_next_le (firstReady.1 retry)) (fun live => ((firstReady.1 retry).ft live).2.2.2.2.2.2.2.2.2.1) retried
          have secondReady := plan_row_ready_or_retry _ _ _ _ lwE eff2 eff2 s.key
            row3 row4 b5_built retryBuilt finalCode (Nat.le_refl _) (firstReady.1 retry) retried
          exact ⟨rowBurstLe_trans firstRank secondRank, secondMss.trans firstMss, firstFlight.trans secondFlight, secondReady.2⟩
        · rw [ite_eq_right retry] at selected
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (ok_inj selected)
          exact ⟨firstRank, firstMss, firstFlight, firstReady.2⟩
      obtain ⟨hrb_plan, mss_plan, flight_plan, ready⟩ := finalFacts
      obtain ⟨hcnt3, hread3⟩ := hRows.2.1 s.rows at_ row back0 hmut0 row4
      have hburst_row4 : ∀ (s_out : Tcp M Bf Rn Rw Ow),
          s_out.clock = i_clk → s_out.rows = back0 (some row4) →
          s_out.owed_len = s.owed_len → s_out.deferred_mask = s.deferred_mask →
          s_out.deferred_at = s.deferred_at →
          retryBurst mem s_out ≤ retryBurst mem s := by
        intro s_out hco hro howo hdmo hdao
        by_cases hgt : s.clock.val < i_clk.val
        · exact Nat.le_of_lt (retryBurst_lt_of_burst mem (burst_lt_of_clock_gt mem (by rw [hco]; exact hgt)))
        · have hce2 : s_out.clock = s.clock := by rw [hco]; exact UScalar.eq_of_val_eq (by omega)
          have newCount : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s_out.rows = ok n := by
            rw [hro]; exact hcnt3.trans hcnt
          have newRead : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s_out.rows at_ = ok (some row4) := by
            rw [hro, hread3 at_]; simp
          have other j (different : j ≠ at_) : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s_out.rows j =
              mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := by
            rw [hro, hread3 j]; simp [different]
          have previous := burst_le_of_row_update mem (s := s) (s' := s_out) hce2
            (by unfold L5; rw [hdmo, hdao, hce2]) (by rw [howo])
            hcnt newCount hat hrow0 newRead other (by rw [← hce2, hco, ← effective]; exact hrb_plan)
          have mss := mssBudget_update mem (s := s) (s' := s_out) hcnt newCount hat hrow0 newRead other
          have work := sumRows_update mem s.rows s_out.rows
            (fun row => TcpLayerFlight.flightRetryWork row.flight) n at_ row row4
            hcnt newCount hat hrow0 newRead other
          exact retryBurst_le mem previous (by omega) (by rw [flight_plan.flight] at work; unfold repairBudget; omega)
      have hmss_row4 : ∀ (s_out : Tcp M Bf Rn Rw Ow), s_out.rows = back0 (some row4) →
          mssBudget mem s_out ≤ mssBudget mem s := by
        intro s_out hro
        have newCount : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s_out.rows = ok n := by
          rw [hro]; exact hcnt3.trans hcnt
        have newRead : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s_out.rows at_ = ok (some row4) := by
          rw [hro, hread3 at_]; simp
        have other j (different : j ≠ at_) : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s_out.rows j = mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := by
          rw [hro, hread3 j]; simp [different]
        have mss := mssBudget_update mem (s := s) (s' := s_out) hcnt newCount hat hrow0 newRead other
        omega
      by_cases hasFrame : finalCode = 1#u8
      · simp only [hasFrame, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨len1, hlen1, h⟩ := bind_ok_inv h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
        refine ⟨fun keep => TcpLayerTopFrameRows.RowsPlanningFlightWf.write_row_mut keep
          hmut0 rfl (flight_plan.preserves_planning_flight ∘ keep at_ row),
          hburst_row4 _ rfl rfl rfl rfl rfl, hmss_row4 _ rfl, hi_ge, hcnt3.trans hcnt,
          (fun hc _ _ => by cases hc), fun len hlo => ?_⟩
        obtain rfl := Option.some.inj hlo
        refine Or.inr ⟨rfl, row4, ?_, ready hasFrame len1 hlen1⟩
        change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back0 (some row4)) at_ = _
        rw [hread3 at_]
        simp
      · have noFrame : (finalCode != 1#u8) = true := by simp [hasFrame]
        simp only [noFrame, ↓reduceIte] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
        exact ⟨fun keep => TcpLayerTopFrameRows.RowsPlanningFlightWf.write_row_mut keep
          hmut0 rfl (flight_plan.preserves_planning_flight ∘ keep at_ row),
          hburst_row4 _ rfl rfl rfl rfl rfl, hmss_row4 _ rfl, hi_ge, hcnt3.trans hcnt,
          fun _ j hj => by
            change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back0 (some row4)) j = _
            rw [hread3 j]
            simp [hj],
          fun _ hc => by cases hc⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
    obtain ⟨hcnt1, hread1⟩ := hRows.2.1 s.rows at_ row back0 hmut0 row
    have newRead : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back0 (some row)) at_ = ok (some row) := by
      rw [hread1 at_]; simp
    have other j (different : j ≠ at_) : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back0 (some row)) j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := by
      rw [hread1 j]; simp [different]
    have hb_le : retryBurst mem { s with rows := back0 (some row) } ≤ retryBurst mem s := by
      have previous := burst_le_of_row_update mem (s := s) (s' := { s with rows := back0 (some row) })
        rfl (le_refl _) (le_refl _) hcnt (hcnt1.trans hcnt) hat hrow0 newRead other (rowBurstLe_refl s.clock row)
      have mss := mssBudget_update mem (s := s) (s' := { s with rows := back0 (some row) })
        hcnt (hcnt1.trans hcnt) hat hrow0 newRead other
      have work := sumRows_update mem s.rows (back0 (some row)) (fun row => TcpLayerFlight.flightRetryWork row.flight)
        n at_ row row hcnt (hcnt1.trans hcnt) hat hrow0 newRead other
      exact retryBurst_le mem previous (by omega) (by unfold repairBudget; dsimp; omega)
    have hm_le : mssBudget mem { s with rows := back0 (some row) } ≤ mssBudget mem s := by
      have mss := mssBudget_update mem (s := s) (s' := { s with rows := back0 (some row) })
        hcnt (hcnt1.trans hcnt) hat hrow0 newRead other
      omega
    exact ⟨fun keep => TcpLayerTopFrameRows.RowsPlanningFlightWf.write_row_mut keep
      hmut0 rfl (keep at_ row), hb_le, hm_le, le_refl _, hcnt1.trans hcnt,
      fun _ j hj => by change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back0 (some row)) j = _; rw [hread1 j]; simp [hj],
      fun _ hc => by cases hc⟩

/-- The retransmission timeout of a well-formed row is at least one second. -/
theorem rto_floor {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)} {lwE : PoolProofs.Lawful eR eM} {clk : U64}
    {row : conn.Conn Bf Rn} (wf : BurstRowWf lwE clk row) (live : HasFourTuple row.state) :
    1000 ≤ row.incarnation.rtt.rto.val :=
  (wf.ft live).2.2.2.2.2.2.2.2.2.1

/-- A row whose deadline is due has a connection's four names. -/
theorem fourTuple_of_wakeActive {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)} {lwE : PoolProofs.Lawful eR eM} {clk : U64}
    {row : conn.Conn Bf Rn} (wf : BurstRowWf lwE clk row) (active : TcpLayerTier1.offerWakeActive row = true) :
    HasFourTuple row.state := by
    rcases TcpLayerTier1.offerWakeActive_iff.mp active with finite | ⟨state, _⟩
    · by_contra absent
      have far : row.timers.wake = seq.FAR := by
        cases hs : row.state <;> simp [HasFourTuple, hs] at absent
        · exact wf.closed_wake hs
        · exact wf.listen_wake hs
      exact (lt_irrefl seq.FAR) (far ▸ finite)
    · rcases state with timeWait | finWait2
      · rw [show row.state = .TimeWait from timeWait]; trivial
      · rw [show row.state = .FinWait2 from finWait2]; trivial

/-- The tick leaves a due row well-formed, and at the host's clock the row's burst is not raised. -/
theorem tick_row_burst {iR : core.convert.AsRef Bf (Slice U8)} {iM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {clk eff : U64} {row row1 : conn.Conn Bf Rn} {reported advised : Bool}
    (hwf : BurstRowWf lwE clk row) (heff : clk.val ≤ eff.val)
    (hwake : TcpLayerTier1.offerWakeActive row = true)
    (htk : tick_if_not_deferred iR iM eR eM row eff = ok ((reported, advised), row1)) :
    BurstRowWf lwE eff row1 ∧ (eff = clk → rowBurstLe clk row row1) ∧
      rowMssBudget row1 ≤ rowMssBudget row ∧
      TcpLayerFlight.flightRetryWork row1.flight ≤ TcpLayerFlight.flightRetryWork row.flight ∧
      (PlanningFlightWf lwE row → PlanningFlightWf lwE row1) := by
  by_cases hnd : TcpEffect.TickRuns row eff
  · have hto := (tick_if_not_deferred_ticked _ _ _ _ eff row row1 _ hnd htk).1
    have hft := fourTuple_of_wakeActive hwf hwake
    obtain ⟨tickWf, mss, work, flight⟩ := tick_preserves_ft_wf _ _ _ _ lwE clk eff row row1 hwf hft heff hto
    refine ⟨tickWf, (fun hce => ?_), mss, work, flight⟩
    obtain ⟨_, _, _, _, ordered, _, _, hcfg, hbnd, floor, hmin, hka_le, hidle, _, _⟩ := hwf.ft hft
    rw [hce] at htk
    exact tick_if_not_deferred_burst_le _ _ _ _ clk row row1 _ hft hka_le hidle
      (fun runs => unanswered_of_timeout hwf.idle_exact.2 runs) hcfg hbnd hmin (hwf.rto_cap hft) floor ordered htk
  · obtain ⟨_, rfl⟩ := tick_if_not_deferred_deferred _ _ _ _ eff row row1 _ hnd htk
    exact ⟨burstRowWf_mono hwf heff, (fun _ => rowBurstLe_refl _ _), le_refl _, le_refl _, id⟩

/-- `Tcp.offer_after_tick` on a well-formed row that is due never raises `burst`: the tick
either moves the clock forward or never raises the row's burst, and the plan step after it
is `offerTail`. -/
theorem offer_after_tick_burst_le
    (laws : TcpStorageLaws mem)
    (s0 s1 : Tcp M Bf Rn Rw Ow) (at_ n : Usize) (now eff : U64) (o : Option Usize)
    (row : conn.Conn Bf Rn)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s0.rows = ok n)
    (hat : at_.val < n.val)
    (hrow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s0.rows at_ = ok (some row))
    (hwf : BurstRowWf (runsLaw laws) s0.clock row)
    (heff : s0.clock.val ≤ eff.val)
    (hwake : TcpLayerTier1.offerWakeActive row = true)
    (h : Tcp.offer_after_tick mem s0 at_ (TcpLayerStepClock.clockAt now) eff = ok (o, s1)) :
    (RowsPlanningFlightWf laws s0 → RowsPlanningFlightWf laws s1) ∧
    retryBurst mem s1 ≤ retryBurst mem s0 ∧
    mssBudget mem s1 ≤ mssBudget mem s0 ∧
    s0.clock.val ≤ s1.clock.val ∧
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows = ok n ∧
    (o = none → ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s0.rows j) ∧
    (∀ len, o = some len →
      s1.prepared = Prepared.Reset ∨
      (s1.prepared = Prepared.Row at_ ∧
        ∃ c, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows at_ = ok (some c) ∧
          PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst c s1.built len)) := by
  let hRows := laws.rows
  let lwE := runsLaw laws
  obtain ⟨o0, back0, hrow0, hmut0⟩ := hRows.1 s0.rows at_
  rw [hrow] at hrow0; obtain rfl := ok_inj hrow0
  have h0 := h
  simp only [TcpEffect.Tcp.offer_after_tick_eq] at h0
  rw [hmut0, bind_ok] at h0; simp only [uncurry_apply_pair] at h0
  obtain ⟨⟨⟨reported, advised⟩, row1⟩, htk, -⟩ := bind_ok_inv h0
  rw [TcpLayerTopTimersProgress.offer_after_tick_tail mem s0 at_ _ eff _ row1 back0 reported advised
    hmut0 htk] at h
  set self1 := TcpLayerTopTimersProgress.afterTick s0 back0 row1 reported advised eff
  obtain ⟨tickWf, tickRank, tickMss, tickWork, tickFlight⟩ :=
    tick_row_burst hwf heff hwake htk
  obtain ⟨hcnt_t, hread_t⟩ := hRows.2.1 s0.rows at_ row back0 hmut0 row1
  have hat_t : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back0 (some row1)) at_ = ok (some row1) := by
    rw [hread_t at_]; simp
  have hoth_t : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back0 (some row1)) j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s0.rows j := fun j hj => by
    rw [hread_t j]; simp [hj]
  have hself : self1.clock = eff ∧ self1.owed_len = s0.owed_len ∧
      self1.deferred_mask = s0.deferred_mask ∧ self1.deferred_at = s0.deferred_at ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count self1.rows = ok n ∧
      (∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row self1.rows j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s0.rows j) ∧
      ∃ row2, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row self1.rows at_ = ok (some row2) ∧
        BurstRowWf lwE eff row2 ∧ (eff = s0.clock → rowBurstLe s0.clock row row2) ∧
        rowMssBudget row2 ≤ rowMssBudget row ∧
        TcpLayerFlight.flightRetryWork row2.flight ≤ TcpLayerFlight.flightRetryWork row.flight := by
    exact ⟨rfl, rfl, rfl, rfl, hcnt_t.trans hcnt, hoth_t, row1, hat_t, tickWf, tickRank, tickMss, tickWork⟩
  obtain ⟨hclk1, hown1, hdm1, hda1, hc1, hoth1, row2, hr2, hwf2, hrb2, mss2, work2⟩ := hself
  obtain ⟨o2, back2, hrow2, hmut2⟩ := hRows.1 self1.rows at_
  rw [hmut2, bind_ok] at h; simp only [uncurry_apply_pair] at h
  rw [hr2] at hrow2; obtain rfl := ok_inj hrow2
  have hwf2' : BurstRowWf lwE self1.clock row2 := by rw [hclk1]; exact hwf2
  obtain ⟨keepsFlight, hb, hm, hcl, hcn, hoth, hsome⟩ :=
    offerTail_burst_le mem laws self1 s1 at_ n now o row2 back2 hc1 hat hmut2 hwf2' h
  have hm1 : mssBudget mem self1 ≤ mssBudget mem s0 := by
    have reads := mssBudget_update mem (s := s0) (s' := self1) hcnt hc1 hat hrow hr2 hoth1
    omega
  have hb1 : retryBurst mem self1 ≤ retryBurst mem s0 := by
    by_cases hgt : s0.clock.val < eff.val
    · exact Nat.le_of_lt (retryBurst_lt_of_burst mem (burst_lt_of_clock_gt mem (by rw [hclk1]; exact hgt)))
    · have hce : eff = s0.clock := UScalar.eq_of_val_eq (by omega)
      have previous := burst_le_of_row_update mem (s := s0) (s' := self1) (by rw [hclk1, hce])
        (by unfold L5; rw [hdm1, hda1, hclk1, hce]) (by rw [hown1]) hcnt hc1 hat hrow hr2 hoth1 (hrb2 hce)
      have reads := mssBudget_update mem (s := s0) (s' := self1) hcnt hc1 hat hrow hr2 hoth1
      have work := sumRows_update mem s0.rows self1.rows
        (fun row => TcpLayerFlight.flightRetryWork row.flight) n at_ row row2 hcnt hc1 hat hrow hr2 hoth1
      exact retryBurst_le mem previous (by omega) (by unfold repairBudget; omega)
  have afterTickFlight (keep : RowsPlanningFlightWf laws s0) : RowsPlanningFlightWf laws self1 := by
    exact TcpLayerTopFrameRows.RowsPlanningFlightWf.write_row_mut keep hmut0 rfl
      (tickFlight ∘ keep at_ row)
  exact ⟨keepsFlight ∘ afterTickFlight,
    le_trans hb hb1, le_trans hm hm1, by rw [hclk1] at hcl; omega, hcn,
    fun ho j hj => (hoth ho j hj).trans (hoth1 j hj), hsome⟩

theorem offer_burst_le
    (laws : TcpStorageLaws mem)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ n : Usize) (now : U64) (o : Option Usize)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (hat : at_.val < n.val)
    (hwf_at : ∀ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row) →
      BurstRowWf (runsLaw laws) s.clock row)
    (h : Tcp.offer mem s at_ (TcpLayerStepClock.clockAt now) = ok (o, s1)) :
    (RowsPlanningFlightWf laws s → RowsPlanningFlightWf laws s1) ∧
    retryBurst mem s1 ≤ retryBurst mem s ∧
    mssBudget mem s1 ≤ mssBudget mem s ∧
    s.clock.val ≤ s1.clock.val ∧
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows = ok n ∧
    (o = none → ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) ∧
    (∀ len, o = some len →
      s1.prepared = Prepared.Reset ∨
      (s1.prepared = Prepared.Row at_ ∧
        ∃ c, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows at_ = ok (some c) ∧
          PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst c s1.built len)) := by
  let hRows := laws.rows
  simp only [TcpEffect.Tcp.offer_eq] at h
  obtain ⟨o0, back0, hrow0, hmut0⟩ := hRows.1 s.rows at_
  rw [hmut0, bind_ok] at h; simp only [uncurry_apply_pair] at h
  cases o0 with
  | none =>
    have hbn := hRows.2.2.2 s.rows at_ back0 hmut0
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
    have hseq : { s with rows := back0 none } = s := by rw [hbn]
    rw [hseq]
    exact ⟨fun keep => keep, le_refl _, le_refl _, le_refl _, hcnt, fun _ _ _ => rfl,
      fun _ hc => by cases hc⟩
  | some row =>
    have hwf := hwf_at row hrow0
    by_cases hwfar : TcpLayerTier1.offerWakeActive row = true
    · simp only [hwfar, ↓reduceIte] at h
      obtain ⟨eff, heff, h⟩ := bind_ok_inv h
      have heff_ge : s.clock.val ≤ eff.val := by
        split at heff
        · obtain rfl := ok_inj heff; exact le_refl _
        · rename_i hge; obtain rfl := ok_inj heff; have : ¬ (TcpLayerStepClock.clockAt now).val < s.clock.val := hge; have := TcpLayerStepClock.clockAt_val now; omega
      by_cases hle : row.timers.wake <= eff
      · simp only [hle, ↓reduceIte] at h
        obtain ⟨hc0, hread0⟩ := hRows.2.1 s.rows at_ row back0 hmut0 row
        let s0 : Tcp M Bf Rn Rw Ow := { s with rows := back0 (some row) }
        have hcnt0 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s0.rows = ok n := hc0.trans hcnt
        have hrow_s0 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s0.rows at_ = ok (some row) := by
          change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back0 (some row)) at_ = _
          rw [hread0 at_]; simp
        have hoth0 : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s0.rows j =
            mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := fun j hj => by
          change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back0 (some row)) j = _
          rw [hread0 j]; simp [hj]
        have hb0 : retryBurst mem s0 ≤ retryBurst mem s := by
          have previous := burst_le_of_row_update mem (s := s) (s' := s0) rfl (le_refl _) (le_refl _) hcnt hcnt0 hat
            hrow0 hrow_s0 hoth0 (rowBurstLe_refl s.clock row)
          have mss := mssBudget_update mem (s := s) (s' := s0) hcnt hcnt0 hat hrow0 hrow_s0 hoth0
          have work := sumRows_update mem s.rows s0.rows (fun row => TcpLayerFlight.flightRetryWork row.flight)
            n at_ row row hcnt hcnt0 hat hrow0 hrow_s0 hoth0
          exact retryBurst_le mem previous (by omega) (by unfold repairBudget; omega)
        have hm0 : mssBudget mem s0 ≤ mssBudget mem s := by
          have mss := mssBudget_update mem (s := s) (s' := s0) hcnt hcnt0 hat hrow0 hrow_s0 hoth0
          omega
        obtain ⟨keepsFlight, bound, mssB, clock, count, other, chosen⟩ :=
          offer_after_tick_burst_le mem laws s0 s1 at_ n now eff o row
            hcnt0 hat hrow_s0 hwf heff_ge hwfar h
        exact ⟨fun keep => keepsFlight
          (TcpLayerTopFrameRows.RowsPlanningFlightWf.write_row_mut keep hmut0 rfl (keep at_ row)),
          le_trans bound hb0, le_trans mssB hm0, clock, count, fun ho j hj => (other ho j hj).trans (hoth0 j hj), chosen⟩
      · simp only [hle, ↓reduceIte] at h
        exact offerTail_burst_le mem laws s s1 at_ n now o row back0 hcnt hat hmut0 hwf h
    · simp only [hwfar, ↓reduceIte] at h
      exact offerTail_burst_le mem laws s s1 at_ n now o row back0 hcnt hat hmut0 hwf h

end HostBurst

end TcpLayerTopTimersBurstHost
