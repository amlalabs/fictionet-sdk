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
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Lemmas.Handshake.Icmp.Specs.PathMtu.PathMtuSpec
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Burst.ClearDeferredBurstLt
import TcpLayer.Lemmas.Timers.Burst.Host.RetransmitTimeoutPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Lex6Le
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.Facts
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Facts.SentCursorTimeout
import TcpLayer.Lemmas.Timers.Burst.TakeOwedBurstLt
import TcpLayer.Lemmas.Timers.Deferred.UnblockedStep
import TcpLayer.Lemmas.Timers.Deferred.WalkRowColdMaskSound
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Row.IdleDueTrueRfc
import TcpLayer.Lemmas.Timers.Tick.Rto

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopTimersBurst
open TcpLayerStepClock
  TcpLayerTopTimersBurstRows TcpLayerTopTimersBurstSent TcpLayerTopTimersProgress
open TcpLayerTopTimersWake (far_val)
open TcpLayerTopTimersDeferred (clear_deferred_spec)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec min64_val)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersBurstHost

theorem tick_preserves_ft_wf {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lwE : PoolProofs.Lawful eR eM) (clk now : U64) (row row' : conn.Conn B E)
    (hwf : BurstRowWf lwE clk row)
    (hclk_le : clk.val ≤ now.val)
    (h : output.Conn.tick iR iM eR eM row now = ok row') :
    BurstRowWf lwE now row' ∧ rowMssBudget row' ≤ rowMssBudget row := by
  have hwf_now := burstRowWf_mono hwf hclk_le
  by_cases hft : HasFourTuple row.state
  swap
  · have hcl_or_li : row.state = .Closed ∨ row.state = .Listen := by
      cases hs : row.state <;> simp [HasFourTuple, hs] at hft ⊢
    have hwake : row.timers.wake = seq.FAR := by
      rcases hcl_or_li with h1 | h1
      · exact hwf_now.closed_wake h1
      · exact hwf_now.listen_wake h1
    unfold output.Conn.tick at h
    obtain ⟨i0, hi0, h⟩ := bind_ok_inv h
    have hi0_le : i0.val ≤ now.val := by
      split at hi0 <;> obtain rfl := ok_inj hi0 <;> first | exact le_refl _ | exact hwf_now.now_le
    obtain ⟨tw_due, htw, h⟩ := bind_ok_inv h
    have htw_f : tw_due = false := by
      obtain ⟨b, run, due⟩ := TcpLayerTopTimersTickRow.time_wait_due_spec iR iM eR eM { row with now := i0 } now
      rw [run] at htw
      obtain rfl := ok_inj htw
      cases b
      · rfl
      · have tw := (due.1 rfl).1
        change row.state = .TimeWait at tw
        rcases hcl_or_li with inactive | inactive <;> rw [inactive] at tw <;> cases tw
    obtain ⟨bw, hbw, h⟩ := bind_ok_inv h
    have hbw_f : bw = false := by
      unfold seq.reached at hbw; rw [hwake] at hbw
      have := ok_inj hbw; simp at this; exact this
    subst htw_f; subst hbw_f
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain rfl := ok_inj h
    exact ⟨⟨hwf_now.ka_ms_ok, hwf_now.ut_ms_ok, hwf_now.idle_off_iff, hwf_now.idle_off_ka,
      hwf_now.closed_wake, hwf_now.listen_wake, hwf_now.reopen_tw, hwf_now.idle_exact, hwf_now.ft, hi0_le, hwf_now.rto_cap⟩, le_refl _⟩
  have hclose_wf : ∀ {c1 c2}, arrive.Conn.close_row iR iM eR eM c1 = ok c2 →
      c1.keep_alive_ms = row.keep_alive_ms → c1.user_timeout_ms = row.user_timeout_ms →
      c1.idle = row.idle → c1.now.val ≤ now.val →
      BurstRowWf lwE now c2 ∧ rowMssBudget c2 ≤ rowMssBudget row := by
    intro c1 c2 hcl hka1 hut1 hid1 hnow1
    obtain ⟨_, closed, _, run, shape, _, noneSaved, _, _⟩ :=
      TcpLayerTopTimersTickRow.close_row_spec iR iM eR eM c1
    rw [run] at hcl
    obtain rfl := ok_inj hcl
    rw [shape]
    refine ⟨stopped_burst_wf (Or.inl rfl) rfl rfl rfl ?_ hnow1, ?_⟩
    · change c1.idle = .Off ↔ c1.keep_alive_ms = seq.FAR ∧ c1.user_timeout_ms = seq.FAR
      rw [hid1, hka1, hut1]
      exact hwf_now.idle_off_iff
    · simp [rowMssBudget, noneSaved]
  have hbody : ∀ i_now (tw_due : Bool), i_now.val ≤ now.val →
      (if tw_due = true then
        arrive.Conn.close_row iR iM eR eM
          { row with owes := true, now := i_now, reports := { row.reports with close := conn.CloseReport.Normal, pending := true } }
      else do
        let (b1, self1) ← alive.Conn.idle_due iR iM eR eM { row with owes := true, now := i_now } now
        if b1 then ok self1
        else do
          let b2 ← seq.reached self1.timers.retransmit now
          let self2 ← if b2 then
              if (decide (self1.incarnation.send.max = self1.incarnation.send.una) &&
                  self1.incarnation.ecn.timer_hold) = true then
                TcpLayerTopTimersTickRto.tickEcnReleaseNative iR iM eR eM self1 now
              else output.Conn.retransmit_timeout iR iM eR eM self1 now
            else ok self1
          let b3 ← seq.reached self2.timers.ack now
          let (b4, i1) ← if b3 then ok (true, seq.FAR) else ok (self2.ack_owed, self2.timers.ack)
          let b5 ← seq.reached self2.timers.persist now
          let i2 ← conn.Conn.unsent iR iM eR eM { self2 with incarnation.ack_owed := b4, incarnation.timers.ack := i1 }
          let (s, b6) ← match self2.state with
            | conn.State.Closed => ok (conn.State.Closed, false)
            | conn.State.Listen => ok (conn.State.Listen, false)
            | conn.State.SynSent => ok (conn.State.SynSent, true)
            | conn.State.SynReceived => ok (conn.State.SynReceived, true)
            | conn.State.Established => ok (conn.State.Established, false)
            | conn.State.FinWait1 => ok (conn.State.FinWait1, false)
            | conn.State.FinWait2 => ok (conn.State.FinWait2, false)
            | conn.State.CloseWait => ok (conn.State.CloseWait, false)
            | conn.State.Closing => ok (conn.State.Closing, false)
            | conn.State.LastAck => ok (conn.State.LastAck, false)
            | conn.State.TimeWait => ok (conn.State.TimeWait, false)
          let i3 ← if b5 && (((i2 = 0#u64) || (self2.send.max != self2.send.una)) || b6)
            then ok seq.FAR else ok self2.timers.persist
          let t ← conn.Timers.settle { self2.timers with persist := i3, ack := i1 }
          ok { self2 with incarnation.state := s, incarnation.ack_owed := b4, incarnation.timers := t }) = ok row' →
      BurstRowWf lwE now row' ∧ rowMssBudget row' ≤ rowMssBudget row := by
    intro i_now tw_due hi hb
    cases tw_due with
    | true => simp only [↓reduceIte] at hb; exact hclose_wf hb rfl rfl rfl hi
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hb
      obtain ⟨⟨b1, self1⟩, hidle_due, hb⟩ := bind_ok_inv hb; simp only [uncurry_apply_pair] at hb
      have hwf_row0 : BurstRowWf lwE now { row with owes := true, now := i_now } :=
        ⟨hwf_now.ka_ms_ok, hwf_now.ut_ms_ok, hwf_now.idle_off_iff, hwf_now.idle_off_ka,
          hwf_now.closed_wake, hwf_now.listen_wake, hwf_now.reopen_tw, hwf_now.idle_exact, hwf_now.ft, hi, hwf_now.rto_cap⟩
      obtain ⟨hwf1, hft1, mss1⟩ := idle_due_preserves_wf iR iM eR eM lwE now _ self1 b1 hwf_row0 hft hidle_due
      cases b1 with
      | true => simp only [↓reduceIte] at hb; obtain rfl := ok_inj hb; exact ⟨hwf1, mss1⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hb
        have hft1' := hft1 rfl
        obtain ⟨b2, _, hb⟩ := bind_ok_inv hb
        obtain ⟨self2, hself2, hb⟩ := bind_ok_inv hb
        have hwf2_all : BurstRowWf lwE now self2 ∧
            ((self2.state = .Closed ∨ self2.state = .Listen) → self2.timers = conn.Timers.NONE) ∧
            rowMssBudget self2 ≤ rowMssBudget self1 := by
          cases b2 with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hself2; obtain rfl := ok_inj hself2
            exact ⟨hwf1, (by rintro (hcl | hli) <;> simp [HasFourTuple, *] at hft1'), le_refl _⟩
          | true =>
            simp only [↓reduceIte] at hself2
            split at hself2
            swap
            · rename_i noHold
              refine retransmit_timeout_preserves_wf iR iM eR eM lwE now self1 self2 hwf1 hft1' ?_ hself2
              intro empty
              apply Bool.eq_false_iff.mpr
              simpa only [empty, decide_true, Bool.true_and] using noHold
            · rw [TcpLayerTopTimersTickRto.tickEcnRelease_native_eq] at hself2
              have refreshed {deadline : U64} {ecn : conn.EcnState} {ready : conn.Conn B E}
                  (refresh : conn.Conn.refresh_cold_mask iR iM eR eM
                    { self1 with
                      incarnation.timers.retransmit := deadline
                      incarnation.ecn := ecn } = ok ready) :
                  BurstRowWf lwE now ready ∧ HasFourTuple ready.state ∧
                    rowMssBudget ready = rowMssBudget self1 := by
                obtain ⟨hm_eq, hcm2⟩ := refresh_cold_mask_coldTx iR iM eR eM _ ready refresh
                obtain ⟨_, a2, a2', a3, a4, a4', a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := hwf1.ft hft1'
                refine ⟨⟨by rw [hm_eq]; exact hwf1.ka_ms_ok,
                  by rw [hm_eq]; exact hwf1.ut_ms_ok,
                  by rw [hm_eq]; exact hwf1.idle_off_iff,
                  fun hi => by rw [hm_eq]; exact hwf1.idle_off_ka (by rw [hm_eq] at hi; exact hi),
                  fun hcl => by rw [hm_eq] at hcl; change self1.state = .Closed at hcl; simp [HasFourTuple, hcl] at hft1',
                  fun hli => by rw [hm_eq] at hli; change self1.state = .Listen at hli; simp [HasFourTuple, hli] at hft1',
                  fun hsr hftw hact => by
                    rw [hm_eq] at hsr hftw hact
                    exact hwf1.reopen_tw hsr hftw hact,
                  ⟨by rw [hm_eq]; exact hwf1.idle_exact.1,
                   fun hi => by rw [hm_eq] at hi ⊢; exact hwf1.idle_exact.2.1 hi,
                   fun hi => by
                     have h1 := hwf1.idle_exact.2.2 (by rw [hm_eq] at hi; exact hi)
                     rw [hm_eq]; exact h1⟩,
                  fun _ => ⟨hcm2, by rw [hm_eq]; exact a2, by rw [hm_eq]; exact a2',
                    by rw [hm_eq]; exact a3, by rw [hm_eq]; exact a4, by rw [hm_eq]; exact a4',
                    by rw [hm_eq]; exact a5, by rw [hm_eq]; exact a6, by rw [hm_eq]; exact a7,
                    by rw [hm_eq]; exact a8, by rw [hm_eq]; exact a9,
                    by rw [hm_eq]; exact a10, by rw [hm_eq]; exact a11,
                    by rw [hm_eq]; exact a12, by rw [hm_eq]; exact a13⟩,
                    by rw [hm_eq]; exact hwf1.now_le,
                    by rw [hm_eq]; exact hwf1.rto_cap⟩,
                  by rw [hm_eq]; exact hft1', by rw [hm_eq]; rfl⟩
              have keptResult {ready : conn.Conn B E} (wf : BurstRowWf lwE now ready)
                  (four : HasFourTuple ready.state) (budget : rowMssBudget ready = rowMssBudget self1) :
                  BurstRowWf lwE now ready ∧
                    ((ready.state = .Closed ∨ ready.state = .Listen) → ready.timers = conn.Timers.NONE) ∧
                    rowMssBudget ready ≤ rowMssBudget self1 :=
                ⟨wf, (by rintro (hcl | hli) <;> simp [HasFourTuple, *] at four), budget.le⟩
              cases marker : self1.retrans.first_handoff with
              | None =>
                rw [TcpLayerTopTimersTickRto.tickEcnRelease_no_handoff iR iM eR eM self1 now marker] at hself2
                obtain ⟨wf, four, budget⟩ := refreshed hself2
                exact keptResult wf four budget
              | Deferred =>
                obtain ⟨mask, deadline, _, refresh, selection⟩ :=
                  TcpLayerTopTimersTickRto.tickEcnRelease_deferred_step iR iM eR eM self1 now marker
                rw [selection] at hself2
                obtain ⟨wf, four, budget⟩ := refreshed refresh
                split at hself2
                · obtain ⟨resultWf, stopped, decreases⟩ :=
                    retransmit_timeout_preserves_wf iR iM eR eM lwE now _ self2 wf four
                      (fun _ => TcpLayerTopTimersTickRto.deferredReleaseEcn_hold_cleared self1 deadline now)
                      hself2
                  exact ⟨resultWf, stopped, decreases.trans budget.le⟩
                · obtain rfl := ok_inj hself2
                  exact keptResult wf four budget
        obtain ⟨hwf2, hcl2_none, mss2⟩ := hwf2_all
        obtain ⟨b3, _, hb⟩ := bind_ok_inv hb
        obtain ⟨⟨b4, i1⟩, hi1_eq, hb⟩ := bind_ok_inv hb; simp only [uncurry_apply_pair] at hb
        obtain ⟨b5, _, hb⟩ := bind_ok_inv hb
        obtain ⟨i2, _, hb⟩ := bind_ok_inv hb
        obtain ⟨⟨s, b6⟩, hss2, hb⟩ := bind_ok_inv hb; simp only [uncurry_apply_pair] at hb
        have hs2_eq : s = self2.state := by
          cases hst : self2.state <;> rw [hst] at hss2 <;> exact (Prod.mk.inj (ok_inj hss2)).1.symm
        obtain ⟨i3, hi3_eq, hb⟩ := bind_ok_inv hb
        obtain ⟨t, ht, hb⟩ := bind_ok_inv hb
        obtain rfl := ok_inj hb
        have ht_ret : t.retransmit = self2.timers.retransmit := by
          unfold conn.Timers.settle at ht
          obtain ⟨_, _, ht⟩ := bind_ok_inv ht
          obtain ⟨_, _, ht⟩ := bind_ok_inv ht
          obtain ⟨_, _, ht⟩ := bind_ok_inv ht
          obtain ⟨_, _, ht⟩ := bind_ok_inv ht
          obtain rfl := ok_inj ht
          rfl
        have ht_id : t.idle = self2.timers.idle := by
          unfold conn.Timers.settle at ht
          obtain ⟨_, _, ht⟩ := bind_ok_inv ht
          obtain ⟨_, _, ht⟩ := bind_ok_inv ht
          obtain ⟨_, _, ht⟩ := bind_ok_inv ht
          obtain ⟨_, _, ht⟩ := bind_ok_inv ht
          obtain rfl := ok_inj ht; rfl
        have hcl_wake : (self2.state = .Closed ∨ self2.state = .Listen) → t.wake = seq.FAR := by
          intro hcl
          have hnone := hcl2_none hcl
          have hi1_far : i1 = seq.FAR := by
            split at hi1_eq
            · exact (Prod.mk.inj (ok_inj hi1_eq)).2.symm
            · rw [(Prod.mk.inj (ok_inj hi1_eq)).2.symm, hnone]; unfold conn.Timers.NONE; rfl
          have hi3_far : i3 = seq.FAR := by
            split at hi3_eq
            · exact (ok_inj hi3_eq).symm
            · rw [(ok_inj hi3_eq).symm, hnone]; unfold conn.Timers.NONE; rfl
          unfold conn.Timers.settle at ht
          rw [hnone, hi1_far, hi3_far] at ht
          obtain ⟨_, h1, ht⟩ := bind_ok_inv ht
          obtain ⟨_, h2, ht⟩ := bind_ok_inv ht
          obtain ⟨_, h3, ht⟩ := bind_ok_inv ht
          obtain ⟨_, h4, ht⟩ := bind_ok_inv ht
          obtain rfl := ok_inj ht
          have m1 := min64_val h1; have m2 := min64_val h2
          have m3 := min64_val h3; have m4 := min64_val h4
          apply UScalar.eq_of_val_eq; simp [conn.Timers.NONE] at m1 m2 m3 m4 ⊢; omega
        refine ⟨⟨fun hft2 hnt => hwf2.ka_ms_ok (hs2_eq ▸ hft2) (hs2_eq ▸ hnt),
          fun hft2 hnt => hwf2.ut_ms_ok (hs2_eq ▸ hft2) (hs2_eq ▸ hnt),
          hwf2.idle_off_iff, hwf2.idle_off_ka,
          fun hcl => hcl_wake (Or.inl (hs2_eq ▸ hcl)),
          fun hli => hcl_wake (Or.inr (hs2_eq ▸ hli)),
          fun hsr hftw hact => hwf2.reopen_tw (hs2_eq ▸ hsr) hftw hact,
          ⟨by rw [ht_id]; exact hwf2.idle_exact.1, hwf2.idle_exact.2.1,
           fun hi => by
             have h1 := hwf2.idle_exact.2.2 hi
             exact ⟨by unfold keepAliveDeadline; dsimp only; rw [hs2_eq]; exact h1.1,
                    by unfold userTimeoutDeadline; dsimp only; rw [hs2_eq]; exact h1.2⟩⟩,
          fun hft2 => by
            have hft2' : HasFourTuple self2.state := hs2_eq ▸ hft2
            obtain ⟨a1, a2, a2', a3, a4, a4', a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := hwf2.ft hft2'
            exact ⟨by intro hct; exact a1 (by unfold coldTx at hct ⊢; dsimp only at hct; rw [hs2_eq] at hct; exact hct),
              a2, a2', fun hns => a3 (by rw [← hs2_eq]; exact hns), a4, a4', a5, a6, a7, a8, a9, a10,
              ⟨by rw [ht_id]; exact a11.1, by unfold kaDeadline; rw [hs2_eq]; exact a11.2.1,
               by unfold utDeadline; rw [hs2_eq]; exact a11.2.2.1, fun hnt ho => a11.2.2.2 (by change s ≠ .TimeWait at hnt; simpa only [hs2_eq, conn.Conn.state] using hnt) ho⟩,
              a12, fun hns hl => a13 (by rw [← hs2_eq]; exact hns) hl⟩,
          hwf2.now_le, (fun hft2 => hwf2.rto_cap (hs2_eq ▸ hft2))⟩, ?_⟩
        have same := rowMssBudget_eq (before := self2) (after :=
          { self2 with incarnation.state := s, incarnation.ack_owed := b4, incarnation.timers := t })
          hs2_eq rfl rfl
        rw [same]
        exact mss2.trans mss1
  unfold output.Conn.tick at h
  obtain ⟨i_now, hi_now, h⟩ := bind_ok_inv h
  have hi_le : i_now.val ≤ now.val := by
    split at hi_now <;> obtain rfl := ok_inj hi_now <;> first | exact le_refl _ | exact hwf_now.now_le
  obtain ⟨tw_due, _, h⟩ := bind_ok_inv h
  obtain ⟨bw, _, h⟩ := bind_ok_inv h
  cases bw with
  | true =>
    simp only [↓reduceIte] at h
    exact hbody i_now tw_due hi_le h
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases tw_due with
    | true => simp only [↓reduceIte] at h; exact hbody i_now true hi_le h
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain rfl := ok_inj h
      exact ⟨⟨hwf_now.ka_ms_ok, hwf_now.ut_ms_ok, hwf_now.idle_off_iff, hwf_now.idle_off_ka,
        hwf_now.closed_wake, hwf_now.listen_wake, hwf_now.reopen_tw, hwf_now.idle_exact, hwf_now.ft, hi_le, hwf_now.rto_cap⟩, le_refl _⟩

/-- A resized refusal keeps the send and retransmit state available for a retry.
A terminal refusal runs the same logical send bookkeeping as before. -/
private theorem too_large_prepared_row {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow}
    (storage : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    {s after : Tcp M Bf Rn Rw Ow} {i len : Usize} {old : conn.Conn Bf Rn} {now : U64} {pmtu : U32}
    (selected : s.prepared = .Row i) (present : SlotSome mem s i old)
    (ready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst old s.built len)
    (run : Tcp.too_large_chosen mem s now pmtu = ok after) :
    retryBurst mem after < retryBurst mem s ∧
    ((∃ row, SlotSome mem after i row ∧ row.agreed.send_mss.val < old.agreed.send_mss.val ∧
      row.send = old.send ∧ row.rtt = old.rtt ∧ row.timers = old.timers ∧
      row.send_cold.timer_resent_end = old.send_cold.timer_resent_end ∧ after.prepared = .Nothing) ∨
     ((0 < s.built.plan.text.val ∨
       (s.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) →
      ∃ row, SlotSome mem after i row ∧ row.rtt = old.rtt ∧
      old.send_cold.timer_resent_end.val ≤ row.send_cold.timer_resent_end.val ∧
      (row.timers.retransmit ≠ seq.FAR ∨
        seq.FAR.val ≤ after.clock.val + max 1000 row.rtt.rto.val ∨
        (old.ecn.timer_hold = true ∧ old.timers.retransmit = seq.FAR)))) := by
  obtain ⟨n, counted, bound, observed⟩ := present
  obtain ⟨o, back, read, edit⟩ := storage.1 s.rows i
  rw [observed] at read
  obtain rfl := ok_inj read
  obtain ⟨checked, mtu, tail⟩ := too_large_chosen_row_readback selected edit run
  obtain ⟨candidate, calculated, shape⟩ :=
    TcpLayerTopHandshakeIcmpSpecs.path_mtu_spec _ _ _ _ old _ _ _
  obtain rfl := ok_inj (calculated.symm.trans mtu)
  let adjusted (pmss smss cmss cwnd : U64) (owes : Bool) : conn.Conn Bf Rn :=
    { old with
      owes := owes,
      incarnation.agreed.send_mss := smss,
      incarnation.congestion := { old.congestion with mss := cmss, cwnd },
      incarnation.send_cold.path_mss := pmss }
  have written : ∃ pmss smss cmss cwnd owes, candidate = adjusted pmss smss cmss cwnd owes := by
    rcases shape with same | ⟨pmss, smss, cmss, cwnd, owes, _, _, _, _, _, write⟩
    · exact ⟨old.send_cold.path_mss, old.agreed.send_mss, old.congestion.mss, old.congestion.cwnd, old.owes, same⟩
    · exact ⟨pmss, smss, cmss, cwnd, owes, write⟩
  obtain ⟨pmss, smss, cmss, cwnd, owes, rfl⟩ := written
  let checked := adjusted pmss smss cmss cwnd owes
  let mid : Tcp M Bf Rn Rw Ow := { s with rows := back (some checked) }
  obtain ⟨sameCount, atIndex⟩ := storage.2.1 s.rows i old back edit checked
  have checkedCount : mem.fictionet_corelayerRowsSelf_RowsConnInst.count mid.rows = ok n :=
    sameCount.trans counted
  have checkedRead : mem.fictionet_corelayerRowsSelf_RowsConnInst.row mid.rows i = ok (some checked) := by
    change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some checked)) i = _
    rw [atIndex i]
    simp
  have checkedOther j (different : j ≠ i) :
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row mid.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j := by
    change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some checked)) j = _
    rw [atIndex j]
    simp [different]
  have allSums (f : conn.Conn Bf Rn → Nat) (frame : f checked = f old) :
      sumRows mem mid.rows f = sumRows mem s.rows f := by
    have changed := sumRows_update mem s.rows mid.rows f n i old checked counted checkedCount
      bound observed checkedRead checkedOther
    omega
  have unchanged : burst mem mid = burst mem s := by
    unfold burst L1 L2 L3 L4
    change lex6 _ _ _ _ _ (L6 s) (L5 s) (sumRows mem mid.rows probeAnsBit)
      (sumRows mem mid.rows (tickingCount s.clock)) (s.owed_len.val + sumRows mem mid.rows resetBit)
      (sumRows mem mid.rows rowSendProgress) = _
    rw [allSums probeAnsBit rfl, allSums (tickingCount s.clock) rfl,
      allSums resetBit rfl, allSums rowSendProgress rfl]
  change (if checked.incarnation.agreed.send_mss < old.incarnation.agreed.send_mss then
    ok { mid with prepared := .Nothing } else Tcp.unsent_chosen mem mid now) = _ at tail
  split at tail
  · rename_i lower
    obtain rfl := ok_inj tail
    have decrease := rowMssBudget_live_lt (before := old) (after := checked) ready.live rfl lower rfl
    have changeBudget := mssBudget_update mem (s := s) (s' := mid) counted checkedCount bound observed checkedRead checkedOther
    have decreases : mssBudget mem mid < mssBudget mem s := by omega
    refine ⟨retryBurst_lt_of_mss mem (s' := { mid with prepared := .Nothing }) unchanged decreases,
      Or.inl ⟨checked, ⟨_, checkedCount, bound, checkedRead⟩, lower, rfl, rfl, rfl, rfl, rfl⟩⟩
  · have planFacts : PlanFacts checked mid.built.plan :=
      ⟨ready.plan_facts.seq_ge_una_or_ka, ready.plan_facts.seq_le_max, ready.plan_facts.progress,
        ready.plan_facts.ka_exact⟩
    have terminal := unsent_chosen_row_burst_lt mem storage mid after now i n checked selected
      checkedCount bound checkedRead
      (fun next sent => ⟨sent_burst_lt _ _ _ _ (effNow mid now) (rowAtClock (effNow mid now) checked) next mid.built
        (lt_of_le_of_lt ready.next_max ready.max_lt) ready.max_lt ready.iss_una ready.iss_next
        ready.next_max ready.una_max ready.rto_ge ready.ka_ms_ok ready.ut_ms_ok ready.idle_ok
        (planFacts.at_clock (effNow mid now)) sent,
        sent_next_le_max _ _ _ _ (effNow mid now) (rowAtClock (effNow mid now) checked) next mid.built ready.next_max sent⟩) tail
    refine ⟨retryBurst_lt_of_burst mem (terminal.trans_le (le_of_eq unchanged)), Or.inr ?_⟩
    intro occupied
    exact unsent_chosen_row_retransmit_armed mem storage (s := mid) (old := checked)
      ⟨_, checkedCount, bound, checkedRead⟩ selected ready.rto_ge
      occupied tail

/-- Refusal on a selected row is the too-large check against the row family's link MTU. -/
theorem refused_prepared_row {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow}
    (storage : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    {s after : Tcp M Bf Rn Rw Ow} {i len : Usize} {old : conn.Conn Bf Rn} {now : U64}
    (selected : s.prepared = .Row i) (present : SlotSome mem s i old)
    (ready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst old s.built len)
    (run : Tcp.refused_chosen mem s now = ok after) :
    retryBurst mem after < retryBurst mem s ∧
    ((∃ row, SlotSome mem after i row ∧ row.agreed.send_mss.val < old.agreed.send_mss.val ∧
      row.send = old.send ∧ row.rtt = old.rtt ∧ row.timers = old.timers ∧
      row.send_cold.timer_resent_end = old.send_cold.timer_resent_end ∧ after.prepared = .Nothing) ∨
     ((0 < s.built.plan.text.val ∨
       (s.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) →
      ∃ row, SlotSome mem after i row ∧ row.rtt = old.rtt ∧
      old.send_cold.timer_resent_end.val ≤ row.send_cold.timer_resent_end.val ∧
      (row.timers.retransmit ≠ seq.FAR ∨
        seq.FAR.val ≤ after.clock.val + max 1000 row.rtt.rto.val ∨
        (old.ecn.timer_hold = true ∧ old.timers.retransmit = seq.FAR)))) := by
  simp only [Tcp.refused_chosen, selected] at run
  obtain ⟨_, _, run⟩ := bind_ok_inv run
  exact too_large_prepared_row storage selected present ready run

end TcpLayerTopTimersBurstHost
