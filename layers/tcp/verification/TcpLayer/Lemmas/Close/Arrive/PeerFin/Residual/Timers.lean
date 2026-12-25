import TcpLayer.Inv.TopInv.RtoFloor
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.HoldSack
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Observation
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.StageDetail
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.ArriveTextClosingAny
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinCloseWaitDupOutsideEcn
import TcpLayer.Lemmas.Close.Arrive.PeerFin.PeerFinGoStep
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.SlotRows
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveOpenGeneralWithSyncSpec
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Ack.ArriveResetCheckSyncSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Host.Rto.AdvancingAckSentBefore
import TcpLayer.Lemmas.Data.General.Go.Idle
import TcpLayer.Lemmas.Data.General.Go.RtoArmed
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwAck
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Tail.FinTailAck
import TcpLayer.Lemmas.OpenGo.Settle
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.OpenGo.RowRecords.AckStageAfter
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Conn.RtoMs
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Timers.Waited

/-! # TcpLayerTopCloseArrivePeerFinResidual: the timer and clock clauses (NotBeforeInv, ColdMaskSound, slot_wf timers) after the ACK stage -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (IdleClauses)
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry CwndOnly cwndOnly_proj proto_procInc burstEntry_of_react)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep)
open TcpLayerTopDataGeneralGoAdvReact (CrossingAckCompatible)
open TcpLayerTopDataArriveQuietInputs (open_go_ack_lift)
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock sackUsed)
open TcpLayerTopCloseArriveClosingGo (runSack runSackLen)
open TcpLayerTopCloseArriveClosingGoFields (go_snd_sync_open una_lt_max_of_earliest)
open TcpLayerTopCloseArriveClosingGoTailAny (pre_text_shape_any)
open TcpLayerTopDataGeneralGo (aogw_go_tail_shape)
open TcpLayerTopCloseArrivePeerFin (PeerFinGoStep open_data_state_ne open_data_state6
  open_data_has_four_tuple open_data_ack_go_fields)
open TcpLayerTopCloseArrivePeerFinInputs
open TcpLayerTopCloseArriveFinLog (FinInOrder)
open TcpLayerTopHandshakeSynRecvEndNextDefs (slotWf_of_rowsInv)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowsInvPlus (RowRecords TcpTopInvPlus)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArrivePeerFinResidual

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section Infrastructure

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Common timer/clock/idle/reopen readback directly from `arrive_ack_with` (`c2`) on any
open-data state (`Established`, `FinWait1`, `FinWait2`, `CloseWait`). -/
theorem peerFin_ack_stage_timers {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c c2 : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ c) (hst : IsOpenDataState c.state)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hfw2_um : c.state = .FinWait2 → c.send.una = c.send.max)
    (hcw_fin : c.state = .CloseWait → ∀ at', c.send.fin ≠ .Sent at')
    (holdClock : EcnHoldClock c s.clock)
    (hclk : s.clock.val ≤ s'.clock.val) :
    ColdMaskSound c2 ∧
    c2.now = c.now ∧ c2.idle = c.idle ∧
    c2.keep_alive_ms = c.keep_alive_ms ∧ c2.user_timeout_ms = c.user_timeout_ms ∧
    c2.keep_alive_owed = c.keep_alive_owed ∧
    c2.keep_alive_from = c.keep_alive_from ∧ c2.last_heard = c.last_heard ∧
    c2.probes_unanswered = c.probes_unanswered ∧
    (c2.timers.retransmit ≠ seq.FAR →
      ∃ t_arm, t_arm ≤ c.now.val ∧
        min (t_arm + rtoFloorOf c2) seq.FAR.val ≤ c2.timers.retransmit.val) ∧
    (c2.timers.persist ≠ seq.FAR →
      ∃ t_arm, t_arm ≤ c.now.val ∧ min (t_arm + 1) seq.FAR.val ≤ c2.timers.persist.val) ∧
    PersistWake s'.clock c2 ∧
    ((c2.state ≠ .FinWait2 ∨ c2.orphaned = false) →
      c2.timers.time_wait = seq.FAR ∧ c2.incarnation.tw_at_far = false) ∧
    c2.timers.ack = c.timers.ack ∧
    (c2.timers.wake.val = min c2.timers.retransmit.val
      (min c2.timers.ack.val (min c2.timers.time_wait.val
        (min c2.timers.persist.val c2.timers.idle.val))) ∨
     c2.timers = c.timers) ∧
    (c.idle = .Off → c2.timers.idle = seq.FAR ∧ c2.keep_alive_at = seq.FAR ∧
      c2.user_timeout_at = seq.FAR) ∧
    1000 ≤ c2.rtt.rto.val ∧ c2.rtt.rto.val ≤ 60000 ∧
    c2.retrans.una_since.val ≤ c.now.val ∧ c2.outstanding_since.val ≤ c.now.val ∧
    (c2.retrans.probe_since = seq.FAR ∨ c2.retrans.probe_since.val ≤ c.now.val) ∧
    c2.reopen.from_tw = false ∧
    c2.send.iss.val ≤ c2.send.una.val := by
  have hft : HasFourTuple c.state := open_data_has_four_tuple hst
  have holdFloor := fun held => (holdClock hft (fun h => by rw [h] at hst; exact hst) held).2.floor
  have hncl : c.state ≠ .Closed := (open_data_state_ne hst).1
  have hntw : c.state ≠ .TimeWait := (open_data_state_ne hst).2.1
  have hnsr : c.state ≠ .SynReceived := (open_data_state_ne hst).2.2.2.1
  have hact : ActiveRowInc deviceMtu mem laws s cs l at_ c inc :=
    ⟨hslot, hncl, by rw [hcs_nm]; simp, hmatch0⟩
  have hwf := hRows.slot_wf at_ c hslot
  have o_rlo := (hwf.connected hft).rto_min
  have o_rhi := (hwf.connected hft).rto_max
  have o_us := (hwf.connected hft).una_since
  have o_os := (hwf.connected hft).outstanding_since
  have o_ps := (hwf.connected hft).probe_since
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', hlift, hout, hin2, -, hpers_tot, hAck_tot, hTw_tot, -, hsame_tot,
      -, -, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sackLen env.state env.cold env.send_buf env.flight.planning env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrangeInside : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_out hout (by intro h; cases h)
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val :=
    hrangeInside.window_range
  have inRangeFacts := hin2 hrangeInside
  have hcms2 := inRangeFacts.cold_mask_sound
  have hiss2 := inRangeFacts.iss_kept
  have huna2 := inRangeFacts.una_after
  have hnxt2 := inRangeFacts.next_after
  have hnow2 := inRangeFacts.clock_kept
  have hagr2 := inRangeFacts.agreed_kept
  have hidle2 := inRangeFacts.idle_kept
  have hpr2 := inRangeFacts.probes_unanswered_kept
  have hkam2 := inRangeFacts.keep_alive_ms_kept
  have hutm2 := inRangeFacts.user_timeout_ms_kept
  have hlh2 := inRangeFacts.last_heard_kept
  have hkaf2 := inRangeFacts.keep_alive_from_kept
  have hfa_tot := inRangeFacts.fin_transition
  have cursor := inRangeFacts.cursor (hwf.connected hft).una_le_next (hwf.connected hft).next_le_max
    hrangeInside.high
  have held2 : c.ecn.timer_hold = true → c2.ecn.timer_hold = true :=
    (TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_hold_sack _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sackLen ack hlift hrangeInside env.state env.cold
      env.send_buf env.flight.planning env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight hgo).1
  -- Handle `FinWait2` directly via `arrive_ack_with_sync_total_detail_spec` (`¬ c.send.una < ack`!).
  by_cases hfw2 : c.state = .FinWait2
  · have hns1 : c.state ≠ .FinWait1 := by rw [hfw2]; intro h; cases h
    have hns2 : c.state ≠ .Closing := by rw [hfw2]; intro h; cases h
    have hns3 : c.state ≠ .LastAck := by rw [hfw2]; intro h; cases h
    have hum := hfw2_um hfw2
    have hnadv : ¬ c.send.una.val < ack.val := by rw [hum]; omega
    obtain ⟨hrtt2, hreop2, -, ⟨hrt_or, -⟩, hus2, hps2, hos2, hoff2, -⟩ :=
      hsame_tot hns1 hns2 hns3 hrangeInside hnadv
    have hkao2 : c2.keep_alive_owed = c.keep_alive_owed := by
      refine bool_cases (b := match c.send.fin with
        | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
        | _ => false) (fun h => (hfa_tot.1 h).2.2.2.2.2)
        (fun h => ((hfa_tot.2 h).2.2.2 hns1 hns2 hns3).2.2.2.2.2)
    have hack2 : c2.timers.ack = c.timers.ack := hAck_tot hns2 hns3
    obtain ⟨timerKept, hwake2⟩ := hTw_tot hns2 hns3
    obtain ⟨htw2, htwf2⟩ := timerKept (Or.inl hns1)
    have state2 : c2.state = .FinWait2 := by
      refine bool_cases (b := match c.send.fin with
        | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
        | _ => false) (fun h => (hfa_tot.1 h).2.1.trans hfw2) (fun h => ?_)
      exact ((hfa_tot.2 h).2.2.2 hns1 hns2 hns3).2.1.trans hfw2
    have owner := (TcpLayerTopOpenGoRowRecords.ack_go_release_frame env hgo).1
    have inactiveTimer (inactive : c2.state ≠ .FinWait2 ∨ c2.orphaned = false) :
        c2.timers.time_wait = seq.FAR ∧ c2.incarnation.tw_at_far = false := by
      have oldInactive := hNB.time_wait_only at_ c hslot
        ⟨hntw, Or.inr (owner ▸ inactive.resolve_left (fun h => h state2))⟩
      exact ⟨htw2.trans oldInactive.1, htwf2.trans oldInactive.2⟩
    have hus2_le : c2.retrans.una_since.val ≤ c.now.val := by
      rcases hus2.1 with h | h <;> rw [h]
      exact o_us
    have hos2_le : c2.outstanding_since.val ≤ c.now.val := by
      rcases hos2 with h | h
      · rw [h]; exact o_os
      · rw [h]
    have hps2_le : c2.retrans.probe_since = seq.FAR ∨ c2.retrans.probe_since.val ≤ c.now.val := by
      rcases hps2 with h | h
      · rw [h]; exact o_ps
      · exact Or.inl h
    refine ⟨hcms2, hnow2, hidle2, hkam2, hutm2, hkao2, hkaf2, hlh2, hpr2,
      ?rtoFw2, ?persFw2, ?persWFw2, inactiveTimer, hack2, hwake2,
      ?idleOffFw2, by rw [hrtt2]; exact o_rlo, by rw [hrtt2]; exact o_rhi,
      hus2_le, hos2_le, hps2_le,
      ?fromTwFw2, by rw [hiss2, huna2]; simp [hnadv]; exact env.iss_le_una⟩
    case rtoFw2 =>
      intro finite
      rcases hrt_or with same | armed
      · rw [same] at finite ⊢
        exact rtoFloorOf_kept held2 hrtt2 (hNB.rto_floor at_ c inc hact finite)
      · rw [armed]; exact ⟨c.now.val, le_rfl, rtoFloorOf_deadline hrtt2 o_rlo (le_of_eq rfl)⟩
    case persFw2 =>
      intro finite
      rcases hpers_tot with waited | hpers2
      · obtain ⟨armedAt, before, floor⟩ := waited.floor (by rw [hnow2]) (by rw [hrtt2]; omega)
          (hNB.persist_floor at_ c inc hact) finite
        exact ⟨armedAt, by rwa [hnow2] at before, floor⟩
      · exact absurd hpers2 finite
    case persWFw2 =>
      rcases hpers_tot with waited | hpers2
      · refine waited.wake cursor.1 cursor.2 fun hpers2 finite => ?_
        have oldFinite : c.timers.persist ≠ seq.FAR := by rw [hpers2] at finite; exact finite
        rcases hNB.persist_at_una at_ c inc hact oldFinite with eq | ⟨stamps, bound⟩
        · left; rw [hnxt2, huna2]; simp only [hnadv, ↓reduceIte]; exact eq
        · right; exact ⟨by rw [hagr2]; exact stamps, by rw [hpers2]; exact bound.trans (Nat.add_le_add_right hclk 1)⟩
      · exact fun finite => absurd hpers2 finite
    case idleOffFw2 =>
      intro hoff0
      obtain ⟨d_min, -, d_off, -⟩ := hNB.idle_deadlines_exact at_ c hslot
      obtain ⟨f_ka, f_ut, -⟩ := d_off hoff0
      have cFar : c.timers.idle = seq.FAR := by
        apply UScalar.eq_of_val_eq; rw [d_min, f_ka, f_ut, Nat.min_self]
      obtain ⟨w1, w2, w3⟩ := hoff2 hoff0
      exact ⟨w1.trans cFar, w2.trans f_ka, w3.trans f_ut⟩
    case fromTwFw2 =>
      rw [hreop2]
      cases hft0 : c.reopen.from_tw
      · rfl
      · exact absurd (hRows.reopen_saved_sync at_ c inc hact hft0).1 hnsr
  obtain ⟨step3, c3, r, hrun3, _, r_now, -, -, -, -, r_kao, r_ack, r_pers, r_tw, r_same, -, r_obs,
      r_held, r_adv, r_after⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_stage_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sackLen ack hlift hrangeInside env.state env.cold
      env.send_buf env.flight.planning env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hrun3
  obtain ⟨hs3, hs4⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun3)
  subst hs3 hs4
  let armed := TcpEffect.armedFinWait2 (TcpEffect.afterAckFinWait2 r)
  have hcase : c2 = r ∨
      (c.state = .FinWait1 ∧
        ((c.idle = .Off ∧ c2 = { armed with changed := true }) ∨
         (c.idle = .On ∧ ∃ idl w : U64,
           c2 = { armed with
             changed := true,
             incarnation.timers := { armed.timers with idle := idl, wake := w },
             incarnation.keep_alive_at := TcpLayerTopCloseArriveSpec.keepAliveVal armed,
             incarnation.user_timeout_at := TcpLayerTopCloseArriveSpec.userTimeoutVal armed } ∧
           idl.val = min (TcpLayerTopCloseArriveSpec.keepAliveVal armed).val
             (TcpLayerTopCloseArriveSpec.userTimeoutVal armed).val ∧
           w.val = min armed.timers.retransmit.val
             (min armed.timers.ack.val (min armed.timers.time_wait.val (min armed.timers.persist.val idl.val)))))) := by
    refine bool_cases (b := match c.send.fin with
      | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
      | _ => false) (fun h => Or.inl (r_after.1 h).2) (fun h => ?_)
    rcases (open_data_state6 hst) with h0 | h0 | h0 | h0 | h0 | h0
    · exfalso
      have hfn := hRows.est_fin_none at_ c hslot h0
      rw [hfn] at h; cases h
    · right
      refine ⟨h0, ?_⟩
      obtain ⟨-, hfw_off, hfw_on⟩ := r_after.2.1 h h0
      have armedIdle : armed.idle = r.idle := by
        unfold armed TcpEffect.armedFinWait2
        split <;> rfl
      have hr_idle : r.idle = c.idle := by
        cases hri : r.idle with
        | Off =>
          have e := hfw_off hri
          have : c2.idle = .Off := by rw [e]; exact armedIdle.trans hri
          rw [hidle2] at this; exact this.symm
        | On =>
          obtain ⟨_, _, e, _, _⟩ := hfw_on hri
          have : c2.idle = .On := by rw [e]; exact armedIdle.trans hri
          rw [hidle2] at this; exact this.symm
      cases hid : c.idle with
      | Off => exact Or.inl ⟨rfl, hfw_off (hr_idle.trans hid)⟩
      | On =>
        obtain ⟨idl, w, hc2eq, hidlv, hwv⟩ := hfw_on (hr_idle.trans hid)
        exact Or.inr ⟨rfl, idl, w, hc2eq, hidlv, hwv⟩
    · exact absurd h0 hfw2
    · exfalso
      cases hsf : c.send.fin with
      | None | Queued => rw [hsf] at h; cases h
      | Sent at' => exact hcw_fin h0 at' hsf
    · simp [IsOpenDataState, h0] at hst
    · simp [IsOpenDataState, h0] at hst
  have hcr : c2.rtt = r.rtt ∧ c2.retrans = r.retrans ∧ c2.outstanding_since = r.outstanding_since ∧
      c2.reopen = r.reopen ∧ c2.keep_alive_owed = r.keep_alive_owed ∧
      c2.timers.retransmit = r.timers.retransmit ∧ c2.timers.persist = r.timers.persist ∧
      c2.timers.ack = r.timers.ack ∧ c2.probes_unanswered = r.probes_unanswered := by
    rcases hcase with h | ⟨_, ⟨_, h⟩ | ⟨_, _, _, h, _, _⟩⟩ <;> rw [h] <;>
      first
      | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | simp only [armed, TcpEffect.armedFinWait2]; split <;>
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have waited : PersistWaited c c2 := by
    have stage : c2.send = r.send ∧ c2.now = r.now := by
      rcases hcase with h | ⟨_, ⟨_, h⟩ | ⟨_, _, _, h, _, _⟩⟩ <;> rw [h] <;>
        first
        | exact ⟨rfl, rfl⟩
        | simp only [armed, TcpEffect.armedFinWait2]; split <;> exact ⟨rfl, rfl⟩
    exact r_pers.frame rfl hcr.2.2.2.2.2.2.1 (by rw [hcr.1]) stage.2 (by rw [stage.1]) (by rw [stage.1])
      (by rw [stage.1])
  obtain ⟨old_tw, old_far⟩ := hNB.time_wait_only at_ c hslot ⟨hntw, Or.inl hfw2⟩
  have inactiveTimer (inactive : c2.state ≠ .FinWait2 ∨ c2.orphaned = false) :
      c2.timers.time_wait = seq.FAR ∧ c2.incarnation.tw_at_far = false := by
    have noArm : ∀ next : conn.Conn Bf Rn, next.state = .FinWait2 →
        next.orphaned = r.orphaned →
        (next.state ≠ .FinWait2 ∨ next.orphaned = false) → r.orphaned = false :=
      fun _ state owner quiet => owner ▸ quiet.resolve_left (fun no => no state)
    have base : r.timers.time_wait = seq.FAR ∧ r.incarnation.tw_at_far = false :=
      ⟨r_tw.1.trans old_tw, r_tw.2.1.trans old_far⟩
    rcases hcase with h | ⟨_, ⟨_, h⟩ | ⟨_, _, _, h, _, _⟩⟩
    · rw [h]; exact base
    all_goals
      have owner := noArm c2 (by rw [h]; unfold armed TcpEffect.armedFinWait2; split <;> rfl)
        (by rw [h]; unfold armed TcpEffect.armedFinWait2; split <;> rfl) inactive
      rw [h]
      simp only [armed, TcpEffect.armedFinWait2, TcpEffect.afterAckFinWait2, owner, Bool.false_eq_true,
        ↓reduceIte]
      exact base
  have rRange : 1000 ≤ r.rtt.rto.val ∧ r.rtt.rto.val ≤ 60000 := by
    by_cases hadv : c.send.una.val < ack.val
    · by_cases hsa : c.send.iss.val < c.send.una.val
      · exact TcpLayerTopDataGeneralGoHost.rto_range_of_ack_observation (sg := sg)
          (r_obs hsa hadv).2 (hNB.rtt_min_floor at_ c hslot).2 o_rlo o_rhi
      · have heq : c.send.una = c.send.iss :=
          UScalar.eq_of_val_eq (by have := env.iss_le_una; omega)
        obtain ⟨step5, c5, hrun5, syn⟩ :=
          TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_syn_observation_spec _ _ _ _
            (bufLaw laws) (runsLaw laws) c sg sack sackLen ack hlift hrangeInside env.state env.cold
            env.send_buf env.flight.planning env.sacked env.iss_lo
            (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
            env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
            (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
            env.cong env.rtt_valid env.rtt_bounded hflight
        rw [hgo] at hrun5
        obtain ⟨-, hc5⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun5)
        obtain ⟨x, _, cfg, began, obs, -⟩ := syn heq hadv
        obtain ⟨lo, hi⟩ := TcpLayerTopCloseArriveUnaSpec.begin_data_rto_range began o_rlo o_rhi
        rw [← hcr.1, hc5]
        exact TcpLayerTopDataGeneralGoHost.rto_range_of_ack_observation (sg := sg) (row := c5) obs
          (cfg.trans (hNB.rtt_min_floor at_ c hslot).2) lo hi
    · rw [(r_same hadv).1]; exact ⟨o_rlo, o_rhi⟩
  have rClocks : r.retrans.una_since.val ≤ c.now.val ∧ r.outstanding_since.val ≤ c.now.val ∧
      (r.retrans.probe_since = seq.FAR ∨ r.retrans.probe_since.val ≤ c.now.val) := by
    by_cases hadv : c.send.una.val < ack.val
    · obtain ⟨⟨us, ps, os, -, -, -⟩, -, -, -⟩ := r_adv hadv
      refine ⟨?_, ?_, ?_⟩
      · exact Nat.le_of_eq (congrArg UScalar.val us.1)
      · rcases os with h | h
        · change r.incarnation.outstanding_since.val ≤ c.now.val; rw [h]; exact o_os
        · change r.incarnation.outstanding_since.val ≤ c.now.val; rw [h]
      · rcases ps with h | h
        · rw [h]; exact o_ps
        · exact Or.inl h
    · obtain ⟨-, -, -, -, us, ps, os, -, -⟩ := r_same hadv
      refine ⟨?_, ?_, ?_⟩
      · rcases us.1 with h | h <;> rw [h]
        exact o_us
      · rcases os with h | h
        · rw [h]; exact o_os
        · rw [h]
      · rcases ps with h | h
        · rw [h]; exact o_ps
        · exact Or.inl h
  refine ⟨hcms2, hnow2, hidle2, hkam2, hutm2, hcr.2.2.2.2.1.trans r_kao, hkaf2, hlh2, hpr2,
    ?rto, ?persF, ?persW, inactiveTimer,
    hcr.2.2.2.2.2.2.2.1.trans r_ack, ?wake, ?idleOff,
    by rw [hcr.1]; exact rRange.1, by rw [hcr.1]; exact rRange.2,
    by rw [hcr.2.1]; exact rClocks.1, by rw [hcr.2.2.1]; exact rClocks.2.1,
    by rw [hcr.2.1]; exact rClocks.2.2, ?fromTw,
    by rw [hiss2, huna2]; have := env.iss_le_una; split <;> omega⟩
  case rto =>
    intro finite
    rw [hcr.2.2.2.2.2.1] at finite ⊢
    by_cases hadv : c.send.una.val < ack.val
    · obtain ⟨⟨-, -, -, rt, -, -⟩, -, -, -⟩ := r_adv hadv
      exact rtoFloorOf_ack holdFloor hcr.1 rRange.1
        (fun on _ => held2 on) rt finite
    · obtain ⟨hrtt, -, -, ⟨hrt_or, -⟩, -⟩ := r_same hadv
      rcases hrt_or with same | armed
      · rw [same] at finite ⊢
        exact rtoFloorOf_kept held2 (hcr.1.trans hrtt) (hNB.rto_floor at_ c inc hact finite)
      · rw [armed]
        exact ⟨c.now.val, le_rfl, rtoFloorOf_deadline (hcr.1.trans hrtt) o_rlo (le_of_eq rfl)⟩
  case persF =>
    intro finite
    obtain ⟨armedAt, before, floor⟩ := waited.floor (by rw [hnow2])
      (by rw [hcr.1]; have := rRange.1; omega) (hNB.persist_floor at_ c inc hact) finite
    exact ⟨armedAt, by rwa [hnow2] at before, floor⟩
  case persW =>
    refine waited.wake cursor.1 cursor.2 fun kept finite => ?_
    have oldFinite : c.timers.persist ≠ seq.FAR := fun far => finite (kept.trans far)
    rcases hNB.persist_at_una at_ c inc hact oldFinite with eq | ⟨stamps, bound⟩
    · left
      rw [hnxt2, huna2]
      by_cases hadv : c.send.una.val < ack.val
      · have hlt : c.send.next < ack := by
          change c.send.next.val < ack.val; rw [eq]; exact hadv
        simp only [hadv, ↓reduceIte, hlt]
      · simp only [hadv, ↓reduceIte]; exact eq
    · right
      refine ⟨by rw [hagr2]; exact stamps, ?_⟩
      rw [kept]
      exact bound.trans (Nat.add_le_add_right hclk 1)
  case wake =>
    rcases hcase with h | ⟨_, ⟨_, h⟩ | ⟨_, idl, w, h, _, hwv⟩⟩
    · rw [h]; exact r_tw.2.2
    · rw [h]
      simp only [armed, TcpEffect.armedFinWait2]
      split
      · exact Or.inl (TcpEffect.wakeOf_val _)
      · exact r_tw.2.2
    · left; rw [h]; exact hwv
  case idleOff =>
    intro hoff0
    obtain ⟨d_min, -, d_off, -⟩ := hNB.idle_deadlines_exact at_ c hslot
    obtain ⟨f_ka, f_ut, -⟩ := d_off hoff0
    have rOff : r.timers.idle = c.timers.idle ∧ r.keep_alive_at = c.keep_alive_at ∧
        r.user_timeout_at = c.user_timeout_at := by
      by_cases hadv : c.send.una.val < ack.val
      · exact (r_adv hadv).2.1 hoff0
      · exact (r_same hadv).2.2.2.2.2.2.2.1 hoff0
    have cFar : c.timers.idle = seq.FAR := by
      apply UScalar.eq_of_val_eq; rw [d_min, f_ka, f_ut, Nat.min_self]
    rcases hcase with h | ⟨_, ⟨_, h⟩ | ⟨hon0, _⟩⟩
    · rw [h]; exact ⟨rOff.1.trans cFar, rOff.2.1.trans f_ka, rOff.2.2.trans f_ut⟩
    · rw [h]
      simp only [armed, TcpEffect.armedFinWait2]
      split <;> exact ⟨rOff.1.trans cFar, rOff.2.1.trans f_ka, rOff.2.2.trans f_ut⟩
    · rw [hoff0] at hon0; cases hon0
  case fromTw =>
    rw [hcr.2.2.2.1]
    by_cases hadv : c.send.una.val < ack.val
    · exact (r_adv hadv).2.2.1
    · rw [(r_same hadv).2.1]
      cases hft0 : c.reopen.from_tw
      · rfl
      · exact absurd (hRows.reopen_saved_sync at_ c inc hact hft0).1 hnsr

/-- Unified timer, clock, `ColdMaskSound`, and `from_tw_clear` bundle for a `CloseWait`
duplicate `<FIN>` (`c.state = .CloseWait`, `c.recv.fin = true`, `rxVerd = .accept`). -/
theorem peerFin_closeWait_dup_timers {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ce : Bool}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hcw : c.state = .CloseWait) (hrfin : c.recv.fin = true)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hfin : arv.segment.header.flags.fin = true)
    (hpass : TcpLayerTopDataGeneralOpenBranch.ChecksPass
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c sg)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sackLen ce =
        ok (arrive.Reply.None, c'))
    (holdClock : EcnHoldClock c s.clock)
    (hclk : s.clock.val ≤ s'.clock.val) :
    ColdMaskSound c' ∧
    c'.timers.retransmit = c2.timers.retransmit ∧
    c'.timers.ack = c.timers.ack ∧
    c'.timers.persist = c2.timers.persist ∧
    c'.timers.time_wait = seq.FAR ∧ c'.incarnation.tw_at_far = false ∧
    (c'.timers.retransmit ≠ seq.FAR →
      ∃ t_arm, t_arm ≤ c'.now.val ∧
        min (t_arm + rtoFloorOf c') seq.FAR.val ≤ c'.timers.retransmit.val) ∧
    (c'.timers.persist ≠ seq.FAR →
      ∃ t_arm, t_arm ≤ c'.now.val ∧ min (t_arm + 1) seq.FAR.val ≤ c'.timers.persist.val) ∧
    PersistWake s'.clock c' ∧
    (c'.user_timeout_at ≠ seq.FAR →
      c'.user_timeout_ms ≠ seq.FAR ∧ HasFourTuple c'.state ∧
      (c'.send.una.val < c'.send.max.val ∨
        (c'.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ c'.probes_unanswered.val))) ∧
    (c'.timers.idle ≠ seq.FAR →
      IdleEligibleOrUserTimeoutActive c' ∧
      ∃ t_arm, t_arm ≤ c'.now.val ∧ t_arm < c'.timers.idle.val) ∧
    (c'.timers.idle.val = min c'.keep_alive_at.val c'.user_timeout_at.val ∧
      (c'.keep_alive_ms = seq.FAR → c'.keep_alive_owed = conn.KeepAlive.No) ∧
      (c'.idle = conn.Idle.Off →
        c'.keep_alive_at = seq.FAR ∧ c'.user_timeout_at = seq.FAR ∧
        c'.keep_alive_owed = conn.KeepAlive.No) ∧
      (c'.idle = conn.Idle.On →
        c'.keep_alive_at.val = keepAliveDeadline c' ∧
        c'.user_timeout_at.val = userTimeoutDeadline c') ∧
      KaOwedDue c') ∧
    c'.timers.wake.val = min c'.timers.retransmit.val
      (min c'.timers.ack.val (min c'.timers.time_wait.val
        (min c'.timers.persist.val c'.timers.idle.val))) ∧
    c'.reopen.from_tw = false ∧
    (c'.keep_alive_ms = seq.FAR ∨ (1 ≤ c'.keep_alive_ms.val ∧ c'.keep_alive_ms.val ≤ seq.FAR.val / 4)) ∧
    (c'.user_timeout_ms = seq.FAR ∨ (1 ≤ c'.user_timeout_ms.val ∧ c'.user_timeout_ms.val ≤ seq.FAR.val / 4)) ∧
    (c'.idle = conn.Idle.Off ↔ (c'.keep_alive_ms = seq.FAR ∧ c'.user_timeout_ms = seq.FAR)) ∧
    1000 ≤ c'.rtt.rto.val ∧ c'.rtt.rto.val ≤ 60000 ∧
    c'.keep_alive_from.val ≤ c'.now.val ∧ c'.retrans.una_since.val ≤ c'.now.val ∧
    c'.outstanding_since.val ≤ c'.now.val ∧ c'.last_heard.val ≤ c'.now.val ∧
    (c'.retrans.probe_since = seq.FAR ∨ c'.retrans.probe_since.val ≤ c'.now.val) ∧
    c'.idle = c.idle ∧
    c'.ack_delay_ms = c2.ack_delay_ms ∧ c'.challenge = c2.challenge ∧
    c'.tx_base_sum = c2.tx_base_sum ∧ c'.tx_max_len = c2.tx_max_len ∧
    c'.nagle = c.nagle ∧ c'.opened = c.opened ∧ c'.tos = c.tos ∧ c'.hop_limit = c.hop_limit ∧
    c'.keep_alive_ms = c.keep_alive_ms ∧ c'.user_timeout_ms = c.user_timeout_ms ∧
    (c'.idle = .On → c'.probes_unanswered = 0#u8 ∧ c'.last_heard = c.now ∧ c'.keep_alive_from = c.now) ∧
    c'.outstanding_since = c2.outstanding_since ∧ c'.probe_answered = c2.probe_answered := by
  have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hcw]
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  have hfin_u8 : ((sg.flags &&& arrive.FIN) != 0#u8) = true := by
    have h1 := TcpLayerArrive.has_fin sg.flags
    rw [TcpLayerHas.has_eq] at h1
    exact (TcpLayerArrive.ok_inj h1).trans (by rw [← hfl]; exact hfin)
  obtain ⟨ack, hlift, hlo, hhi⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
  have hwf := hRows.slot_wf at_ c hslot
  have o_kam := hwf.keep_alive_ms_ok
  have o_utm := hwf.user_timeout_ms_ok
  have o_iff := hwf.idle_off_iff
  have w_four := hwf.connected
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, o_kaf, -, -, o_lh,
    -, -, -, -, -, -⟩ := w_four hft
  have ackStage :=
    open_data_ack_go_fields hopen (slotWf_of_rowsInv hRows hslot) (hRows.cold_mask_sound _ _ hslot)
      hlift hgo
  have hst2 := ackStage.state_after
  have hrecv2 := ackStage.recv_kept
  have hcw2 : c2.state = .CloseWait := by rw [hcw] at hst2; exact hst2
  have hcw_fin : c.state = .CloseWait → ∀ at', c.send.fin ≠ .Sent at' := by
    intro _ at' hsf
    obtain ⟨_, _, _, _, _, hpf, -⟩ := hmatch0.rcv_sync hft (by rw [hcw]; intro h; cases h)
    have hpf1 : (peerFinSeq inc.agreed inc.proto).isSome = true := hpf.trans hrfin
    have hof1 : ourFinSeq inc.proto = some (UInt32.ofNat at'.val) := (hmatch0.fin_sent_iff hft).1 at' hsf
    obtain ⟨htw0, hcl0, hla0, hofa0⟩ := hmatch0.state_sync hft
    rw [hcw] at htw0 hcl0 hla0 hofa0
    cases hac : activeClose inc.agreed inc.proto with
    | true => unfold closing at hcl0; simp [hac, hpf1, hofa0] at hcl0
    | false => unfold lastAck at hla0; simp [hac, hof1, hpf1] at hla0
  obtain ⟨hcms2, hnow2, hidle2, hkam2, hutm2, hkao2, hkaf2, hlh2, hpr2,
      hrto2, hpersF2, hpersW2, inactiveTimer, hack2, hwake2, hidleOff2,
      hrlo2, hrhi2, hus2, hos2, hps2, hftw2, hisu2⟩ :=
    peerFin_ack_stage_timers hRows hNB hslot hopen hcs_nm hmatch0 env hgo
      (fun h => by rw [hcw] at h; cases h) hcw_fin holdClock hclk
  obtain ⟨htw2, htwf2⟩ := inactiveTimer (Or.inl (by rw [hcw2]; exact conn.State.noConfusion))
  -- Accepted or let through by the zero-window allowance: the tail is the same but for the
  -- timestamp and CE steps, which only an acceptable segment takes.
  obtain ⟨_, _, isAcc, c3, c4, c5, c6, -, -, -, hc3, hc4a, hc4b, hc5a, hc5b, hc6, htail⟩ :=
    aogw_go_tail_shape _ _ _ _ c sg bytes sack sackLen ce _ c' c2 hrun hr' hpass hsyn' hack' hgo
  obtain ⟨hc5shape, _, h5ecn, h5rt, h5ack, h5tw, h5pers, h5wake, h5cms, _, h5off, h5on, -⟩ :=
    pre_text_shape_any (by rw [hrecv2]; exact env.next_lim) hc3 hc4a hc4b hc5a hc5b
  have hcw5 : c5.state = .CloseWait := by rw [hc5shape]; exact hcw2
  have hrecv5 : c5.recv = c.recv := by rw [hc5shape]; exact hrecv2
  have htext := arrive_text_closeWait_fin
    (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
    (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (eR := mem.coreconvertAsRefSelf_RunsSliceRunInst)
    (eM := mem.coreconvertAsMutSelf_RunsSliceRunInst)
    c5 sg bytes hcw5 (by rw [hrecv5]; exact hrfin) hfin_u8 (by rw [hrecv5]; exact env.next_lim)
  rw [htext] at hc6
  obtain rfl := TcpLayerArrive.ok_inj hc6
  obtain ⟨_, hshape, hown, -⟩ := htail (by change c5.state ≠ .Closed; rw [hcw5]; intro h; cases h)
  obtain ⟨stamp, hc'eq⟩ : ∃ stamp : U64, c' = { c5 with
      incarnation.ack_owed := true
      incarnation.recv_cold.invalid_ack_at := stamp
      owes := true } := by
    rw [(hown rfl).1, (hown rfl).2] at hshape
    exact ⟨_, hshape⟩
  -- `c'` agrees with `c5` on all timer, clock, cold_mask, and config fields.
  have hcms' : ColdMaskSound c' := by
    have hcms5 : ColdMaskSound c5 := h5cms hcms2
    rw [hc'eq]; exact hcms5
  have hnow' : c'.now = c.now := by rw [hc'eq]; change c5.now = _; rw [hc5shape]; exact hnow2
  have hidle' : c'.idle = c.idle := by rw [hc'eq]; change c5.idle = _; rw [hc5shape]; exact hidle2
  have hkam' : c'.keep_alive_ms = c.keep_alive_ms := by
    rw [hc'eq]; change c5.keep_alive_ms = _; rw [hc5shape]; exact hkam2
  have hutm' : c'.user_timeout_ms = c.user_timeout_ms := by
    rw [hc'eq]; change c5.user_timeout_ms = _; rw [hc5shape]; exact hutm2
  have hrt' : c'.timers.retransmit = c2.timers.retransmit := by rw [hc'eq]; exact h5rt
  have hack' : c'.timers.ack = c.timers.ack := by rw [hc'eq]; exact h5ack.trans hack2
  have hpers' : c'.timers.persist = c2.timers.persist := by rw [hc'eq]; exact h5pers
  have htw' : c'.timers.time_wait = seq.FAR := by rw [hc'eq]; exact h5tw.trans htw2
  have htwf' : c'.incarnation.tw_at_far = false := by
    rw [hc'eq]; change c5.incarnation.tw_at_far = _; rw [hc5shape]; exact htwf2
  have hrtt' : c'.rtt = c2.rtt := by rw [hc'eq]; change c5.rtt = _; rw [hc5shape]
  have hretrans' : c'.retrans = c2.retrans := by rw [hc'eq]; change c5.retrans = _; rw [hc5shape]
  have hos' : c'.outstanding_since = c2.outstanding_since := by
    rw [hc'eq]; change c5.outstanding_since = _; rw [hc5shape]
  have hreopen' : c'.reopen = c2.reopen := by rw [hc'eq]; change c5.reopen = _; rw [hc5shape]
  have hsend' : c'.send = c2.send := by rw [hc'eq]; change c5.send = _; rw [hc5shape]
  have hagr' : c'.agreed = c2.agreed := by rw [hc'eq]; change c5.agreed = _; rw [hc5shape]
  have htm_eq : c'.timers = c5.timers := by rw [hc'eq]
  have hka_eq : c'.keep_alive_at = c5.keep_alive_at := by rw [hc'eq]
  have hut_eq : c'.user_timeout_at = c5.user_timeout_at := by rw [hc'eq]
  have hkao_eq : c'.keep_alive_owed = c5.keep_alive_owed := by rw [hc'eq]
  have hkaf_eq : c'.keep_alive_from = c5.keep_alive_from := by rw [hc'eq]
  have hlh_eq : c'.last_heard = c5.last_heard := by rw [hc'eq]
  have hpr_eq : c'.probes_unanswered = c5.probes_unanswered := by rw [hc'eq]
  -- Extract `c5.probes_unanswered = 0` when `c.idle = .On` directly from `hc3` (`alive.Conn.heard`).
  have hpr5_on : c.idle = .On → c5.probes_unanswered = 0#u8 := by
    intro hon0
    obtain ⟨c3', hc3', hc3eq, -⟩ := TcpLayerTopDataArriveAck.alive_heard_spec _ _ _ _ c2 c2.now
    rw [hc3] at hc3'; obtain rfl := TcpLayerArrive.ok_inj hc3'
    have h4pr : c4.probes_unanswered = c3.probes_unanswered := by
      by_cases hAS : isAcc = true ∧ c3.agreed.stamps = .On
      · obtain ⟨hA, hs⟩ := hAS
        obtain ⟨c4', hc4', hform⟩ := TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec _ _ _ _ c3 sg
          (by rw [hc3eq]; change c2.recv.next.val < _; rw [hrecv2]; exact env.next_lim)
        rw [hc4a hA hs] at hc4'; obtain rfl := TcpLayerArrive.ok_inj hc4'
        cases hst_sg : sg.stamps with
        | none => simp only [hst_sg] at hform; rw [hform]
        | some q =>
          simp only [hst_sg] at hform
          obtain ⟨_, _, hform'⟩ := hform
          split at hform' <;> rw [hform']
      · rw [hc4b (fun hA => by cases hs : c3.agreed.stamps; rfl; exact absurd ⟨hA, hs⟩ hAS)]
    have h5pr : c5.probes_unanswered = c4.probes_unanswered := by
      by_cases hce : isAcc = true ∧ ce = true ∧ c4.agreed.ecn = .On
      · obtain ⟨_, hm5, _⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec _ _ _ _
          { c4 with incarnation.ecn := { TcpLayerTopDataGeneralGo.tailEcn c4 sg with ece_owed := true } }
        rw [hc5a hce.1 hce.2.1 hce.2.2] at hm5; obtain rfl := TcpLayerArrive.ok_inj hm5; rfl
      · have hoff : isAcc = true → ce = true → c4.agreed.ecn = .Off := fun hA hc => by
          cases he : c4.agreed.ecn; rfl; exact absurd ⟨hA, hc, he⟩ hce
        rw [hc5b hoff]
    rw [h5pr, h4pr]
    exact (alive_heard_probes_unanswered (mem := mem) hc3).1 (hidle2.trans hon0)
  -- Also extract `c2.nagle`, `c2.opened`, `c2.tos`, `c2.hop_limit` from `arrive_ack_with_sync_total_spec`.
  have hcfg_keep : c'.nagle = c.nagle ∧ c'.opened = c.opened ∧ c'.tos = c.tos ∧ c'.hop_limit = c.hop_limit := by
    have hfl' : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
      rw [UScalarTy.Usize_numBits_eq]; have := env.flight_le
      rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
    obtain ⟨ack', st', c2', hst', _, hout', hin2'⟩ :=
      TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec _ _ _ _
        (bufLaw laws) (runsLaw laws) c sg sack sackLen env.state env.cold env.send_buf env.flight.planning env.sacked
        env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
        env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
        (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
        env.cong env.rtt_valid env.rtt_bounded hfl'
    rw [hgo] at hst'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hst')
    have inRangeFacts := hin2' (TcpEffect.AckInside.of_out hout' (by intro h; cases h))
    have hn2 := inRangeFacts.nagle_kept
    have hop2 := inRangeFacts.opened_kept
    have htos2 := inRangeFacts.tos_kept
    have hhop2 := inRangeFacts.hop_limit_kept
    rw [hc'eq]
    exact ⟨by change c5.nagle = _; rw [hc5shape]; exact hn2,
      by change c5.opened = _; rw [hc5shape]; exact hop2,
      by change c5.tos = _; rw [hc5shape]; exact htos2,
      by change c5.hop_limit = _; rw [hc5shape]; exact hhop2⟩
  have hidle_cl :
      (c'.user_timeout_at ≠ seq.FAR →
        c'.user_timeout_ms ≠ seq.FAR ∧ HasFourTuple c'.state ∧
        (c'.send.una.val < c'.send.max.val ∨
          (c'.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ c'.probes_unanswered.val))) ∧
      (c'.timers.idle ≠ seq.FAR →
        IdleEligibleOrUserTimeoutActive c' ∧
        ∃ t_arm, t_arm ≤ c'.now.val ∧ t_arm < c'.timers.idle.val) ∧
      (c'.timers.idle.val = min c'.keep_alive_at.val c'.user_timeout_at.val ∧
        (c'.keep_alive_ms = seq.FAR → c'.keep_alive_owed = conn.KeepAlive.No) ∧
        (c'.idle = conn.Idle.Off →
          c'.keep_alive_at = seq.FAR ∧ c'.user_timeout_at = seq.FAR ∧
          c'.keep_alive_owed = conn.KeepAlive.No) ∧
        (c'.idle = conn.Idle.On →
          c'.keep_alive_at.val = keepAliveDeadline c' ∧
          c'.user_timeout_at.val = userTimeoutDeadline c') ∧
        KaOwedDue c') ∧
      c'.keep_alive_from.val ≤ c'.now.val ∧ c'.last_heard.val ≤ c'.now.val ∧
      (c'.idle = .On → c'.probes_unanswered = 0#u8 ∧ c'.last_heard = c.now ∧ c'.keep_alive_from = c.now) := by
    cases hid0 : c.idle with
    | Off =>
      obtain ⟨e_tm, e_ka, e_ut, e_kao, e_kaf, e_lh, _⟩ := h5off (hidle2.trans hid0)
      obtain ⟨w1, w2, w3⟩ := hidleOff2 hid0
      obtain ⟨-, -, d_off, -⟩ := hNB.idle_deadlines_exact at_ c hslot
      obtain ⟨-, -, f_kao⟩ := d_off hid0
      have ka' : c'.keep_alive_at = seq.FAR := hka_eq.trans (e_ka.trans w2)
      have ut' : c'.user_timeout_at = seq.FAR := hut_eq.trans (e_ut.trans w3)
      have kao' : c'.keep_alive_owed = .No := hkao_eq.trans (e_kao.trans (hkao2.trans f_kao))
      have idl' : c'.timers.idle = seq.FAR := by rw [htm_eq, e_tm]; exact w1
      refine ⟨fun hne => absurd ut' hne, fun hne => absurd idl' hne,
        ⟨by rw [idl', ka', ut', Nat.min_self], fun _ => kao',
          fun _ => ⟨ka', ut', kao'⟩, (fun hon => by rw [hidle', hid0] at hon; cases hon),
          KaOwedDue.of_no kao'⟩,
        by rw [hkaf_eq, e_kaf, hkaf2, hnow']; exact o_kaf,
        by rw [hlh_eq, e_lh, hlh2, hnow']; exact o_lh,
        fun hon => by rw [hidle', hid0] at hon; cases hon⟩
    | On =>
      obtain ⟨e_kao, e_kaf, e_lh, hcl⟩ := h5on (hidle2.trans hid0)
        (by rw [hkam2]; exact o_kam) (by rw [hutm2]; exact o_utm)
        (by rw [hkam2, hutm2]; intro hb; rw [o_iff.mpr hb] at hid0; cases hid0)
        hisu2 (by rw [hnow2]; exact hos2)
      -- Transfer `IdleClauses c5` to `c'` (`c' = { c5 with ack_owed := true, owes := ... }`)
      have hcl' : IdleClauses c' := by
        rw [hc'eq]
        exact ⟨hcl.idle_min, hcl.ka_exact, hcl.ut_exact, hcl.ut_valid, hcl.idle_pos⟩
      refine ⟨hcl'.ut_valid, hcl'.idle_pos,
        ⟨hcl'.idle_min, (fun _ => hkao_eq.trans e_kao),
          (fun hoff => by rw [hidle', hid0] at hoff; cases hoff),
          (fun _ => ⟨hcl'.ka_exact, hcl'.ut_exact⟩), KaOwedDue.of_no (hkao_eq.trans e_kao)⟩,
        by rw [hkaf_eq, e_kaf, hnow2, hnow'],
        by rw [hlh_eq, e_lh, hnow2, hnow'],
        fun _ => ⟨hpr_eq.trans (hpr5_on hid0), hlh_eq.trans (e_lh.trans hnow2),
          hkaf_eq.trans (e_kaf.trans hnow2)⟩⟩
  refine ⟨hcms', hrt', hack', hpers', htw', htwf',
    by rw [hrt', hnow']; exact fun finite =>
        rtoFloorOf_kept (fun on => by rw [hc'eq]; change c5.ecn.timer_hold = true; rw [h5ecn]; exact on)
          hrtt' (hrto2 finite),
    by rw [hpers', hnow']; exact hpersF2,
    by intro hf; rw [hpers'] at hf; rw [hsend', hagr', hpers']; exact hpersW2 hf,
    hidle_cl.1, hidle_cl.2.1, hidle_cl.2.2.1, ?wake,
    by rw [hreopen']; exact hftw2,
    by rw [hkam']; exact o_kam, by rw [hutm']; exact o_utm,
    by rw [hidle', hkam', hutm']; exact o_iff,
    by rw [hrtt']; exact hrlo2, by rw [hrtt']; exact hrhi2,
    hidle_cl.2.2.2.1, by rw [hretrans', hnow']; exact hus2,
    by rw [hos', hnow']; exact hos2, hidle_cl.2.2.2.2.1,
    by rw [hretrans', hnow']; exact hps2,
    hidle', by rw [hc'eq]; change c5.ack_delay_ms = _; rw [hc5shape],
    by rw [hc'eq]; change c5.challenge = _; rw [hc5shape],
    by rw [hc'eq]; change c5.tx_base_sum = _; rw [hc5shape],
    by rw [hc'eq]; change c5.tx_max_len = _; rw [hc5shape],
    hcfg_keep.1, hcfg_keep.2.1, hcfg_keep.2.2.1, hcfg_keep.2.2.2,
    hkam', hutm', hidle_cl.2.2.2.2.2, hos',
    by rw [hc'eq]; change c5.probe_answered = _; rw [hc5shape]⟩
  case wake =>
    rw [htm_eq]
    rcases h5wake with hw | hw
    · exact hw
    · rw [hw]
      rcases hwake2 with hw2 | hw2
      · exact hw2
      · rw [hw2]; exact hNB.timers_wake_eq at_ c hslot

end Infrastructure

#print axioms peerFin_ack_stage_timers

#print axioms peerFin_closeWait_dup_timers


end TcpLayerTopCloseArrivePeerFinResidual
