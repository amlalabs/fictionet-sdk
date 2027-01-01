import TcpProtoSpec.Progress
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowDefs.WindowWaitsSent
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Frame.Host.Due
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Facts.SentCursorTimeout
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Probing
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Walk.Kept
import TcpLayer.Lemmas.Timers.Emit.Row.HoldSpecWithTimestampWake
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowSackCongAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Deadlines
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.SentPostSpec.SentPostSpec
import TcpLayer.Lemmas.Timers.Tick.Reads
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Effect.Output.Constants
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopTimersRowEmitResidual: ChangedNotBefore after the emit -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Part Fld Obs RowAgree Inc.appendOwn appendOwn_log appendOwn_entries
  appendOwn_proto NonOpenOf hostQuiet_kept)
open TcpLayerTopFrameHost (SlotStep slot_after slot_before
  active_before active_after recordId_eq)
open TcpLayerTopFrameHostRows (ChangedRows nextStart_ne_listen)
open TcpLayerTopFrameHostDue (ChangedNotBefore ChangedDue NoNewAck)
open TcpLayerTopRowsInvPlus (RecordsInv RowRecords RowsInvPlus TcpTopInvPlus
  recordsInv_after)
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopTimersBurstHost (PreparedRowReady build_header_and_len)
open TcpLayerTopTimersBurstSent (PlanFacts SentCursor sent_cursor sent_retransmit_timer
  sent_retransmit_armed sent_retransmit_armed_of_finite_hold sent_established_fin_frame)
open TcpLayerTopTimersAuxRfc (TimerAuxEntry)
open TcpLayerTopTimersRowEmit (rowNet SentCorePreserved emitChangedParts rowSendMore emitCallsEvs
  AuxTraceChainOk prepare_row_origin_spec emit_row_exec_spec emit_row_wire_spec)
open TcpLayerTopTimersRowEmitInputs (emit_open_local_addr emit_open_source_sel_of_no_wildcard
  emit_locAddr_of_consistent emit_isn_non_first_syn emit_isn_seated_at_clock
  reopenOkUntimed_snoc_sent_opened emitAuxNil emitBaseKeptObs sentCore_four_not_tw
  rowPathCong_after_emit rowSackCong_after_emit)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmitResidual

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section PostSlot

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- **100% unconditional `ChangedNotBefore` discharge** across `Layer.emit`. -/
theorem changedNotBefore_after_emit
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize}
    {row row' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
    {tx : Tx} {more : SendMore} {end1 : U64}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s' cs l)
    (hNB : NotBeforeInv deviceMtu mem laws s' cs l)
    (hslot : SlotSome mem s' at_ row)
    (_hclk : s''.clock = s'.clock)
    (ready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built hd.len)
    (hnow : row.now = s'.clock)
    (hsent : output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built s'.clock = ok row')
    (hcore : SentCorePreserved row row')
    (hcur : SentCursor row s'.built.plan row' end1)
    (hpost : SentPost (bufLaw laws) row row' s'.built s'.clock end1)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hrm0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (_hrm' : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws)
      (l ++ emitCallsEvs (slotRecordId at_ row) inc.pair s'.clock.val tx more emitAuxNil)
      (slotRecordId at_ row) row' (Inc.appendOwn inc [.entry (.sent tx more)]))
    (starts : 0 < s'.built.plan.text.val ∨ (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8 →
      row.incarnation.send.una.val ≤ s'.built.plan.seq.val) :
    let nm := slotRecordId at_ row
    let evs := emitCallsEvs nm inc.pair s'.clock.val tx more emitAuxNil
    let sfx : List (Ev Msg) := [.entry (.sent tx more)]
    let inc2 := Inc.appendOwn inc sfx
    let cs' := TcpLayerTopTimersTickReads.csAppend cs nm init inc sfx
    ChangedNotBefore deviceMtu mem laws s'' cs' (l ++ evs) at_ row' inc2 := by
  intro nm evs sfx inc2 cs'
  have hft : HasFourTuple row.state := ready.live
  have hft' : HasFourTuple row'.state := hcore.hasFourTuple_iff.mpr hft
  have hnc : row.state ≠ .Closed := fun hc => by rw [hc] at hft; exact hft
  have hact0 : ActiveRowInc deviceMtu mem laws s' cs l at_ row inc :=
    ⟨hslot, hnc, by rw [hcs_nm]; simp, hrm0⟩
  have hwf0 := hRows.slot_wf at_ row hslot
  have w_ka := hwf0.keep_alive_ms_ok
  have w_ut := hwf0.user_timeout_ms_ok
  have w_idl := hwf0.idle_off_iff
  have w_ft0 := hwf0.connected
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, f_rto_lo, f_rto_hi,
    f_kaf, _, f_os, f_lh, _, _, _, _, _, _, _, _, _⟩ := w_ft0 hft
  have hfar_val : seq.FAR.val = 18446744073709551615 := seq.FAR_val
  have hu64_max : U64.max = 18446744073709551615 := by simp [U64.max, UScalar.max, U64.numBits]
  have htw_iff := hcore.closing_state.2
  have hproto' : inc2.proto = inc.proto ++ [.sent tx] := by rw [appendOwn_proto]; rfl
  have hag' : inc2.agreed = inc.agreed := TcpLayerTopFrame.appendOwn_agreed _ _
  have hidle_kaf' : row'.keep_alive_from.val ≤ row'.now.val := by
    dsimp only [conn.Conn.keep_alive_from]
    rw [hcore.now_eq]
    cases hi : row.incarnation.idle
    · rw [(hpost.idle_off hi).2.2.2.2.2]; exact f_kaf
    · rcases (hpost.idle_on hi).2.2.2.1 with h1 | h2
      · rw [h1]; exact f_kaf
      · rw [h2, hnow]
  have hidle_os' : row'.retrans.retry_since.val ≤ row'.now.val := by
    dsimp only [conn.Conn.retrans]
    rw [hcore.now_eq]
    rcases hpost.retry_since with kept | restarted
    · rw [kept]; exact f_os
    · rw [restarted, hnow]
  have hidle_lh' : row'.last_heard.val ≤ row'.now.val := by
    dsimp only [conn.Conn.last_heard]
    rw [hcore.last_heard_eq, hcore.now_eq]; exact f_lh
  refine
    { rto_floor := fun _ hne => ?_
      persist_floor := fun _ hne => ?_
      persist_at_una := fun _ hne => ?_
      time_wait_exact := fun _ htw' => ?_
      time_wait_only := fun hntw' => ?_
      user_timeout_valid := fun hut => ?_
      idle_positive_and_eligible := fun hid => ?_
      idle_deadlines_exact := ?_
      rtt_min_floor := by
        dsimp only [conn.Conn.rtt_config]; rw [hcore.rtt_config_eq]; exact hNB.rtt_min_floor at_ row hslot
      timers_wake_eq := hpost.wake_eq (hNB.timers_wake_eq at_ row hslot) }
  · -- `rto_floor`
    obtain ⟨_, _, hret, _, _⟩ := sent_retransmit_timer _ _ _ _ s'.clock row row' s'.built ready.rto_ge hsent
    dsimp only [conn.Conn.timers, conn.Conn.rtt] at hne ⊢
    rcases hret with hkept | halloc | stops
    · rw [hcore.now_eq, hkept]
      exact rtoFloorOf_kept (fun held => hcore.ecn_hold_eq.trans held) hcore.rtt_eq
        (hNB.rto_floor at_ row inc hact0 (by dsimp only [conn.Conn.timers]; rwa [← hkept]))
    · refine ⟨s'.clock.val, by rw [hcore.now_eq, hnow], ?_⟩
      have hrto : 1000 ≤ row.incarnation.rtt.rto.val := ready.rto_ge
      have hne_v : row'.incarnation.timers.retransmit.val ≠ seq.FAR.val :=
        fun h => hne (UScalar.eq_of_val_eq h)
      have floor := rtoFloorOf_le row'
      dsimp only [conn.Conn.rtt] at floor
      rw [hcore.rtt_eq] at floor
      rw [halloc, hu64_max, hfar_val] at hne_v ⊢
      omega
    · exact absurd stops.stopped hne
  · -- `persist_floor`
    have hp := hpost.persist_eq
    dsimp only [conn.Conn.timers] at hne ⊢
    by_cases hclr : (¬ TcpLayerTopTimersWaits.Waits row' ∨
        row'.incarnation.send.max ≠ row'.incarnation.send.una)
    · exact absurd (hp.1 hclr) hne
    · have hpos : TcpLayerTopTimersWaits.Waits row' ∧
          row'.incarnation.send.max = row'.incarnation.send.una := by
        exact ⟨Classical.not_not.mp (fun none => hclr (Or.inl none)),
          Classical.not_not.mp (fun hne_nu => hclr (Or.inr hne_nu))⟩
      have armed {wait : Nat} (pos : 1 ≤ wait)
          (set : row'.incarnation.timers.persist.val = min (s'.clock.val + wait) seq.FAR.val) :
          ∃ start, start ≤ row'.now.val ∧ min (start + 1) seq.FAR.val ≤ row'.incarnation.timers.persist.val :=
        ⟨s'.clock.val, by rw [hcore.now_eq, hnow], set ▸ min_le_min_right _ (Nat.add_le_add_left pos _)⟩
      rcases hp.2 hpos with ⟨hkept, hne0⟩ | starts | probed
      · rw [hcore.now_eq, hkept]
        exact hNB.persist_floor at_ row inc hact0 hne0
      · refine armed ?_ starts
        unfold TcpLayerTopTimersEmitRow.persistDelay
        rw [hcore.rtt_eq, output.SWS_OVERRIDE_MS_val]
        have hrto : 1000 ≤ row.incarnation.rtt.rto.val := ready.rto_ge
        split <;> omega
      · refine armed ?_ probed
        have hrto : 1000 ≤ row.incarnation.rtt.rto.val := ready.rto_ge
        rw [sentProbeMs_val (congrArg (·.maximum) (hNB.rtt_min_floor at_ row hslot).2), TcpEffect.rtoMs_val, hfar_val]
        split
        · omega
        · rename_i running
          have : row.retrans.probe_ms.val ≠ 0 := fun zero => running (UScalar.eq_of_val_eq zero)
          omega
  · -- `persist_at_una`
    exact .inl ⟨not_not.mp fun flight => hne (hpost.persist_eq.1 (.inr flight)),
      not_not.mp fun none_ => hne (hpost.persist_eq.1 (.inl none_))⟩
  · -- `time_wait_exact`
    have htw : row.state = .TimeWait := htw_iff.mp htw'
    have htw_proto : timeWait inc.agreed inc.proto = true := by
      have hst0 := hrm0.state_sync hft
      rw [htw] at hst0
      exact (by simpa using hst0 : timeWait inc.agreed inc.proto = true ∧ _).1
    dsimp only [conn.Conn.timers, conn.Conn.tw_at_far]
    rw [hag', hproto', twAnchor_snoc_sent_in_tw _ _ _ htw_proto,
      hcore.time_wait_eq, hcore.tw_at_far_eq]
    exact hNB.time_wait_exact at_ row inc hact0 htw
  · -- `time_wait_only`
    dsimp only [conn.Conn.timers, conn.Conn.tw_at_far]
    rw [hcore.time_wait_eq, hcore.tw_at_far_eq]
    exact hNB.time_wait_only at_ row hslot
      ⟨fun htw => hntw'.1 (htw_iff.mpr htw),
        hntw'.2.imp (fun no waiting => no (hcore.closing_state.1.mpr waiting))
          (fun owner => hcore.orphaned_eq ▸ owner)⟩
  · -- `user_timeout_valid`
    dsimp only [conn.Conn.user_timeout_at, conn.Conn.user_timeout_ms, conn.Conn.keep_alive_ms,
      conn.Conn.send, conn.Conn.probes_unanswered] at hut ⊢
    cases hi : row.incarnation.idle with
    | Off =>
      -- With the idle timers off the user timeout is `FAR` before the step and after it.
      have hut_eq := (hpost.idle_off hi).2.1
      rw [hut_eq] at hut
      obtain ⟨-, -, d_off, -⟩ := hNB.idle_deadlines_exact at_ row hslot
      exact absurd (d_off hi).2.1 hut
    | On =>
      have hut_val := (hpost.idle_on hi).2.1
      have hlt_far : row'.incarnation.user_timeout_at.val < seq.FAR.val := by
        have hle : row'.incarnation.user_timeout_at.val ≤ seq.FAR.val := by
          have := row'.incarnation.user_timeout_at.hBounds; rw [hfar_val]; simp [UScalarTy.numBits] at this; omega
        have hne_v : row'.incarnation.user_timeout_at.val ≠ seq.FAR.val := fun h => hut (UScalar.eq_of_val_eq h)
        omega
      rw [hut_val] at hlt_far
      have hut_pos : row'.user_timeout_ms ≠ seq.FAR → 1 ≤ row'.user_timeout_ms.val := by
        dsimp only [conn.Conn.user_timeout_ms]
        rw [hcore.settings_eq]; intro h; rcases w_ut with h0 | ⟨h1, _⟩; exact absurd h0 h; exact h1
      obtain ⟨hut_ne, _, _, hdisj, _⟩ := userTimeoutDeadline_lt_far row' hlt_far hft' hut_pos
      exact ⟨hut_ne, hft', hdisj⟩
  · -- `idle_positive_and_eligible`
    cases hi : row.incarnation.idle with
    | Off =>
      have hi_eq := (hpost.idle_off hi).2.2.1
      dsimp only [conn.Conn.timers] at hid
      rw [hi_eq] at hid
      obtain ⟨h1, _, h3, _⟩ := hNB.idle_deadlines_exact at_ row hslot
      obtain ⟨hka_f, hut_f, _⟩ := h3 hi
      exfalso; apply hid; apply UScalar.eq_of_val_eq
      dsimp only [conn.Conn.timers, conn.Conn.keep_alive_at, conn.Conn.user_timeout_at] at h1 hka_f hut_f
      rw [h1, hka_f, hut_f, Nat.min_self]
    | On =>
      obtain ⟨hka_dl, hut_dl, hid_min, _, _⟩ := hpost.idle_on hi
      have hlt_far : row'.incarnation.timers.idle.val < seq.FAR.val := by
        dsimp only [conn.Conn.timers] at hid
        have hle : row'.incarnation.timers.idle.val ≤ seq.FAR.val := by
          have := row'.incarnation.timers.idle.hBounds; rw [hfar_val]; simp [UScalarTy.numBits] at this; omega
        have hne_v : row'.incarnation.timers.idle.val ≠ seq.FAR.val := fun h => hid (UScalar.eq_of_val_eq h)
        omega
      rw [hid_min] at hlt_far
      have hka_pos : row'.keep_alive_ms ≠ seq.FAR → 1 ≤ row'.keep_alive_ms.val := by
        dsimp only [conn.Conn.keep_alive_ms]
        rw [hcore.settings_eq]; intro h; rcases w_ka with h0 | ⟨h1, _⟩; exact absurd h0 h; exact h1
      have hut_pos : row'.user_timeout_ms ≠ seq.FAR → 1 ≤ row'.user_timeout_ms.val := by
        dsimp only [conn.Conn.user_timeout_ms]
        rw [hcore.settings_eq]; intro h; rcases w_ut with h0 | ⟨h1, _⟩; exact absurd h0 h; exact h1
      have hka_arm : row'.incarnation.keep_alive_at.val < seq.FAR.val →
          (row'.keep_alive_at ≠ seq.FAR ∧ row'.keep_alive_ms ≠ seq.FAR ∧
           row'.keep_alive_owed = conn.KeepAlive.No ∧
           (row'.state = .Established ∨ row'.state = .CloseWait ∨ row'.state = .FinWait2) ∧
           row'.send.max = row'.send.una) ∧
          row'.keep_alive_from.val < row'.incarnation.keep_alive_at.val := by
        intro hlt
        obtain ⟨hka_ne, howed, helig, hmu, hprog⟩ :=
          keepAliveDeadline_lt_far row' (hka_dl ▸ hlt) hka_pos
            (fun _ => Or.inl (by rw [hcore.settings_eq]; exact hwf0.keep_alive_intvl_ms_ok.1))
        exact ⟨⟨fun h => by dsimp only [conn.Conn.keep_alive_at] at h; rw [h] at hlt; exact absurd hlt (Nat.lt_irrefl _),
          hka_ne, howed, helig, hmu⟩, hka_dl.symm ▸ hprog⟩
      have hut_arm : row'.incarnation.user_timeout_at.val < seq.FAR.val →
          (row'.user_timeout_at ≠ seq.FAR ∧ row'.user_timeout_ms ≠ seq.FAR ∧
           HasFourTuple row'.state ∧
           ¬ (row'.send.window = 0#u64 ∧ TcpEffect.resendAnswered row' = true ∧
              row'.send.una ≠ row'.send.iss) ∧
           (TcpEffect.undelivered row' = true ∨
            (row'.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row'.probes_unanswered.val))) ∧
          min (min row'.retrans.retry_since.val row'.retrans.probe_since.val) row'.keep_alive_from.val < row'.incarnation.user_timeout_at.val := by
        intro hlt
        obtain ⟨hut_ne, _, hnz, hdisj, hprog⟩ :=
          userTimeoutDeadline_lt_far row' (hut_dl ▸ hlt) hft' hut_pos
        exact ⟨⟨fun h => by dsimp only [conn.Conn.user_timeout_at] at h; rw [h] at hlt; exact absurd hlt (Nat.lt_irrefl _),
          hut_ne, hft', hnz, hdisj⟩, hut_dl.symm ▸ hprog⟩
      have h_elig : IdleEligibleOrUserTimeoutActive row' := by
        refine ⟨by dsimp only [conn.Conn.idle]; rw [hcore.idle_eq]; exact hi, ?_⟩
        by_cases hka_lt : row'.incarnation.keep_alive_at.val < seq.FAR.val
        · exact Or.inl (hka_arm hka_lt).1
        · exact Or.inr (hut_arm (by omega)).1
      refine ⟨h_elig, min row'.keep_alive_from.val (min (min row'.retrans.retry_since.val row'.retrans.probe_since.val) row'.keep_alive_from.val),
        by omega, ?_⟩
      dsimp only [conn.Conn.timers]
      rw [hid_min]
      apply Nat.lt_min.mpr
      constructor
      · by_cases hka_lt : row'.incarnation.keep_alive_at.val < seq.FAR.val
        · have := (hka_arm hka_lt).2; omega
        · have := (hut_arm (by omega)).2; omega
      · by_cases hut_lt : row'.incarnation.user_timeout_at.val < seq.FAR.val
        · have := (hut_arm hut_lt).2; omega
        · have := (hka_arm (by omega)).2; omega
  · -- `idle_deadlines_exact`
    have hdue' : KaOwedDue row' := by
      intro ho hm
      obtain ⟨hcO, hnka⟩ := TcpLayerTopTimersBurstSent.sent_keep_alive_owed _ _ _ _ s'.clock row row'
        s'.built hsent ho
      have hlka := TcpLayerTopTimersBurstSent.sent_last_keep_alive _ _ _ _ s'.clock row row' s'.built
        hsent
      rw [ite_eq_right hnka] at hlka
      have hkaf : row'.incarnation.keep_alive_from = row.incarnation.keep_alive_from := by
        rw [hpost.keep_alive_from_eq]
        cases hi : row.incarnation.idle with
        | Off => rfl
        | On =>
          dsimp only
          rw [ite_eq_right (fun h => hnka ⟨hi, h⟩)]
      have hmax : row.send.max = row.send.una := by
        have h1 := hcur.max_val
        have h2 := hcur.una
        have h3 := ready.una_max
        have hm' : row'.incarnation.send.max.val = row'.incarnation.send.una.val := by
          change row'.send.max = row'.send.una at hm
          rw [hm]
        apply UScalar.eq_of_val_eq
        change row.incarnation.send.max.val = row.incarnation.send.una.val
        rw [h2] at hm'
        change row.incarnation.send.una.val ≤ row.incarnation.send.max.val at h3
        omega
      obtain ⟨_, _, _, _, d5⟩ := hNB.idle_deadlines_exact at_ row hslot
      obtain ⟨k1, k3, k4⟩ := d5 hcO hmax
      have hpu : row'.incarnation.probes_unanswered = row.incarnation.probes_unanswered := by
        rw [hpost.probes_unanswered_eq]
        cases hi : row.incarnation.idle
        · rfl
        · dsimp only
          rw [ite_eq_right (fun h => hnka ⟨hi, h⟩)]
      have hlh : row'.incarnation.last_heard = row.incarnation.last_heard := hcore.last_heard_eq
      have hms : row'.keep_alive_ms = row.keep_alive_ms := by
        change row'.settings.keep_alive_ms = row.settings.keep_alive_ms
        rw [hcore.settings_eq]
      have hrtt : row'.rtt.rto = row.rtt.rto := by
        change row'.incarnation.rtt.rto = row.incarnation.rtt.rto
        rw [hcore.rtt_eq]
      have hnow' : row'.now = row.now := hcore.now_eq
      change (row'.incarnation.probes_unanswered.val = 0 →
          row'.incarnation.keep_alive_from.val + row'.keep_alive_ms.val ≤ row'.now.val ∧
          row'.incarnation.keep_alive_from.val + row'.keep_alive_ms.val < seq.FAR.val) ∧
        (row'.incarnation.last_keep_alive ≠ seq.FAR →
          row'.incarnation.last_keep_alive.val + row'.rtt.rto.val ≤ row'.now.val) ∧
        (TcpEffect.KeepAliveReady row' → RowReadyOrDeferred row')
      rw [hpu, hkaf, hms, hrtt, hnow', hlka]
      refine ⟨k1, k3, fun ⟨eligible, _, quiet⟩ => ?_⟩
      have shut : TcpEffect.probing row = false := by
        rw [← quiet]
        refine (TcpLayerTopTimersBurstSent.sent_probing hsent (fun used => ?_) ready.plan_facts.seq_le_max).symm
        have past := starts used
        have more : end1.val ≠ s'.built.plan.seq.val := fun same => hcur.end_ne.mpr used (UScalar.eq_of_val_eq same)
        have flat := congrArg UScalar.val hm
        have flat' := congrArg UScalar.val hmax
        have := hcur.end_val
        have := hcur.max_val
        dsimp only [conn.Conn.send] at flat flat'
        rw [hcur.una] at flat
        omega
      have how : row'.owes = row.owes := hpost.owes_kept (.inr (.inr (.inr (.inl ho))))
      have stateKept : row.incarnation.state = row'.incarnation.state := by
        rcases hcore.state_step with e | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩
        · exact e.symm
        all_goals
          rw [e] at eligible; rcases eligible with h | h | h <;> cases h
      rcases k4 ⟨stateKept ▸ eligible, hmax, shut⟩ with ready | deferred
      · exact .inl (how.trans ready)
      · exact .inr (by dsimp only [conn.Conn.cold_mask] at deferred ⊢; rw [hcore.deferred_bit_eq]; exact deferred)
    dsimp only [conn.Conn.timers, conn.Conn.keep_alive_at, conn.Conn.user_timeout_at,
      conn.Conn.keep_alive_ms, conn.Conn.keep_alive_owed, conn.Conn.idle]
    cases hi : row.incarnation.idle with
    | Off =>
      obtain ⟨h1, h2, h3, h4, _, _⟩ := hpost.idle_off hi
      obtain ⟨d1, d2, d3, _⟩ := hNB.idle_deadlines_exact at_ row hslot
      dsimp only [conn.Conn.timers, conn.Conn.keep_alive_at, conn.Conn.user_timeout_at,
        conn.Conn.keep_alive_ms, conn.Conn.keep_alive_owed, conn.Conn.idle] at d1 d2 d3
      refine ⟨by rw [h1, h2, h3]; exact d1,
        (fun hk => by rw [hcore.settings_eq] at hk; rw [h4]; exact d2 hk),
        (fun _ => by rw [h1, h2, h4]; exact d3 hi),
        (fun hon => by rw [hcore.idle_eq, hi] at hon; cases hon), hdue'⟩
    | On =>
      obtain ⟨h1, h2, h3, _, h4⟩ := hpost.idle_on hi
      refine ⟨h3,
        (fun hk => by rw [hcore.settings_eq] at hk; exact h4 hk),
        (fun hoff => by rw [hcore.idle_eq, hi] at hoff; cases hoff),
        (fun _ => ⟨h1, h2⟩), hdue'⟩

end PostSlot

#print axioms changedNotBefore_after_emit

end TcpLayerTopTimersRowEmitResidual
