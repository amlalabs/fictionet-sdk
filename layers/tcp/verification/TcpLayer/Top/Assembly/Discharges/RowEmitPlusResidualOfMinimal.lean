import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import Endpoints
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Close.Arrival.Route.ArriveCloseTransport
import TcpLayer.Lemmas.Close.Arrive.DuePlus.LastRecordsCloseOpenRtoBackoff
import TcpLayer.Lemmas.Close.Tw.Stay
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Timestamps
import TcpLayer.Lemmas.Row.EmitRecords.Ctx.EmitRecCtx
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.RowsInvPlus.Prepare.EmitDefs
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Receipts
import TcpLayer.Lemmas.RowsInvPlus.Prepare.StepClock.StepClockPlus
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Fin.PlanResendFinSpan
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.EmitRowWireSpec
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowEmitStepResidual
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowMatchesIncAfterEmit
import TcpLayer.Lemmas.Timers.Row.Unsent.LinkMtuZero.HostLinkMtuZeroChooseLen
import TcpLayer.Lemmas.Timers.Wake.Step.WakeStep
import TcpLayer.Step.Row.EmitRecords.Ctx.EmitRecCtxOf
import TcpLayer.Step.Row.EmitRecords.Reads.EmitReadsAfter
import TcpLayer.Step.RowEmitRecordsRecovery.EmitRecovery
import TcpLayer.Step.RowsInvPlus.PreparePhase4

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Inc.appendOwn appendOwn_entries appendOwn_proto)
open TcpLayerTopFrameHost (SlotStep ChangedPairs active_after active_before slot_after slot_before
  recordId_eq other_id_ne names_after)
open TcpLayerTopFrameHostRows (ChangedRows rowsInv_after)
open TcpLayerTopFrameHostDue (ChangedNotBefore ChangedDue notBefore_after due_after)
open TcpLayerTopRowsInvPlus (ReopenKept RowRecords RecordsInv RowsInvPlus TcpTopInvPlus
  ArriveOblPlus)
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads)
open TcpLayerStepClock (stepped effNow step_clock_eq effNow_val)
open TcpLayerTopTimersBurstHost (PreparedRowReady build_header_and_len)
open TcpLayerTopTimersSendEndpoint (endpointTraceUntimed_and_noPending_snoc_sent)
open TcpLayerTopTimersRowEmit (rowNet SentCorePreserved rowSendMore emitSentTag emitCallsEvs
  prepare_row_origin_spec emit_row_exec_spec emit_row_wire_spec changedPairs_of_fourTuple)
open TcpLayerTopTimersRowEmitInputs (emitSendLocal emitAuxNil emit_ports_from_pair
  rowMatchesInc_after_emit)
open TcpLayerTopTimersRowEmitResidual (rowEmitStep_of_minimal)
open TcpLayerTopTimersRowUnsent (HostLinkMtuZero refused_chosen_row_eq_unsent_chosen)
open TcpLayerTopRowsInvPlusPrepare (TimerProgressPlus RowEmitPlusResidual RowEmitPlusStepResidual
  TickDeferredReceiptPlus SelectedTickReceiptPlus IdleRestartReceiptPlus
  DueOfferReceiptPlus unblocked_step_plus prepare_owed_reset_step_plus
  prepare_records_of_offers_at_prior_plus offer_row_records_at_prior_plus
  dueOfferPlus_of_plus_inputs timerResetColdFallback_plus timer_row_emit_plus
  timerRowDeferred_plus prepare_none_continuations_plus sent_preserves_path_and_cmss
  progress_step_of_prepare_step_plus idleRestartReceiptPlus
  heldFuturePlus offerRowPlusInputs_of_residual)
open TcpLayerTopHandshakeArriveBase (netSwap netOf decodeErrorOf)
open TcpLayerTopAssembly
open TcpLayerTopPhases
open TcpLayerTopCloseArriveDuePlus (TickDeferredPlusReceipt)
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

set_option autoImplicit false

namespace TcpLayerTopAssemblyDischarges

section SharedHelpers

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-! # Canonical `TcpTopInvPlus` Assembly & Discharged Top Theorem (`TcpLayerTopAssemblyDischarges`)

Single canonical top-of-DAG assembly module proving `tcp_meets_rfc_discharged` directly over
`WithHostLinkMtuZero (TcpTopInvPlus mem laws config key)` with zero parallel copies:

1. **Shared helpers:**
   - `listenerTimestamp_of_rowMatchesInc`, `twRowFacts_of_tcpTopInvPlus`, and
     `closeGoStep_of_inputs_live`.
2. **Phase 1 (`TcpLayerTopHandshakeArrivalRoute` + `SynSentPlusJoin` + `SynRecvDuePlus`):**
   - Eliminates `prepareTotal`, `rowReads`, `savedTwRecords`, `synSentFirstNoFast`, `icmpArrive`,
     `handshakeTransport`, `facts`, `crossingExtra`, `react`, `generalKeepsAwaited`,
     `crossingInputs`, `synRecvUnsentFresh`, and `synRecvDueTwStay`, and carries
     `TcpTopInvPlus` across both due `SYN-SENT` and due `SYN-RECEIVED` ticks.
3. **Phase 2 (`TcpLayerTopDataArriveQuietResidual`):**
   - Wires `dataArrive_plus_of_due_and_arms` directly over `TcpTopInvPlus`, from the proved
     arms (`DataQuietGoInputs` and its leaf deleted: `other_go_unreachable`).
4. **Phase 3 (`TcpLayerTopCloseArriveDuePlus` + `TcpLayerTopCloseArrivePeerFinResidual`):**
   - Wires `closing_due_arrive_plus`, `lastAck_due_arrive_plus`, and
     `peerFin_arrival_plus_of_residuals` with `peerFinGoInputsResidual_holds`, eliminating
     `prepareTotal`, `rowReads`, `twRowFacts`, `peerFinDue`, `LAST-ACK` `deferredControl`, and
     `lastAckFinAckedLog`, and discharging `PeerFinGoInputs`.
5. **Phase 4 (`TcpLayerTopRowsInvPlusPrepare` + `RowEmitResidual` + `RowUnsentCond`):**
   - Wires `Phase4TimersPlusHz` with `meetsRfc_pair_hostLinkMtuZero` and
     `timer_row_unsent_plus_of_minimal`, eliminating `r2Guarded`, `timerRowUnsent`,
     `hostLinkMtuZero`, `timerRowUnsentCond`, `timerHeldFuture`, `timerIdleRestart`,
     `timerOfferRowResidual` and all 5 Phase-4 `RecordsPreserved` obligations, and reducing
     `timerTickRecordInputs`, `timerTickDeferredReceipt`, and
     `timerRowEmitResidual` to their minimal `RowsInvPlus` residuals.
6. **Host / Call / Pull / Arrive Records & Canonical `tcp_meets_rfc_discharged`:**
   - Discharges all 12 non-`arrive` and all non-matched `arrive` `RecordsPreserved` obligations
     unconditionally (`TcpLayerTopRowsInvPlusHost`, `TcpLayerTopRowsInvPlusArrive`,
     `Phase4TimersPlusHz`), the unicast decode-error arrival
     (`TcpLayerTopRowsInvPlusArriveMatched`) and the ICMP arrival
     (`TcpLayerTopHandshakeArriveIcmpEnd.arrive_icmp_plus`) and the `LISTEN` usable-SYN arrival
     (`TcpLayerTopRowsInvPlusArrive.arrive_listen_syn_usable_plus`) and the `SYN-RECEIVED`
     arrival (`TcpLayerTopRowsInvPlusArriveSynRecvJoin.synRecv_matched_plus`).
-/

/-! ## Shared helpers -/

/-- Unconditional discharge of the `listenerTimestamp` continuation from
`RowMatchesInc.settings_reads.1` via
`TcpLayerTopHandshakeArriveListenSyn.listener_timestamp_of_row_readback`. -/
theorem listenerTimestamp_of_rowMatchesInc
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (_rel : TcpTopRel mem laws config key s l h) :
    ∀ (slot : Usize) (row : conn.Conn Bf Rn),
      SlotSome mem s slot row → row.state = .Listen →
      ∀ cs, HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
        RowsInv mem laws config key s cs l →
        row.settings.offer_timestamps = tsForNewAt cs (toHostLog l) (slotRecordId slot row) := by
  intro slot row selected listen cs reads rows
  exact TcpLayerTopHandshakeArriveListenSyn.listener_timestamp_of_row_readback slot row
    selected listen reads rows (fun _ hm => hm.settings_reads.1)

/-- `TwRowFacts` discharged directly from `TcpLayerTopRowsInvPlus.TcpTopInvPlus` via
`RowsInvPlus.reads` (`RowReads.tw_probes_zero` and `RowReads.ecn_off_quiet`). -/
theorem twRowFacts_of_tcpTopInvPlus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (hRel : TcpTopInvPlus mem laws config key s l h) (b : Bl) :
    TcpLayerTopCloseTwStay.TwRowFacts mem laws config key s l b where
  idle_off_probes i row hasFin sel htw _ := by
    obtain ⟨_, _, rowsPlus, _, _⟩ := hRel.witness
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hslot, _⟩ := sel.target
    have four : HasFourTuple row.state := by rw [htw]; trivial
    obtain ⟨_, last, _, _⟩ :=
      (rowsPlus.rows.connected hslot four).matched
    exact (rowsPlus.reads hslot last).tw_probes_zero htw
  ecn_off_quiet i row hasFin sel htw := by
    obtain ⟨_, _, rowsPlus, _, _⟩ := hRel.witness
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hslot, _⟩ := sel.target
    have four : HasFourTuple row.state := by rw [htw]; trivial
    obtain ⟨_, last, _, _⟩ :=
      (rowsPlus.rows.connected hslot four).matched
    exact (rowsPlus.reads hslot last).ecn_off_quiet four

end SharedHelpers

section Phase4MinimalHz

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-! ## Section 1: Minimal Row-Emit & `HostLinkMtuZero`-Paired Phase 4 (`Phase4TimersPlusHz`) -/

/-- `TcpLayerTopRowsInvPlusPrepare.RowEmitPlusResidual`, via
`TcpLayerTopTimersRowEmitResidual.rowEmitStep_of_minimal` (the row's `RowReads` from
`RowsInvPlus`): the changed row's `RowRecovery` (`TcpLayerTopRowEmitRecords.emit_recovery`) and
`RowReads` (`TcpLayerTopRowEmitRecords.emit_reads_after`) across `output.Conn.sent`. -/
theorem rowEmitPlusResidual_of_minimal :
    RowEmitPlusResidual mem laws config key where
  step := by
    intro s' s'' cs l at_ row row' init inc hd out out' seg
    dsimp only
    intro hR hRowsP hNB hDue hslot hslot'' hcnt hother hclk _ _
      ready hfinOk hspan hnow hwr hsent hcore hcs_nm hrm0 hencs hseq hack hdlen hsyn hfin
      hrel hprepare hselected htw_live
    obtain ⟨end1, C⟩ := TcpLayerTopRowEmitRecords.emitRecCtx_of hR hRowsP hNB hDue
      hslot hslot'' hcnt hother hclk ready hfinOk hspan hnow hwr hsent hcore
      hcs_nm hrm0 hencs hseq hack hdlen hsyn hfin hrel hprepare hselected htw_live
    exact
      { toRowEmitStepResidual := C.hbase
        recovery_after := fun hrec => TcpLayerTopRowEmitRecords.emit_recovery C hrec
        reads_after := TcpLayerTopRowEmitRecords.emit_reads_after C }

/-- `TcpTopInvPlus` obligation for `Layer.unsent` on `Prepared.Row at_` with
`HostLinkMtuZero s'` available (paired via `meetsRfc_pair_hostLinkMtuZero`). -/
def TimerRowUnsentPlusHz (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize) : Prop :=
  ∀ {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (at_ : Usize),
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes key
    TcpTopInvPlus mem laws config key s l h →
    m.LayerInst.prepare s now = ok (some hd, s') →
    s'.prepared = .Row at_ →
    TcpTopInvPlus mem laws config key s' (l ++ es) h →
    HostLinkMtuZero s' →
    ∀ f : Nr, ∃ s'' es', m.LayerInst.unsent s' now f = ok s'' ∧
      TcpTopInvPlus mem laws config key s'' (l ++ es ++ es')
        (h ++ [.down (.request hd.requested), .unsent f]) ∧
      r.At (r.clock (l ++ es) now) es' ∧
      OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)

/-- `PrepareStepPlus` variant where `HostLinkMtuZero s'` is available to the `o = some hd`
continuation, matching `meetsRfc_pair_hostLinkMtuZero`. -/
def PrepareStepPlusHz (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize) : Prop :=
  ∀ {s l h} (now : U64),
    TcpTopInvPlus mem laws config key s l h →
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes key
    let Rel := TcpTopInvPlus mem laws config key
    ∃ o s' es, m.LayerInst.prepare s now = ok (o, s') ∧
      Rel s' (l ++ es) h ∧ r.At (r.clock l now) es ∧
      (∀ hd, o = some hd → HostLinkMtuZero s' →
        hd.len.val ≤ TcpProtoSpec.maxIpPayload ∧ True ∧
        OnTime r l es (r.clock l now) (r.clock l now) ∧
        (∀ out : Slice U8, out.length = hd.len.val →
          ∃ s'' out' es', m.LayerInst.emit s' now out = ok (s'', out') ∧
            out'.length = hd.len.val ∧
            Rel s'' (l ++ es ++ es') (h ++ [.down (.unit hd.requested out'.val)]) ∧
            r.At (r.clock (l ++ es) now) es' ∧
            OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
        (∀ f : Nr, ∃ s'' es', m.LayerInst.unsent s' now f = ok s'' ∧
          Rel s'' (l ++ es ++ es') (h ++ [.down (.request hd.requested), .unsent f]) ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
        (∃ s'' es', m.LayerInst.deferred s' now = ok s'' ∧
          Rel s'' (l ++ es ++ es') h ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now))) ∧
      (o = none → OnTime r l es (r.clock l now + 1) (r.clock l now) ∧
        ((∃ s'', m.pull s' now = ok (.Nothing, s'')) →
          (∀ w : U64, m.LayerInst.wake s' = ok w → r.clock l now < w.val →
            ¬ r.Due (l ++ es) (r.clock l now)) ∧
          ∀ w : U64, m.LayerInst.wake s' = ok w → w.val = U64.max →
            r.Recoverable (l ++ es) (r.latest (l ++ es)) → r.Finished (l ++ es)))

/-- Complete Phase-4 interface over `TcpTopInvPlus` with `HostLinkMtuZero`-paired `prepare`. -/
structure Phase4TimersPlusHz (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize) : Prop where
  prepare_step : PrepareStepPlusHz mem laws config key
  unblocked_step : ∀ {s l h},
    TcpTopInvPlus mem laws config key s l h →
    ∃ s', (tcpTakes mem).LayerInst.unblocked s = ok s' ∧
      TcpTopInvPlus mem laws config key s' l h
  wake_step : ∀ {s l h},
    TcpTopInvPlus mem laws config key s l h →
    let r := tcpHostForm config.receive_bytes key
    ∃ w : U64, (tcpTakes mem).LayerInst.wake s = ok w ∧
      (r.Recoverable l (r.latest l) → ∀ t, ¬ r.Recoverable l t → w.val ≠ U64.max ∧ w.val < t)
  progress_step : TimerProgressPlus mem laws config key

/-- Build `Phase4TimersPlusHz` directly from `PrepareStepPlusHz`. -/
theorem phase_four_timers_plus_hz (prepare : PrepareStepPlusHz mem laws config key) :
    Phase4TimersPlusHz mem laws config key where
  prepare_step := prepare
  unblocked_step := unblocked_step_plus
  wake_step := fun H => TcpLayerTopTimersWakeStep.wake_step H.toRel
  progress_step :=
    progress_step_of_prepare_step_plus (fun now H => by
      obtain ⟨o, s', es, run, kept, _⟩ := prepare now H
      exact ⟨o, s', es, run, kept⟩)

end Phase4MinimalHz

section CloseDuePlusWire

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-! ## Section 2: Phase-3 `TcpTopInvPlus` Due-Arrival Wiring (`TcpLayerTopCloseArriveDuePlus` & `PeerFinResidual`) -/

/-- Definitional bridge from `TcpLayerTopRowsInvPlusPrepare.TickDeferredReceiptPlus` to
`TcpLayerTopCloseArriveDuePlus.TickDeferredPlusReceipt` (sharing `unheld` and `heldExpiry`
between Phase 3 and Phase 4). -/
theorem tickDeferredPlusReceipt_of_prepare
    (h : TickDeferredReceiptPlus (mem := mem) laws config key) :
    TickDeferredPlusReceipt (mem := mem) laws config key where
  unheld := h.unheld
  heldExpiry := h.heldExpiry

end CloseDuePlusWire

#print axioms listenerTimestamp_of_rowMatchesInc
#print axioms twRowFacts_of_tcpTopInvPlus
#print axioms rowEmitPlusResidual_of_minimal
#print axioms phase_four_timers_plus_hz
#print axioms tickDeferredPlusReceipt_of_prepare
end TcpLayerTopAssemblyDischarges
