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
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Data.Arrive.DuePlus.DeferredBackoff.RowRecordsOpenDeferredBackoff
import TcpLayer.Lemmas.Data.Arrive.DuePlus.Helpers
import TcpLayer.Lemmas.Data.General.Env.Trace
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Recoverable.Tags
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.RetryDeferred
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.RowsInvPlus.Steps
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.BackoffIdle
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitRtoWaiting
import TcpLayer.Lemmas.Timers.Retransmit.RetransmitTimeoutBackoffEstimate
import TcpLayer.Lemmas.Timers.Rto.Rfc.DeferredSynR2Readback
import TcpLayer.Lemmas.Timers.Rto.Rfc.SynRetryHistoryAfterBackoff
import TcpLayer.Lemmas.Timers.Rto.Specs
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Close.Log
import TcpLayer.Lemmas.Timers.Tick.Close.R2.Row
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Backoff.Rfc
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Backoff.Rmi
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Facts
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Shape
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Stall
import TcpLayer.Lemmas.Timers.Tick.Ecn.Rfc.EcnHoldReleasedOk
import TcpLayer.Lemmas.Timers.Tick.Ecn.Shape.TickEcnShape
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Timers.Tick.Frame.Log
import TcpLayer.Lemmas.Timers.Tick.Host.TickLoopDone
import TcpLayer.Lemmas.Timers.Tick.LogParts
import TcpLayer.Lemmas.Timers.Tick.Reads
import TcpLayer.Lemmas.Timers.Tick.Reads.Entries
import TcpLayer.Lemmas.Timers.Tick.Reads.Lists
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Residual.DeferredHostInputsOfRowsInvPlus
import TcpLayer.Lemmas.Timers.Tick.Return.Rows
import TcpLayer.Lemmas.Timers.Tick.Return.Run
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.IdleBoundsBackoff
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Log.OnTimeBackoffOfStep
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Log.SameR1StallAppendStallQuiet
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Quiet
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickUnheldRetransmitShape
import TcpLayer.Lemmas.Timers.Tick.Shared.EvTimeLeOfRecReads
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Inv.TopInv.RowClauses.Frame
import TcpLayer.Inv.TopInv.RowDefs.SlotWfFrameFlight
import TcpLayer.Lemmas.PathRetry.Cancel
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowsInvPlusSteps
open TcpLayerTopRowRecovery
open TcpLayerTopRowReads
open TcpLayerTopRowPath
open TcpLayerTopRowSack
open TcpLayerTopTimersChosen
open TcpLayerStepClock
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickCalmIdle
open TcpLayerTopTimersTickRtoShape
open TcpLayerTopAssembly
open TcpLayerTopFrame
open TcpLayerTickRowForTake
open TcpLayerTopTimersTickRelOut
open TcpLayerTopTimersTickRto
open TcpLayerTopTimersRtoRfc
open TcpLayerTopTimersTickRtoCond
open TcpLayerTopTimersTickRtoRmiLog
open TcpLayerTopTimersTickRtoRmiQuiet
open TcpLayerTopTimersTickRtoOk
open TcpLayerTopTimersTickEcnShape
open TcpLayerTopTimersTickDeferredReceipt
open TcpLayerTopTimersTickResidual
open TcpLayerTopTimersTickCloseLog
open TcpLayerTopCloseArriveCommon
open TcpLayerScoreboard (ok_inj)
set_option autoImplicit false

namespace TcpLayerTopDataArriveDuePlus

variable {cookieKey : Option TcpCookieKey}

section OpenDueTickPlus

variable {cookieKey : Option TcpCookieKey}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Unified waiting deferred RTO backoff (`unheld` or `heldExpiry` with `¬ RtoR2Hit`)
on an open data row, preserving `TcpTopInvPlus`. -/
theorem deferred_backoff_step_plus
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row rowI ready rowRto row1 : conn.Conn Bf Rn}
    {after : Tcp M Bf Rn Rw Ow} {ack : Bool} {ackAt persist wake : U64} {closed : Bool}
    {inc : Inc Msg} {back : Option (conn.Conn Bf Rn) → Rw}
    (hRel : TcpTopRel mem laws config key cookieKey s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRowsPlus : RowsInvPlus mem laws config key cookieKey s cs l)
    (oldNotBefore : NotBeforeInv mem laws s cs l) (oldDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back))
    (hopen : IsOpenDataState row.state)
    (huna : row.send.una = row.send.max)
    (hdef : row.retrans.first_handoff = .Deferred)
    (hlast : (cs (slotRecordId at_ row)).getLast? = some inc)
    (hnoR2 : ¬ RtoR2Hit row s.clock)
    (hdue : row.timers.wake.val ≤ s.clock.val ∧ row.timers.wake.val < seq.FAR.val)
    (hret : row.timers.retransmit.val ≤ s.clock.val)
    (hdispatch : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s.clock row1)
    (hready : DeferredReady row rowI ready s.clock)
    (hecnReady : ∀ reduced : U64, { ready.ecn with reduced_until := reduced } =
      { row.ecn with timer_hold := false, reduced_until := reduced })
    (hrtoRun : output.Conn.retransmit_timeout mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst ready s.clock = ok rowRto)
    (hack : if rowRto.timers.ack.val ≤ s.clock.val ∧ rowRto.timers.ack.val < seq.FAR.val
      then ack = true ∧ ackAt = seq.FAR else ack = rowRto.ack_owed ∧ ackAt = rowRto.timers.ack)
    (hpers : persist = seq.FAR ∨ persist = rowRto.timers.persist)
    (hwake : wake.val = min rowRto.timers.retransmit.val
      (min ackAt.val (min rowRto.timers.time_wait.val (min persist.val rowRto.timers.idle.val))))
    (hrow1Eq : row1 = { rowRto with
      incarnation.ack_owed := ack,
      incarnation.timers := { rowRto.timers with ack := ackAt, persist := persist, wake := wake } })
    (htick : Tcp.tick_row_for_take mem s at_ s.clock = ok (closed, after))
    (hretFar : row.timers.retransmit.val < seq.FAR.val)
    [noCookie : NoCookieKey cookieKey] :
    closed = false ∧
    TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key cookieKey s l h at_ row s.clock false after ∧
    SlotSome mem after at_ row1 ∧
    row1.state = row.state ∧
    ∃ events cs',
      (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).At s.clock.val events ∧
      (∀ e ∈ events, (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).Own e) ∧
      OnTime (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)) l events s.clock.val s.clock.val ∧
      TcpTopInvPlus mem laws config key cookieKey after (l ++ events) h ∧
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ events)) cs' (tcpCookieTags cookieKey) ∧
      RowsInvPlus mem laws config key cookieKey after cs' (l ++ events) ∧
      NotBeforeInv mem laws after cs' (l ++ events) ∧
      DueInv mem laws after cs' (l ++ events) ∧
      (∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  set clk : U64 := s.clock
  have hnow : s.clock = clk := rfl
  have hRows := hRowsPlus.1
  have hRecs := hRowsPlus.2
  have hS := slotInv_of_invs hRel.clock_inv hRel.host_queue hRows oldNotBefore oldDue hslot
  have hft : HasFourTuple row.state := by
    cases hs : row.state <;> simp [hs, IsOpenDataState, HasFourTuple] at hopen ⊢
  have hntw : row.state ≠ .TimeWait := isOpenDataState_ne_timeWait hopen
  have hlive : row.state ≠ .Closed := ne_closed_of_ft hft
  have horig : DeferredOriginFacts row inc :=
    TcpLayerTopTimersTickResidual.deferredOriginFacts_of_rowsInvPlus hR hRowsPlus hslot hlast
  have armed : row.timers.retransmit ≠ seq.FAR := fun h0 => by
    rw [h0] at hretFar; exact Nat.lt_irrefl _ hretFar
  have hrec : RowRecovery row inc := hRowsPlus.recovery hslot hlast
  obtain ⟨_, _, _, _, _, hdaI, hrI⟩ := TcpLayerTopTimersTickReturnRows.idleKept_eq hready.idle
  have hnoR2R : ¬ RtoR2Hit ready clk := by
    intro hit
    apply hnoR2
    unfold RtoR2Hit at hit ⊢
    rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI] at hit <;> exact hit
  have hkaMs := hS.slot_wf.keep_alive_ms_ok
  have hutMs := hS.slot_wf.user_timeout_ms_ok
  have hidleOff := hS.slot_wf.idle_off_iff
  have hF := hS.slot_wf.connected
  obtain ⟨h1, hiss, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    h18, h19, h20, b21, hus, houtS, hlastH, hchk, hcw, hfin, hrecvR, hps, inc0, hlast0, hm0, hgen⟩ :=
    hF hft
  rw [hlast] at hlast0; obtain rfl := Option.some.inj hlast0
  have hmssR : ready.congestion.mss.val ≤ 65535 := by
    rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]; exact hcw.1; exact hcw.1
  have hcfgR : ready.rtt_config = row.rtt_config := by
    rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
  have hvalR : (RttProofs.config ready.rtt_config).Valid := by
    rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]; exact h17; exact h17
  have hbndR : (RttProofs.tcp ready.rtt).Bounded := by
    rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]; exact h18; exact h18
  have hloR : 1000 ≤ ready.rtt.rto.val := by
    rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]; exact h19; exact h19
  have hhiR : ready.rtt.rto.val ≤ 60000 := by
    rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]; exact h20; exact h20
  have hmax_eq : ready.send.max = ready.send.una := by
    rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]; exact huna.symm; exact huna.symm
  have hest_rto : (RttProofs.tcp rowRto.rtt).estimate = (RttProofs.tcp ready.rtt).estimate :=
    TcpLayerTopTimersTickRto.retransmit_timeout_backoff_estimate
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      ready rowRto clk
      hmssR (hcfgR.trans hS.rtt_min_floor.2) hvalR hbndR hloR hhiR hnoR2R hrtoRun
  obtain ⟨rtoOut, hrunOut, _, hspecOut⟩ := TcpLayerTopTimersTickRto.retransmit_timeout_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    ready clk (by rw [hmax_eq]) (by rw [hmax_eq, Nat.sub_self]; decide)
    hmssR (hcfgR.trans hS.rtt_min_floor.2) hvalR hbndR hloR hhiR
  have hrto_eq : rowRto = rtoOut := ok_inj (hrtoRun.symm.trans hrunOut)
  have hwait := ((hspecOut hnoR2R).resolve_right (fun wire => wire.1 hmax_eq)).2
  dsimp only at hwait
  let marked : conn.Conn Bf Rn :=
    @ite _ (TcpLayerTopTimersTickReturnRun.R1Hit ready clk) (Classical.propDecidable _)
      { TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled ready) with
        reports := match ready.retrans.r1_advised, ready.settings.reports with
          | false, conn.ReportSwitch.On => { ready.reports with r1 := true, pending := true }
          | _, _ => ready.reports
        incarnation := { (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled ready)).incarnation with
          retrans := { ready.retrans with
            r1_advised := true
            negative_advice_owed := true
            retransmissions := rtoExpiryCount ready }
          cold_mask := if ready.retrans.r1_advised = true then
            (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled ready)).cold_mask else
            (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled ready)).cold_mask ||| conn.COLD_RX } }
      { TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled ready) with
        incarnation := { (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled ready)).incarnation with
          retrans := { ready.retrans with
            retransmissions := rtoExpiryCount ready } } }
  have hwaitM : TcpLayerTopTimersTickRto.WaitingBackoff
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      marked rowRto clk := by
    have ite_conn_left_any : ∀ {P : Prop} (inst : Decidable P) (a b : conn.Conn Bf Rn),
        P → @ite _ P inst a b = a := fun _ _ _ h => ite_eq_left h
    have ite_conn_right_any : ∀ {P : Prop} (inst : Decidable P) (a b : conn.Conn Bf Rn),
        ¬ P → @ite _ P inst a b = b := fun _ _ _ h => ite_eq_right h
    rw [hrto_eq]
    by_cases h1 : TcpLayerTopTimersTickReturnRun.R1Hit ready clk
    · have h1u : _ := h1
      unfold TcpLayerTopTimersTickReturnRun.R1Hit at h1u
      simp only [marked, ite_conn_left_any _ _ _ h1]
      rw [ite_conn_left_any _ _ _ h1u] at hwait
      exact hwait
    · have h1u : _ := h1
      unfold TcpLayerTopTimersTickReturnRun.R1Hit at h1u
      simp only [marked, ite_conn_right_any _ _ _ h1]
      rw [ite_conn_right_any _ _ _ h1u] at hwait
      exact hwait
  clear hwait
  obtain ⟨rtt', deadline, hrttBnd, hrtoVal, hrtoLo, hrtoHi, hssVal, hdeadVal, hidleCases⟩ := hwaitM
  have hdaReady : TcpEffect.DelayedAck row ready := by
    rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;>
      exact match hdaI with
        | .kept (ack_owed := a) (timer := t) => .kept a t
        | .owedNow (eligible := e) (flight_empty := f) (delayed_ack := d)
            (ack_owed := a) (timer := t) => .owedNow e f d a t
  have hdaMarked : TcpEffect.DelayedAck row marked := by
    by_cases h1 : TcpLayerTopTimersTickReturnRun.R1Hit ready clk <;>
      simp only [marked, h1, ↓reduceIte, TcpLayerTopTimersTickRto.clearLimitedTransmit] <;>
      exact hdaReady.trans_same rfl rfl
  have hdaRowRto : TcpEffect.DelayedAck row rowRto := by
    have hmst : marked.incarnation.state = row.incarnation.state := by
      have hrs : ready.incarnation.state = row.incarnation.state := by
        rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
      by_cases h1 : TcpLayerTopTimersTickReturnRun.R1Hit ready clk <;>
        simp only [marked, h1, ↓reduceIte, TcpLayerTopTimersTickRto.clearLimitedTransmit] <;>
        exact hrs
    have hmsnd : marked.incarnation.send = row.incarnation.send := by
      have hrs : ready.incarnation.send = row.incarnation.send := by
        rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
      by_cases h1 : TcpLayerTopTimersTickReturnRun.R1Hit ready clk <;>
        simp only [marked, h1, ↓reduceIte, TcpLayerTopTimersTickRto.clearLimitedTransmit] <;>
        exact hrs
    rcases hidleCases with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, hdaWait, _, _⟩
    · exact hdaMarked.trans_same rfl rfl
    · exact hdaMarked.trans
        (match hdaWait with
          | .kept (ack_owed := a) (timer := t) => .kept a t
          | .owedNow (eligible := e) (flight_empty := f) (delayed_ack := d)
              (ack_owed := a) (timer := t) => .owedNow e f d a t)
        hmst hmsnd
  have hr1Iff : TcpLayerTopTimersTickReturnRun.R1Hit ready clk ↔ RtoR1Due row clk := by
    unfold TcpLayerTopTimersTickReturnRun.R1Hit RtoR1Due
    rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI] <;> exact Iff.rfl
  have hcmMarked : ColdMaskSound marked ∧
      (marked.cold_mask.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
    have hdefReady : (ready.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (row.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
      rcases hready.fields_eq with rfl | ⟨_, _, rfl, hbit, _⟩
      · rw [hrI]
      · exact hbit.trans (by rw [hrI])
    have hcmReady : ColdMaskSound ready := by
      rcases hready.fields_eq with rfl | ⟨_, _, rfl, _, hs, _⟩
      · refine ⟨fun ht => ?_, fun hr => ?_⟩
        · rw [hrI]
          exact hS.cold_mask_sound.1 (by unfold coldTx at ht ⊢; rw [hrI] at ht; exact ht)
        · rw [hrI]
          exact hS.cold_mask_sound.2 (by unfold coldRx at hr ⊢; rw [hrI] at hr; exact hr)
      · exact hs
    have hcmCleared := TcpLayerTopTimersTickCloseR2Row.coldMaskSound_clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled ready) hcmReady
    have hdefCleared : ((TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled ready)).cold_mask.val &&&
        conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val) :=
      (TcpLayerTopTimersTickRto.clearLimitedTransmit_deferred (TcpLayerRetransmitTimeout.retransmitCancelled ready)).trans hdefReady
    by_cases hr1 : TcpLayerTopTimersTickReturnRun.R1Hit ready clk
    · simp only [marked, hr1, ↓reduceIte]
      refine ⟨⟨fun ht => ?_, fun hr => ?_⟩,
        (TcpLayerTopTimersTickRto.r1_cold_mask_deferred ready.retrans.r1_advised
          (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled ready)).cold_mask).trans hdefCleared⟩
      · have htx0 : ((TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled ready)).cold_mask.val &&&
            conn.COLD_TX.val) ≠ 0 := hcmCleared.1 (by simpa [coldTx] using ht)
        cases hra : ready.retrans.r1_advised
        · have htx_disj : (conn.COLD_RX.val &&& conn.COLD_TX.val) = 0 := by
            rewrite [conn.COLD_RX_eq, conn.COLD_TX_eq]; decide
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [UScalar.val_or, Nat.and_or_distrib_right, htx_disj, Nat.or_zero]
          exact htx0
        · simpa [hra] using htx0
      · cases hra : ready.retrans.r1_advised
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [UScalar.val_or, Nat.and_or_distrib_right]
          have hrx_self : (conn.COLD_RX.val &&& conn.COLD_RX.val) ≠ 0 := by
            rewrite [conn.COLD_RX_eq]; decide
          intro hzero
          exact hrx_self (Nat.or_eq_zero_iff.1 hzero).2
        · simp only [↓reduceIte]
          have hr0 : coldRx (TcpLayerTopTimersTickRto.clearLimitedTransmit (TcpLayerRetransmitTimeout.retransmitCancelled ready)) = true := by
            unfold coldRx; rw [hra]; simp [TcpLayerTopTimersTickRto.clearLimitedTransmit]
          exact hcmCleared.2 hr0
    · simp only [marked, hr1, ↓reduceIte]
      exact ⟨⟨fun ht => hcmCleared.1 (by simpa [coldTx] using ht),
              fun hr => hcmCleared.2 (by simpa [coldRx] using hr)⟩, hdefCleared⟩
  have hwf : WaitingRowFields row rowI row1 marked rtt' deadline clk := by
    have hreadyKa : ready.keep_alive_from = rowI.keep_alive_from ∧
        ready.keep_alive_owed = rowI.keep_alive_owed := by
      rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> exact ⟨rfl, rfl⟩
    have hreadyBase :
        ready.state = row.state ∧ ready.send = row.send ∧ ready.rtt_config = row.rtt_config ∧
        ready.settings = row.settings ∧ ready.reopen = row.reopen ∧ ready.opened = row.opened ∧
        ready.probe_answered = row.probe_answered ∧ ready.idle = row.idle ∧
        ready.keep_alive_ms = row.keep_alive_ms ∧ ready.user_timeout_ms = row.user_timeout_ms ∧
        ready.now = clk ∧ ready.generation = row.generation ∧ ready.ends = row.ends ∧
        ready.bound = row.bound ∧ ready.reset = row.reset ∧ ready.congestion = row.congestion ∧
        ready.cc = row.cc ∧ ready.agreed = row.agreed ∧ ready.recv = row.recv ∧
        ready.recv_cold = row.recv_cold ∧ ready.send_buffer = row.send_buffer ∧
        ready.recv_buffer = row.recv_buffer ∧ ready.early = row.early ∧ ready.sacked = row.sacked ∧
        ready.karn = row.karn ∧ ready.resend = row.resend ∧
        ready.probes_unanswered = row.probes_unanswered ∧ ready.last_heard = row.last_heard ∧
        ready.outstanding_since = row.outstanding_since ∧ ready.tw_at_far = row.tw_at_far ∧
        ready.ack_delay_ms = row.ack_delay_ms ∧ ready.challenge = row.challenge ∧
        ready.tx_base_sum = row.tx_base_sum ∧ ready.tx_max_len = row.tx_max_len ∧
        ready.tos = row.tos ∧ ready.hop_limit = row.hop_limit ∧ ready.nagle = row.nagle ∧
        ready.has_rx_ack_window = row.has_rx_ack_window ∧
        ready.last_rx_ack_window = row.last_rx_ack_window ∧ ready.ts_recent = row.ts_recent ∧
        ready.last_ack_sent = row.last_ack_sent ∧
        ready.timers.time_wait = row.timers.time_wait ∧
        ready.timers.persist = row.timers.persist ∧
        ready.owes = true ∧ ready.send_cold = row.send_cold := by
      rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI] <;>
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
               rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
               rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
               rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
               rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨rb1, rb2, rb3, rb4, rb5, rb6, rb7, rb8, rb9, rb10, rb11, rb12, rb13, rb14, rb15, rb16,
      rb17, rb18, rb19, rb20, rb21, rb22, rb23, rb24, rb25, rb26, rb27, rb28, rb29, rb30, rb31, rb32,
      rb33, rb34, rb35, rb36, rb37, rb38, rb39, rb40, rb41, rb43, rb44, rb46, rb47⟩ :=
      hreadyBase
    have hmarkedSc : marked.send_cold = { row.send_cold with
        limited_sent := marked.send_cold.limited_sent,
        limited_credit := marked.send_cold.limited_credit } := by
      dsimp only [marked, TcpLayerTopTimersTickRto.clearLimitedTransmit]
      by_cases h1 : TcpLayerTopTimersTickReturnRun.R1Hit ready clk <;>
        simp only [h1, ↓reduceIte] <;> rw [rb47]
    have hmarkedEq :
        marked.state = row.state ∧ marked.send = row.send ∧ marked.rtt_config = row.rtt_config ∧
        marked.settings = row.settings ∧ marked.reopen = row.reopen ∧ marked.opened = row.opened ∧
        marked.probe_answered = row.probe_answered ∧ marked.idle = row.idle ∧
        marked.keep_alive_ms = row.keep_alive_ms ∧ marked.user_timeout_ms = row.user_timeout_ms ∧
        marked.now = clk ∧ marked.generation = row.generation ∧ marked.ends = row.ends ∧
        marked.bound = row.bound ∧ marked.reset = row.reset ∧ marked.congestion = row.congestion ∧
        marked.cc = row.cc ∧ marked.agreed = row.agreed ∧ marked.recv = row.recv ∧
        marked.recv_cold = row.recv_cold ∧ marked.send_buffer = row.send_buffer ∧
        marked.recv_buffer = row.recv_buffer ∧ marked.early = row.early ∧ marked.sacked = row.sacked ∧
        marked.karn = row.karn ∧ marked.resend = row.resend ∧
        (∀ reduced : U64, { marked.ecn with reduced_until := reduced } =
          { row.ecn with timer_hold := false, reduced_until := reduced }) ∧
        marked.probes_unanswered = row.probes_unanswered ∧ marked.last_heard = row.last_heard ∧
        marked.outstanding_since = row.outstanding_since ∧ marked.tw_at_far = row.tw_at_far ∧
        marked.ack_delay_ms = row.ack_delay_ms ∧ marked.challenge = row.challenge ∧
        marked.tx_base_sum = row.tx_base_sum ∧ marked.tx_max_len = row.tx_max_len ∧
        marked.tos = row.tos ∧ marked.hop_limit = row.hop_limit ∧ marked.nagle = row.nagle ∧
        marked.has_rx_ack_window = row.has_rx_ack_window ∧
        marked.last_rx_ack_window = row.last_rx_ack_window ∧
        marked.ts_recent = row.ts_recent ∧ marked.last_ack_sent = row.last_ack_sent ∧
        marked.timers.time_wait = row.timers.time_wait ∧
        marked.timers.persist = row.timers.persist ∧
        marked.owes = true ∧ marked.keep_alive_from = rowI.keep_alive_from ∧
        marked.keep_alive_owed = rowI.keep_alive_owed := by
      by_cases h1 : TcpLayerTopTimersTickReturnRun.R1Hit ready clk <;>
        simp only [marked, h1, ↓reduceIte, TcpLayerTopTimersTickRto.clearLimitedTransmit] <;>
        exact ⟨rb1, rb2, rb3, rb4, rb5, rb6, rb7, rb8, rb9, rb10, rb11, rb12, rb13, rb14, rb15, rb16,
          rb17, rb18, rb19, rb20, rb21, rb22, rb23, rb24, rb25, rb26, hecnReady, rb27, rb28, rb29,
          rb30, rb31, rb32, rb33, rb34, rb35, rb36, rb37, rb38, rb39, rb40, rb41, rb43, rb44,
          rb46, hreadyKa.1, hreadyKa.2⟩
    obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15, m16, m17, m18,
      m19, m20, m21, m22, m23, m24, m25, m26, m27, m28, m29, m30, m31, m32, m33, m34, m35, m36,
      m37, m38, m39, m40, m41, m42, m44, m45, m47, m48, _⟩ := hmarkedEq
    have mIsn : marked.isn = row.isn := by
      have hri := TcpLayerTopTimersTickDeferredReceipt.ready_isn hready
      by_cases h1 : TcpLayerTopTimersTickReturnRun.R1Hit ready clk <;>
        simp only [marked, h1, ↓reduceIte, TcpLayerTopTimersTickRto.clearLimitedTransmit] <;> exact hri
    have mChosen : marked.incarnation.isn_chosen_at = row.incarnation.isn_chosen_at := by
      have hrc := TcpLayerTopTimersTickDeferredReceipt.ready_isn_chosen_at hready
      by_cases h1 : TcpLayerTopTimersTickReturnRun.R1Hit ready clk <;>
        simp only [marked, h1, ↓reduceIte, TcpLayerTopTimersTickRto.clearLimitedTransmit] <;> exact hrc
    have readyFrame := readyRowFields_of hready
    have mLp : marked.listener_port = row.listener_port := by
      by_cases h1 : TcpLayerTopTimersTickReturnRun.R1Hit ready clk <;>
        simp only [marked, h1, ↓reduceIte, TcpLayerTopTimersTickRto.clearLimitedTransmit] <;>
        exact readyFrame.listener_port
    have markedFrame : marked.next_rtt_config = row.next_rtt_config ∧
        marked.orphaned = row.orphaned ∧ marked.retrans.first_handoff = row.retrans.first_handoff := by
      by_cases hit : TcpLayerTopTimersTickReturnRun.R1Hit ready clk <;>
        simp only [marked, hit, ↓reduceIte, TcpLayerTopTimersTickRto.clearLimitedTransmit] <;>
        exact ⟨readyFrame.next_rtt_config, readyFrame.orphaned,
          congrArg (·.first_handoff) readyFrame.retrans⟩
    have hpersRowRto : rowRto.timers.persist = row.timers.persist := by
      rcases hidleCases with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩ <;> exact m45
    have hack_cases : (ackAt = seq.FAR ∨ ackAt = row.timers.ack) ∧
        (ack = true → row.ack_owed = true ∨ row.timers.ack ≠ seq.FAR) ∧
        (row.ack_owed = true → ack = true) := by
      split at hack
      · rename_i hdueAck
        obtain ⟨rfl, rfl⟩ := hack
        refine ⟨Or.inl rfl, fun _ => Or.inr (fun hf => by
          rcases hdaRowRto.timer_cases with hfar | hsame
          · rw [hfar] at hdueAck; exact Nat.lt_irrefl _ hdueAck.2
          · rw [hsame, hf] at hdueAck; exact Nat.lt_irrefl _ hdueAck.2),
          fun _ => rfl⟩
      · obtain ⟨rfl, rfl⟩ := hack
        exact ⟨hdaRowRto.timer_cases, hdaRowRto.owed_origin, hdaRowRto.owed_mono⟩
    have hlkaM : marked.last_keep_alive = row.last_keep_alive := by
      have hm : marked.last_keep_alive = ready.last_keep_alive := by
        by_cases h1 : TcpLayerTopTimersTickReturnRun.R1Hit ready clk <;>
          simp only [marked, h1, ↓reduceIte, TcpLayerTopTimersTickRto.clearLimitedTransmit]
      have hr : ready.last_keep_alive = rowI.last_keep_alive := by
        rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rfl
      rw [hm, hr]
      have hk := TcpLayerTopTimersTickCalmIdle.idleKept_last_keep_alive hready.idle
      exact hk
    have hmz : (row.send_cold.limited_credit ≠ 0#u8 →
        (row.cold_mask.val &&& conn.COLD_LIMITED.val) ≠ 0) →
        marked.send_cold.limited_credit = 0#u8 := by
      intro hl
      have hz := TcpLayerTopTimersTickRto.clearLimitedTransmit_credit_zero ready (fun c => by
        rw [hready.limited_bit, hrI]
        exact hl (by rw [rb47] at c; exact c))
      by_cases h1 : TcpLayerTopTimersTickReturnRun.R1Hit ready clk <;>
        simp only [marked, h1, ↓reduceIte] <;> exact hz
    have hmiw : (marked.cold_mask.val &&& conn.COLD_IW.val) =
        (row.cold_mask.val &&& conn.COLD_IW.val) := by
      have hz := TcpLayerTopTimersTickRto.clearLimitedTransmit_iw ready
      have hr : (ready.cold_mask.val &&& conn.COLD_IW.val) =
          (row.cold_mask.val &&& conn.COLD_IW.val) := by rw [hready.iw_bit, hrI]
      by_cases h1 : TcpLayerTopTimersTickReturnRun.R1Hit ready clk
      · simp only [marked, h1, ↓reduceIte]
        split
        · exact hz.trans hr
        · have separate : conn.COLD_RX.val &&& conn.COLD_IW.val = 0 := by
            rewrite [conn.COLD_RX_eq, conn.COLD_IW_eq]
            decide
          rw [UScalar.val_or, Nat.and_or_distrib_right, separate, Nat.or_zero]
          exact hz.trans hr
      · simp only [marked, h1, ↓reduceIte]
        exact hz.trans hr
    have mFlight : marked.flight = TcpEffect.flightCancelled row.flight := by
      by_cases hit : TcpLayerTopTimersTickReturnRun.R1Hit ready clk <;>
        simp only [marked, hit, ↓reduceIte] <;>
        exact congrArg TcpEffect.flightCancelled readyFrame.flight
    rcases hidleCases with ⟨_, rfl⟩ | ⟨hon, ko, _, _, _, _, _, _, hko, _, _, rfl⟩ <;> rw [hrow1Eq] <;>
      exact {
        marked_credit_zero := hmz,
        cold_iw := hmiw,
        state := m1, send := m2, rtt := rfl, rtt_config := m3, settings := m4, reopen := m5,
        opened := m6, probe_answered := m7, idle := m8, keep_alive_ms := m9,
        user_timeout_ms := m10, now := m11, generation := m12, ends := m13, bound := m14, listener_port := mLp,
        reset := m15, congestion := by rw [← m16, ← m2], cc := m17, agreed := m18, send_cold := hmarkedSc,
        recv := m19, recv_cold := m20, send_buffer := m21, recv_buffer := m22, early := m23,
        sacked := m24, karn := m25, resend := m26, ecn := by simp only [m27, m2], probes_unanswered := m28,
        last_heard := m29, outstanding_since := m30, tw_at_far := m31, ack_delay_ms := m32,
        challenge := m33, tx_base_sum := m34, tx_max_len := m35, tos := m36, hop_limit := m37,
        nagle := m38, has_rx_ack_window := m39, last_rx_ack_window := m40, ts_recent := m41,
        last_ack_sent := m42, timers_retransmit := rfl, timers_time_wait := m44, owes := m47,
        reports := rfl, retrans := rfl,
        probe_at := (by
          show marked.retrans.probe_at = row.retrans.probe_at
          rw [← (show ready.retrans = row.retrans by
            rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI])]
          dsimp only [marked]; split <;> rfl),
        cold_mask := rfl, keep_alive_from := m48,
        last_keep_alive := hlkaM, keep_alive_owed := by first | exact Or.inl rfl | (cases ko <;> first | exact Or.inl rfl | exact Or.inr ⟨rfl, hon, hko.mp rfl⟩), timers_ack_cases := hack_cases.1, ack_owed_imp := hack_cases.2.1,
        ack_owed_mono := hack_cases.2.2,
        timers_persist_cases := hpers.imp id (fun h0 => h0.trans hpersRowRto),
        timers_wake_eq := hwake, isn := mIsn, isn_chosen_at := mChosen,
        next_rtt_config := markedFrame.1, orphaned := markedFrame.2.1,
        first_handoff := markedFrame.2.2, flight := mFlight }
  have hcold1 : ColdMaskSound row1 := by
    refine ⟨fun ht => ?_, fun hr => ?_⟩
    · rw [hwf.cold_mask]
      exact hcmMarked.1.1 (by
        unfold coldTx at ht ⊢
        rcases hidleCases with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩ <;> rw [hrow1Eq] at ht <;> exact ht)
    · rw [hwf.cold_mask]
      exact hcmMarked.1.2 (by
        unfold coldRx at hr ⊢
        rcases hidleCases with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩ <;> rw [hrow1Eq] at hr <;> exact hr)
  set nm := slotRecordId at_ row
  obtain ⟨pre, hcs⟩ := List.getLast?_eq_some_iff.1 hlast
  have hnm : nm ∈ names (toHostLog l) := hm0.in_names
  have hpair : endsToPair row.ends = inc.pair := hm0.pair_eq hft
  set p := endsToPair row.ends
  let na : Bool := @decide (RtoR1Due row clk) (Classical.propDecidable _)
  let rep : Bool := na && !row.retrans.r1_advised &&
    (match row.settings.reports with | .On => true | .Off => false)
  let entriesB : List (Entry Msg) := waitingBackoffEntries row clk
  have hentriesB : entriesB = rtoBackoffEntries clk.val none false na rep := rfl
  let es : List (CallsEv Msg) := entriesB.map (closeEv nm p)
  have hci := hRel.clock_inv
  have hle : row.now.val ≤ clk.val := hci.row_now_le at_ row hslot
  have hmem : inc ∈ cs nm := by rw [hcs]; simp
  have hok : inc.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (hostStaleOffer (toHostLog l) cs nm inc) (hostHandedOff (toHostLog l) cs nm inc) :=
    (hR.1 nm hnm).2.2.2.2.2.2.2.2 inc hmem
  have ⟨_, _, _, htr0⟩ := hok
  have hhost_t : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ clk.val := hci.host_time_le
  have htimes : ∀ ev ∈ inc.log, ∀ ta, ev.time = some ta → ta ≤ clk.val :=
    TcpLayerTopTimersTickShared.ev_time_le_of_recReads (hR.1 nm hnm)
      (fun x hx ta hta => hhost_t _ (TcpLayerTopRecoverable.mem_subLog hx) ta hta) inc hmem
  have retryClock := (hrec.retryDeferred hft huna hdef).2.1
  have traceTimes := TcpLayerTopRecoverable.entries_time_le_of_hostReads hR hhost_t hnm inc hmem
  have retryLe := TcpLayerTopTimersRtoRfc.ordinary_rto_time_le traceTimes retryClock
  obtain ⟨hok', hno', hproto'⟩ := deferred_backoff_ok hm0 hft hntw hiss huna hdef
    hS.retrans_limits_wf hrec horig retryLe (hps.imp id (fun h0 => h0.trans hle))
    hret hnoR2 hok htimes armed
  let inc' : Inc Msg := Inc.appendOwn inc (entriesB.map Ev.entry)
  let cs' : Nat → List (Inc Msg) := TcpLayerTopTimersTickReads.csAppend cs nm pre inc (entriesB.map Ev.entry)
  have hR' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ es)) cs' (tcpCookieTags none) := by
    rw [toHostLog_append, toHostLog_closeEvs]
    refine TcpLayerTopTimersTickReads.hostReads_append_tick_reopens hR hnm hcs hpair entriesB
      hhost_t ?_ ?_ ?_ ?_ hRows.handOffs_complete ?_ hok'
    · intro e he; rw [hentriesB] at he
      rcases mem_backoff he with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;> rfl
    · intro e he; rw [hentriesB] at he
      rcases mem_backoff he with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;> trivial
    · intro t0 ht0; rw [hentriesB] at ht0
      rcases mem_backoff ht0 with h0 | ⟨_, h0⟩ | h0 | h0 | h0 <;> cases h0
    · intro hend; change ended inc'.proto = true at hend
      rw [hproto', hm0.not_ended] at hend; cases hend
    · intro u member; rw [hentriesB] at member
      rcases mem_backoff member with h0 | ⟨_, h0⟩ | h0 | h0 | h0 <;> cases h0
  have hcongClean := cong_clean_of_row hm0 hiss huna h8 htr0
  have hkeepFromLe : row.keep_alive_from.val ≤ row1.keep_alive_from.val := by
    rw [hwf.keep_alive_from]
    rcases hready.idle with rfl | ⟨_, _, rfl, rearmed⟩
    · exact le_refl _
    · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;>
        [exact le_refl _; exact le_refl _; exact le_refl _; exact b21.trans hle]
  have hkeepFromNow : row1.keep_alive_from.val ≤ clk.val := by
    rw [hwf.keep_alive_from]
    rcases hready.idle with rfl | ⟨_, _, rfl, rearmed⟩
    · exact b21.trans hle
    · rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;>
        [exact b21.trans hle; exact b21.trans hle; exact b21.trans hle; exact le_refl _]
  have hbounds : HasFourTuple row.state → RowBounds row := fun _ => ⟨hiss, h3.trans h4, (span_of_room h6)⟩
  have hrttMark : marked.rtt = row.rtt := by
    have hreadyRtt : ready.rtt = row.rtt := by
      rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
    by_cases h1 : TcpLayerTopTimersTickReturnRun.R1Hit ready clk <;>
      simp only [marked, h1, ↓reduceIte, TcpLayerTopTimersTickRto.clearLimitedTransmit] <;>
      exact hreadyRtt
  have hsendMark : marked.send = row.send := by
    have hreadySend : ready.send = row.send := by
      rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
    by_cases h1 : TcpLayerTopTimersTickReturnRun.R1Hit ready clk <;>
      simp only [marked, h1, ↓reduceIte, TcpLayerTopTimersTickRto.clearLimitedTransmit] <;>
      exact hreadySend
  have hrm1 : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) nm row1 inc' :=
    deferred_backoff_rmi hm0 hbounds hcongClean hft hntw hiss huna h5 hdef hle hpair
      hrec horig htr0 hno' hproto' hwf (hrtoVal.trans (by rw [hrttMark]))
      (hssVal.trans (by rw [hrttMark, hsendMark])) hkeepFromLe
  have hup := TcpLayerTopTimersTickHost.slotUpdate_raise (laws := laws) (row1 := row1) hmut
  have hE : ∀ e ∈ entriesB, CloseEntry clk.val e := by
    intro e he
    rw [hentriesB, rtoBackoffEntries_eq] at he
    rcases Bool.dichotomy na with hna | hna <;> rcases Bool.dichotomy rep with hrep | hrep <;>
      rw [hna, hrep] at he <;>
      simp only [backoffRest, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil,
        List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at he
    · rw [he]; simp [CloseEntry]
    · rcases he with rfl | rfl <;> simp [CloseEntry]
    · rcases he with rfl | rfl <;> simp [CloseEntry]
    · rcases he with rfl | rfl | rfl <;> simp [CloseEntry]
  obtain ⟨hhost, hxopen, hxtime, hsilent, htime, howed⟩ := closeEvs_frame (nm := nm) (p := p) hE
  have hiteL : ∀ {Q : Prop} (inst : Decidable Q) {α : Type} (a b : α), Q → @ite α Q inst a b = a := by
    intro Q inst α a b h; exact ite_eq_left h
  have hiteR : ∀ {Q : Prop} (inst : Decidable Q) {α : Type} (a b : α), ¬ Q → @ite α Q inst a b = b := by
    intro Q inst α a b h; exact ite_eq_right h
  have hreadyRet : ready.retrans = row.retrans := by
    rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
  have hreadySet : ready.settings = row.settings := by
    rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
  have hreadyRep : ready.reports = row.reports := by
    rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
  have hpendReports : ∀ r0, r0 ∈ rowPendingReports row1 ↔
      r0 ∈ rowPendingReports row ∨
        (rep = true ∧ r0 = .excessiveRetransmission) := by
    have hrepEq : rep = (@ite _ (TcpLayerTopTimersTickReturnRun.R1Hit ready clk) (Classical.propDecidable _)
        (!row.retrans.r1_advised && (match row.settings.reports with | .On => true | .Off => false)) false) := by
      classical
      dsimp only [rep, na]
      by_cases h1 : TcpLayerTopTimersTickReturnRun.R1Hit ready clk
      · rw [decide_eq_true (hr1Iff.mp h1), ite_eq_left h1]; rfl
      · rw [decide_eq_false (fun h => h1 (hr1Iff.mpr h)), ite_eq_right h1]; rfl
    intro r0
    rw [hrepEq]
    by_cases h1 : TcpLayerTopTimersTickReturnRun.R1Hit ready clk
    · have hB : row1.reports = TcpLayerTopTimersTickReturnRows.r1Reports row := by
        rw [hwf.reports]
        dsimp only [marked]
        rw [hiteL _ _ _ h1]
        unfold TcpLayerTopTimersTickReturnRows.r1Reports
        dsimp only
        rw [hreadyRet, hreadySet, hreadyRep]
        cases row.retrans.r1_advised <;> cases row.settings.reports <;> rfl
      rw [hiteL _ _ _ h1]
      have hEq : rowPendingReports row1 =
          rowPendingReports
            { row with reports := TcpLayerTopTimersTickReturnRows.r1Reports row } := by
        unfold rowPendingReports; rw [hB]
      rw [hEq]; exact rowPendingReports_r1_mem row r0
    · have hB : row1.reports = row.reports := by
        rw [hwf.reports]
        dsimp only [marked]
        rw [hiteR _ _ _ h1]
        rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
      rw [hiteR _ _ _ h1]
      simp only [Bool.false_eq_true, false_and, or_false]
      unfold rowPendingReports; rw [hB]
  have hprs : ∀ prs, pendingReports l = some prs → prs.Nodup →
      (∀ r, (nm, r) ∈ prs ↔ r ∈ rowPendingReports row) →
      ∃ prs', pendingReports (l ++ es) = some prs' ∧ prs'.Nodup ∧
        ∀ n r, (n, r) ∈ prs' ↔ ((n, r) ∈ prs ∧ n ≠ nm) ∨
          (n = nm ∧ r ∈ rowPendingReports row1) := by
    have foldReports (na0 rep0 : Bool) (prs : List (Nat × Report)) :
        pendingReportsFrom prs
          ((rtoBackoffEntries clk.val none false na0 rep0 : List (Entry Msg)).map (closeEv nm p)) =
        some (if rep0 then upsertReport prs nm .excessiveRetransmission else prs) := by
      cases na0 <;> cases rep0 <;> rfl
    have hpf : ∀ prs, pendingReportsFrom prs es =
        some (if rep then upsertReport prs nm .excessiveRetransmission else prs) := by
      intro prs; dsimp only [es]; rw [hentriesB]; exact foldReports na rep prs
    intro prs hprs0 hnd hmem0
    refine ⟨if rep then upsertReport prs nm .excessiveRetransmission else prs, ?_, ?_, ?_⟩
    · unfold pendingReports at hprs0 ⊢
      rw [pendingReportsFrom_append, hprs0, Option.bind_some, hpf]
    · cases hrep : rep
      · exact hnd
      · exact (TcpLayerTopTimersTickShared.upsertReport_r1_spec nm prs hnd).1
    · intro n r
      cases hrep : rep with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hn : n = nm
        · subst n
          simp only [hmem0, hpendReports, hrep, Bool.false_eq_true, false_and, or_false,
            ne_eq, not_true_eq_false, and_false, false_or, true_and]
        · simp only [hn, ne_eq, not_false_eq_true, and_true, false_and, or_false]
      | true =>
        simp only [↓reduceIte]
        rw [(TcpLayerTopTimersTickShared.upsertReport_r1_spec nm prs hnd).2]
        by_cases hn : n = nm
        · subst n
          constructor
          · rintro (heq | hmem')
            · obtain ⟨_, rfl⟩ := Prod.mk.inj heq
              exact Or.inr ⟨rfl, (hpendReports _).2 (Or.inr ⟨hrep, rfl⟩)⟩
            · exact Or.inr ⟨rfl, (hpendReports _).2 (Or.inl ((hmem0 r).1 hmem'))⟩
          · rintro (⟨_, hne⟩ | ⟨_, hr1⟩)
            · exact (hne rfl).elim
            · rcases (hpendReports _).1 hr1 with hr0 | ⟨_, rfl⟩
              · exact Or.inr ((hmem0 r).2 hr0)
              · exact Or.inl rfl
        · constructor
          · rintro (heq | hmem')
            · obtain ⟨rfl, _⟩ := Prod.mk.inj heq; exact (hn rfl).elim
            · exact Or.inl ⟨hmem', hn⟩
          · rintro (⟨hmem', _⟩ | ⟨heq, _⟩)
            · exact Or.inr hmem'
            · exact (hn heq).elim
  have hpend' : row1.reports.pending = true ↔ rowPendingReports row1 ≠ [] := by
    obtain ⟨_, _, _, hpm, _⟩ := hRel.host_queue.pending_reports_match
    have hrowEq := hpm at_ row hslot
    by_cases h1 : TcpLayerTopTimersTickReturnRun.R1Hit ready clk
    · have hB : row1.reports = TcpLayerTopTimersTickReturnRows.r1Reports row := by
        rw [hwf.reports]
        dsimp only [marked]
        rw [hiteL _ _ _ h1]
        unfold TcpLayerTopTimersTickReturnRows.r1Reports
        dsimp only
        rw [hreadyRet, hreadySet, hreadyRep]
        cases row.retrans.r1_advised <;> cases row.settings.reports <;> rfl
      have hmemR1 : ∀ r0, r0 ∈ rowPendingReports row1 ↔
          r0 ∈ rowPendingReports row ∨
            ((!row.retrans.r1_advised &&
              (match row.settings.reports with | .On => true | .Off => false)) = true ∧
              r0 = .excessiveRetransmission) := by
        intro r0
        have hEq : rowPendingReports row1 =
            rowPendingReports { row with reports := TcpLayerTopTimersTickReturnRows.r1Reports row } := by
          unfold rowPendingReports; rw [hB]
        rw [hEq]; exact rowPendingReports_r1_mem row r0
      constructor
      · intro hp1
        rw [hB, TcpLayerTopTimersTickReturnRows.r1Reports_pending] at hp1
        rw [Bool.or_eq_true] at hp1
        rcases hp1 with hp0 | hfresh
        · obtain ⟨r0, hr0⟩ := List.exists_mem_of_ne_nil _ (hrowEq.1 hp0)
          exact List.ne_nil_of_mem ((hmemR1 r0).2 (Or.inl hr0))
        · unfold TcpLayerTopTimersTickReturnRows.r1Fresh at hfresh
          have hmem : (!row.retrans.r1_advised &&
              (match row.settings.reports with | .On => true | .Off => false)) = true := by
            cases hrad : row.retrans.r1_advised with
            | true => rw [hrad] at hfresh; simp at hfresh
            | false =>
              cases hrepS : row.settings.reports with
              | Off => rw [hrad, hrepS] at hfresh; simp at hfresh
              | On => exact rfl
          exact List.ne_nil_of_mem ((hmemR1 .excessiveRetransmission).2 (Or.inr ⟨hmem, rfl⟩))
      · intro hne
        obtain ⟨r0, hr0⟩ := List.exists_mem_of_ne_nil _ hne
        rcases (hmemR1 r0).1 hr0 with hr0' | ⟨hfresh, _⟩
        · rw [hB, TcpLayerTopTimersTickReturnRows.r1Reports_pending,
            hrowEq.2 (List.ne_nil_of_mem hr0'), Bool.true_or]
        · rw [hB, TcpLayerTopTimersTickReturnRows.r1Reports_pending]
          have hf : TcpLayerTopTimersTickReturnRows.r1Fresh row = true := by
            unfold TcpLayerTopTimersTickReturnRows.r1Fresh
            cases hrad : row.retrans.r1_advised with
            | true => rw [hrad] at hfresh; simp at hfresh
            | false =>
              cases hrepS : row.settings.reports with
              | Off => rw [hrad, hrepS] at hfresh; simp at hfresh
              | On => exact rfl
          rw [hf, Bool.or_true]
    · have hB : row1.reports = row.reports := by
        rw [hwf.reports]
        dsimp only [marked]
        rw [hiteR _ _ _ h1]
        rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
      have hEq : rowPendingReports row1 = rowPendingReports row := by
        unfold rowPendingReports; rw [hB]
      rw [hB, hEq]; exact hrowEq
  have hmarkedIdle : marked.idle = row.idle := by
    have h1 : ready.idle = row.idle := by rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
    by_cases h1c : TcpLayerTopTimersTickReturnRun.R1Hit ready clk
    · dsimp only [marked]; rw [hiteL _ _ _ h1c]; exact h1
    · dsimp only [marked]; rw [hiteR _ _ _ h1c]; exact h1
  have hidleBounds :
      (row1.user_timeout_at ≠ seq.FAR → row1.user_timeout_ms ≠ seq.FAR ∧ HasFourTuple row1.state ∧
        (row1.send.una.val < row1.send.max.val ∨
          (row1.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row1.probes_unanswered.val))) ∧
      (row1.timers.idle ≠ seq.FAR → IdleEligibleOrUserTimeoutActive row1 ∧
        ∃ t_arm, t_arm ≤ row1.now.val ∧ t_arm < row1.timers.idle.val) ∧
      row1.timers.idle.val = min row1.keep_alive_at.val row1.user_timeout_at.val ∧
      (row1.keep_alive_ms = seq.FAR → row1.keep_alive_owed = .No) ∧
      (row1.idle = .Off → row1.keep_alive_at = seq.FAR ∧ row1.user_timeout_at = seq.FAR ∧
        row1.keep_alive_owed = .No) ∧
      (row1.idle = .On → row1.keep_alive_at.val = keepAliveDeadline row1 ∧
        row1.user_timeout_at.val = userTimeoutDeadline row1) := by
    have hkaOff1 : row1.keep_alive_ms = seq.FAR → row1.keep_alive_owed = .No :=
      TcpLayerTopTimersBackoffIdle.owed_due_keep_alive_on (t := clk.val)
        (hwf.keep_alive_owed.imp_right (fun h => ⟨h.1, h.2.2⟩))
    cases ho : row.idle
    · have hidleOffM : marked.idle = .Off := hmarkedIdle.trans ho
      rcases hready.idle with hId | ⟨_, _, _, rearmed⟩
      · rcases hidleCases with ⟨_, rfl⟩ | ⟨honM, _⟩
        · have h1 := hS.idle_deadlines_exact.2.2.1 ho
          have hreadyKaUt : ready.keep_alive_at = row.keep_alive_at ∧
              ready.user_timeout_at = row.user_timeout_at ∧ ready.timers.idle = row.timers.idle := by
            rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hId] <;> exact ⟨rfl, rfl, rfl⟩
          have hmarkedKaUt : marked.keep_alive_at = row.keep_alive_at ∧
              marked.user_timeout_at = row.user_timeout_at ∧ marked.timers.idle = row.timers.idle := by
            by_cases h1c : TcpLayerTopTimersTickReturnRun.R1Hit ready clk
            · dsimp only [marked]; rw [hiteL _ _ _ h1c]; exact hreadyKaUt
            · dsimp only [marked]; rw [hiteR _ _ _ h1c]; exact hreadyKaUt
          have hk1 : row1.keep_alive_at = seq.FAR ∧ row1.user_timeout_at = seq.FAR ∧
              row1.timers.idle = seq.FAR := by
            rw [hrow1Eq]
            refine ⟨hmarkedKaUt.1.trans h1.1, hmarkedKaUt.2.1.trans h1.2.1, ?_⟩
            rw [hmarkedKaUt.2.2]
            exact UScalar.eq_of_val_eq (by rw [hS.idle_deadlines_exact.1, h1.1, h1.2.1, Nat.min_self])
          refine ⟨fun hne => absurd hk1.2.1 hne, fun hne => absurd hk1.2.2 hne, ?_, hkaOff1,
            fun _ => ⟨hk1.1, hk1.2.1, hkaOff1 (hwf.keep_alive_ms.trans (hidleOff.1 ho).1)⟩,
            fun hon => absurd (hwf.idle.trans ho) (by rw [hon]; exact fun h => nomatch h)⟩
          rw [hk1.1, hk1.2.1, hk1.2.2, Nat.min_self]
        · rw [show marked.incarnation.idle = marked.idle from rfl, hidleOffM] at honM; cases honM
      · have hon := rearmed.idle_on
        rw [ho] at hon
        cases hon
    · have honM : marked.idle = .On := hmarkedIdle.trans ho
      rcases hidleCases with ⟨hoffM, _⟩ | ⟨_, ko, ackOwed, ackAt, _, _, _, _, _, _, harm, _⟩
      · rw [show marked.incarnation.idle = marked.idle from rfl, honM] at hoffM; cases hoffM
      · have hissBacked : HasFourTuple marked.state → marked.send.iss.val ≤ marked.send.una.val := by
          intro _; rw [hsendMark]; exact hiss
        let backed : conn.Conn Bf Rn := { marked with
          incarnation.ecn.reduced_until := TcpLayerTier1.waitingFirstReducedUntil marked.send (decide (marked.send.una = marked.send.iss))
          incarnation.congestion.recover := marked.incarnation.send.una
          incarnation.timers.retransmit := deadline
          incarnation.rtt := rtt'
          incarnation.keep_alive_owed := ko
          incarnation.ack_owed := ackOwed
          incarnation.timers.ack := ackAt }
        obtain ⟨ka', ut', idleT', wakeT', harm', hka', hut', hidle', _⟩ :=
          TcpLayerTopTimersTickRow.arm_idle_spec
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
            backed hissBacked
        have heq := ok_inj (harm.symm.trans harm')
        have hkaSame : keepAliveDeadline row1 = keepAliveDeadline backed := by
          rw [hrow1Eq, heq]; rfl
        have hutSame : userTimeoutDeadline row1 = userTimeoutDeadline backed := by
          rw [hrow1Eq, heq]; rfl
        exact waiting_backoff_idle_bounds hft huna hkaMs hutMs hkaOff1
          hwf.state hwf.send hwf.idle hwf.keep_alive_ms hwf.user_timeout_ms
          hwf.now hkeepFromNow (by rw [hwf.rtt]; exact hrtoLo) ho
          (by rw [hkaSame, hrow1Eq, heq]; exact hka')
          (by rw [hutSame, hrow1Eq, heq]; exact hut')
          (by rw [hrow1Eq, heq]; exact hidle')
  have hisn1 : row1.isn = row.isn := by
    have hreadyIsn : ready.incarnation.isn = row.incarnation.isn := by
      rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
    have hmarkedIsn : marked.incarnation.isn = row.incarnation.isn := by
      by_cases h1c : TcpLayerTopTimersTickReturnRun.R1Hit ready clk
      · dsimp only [marked]; rw [hiteL _ _ _ h1c]; exact hreadyIsn
      · dsimp only [marked]; rw [hiteR _ _ _ h1c]; exact hreadyIsn
    rcases hidleCases with ⟨_, hrtoB⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, hrtoB⟩ <;>
      rw [hrow1Eq, hrtoB] <;> exact hmarkedIsn
  have hslot1 : SlotInv laws config key none cs' (l ++ es) clk
      (row1.reports.pending || s.reports_owed)
      (row1.retrans.negative_advice_owed || s.advice_owed) at_ row1 := by
    have hid : slotRecordId at_ row1 = nm := by
      dsimp only [nm]; unfold slotRecordId tcpNameId; rw [hwf.generation]
    have hlast' : (cs' (slotRecordId at_ row1)).getLast? = some inc' := by
      rw [hid]; simp [cs', TcpLayerTopTimersTickReads.csAppend,
        TcpLayerTopTimersTickReads.extendMany, inc', Inc.appendOwn]
    have hact0 : ActiveAt laws cs l at_ row inc := ⟨hlive, hlast, hm0⟩
    have hcur : ∀ c, ActiveAt laws cs' (l ++ es) at_ row1 c → c = inc' := fun c hc => by
      have := hc.2.1; rw [hlast'] at this; exact (Option.some.inj this).symm
    have hrm1' : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) (slotRecordId at_ row1) row1 inc' := by
      rw [hid]; exact hrm1
    have hrtoFloor : row1.timers.retransmit ≠ seq.FAR → ∃ t_arm, t_arm ≤ row1.now.val ∧
        min (t_arm + max 1000 row1.rtt.rto.val) seq.FAR.val ≤ row1.timers.retransmit.val := by
      intro _; refine ⟨clk.val, by rw [hwf.now], ?_⟩
      rw [hwf.rtt, Nat.max_eq_right hrtoLo, hwf.timers_retransmit, hdeadVal]
    have hpersFloor : row1.timers.persist ≠ seq.FAR → ∃ t_arm, t_arm ≤ row1.now.val ∧
        min (t_arm + 1) seq.FAR.val ≤ row1.timers.persist.val := by
      intro hne
      rcases hwf.timers_persist_cases with hfar | hsame
      · exact (hne hfar).elim
      · obtain ⟨t0, ht0, hb0⟩ := hS.persist_floor inc hact0 (fun h0 => hne (hsame.trans h0))
        exact ⟨t0, by rw [hwf.now]; exact ht0.trans hle, hsame ▸ hb0⟩
    have hpersAtUna : PersistWake clk row1 := by
      intro hne
      rcases hwf.timers_persist_cases with hfar | hsame
      · exact (hne hfar).elim
      · rcases hS.persist_at_una inc hact0 (fun h0 => hne (hsame.trans h0)) with hnu | ⟨hst, hbd⟩
        · exact Or.inl (by rw [hwf.send]; exact hnu)
        · exact Or.inr ⟨by rw [hwf.agreed]; exact hst, by rw [hsame]; exact hbd⟩
    have howed : RowReadyOrDeferred row1 := Or.inl hwf.owes
    have hr2SynEq : row1.retrans.r2_syn_ms = row.retrans.r2_syn_ms := by
      rw [hwf.retrans]
      by_cases h1c : TcpLayerTopTimersTickReturnRun.R1Hit ready clk
      · dsimp only [marked]; rw [hiteL _ _ _ h1c]
        rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
      · dsimp only [marked]; rw [hiteR _ _ _ h1c]
        rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
    have hunaSinceEq : row1.retrans.una_since = row.retrans.una_since := by
      rw [hwf.retrans]
      by_cases h1c : TcpLayerTopTimersTickReturnRun.R1Hit ready clk
      · dsimp only [marked]; rw [hiteL _ _ _ h1c]
        rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
      · dsimp only [marked]; rw [hiteR _ _ _ h1c]
        rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
    have hprobeSinceEq : row1.retrans.probe_since = row.retrans.probe_since := by
      rw [hwf.retrans]
      by_cases h1c : TcpLayerTopTimersTickReturnRun.R1Hit ready clk
      · dsimp only [marked]; rw [hiteL _ _ _ h1c]
        rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
      · dsimp only [marked]; rw [hiteR _ _ _ h1c]
        rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
    have hcloseRepEq : row1.reports.close = row.reports.close := by
      rw [hwf.reports]
      by_cases h1c : TcpLayerTopTimersTickReturnRun.R1Hit ready clk
      · dsimp only [marked]; rw [hiteL _ _ _ h1c]
        cases ready.retrans.r1_advised <;> cases ready.settings.reports <;> dsimp only <;>
          rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
      · dsimp only [marked]; rw [hiteR _ _ _ h1c]
        rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
    refine {
      row_now_le := by rw [hwf.now]
      row_ecn_hold_clock := fun _ _ hh _ => by rw [hwf.ecn] at hh; cases hh
      row_fresh_isn := hS.row_fresh_isn.of_frame (fun f => by rw [← hwf.reopen]; exact f)
        hwf.isn hwf.state hwf.send hwf.ends hwf.isn_chosen_at (Nat.le_refl _)
      reports_owed_sound := fun h0 => (Bool.or_eq_false_iff.1 h0).1
      advice_owed_sound := fun h0 => (Bool.or_eq_false_iff.1 h0).1
      toRowClauses := hS.toRowClauses.frame [.coldMask, .coldTx, .coldRx]
        (by
          row_same <;> first
            | rw [hwf.state]
            | rw [hwf.reset]
            | rw [hwf.send]
            | rw [hwf.recv]
            | rw [hwf.recv_buffer]
            | rw [hwf.ends]
            | rw [hwf.send_cold]
            | rw [hwf.agreed]
            | rw [hwf.settings]
            | rw [hwf.early]
            | rw [hwf.send_buffer]
            | rw [hwf.next_rtt_config])
        (by
          row_rest
          case coldMaskSound =>
            exact hcold1)
      slot_wf := by
        have w := hS.slot_wf
        exact
          w.frame_flight hwf.recv_buffer hwf.send_buffer hwf.early hwf.sacked hwf.recv hwf.send hwf.ack_delay_ms
            hwf.settings hwf.challenge hwf.keep_alive_ms hwf.user_timeout_ms hwf.idle
            (fun hc => absurd (hwf.state.symm.trans hc) hlive)
            (fun hl => absurd (hwf.state.symm.trans hl) (ne_listen_of_ft hft))
            (fun _ => (w.connected hft).frame hwf.send hwf.recv hwf.agreed hwf.send_buffer
              hwf.recv_buffer hisn1 hwf.ends hwf.tx_base_sum hwf.tx_max_len hwf.rtt_config hunaSinceEq
              hprobeSinceEq hwf.outstanding_since hwf.last_heard (by rw [hwf.now]; exact hle)
              (by rw [hwf.rtt]; exact hrttBnd) (by rw [hwf.rtt]; exact hrtoLo) (by rw [hwf.rtt]; exact hrtoHi)
              (by rw [hwf.now]; exact hkeepFromNow)
              (by rw [hwf.congestion, hwf.cc]; unfold CongestionWf; exact ⟨hcw.1, h1.trans hiss, Nat.lt_of_le_of_lt (h3.trans h4) h5⟩)
              ⟨inc', hlast', hrm1', by rw [hwf.generation]; exact hgen⟩)
            (by rw [hwf.flight, hwf.send, hwf.send_buffer]; exact w.flight.cancelled)
      reopen_saved_sync := fun inc1 ha htw' => by
        obtain rfl := hcur inc1 ha
        rw [hwf.reopen] at htw'
        obtain ⟨b1, b2, hbSeat⟩ := hS.reopen_saved_sync inc hact0 htw'
        exact ⟨hwf.state.trans b1, hwf.opened.trans b2,
          TcpLayerTopInv.ReopenSeatIss.of_eqs hbSeat hwf.send hwf.reopen hisn1⟩
      rto_floor := fun _ _ hne => hrtoFloor hne
      persist_floor := fun _ _ hne => hpersFloor hne
      persist_at_una := fun _ _ => hpersAtUna
      time_wait_exact := fun _ _ htw' => absurd (hwf.state.symm.trans htw') hntw
      time_wait_only := fun inactive => by
        change row1.timers.time_wait = seq.FAR ∧ row1.tw_at_far = false
        rw [hwf.timers_time_wait, hwf.tw_at_far]
        exact hS.time_wait_only (by simpa only [ClosingTimerInactive, hwf.state, hwf.orphaned] using inactive)
      user_timeout_valid := hidleBounds.1
      idle_positive_and_eligible := hidleBounds.2.1
      idle_deadlines_exact := ⟨hidleBounds.2.2.1, hidleBounds.2.2.2.1, hidleBounds.2.2.2.2.1,
        hidleBounds.2.2.2.2.2,
        TcpLayerTopTimersBackoffIdle.kaOwedDue_of_owed_due (t := clk.val) (by rw [hwf.now])
          (hwf.keep_alive_owed.imp_right (fun h => ⟨h.1, h.2.2⟩))⟩
      rtt_min_floor := by simpa only [hwf.rtt_config] using hS.rtt_min_floor
      timers_wake_eq := hwf.timers_wake_eq
      owed_conn_replies := fun _ _ _ => Or.inl howed
      active_open_syn_due := fun _ _ _ _ => Or.inl howed
      ack_deadline_armed := fun inc1 idx rx ha hrx hneed hnoAck => by
        obtain rfl := hcur inc1 ha
        rw [hproto'] at hrx hneed hnoAck
        obtain ⟨c1, c2, c3, hd⟩ := hS.ack_deadline_armed inc idx rx hact0 hrx hneed hnoAck
        refine ⟨by rw [hwf.state]; exact c1, by rw [hwf.state]; exact c2,
          by rw [hwf.state]; exact c3, ?_⟩
        rcases hd with ⟨ho, _⟩ | ⟨ho, _, _⟩ | ⟨hfinA, hdeadA⟩
        · exact Or.inl ⟨hwf.ack_owed_mono ho, hwf.owes⟩
        · exact Or.inl ⟨hwf.ack_owed_mono ho, hwf.owes⟩
        · rcases hwf.timers_ack_cases with hfar | hsame
          · have hackTrue : row1.ack_owed = true := by
              split at hack
              · rw [hrow1Eq]; exact hack.1
              · rw [hrow1Eq, hack.1]
                exact hdaRowRto.owed_of_cleared hfinA
                  (by rw [hrow1Eq] at hfar; exact hack.2.symm.trans hfar)
            exact Or.inl ⟨hackTrue, hwf.owes⟩
          · exact Or.inr (Or.inr ⟨hsame.symm ▸ hfinA, hsame.symm ▸ hdeadA⟩)
      unacked_rto_armed := fun inc1 t0 ha heo => by
        obtain rfl := hcur inc1 ha
        rw [hproto'] at heo
        change earliestOutstanding inc.agreed inc.proto = some t0 at heo
        have := TcpLayerTopTimersTickEcnRfc.earliestOutstanding_none hm0 hft hiss huna
        rw [this] at heo; cases heo
      unacked_retransmit_armed := fun _ _ hlt => by
        rw [hwf.send, huna] at hlt
        exact (Nat.lt_irrefl _ hlt).elim
      zwp_armed := fun _ _ _ _ _ => ⟨fun _ => Or.inl howed, fun _ => Or.inl howed⟩
      fin_queued_progress := fun _ _ _ => Or.inl howed
      fin_queued_ready := fun _ _ _ _ _ _ => howed
      unsent_progress := fun _ _ _ _ _ _ => Or.inl howed
      pending_reset_tracked := fun _ => hwf.owes
      pending_report_pullable := fun inc1 ha hnot => by
        obtain rfl := hcur inc1 ha
        exact (hnot hno').elim }
  let installed : Tcp M Bf Rn Rw Ow := raiseFlags row1 { s with rows := back (some row1) }
  have hup := TcpLayerTopTimersTickHost.slotUpdate_raise (laws := laws) (row1 := row1) hmut
  have hatNow := TcpLayerTopTimersTickShared.at_of_time_list (tcpHostForm config.receive_bytes key (tcpCookieTags none)) htime
  have hownEs : ∀ e ∈ es, (tcpHostForm config.receive_bytes key (tcpCookieTags none)).Own e :=
    fun e he => ⟨(hsilent e he).1, (hsilent e he).2.1⟩
  have framed := TcpLayerTopTimersTickFrameLog.rel_of_slot_update_log
    (recordsFit := fun records => records = cs')
    (stillReopen := fun _ => hwf.reopen)
    (ordinary := TcpLayerTopTimersTickCloseLog.closeEvs_no_handoff (by
      rw [hentriesB]
      exact TcpLayerTopTimersTickRtoRmiLog.backoff_no_handoff))
    (hdtw := fun _ h _ _ => TcpLayerTopInv.DeferredTwLive.frame h hwf.state hwf.timers_time_wait
      hwf.tw_at_far)
    hRel hslot hup TcpLayerTopTimersTickHost.raiseFlags_ro TcpLayerTopTimersTickHost.raiseFlags_ao
    hwf.generation hwf.ends hwf.bound (Or.inl hwf.reset) hlive (Or.inl hwf.state)
    (fun _ hb => ⟨hlive, by
      have hbit : (row1.cold_mask.val &&& conn.COLD_DEFERRED.val) =
          (row.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
        rw [hwf.cold_mask]; exact hcmMarked.2
      rwa [← hbit]⟩)
    hhost (closeEvs_no_wire_close_of_close hE) (closeEvs_no_rtt_cleared_of_close hE) hxopen hxtime (TcpLayerTopTimersTickFrameLog.SlotLogObservation.silent hRel.kept hsilent) htime (fun _ => howed) hprs hpend'
    hR hRows oldNotBefore oldDue (by
      intro _
      refine ⟨cs', inc', hR',
        (fun n hn => by simp only [cs', TcpLayerTopTimersTickReads.csAppend, nm]; exact ite_eq_right hn),
        ⟨pre, inc, hcs, by simp [cs', TcpLayerTopTimersTickReads.csAppend, nm, inc']; rfl,
          rfl, rfl, rfl, rfl⟩,
        hRows.reopen_no_syn_data nm hnm inc hmem,
        (fun hli => by
          have hended := TcpLayerTopTimersTickEcnShape.ended_of_nextStart_listen inc'.toConn hli
          change TcpProtoSpec.ended inc'.proto = true at hended
          rw [hproto', hm0.not_ended] at hended; cases hended),
        (by rw [hproto']; exact hRows.all_syns_ws nm hnm inc hmem),
        hslot1,
        (fun hcl => absurd (hwf.state.symm.trans hcl) hlive),
        (fun _ => hrm1), rfl⟩)
  obtain ⟨keptRel, _, reads', rows', nb', due', off, rfl⟩ := framed
  have hstep : TcpLayerTopFrameHost.SlotStep mem laws s installed cs cs' l es clk.val
      at_ row row1 pre inc inc' :=
    { slot := hslot
      at_row := hup.at_row
      count := hup.count
      other := hup.other
      generation_eq := hwf.generation
      cs_nm := hcs
      cs'_nm := by
        simp [cs', TcpLayerTopTimersTickReads.csAppend, nm,
          TcpLayerTopTimersTickReads.extendMany, inc', Inc.appendOwn]
      cs'_other := fun n hn => by simp only [cs', TcpLayerTopTimersTickReads.csAppend, nm]; exact ite_eq_right hn
      start_eq := rfl
      pair_eq := rfl
      carried_eq := rfl
      agreed_eq := rfl
      match0 := hm0
      quiet := fun h0 hh0 => by
        rw [hhost] at hh0
        obtain ⟨tg, htg, rfl⟩ := List.mem_map.1 hh0
        exact ⟨tg, rfl, hxopen tg htg, hxtime tg htg⟩
      clk_le := by rw [hup.clock]
      reports_owed := TcpLayerTopTimersTickHost.raiseFlags_ro }
  have onTime' : OnTime (tcpHostForm config.receive_bytes key (tcpCookieTags none)) l es clk.val clk.val :=
    (onTime_backoff_of_step hRel hR hRows keptRel reads' rows' hstep hup.clock hlive hwf.state
      (reduced := false) (by simpa only [cwOpt, List.append_nil] using hproto') hatNow hownEs
      (fun _ found _ feedback same => by
        obtain ⟨x, _, rfl⟩ := List.mem_map.1 found
        cases x <;> simp [closeEv] at same)).2.2
  have hclF_st : TcpLayerTickRowForTake.stateClosed row1.state = false := by
    have casesOpen : row.state = .Established ∨ row.state = .FinWait1 ∨
        row.state = .FinWait2 ∨ row.state = .CloseWait := by
      cases hs : row.state <;> simp [hs, IsOpenDataState] at hopen ⊢
    rw [hwf.state]; rcases casesOpen with hs | hs | hs | hs <;>
      simp [TcpLayerTickRowForTake.stateClosed, hs]
  have selected := tick_row_for_take_spec mem s at_ clk row row1 back hmut hdispatch
  rw [hclF_st] at selected
  have hpair_tick := ok_inj (htick.symm.trans selected)
  have hclF : closed = false := (Prod.mk.inj hpair_tick).1
  have hafterInst : after = installed := (Prod.mk.inj hpair_tick).2
  subst hclF hafterInst
  have hslot_after : SlotSome mem installed at_ row1 := by
    obtain ⟨n, hn, hlt, _⟩ := hslot
    obtain ⟨_, srd⟩ := laws.rows.2.1 s.rows at_ row back hmut row1
    exact ⟨n, hup.count.trans hn, hlt, by
      change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row1)) at_ = ok (some row1)
      rw [srd]; simp⟩
  have hcntAfter0 : (rtoExpiryCount row).val =
      min (retransmissionTimeouts inc.agreed (entries inc.log ++ [.timerExpired clk.val])
        (UInt32.ofNat row.send.una.val)) U8.max :=
    (deferred_rtoStallSince_and_count (now := clk) hm0 hft hntw hiss huna hdef hrec horig htr0
      armed).2.2.2.2
  have hcount1' : row1.retrans.retransmissions = rtoExpiryCount row := by
    have hrtoEqCnt : rtoExpiryCount ready = rtoExpiryCount row := by
      unfold rtoExpiryCount
      have hrs : ready.send = row.send := by
        rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
      have hrp : ready.incarnation.probe_answered = row.incarnation.probe_answered := by
        rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
      simp only [hrs, hreadyRet, hrp]
    rw [hwf.retrans]
    by_cases h1c : TcpLayerTopTimersTickReturnRun.R1Hit ready clk
    · dsimp only [marked]; rw [hiteL _ _ _ h1c]; exact hrtoEqCnt
    · dsimp only [marked]; rw [hiteR _ _ _ h1c]; exact hrtoEqCnt
  have hadv1 : row1.retrans.r1_advised = true ↔ row.retrans.r1_advised = true ∨ RtoR1Due row clk := by
    rw [hwf.retrans]
    by_cases h1c : TcpLayerTopTimersTickReturnRun.R1Hit ready clk
    · dsimp only [marked]; rw [hiteL _ _ _ h1c]
      exact ⟨fun _ => Or.inr (hr1Iff.mp h1c), fun _ => rfl⟩
    · dsimp only [marked]; rw [hiteR _ _ _ h1c]
      change ready.retrans.r1_advised = true ↔ _
      rw [hreadyRet]
      exact ⟨Or.inl, fun h => h.resolve_right (fun d => h1c (hr1Iff.mpr d))⟩
  have hrtoCountAfter : row1.retrans.retransmissions.val =
      min (retransmissionTimeouts inc.agreed (entries inc.log ++ [.timerExpired clk.val])
        (UInt32.ofNat row.send.una.val)) U8.max := by
    obtain ⟨_, _, _, _, hcntAfter⟩ :=
      deferred_rtoStallSince_and_count (now := clk) hm0 hft hntw hiss huna hdef hrec horig htr0
        armed
    have hrtoEqCnt : rtoExpiryCount ready = rtoExpiryCount row := by
      unfold rtoExpiryCount
      have hrs : ready.send = row.send := by
        rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
      have hrr : ready.retrans = row.retrans := hreadyRet
      have hrp : ready.incarnation.probe_answered = row.incarnation.probe_answered := by
        rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
      simp only [hrs, hrr, hrp]
    rw [← hcntAfter, hwf.retrans]
    by_cases h1c : TcpLayerTopTimersTickReturnRun.R1Hit ready clk
    · dsimp only [marked]; rw [hiteL _ _ _ h1c]; exact congrArg UScalar.val hrtoEqCnt
    · dsimp only [marked]; rw [hiteR _ _ _ h1c]; exact congrArg UScalar.val hrtoEqCnt
  have hfh1 : row1.retrans.first_handoff = .Deferred := by
    rw [hwf.retrans]
    by_cases h1c : TcpLayerTopTimersTickReturnRun.R1Hit ready clk
    · dsimp only [marked]; rw [hiteL _ _ _ h1c]; change ready.retrans.first_handoff = _; rw [hreadyRet]; exact hdef
    · dsimp only [marked]; rw [hiteR _ _ _ h1c]; change ready.retrans.first_handoff = _; rw [hreadyRet]; exact hdef
  have hus1 : row1.retrans.retry_since = row.retrans.retry_since := by
    rw [hwf.retrans]
    by_cases h1c : TcpLayerTopTimersTickReturnRun.R1Hit ready clk
    · dsimp only [marked]; rw [hiteL _ _ _ h1c]; change ready.retrans.retry_since = _; rw [hreadyRet]
    · dsimp only [marked]; rw [hiteR _ _ _ h1c]; change ready.retrans.retry_since = _; rw [hreadyRet]
  have hprobe_seen1 : row1.retrans.probe_seen = row.retrans.probe_seen := by
    rw [hwf.retrans]
    by_cases h1c : TcpLayerTopTimersTickReturnRun.R1Hit ready clk
    · dsimp only [marked]; rw [hiteL _ _ _ h1c]; change ready.retrans.probe_seen = _; rw [hreadyRet]
    · dsimp only [marked]; rw [hiteR _ _ _ h1c]; change ready.retrans.probe_seen = _; rw [hreadyRet]
  have hprobe_since1 : row1.retrans.probe_since = row.retrans.probe_since := by
    rw [hwf.retrans]
    by_cases h1c : TcpLayerTopTimersTickReturnRun.R1Hit ready clk
    · dsimp only [marked]; rw [hiteL _ _ _ h1c]; change ready.retrans.probe_since = _; rw [hreadyRet]
    · dsimp only [marked]; rw [hiteR _ _ _ h1c]; change ready.retrans.probe_since = _; rw [hreadyRet]
  have hlast_send1 : row1.incarnation.last_send = row.incarnation.last_send := by
    have hreadyLastSend : ready.incarnation.last_send = row.incarnation.last_send := by
      rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
    have hmarkedLastSend : marked.incarnation.last_send = row.incarnation.last_send := by
      by_cases h1c : TcpLayerTopTimersTickReturnRun.R1Hit ready clk
      · dsimp only [marked]; rw [hiteL _ _ _ h1c]; exact hreadyLastSend
      · dsimp only [marked]; rw [hiteR _ _ _ h1c]; exact hreadyLastSend
    rcases hidleCases with ⟨_, hrtoB⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, hrtoB⟩ <;>
      rw [hrow1Eq, hrtoB] <;> exact hmarkedLastSend
  have hest1 : (RttProofs.tcp row1.rtt).estimate = (RttProofs.tcp row.rtt).estimate := by
    have hrtt1 : row1.rtt = rowRto.rtt := by rw [hrow1Eq]
    have hrttReady : ready.rtt = row.rtt := by
      rcases hready.fields_eq with rfl | ⟨_, _, rfl, _⟩ <;> rw [hrI]
    rw [hrtt1, hest_rto, hrttReady]
  have hmss12 : row1.congestion.mss = row.congestion.mss := by rw [hwf.congestion]
  have hrep_eq : (row.reports.pending || s.reports_owed) = s.reports_owed := by
    cases hs : s.reports_owed
    · simp [hRel.host_queue.reports_owed_sound hs at_ row hslot]
    · simp
  have hadv_eq : (row.retrans.negative_advice_owed || s.advice_owed) = s.advice_owed := by
    cases hs : s.advice_owed
    · simp [hRel.host_queue.advice_owed_sound hs at_ row hslot]
    · simp
  have hrowRec1 : RowRecords (runsLaw laws) row1 inc' :=
    rowRecords_open_deferred_backoff (s := s)
      (by rw [hrep_eq, hadv_eq]; exact hS : SlotInv laws config key none cs l clk
        (row.reports.pending || s.reports_owed)
        (row.retrans.negative_advice_owed || s.advice_owed) at_ row)
      hm0 ⟨hrec, hRowsPlus.reads hslot hlast, hRowsPlus.path hslot hlast, hRowsPlus.sack hslot hlast⟩
      hopen huna
      (TcpLayerTopDataGeneralEnvTrace.iss_lt_max_of_slot hRows hR hslot
        (by
          have hO := hopen
          generalize row.state = st at hO ⊢
          cases st <;> first | exact False.elim hO | simp) hlast hm0)
      hdef hle hwf hfh1 hus1 hrtoCountAfter hest1 hmss12 hprobe_seen1 hlast_send1
      hprobe_since1 hisn1 armed hcount1' hcntAfter0 hadv1
  have hoffCs : ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n := fun n hn => by
    simp only [cs', TcpLayerTopTimersTickReads.csAppend, nm]; exact ite_eq_right hn
  have hRecs1 : RecordsInv laws installed cs' :=
    recordsInv_of_slotUpdate hRecs hup hslot hoffCs (fun _ => by
      have hid := recordId_of_gen (i := at_) hwf.generation
      have hlast_nm : (cs' nm).getLast? = some inc' := by
        simp [cs', TcpLayerTopTimersTickReads.csAppend,
          TcpLayerTopTimersTickReads.extendMany, inc', Inc.appendOwn]
      have logEq : entries inc'.log = entries inc.log ++
          rtoBackoffEntries clk.val none false na rep := by
        change entries (Inc.appendOwn inc (entriesB.map Ev.entry)).log = _
        rw [TcpLayerTopFrame.appendOwn_entries, entries_map_entry, hentriesB]
      refine ⟨(fun c hc => by
        rw [hid, hlast_nm] at hc
        obtain rfl := Option.some.inj hc
        exact hrowRec1), ?_, ?_⟩
      swap
      · -- The RTO backoff cancels the path retry (`Flight::cancel_retry`) and logs
        -- only timer, report and advice entries.
        have hcs' : cs' (slotRecordId at_ row1) = pre ++ [inc'] := by
          rw [hid]; simp [cs', TcpLayerTopTimersTickReads.csAppend, nm, inc']; rfl
        rw [hcs']
        have old := (hRecs at_ row hslot).retry
        rw [hcs] at old
        exact TcpLayerPathRetry.RowRetry.cancelled old hwf.flight
          (congrArg conn.Sending.una hwf.send) (congrArg conn.Sending.max hwf.send)
          (congrArg conn.Sending.fin hwf.send) (fun four => hwf.state ▸ four) rfl logEq
          (fun _ pos lo hi => by
            rw [logEq, TcpLayerTopTimersRtoRfc.proj_rtoBackoffEntries]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hwf.send] at lo hi
            exact (old.last hft).history.outstanding pos lo hi)
          (fun e he z m sent => by
            rcases hE e he with h1 | ⟨_, h1⟩ | ⟨_, h1⟩ | h1 | h1 <;> rw [h1] at sent <;> cases sent)
          (fun e he t n confirmed => by
            rcases hE e he with h1 | ⟨_, h1⟩ | ⟨_, h1⟩ | h1 | h1 <;> rw [h1] at confirmed <;>
              cases confirmed)
      intro current latest released waiting
      rw [hid, hlast_nm] at latest
      obtain rfl := Option.some.inj latest
      exact orphanDeadlineStep_backoff logEq rfl hwf.state hwf.orphaned hwf.timers_time_wait hwf.tw_at_far
        ((hRecs at_ row hslot).orphan_deadline inc hlast) released waiting)
  have hPlus1 : TcpTopInvPlus mem laws config key none installed (l ++ es) h :=
    ⟨keptRel.kept, keptRel.clock_inv, keptRel.host_queue,
      ⟨cs', reads', ⟨rows', hRecs1⟩, nb', due'⟩, keptRel.no_wire_close, keptRel.no_rtt_cleared, keptRel.open_first⟩
  have htickOut : TcpLayerTopTimersTickRelOut.TickRowOut mem laws config key none s l h at_ row clk false installed :=
    TcpLayerTopTimersTickRelOut.tick_row_out_of_due hslot hmut (Or.inl hdue) hdispatch (Or.inl hwf.state)
      ⟨es, keptRel, hatNow, hownEs⟩ htick
  exact ⟨rfl, htickOut, hslot_after, hwf.state, es, cs', hatNow, hownEs, onTime',
    hPlus1, reads', ⟨rows', hRecs1⟩, nb', due', hoffCs⟩

end OpenDueTickPlus
end TcpLayerTopDataArriveDuePlus
