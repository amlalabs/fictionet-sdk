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
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.SynRecv.Due.RowsEquivSteps
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.CalmTick
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.Observers.SynRecvEstablishedFalse
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.RtoBackoff
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.SavedTw
import TcpLayer.Lemmas.Handshake.SynRecv.Resumed
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.RowsInvPlus.Returns.RowRecordsReturnTwOfRun
import TcpLayer.Lemmas.RowsInvPlus.Steps
import TcpLayer.Lemmas.RowsInvPlus.Timers.TickRowOutReturnListenWithTimingPlus
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Rto.Specs
import TcpLayer.Lemmas.Timers.Tick.Calm
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Close.Idle.TickRowOutCloseWithTiming
import TcpLayer.Lemmas.Timers.Tick.Close.Log
import TcpLayer.Lemmas.Timers.Tick.Close.R2.TickRowOutR2WithTiming
import TcpLayer.Lemmas.Timers.Tick.Close.Rel.TickCloseRelWithTiming
import TcpLayer.Lemmas.Timers.Tick.Early
import TcpLayer.Lemmas.Timers.Tick.Ecn.Shape.TickEcnShape
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Timers.Tick.Frame.Log
import TcpLayer.Lemmas.Timers.Tick.Host.TickLoopDone
import TcpLayer.Lemmas.Timers.Tick.LogParts
import TcpLayer.Lemmas.Timers.Tick.Now
import TcpLayer.Lemmas.Timers.Tick.Reads
import TcpLayer.Lemmas.Timers.Tick.Reads.Entries
import TcpLayer.Lemmas.Timers.Tick.RecordInputs
import TcpLayer.Lemmas.Timers.Tick.Rel.Calm
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Return.Listen.Rel.TickReturnListenRelWithTiming
import TcpLayer.Lemmas.Timers.Tick.Return.Listen.Step.ReturnListenKeepStepOnTime
import TcpLayer.Lemmas.Timers.Tick.Return.Out.TickRowOutReturnTwWithTiming
import TcpLayer.Lemmas.Timers.Tick.Return.Rows
import TcpLayer.Lemmas.Timers.Tick.Return.Run
import TcpLayer.Lemmas.Timers.Tick.Return.Tw.Rel.TickReturnTwRelWithTiming
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Row.IdleDueTrueRfc
import TcpLayer.Lemmas.Timers.Tick.Rto
import TcpLayer.Lemmas.Timers.Tick.Rto.Cond.TimeoutStepOk
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.IdleBoundsBackoff
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.RetransSyncBackoff
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.RetransmitsOfPlan
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.SlotInvBackoff
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.TickRowOutBackoff
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Log.OnTimeBackoffOfStep
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Log.SameR1StallAppendStallQuiet
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Quiet
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickRtoShape
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickUnheldRetransmitShape
import TcpLayer.Lemmas.Timers.Tick.Shared.EvTimeLeOfRecReads
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Effect.Conn.TimersNone
import TcpLayer.Effect.Arrive.ReturnsToListen

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeSynRecvFront TcpLayerTopHandshakeSynRecvClassifyEnv
open TcpLayerTopHandshakeSynRecvDispatchProc
open TcpLayerTopHandshakeSynRecvConnected (SynRecvRoute)
open TcpLayerTopHandshakeSynRecvDue
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopCloseArriveCommon
open TcpLayerTopCloseArriveUntaken hiding netSwap
open TcpLayerTopHandshakeSynRecvEndNextResumed (SavedTw)
open TcpLayerTopHandshakeRowSpecs (TcpRowsEquiv tcpTopRel_of_rowsEquiv)
open TcpLayerTopTimersTickRelOut (TickFrame TickRowOut)
open TcpLayerStepClock (effNow stepped stepped_clock step_clock_eq)
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowsInvPlusSteps
open TcpLayerTopRowsInvPlusTimers
open TcpLayerTopRowsInvPlusReturns
open TcpLayerTopFrame
open TcpLayerTopTimersTickCloseLog (closeEv)
open TcpLayerTopTimersTickRtoCond
open TcpLayerTopTimersTickRtoRmiLog
open TcpLayerTopTimersTickRtoRmiQuiet
open TcpLayerTopTimersTickRtoShape
open TcpLayerTopTimersTickRtoOk
open TcpLayerTopTimersTickEcnShape (TickEcnRelease)
open TcpLayerTopHandshakeSynRecvResumed (resumedNext resumedNext_entries)
open TcpLayerArrive (ok_inj)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvDuePlus

/-! # TcpLayerTopHandshakeSynRecvDuePlus: the six-branch sent SYN-RECEIVED due-tick dispatcher -/

/-! ## Section 5: Six-branch sent `SYN-RECEIVED` and unsent `SYN-RECEIVED` due-tick dispatchers over `TcpTopInvPlus` -/

variable {M Bf Rn Rw Ow : Type}

/-- `synRecv_due_tick_plus`, with the state each R2 branch leaves the row in. -/
theorem synRecv_due_tick_plus_branch
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s0 : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    {slot : Usize} {row : conn.Conn Bf Rn} {eff : U64}
    (hRel : TcpTopRel mem laws config key s0 l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRowsPlus : RowsInvPlus mem laws config key s0 cs l)
    (hNB : NotBeforeInv mem laws s0 cs l)
    (hDue : DueInv mem laws s0 cs l)
    (hclk : s0.clock = eff)
    (hslot : SlotSome mem s0 slot row)
    (hsr : row.state = .SynReceived)
    (hsent : row.send.iss.val < row.send.max.val)
    (hwake : row.timers.wake.val ≤ eff.val ∧ row.timers.wake < seq.FAR)
    (hinputs : TcpLayerTopTimersTickRtoOk.TickRecordInputsCs laws config key cs slot row eff)
    (_hsavedTwRec : row.reopen.from_tw = true → ∀ sv pre prev inc,
      row.reopen.saved = some sv →
      cs (slotRecordId slot row) = pre ++ [prev, inc] →
      SavedTwRecords sv prev row.now.val) :
    ∃ closed after current events cs',
      Tcp.tick_row_for_take mem s0 slot eff = ok (closed, after) ∧
      TickFrame mem s0 after slot ∧
      SlotSome mem after slot current ∧
      TcpTopInvPlus mem laws config key after (l ++ events) h ∧
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ events)) cs' ∧
      RowsInvPlus mem laws config key after cs' (l ++ events) ∧
      NotBeforeInv mem laws after cs' (l ++ events) ∧
      DueInv mem laws after cs' (l ++ events) ∧
      (tcpHostForm config.receive_bytes key).At eff.val events ∧
      OnTime (tcpHostForm config.receive_bytes key) l events eff.val eff.val ∧
      SynRecvDueTickOutcome row eff closed current ∧
      -- the R2 branches (2, 3, 4): which state the row is left in
      (¬ ((row.user_timeout_at.val ≤ eff.val ∧ row.user_timeout_at.val < seq.FAR.val) ∨
          TcpLayerTopTimersTickRow.idleUtAtFar row eff) ∧
        (row.timers.retransmit.val ≤ eff.val ∧ row.timers.retransmit.val < seq.FAR.val) ∧
        RtoR2Hit row eff →
        current.state = .Closed ∨
        (current.state = .TimeWait ∧ (row.reopen.from_tw = true ∧ row.reopen.saved.isSome = true)) ∨
        (current.state = .Listen ∧ ¬ (row.reopen.from_tw = true ∧ row.reopen.saved.isSome = true) ∧
          TcpLayerReturnsToListen.returnsToListen row = true)) := by
  subst hclk
  have hRows := hRowsPlus.1
  have hRec := hRowsPlus.2
  have hdue : TcpLayerTopTimersTickEarly.TickDue row s0.clock := Or.inl ⟨hwake.1, hwake.2⟩
  have hinv := TcpLayerTopTimersTickSlot.slotInv_of_invs hRel.clock_inv hRel.host_queue hRows hNB hDue hslot
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  have hunaEq : row.send.una = row.send.iss := (hinv.syn_una_iss_sync hft).1 (Or.inr hsr)
  have houtstanding : row.send.una.val < row.send.max.val := by rw [hunaEq]; exact hsent
  have hnotTw : ¬ TcpLayerTopTimersTickReturnRun.TwDue row s0.clock := by
    intro htw; have := htw.1; rw [hsr] at this; cases this
  have noOrphan : TcpEffect.isFinWait2Due row s0.clock ≠ true :=
    TcpEffect.not_fin_wait_2_due_of_state (fun waiting => conn.State.noConfusion (hsr.symm.trans waiting))
  obtain ⟨row1, back, closed, after, hrun0, hmut, htick, hdirect⟩ :=
    TcpLayerTopTimersTickRelCalm.tick_row_for_take_due_exists s0 s0.clock hinv hslot hdue
  have hrun_bumped : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := if s0.clock > row.now then s0.clock else row.now } s0.clock = ok row1 :=
    (TcpLayerTopTimersTickHost.output_tick_bumped _ _ _ _ row s0.clock).trans hrun0
  have hle_now : row.now.val ≤ s0.clock.val := hinv.row_now_le
  have hpre : TcpLayerTopTimersTickReturnRun.RunPre row := runPre_of_slotInv hinv hft
  by_cases hidle : (row.user_timeout_at.val ≤ s0.clock.val ∧ row.user_timeout_at.val < seq.FAR.val) ∨
      TcpLayerTopTimersTickRow.idleUtAtFar row s0.clock
  · -- Branch 1: idle / user-timeout close (`closed = true`).
    obtain ⟨hcl_true, out, events, kept, atNow, _, cs', reads', rows', nb', due', off, onTime'⟩ :=
      TcpLayerTopTimersTickCloseIdle.tick_row_out_close_with_timing
        hR hRows hNB hDue hRel rfl hslot (Or.inr (Or.inr ⟨⟨hwake.1, hwake.2⟩, hnotTw,
          noOrphan, Or.inl hidle⟩)) htick
    obtain ⟨_, _, _, _, frame, _, cur, currentSlot, closedIff, _⟩ := id out
    have hstClosed : cur.state = .Closed := closedIff.mp hcl_true
    subst hcl_true
    have hrec' : RecordsInv laws after cs' :=
      recordsInv_out_gone hRec hslot out
        (fun r hr => by rw [slot_row_eq hr currentSlot, hstClosed]; exact id) off
    have hplus' : TcpTopInvPlus mem laws config key after (l ++ events) h :=
      ⟨kept.kept, kept.clock_inv, kept.host_queue,
        ⟨cs', reads', ⟨rows', hrec'⟩, nb', due'⟩, kept.no_wire_close, kept.no_rtt_cleared, kept.open_first⟩
    exact ⟨true, after, cur, events, cs', htick, frame, currentSlot, hplus', reads',
      ⟨rows', hrec'⟩, nb', due', atNow, onTime', .closed cur hstClosed, fun r2 => absurd hidle r2.1⟩
  · have hnoIdle : TcpLayerTopTimersTickCalmIdle.IdleNoClose row s0.clock :=
      ⟨fun x => hidle (Or.inl x), fun x => hidle (Or.inr x),
        TcpLayerTopTimersTickRow.not_keepAliveAbortDue_of_slot_not_eligible hNB hslot
          (by simp [TcpEffect.KeepAliveEligible, show row.incarnation.state = .SynReceived from hsr])⟩
    by_cases hret : row.timers.retransmit.val ≤ s0.clock.val ∧
        row.timers.retransmit.val < seq.FAR.val
    · by_cases hr2 : RtoR2Hit row s0.clock
      · have hretDue : TcpLayerTopTimersTickReturnRun.ReturnDue row s0.clock :=
          { syn_received := hsr, wake_due := ⟨hwake.1, hwake.2⟩, idle_kept := hnoIdle,
            retransmit_due := hret, outstanding := houtstanding, r2_hit := hr2 }
        have hsynRetry : TcpLayerTopTimersTickReturnListenStep.SynRetryMatches (cs := cs) slot row :=
          TcpLayerTopTimersTickRecordInputs.synRetryMatches_of_rowsInvPlus_flight
            hRowsPlus hslot hft houtstanding
        by_cases hsaved : row.reopen.from_tw = true ∧ row.reopen.saved.isSome = true
        · -- Branch 2: R2 return to TIME-WAIT (keeps `.TimeWait` or closes immediately).
          obtain ⟨out, events, kept, atNow, _, _, cs', reads', rows', nb', due', off, lastTw, onTime'⟩ :=
            TcpLayerTopTimersTickReturnOut.tick_row_out_return_tw_of_run_with_timing_records
              hRel hR hRows hNB hDue rfl hslot hmut hrun_bumped ⟨hretDue, hsaved⟩ hsynRetry htick
          obtain ⟨_, _, _, _, frame, _, cur, currentSlot, closedIff, _⟩ := id out
          have hp := fun hft' hsyn =>
            TcpLayerTopTimersTickReturnOut.syn_probe_not_answered hRel hslot hft' hsyn
          obtain ⟨_, _, _, _, _, hends, hstCases, hslot1, _, _, _⟩ :=
            TcpLayerTopTimersTickReturnTwRel.tick_return_tw_rel_with_timing
              hRel hR hRows hNB hDue rfl hslot hmut hrun_bumped ⟨hretDue, hsaved⟩ htick hsynRetry hp
          obtain rfl := slot_row_eq hslot1 currentSlot
          rcases hstCases with htw | hcl
          · have hclosedF : closed = false := by
              cases closed with
              | false => rfl
              | true => have := closedIff.mp rfl; rw [htw] at this; cases this
            subst hclosedF
            obtain ⟨rowI, rowR1, self1, hk, hmark, hres, hclIfDue, hkeepIfNotDue⟩ :=
              TcpLayerTopTimersTickReturnRun.tick_return_tw_run
                mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
                row row1 s0.clock hle_now hpre ⟨hretDue, hsaved⟩ hrun0
            have hnotTwSelf : ¬ TcpLayerTopTimersTickReturnRun.TwDue self1 s0.clock := by
              intro hdueSelf
              have hclRun := hclIfDue hdueSelf
              obtain ⟨_, r', _, hcl', hr', _, _, _, _⟩ :=
                TcpLayerTopTimersTickRow.close_row_spec
                  mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                  mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
                  { self1 with reports := { self1.reports with close := conn.CloseReport.Normal, pending := true } }
              have hr1eq : row1 = r' := ok_inj (hclRun.symm.trans hcl')
              rw [hr1eq, hr'] at htw; cases htw
            have hrow1EqSelf : row1 = self1 := hkeepIfNotDue hnotTwSelf
            obtain ⟨sv, hsv⟩ := Option.isSome_iff_exists.mp hsaved.2
            have hpresR1 : rowR1.reopen.saved = some sv := by
              rw [TcpLayerTopTimersTickReturnRun.marked_restore_saved hk hmark]; exact hsv
            obtain ⟨mask, hactual, _⟩ :=
              TcpLayerTopTimersTickRto.restore_time_wait_spec
                mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
                rowR1 sv hpresR1
            have hmaskLim := TcpLayerTopTimersTickRto.restore_time_wait_lim
              mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
              rowR1 sv hpresR1 mask hactual
            have hselfEq : self1 = { TcpLayerTopTimersTickRto.timeWaitRestoreRow rowR1 sv with
                incarnation.cold_mask := mask, changed := true } := ok_inj (hres.symm.trans hactual)
            have hrow1Eq : row1 = { TcpLayerTopTimersTickRto.timeWaitRestoreRow rowR1 sv with
                incarnation.cold_mask := mask, changed := true } := hrow1EqSelf.trans hselfEq
            have hnowR1 : rowR1.now = s0.clock := by
              rw [r1Marked_now hmark, idleKept_now hk]
            have hnowEq : row1.now = s0.clock := by
              rw [hrow1Eq]; exact hnowR1
            have hrtoFar : row1.incarnation.timers.retransmit = seq.FAR := by
              rw [hrow1Eq]; simp [TcpLayerTopTimersTickRto.timeWaitRestoreRow, conn.Timers.NONE_eq]
            have hutFar : row1.user_timeout_at = seq.FAR := by
              rw [hrow1Eq]; simp [TcpLayerTopTimersTickRto.timeWaitRestoreRow]
            have hnotTwRow1 : ¬ TcpLayerTopTimersTickReturnRun.TwDue row1 s0.clock := by
              rw [hrow1EqSelf]; exact hnotTwSelf
            have hnotTwDue : TcpLayerTopCloseSpec.isTimeWaitDue row1 s0.clock = false := by
              by_contra hne
              have ht : TcpLayerTopCloseSpec.isTimeWaitDue row1 s0.clock = true := by
                cases h0 : TcpLayerTopCloseSpec.isTimeWaitDue row1 s0.clock <;> simp_all
              obtain ⟨hst', hcond⟩ := (TcpLayerTopCloseSpec.isTimeWaitDue_eq_true_iff row1 s0.clock).mp ht
              exact hnotTwRow1 ⟨hst', hcond.imp (fun f => ⟨f.2, f.1⟩) id⟩
            have hnotFar : ¬ (s0.clock = seq.FAR ∧ row1.incarnation.tw_at_far = true) :=
              fun hf => hnotTwRow1 ⟨htw, Or.inr hf⟩
            have hnotWake : ¬ (row1.timers.wake.val ≤ s0.clock.val ∧
                row1.timers.wake.val < seq.FAR.val) := by
              intro hw
              have hwkEq : row1.timers.wake = row1.timers.time_wait := by
                rw [hrow1Eq]; simp [TcpLayerTopTimersTickRto.timeWaitRestoreRow]
              rw [hwkEq] at hw
              exact hnotTwRow1 ⟨htw, Or.inl hw⟩
            have hrec' : RecordsInv laws after cs' := by
              refine recordsInv_out_tw hRec hslot out off lastTw ?_
              intro r pre prev inc hrSlot _ hL _ savedEst
              obtain rfl := slot_row_eq hrSlot currentSlot
              have hlastInc : (cs (slotRecordId slot row)).getLast? = some inc := by
                rw [hL]; simp
              obtain ⟨_, _, _, hm0⟩ :=
                TcpLayerTopTimersTickRecordInputs.rowMatchesInc_of_last hRows hslot hft hlastInc
              have hact0 : ActiveRowInc mem laws s0 cs l slot row inc :=
                ⟨hslot, by rw [hsr]; exact conn.State.noConfusion, hlastInc, hm0⟩
              obtain ⟨_, _, sv0, pre0, prev0, hsv0, hcs0, hbody0, -⟩ :=
                hRows.reopen_saved_sync slot row inc hact0 hsaved.1
              obtain rfl := Option.some.inj (hsv.symm.trans hsv0)
              obtain ⟨_, hcons⟩ := List.append_inj' (hL.symm.trans hcs0) rfl
              obtain rfl := (List.cons.inj hcons).1
              exact rowRecords_restore_time_wait (mem := mem) (laws := laws) hbody0 savedEst
                ((hRec slot row hslot).saved hsr hsaved.1 sv pre prev inc hsv hL).2 hsr hsaved.1 hsv hL
                (by rw [hnowR1]; exact hle_now) hrow1Eq hmaskLim
            have hplus' : TcpTopInvPlus mem laws config key after (l ++ events) h :=
              ⟨kept.kept, kept.clock_inv, kept.host_queue,
                ⟨cs', reads', ⟨rows', hrec'⟩, nb', due'⟩, kept.no_wire_close, kept.no_rtt_cleared, kept.open_first⟩
            exact ⟨false, after, row1, events, cs', htick, frame, currentSlot, hplus', reads',
              ⟨rows', hrec'⟩, nb', due', atNow, onTime',
              .timeWait row1 htw hnowEq hnotTwDue hrtoFar hutFar hends hnotWake hnotFar,
              fun _ => Or.inr (Or.inl ⟨htw, hsaved⟩)⟩
          · have hclosedT : closed = true := closedIff.mpr hcl
            subst hclosedT
            have hrec' : RecordsInv laws after cs' :=
              recordsInv_out_gone hRec hslot out
                (fun r hr => by rw [slot_row_eq hr currentSlot, hcl]; exact id) off
            have hplus' : TcpTopInvPlus mem laws config key after (l ++ events) h :=
              ⟨kept.kept, kept.clock_inv, kept.host_queue,
                ⟨cs', reads', ⟨rows', hrec'⟩, nb', due'⟩, kept.no_wire_close, kept.no_rtt_cleared, kept.open_first⟩
            exact ⟨true, after, row1, events, cs', htick, frame, currentSlot, hplus', reads',
              ⟨rows', hrec'⟩, nb', due', atNow, onTime', .closed row1 hcl, fun _ => Or.inl hcl⟩
        · by_cases hpassive : TcpLayerReturnsToListen.returnsToListen row = true
          · -- Branch 3: R2 passive return to LISTEN (keeps `.Listen` or closes on conflict).
            obtain ⟨out, events, kept, atNow, _, _, cs', reads', rows', nb', due', off, onTime'⟩ :=
              TcpLayerTopTimersTickReturnOut.tick_row_out_return_listen_with_timing
                hRel hR hRows hNB hDue rfl hslot ⟨hretDue, hsaved, hpassive⟩ hsynRetry htick
            obtain ⟨_, _, _, _, frame, _, cur, currentSlot, closedIff, _⟩ := id out
            have hp := fun hft' hsyn =>
              TcpLayerTopTimersTickReturnOut.syn_probe_not_answered hRel hslot hft' hsyn
            obtain ⟨_, _, _, _, _, hends, hstCases, cur', hslot', _, hkeep, _, _⟩ :=
              TcpLayerTopTimersTickReturnListenRel.tick_return_listen_rel_with_timing
                hRel hR hRows hNB hDue rfl hslot hmut hrun_bumped ⟨hretDue, hsaved, hpassive⟩
                hsynRetry htick hp
            obtain rfl := (slot_row_eq hslot' currentSlot).symm
            cases hcl : closed with
            | true =>
              rw [hcl] at htick
              have hclSt := closedIff.mp hcl
              have hrec' : RecordsInv laws after cs' :=
                recordsInv_out_gone hRec hslot out
                  (fun r hr => by rw [slot_row_eq hr currentSlot, hclSt]; exact id) off
              have hplus' : TcpTopInvPlus mem laws config key after (l ++ events) h :=
                ⟨kept.kept, kept.clock_inv, kept.host_queue,
                  ⟨cs', reads', ⟨rows', hrec'⟩, nb', due'⟩, kept.no_wire_close, kept.no_rtt_cleared, kept.open_first⟩
              exact ⟨true, after, cur, events, cs', htick, frame, currentSlot, hplus', reads',
                ⟨rows', hrec'⟩, nb', due', atNow, onTime', .closed cur hclSt, fun _ => Or.inl hclSt⟩
            | false =>
              rw [hcl] at htick
              have hcurEq : cur = row1 := hkeep hcl
              have hlis : cur.state = .Listen := by rw [hcurEq]; exact hstCases
              have hrec' : RecordsInv laws after cs' :=
                recordsInv_out_gone hRec hslot out
                  (fun r hr => by rw [slot_row_eq hr currentSlot, hlis]; exact id) off
              have hwakeFar : cur.timers.wake = seq.FAR :=
                ((rows'.slot_wf slot cur currentSlot).listener hlis).1
              have hnotTwRow : row.reopen.from_tw = false := by
                cases hf : row.reopen.from_tw with
                | false => rfl
                | true =>
                  exfalso
                  obtain ⟨inc, hlast, hrm, _⟩ :=
                    TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc hRows hslot hft
                  have hact : ActiveRowInc mem laws s0 cs l slot row inc :=
                    ⟨hslot, by rw [hsr]; exact conn.State.noConfusion, hlast, hrm⟩
                  obtain ⟨_, _, sv, _, _, hsv, _⟩ := hRows.reopen_saved_sync slot row inc hact hf
                  exact hsaved ⟨hf, by rw [hsv]; rfl⟩
              obtain ⟨rowI, rowR1, hk, hmark, hla⟩ :=
                TcpLayerTopTimersTickReturnRun.tick_return_listen_run
                  mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                  mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
                  row row1 s0.clock hle_now hpre ⟨hretDue, hsaved, hpassive⟩ hrun0
              obtain ⟨_, row', _, hla', hrow', _, _, _⟩ :=
                TcpLayerTopTimersTickRto.passive_back_to_listen_spec
                  mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                  mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
                  rowR1
              have hr1eq : row1 = row' := ok_inj (hla.symm.trans hla')
              have hnowEq : cur.now = s0.clock := by
                rw [hcurEq, hr1eq, hrow']
                change rowR1.now = s0.clock
                rw [r1Marked_now hmark, idleKept_now hk]
              have hportEq : cur.ends.local_port = row.ends.local_port := by
                rw [hcurEq, hends]
              have hboundEq : cur.bound = row.bound := by
                rw [hcurEq, hr1eq, hrow']
                change rowR1.bound = row.bound
                rw [r1Marked_bound hmark]
                exact (TcpLayerTopTimersTickCalmIdle.idleKept_fields hk).bound
              have hplus' : TcpTopInvPlus mem laws config key after (l ++ events) h :=
                ⟨kept.kept, kept.clock_inv, kept.host_queue,
                  ⟨cs', reads', ⟨rows', hrec'⟩, nb', due'⟩, kept.no_wire_close, kept.no_rtt_cleared, kept.open_first⟩
              exact ⟨false, after, cur, events, cs', htick, frame, currentSlot, hplus', reads',
                ⟨rows', hrec'⟩, nb', due', atNow, onTime',
                .listen cur hlis hnowEq hwakeFar hportEq hboundEq
                  ((TcpLayerReturnsToListen.returnsToListen_iff row).mp hpassive).1 hnotTwRow,
                fun _ => Or.inr (Or.inr ⟨hlis, hsaved, hpassive⟩)⟩
          · -- Branch 4: R2 active abort (`closed = true`).
            have hnsr : ¬ (row.state = .SynReceived ∧
                ((row.reopen.from_tw = true ∧ row.reopen.saved.isSome = true) ∨
                  TcpLayerReturnsToListen.returnsToListen row = true)) := by
              rintro ⟨_, hsp⟩; exact hsp.elim hsaved hpassive
            obtain ⟨out, events, kept, atNow, _, cs', reads', rows', nb', due', off, onTime'⟩ :=
              TcpLayerTopTimersTickCloseR2.tick_row_out_r2_with_timing_cs
                hR hRows hNB hDue hRel rfl hslot ⟨hwake.1, hwake.2⟩ ⟨hnoIdle.1, hnoIdle.2.1⟩ hret houtstanding hr2
                (hinputs.2.1 hft houtstanding hr2).2 hnsr htick
            obtain ⟨_, _, _, _, frame, _, cur, currentSlot, closedIff, _⟩ := id out
            obtain ⟨_, _, _, _, _, _, hrow1Cl, _, _⟩ :=
              TcpLayerTopTimersTickCloseR2.tick_row_r2_rel_with_timing_cs
                hRel hR hRows hNB hDue rfl hslot hmut hrun_bumped ⟨hwake.1, hwake.2⟩ ⟨hnoIdle.1, hnoIdle.2.1⟩
                hret houtstanding hr2 (hinputs.2.1 hft houtstanding hr2).2 hnsr
            have hcl_true : closed = true := by
              rw [hdirect.1, hrow1Cl]; rfl
            have hstCl : cur.state = .Closed := closedIff.mp hcl_true
            subst hcl_true
            have hrec' : RecordsInv laws after cs' :=
              recordsInv_out_gone hRec hslot out
                (fun r hr => by rw [slot_row_eq hr currentSlot, hstCl]; exact id) off
            have hplus' : TcpTopInvPlus mem laws config key after (l ++ events) h :=
              ⟨kept.kept, kept.clock_inv, kept.host_queue,
                ⟨cs', reads', ⟨rows', hrec'⟩, nb', due'⟩, kept.no_wire_close, kept.no_rtt_cleared, kept.open_first⟩
            exact ⟨true, after, cur, events, cs', htick, frame, currentSlot, hplus', reads',
              ⟨rows', hrec'⟩, nb', due', atNow, onTime', .closed cur hstCl, fun _ => Or.inl hstCl⟩
      · -- Branch 5: RTO backoff (stays `.SynReceived`).
        have hbranch : TickRtoBackoff row s0.clock :=
          { time_wait_not_due := hnotTw, wake_due := ⟨hwake.1, hwake.2⟩, idle_kept := hnoIdle,
            retransmit_due := hret, outstanding := houtstanding, r2_not_hit := hr2,
            orphan_not_due := noOrphan }
        obtain ⟨inc, hlast, matched, _⟩ :=
          TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc hRows hslot hft
        obtain ⟨init, hcs_last⟩ := List.getLast?_eq_some_iff.mp hlast
        have hrange : TimerResentRange row inc := (hinputs.1 hbranch init inc hcs_last).1
        have hretry : BackoffRetry (tcpLocalConfigOf config.receive_bytes key) inc row s0.clock :=
          (hinputs.1 hbranch init inc hcs_last).2
        let nm := slotRecordId slot row
        let es := rtoEntries inc row row1.congestion s0.clock
        let evs := es.map (closeEv nm inc.pair)
        let tags := es.map (TcpLayerTopTimersTickReads.tickTag inc.pair)
        let afterInc := Inc.appendOwn inc (es.map Ev.entry)
        let records := TcpLayerTopTimersTickReads.csAppend cs nm init inc (es.map Ev.entry)
        let installed : Tcp M Bf Rn Rw Ow :=
          TcpLayerTickRowForTake.raiseFlags row1 { s0 with rows := back (some row1) }
        obtain ⟨backoffValues, backoffRun⟩ :=
          tick_rto_shape
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
            hinv rfl hbranch hrun0
        have hk := backoffRun.idle.kept
        have hut_r1 := backoffRun.idle.user_timeout_at
        have hack_s := backoffRun.ack_settled
        have hpers_s := backoffRun.persist_settled
        have hrow1_tail := backoffRun.result_row
        have hrt_val := backoffRun.effects.retry_deadline
        have hrto_val := backoffRun.effects.rto_doubled
        have fields := backoffRun.effects.host
        have keptParts := backoffRun.effects.preserved
        have hstate : row1.state = row.state := keptParts .state (by decide)
        have hstSr : row1.state = .SynReceived := hstate.trans hsr
        have hlive : row.state ≠ .Closed := TcpLayerTopTimersTickCalmIdle.ne_closed_of_ft hft
        have hnamed : nm ∈ names (toHostLog l) := matched.in_names
        have hmember : inc ∈ cs nm := by rw [hcs_last]; simp
        have hvalid : inc.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig :=
          (hR.1 nm hnamed).2.2.2.2.2.2.2.2 inc hmember
        have hsamples : RttSamplesOk inc.agreed (entries inc.log) := by
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, sampleRule, _⟩ := hvalid
          exact sampleRule
        have holdTimes := hRel.clock_inv.host_time_le
        have htimed := TcpLayerTopTimersTickShared.ev_time_le_of_recReads (hR.1 nm hnamed)
          (fun ev found ta eq => holdTimes _ (TcpLayerTopRecoverable.mem_subLog found) ta eq)
          inc hmember
        have hresent := resent_by_timer_of_range matched hft (hpre.iss hft) houtstanding
          hpre.diff hrange
        have holdLast : LastRecords (runsLaw laws) row (cs (slotRecordId slot row)) :=
          hRec slot row hslot
        have holdRec : RowRecords (runsLaw laws) row inc := holdLast.last inc hlast
        have hest_false : established inc.agreed inc.proto = false :=
          synRecv_established_false matched hsr
        let cr : Bool := !TcpLayerTopTimersTickRtoShape.rtoProbe row && ectEver inc.proto
        have hproto_cw : afterInc.proto = cwOpt cr s0.clock.val inc.proto := by
          change proj (entries afterInc.log) = cwOpt cr s0.clock.val (proj (entries inc.log))
          rw [appendOwn_entries, entries_map_entry]
          exact proj_backoff (entries inc.log) s0.clock.val (rtoCong inc row row1.congestion) cr
            (rtoR1Hit row s0.clock) (rtoR1Report row s0.clock)
        obtain ⟨validAfter, _, matchAfter, containsAfter⟩ :=
          row_matches_backoff hinv matched hbranch hrun0 hsamples hvalid htimed hresent hretry
            (fun he => by rw [hest_false] at he; cases he)
            (fun he => by rw [hest_false] at he; cases he)
        have hhostRead : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
            (toHostLog (l ++ evs)) records :=
          host_reads_backoff hR hnamed hcs_last holdTimes matched.not_ended validAfter
        have hactual : TcpLayerTickRowForTake.TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst row s0.clock row1 := by
          simp only [TcpLayerTickRowForTake.TickRun, show (row.timers.wake.val ≤ s0.clock.val ∧
            row.timers.wake.val < seq.FAR.val) ∨ (s0.clock = seq.FAR ∧ row.incarnation.tw_at_far = true)
            from Or.inl ⟨hwake.1, hwake.2⟩, ↓reduceIte]
          exact hrun_bumped
        have hliveResult : TcpLayerTickRowForTake.stateClosed row.state = false := by
          rw [hsr]; rfl
        have hselectedTick : Tcp.tick_row_for_take mem s0 slot s0.clock = ok (false, installed) := by
          rw [TcpLayerTickRowForTake.tick_row_for_take_spec mem s0 slot s0.clock row row1 back
            hmut hactual,
            show row1.incarnation.state = _ from hstate]
          simp only [Bool.false_eq_true, ↓reduceIte, hliveResult, installed]
        obtain ⟨hcl_eq, hinsta_eq⟩ := Prod.mk.inj (ok_inj (htick.symm.trans hselectedTick))
        subst hcl_eq; subst hinsta_eq
        obtain ⟨_, hframe, currentSlot, reportFlags, adviceFlags, step⟩ :=
          slot_step_backoff hinv hslot hmut hcs_last hbranch hrun0 hselectedTick
        have update := TcpLayerTopTimersTickHost.slotUpdate_raise (laws := laws) (row1 := row1) hmut
        have goodSlot := slot_inv_backoff hinv hbranch hrun0 reportFlags adviceFlags step matchAfter
        obtain ⟨_, _, _, pending, _⟩ := hRel.host_queue.pending_reports_match
        obtain ⟨pendingAfter, reportsAfter⟩ := backoff_reports fields (pending slot row hslot)
        have facts : ∀ e ∈ es,
            let x := closeEv nm inc.pair e
            let tag := TcpLayerTopTimersTickReads.tickTag inc.pair e
            x.below = [] ∧ x.above = [] ∧ x.up = [] ∧ x.down = [] ∧ x.time = some s0.clock.val ∧
            tag.ev.isOpen = false ∧ tag.ev.time = some s0.clock.val ∧
            ∀ owed, owedStep owed x = some owed := by
          intro e found
          change e ∈ rtoEntries inc row row1.congestion s0.clock at found
          rcases mem_backoff found with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;>
            exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
        have quiet : ∀ x ∈ evs,
            x.below = [] ∧ x.above = [] ∧ x.up = [] ∧ x.down = [] ∧ x.time = some s0.clock.val ∧
            ∀ owed, owedStep owed x = some owed := by
          intro x found
          obtain ⟨entry, member, rfl⟩ := (List.mem_map (f := closeEv nm inc.pair)).1 found
          obtain ⟨a, b, c, d, time, _, _, owed⟩ := facts entry member
          exact ⟨a, b, c, d, time, owed⟩
        have tagQuiet : ∀ x ∈ tags, x.ev.isOpen = false ∧ x.ev.time = some s0.clock.val := by
          intro x found
          obtain ⟨entry, member, rfl⟩ :=
            (List.mem_map (f := TcpLayerTopTimersTickReads.tickTag inc.pair)).1 found
          obtain ⟨_, _, _, _, _, openCall, time, _⟩ := facts entry member
          exact ⟨openCall, time⟩
        obtain ⟨hnewRec, hreopenKept⟩ :=
          rowRecords_synRecv_rto_backoff hinv matched holdRec hsr hsent hbranch hrun0
            hretry containsAfter
        have hrec_nm : records (slotRecordId slot row) = init ++ [afterInc] := step.cs'_nm
        have hlastRec1 : LastRecords (runsLaw laws) row1 (records (slotRecordId slot row1)) := by
          rw [recordId_of_generation fields.generation_eq, hrec_nm]
          have holdInit : LastRecords (runsLaw laws) row (init ++ [inc]) := by
            simpa only [hcs_last] using holdLast
          exact holdInit.of_snoc hreopenKept (fun _ => hnewRec)
            (fun _ _ waiting => conn.State.noConfusion (hstSr.symm.trans waiting))
        have hnotEndedAfter : TcpProtoSpec.ended afterInc.proto = false := by
          rw [hproto_cw, ended_cw]
          exact matched.not_ended
        have hallSynsAfter :
            TcpProtoSpec.crossingSyns afterInc.proto = false →
              (∀ s1 ∈ TcpProtoSpec.ourSyns afterInc.proto,
                ∀ s2 ∈ TcpProtoSpec.ourSyns afterInc.proto,
                  s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
              (∀ s1 ∈ TcpProtoSpec.peerSyns afterInc.proto,
                ∀ s2 ∈ TcpProtoSpec.peerSyns afterInc.proto,
                  s1.wsValues.isEmpty = s2.wsValues.isEmpty) := by
          rw [hproto_cw, crossingSyns_cw, ourSyns_cw, peerSyns_cw]
          exact hRows.all_syns_ws nm hnamed inc hmember
        have framed : TcpTopRel mem laws config key installed (l ++ evs) h ∧
            ∃ cs',
              HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
                (toHostLog (l ++ evs)) cs' ∧
              RowsInv mem laws config key installed cs' (l ++ evs) ∧
              NotBeforeInv mem laws installed cs' (l ++ evs) ∧
              DueInv mem laws installed cs' (l ++ evs) ∧
              (∀ n, n ≠ slotRecordId slot row → cs' n = cs n) ∧ cs' = records := by
          refine TcpLayerTopTimersTickFrameLog.rel_of_slot_update_log (xs := tags)
            (recordsFit := fun cs' => cs' = records)
            (stillReopen := fun _ => fields.reopen_eq)
            (ordinary := TcpLayerTopTimersTickCloseLog.closeEvs_no_handoff (by
              intro _ found
              rcases mem_backoff found with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;>
                intro impossible <;> cases impossible))
            (hdtw := fun _ _ _ _ => TcpLayerTopInv.DeferredTwLive.of_ne (by rw [hstSr]; intro h0; cases h0))
            hRel hslot update
            TcpLayerTopTimersTickHost.raiseFlags_ro TcpLayerTopTimersTickHost.raiseFlags_ao
            fields.generation_eq (keptParts .ends (by decide)) (keptParts .bound (by decide))
            (Or.inl fields.reset_eq) hlive (Or.inl hstate)
            (fun _ bit => ⟨hlive, fields.deferred_eq ▸ bit⟩)
            (TcpLayerTopTimersTickCloseLog.toHostLog_closeEvs nm inc.pair es)
            (TcpLayerTopTimersTickCloseLog.closeEvs_no_wire_close (by
              intro e found _
              rcases mem_backoff found with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;>
                intro equal <;> cases equal)) (TcpLayerTopTimersTickCloseLog.closeEvs_no_rtt_cleared (by
              intro e found _
              rcases mem_backoff found with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;>
                intro equal <;> cases equal))
            (fun x found => (tagQuiet x found).1) (fun x found => (tagQuiet x found).2)
            (TcpLayerTopTimersTickFrameLog.SlotLogObservation.silent hRel.kept (fun x found => by obtain ⟨a, b, c, d, _⟩ := quiet x found; exact ⟨a, b, c, d⟩))
            (fun x found => (quiet x found).2.2.2.2.1)
            (fun _ owed x found => (quiet x found).2.2.2.2.2 owed)
            reportsAfter pendingAfter hR hRows hNB hDue ?_
          intro _
          refine ⟨records, afterInc, hhostRead, step.cs'_other, ?_, ?_, ?_, hallSynsAfter,
            goodSlot, (fun impossible _ => (hlive (hstate.symm.trans impossible)).elim),
            (fun _ => matchAfter), rfl⟩
          · exact ⟨_, _, step.cs_nm, step.cs'_nm, step.start_eq, step.pair_eq,
                step.carried_eq, step.agreed_eq⟩
          · exact hRows.reopen_no_syn_data nm hnamed inc hmember
          · intro listening
            have ended := TcpLayerTopTimersTickEcnShape.ended_of_nextStart_listen
              afterInc.toConn listening
            change TcpProtoSpec.ended afterInc.proto = true at ended
            rw [hnotEndedAfter] at ended
            cases ended
        obtain ⟨kept, _, reads', rows', nb', due', off, rfl⟩ := framed
        have hrec' : RecordsInv laws installed records :=
          recordsInv_of_slotUpdate hRec update hslot off (fun _ => hlastRec1)
        have atNow : (tcpHostForm config.receive_bytes key).At s0.clock.val evs :=
          TcpLayerTopTimersTickShared.at_of_time_list _ (fun x found => (quiet x found).2.2.2.2.1)
        have own : ∀ e ∈ evs, (tcpHostForm config.receive_bytes key).Own e :=
          fun x found => ⟨(quiet x found).1, (quiet x found).2.1⟩
        have onTime' : OnTime (tcpHostForm config.receive_bytes key) l evs s0.clock.val s0.clock.val :=
          (onTime_backoff_of_step hRel hR hRows kept reads' rows' step update.clock hlive hstate
            hproto_cw atNow own
            (fun _ found _ _ same => by
              obtain ⟨x, _, rfl⟩ := List.mem_map.1 found
              cases x <;> simp [TcpLayerTopTimersTickCloseLog.closeEv] at same)).2.2
        have hnowEq : row1.now = s0.clock := fields.clock_eq
        have hendsEq : row1.ends = row.ends := keptParts .ends (by decide)
        have hsent1 : row1.send.iss.val < row1.send.max.val := by
          have hissEq : row1.send.iss = row.send.iss := keptParts .sendIss (by decide)
          have hmaxEq : row1.send.max = row.send.max := keptParts .sendMax (by decide)
          rw [hissEq, hmaxEq]; exact hsent
        have hrtoGt : row1.timers.retransmit = seq.FAR ∨ s0.clock.val < row1.timers.retransmit.val := by
          have hrto_lo : 1000 ≤ row.rtt.rto.val := hpre.rto_lo
          have hpos : 0 < row1.rtt.rto.val := by rw [hrto_val]; omega
          by_cases hltF : s0.clock.val + row1.rtt.rto.val < seq.FAR.val
          · right; rw [hrt_val, Nat.min_eq_left (Nat.le_of_lt hltF)]; omega
          · left; apply UScalar.eq_of_val_eq; rw [hrt_val, Nat.min_eq_right (Nat.le_of_not_lt hltF)]
        have hackGt : row1.timers.ack = seq.FAR ∨ s0.clock.val < row1.timers.ack.val := by
          have h1 : row1.timers.ack = backoffValues.ack_at := by rw [hrow1_tail]
          rw [h1]
          split at hack_s
          · exact Or.inl hack_s.2
          · rename_i hna
            rw [hack_s.2]
            exact far_or_gt_of_not_due hna
        have htwFar : row1.timers.time_wait = seq.FAR :=
          (nb'.time_wait_only slot row1 currentSlot (by unfold ClosingTimerInactive; rw [hstSr]; simp)).1
        have hpersGt : row1.timers.persist = seq.FAR ∨ s0.clock.val < row1.timers.persist.val := by
          have h1 : row1.timers.persist = backoffValues.persist_at := by rw [hrow1_tail]
          have hr2st : backoffValues.retransmit_row.state = .SynReceived := by
            have : row1.state = backoffValues.retransmit_row.state := by rw [hrow1_tail]
            rw [← this, hstSr]
          rw [h1]
          split at hpers_s
          · exact Or.inl hpers_s
          · rename_i hnp
            rw [hpers_s]
            apply far_or_gt_of_not_due
            intro hdueP
            exact hnp ⟨hdueP, Or.inr (Or.inr (Or.inr hr2st))⟩
        have hut_eq : row1.user_timeout_at = row.user_timeout_at := by
          rw [hut_r1]
          exact idleKept_user_timeout_at houtstanding
            (fun hon => (hinv.idle_deadlines_exact.2.2.2.1 hon).2) hk
        have hidleGt : row1.timers.idle = seq.FAR ∨ s0.clock.val < row1.timers.idle.val :=
          synRecv_idle_not_due_after nb' currentSlot hstSr hnoIdle hut_eq
        have hnotWake : ¬ (row1.timers.wake.val ≤ s0.clock.val ∧ row1.timers.wake < seq.FAR) :=
          synRecv_stay_not_due_of_timers (nb'.timers_wake_eq slot row1 currentSlot)
            hrtoGt hackGt htwFar hpersGt hidleGt
        have hnotFar : ¬ (s0.clock = seq.FAR ∧ row1.incarnation.tw_at_far = true) := by
          intro hf
          have htf : row1.incarnation.tw_at_far = false :=
            (nb'.time_wait_only slot row1 currentSlot (by unfold ClosingTimerInactive; rw [hstSr]; simp)).2
          rw [htf] at hf; cases hf.2
        have hplus' : TcpTopInvPlus mem laws config key installed (l ++ evs) h :=
          ⟨kept.kept, kept.clock_inv, kept.host_queue,
            ⟨records, reads', ⟨rows', hrec'⟩, nb', due'⟩, kept.no_wire_close, kept.no_rtt_cleared, kept.open_first⟩
        exact ⟨false, installed, row1, evs, records, hselectedTick, hframe, currentSlot,
          hplus', reads', ⟨rows', hrec'⟩, nb', due', atNow, onTime',
          .synRecv row1 hstSr hnowEq hsent1 hendsEq hnotWake hnotFar,
          fun hit => absurd hit.2.2 hr2⟩
    · -- Branch 6: Calm tick (stays `.SynReceived`, logs `[]`).
      have hcalm : TcpLayerTopTimersTickCalm.TickCalm
          { row with now := if s0.clock > row.now then s0.clock else row.now } s0.clock := by
        exact ⟨hnotTw, (fun _ => ⟨hnoIdle.1, hnoIdle.2.1, hnoIdle.2.2, hret⟩), noOrphan⟩
      obtain ⟨out, kept, rows', nb', due'⟩ :=
        TcpLayerTopTimersTickRelCalm.tick_row_out_calm_with_records
          hRel hR hRows hNB hDue rfl hslot hdue hcalm htick
      obtain ⟨_, _, _, _, frame, _, cur, currentSlot, closedIff, _⟩ := id out
      have hle_b : row.now.val ≤ (if s0.clock > row.now then s0.clock else row.now).val := by
        split
        · rename_i hg; have : row.now.val < s0.clock.val := hg; omega
        · exact le_refl _
      have hclkB : (if s0.clock > row.now then s0.clock else row.now).val ≤ s0.clock.val := by
        split
        · exact le_refl _
        · exact hle_now
      obtain ⟨_, hstEq, hgenEq, hendsEq, _, _, _, _, _, _⟩ :=
        TcpLayerTopTimersTickCalm.slotInv_tick_calm _ _ _ _
          (TcpLayerTopTimersTickNow.slotInv_now_bump hinv hle_b hclkB) hft rfl hcalm hrun_bumped
      have hcurEq : cur = row1 := by
        have hafterEq := hdirect.2
        obtain ⟨_, hrowsB⟩ := laws.rows.2.1 s0.rows slot row back hmut row1
        obtain ⟨_, _, _, hreadC⟩ := currentSlot
        rw [hafterEq] at hreadC
        change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row1)) slot = ok (some cur) at hreadC
        rw [hrowsB slot, ite_eq_left rfl] at hreadC
        exact (Option.some.inj (ok_inj hreadC)).symm
      subst cur
      have hstSr : row1.state = .SynReceived := hstEq.trans hsr
      have hclosedF : closed = false := by
        cases closed with
        | false => rfl
        | true => have := closedIff.mp rfl; rw [hstSr] at this; cases this
      subst hclosedF
      have hnowB : (if row.now.val < s0.clock.val then s0.clock else row.now) = s0.clock := by
        split
        · rfl
        · rename_i hn; exact UScalar.eq_of_val_eq (by omega)
      have hspec := TcpLayerTopTimersTickRto.output_tick_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row s0.clock hpre.iss hpre.una hpre.diff hpre.mss hpre.cfg hpre.valid hpre.bounded
        hpre.rto_lo hpre.rto_hi hpre.idle_exact
      dsimp only at hspec; rw [hnowB] at hspec
      obtain ⟨row', htick', _, _, hwakeS⟩ := hspec
      have hr1eq : row1 = row' := ok_inj (hrun0.symm.trans htick')
      subst hr1eq
      obtain ⟨clI, rowI, hidl, _, hcf⟩ := hwakeS.2
        ⟨TcpEffect.tickWakeDue_iff.mpr (Or.inl ⟨hwake.1, hwake.2⟩), hnotTw, noOrphan⟩
      obtain ⟨rI', hI'⟩ := TcpLayerTopTimersTickCalmIdle.idle_due_kept_of
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        ({ ({ row with now := s0.clock } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn)
        s0.clock hpre.iss hpre.idle_exact hnoIdle
      have hpairI : (clI, rowI) = (false, rI') := ok_inj (hidl.symm.trans hI')
      have hclI : clI = false := (Prod.mk.inj hpairI).1
      have hrI : rowI = rI' := (Prod.mk.inj hpairI).2
      subst hclI; subst hrI
      obtain ⟨hk, _⟩ := TcpLayerTopTimersTickCalmIdle.idle_due_kept
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        ({ ({ row with now := s0.clock } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn)
        rowI s0.clock hpre.iss hpre.idle_exact hI'
      have keptIdleFields := TcpLayerTopTimersTickCalmIdle.idleKept_fields hk
      obtain ⟨row2, hstep, a', at', pt', wt', hack_s, hpers_s, _, hrow1_tail⟩ := hcf rfl
      have hnoRtoI : ¬ (rowI.timers.retransmit.val ≤ s0.clock.val ∧
          rowI.timers.retransmit.val < seq.FAR.val) := by rw [keptIdleFields.timers_retransmit]; exact hret
      have hrow2Eq : row2 = rowI := by
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnoRtoI)] at hstep; exact hstep
      subst row2
      have hrec' : RecordsInv laws after cs :=
        recordsInv_of_tickFrame hRec frame hslot currentSlot (fun _ _ => rfl)
          (fun old => by
            rw [recordId_of_generation hgenEq]
            exact lastRecords_synRecv_calm_tick old hsr hle_now hk hack_s hrow1_tail
              (by split at hpers_s <;> simp [hpers_s]))
      have hnowEq : row1.now = s0.clock := by
        rw [hrow1_tail]; change rowI.now = s0.clock; exact idleKept_now hk
      have hsent1 : row1.send.iss.val < row1.send.max.val := by
        have hsendEq : row1.send = row.send := by rw [hrow1_tail]; exact keptIdleFields.send
        rw [hsendEq]; exact hsent
      have hrtoGt : row1.timers.retransmit = seq.FAR ∨ s0.clock.val < row1.timers.retransmit.val := by
        have hrtEq : row1.timers.retransmit = row.timers.retransmit := by rw [hrow1_tail]; exact keptIdleFields.timers_retransmit
        rw [hrtEq]; exact far_or_gt_of_not_due hret
      have hackGt : row1.timers.ack = seq.FAR ∨ s0.clock.val < row1.timers.ack.val := by
        have h1 : row1.timers.ack = at' := by rw [hrow1_tail]
        rw [h1]
        split at hack_s
        · exact Or.inl hack_s.2
        · rename_i hna; rw [hack_s.2]; exact far_or_gt_of_not_due hna
      have htwFar : row1.timers.time_wait = seq.FAR :=
        (nb'.time_wait_only slot row1 currentSlot (by unfold ClosingTimerInactive; rw [hstSr]; simp)).1
      have hpersGt : row1.timers.persist = seq.FAR ∨ s0.clock.val < row1.timers.persist.val := by
        have h1 : row1.timers.persist = pt' := by rw [hrow1_tail]
        have hrIst : rowI.state = .SynReceived := keptIdleFields.state.trans hsr
        rw [h1]
        split at hpers_s
        · exact Or.inl hpers_s
        · rename_i hnp; rw [hpers_s]
          exact far_or_gt_of_not_due (fun hdp => hnp ⟨hdp, Or.inr (Or.inr (Or.inr hrIst))⟩)
      have hut_eq : row1.user_timeout_at = row.user_timeout_at := by
        rw [hrow1_tail]; change rowI.user_timeout_at = row.user_timeout_at
        exact idleKept_user_timeout_at houtstanding
          (fun hon => (hinv.idle_deadlines_exact.2.2.2.1 hon).2) hk
      have hidleGt : row1.timers.idle = seq.FAR ∨ s0.clock.val < row1.timers.idle.val :=
        synRecv_idle_not_due_after nb' currentSlot hstSr hnoIdle hut_eq
      have hnotWake : ¬ (row1.timers.wake.val ≤ s0.clock.val ∧ row1.timers.wake < seq.FAR) :=
        synRecv_stay_not_due_of_timers (nb'.timers_wake_eq slot row1 currentSlot)
          hrtoGt hackGt htwFar hpersGt hidleGt
      have hnotFar : ¬ (s0.clock = seq.FAR ∧ row1.incarnation.tw_at_far = true) := by
        intro hf
        have htf : row1.incarnation.tw_at_far = false :=
          (nb'.time_wait_only slot row1 currentSlot (by unfold ClosingTimerInactive; rw [hstSr]; simp)).2
        rw [htf] at hf; cases hf.2
      have hplus' : TcpTopInvPlus mem laws config key after (l ++ []) h := by
        simpa only [List.append_nil] using
          (⟨kept.kept, kept.clock_inv, kept.host_queue,
            ⟨cs, hR, ⟨rows', hrec'⟩, nb', due'⟩, kept.no_wire_close, kept.no_rtt_cleared, kept.open_first⟩ :
            TcpTopInvPlus mem laws config key after l h)
      exact ⟨false, after, row1, [], cs, htick, frame, currentSlot, hplus',
        by simpa only [List.append_nil] using hR,
        ⟨by simpa only [List.append_nil] using rows', hrec'⟩,
        by simpa only [List.append_nil] using nb',
        by simpa only [List.append_nil] using due',
        fun _ h0 => absurd h0 List.not_mem_nil,
        fun hr => by simpa only [List.append_nil] using hr,
        .synRecv row1 hstSr hnowEq hsent1 hendsEq hnotWake hnotFar,
        fun r2 => absurd r2.2.1 hret⟩

end TcpLayerTopHandshakeSynRecvDuePlus
