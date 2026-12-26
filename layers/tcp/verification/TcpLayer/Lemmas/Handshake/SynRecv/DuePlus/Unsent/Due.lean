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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.CalmTick
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.EcnRelease
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.Observers.SynRecvEstablishedFalse
import TcpLayer.Lemmas.Handshake.SynRecv.DuePlus.Unsent.Steps
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.RowsInvPlus.Steps
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Calm
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Close.Log
import TcpLayer.Lemmas.Timers.Tick.Early
import TcpLayer.Lemmas.Timers.Tick.Ecn.Rel
import TcpLayer.Lemmas.Timers.Tick.Ecn.Shape.TickEcnShape
import TcpLayer.Lemmas.Timers.Tick.HeldFuture.TickRowOutHeldFutureWithLast
import TcpLayer.Lemmas.Timers.Tick.Host.TickLoopDone
import TcpLayer.Lemmas.Timers.Tick.Now
import TcpLayer.Lemmas.Timers.Tick.RecordInputs
import TcpLayer.Lemmas.Timers.Tick.Rel.Calm
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Return.Run
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Rto
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.RetransmitsOfPlan
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Lemmas.PathRetry.EcnRelease
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopHandshakeSynRecvDuePlus: the unsent SYN-RECEIVED due-tick dispatcher -/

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
open TcpLayerTopFrame
open TcpLayerTopTimersTickCloseLog (closeEv)
open TcpLayerTopTimersTickRtoCond
open TcpLayerTopTimersTickRtoRmiLog
open TcpLayerTopTimersTickRtoRmiQuiet
open TcpLayerTopTimersTickRtoShape
open TcpLayerTopTimersTickRtoOk
open TcpLayerTopTimersTickEcnShape (TickEcnRelease)
open TcpLayerArrive (ok_inj)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvDuePlus

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- An unsent SYN-RECEIVED tick carries the selected records through
pacing release or a calm tick. The deferred retry provider handles a due
retransmission, including expiry of a held handoff. -/
theorem synRecv_unsent_due_tick_plus
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s0 after : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    {slot : Usize} {row : conn.Conn Bf Rn} {eff : U64} {closed : Bool}
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s0 l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRowsPlus : RowsInvPlus mem laws config key cookieKey deviceMtu s0 cs l)
    (hNB : NotBeforeInv deviceMtu mem laws s0 cs l)
    (hDue : DueInv deviceMtu mem laws s0 cs l)
    (hclk : s0.clock = eff)
    (hslot : SlotSome mem s0 slot row)
    (hsr : row.state = .SynReceived)
    (hmaxIss : row.send.max = row.send.iss)
    (hwake : row.timers.wake.val ≤ eff.val ∧ row.timers.wake < seq.FAR)
    (htick : Tcp.tick_row_for_take mem s0 slot eff = ok (closed, after))
    (hdefDue :
      ((row.ecn.timer_hold = false ∧
          row.timers.retransmit.val ≤ eff.val ∧ row.timers.retransmit.val < seq.FAR.val) ∨
        (row.ecn.timer_hold = true ∧ row.retrans.first_handoff = .Deferred ∧
          DeferredDeadlineDue row eff ∧
          row.timers.retransmit.val ≤ eff.val ∧ row.timers.retransmit.val < seq.FAR.val)) →
      ¬ (row.user_timeout_at.val ≤ eff.val ∧ row.user_timeout_at.val < seq.FAR.val) →
      TickRowOut mem laws config key cookieKey deviceMtu s0 l h slot row eff closed after ∧
        ∃ events cs',
          TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l ++ events) h ∧
          HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
            (toHostLog (l ++ events)) cs' (tcpCookieTags cookieKey) ∧
          RowsInvPlus mem laws config key cookieKey deviceMtu after cs' (l ++ events) ∧
          NotBeforeInv deviceMtu mem laws after cs' (l ++ events) ∧
          DueInv deviceMtu mem laws after cs' (l ++ events) ∧
          (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At eff.val events ∧
          OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l events eff.val eff.val) :
    TickRowOut mem laws config key cookieKey deviceMtu s0 l h slot row eff closed after ∧
      ∃ events cs',
        TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l ++ events) h ∧
        HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
          (toHostLog (l ++ events)) cs' (tcpCookieTags cookieKey) ∧
        RowsInvPlus mem laws config key cookieKey deviceMtu after cs' (l ++ events) ∧
        NotBeforeInv deviceMtu mem laws after cs' (l ++ events) ∧
        DueInv deviceMtu mem laws after cs' (l ++ events) ∧
        (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At eff.val events ∧
        OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l events eff.val eff.val ∧
        (¬ (row.timers.retransmit.val ≤ eff.val ∧ row.timers.retransmit.val < seq.FAR.val) →
          closed = false ∧ events = [] ∧ after.clock = eff ∧
          ∃ current, SlotSome mem after slot current ∧
            current.state = .SynReceived ∧ current.now = eff ∧
            current.send = row.send ∧ current.ends = row.ends ∧
            ¬ (current.timers.wake.val ≤ eff.val ∧ current.timers.wake < seq.FAR) ∧
            current.incarnation.tw_at_far = false) ∧
        (TickHeldDeferred row eff ∧ ¬ DeferredDeadlineDue row eff →
          events = [TcpLayerTopTimersTickCloseLog.closeEv (slotRecordId slot row)
            (endsToPair row.ends) (.ecnHoldReleased eff.val)]) := by
  subst hclk
  have hRows := hRowsPlus.1
  have hRec := hRowsPlus.2
  have hdue : TcpLayerTopTimersTickEarly.TickDue row s0.clock := Or.inl ⟨hwake.1, hwake.2⟩
  have hinv := TcpLayerTopTimersTickSlot.slotInv_of_invs hRel.clock_inv hRel.host_queue hRows hNB hDue hslot
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  have hunaEq : row.send.una = row.send.iss := (hinv.syn_una_iss_sync hft).1 (Or.inr hsr)
  have hunaMax : row.send.una = row.send.max := hunaEq.trans hmaxIss.symm
  have hnotOut : ¬ row.send.una.val < row.send.max.val := by rw [hunaMax]; exact Nat.lt_irrefl _
  have hnotTw : ¬ TcpLayerTopTimersTickReturnRun.TwDue row s0.clock := by
    intro htw; have := htw.1; rw [hsr] at this; cases this
  have noOrphan : TcpEffect.isFinWait2Due row s0.clock ≠ true :=
    TcpEffect.not_fin_wait_2_due_of_state (fun waiting => conn.State.noConfusion (hsr.symm.trans waiting))
  obtain ⟨row1, back, closed0, after0, hrun0, hmut, htick0, hdirect⟩ :=
    TcpLayerTopTimersTickRelCalm.tick_row_for_take_due_exists s0 s0.clock hinv hslot hdue
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (htick.symm.trans htick0))
  have hrun_bumped : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := if s0.clock > row.now then s0.clock else row.now } s0.clock = ok row1 :=
    (TcpLayerTopTimersTickHost.output_tick_bumped _ _ _ _ row s0.clock).trans hrun0
  have hle_now : row.now.val ≤ s0.clock.val := hinv.row_now_le
  have hpre : TcpLayerTopTimersTickReturnRun.RunPre row := TcpLayerTopTimersTickReturnRun.runPre_of_slotInv hinv hft
  have hnoUtFar : ¬ TcpLayerTopTimersTickRow.idleUtAtFar row s0.clock :=
    fun hf => hnotOut hf.2.2.2.2.2.2.1
  obtain ⟨_, _, matched, _⟩ := TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc hRows hslot hft
  have idleFar := (synRecv_unsent_idle_far hNB hslot matched hsr hunaMax).1
  have hut : ¬ (row.user_timeout_at.val ≤ s0.clock.val ∧
      row.user_timeout_at.val < seq.FAR.val) := by
    rw [idleFar]
    exact fun due => (Nat.lt_irrefl _) due.2
  have hnoIdle : TcpLayerTopTimersTickCalmIdle.IdleNoClose row s0.clock :=
    ⟨hut, hnoUtFar, TcpLayerTopTimersTickRow.not_keepAliveAbortDue_of_slot_not_eligible hNB hslot
      (by simp [TcpEffect.KeepAliveEligible, show row.incarnation.state = .SynReceived from hsr])⟩
  by_cases hret : row.timers.retransmit.val ≤ s0.clock.val ∧
      row.timers.retransmit.val < seq.FAR.val
  · cases hhold : row.ecn.timer_hold with
    | false =>
      obtain ⟨out, events, records, hp, hr, hs, hn, hd, ha, ho⟩ :=
        hdefDue (Or.inl ⟨hhold, hret⟩) hut
      exact ⟨out, events, records, hp, hr, hs, hn, hd, ha, ho, fun no => (no hret).elim,
        fun branch => by
          have held := branch.1.1.timer_held
          rw [hhold] at held
          cases held⟩
    | true =>
      have hecnBr : TickEcnRelease row s0.clock :=
        { time_wait_not_due := hnotTw, wake_due := ⟨hwake.1, hwake.2⟩, user_timeout_not_due := hut,
          keep_alive_abort_not_due := hnoIdle.2.2, retransmit_due := hret, no_outstanding := hnotOut, timer_held := hhold, orphan_not_due := noOrphan }
      cases hhf : row.retrans.first_handoff with
      | None =>
        -- 2. `TickEcnRelease` with `first_handoff = .None` (100% closed via `RowsInvPlus`).
        have hnoRto :=
          TcpLayerTopTimersTickRecordInputs.ecnRelease_no_rto_of_rowsInvPlus
            hRowsPlus hslot hecnBr hhf
        obtain ⟨out, events, kept, atNow, _, onTime', frame, cs', reads', rows', nb', due',
          off, gen, slot1, pre, inc, lastOld, cases⟩ :=
          TcpLayerTopTimersTickEcnRel.tick_row_out_ecn_release_with_last
            hRel hR hRows hNB hDue rfl hslot hmut hecnBr hhf hnoRto
            (TcpLayerTopTimersTickRecordInputs.ecnRelease_reads_of_rowsInvPlus hRowsPlus hslot hecnBr hhf).1
            (TcpLayerTopTimersTickRecordInputs.ecnRelease_reads_of_rowsInvPlus hRowsPlus hslot hecnBr hhf).2
            hrun_bumped htick
        have hlastInc : (cs (slotRecordId slot row)).getLast? = some inc := by
          rw [lastOld]; simp
        obtain ⟨_, _, _, hmInc⟩ :=
          TcpLayerTopTimersTickRecordInputs.rowMatchesInc_of_last hRows hslot hft hlastInc
        obtain ⟨hnewRec, nextState⟩ := rowRecords_synRecv_ecn_release hinv hmInc
          ((hRec.records slot row hslot).last inc hlastInc) hsr hmaxIss hecnBr hhf hrun0
        have hrec' : RecordsInv deviceMtu laws after cs' := by
          refine recordsInv_of_tickFrame hRec frame hslot slot1 off ?_
            (ends := fun _ => .of_four (by rw [nextState]; trivial))
          intro old
          rw [recordId_of_generation gen]
          rw [lastOld] at old
          rcases cases with ⟨htw, _⟩ | ⟨_, lastNew⟩
          · exact absurd htw (by rw [hsr]; exact conn.State.noConfusion)
          · rw [lastNew]
            exact old.of_snoc (fun _ => hnewRec)
              (.of_state (fun waiting => conn.State.noConfusion (nextState.symm.trans waiting)))
              (TcpLayerPathRetry.retry_ecn_release hinv hecnBr hhf hrun0)
              (expiry := fun _ => Bool.noConfusion
                (((hRowsPlus.reads hslot hlastInc).syn_recv_unheld hsr).symm.trans hhold))
        have hplus' : TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l ++ events) h :=
          ⟨kept.kept, kept.clock_inv, kept.host_queue,
            ⟨cs', reads', ⟨rows', hrec'⟩, nb', due'⟩, kept.only_logged, kept.opened⟩
        exact ⟨out, events, cs', hplus', reads', ⟨rows', hrec'⟩, nb', due', atNow, onTime', fun no => (no hret).elim,
          fun branch => by
            have pending := branch.1.2
            rw [hhf] at pending
            cases pending⟩
      | Deferred =>
        by_cases hdd : DeferredDeadlineDue row s0.clock
        · obtain ⟨out, events, records, hp, hr, hs, hn, hd, ha, ho⟩ :=
            hdefDue (Or.inr ⟨hhold, hhf, hdd, hret⟩) hut
          exact ⟨out, events, records, hp, hr, hs, hn, hd, ha, ho, fun no => (no hret).elim,
            fun branch => (branch.2 hdd).elim⟩
        · -- 3. `heldFuture` (`TickHeldDeferred ∧ ¬ DeferredDeadlineDue`).
          have hheld : TickHeldDeferred row s0.clock := ⟨hecnBr, hhf⟩
          have notTimeWait : row.state ≠ .TimeWait := by rw [hsr]; intro eq; cases eq
          let events := [TcpLayerTopTimersTickCloseLog.closeEv (slotRecordId slot row)
            (endsToPair row.ends) (.ecnHoldReleased s0.clock.val)]
          obtain ⟨out, _, kept, atNow, _, timed, ⟨cs', reads', rows', nb', due', _, recStep⟩, -, -, -⟩ :=
            TcpLayerTopTimersTickHeldFuture.tick_row_out_held_future_with_last
              hRel hR hRows hNB hDue rfl hslot hmut hheld hdd notTimeWait hrun_bumped htick
          have records : RowsInvPlus mem laws config key cookieKey deviceMtu after cs' (l ++ events) :=
            ⟨rows', recStep hRec⟩
          have plus : TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l ++ events) h :=
            ⟨kept.kept, kept.clock_inv, kept.host_queue, ⟨cs', reads', records, nb', due'⟩,
              kept.only_logged, kept.opened⟩
          exact ⟨out, events, cs', plus, reads', records, nb', due', atNow, timed,
            (fun no => (no hret).elim), fun _ => rfl⟩
  · -- 4. Calm tick (`events = []`).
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
    have hrec' : RecordsInv deviceMtu laws after cs :=
      recordsInv_of_tickFrame hRec frame hslot currentSlot (fun _ _ => rfl)
        (fun old => by
          rw [recordId_of_generation hgenEq]
          exact lastRecords_synRecv_calm_tick old hsr hle_now hk hack_s hrow1_tail
            (by split at hpers_s <;> simp [hpers_s]))
        (ends := fun _ => .of_four (by rw [hstEq.trans hsr]; trivial))
    have state' : row1.state = .SynReceived := hstEq.trans hsr
    have closedFalse : closed = false := by
      cases closed with
      | false => rfl
      | true =>
        have impossible := closedIff.mp rfl
        rw [state'] at impossible
        cases impossible
    have now' : row1.now = s0.clock := by
      rw [hrow1_tail]
      change rowI.now = s0.clock
      exact idleKept_now hk
    have send' : row1.send = row.send := by rw [hrow1_tail]; exact keptIdleFields.send
    have noRto : row1.timers.retransmit = seq.FAR ∨ s0.clock.val < row1.timers.retransmit.val := by
      have same : row1.timers.retransmit = row.timers.retransmit := by
        rw [hrow1_tail]
        exact keptIdleFields.timers_retransmit
      rw [same]
      exact far_or_gt_of_not_due hret
    have noAck : row1.timers.ack = seq.FAR ∨ s0.clock.val < row1.timers.ack.val := by
      have tail : row1.timers.ack = at' := by rw [hrow1_tail]
      rw [tail]
      split at hack_s
      · exact Or.inl hack_s.2
      · rename_i no
        rw [hack_s.2]
        exact far_or_gt_of_not_due no
    have noPersist : row1.timers.persist = seq.FAR ∨ s0.clock.val < row1.timers.persist.val := by
      have tail : row1.timers.persist = pt' := by rw [hrow1_tail]
      have idleState : rowI.state = .SynReceived := keptIdleFields.state.trans hsr
      rw [tail]
      split at hpers_s
      · exact Or.inl hpers_s
      · rename_i no
        rw [hpers_s]
        exact far_or_gt_of_not_due (fun due => no ⟨due, Or.inr (Or.inr (Or.inr idleState))⟩)
    have four' : HasFourTuple row1.state := by rw [state']; trivial
    obtain ⟨_, _, matched', _⟩ :=
      TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rows' currentSlot four'
    have userNoFlight : row1.send.una = row1.send.max := by rw [send', hunaMax]
    have idle' := (synRecv_unsent_idle_far nb' currentSlot matched' state' userNoFlight).2
    obtain ⟨tw', far'⟩ :=
      nb'.time_wait_only slot row1 currentSlot (by unfold ClosingTimerInactive; rw [state']; simp)
    have quiet := synRecv_stay_not_due_of_timers (nb'.timers_wake_eq slot row1 currentSlot)
      noRto noAck tw' noPersist (Or.inl idle')
    have hplus' : TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l ++ []) h := by
      simpa only [List.append_nil] using
        (⟨kept.kept, kept.clock_inv, kept.host_queue,
          ⟨cs, hR, ⟨rows', hrec'⟩, nb', due'⟩, kept.only_logged, kept.opened⟩ :
          TcpTopInvPlus mem laws config key cookieKey deviceMtu after l h)
    exact ⟨out, [], cs, hplus',
      by simpa only [List.append_nil] using hR,
      ⟨by simpa only [List.append_nil] using rows', hrec'⟩,
      by simpa only [List.append_nil] using nb',
      by simpa only [List.append_nil] using due',
      fun _ h0 => absurd h0 List.not_mem_nil,
      fun hr => by simpa only [List.append_nil] using hr,
      fun _ => ⟨closedFalse, rfl, frame.clock, row1, currentSlot, state',
        now', send', hendsEq, quiet, far'⟩, fun branch => (hret branch.1.1.retransmit_due).elim⟩

#print axioms synRecv_unsent_due_tick_plus

end TcpLayerTopHandshakeSynRecvDuePlus
