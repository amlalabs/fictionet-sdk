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
import TcpLayer.Inv.TopInv.RowDefs.WindowWaitsHost
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Close.Helpers.OnTimeOfCloseAbortStep
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Frame.Host.Due
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Handshake.Tick.Trace.CongestionNowNoneOfNotEstablished
import TcpLayer.Lemmas.Row.DeferredOrigin.Native
import TcpLayer.Lemmas.Row.Iw.Count
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.Row.Reads.Frame.Frame
import TcpLayer.Lemmas.Row.Reads.Frame.OfStates
import TcpLayer.Lemmas.Row.Reads.Log
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Reads.SynUnseenOfSame
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.FastGate
import TcpLayer.Lemmas.Row.Recovery.FastGate.Frames.OfSameOrNo
import TcpLayer.Lemmas.Row.Recovery.R1
import TcpLayer.Lemmas.Row.Recovery.R1.Rx
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Row.Recovery.RetransOriginSyncSame
import TcpLayer.Lemmas.Row.Recovery.Round
import TcpLayer.Lemmas.Row.Recovery.RtoSyncReceived
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Row.Sack.First
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Begun
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Deferred.Row.DeferredRowWithReads
import TcpLayer.Lemmas.RowsInvPlus.Prepare.LowerDeferred
import TcpLayer.Lemmas.RowsInvPlus.Prepare.SameFields
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Deferred.Steps
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Fin.PlanResendFinSpan
import TcpLayer.Lemmas.Timers.Tick.Close.Row
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Chosen
import TcpLayer.Lemmas.Timers.DeferRow
import TcpLayer.Lemmas.Timers.Emit.Row.HoldSpecWithTimestampWake
import TcpLayer.Lemmas.Timers.Reset.DeferredRowFirstReceipt
import TcpLayer.Lemmas.Timers.Reset.OweWithResetExact
import TcpLayer.Lemmas.Timers.Row.Deferred.ChooseRowsColdLoopRowDeferredFacts
import TcpLayer.Lemmas.Timers.Row.Deferred.PrepareRowDeferredFacts
import TcpLayer.Lemmas.Timers.Row.Emit.PrepareRowOrigin
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Bits
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Row.Flags
import TcpLayer.Lemmas.Timers.Row.TwLive.PrepareRowTwLive
import TcpLayer.Lemmas.Timers.Tick.Reads
import TcpLayer.Lemmas.Timers.Tick.Reads.Lists
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskEval
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Inv.PathRetry.Kept
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopRowsInvPlusPrepare: the unconditional Layer.deferred on Prepared.Row -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowRecovery (RowRecovery KarnUnsampled RtoEst LastSendLe)
open TcpLayerTopRowReads (RowReads SynSentFresh CrossingTaken CrossingAwaited
  OurSynIss PeerSynIrs UnsentWnd UnsentCrossing AwaitedSyns ReopenedSettled FinAckOwed
  AwaitedFresh SynRecvMaxLe)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopTimersChosen (deferRow canArmDeferredFirst firstDeferredEvent)
open TcpLayerStepClock (effNow effNow_val stepped stepped_clock step_clock_eq)
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec add_ok)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowsInvPlusPrepare

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section RowDeferredPlus

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **100% Unconditional** `Layer.deferred` on `Prepared.Row at_` over `TcpTopInvPlus`. -/
theorem deferred_row_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (at_ : Usize) (row : conn.Conn Bf Rn)
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (selected : s.prepared = Prepared.Row at_)
    (hslot : SlotSome mem s at_ row)
    (hlive : row.state ≠ .Closed)
    (preparedClock : (effNow s now).val ≤ row.now.val)
    (hdef_at : s.deferred_mask ≠ 0#u8 → s.deferred_at = effNow s now)
    (hdtw : TcpLayerTopInv.TimersPast (effNow s now) row)
    (hseated : row.isn = .Due → (row.state = .SynSent ∨ row.state = .SynReceived) →
      row.send.max ≠ row.send.iss)
    (planFlags : TcpLayerTopTimersRowEmitResidual.PlanFlagFacts row s.built.plan)
    (planSpan : TcpLayerSegmentFin.PlanTextSpan row s.built.plan) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let steps := deferredRowSteps at_ row s.built.plan (effNow s now)
    ∃ s'', (tcpTakes mem).LayerInst.deferred s now = ok s'' ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu s'' (l ++ steps) h ∧
      r.At (r.clock l now) steps ∧
      OnTime r l steps (r.clock l now) (r.clock l now) := by
  intro r steps
  obtain ⟨cs, hR, ⟨hRows, hRec⟩, hnb, hdue⟩ := H.witness
  obtain ⟨s'', armed, hdef_eq, arm, written, hcnt'', hother'', hs''_clk,
    hRel_mid, hR_mid, hRows_mid, hnb_mid, hdue_mid, hAt_cb, hOn_cb⟩ :=
    deferred_row_with_reads now at_ row H.toRel hR hRows hnb hdue selected hslot hlive preparedClock hdef_at
      hdtw
  let tick := effNow s now
  let nm := slotRecordId at_ row
  let callback : CallsEv Msg := .deferred tick.val nm
  have hEffClk : tick.val = r.clock l now :=
    TcpLayerTopTimersReset.effNow_eq_clock now H.clock_inv
  by_cases canArm : canArmDeferredFirst row s.built.plan = true
  · -- Case 1: `canArmDeferredFirst = true` -> derive `deferredRtoOrigin = none` from `RowRecovery.handoff_sync`!
    have guards := canArm
    simp only [canArmDeferredFirst, Bool.and_eq_true, decide_eq_true_eq] at guards
    have four : HasFourTuple row.state := by
      cases hs : row.state <;> simp [HasFourTuple, hs] at guards ⊢
    have notTw : row.state ≠ .TimeWait := by intro htw; simp [htw] at guards
    have unaMax : row.send.una = row.send.max := by symm; tauto
    have freshHo : row.retrans.first_handoff = .None := by
      cases hh : row.retrans.first_handoff <;> simp [hh] at guards ⊢
    have seqEq : s.built.plan.seq = row.send.una := by tauto
    have hft0 := (hRows.slot_wf at_ row hslot).connected
    obtain ⟨_, issUna, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      inc, lastInc, hm0, _⟩ := hft0 four
    obtain ⟨pre, hcs_nm⟩ := List.getLast?_eq_some_iff.mp lastInc
    -- Our FIN acknowledged (FIN-WAIT-2): the prepared plan carries no text, SYN or FIN at
    -- SND.UNA, so no hand-off was armed.
    have finUnacked : row.state ≠ .FinWait2 := by
      intro hfw2
      obtain ⟨_, hlen0, at', hsent, hlt⟩ :=
        TcpLayerTopDataGeneralGoTakesText.finWait2_una_eq_max hR hRows hslot hcs_nm hm0 hfw2
      have hne := TcpLayerTopDataGeneralGoTakesText.takesText_una_ne_iss hRows hslot
        (Or.inr (Or.inr hfw2)) (by rw [hfw2]; intro h; cases h)
      have unaNext : row.send.una.val ≤ row.send.next.val := (hft0 four).una_le_next
      have noArm := TcpLayerTopTimersRowEmitResidual.finAcked_cannot_arm planFlags planSpan
        hsent hlt hlen0 unaNext hne
      rw [noArm] at canArm
      cases canArm
    have hRec0 := (hRec.records at_ row hslot).last inc lastInc
    have fresh : deferredRtoOrigin inc.agreed (entries inc.log) = none :=
      (hRec0.1.handoff_sync four unaMax).2 freshHo
    obtain ⟨_, _, _, _, _, hKept_after, hR_after, pending, _, _, _⟩ :=
      TcpLayerTopTimersReset.deferred_row_first_receipt now H.toRel hR
        ⟨hslot, hlive, lastInc, hm0⟩ hcs_nm selected four issUna preparedClock hdef_at hdtw canArm fresh
    let y := UInt32.ofNat s.built.plan.seq.val
    let syn := decide (row.send.una = row.send.iss)
    let entry : Entry Msg := .lowerDeferred tick.val y syn
    let event := firstDeferredEvent at_ row s.built.plan tick
    let mid := l ++ [callback]
    let inc2 := TcpLayerTopFrame.Inc.appendOwn inc [.entry entry]
    let cs' := TcpLayerTopTimersTickReads.csAppend cs nm pre inc [.entry entry]
    have hinc2_ext : TcpLayerTopTimersTickReads.extendMany inc [.entry entry] = inc2 := rfl
    have sameEvent : event = .host (.conn nm ⟨some inc.pair, none, .entry entry⟩) := by
      unfold event firstDeferredEvent
      rw [← hm0.pair_eq four]
    obtain ⟨_, _, hSince, hCnt0, hAdv0, hFh_armed⟩ :=
      TcpLayerTopTimersChosen.arm_deferred_first_count_readback
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row armed s.built.plan tick canArm arm
    obtain ⟨armedF, armF, armCases⟩ :=
      TcpLayerTopTimersChosen.arm_deferred_first_fields
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row s.built.plan tick
    have eqArm : armedF = armed := ok_inj (armF.symm.trans arm)
    rw [eqArm] at armCases
    have harm_unch : armed = row ∨
        ∃ (tm : U64 × U64 × U64) (ka : U64 × U64) (rt : conn.RetransLimits), armed = { row with
          incarnation := { row.incarnation with
            retrans := rt,
            timers := { row.incarnation.timers with
              persist := TcpEffect.armDeferredPersist row tick, retransmit := tm.1, idle := tm.2.1, wake := tm.2.2 },
            keep_alive_at := ka.1,
            user_timeout_at := ka.2 } } ∧
          rt.probe_seen = row.retrans.probe_seen ∧ rt.probe_at = row.retrans.probe_at := by
      rcases armCases with hsame | ⟨_, _, dl, wk, hshape, _, _⟩
      · exact Or.inl hsame
      · rw [hshape]
        unfold TcpEffect.rearmed
        exact Or.inr ⟨⟨dl, _, _⟩, ⟨_, _⟩, _, rfl, rfl, rfl⟩
    let marked := deferRow armed
    have m_lim0 : (marked.cold_mask.val &&& conn.COLD_LIMITED.val) =
        (armed.cold_mask.val &&& conn.COLD_LIMITED.val) :=
      TcpLayerTopTimersChosen.deferRow_lim armed
    have m_lim : (marked.cold_mask.val &&& conn.COLD_LIMITED.val) =
        (row.cold_mask.val &&& conn.COLD_LIMITED.val) := by
      rcases harm_unch with rfl | ⟨_, _, _, ha, _⟩
      · exact m_lim0
      · rw [m_lim0, ha]
    have hmarked_state : marked.state = row.state := by
      rcases harm_unch with rfl | ⟨_, _, _, ha, _⟩ <;> [rfl; (dsimp only [marked, deferRow]; rw [ha])]
    have hmarked_send : marked.send = row.send := by
      rcases harm_unch with rfl | ⟨_, _, _, ha, _⟩ <;> [rfl; (dsimp only [marked, deferRow]; rw [ha])]
    have hmarked_pa : marked.retrans.probe_at = row.retrans.probe_at := by
      rcases harm_unch with rfl | ⟨_, _, _, ha, _, hpa⟩
      · rfl
      · dsimp only [marked, deferRow]; rw [ha]; exact hpa
    have hmarked_gen : marked.generation = row.generation := by
      rcases harm_unch with rfl | ⟨_, _, _, ha, _⟩ <;> [rfl; (dsimp only [marked, deferRow]; rw [ha])]
    have hmarked_ends : marked.ends = row.ends := by
      rcases harm_unch with rfl | ⟨_, _, _, ha, _⟩ <;> [rfl; (dsimp only [marked, deferRow]; rw [ha])]
    have hmarked_reopen : marked.reopen = row.reopen := by
      rcases harm_unch with rfl | ⟨_, _, _, ha, _⟩ <;> [rfl; (dsimp only [marked, deferRow]; rw [ha])]
    have hmarked_four : HasFourTuple marked.state := hmarked_state ▸ four
    have hnm_marked : slotRecordId at_ marked = nm := by unfold nm slotRecordId; rw [hmarked_gen]
    have hft_mid := (hRows_mid.slot_wf at_ marked written).connected
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      inc_m, last_m, hm_mid, _⟩ := hft_mid hmarked_four
    rw [hnm_marked, lastInc] at last_m
    obtain rfl := Option.some.inj last_m
    rw [hnm_marked] at hm_mid
    have hm_after : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (mid ++ [event]) nm marked inc2 := by
      rw [sameEvent]
      exact rmi_snoc_lowerDeferred tick.val y syn hm_mid hmarked_four
        (hmarked_send ▸ issUna) (hmarked_send ▸ unaMax) pending
    have ⟨_, _, _, hat_marked⟩ := written
    have hStep : TcpLayerTopFrameHost.SlotStep deviceMtu mem laws s'' s'' cs cs' mid [event] tick.val
        at_ marked marked pre inc inc2 :=
      { slot := written
        at_row := hat_marked
        count := rfl
        other := fun _ _ => rfl
        generation_eq := rfl
        cs_nm := by rw [hnm_marked]; exact hcs_nm
        cs'_nm := by
          rw [hnm_marked]
          change TcpLayerTopTimersTickReads.csAppend cs nm pre inc [.entry entry] nm = pre ++ [inc2]
          simp [TcpLayerTopTimersTickReads.csAppend, hinc2_ext]
        cs'_other := fun n hn => by
          rw [hnm_marked] at hn
          dsimp only [cs']
          unfold TcpLayerTopTimersTickReads.csAppend
          exact ite_eq_right hn
        start_eq := rfl
        pair_eq := rfl
        carried_eq := rfl
        agreed_eq := rfl
        match0 := by rwa [hnm_marked]
        quiet := by
          intro h0 hh0
          rw [sameEvent] at hh0
          simp only [toHostLog, List.mem_singleton] at hh0
          subst hh0
          rw [hnm_marked]
          exact ⟨_, rfl, rfl, rfl⟩
        clk_le := Nat.le_refl _
        reports_owed := id }
    have hAfterLog_eq : mid ++ [event] = l ++ [callback, event] := by simp [mid]
    have hR_mid_ev : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog (mid ++ [event])) cs' (tcpCookieTags cookieKey) := by rwa [hAfterLog_eq]
    have hKept_mid_ev : Kept (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading (mid ++ [event]) h := by
      rwa [hAfterLog_eq]
    have hnd_after : NonDecreasing (mid ++ [event]) :=
      TcpLayerTopTimersReset.nonDecreasing_append_singleton (t := tick.val) hRel_mid.clock_inv.non_decreasing
        (fun e he ta hta => by
          dsimp only [tick]
          rw [← hs''_clk]
          exact TcpLayerTopTimersReset.calls_time_le_clock hRel_mid.clock_inv e he ta hta)
        (by rw [sameEvent]; rfl)
    have hClk_after : ClockInv mem laws config key cookieKey deviceMtu s'' (mid ++ [event]) :=
      hRel_mid.clock_inv.frame [.log] (by rw [sameEvent]; clock_same) <| by
        clock_rest
        case non_decreasing => exact hnd_after
        case clock_eq =>
          rw [hs''_clk, TcpLayerTopTimersReset.latest_append,
            TcpLayerTopTimersReset.latest_singleton _ _ tick.val (by rw [sameEvent]; rfl),
            ← hRel_mid.clock_inv.clock_eq, hs''_clk]
          dsimp only [tick]
          omega
        case host_time_le =>
          intro e he ta hta
          rw [toHostLog_append, List.mem_append] at he
          rcases he with he1 | he2
          · exact hRel_mid.clock_inv.host_time_le e he1 ta hta
          · rw [sameEvent] at he2
            simp only [toHostLog, List.mem_singleton] at he2
            subst he2; cases hta; rw [hs''_clk]; exact Nat.le_refl _
    have hQ_after : HostQueueInv mem laws s'' (mid ++ [event]) :=
      { owed_match := by
          obtain ⟨ost, host0, r1, r2, r3, r4, r5⟩ := hRel_mid.host_queue.owed_match
          refine ⟨ost, ?_, r1, r2, r3, r4, r5⟩
          unfold owedState at host0 ⊢
          rw [owedFrom_append, host0, sameEvent]; rfl
        deferred_rows_sync := hRel_mid.host_queue.deferred_rows_sync
        deferred_row_logged := fun j r' hs' hst hbit =>
          List.mem_append_left _ (hRel_mid.host_queue.deferred_row_logged j r' hs' hst hbit)
        deferred_timers := fun j r' hs' hst hbit =>
          (hRel_mid.host_queue.deferred_timers j r' hs' hst hbit)
        deferred_owed_imp := hRel_mid.host_queue.deferred_owed_imp
        deferred_mask_bits := hRel_mid.host_queue.deferred_mask_bits
        deferred_at_far := hRel_mid.host_queue.deferred_at_far
        reports_owed_sound := hRel_mid.host_queue.reports_owed_sound
        advice_owed_sound := hRel_mid.host_queue.advice_owed_sound
        pending_reports_match := by
          obtain ⟨prs, hprs0, p1, p2, p3⟩ := hRel_mid.host_queue.pending_reports_match
          refine ⟨prs, ?_, p1, p2, p3⟩
          unfold pendingReports at hprs0 ⊢
          rw [pendingReportsFrom_append, hprs0, sameEvent]; rfl }
    have hproto' : inc2.proto = inc.proto := by
      change proj (entries inc2.log) = proj (entries inc.log)
      rw [TcpLayerTopFrame.appendOwn_entries]
      exact proj_snoc_lowerDeferred _ _ _ _
    have hmarked_id : ({ marked with now := marked.now, owes := marked.owes } : conn.Conn Bf Rn) = marked := rfl
    have hCR : TcpLayerTopFrameHostRows.ChangedRows mem laws config key cookieKey deviceMtu s'' cs' (mid ++ [event])
        at_ marked inc2 := by
      simpa only [hmarked_id] using
        TcpLayerTopFrameHostRows.changedRows_now_owes (n' := marked.now) (ow := marked.owes)
          hStep hRows_mid (hmarked_state ▸ hlive) (Nat.le_refl _)
          (by simpa only [hmarked_id, hnm_marked] using hm_after)
          (by rw [hproto']; exact hRows_mid.all_syns_ws _ hm_mid.in_names inc (List.mem_of_getLast? lastInc))
    have hCP : TcpLayerTopFrameHost.ChangedPairs mem s'' at_ marked :=
      TcpLayerTopFrameHost.changedPairs_of_same hStep hRows_mid rfl rfl
    have hRows_after : RowsInv mem laws config key cookieKey deviceMtu s'' cs' (mid ++ [event]) :=
      TcpLayerTopFrameHostRows.rowsInv_after (way := by rw [sameEvent]; exact Or.inl rfl)
        hStep hR_mid hRows_mid hR_mid_ev hClk_after hCR hCP
        (hmarked_state ▸ hlive) (fun _ => rfl) (by
          intro n x t present
          rw [sameEvent] at present
          simp only [toHostLog, List.filterMap_cons, List.filterMap_nil, List.mem_singleton] at present
          obtain ⟨_, rfl⟩ := HostEv.conn.inj present
          intro equal
          dsimp [entry] at equal; cases equal)
    have hCNB : TcpLayerTopFrameHostDue.ChangedNotBefore deviceMtu mem laws s'' cs' (mid ++ [event])
        at_ marked inc2 := by
      simpa only [hmarked_id] using
        TcpLayerTopFrameHostDue.changedNotBefore_now (n' := marked.now) (ow := marked.owes)
          hStep hnb_mid (Nat.le_refl _) id (fun _ => by rw [hproto']; rfl)
    have hnb_after : NotBeforeInv deviceMtu mem laws s'' cs' (mid ++ [event]) :=
      TcpLayerTopFrameHostDue.notBefore_after hStep hRows_mid hnb_mid hCNB
    have hCDue : TcpLayerTopFrameHostDue.ChangedDue deviceMtu mem laws s'' cs' (mid ++ [event])
        at_ marked inc2 := by
      simpa only [hmarked_id] using
        TcpLayerTopFrameHostDue.changedDue_now_owes (n' := marked.now) (ow := marked.owes)
          hStep hdue_mid id (by rw [hproto']; rfl) (by rw [hproto']; rfl)
          (fun _ _ h1 h2 h3 => by rw [hproto'] at h1 h2 h3; exact ⟨h1, h2, h3⟩) (Nat.le_refl _)
          (es := [entry]) (by rw [TcpLayerTopFrame.appendOwn_entries]; rfl) (by simp [entry])
          (by
            rw [TcpLayerTopFrame.appendOwn_entries]
            exact (hdue_mid.window_waits at_ marked inc ⟨written, hmarked_state ▸ hlive, by rw [hnm_marked]; exact lastInc,
              by rw [hnm_marked]; exact hm_mid⟩).at_slot (hRows_mid.slot_wf at_ marked written)
              (hRel_mid.clock_inv.row_now_le at_ marked written) (hmarked_state ▸ hlive) hm_mid
              (by simp [entry, entries, WaitQuiet]) (by simp [entry, entries, Entry.time, hs''_clk, tick]))
    have hdue_after : DueInv deviceMtu mem laws s'' cs' (mid ++ [event]) :=
      TcpLayerTopFrameHostDue.due_after hStep hRows_mid hdue_mid hCDue
    have hLogged_after : OnlyLogged (toHostLog (mid ++ [event])) := by
      rw [toHostLog_append]
      exact OnlyLogged.append hRel_mid.only_logged
        (by rw [sameEvent]; exact OnlyLogged.entry rfl)
    have hOpen_after : OpenedLog (toHostLog (mid ++ [event])) := by
      refine hRel_mid.opened.record (going := True) (nm := nm) (xs := [⟨some inc.pair, none, .entry entry⟩])
        (by rw [sameEvent]; rfl) (fun x member => by rw [List.mem_singleton.mp member]; rfl) ⟨rfl, fun _ => trivial⟩
        fun _ => begun_of_matched hR_mid (hRows_mid.listen_start_clean _ hm_mid.in_names) hRel_mid.opened lastInc
          hm_mid.in_names hm_mid hmarked_four
    have heo_none : earliestOutstanding inc.agreed inc.proto = none := by
      have h0 := TcpLayerTopTimersTickRow.earliestOutstanding_of_row hm0 four issUna
        (by rw [unaMax]) (by rw [unaMax]; simp)
      rwa [unaMax, ite_eq_right (Nat.lt_irrefl _)] at h0
    have htr' : entries inc2.log =
        entries inc.log ++ [.lowerDeferred tick.val (UInt32.ofNat row.send.una.val) syn] := by
      show entries (TcpLayerTopFrame.Inc.appendOwn inc [.entry entry]).log = _
      rw [TcpLayerTopFrame.appendOwn_entries]
      dsimp only [entry, y]
      rw [seqEq]
      rfl
    have htr_entry : entries inc2.log = entries inc.log ++ [entry] := by
      rw [TcpLayerTopFrame.appendOwn_entries]; rfl
    have m_ag : marked.agreed = row.agreed := by
      rcases harm_unch with rfl | ⟨_, _, _, ha, _⟩ <;> [rfl; (dsimp only [marked, deferRow]; rw [ha])]
    have m_karn : marked.karn = row.karn := by
      rcases harm_unch with rfl | ⟨_, _, _, ha, _⟩ <;> [rfl; (dsimp only [marked, deferRow]; rw [ha])]
    have m_rtt : marked.rtt = row.rtt := by
      rcases harm_unch with rfl | ⟨_, _, _, ha, _⟩ <;> [rfl; (dsimp only [marked, deferRow]; rw [ha])]
    have m_cong : marked.congestion = row.congestion := by
      rcases harm_unch with rfl | ⟨_, _, _, ha, _⟩ <;> [rfl; (dsimp only [marked, deferRow]; rw [ha])]
    have m_sc : marked.send_cold = row.send_cold := by
      rcases harm_unch with rfl | ⟨_, _, _, ha, _⟩ <;> [rfl; (dsimp only [marked, deferRow]; rw [ha])]
    have m_rc : marked.recv_cold = row.recv_cold := by
      rcases harm_unch with rfl | ⟨_, _, _, ha, _⟩ <;> [rfl; (dsimp only [marked, deferRow]; rw [ha])]
    have m_recv : marked.recv = row.recv := by
      rcases harm_unch with rfl | ⟨_, _, _, ha, _⟩ <;> [rfl; (dsimp only [marked, deferRow]; rw [ha])]
    have m_ecn : marked.ecn = row.ecn := by
      rcases harm_unch with rfl | ⟨_, _, _, ha, _⟩ <;> [rfl; (dsimp only [marked, deferRow]; rw [ha])]
    have m_ka : marked.keep_alive_ms = row.keep_alive_ms := by
      rcases harm_unch with rfl | ⟨_, _, _, ha, _⟩ <;> [rfl; (dsimp only [marked, deferRow]; rw [ha])]
    have m_pu : marked.probes_unanswered = row.probes_unanswered := by
      rcases harm_unch with rfl | ⟨_, _, _, ha, _⟩ <;> [rfl; (dsimp only [marked, deferRow]; rw [ha])]
    have m_chal : marked.challenge = row.challenge := by
      rcases harm_unch with rfl | ⟨_, _, _, ha, _⟩ <;> [rfl; (dsimp only [marked, deferRow]; rw [ha])]
    have m_now : marked.now = row.now := by
      rcases harm_unch with rfl | ⟨_, _, _, ha, _⟩ <;> [rfl; (dsimp only [marked, deferRow]; rw [ha])]
    have m_pa : marked.probe_answered = row.probe_answered := by
      rcases harm_unch with rfl | ⟨_, _, _, ha, _⟩ <;> [rfl; (dsimp only [marked, deferRow]; rw [ha])]
    have m_tack : marked.timers.ack = row.timers.ack := by
      rcases harm_unch with rfl | ⟨_, _, _, ha, _⟩ <;> [rfl; (dsimp only [marked, deferRow]; rw [ha])]
    have m_per : marked.timers.persist = row.timers.persist ∨ marked.timers.persist = seq.FAR := by
      rw [show marked.timers.persist = armed.timers.persist from
        congrArg (·.persist) (TcpEffect.waitTimers_deferred hFh_armed)]
      rcases harm_unch with rfl | ⟨_, _, _, ha, _⟩
      · exact .inl rfl
      · rw [ha]
        exact TcpLayerTopTimersChosen.armDeferredPersist_or row tick
    have m_ps : marked.retrans.probe_seen = row.retrans.probe_seen := by
      rcases harm_unch with rfl | ⟨_, _, _, ha, hps, -⟩
      · rfl
      · dsimp only [marked, deferRow]; rw [ha]; exact hps
    have m_fh : marked.retrans.first_handoff = .Deferred := hFh_armed
    have m_isn : marked.isn = row.isn := by
      rcases harm_unch with rfl | ⟨_, _, _, ha, _⟩ <;> [rfl; (dsimp only [marked, deferRow]; rw [ha])]
    have m_res : marked.incarnation.resend = row.incarnation.resend := by
      rcases harm_unch with rfl | ⟨_, _, _, ha, _⟩ <;> [rfl; (dsimp only [marked, deferRow]; rw [ha])]
    have m_ls : marked.incarnation.last_send = row.incarnation.last_send := by
      rcases harm_unch with rfl | ⟨_, _, _, ha, _⟩ <;> [rfl; (dsimp only [marked, deferRow]; rw [ha])]
    have m_sack : marked.sacked = row.sacked := by
      rcases harm_unch with rfl | ⟨_, _, _, ha, _⟩ <;> [rfl; (dsimp only [marked, deferRow]; rw [ha])]
    have m_open : marked.opened = row.opened := by
      rcases harm_unch with rfl | ⟨_, _, _, ha, _⟩ <;> [rfl; (dsimp only [marked, deferRow]; rw [ha])]
    have m_ack_owed : marked.ack_owed = row.ack_owed := by
      rcases harm_unch with rfl | ⟨_, _, _, ha, _⟩ <;> [rfl; (dsimp only [marked, deferRow]; rw [ha])]
    have m_la : marked.last_ack_sent = row.last_ack_sent := by
      rcases harm_unch with rfl | ⟨_, _, _, ha, _⟩ <;> [rfl; (dsimp only [marked, deferRow]; rw [ha])]
    have m_buf : marked.send_buffer = row.send_buffer := by
      rcases harm_unch with rfl | ⟨_, _, _, ha, _⟩ <;> [rfl; (dsimp only [marked, deferRow]; rw [ha])]
    have m_ot : marked.offer_timestamps = row.offer_timestamps := by
      rcases harm_unch with rfl | ⟨_, _, _, ha, _⟩ <;> [rfl; (dsimp only [marked, deferRow]; rw [ha])]
    have m_early : marked.early = row.early := by
      rcases harm_unch with rfl | ⟨_, _, _, ha, _⟩ <;> [rfl; (dsimp only [marked, deferRow]; rw [ha])]
    have m_psince_ss : marked.state = .SynSent → marked.retrans.probe_since = row.retrans.probe_since := by
      intro hss
      have huna_iss : row.send.una = row.send.iss :=
        (hRows.syn_una_iss_sync at_ row hslot four).1 (Or.inl (hmarked_state ▸ hss))
      rcases armCases with hsame | ⟨_, _, _, _, hshape, _, _⟩
      · dsimp only [marked, deferRow]; rw [hsame]
      · dsimp only [marked, deferRow]
        rw [hshape]
        change (if row.incarnation.send.una != row.incarnation.send.iss then _ else _) = row.retrans.probe_since
        have hne_f : (row.incarnation.send.una != row.incarnation.send.iss) = false := by
          change (row.send.una != row.send.iss) = false
          simp [huna_iss]
        rw [hne_f, ite_eq_right (by decide)]
    let armRto := if row.ecn.timer_hold then seq.FAR.val else row.rtt.rto.val
    have armDeadline (deadline : U64) (disarmed : row.timers.retransmit = seq.FAR)
        (native : deadline.val = if row.ecn.timer_hold then row.timers.retransmit.val
          else min (tick.val + row.rtt.rto.val) seq.FAR.val) :
        deadline.val = min (tick.val + armRto) seq.FAR.val := by
      unfold armRto
      rw [native]
      split
      · rw [disarmed, Nat.min_eq_right (Nat.le_add_left _ _)]
      · rfl
    have hRecov_after : RowRecovery marked inc2 := by
      have m_iw : (marked.cold_mask.val &&& conn.COLD_IW.val) =
          (row.cold_mask.val &&& conn.COLD_IW.val) := by
        rcases harm_unch with rfl | ⟨_, _, _, ha, _⟩
        · exact TcpLayerTopTimersChosen.deferRow_iw _
        · rw [TcpLayerTopTimersChosen.deferRow_iw, ha]
      refine TcpLayerTopRowRecovery.RowRecovery.lowerDeferred
        (iwRow := fun h => TcpLayerTopRowIwCount.IwCount.of_same h (fun hf => hmarked_state ▸ hf)
          (by rw [hmarked_send]) (by rw [hmarked_send]) (by rw [hmarked_send]) (by rw [hmarked_send])
          (by rw [m_buf]) m_iw (by rw [m_sc]) (by rw [m_cong]) (by rw [m_cong]) (by rw [m_cong])
          (TcpLayerTopRowIwCount.IwLogKept.rfl _) (fun t => by rw [hmarked_state] at t; exact t))
        (ltRow := fun h => TcpLayerTopRowIwCount.LtCredit.of_same h (fun hf => hmarked_state ▸ hf)
          (by rw [m_sc]) (TcpLayerTopRowIwCount.LtLogKept.rfl _)
          (fun t => by rw [hmarked_state] at t; exact t))
        hRec0.1
        (fun hf => hmarked_state ▸ hf) heo_none
        (congrArg (·.iss) hmarked_send)
        (congrArg (·.una) hmarked_send)
        (congrArg (·.max) hmarked_send)
        unaMax
        (congrArg (·.recover) m_cong)
        (congrArg (·.limited_sent) m_sc)
        (by change armed.incarnation.retrans.retry_since.val = tick.val; rw [hSince])
        (by change armed.incarnation.retrans.retransmissions.val = 0; rw [hCnt0]; rfl)
        m_fh
        freshHo rfl htr'
        (fun hss => hmarked_state ▸ hss)
        (congrArg (·.recovery) m_cong)
        (fun hkb => TcpLayerTopRowRecovery.karnUnsampled_snoc hkb
          (fun hf => hmarked_state ▸ hf) (congrArg (·.stamps) m_ag) m_karn
          (congrArg (·.una) hmarked_send) (congrArg (·.max) hmarked_send)
          rfl htr_entry (fun _ _ h => by dsimp only [entry] at h; cases h))
        (fun hrto0 => TcpLayerTopRowRecovery.rtoEst_of_same hrto0
          (fun hf => hmarked_state ▸ hf) m_rtt
          (by
            rw [show inc2.agreed = inc.agreed from rfl, htr_entry,
              TcpLayerTopHandshakeTickTrace.rtoAfter_snoc_neutral tcpEndpointConfig.rto inc.agreed
                (entries inc.log) entry rfl (fun _ _ => nofun) (fun _ => nofun) (fun _ => nofun)]))
        (fun hls0 hf t0 ht0 => by
          have hlt_eq : TcpLayerTopRowRecovery.lastTextSendAt (entries inc2.log) =
              TcpLayerTopRowRecovery.lastTextSendAt (entries inc.log) := by
            unfold TcpLayerTopRowRecovery.lastTextSendAt
            change ((txs inc2.proto).filter _).getLast?.map _ = ((txs inc.proto).filter _).getLast?.map _
            rw [hproto']
          rw [hlt_eq] at ht0
          rw [m_ls]
          exact hls0 (hmarked_state ▸ hf) t0 ht0)
        (fun old => by
          have hinc_mem : inc ∈ cs nm := by rw [hcs_nm]; simp
          obtain ⟨_, _, _, htrace⟩ := (hR.1 nm hm0.in_names).2.2.2.2.2.2.2.2 inc hinc_mem
          rcases armCases with hsame | ⟨_, disarmed, dl, _, hshape, hdl, _⟩
          · exfalso
            have hfh0 : marked.retrans.first_handoff = row.retrans.first_handoff := by
              dsimp only [marked, deferRow]; rw [hsame]
            rw [m_fh, freshHo] at hfh0
            cases hfh0
          · refine TcpLayerTopRowRecovery.DeferredOriginRowInv.lowerDeferred (row := row)
              (rto := armRto) old.syn_prefix_sync
              ⟨hlive, fun hli => by rw [hli] at four; exact four, notTw⟩ finUnacked
              hmarked_state hmarked_send unaMax m_fh
              (by dsimp only [marked, deferRow]; rw [hshape]; rfl)
              (by dsimp only [marked, deferRow]; rw [hshape]; exact armDeadline dl disarmed hdl)
              heo_none fresh rfl htr'
              (TcpLayerTopTimersTickDeferredReceipt.synAcked_false_iff_una_eq_iss hm0 four issUna
                unaMax htrace)
              (fun hsyn => TcpLayerTopTimersTickDeferredReceipt.zeroWindowRegime_iff_window_zero
                hm0 four notTw issUna (Nat.le_of_eq (congrArg UScalar.val unaMax)) hsyn)
              old.idle_probe_far)
        (fun _ => by
          intro _ _ hs
          have hsv : marked.retrans.retry_since.val = tick.val := by
            change armed.incarnation.retrans.retry_since.val = tick.val; rw [hSince]
          rcases armCases with hsame | ⟨_, disarmed, dl, _, hshape, hdl, _⟩
          · exfalso
            have hfh0 : marked.retrans.first_handoff = row.retrans.first_handoff := by
              dsimp only [marked, deferRow]; rw [hsame]
            rw [m_fh, freshHo] at hfh0
            cases hfh0
          · have hdv : marked.timers.retransmit.val =
                min (tick.val + armRto) seq.FAR.val := by
              dsimp only [marked, deferRow]; rw [hshape]; exact armDeadline dl disarmed hdl
            apply UScalar.eq_of_val_eq
            have htick : tick.val = seq.FAR.val := by rw [← hsv, hs]
            rw [hdv, htick]
            omega)
        (fun _ => by
          rcases armCases with hsame | ⟨_, disarmed, dl, _, hshape, hdl, _⟩
          · exfalso
            have hfh0 : marked.retrans.first_handoff = row.retrans.first_handoff := by
              dsimp only [marked, deferRow]; rw [hsame]
            rw [m_fh, freshHo] at hfh0
            cases hfh0
          · have set_ : marked.timers.retransmit = dl := by
              dsimp only [marked, deferRow]; rw [hshape]; rfl
            refine .put_off (row := row) (inc := inc) rfl htr' (by
                refine ⟨by rw [hmarked_send], ?_⟩
                unfold earliestRtoPosition
                rw [show earliestOutstanding inc.agreed (proj (entries inc.log)) = none from heo_none, fresh]
                rfl) rfl ?_ (fun held => ?_) (fun free => ?_) (by
                change armed.incarnation.retrans.retry_since.val ≤ tick.val; rw [hSince]) fun _ _ is => by cases is
            · rw [m_rtt, show inc2.agreed = inc.agreed from rfl, htr', TcpLayerRtoWhole.wholeRto_same
                (TcpLayerTopHandshakeTickTrace.rtoAfter_snoc_neutral tcpEndpointConfig.rto inc.agreed
                  (entries inc.log) _ rfl (fun _ _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h))
                (by simp [Entry.isRtt])]
              exact (hm0.rto_sync four).2.2
            · rw [held] at hdl
              rw [set_.trans (UScalar.eq_of_val_eq hdl)]
              exact hRec0.1.hold_start.idle ⟨four, notTw⟩ held unaMax _
            · rw [free] at hdl
              rw [set_, hdl, m_rtt]
              exact Nat.min_le_left _ _)
        (fun old => by
          rcases armCases with hsame | ⟨_, disarmed, dl, _, hshape, hdl, _⟩
          · exfalso
            have hfh0 : marked.retrans.first_handoff = row.retrans.first_handoff := by
              dsimp only [marked, deferRow]; rw [hsame]
            rw [m_fh, freshHo] at hfh0
            cases hfh0
          have set_ : marked.timers.retransmit = dl := by
            dsimp only [marked, deferRow]; rw [hshape]; rfl
          have timed (f : TcpLayerTopRowRecovery.Timed marked) : TcpLayerTopRowRecovery.Timed row :=
            ⟨hmarked_state ▸ f.1, fun t => f.2 (hmarked_state.trans t)⟩
          cases on : row.ecn.timer_hold
          · refine old.release rfl htr' (by simp) timed (by rw [m_ecn]; exact on) fun _ =>
              ⟨_, by rw [htr']; exact List.mem_append_right _ List.mem_cons_self, ?_⟩
            rw [on] at hdl
            rw [set_, hdl, m_rtt]
            exact Nat.min_le_left _ _
          · rw [on] at hdl
            exact old.of_append rfl htr' (·.quiet (by simp)) (by simp [Entry.ecnHoldExpiry?])
              (by simp [List.takeWhile, Entry.isReaction]) timed ⟨by rw [m_ecn], by rw [m_ecn]⟩
              (fun _ => ⟨unaMax, set_.trans (UScalar.eq_of_val_eq hdl)⟩)
              fun free => nomatch free.symm.trans on)
        (congrArg (·.timer_resent) m_sc)
        (fun o => TcpLayerTopRowRecovery.FastGate.snoc_same o (fun hf => hmarked_state ▸ hf)
          (by rw [hmarked_state]) (by rw [hmarked_send]) (by rw [hmarked_send]) (by rw [m_cong])
          (by rw [m_cong]) (by rw [m_cong]) (by rw [m_ag]) m_res (by rw [m_sc]) (by rw [m_sc])
          (by rw [m_sc]) (by rw [m_sc]) rfl htr'
          (TcpLayerTopRowRecovery.lossEpisode_snoc_lowerDeferred _ _ _ _ _)
          (fun _ _ h => by cases h) (fun he => by rw [hproto'] at he; exact he)
          (fun h h0 => h (m_lim.symm.trans h0)))
        (congrArg (·.next) hmarked_send)
        (TcpLayerTopRowRecovery.R1Row.lowerDeferred (inc := inc) (inc' := inc2) rfl
          (by
            rw [show TcpLayerTopRowRecovery.r1Pos marked = UInt32.ofNat row.send.una.val from by
              show UInt32.ofNat marked.send.una.val = _; rw [hmarked_send]]
            exact htr')
          heo_none fresh
          (by change armed.incarnation.retrans.r1_advised = false; exact hAdv0)
          (by change armed.incarnation.retrans.retransmissions.val = 0; rw [hCnt0]; rfl))
        m_res
        (by unfold TcpLayerTopRowRecovery.RoundColdKept; rw [m_sc]; simp)
        (congrArg (·.repair) m_cong)
    have hRd_after : RowReads deviceMtu marked inc2 := by
      refine TcpLayerTopRowReads.RowReads.frame hRec0.2.1
        ([.retransState, .timersRetransmit] ++ TcpLayerTopRowReads.unreadParts)
        (by
          parts_by [hmarked_state, m_ka, m_pu, m_ag, hmarked_send, m_now, m_tack, m_recv, m_rc,
            m_sc, m_open, m_cong, m_pa, hmarked_reopen, m_ack_owed, m_la, m_buf, m_rtt,
            TcpLayerUser.connSynTimestampOffer, m_ot, hmarked_pa, m_early])
        [.firstHandoff, .persist] (by xparts_by [m_chal, m_ps, m_isn, m_sc, m_ecn, m_res])
        (.challenge :: TcpLayerTopRowReads.RObs.protoGroups)
        (fun o ho => by
          rcases List.mem_cons.mp ho with rfl | ho
          · exact TcpLayerTopRowReads.RObs.challenge_of_append (inc := inc) (inc' := inc2) rfl _ htr_entry
          · exact TcpLayerTopRowReads.RObs.kept_of_proto (inc := inc) (inc' := inc2) rfl hproto' o ho)
        TcpLayerTopRowReads.allStates (TcpLayerTopRowReads.mem_allStates _) ?_
      reads_rest
      case tw_no_handoff => exact fun htw => (notTw (hmarked_state ▸ htw)).elim
      case syn_timers_quiet =>
        intro half
        have quiet := hRec0.2.1.syn_timers_quiet (hmarked_state ▸ half)
        exact ⟨m_tack.trans quiet.1, m_per.elim (·.trans quiet.2.1) id, m_pu.trans quiet.2.2⟩
      case syn_sent =>
        intro hss
        have sf0 := hRec0.2.1.syn_sent (hmarked_state ▸ hss)
        exact
          { ack_far := by rw [m_tack]; exact sf0.ack_far
            unacked_zero := by rw [m_recv]; exact sf0.unacked_zero
            urgent_clear := by rw [m_rc]; exact sf0.urgent_clear
            no_kept_fin := by rw [m_recv, m_rc]; exact sf0.no_kept_fin
            no_owed := by rw [show inc2.agreed = inc.agreed from rfl, hproto']; exact sf0.no_owed
            ts_bytes_zero := by rw [m_sc]; exact sf0.ts_bytes_zero
            ts_bytes_at_le := by rw [m_sc, m_now]; exact sf0.ts_bytes_at_le
            prev_loss_zero := by rw [m_sc]; exact sf0.prev_loss_zero
            ece_clear := by rw [m_ecn]; exact sf0.ece_clear
            hold_clear := by rw [m_ecn]; exact sf0.hold_clear
            early_far := by rw [m_rc]; exact sf0.early_far
            bytes_zero := fun t => by rw [hproto']; exact sf0.bytes_zero t
            stamps_off := by rw [m_ag]; exact sf0.stamps_off
            probe_far := (m_psince_ss hss).trans sf0.probe_far
            our_syn := TcpLayerTopRowReads.ourSynIss_of_same sf0.our_syn
              (congrArg (·.iss) hmarked_send) (congrArg (·.max) hmarked_send) (by rw [hproto'])
            ecn_off := by rw [m_ag]; exact sf0.ecn_off
            active := by rw [m_open]; exact sf0.active
            recover_iss := by rw [m_cong, hmarked_send]; exact sf0.recover_iss
            handoff_sent := fun flight => by
              rw [hmarked_send] at flight
              have hUnaIss := (hRows.syn_una_iss_sync at_ row hslot four).1
                (Or.inl (hmarked_state ▸ hss))
              rw [← hUnaIss, unaMax] at flight
              exact (Nat.lt_irrefl _ flight).elim
            not_fast := by rw [m_cong]; exact sf0.not_fast
            unsent_ts_offer := by rw [hmarked_send, m_sc]; exact sf0.unsent_ts_offer
            rewound_timeout := by rw [hmarked_send, m_cong]; exact sf0.rewound_timeout
            limited_credit_zero := by rw [m_sc]; exact sf0.limited_credit_zero }
      case seat_reads =>
        exact TcpLayerTopRowReads.seatReads_of_armed hmarked_state
          (congrArg (·.max) hmarked_send) (congrArg (·.iss) hmarked_send) m_isn hseated
      case rto_armed =>
        exact TcpLayerTopRowReads.rtoArmed_of_una_eq_max
          (by show marked.send.una = marked.send.max; rw [hmarked_send]; exact unaMax)
    have hPath_after : RowPathCong deviceMtu marked inc2 :=
      hRec0.2.2.1.of_same (fun f t => ⟨hmarked_state ▸ f, fun htw => t (hmarked_state.trans htw)⟩)
        (by rw [hmarked_ends]) (by rw [m_sc]) (by rw [m_cong]) (by rw [m_ag]) (fun _ => by rw [hproto'])
        (sm := by rw [m_ag]) (ss := fun h => hmarked_state.symm.trans h)
    have m_send : marked.send = row.send := by
      rcases harm_unch with rfl | ⟨_, _, _, ha, _⟩ <;> [rfl; (dsimp only [marked, deferRow]; rw [ha])]
    have m_rxt : marked.send_cold.rxt = row.send_cold.rxt := by
      rcases harm_unch with rfl | ⟨_, _, _, ha, _⟩ <;> [rfl; (dsimp only [marked, deferRow]; rw [ha])]
    have hcalm : ∀ e ∈ [entry], TcpLayerTopRowSackFirst.Calm e := by
      intro e he
      simp only [List.mem_singleton] at he
      subst he
      dsimp only [entry]
      refine ⟨fun _ _ h => ?_, fun _ _ h => ?_, fun _ h => ?_, fun _ _ h => ?_⟩ <;> cases h
    have hsndU : (sndState inc.agreed (proj (entries inc.log ++ [entry]))).una =
        (sndState inc.agreed (proj (entries inc.log))).una := by
      dsimp only [entry]; rw [proj_snoc_lowerDeferred]
    have hfo : TcpLayerTopRowSack.FirstOwed (runsLaw laws) marked inc2 :=
      hRec0.2.2.2.first_owed.frame (fun hf => hmarked_state ▸ hf)
        (fun hf => by
          change marked.incarnation.resend = .First at hf
          change row.incarnation.resend = .First
          rw [← m_res]; exact hf)
        (by rw [m_cong]) (by rw [m_send])
        (fun hm => by rw [m_send] at hm; exact hm) (fun _ => by rw [m_send]) m_rxt m_sack
        (by rw [m_cong]) rfl htr_entry hcalm hsndU
    have hSack_after : RowSackCong (runsLaw laws) marked inc2 :=
      TcpLayerTopRowSack.RowSackCong.of_append hRec0.2.2.2
        (fun hf => hmarked_state ▸ hf) (by rw [m_sack]) rfl htr_entry
        (fun e he _ => by simp only [List.mem_singleton] at he; subst he; dsimp only [entry]; exact nofun)
        (fun e he _ _ => by simp only [List.mem_singleton] at he; subst he; dsimp only [entry]; exact nofun)
        (congrArg (·.una) m_send) (Nat.le_of_eq (by rw [m_send])) (by rw [m_sack]) hfo
        (Nat.le_of_eq (by
          rcases harm_unch with rfl | ⟨_, _, _, ha, _⟩
          · rfl
          · dsimp only [marked, deferRow]; rw [ha]))
    have ⟨_, _, _, hat_s''⟩ := written
    have hRec_after : RecordsInv deviceMtu laws s'' cs' := by
      refine recordsInv_step hRec hcnt'' hother''
        (fun n hn => by dsimp only [cs']; unfold TcpLayerTopTimersTickReads.csAppend; exact ite_eq_right hn)
        hslot hat_s'' ?_ (fun _ => .of_four hmarked_four)
      intro hold_lr
      rw [hnm_marked]
      have hcs'_nm : cs' nm = pre ++ [inc2] := by
        change TcpLayerTopTimersTickReads.csAppend cs nm pre inc [.entry entry] nm = pre ++ [inc2]
        simp [TcpLayerTopTimersTickReads.csAppend, hinc2_ext]
      rw [hcs_nm] at hold_lr
      rw [hcs'_nm]
      refine hold_lr.of_snoc (fun _ => ⟨hRecov_after, hRd_after, hPath_after, hSack_after⟩)
        (expiry := ?_)
        (by
          have kept : marked.orphaned = row.orphaned ∧
              marked.timers.time_wait = row.timers.time_wait ∧ marked.tw_at_far = row.tw_at_far := by
            rcases harm_unch with rfl | ⟨_, _, _, shape, _⟩
            · exact ⟨rfl, rfl, rfl⟩
            · dsimp only [marked, deferRow]
              rw [shape]
              exact ⟨rfl, rfl, rfl⟩
          exact TcpLayerTopTimersTickCloseRow.orphanDeadlineStep_quiet htr_entry rfl rfl rfl
            hmarked_state kept.1 kept.2.1 kept.2.2)
        (fun retry => retry.of_send_silent
          (by rcases harm_unch with rfl | ⟨_, _, _, ha, _⟩ <;> [rfl; (dsimp only [marked, deferRow]; rw [ha])])
          hmarked_send m_ag hmarked_state rfl htr_entry
          (fun e member => by
            obtain rfl := List.mem_singleton.mp member
            rfl))
      intro expiry
      refine expiry.extend hlive (fun listening => by simp [listening, HasFourTuple] at four)
        htr' rfl (TcpLayerSynExpiry.activeOpen_frame htr' rfl) fun silent past _ => ?_
      have member : inc ∈ cs nm := by rw [hcs_nm]; simp
      obtain ⟨_, _, _, trace⟩ := (hR.1 nm hm0.in_names).2.2.2.2.2.2.2.2 inc member
      have unacked := (TcpLayerTopTimersTickDeferredReceipt.synAcked_false_iff_una_eq_iss
        hm0 four issUna unaMax trace).mp silent.2.2
      have starts : earliestRtoPosition inc.agreed (entries inc.log) = none := by
        unfold earliestRtoPosition
        rw [show earliestOutstanding inc.agreed (proj (entries inc.log)) = none from heo_none, fresh]
        rfl
      refine TcpLayerSynExpiry.arm past ⟨by simp [syn, unacked], starts⟩ (fun _ => nofun)
        (nativeRto := row.rtt.rto.val) ?_ ?_
      · rw [TcpLayerTopHandshakeTickTrace.rtoAfter_snoc_neutral _ _ _
          (.lowerDeferred tick.val (UInt32.ofNat row.send.una.val) syn) rfl nofun nofun nofun]
        exact (hm0.rto_sync four).1
      · rcases armCases with same | ⟨_, disarmed, dl, _, shape, deadline, _⟩
        · have impossible : marked.retrans.first_handoff = row.retrans.first_handoff := by
            dsimp only [marked, deferRow]; rw [same]
          rw [m_fh, freshHo] at impossible
          cases impossible
        · have native := armDeadline dl disarmed deadline
          have timer : marked.timers.retransmit = dl := by
            dsimp only [marked, deferRow]; rw [shape]; rfl
          rw [timer]
          cases hold : row.ecn.timer_hold
          · exact .inr (by simpa [armRto, hold, Entry.time] using native.ge)
          · left
            apply UScalar.eq_of_val_eq
            rw [native]
            simp [armRto, hold, Nat.min_eq_right (Nat.le_add_left _ _)]
    have hAt_ev : r.At (r.clock l now) [callback, event] := by
      intro e he t' ht'
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl
      · exact hAt_cb callback (List.mem_singleton_self _) t' ht'
      · rw [sameEvent] at ht'
        cases ht'
        exact hEffClk
    have hOn_ev : OnTime r mid [event] (r.clock l now) (r.clock l now) := by
      rw [← hEffClk]
      apply TcpLayerTopCloseHelpers.onTime_of_close_abort_step
        (sized := sized_of_quiet (fun e he => by rw [List.mem_singleton] at he; rw [he, sameEvent]; rfl))
        (quiet := fun e he => by rw [List.mem_singleton] at he; rw [he, sameEvent]; rfl)
        hRel_mid.clock_inv hR_mid hRows_mid hClk_after hQ_after hR_mid_ev hRows_after
        (by rw [hs''_clk]) (by rw [hs''_clk])
        (TcpLayerTopFrameHost.active_before hStep (hmarked_state ▸ hlive))
        hStep.cs_nm hStep.cs'_nm hStep.cs'_other
        (fun n named => (TcpLayerTopFrameHost.names_after hStep n).mp named)
        hStep.agreed_eq ?_
        (Or.inl ⟨⟨[], by simp [hproto'], (fun _ h0 => by cases h0), (fun _ h0 => by cases h0)⟩,
          ⟨at_, marked, written, hmarked_state ▸ hlive, rfl, by rwa [hnm_marked]⟩⟩)
        (fun e he _ _ hf => by
          rw [List.mem_singleton] at he; subst he; rw [sameEvent] at hf; cases hf)
      intro j r' c hact
      rcases TcpLayerTopFrameHost.active_after hStep hRows_mid j r' c hact with
        ⟨hj, hr', hc⟩ | ⟨hne_j, hprev⟩
      · subst hj; subst hr'; subst hc
        exact Or.inl ⟨rfl, rfl, ⟨[], by simp [hproto'], fun _ h0 => by cases h0⟩, rfl⟩
      · exact Or.inr ⟨hne_j, TcpLayerTopFrameHost.other_id_ne j r' hne_j, hprev⟩
    have hPlus_after : TcpTopInvPlus mem laws config key cookieKey deviceMtu s'' (l ++ [callback, event]) h := by
      rw [← hAfterLog_eq]
      exact ⟨hKept_mid_ev, hClk_after, hQ_after,
        ⟨cs', hR_mid_ev, ⟨hRows_after, hRec_after⟩, hnb_after, hdue_after⟩,
        hLogged_after, hOpen_after⟩
    have named : steps = [callback, event] := by
      simp only [steps, deferredRowSteps, canArm, ↓reduceIte]
      rfl
    rw [named]
    refine ⟨s'', hdef_eq, hPlus_after, hAt_ev, fun hrec => ?_⟩
    simpa only [mid, List.append_assoc, List.cons_append, List.nil_append] using hOn_ev (hOn_cb hrec)
  · -- Case 2: `canArmDeferredFirst = false` -> `armed = row`, `marked = deferRow row`, `cs` unchanged!
    have canArmF : canArmDeferredFirst row s.built.plan = false := Bool.eq_false_iff.mpr canArm
    have synPersist (half : row.state = .SynSent ∨ row.state = .SynReceived) (far : row.timers.persist = seq.FAR) :
        (deferRow armed).timers.persist = seq.FAR := by
      have four : HasFourTuple row.state := by rcases half with syn | syn <;> rw [syn] <;> trivial
      exact TcpLayerTopTimersChosen.deferRow_syn arm ((hRows.syn_una_iss_sync at_ row hslot four).1 half) far
    have harm_spec := arm
    rw [TcpLayerTopTimersChosen.arm_deferred_first_spec, canArmF] at harm_spec
    simp only [Bool.false_eq_true, ↓reduceIte] at harm_spec
    obtain rfl := (ok_inj harm_spec).symm
    obtain ⟨_, _, _, hat_s''⟩ := written
    have hRec'' : RecordsInv deviceMtu laws s'' cs := by
      refine recordsInv_step hRec hcnt'' hother'' (fun _ _ => rfl) hslot hat_s'' ?_
      intro hold_lr
      exact hold_lr.of_kept (fun _ _ hr0 =>
        rowRecords_of_same_fields
          (hiw := TcpLayerTopTimersChosen.deferRow_iw _)
          (hsynTimers := fun quiet half =>
            ⟨(quiet half).1, synPersist half (quiet half).2.1, (quiet half).2.2⟩)
          (hlim := fun h h0 => h ((TcpLayerTopTimersChosen.deferRow_lim _).symm.trans h0))
          hr0 rfl (Nat.le_refl _) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          rfl rfl rfl rfl rfl rfl rfl
          (fun hss => (hr0.2.1.syn_sent hss).ack_far)
          (fun hss => (hr0.2.1.syn_sent hss).hold_clear)
          rfl rfl (fun old => TcpLayerTopRowReads.finAckOwed_of_same old rfl rfl rfl id)
          rfl rfl rfl (fun o => o.append_quiet (es := []) rfl rfl rfl rfl rfl rfl rfl (by simp) (by simp)) (fun u => u.of_same id rfl rfl rfl rfl rfl) id rfl rfl
          (fun o => TcpLayerTopRowReads.rtoArmed_of_same o rfl rfl rfl rfl rfl rfl (Nat.le_refl _)))
    have named : steps = [callback] := by
      simp only [steps, deferredRowSteps, canArmF, Bool.false_eq_true, ↓reduceIte]
      rfl
    rw [named]
    exact ⟨s'', hdef_eq,
      ⟨hRel_mid.kept, hRel_mid.clock_inv, hRel_mid.host_queue,
        ⟨cs, hR_mid, ⟨hRows_mid, hRec''⟩, hnb_mid, hdue_mid⟩,
        hRel_mid.only_logged, hRel_mid.opened⟩,
      hAt_cb, hOn_cb⟩

/-- The row's segment that `prepare` chose is put off. The proof that `prepare` kept the invariant
(`H'`) supplies the facts on the plan; the log and the history that grow may be others (`ready`). -/
theorem timerRowDeferred_plus
    {s s' : Tcp M Bf Rn Rw Ow} {l es after : List (CallsEv Msg)} {h crossed : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (at_ : Usize)
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (prep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (selected : s'.prepared = .Row at_)
    (H' : TcpTopInvPlus mem laws config key cookieKey deviceMtu s' (l ++ es) h)
    (ready : TcpTopInvPlus mem laws config key cookieKey deviceMtu s' after crossed) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    ∃ s'', (tcpTakes mem).LayerInst.deferred s' now = ok s'' ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu s'' (after ++ deferredSteps mem s' now) crossed ∧
      r.At (r.clock after now) (deferredSteps mem s' now) ∧
      OnTime r after (deferredSteps mem s' now) (r.clock after now) (r.clock after now) := by
  intro r
  obtain ⟨hdef_at, row, hslot, hlive, hclk_le, hseat, -⟩ :=
    TcpLayerTopTimersRowDeferred.prepare_row_deferred_facts H.toRel prep selected
  -- The stored plan is the planner's for this row, as at emit (`prepare_row_origin_spec`).
  have planFlags := TcpLayerTopTimersRowEmitResidual.prepare_row_flag_facts laws now hd at_ row
    prep selected hslot
  obtain ⟨row1, hslot1, -, -, hspan1, -⟩ :=
    TcpLayerTopTimersRowEmit.prepare_row_origin_spec now hd at_ H.toRel prep selected H'.toRel
  have hrow : row1 = row := by
    obtain ⟨_, _, _, h1⟩ := hslot1
    obtain ⟨_, _, _, h2⟩ := hslot
    exact Option.some.inj (ok_inj (h1.symm.trans h2))
  rw [hrow] at hspan1
  obtain ⟨heffc, htw⟩ := TcpLayerTopTimersRowTwLive.prepare_row_tw_live H.toRel prep selected
  have ⟨_, _, _, read⟩ := hslot
  rw [deferredSteps_row selected read]
  exact deferred_row_plus now at_ row ready selected hslot hlive hclk_le hdef_at
    (by rw [heffc]; exact htw row hslot) hseat planFlags hspan1

end RowDeferredPlus

end TcpLayerTopRowsInvPlusPrepare
