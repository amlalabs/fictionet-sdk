import TcpLayer.Lemmas.RowsInvPlus.Arrive.WaitReceipt
import TcpLayer.Top.Join.ResolutionArrival
import TcpLayer.Lemmas.Timers.ProbeOwedLate
import TcpLayer.Lemmas.Handshake.Arrive.Base.CeRoute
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
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Arrive.Over
import TcpLayer.Lemmas.Arrive.RecoveryAckedFrame
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Challenge.Wire.ConnectedSynRecvOfRoutesOfTcpTopInvPlus
import TcpLayer.Lemmas.Close.Arrive.Due.TickCloses
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.CloseRun
import TcpLayer.Lemmas.Close.Arrive.Closing.LastAck.DecodeReceivedSegFacts
import TcpLayer.Lemmas.Close.Arrive.Closing.Tick
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.DeferredControl
import TcpLayer.Lemmas.Close.Arrive.DuePlus.PublicTake
import TcpLayer.Lemmas.Close.Arrive.DuePlus.PeerFinDueTickPlus
import TcpLayer.Lemmas.Close.Arrive.DuePlus.States
import TcpLayer.Lemmas.Close.Arrive.Open.DueClose.OpenAfterClosingTickLookup
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Due.PeerFinKeptArm
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinKeptJoinStep
import TcpLayer.Lemmas.Close.Arrive.PeerFin.PeerFinGoStep
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Arrive.Tw.Listener.ListenerDispatch
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeWithCePhase3ToGeneralReceived
import TcpLayer.Lemmas.Close.Helpers.StateOfSnocAbortRstTcbs
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Due.Keep.PreludeStep
import TcpLayer.Lemmas.Data.Arrive.Due.Keep.TakeGeneralRetake
import TcpLayer.Lemmas.Data.Arrive.Prep.TcpTopRelClockStepCore
import TcpLayer.Lemmas.Data.Arrive.Quiet.ArriveOpenTotalOfSync
import TcpLayer.Lemmas.Data.Arrive.Quiet.DataQuietEstLive
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCongSyncAny
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCubicSync
import TcpLayer.Lemmas.Data.CloseDueCompose.ArriveOpenSyncTotalEstData
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Defs
import TcpLayer.Lemmas.Data.General.Env
import TcpLayer.Lemmas.Data.General.Env.Trace
import TcpLayer.Lemmas.Data.General.Env.Trace.Syn
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Predicted.Step.SynAckedOfRows
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.RowWith
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.PhaseSelect.Plus
import TcpLayer.Lemmas.Data.Take.Predicted
import TcpLayer.Lemmas.Data.Take.FindForCongr
import TcpLayer.Lemmas.Data.Tick.OutputTickSpec
import TcpLayer.Lemmas.Dispatch.AcceptSynZero
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveReadyOfTakeWithCe
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.ArriveTransportUntakenWith
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.ReplaceListenRowNowRel
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Step
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Timestamps
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.ZeroMss.ReplaceListenerAfterZeroMss
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynSpec
import TcpLayer.Lemmas.Handshake.Conn.Specs.UserTimeoutDeadlineSpec
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Handshake.Specs.RowMatchesIncOfToHostLogEq
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Other.Rx
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.Take
import TcpLayer.Lemmas.Handshake.TakeRow
import TcpLayer.Lemmas.Host.SendOfOwedOk
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ObserveListenerIgnoredSegmentWith
import TcpLayer.Lemmas.RowsInvPlus.Arrive.OpenData.ArriveNonProcessStepRecords
import TcpLayer.Lemmas.RowsInvPlus.Arrive.OpenData.ClassifyGeneralPlus
import TcpLayer.Lemmas.RowsInvPlus.Arrive.OpenData.FinishOpenDueUntakenPlus
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ReplaceListenRowNowWith
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.RowsInvPlus.Steps
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.ListenSynWouldOweResetDecoded
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Emit.Row.PlanRowResult
import TcpLayer.Lemmas.Timers.Progress.Wrap.PrepareOfRowOffersWhenEmpty
import TcpLayer.Lemmas.Timers.Reset.OweWithResetExact
import TcpLayer.Lemmas.Timers.Reset.PopOwedRelCore
import TcpLayer.Lemmas.Timers.Rto.Specs
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Lemmas.Timers.Tick.Close.Row
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Timers.Tick.Now
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Return.Run
import TcpLayer.Lemmas.Timers.Tick.Rfc.RmiEcnHoldClear
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Lemmas.Generation.Keep
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Tcp.RowWouldOweReset
import TcpLayer.Effect.Tcp.TakeWithCe
import TcpLayer.Effect.Conn.TxTos
import TcpLayer.Lemmas.RowsInvPlus.Arrive.OpenData.OpenDataClassifiedStepRecords
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerStepClock (effNow effNow_val stepped stepped_clock step_clock_eq)
open TcpLayerTickRowForTake TcpLayerTopTimersTickSlot TcpLayerTopTimersTickRelOut
open TcpLayerTopTimersTickRtoOk (TickHeldDeferred DeferredDeadlineDue)
open TcpLayerTopTimersTickReturnRun (R2Hit)
open TcpLayerTopRowRecovery TcpLayerTopRowReads TcpLayerTopRowPath TcpLayerTopRowSack
open TcpLayerTopRowsInvPlus TcpLayerTopRowsInvPlusSteps TcpLayerTopRowsInvPlusArrive
open TcpLayerTopRowsInvPlusProc TcpLayerTopRowsInvPlusClose
open TcpLayerTopDataGeneralDefs (TcpObsEq tcpTopRel_of_obsEq tcpTopRel_of_obsEq_with_records)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxAction TcpLayerTopDataGeneralRxRecv
open TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralOpenBranch TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (ProcOut UrgentSet)
open TcpLayerTopDataKept TcpLayerTopDataHostBurst TcpLayerTopDataRelOnTime
open TcpLayerTopDataRfc TcpLayerTopDataRfcRx TcpLayerTopDataRfcHostRx TcpLayerTopDataRfcReact
open TcpLayerTopDataArrivePrep TcpLayerTopDataArriveRfcCore TcpLayerTopDataArriveRst
open TcpLayerTopDataArriveQuiet (effNow_route_eq fin_bit_u8_false_of_nat flags_fin_false_of_u8
  arrive_open_with_open_data_reduce_and_total)
open TcpLayerTopDataArriveQuietInputs (DataQuietGoPlusStep sackUsed_ce_back recordsInv_of_now_bump
  tcpTopInvPlus_of_obsEq tcpTopInvPlus_clock_step)
open TcpLayerTopCloseArriveCommon
open TcpLayerTopCloseArriveUntaken (arrive_ready_of_take_with_ce decode_received_ok_hdr_facts
  NetMatches dg_addresses_ok find_for_conn_ends toAddr)
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock sackUsed)
open TcpLayerTopCloseArriveClosingGo (below_of_dgArrival takeSeg_facts runSack runSackLen)
open TcpLayerTopCloseArrivePeerFin (open_data_has_four_tuple open_data_state_ne
  open_data_sync_state open_data_open_with_state open_data_state6 open_data_ack_always_go
  take_general_open_ticked take_general_open_ticked_closed fin_bit_u8_of_nat flags_fin_of_u8)
open TcpLayerTopCloseArrivePeerFinDue (take_general_open_after_kept_tick_row
  take_general_open_after_kept_tick_closed)
open TcpLayerTopCloseArrivePeerFinInputs (PeerFinGoPlusStep)
open TcpLayerTopCloseArriveDuePlus (peerFin_due_tick_plus IsCloseOrOpenState)
open TcpLayerTopHandshakeSpecs TcpLayerTopHandshakeRowSpecs TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs TcpLayerTopHandshakeConnOps TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeHostLog TcpLayerTopHandshakeArriveDispatch TcpLayerTopHandshakeListenSynTrace
open TcpLayerTopHandshakeArriveListenSyn
open TcpLayerTopFrameHost TcpLayerTopFrameHostDue
open TcpLayerTopCloseArriveTwListener (listener_dispatch ends_pair OfferTimestampsRead)
open TcpLayerTopHandshakeSynRecvEndNextDefs (slotWf_of_rowsInv)
open TcpLayerScoreboard (ok_inj bind_ok_inv)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopRowsInvPlusArriveOpenData

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **Carried quiet open-data arrival (`ArriveOblPlus`):**
handles BOTH `hasFin = false` and `hasFin = true`, BOTH `ce = false` and `ce = true`,
via `TcpLayerTopDataPhaseSelectPlus.arrive_selected_of_general_step_unicast_records`
and `openData_classified_step_records`. -/
theorem openData_quiet_arrive_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl)
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    {at_ : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (target : TargetsRow mem s b at_ row hasFin)
    (openRow : IsOpenDataState row.state)
    (quiet : TcpEffect.tickWakeDue row (arrivalClock s now) ≠ true)
    (quietGo : (DataQuietGoPlusStep cookieKey deviceMtu))
    (peerFinGo : (PeerFinGoPlusStep cookieKey deviceMtu))
    (goRecords : (OpenGoRowRecords cookieKey deviceMtu)) :
    TcpLayerTopJoin.TakenWithWaits mem laws config key cookieKey deviceMtu s l h now b := by
  obtain ⟨cs, reads, rows, notBefore, due, records⟩ := H.witness_records
  -- The clock step lands on `arrivalClock s now`, where no timer of the row is due.
  have stepped : ∀ eff s1, Tcp.step_clock mem s now = ok (eff, s1) → eff = arrivalClock s now := by
    intro eff s1 c
    rw [TcpLayerStepClock.step_clock_eq] at c
    rw [TcpLayerTopDataArriveQuiet.arrivalClock_eq_effNow]
    exact (Prod.mk.inj (ok_inj c)).1.symm
  have notDue := fun d => quiet (TcpEffect.tickWakeDue_iff.mpr d)
  have notState : ∀ {x : conn.State}, ¬ IsOpenDataState x → row.incarnation.state ≠ x :=
    fun {_} no e => no (by dsimp only [conn.Conn.state] at openRow; rw [e] at openRow; exact openRow)
  have route : TcpLayerArriveSynMtu.CeRoute mem s now b :=
    TcpLayerArriveSynMtu.ceRoute_of_slot laws H.toRel.clock_inv.cookie_ack_mtu_zero target
      (TcpLayerFlow.oneConnection_of_topRel H.toRel) (notState id) (notState id) (notState id)
      (fun eff s1 c d => notDue (.inl (stepped eff s1 c ▸ d)))
      (fun eff s1 c d => notDue (.inr (stepped eff s1 c ▸ d)))
  let outside (after : Tcp M Bf Rn Rw Ow) : Prop :=
    ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j
  have hrecObl : TcpLayerTopArriveOver.TakenOver mem config key cookieKey deviceMtu
      (fun final log crossed => (TcpTopRel mem laws config key cookieKey deviceMtu final log crossed ∧
        RecordsStep mem laws config key cookieKey deviceMtu s cs final log) ∧ outside final) s l h now b := by
    refine TcpLayerTopDataPhaseSelectPlus.arrive_selected_of_general_step_unicast_frame
      (fun _ same _ _ => by rw [same])
      (fun _ _ read frame j other => (read j).trans (frame j other))
      H.toRel reads rows notBefore due target ?_ route
    intro proto dg src dst net bytes sy ce base effective r t prelude hb ha hn hd hunicast hsy hce hroute
      baseRel baseReads baseRows baseNb baseDue baseRec baseClock baseTarget
    let L0 : List (CallsEv Msg) := l ++ prelude
    let now1 : U64 := arrivalClock base effective
    have hnow1_eq : now1 = arrivalClock s now := by
      dsimp only [now1]
      rw [TcpLayerTopDataArriveQuiet.arrivalClock_eq_effNow base effective,
        TcpLayerTopDataArriveQuiet.arrivalClock_eq_effNow s now]
      exact effNow_route_eq mem s base now effective ce hroute
    have hnow1_t : now1.val = t := by
      rw [hnow1_eq]
      show (arrivalClock s now).val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now
      rw [TcpLayerTopDataArriveQuiet.arrivalClock_eq_effNow, effNow_val]
      unfold Machines.Rfc.clock
      rw [← H.toRel.clock_inv.clock_eq]
    obtain ⟨p', d', src', dst', net', bytes', decoded, sy', hb', ha', hn', hd', hdec, hsy', hign,
      hfind, hslot, hfin_eq⟩ := baseTarget
    have hpd : p' = proto ∧ d' = dg := by
      have heq := hb'.symm.trans hb
      injection heq with hu; injection hu with h1 h2; exact ⟨h1, h2⟩
    obtain ⟨hp', hd'⟩ := hpd; subst p'; subst d'
    rw [ha] at ha'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj ha')
    rw [hn] at hn'; obtain rfl := Option.some.inj (ok_inj hn')
    rw [hd] at hd'; obtain rfl := ok_inj hd'
    rw [hsy] at hsy'; obtain rfl := ok_inj hsy'
    have hce_eq : ce = dgCeBit dg := hce.symm.trans (ce_of_eq_dgCeBit ha hn)
    subst hce_eq
    obtain ⟨_, hlen_max, _, h4do, _⟩ := decode_received_ok_hdr_facts hdec
    obtain ⟨sg, hseg, -, -, hseg_fl, -, -, hseg_at, hseg_text, -⟩ :=
      TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes h4do
    have hign_seg : syn_ignored sg.flags sy net = ok false := by rw [hseg_fl]; exact hign
    have h4t : HasFourTuple row.state := open_data_has_four_tuple openRow
    -- 1. Advance `base` clock to `now1` (`s1`), keeping `cs` and `RecordsInv`.
    obtain ⟨relC0, atC0, onC0, hRC0, hRowsC0, hNbC0, hDueC0⟩ :=
      TcpLayerTopDataArrivePrep.tcpTopRel_clock_step_core_with effective []
        (by simp [tookBelow]) (by simp [tookAbove]) (by simp [ups]) (by simp [downs])
        baseRel baseReads baseRows baseNb baseDue
    let s1 : Tcp M Bf Rn Rw Ow := { base with clock := now1 }
    have hs1_eq : s1 = TcpLayerStepClock.stepped base effective := by
      rw [TcpLayerStepClock.stepped_eq, ← TcpLayerTopDataArriveQuiet.arrivalClock_eq_effNow base effective]
    let L : List (CallsEv Msg) := L0 ++ [.clockTick t]
    have baseClock' : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock (l ++ prelude) effective = t :=
      baseClock
    have rel1 : TcpTopRel mem laws config key cookieKey deviceMtu s1 L h := by
      rw [hs1_eq]; simpa only [L, L0, List.append_nil, baseClock'] using relC0
    have hR1 : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog L) cs (tcpCookieTags cookieKey) := by
      simpa only [L, L0, baseClock'] using hRC0
    have hRows1 : RowsInv mem laws config key cookieKey deviceMtu s1 cs L := by
      rw [hs1_eq]; simpa only [L, L0, baseClock'] using hRowsC0
    have hNb1 : NotBeforeInv deviceMtu mem laws s1 cs L := by
      rw [hs1_eq]; simpa only [L, L0, baseClock'] using hNbC0
    have hDue1 : DueInv deviceMtu mem laws s1 cs L := by
      rw [hs1_eq]; simpa only [L, L0, baseClock'] using hDueC0
    have hRec1 : RecordsInv deviceMtu laws s1 cs := baseRec records
    have atC : r.At t [.clockTick t] := by dsimp only [r]; simpa only [baseClock'] using atC0
    have onC : OnTime r L0 [.clockTick t] t t := by
      dsimp only [r, L0]; simpa only [baseClock'] using onC0
    -- 2. Bump slot `at_` row clock to `now1` (`s1b`, `row0`), keeping `cs` and `RecordsInv`.
    have hle : row.now.val ≤ now1.val := by
      have h0 := baseRel.clock_inv.row_now_le at_ row hslot
      have h1 : now1.val = max (callTime effective) base.clock.val := by
        dsimp only [now1]
        rw [TcpLayerTopDataArriveQuiet.arrivalClock_eq_effNow, effNow_val]
      omega
    let row0 : conn.Conn Bf Rn := { row with now := now1 }
    have hslot1 : SlotSome mem s1 at_ row := hslot
    obtain ⟨n1, hcount1, hi1, hread1⟩ := hslot1
    obtain ⟨_, back0, erow0, emut0⟩ := laws.rows.1 s1.rows at_
    rw [hread1] at erow0; obtain rfl := ok_inj erow0
    obtain ⟨ecount0, eread0⟩ := laws.rows.2.1 s1.rows at_ row back0 emut0 row0
    let s1b : Tcp M Bf Rn Rw Ow := { s1 with rows := back0 (some row0) }
    have hup : TcpLayerTopTimersTickFrame.SlotUpdate mem s1 s1b at_ row0 :=
      { clock := rfl
        owed := rfl
        owed_start := rfl
        owed_len := rfl
        key_eq := rfl
        turn := rfl
        deferred_mask := rfl
        deferred_at := rfl
        count := ecount0
        other := fun j hj => by
            change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back0 (some row0)) j = _
            rw [eread0]; simp only [hj, ↓reduceIte]
        at_row := by
            change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back0 (some row0)) at_ = _
            rw [eread0]; simp }
    obtain ⟨rel1b, hRows1b, hNb1b, hDue1b⟩ :=
      TcpLayerTopTimersTickFrame.rel_of_slot_update_with_records rel1 hR1 hRows1 hNb1 hDue1
        ⟨n1, hcount1, hi1, hread1⟩ hup id id rfl rfl rfl rfl rfl rfl rfl rfl
        (fun _ hm => TcpLayerTopTimersTickRfc.rmi_now_bump hm hle)
        (fun hsi => TcpLayerTopTimersTickFrame.slotInv_host
          (TcpLayerTopTimersTickNow.slotInv_now_bump hsi hle (le_refl _)) hup.clock id id)
    have hRec1b : RecordsInv deviceMtu laws s1b cs :=
      recordsInv_of_now_bump hRec1 ⟨n1, hcount1, hi1, hread1⟩ hle ecount0 hup.other hup.at_row
    have hslot1b : SlotSome mem s1b at_ row0 := ⟨n1, ecount0.trans hcount1, hi1, hup.at_row⟩
    -- 3. Establish `arrive_row_with` and `arrive_open_general_with` totality on `row0`.
    have hwf1b := slotWf_of_rowsInv hRows1b hslot1b
    have hsound1b := hRows1b.cold_mask_sound _ _ hslot1b
    obtain ⟨inc0, hlast0, hmatch0, _⟩ := ((hRows1b.slot_wf at_ row0 hslot1b).connected h4t).matched
    have hst6 := open_data_state6 (st := row0.state) openRow
    have hco0 : TcpLayerTopDataGeneralEnvTrace.CrossingOffers row0 inc0.agreed inc0.proto :=
      hmatch0.crossing_offers h4t
    obtain ⟨rs0, env0⟩ := TcpLayerTopDataGeneralEnv.openEnv_of_slot hRows1b hslot1b hst6 hmatch0
      (TcpLayerTopDataGeneralEnvTrace.envTrace_of_slot_of_crossingOffers hRows1b hR1 hslot1b hst6
        hlast0 hmatch0 hco0)
      (by show now1.val < seq.FAR.val
          have top := baseRel.clock_inv.call_max_lt_far effective
          dsimp only [now1]
          rw [TcpLayerTopDataArriveQuiet.arrivalClock_eq_effNow, effNow_val]
          exact top)
      (TcpLayerTopTimersWaits.probe_owed_late_of_slot rel1b.clock_inv hR1 hRows1b hDue1b hslot1b hst6 hlast0 hmatch0
        le_rfl)
    have hsyn_est := TcpLayerTopDataGeneralPredictedStep.syn_acked_of_rows hRows1b hslot1b
    have quietNow : TcpEffect.tickWakeDue row now1 ≠ true := by
      rw [hnow1_eq]; exact quiet
    have hquiet_now1 : ¬ (row.timers.wake ≤ now1 ∧ row.timers.wake < seq.FAR) :=
      fun hit => quietNow (TcpEffect.tickWakeDue_iff.mpr (Or.inl hit))
    have htick : TcpLayerTopDataGeneralRowWith.rowTick
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row0 now1 = ok row0 := by
      have hng : ¬ (now1 > row0.now) := Nat.lt_irrefl _
      have hwake0 : ¬ (row0.timers.wake ≤ now1 ∧ row0.timers.wake < seq.FAR) := hquiet_now1
      simp only [TcpLayerTopDataGeneralRowWith.rowTick, hng, ↓reduceIte,
        Bool.and_eq_true, decide_eq_true_eq, hwake0]
    have hrow_arr := TcpLayerTopDataGeneralRowWith.arrive_row_with_open_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row0 row0 base.key (micros := base.micros) decoded sg bytes net decoded.fields.source_port
      decoded.fields.destination_port (dgCeBit dg) (TcpEffect.rowSynOffer row0 sg) now1 htick
      (open_data_open_with_state openRow)
    obtain ⟨final, hopen_with, hrun⟩ :=
      arrive_open_with_open_data_reduce_and_total row decoded sg bytes (dgCeBit dg) now1
        openRow hwf1b hsound1b env0 hsyn_est (by omega) (by omega)
    have harr : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row0 base.key base.micros decoded sg bytes net
        decoded.fields.source_port decoded.fields.destination_port (dgCeBit dg)
        (TcpEffect.rowSynOffer row0 sg) now1 =
          ok (.None, TcpEffect.waitedRow final) := by
      rw [hrow_arr, hopen_with, TcpEffect.thenWaits_ok]
    -- 4. Run unified classified open-data step on `(s1b, row0)`.
    obtain ⟨hdp_eq, hsp_eq, hnet_m⟩ := find_for_conn_ends mem base net decoded.fields.source_port
      decoded.fields.destination_port at_ row hfind hslot h4t
    have hrun_row0 : arrive.Conn.arrive_open_general_with
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row0 sg bytes (runSack row0 decoded sg (dgCeBit dg))
        (runSackLen row0 decoded sg (dgCeBit dg))
        (if sackUsed row0 decoded sg (dgCeBit dg) then dgCeBit dg else false) =
          ok (arrive.Reply.None, final) := hrun
    obtain ⟨rows_final, es, hcnt_f, hat_f, hother_f, hst_disj, hRel', hAt', hOT', hStep'⟩ :=
      openData_classified_step_records
        (hasFin := hasFin) now1 b rel1b hR1 hRows1b hNb1b hDue1b
        hRec1b hslot1b openRow rfl rfl
        (fun hn => retransmit_far_of_wake hn (baseNb.timers_wake_eq at_ row hslot) hquiet_now1) hb ha hn hd hdec hseg hsy hign hunicast
        hdp_eq hsp_eq hnet_m hfin_eq hrun_row0 quietGo peerFinGo @goRecords
    -- 5. Execute `Tcp.take_general` on `base` and transport `TcpTopRel` + `RecordsStep` via `TcpObsEq`.
    have hclk_step : Tcp.step_clock mem base effective = ok (now1, { base with clock := now1 }) := by
      rw [TcpLayerStepClock.step_clock_ite]; dsimp only [now1, arrivalClock]; split <;> rfl
    have hfind1 : Tcp.find_for mem { base with clock := now1 } net decoded.fields.source_port
        decoded.fields.destination_port = ok (some at_) :=
      TcpLayerTopDataTake.find_for_congr mem base { base with clock := now1 } net _ _
        rfl (fun _ => rfl) _ hfind
    have htw : ¬ (now1 = seq.FAR ∧ row.tw_at_far = true) :=
      fun far => quietNow (TcpEffect.tickWakeDue_iff.mpr (Or.inr far))
    have hadvice : (row.retrans.negative_advice_owed || base.advice_owed) = base.advice_owed := by
      cases he : base.advice_owed with
      | false => rw [baseRel.host_queue.advice_owed_sound he at_ row hslot]; rfl
      | true => exact Bool.or_true _
    have hrep_eq : (final.reports.pending || (row.reports.pending || base.reports_owed)) =
        (final.reports.pending || base.reports_owed) := by
      cases hp : row.reports.pending with
      | false => rfl
      | true =>
        cases hro : base.reports_owed with
        | true => cases final.reports.pending <;> rfl
        | false =>
          have := baseRel.host_queue.reports_owed_sound hro at_ row hslot
          rw [hp] at this; cases this
    have ⟨rows_take, htake, hcount_t, hrow_t, hother_t⟩ :
        ∃ rows_take,
          Tcp.take_general mem base net bytes sy (dgCeBit dg) effective = ok (.Row at_, { base with
            clock := now1
            rows := rows_take
            reports_owed := final.reports.pending || (row.reports.pending || base.reports_owed)
            advice_owed := row.retrans.negative_advice_owed || base.advice_owed }) ∧
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows_take =
            mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count base.rows ∧
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_take at_ = ok (some (TcpEffect.waitedRow final)) ∧
          (∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_take j =
            mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row base.rows j) := by
      rcases hst_disj with hcl | hlive
      · exact take_general_open_ticked_closed mem laws base net bytes sy (dgCeBit dg) effective
          now1 hdec hseg hign_seg hfind1 hslot openRow hclk_step hle hquiet_now1 htw harr hcl
      · exact take_general_open_ticked mem laws base net bytes sy (dgCeBit dg) effective
          now1 hdec hseg hign_seg hfind1 hslot openRow hclk_step hle hquiet_now1 htw harr hlive
    let afterT : Tcp M Bf Rn Rw Ow := { base with
      clock := now1
      rows := rows_take
      reports_owed := final.reports.pending || (row.reports.pending || base.reports_owed)
      advice_owed := row.retrans.negative_advice_owed || base.advice_owed }
    let s' : Tcp M Bf Rn Rw Ow := { s1b with
      rows := rows_final
      reports_owed := final.reports.pending || s1b.reports_owed }
    have hobs : TcpObsEq mem afterT s' := by
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [afterT, s', s1b, s1]
        rw [hrep_eq, hadvice]
      · exact hcount_t.trans (hcnt_f.trans ecount0).symm
      · intro j
        by_cases hj : j = at_
        · subst hj; rw [hrow_t, hat_f]
        · rw [hother_t j hj, hother_f j hj, hup.other j hj]
    obtain ⟨cs', hR', hRows', hNb', hDue', hCarry'⟩ := hStep'
    obtain ⟨relAfter, rowsAfter, nbAfter, dueAfter⟩ :=
      tcpTopRel_of_obsEq_with_records hobs hRel' hR' hRows' hNb' hDue'
    refine ⟨at_, afterT, [.clockTick t] ++ es, htake, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [L, L0, List.append_assoc] using relAfter
    · intro ev0 hev0 at0 t0
      rcases List.mem_append.mp hev0 with hc | he
      · exact atC ev0 hc at0 t0
      · rw [← hnow1_t]; exact hAt' ev0 he at0 t0
    · intro hrec_ok
      have h1 := onC hrec_ok
      rw [hnow1_t] at hOT'
      simpa only [L, L0, List.append_assoc] using hOT' h1
    · refine ⟨cs', by simpa only [L, L0, List.append_assoc] using hR',
        by simpa only [L, L0, List.append_assoc] using rowsAfter,
        by simpa only [L, L0, List.append_assoc] using nbAfter,
        by simpa only [L, L0, List.append_assoc] using dueAfter,
        fun hrecBase => ?_⟩
      have hrec1b_of : RecordsInv deviceMtu laws s1b cs :=
        recordsInv_of_now_bump hrecBase ⟨n1, hcount1, hi1, hread1⟩ hle ecount0 hup.other hup.at_row
      exact recordsInv_of_rows (hCarry' hrec1b_of) hobs.2.1 hobs.2.2
    · intro j other
      have baseRead : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row base.rows j =
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := by
        cases marked : dgCeBit dg
        · simp only [marked, Bool.false_eq_true, ↓reduceIte] at hroute
          refine (hroute.1.2.2 j).trans ?_
          split <;> rfl
        · simp only [marked, ↓reduceIte] at hroute
          rw [hroute.1]
      exact (hother_t j other).trans baseRead
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, slot, _⟩ := target
  have synced : TcpEffect.Synchronized row.incarnation.state := by
    cases state : row.incarnation.state <;>
      simp [TcpEffect.Synchronized, conn.Conn.state, state, IsOpenDataState] at openRow ⊢
  obtain ⟨final, events, run, kept, atTime, onTime⟩ := hrecObl
  have stayed := (TcpLayerTopJoin.RowsKept.refl s).of_arrive_ready (laws := laws) run
  exact ⟨final, events, run,
    ⟨TcpTopInvPlus.of_step kept.1.1 kept.1.2 records,
      TcpLayerTopJoin.RetiresWaits.of_synchronized_slot slot synced stayed kept.2⟩,
    atTime, onTime⟩

#print axioms openData_quiet_arrive_plus

end TcpLayerTopRowsInvPlusArriveOpenData
