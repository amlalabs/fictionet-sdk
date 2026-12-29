import TcpLayer.Top.Join.ResolutionArrival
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
import TcpLayer.Lemmas.Timers.ProbeOwedLate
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
import TcpLayer.Lemmas.RowsInvPlus.Host.TickEnds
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
import TcpLayer.Lemmas.RowsInvPlus.Arrive.OpenData.ArriveOpenTickClosedPlus
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Effect.Tcp.TransportNetwork
import TcpLayer.Lemmas.Handshake.Arrive.Base.SynMtuFree
import TcpLayer.Lemmas.Close.Arrive.Common.CeGeneralRoute
import TcpLayer.Lemmas.Handshake.Cookie.Stash.Route
import TcpLayer.Lemmas.Handshake.RowSpecs.CallSetRefused
import TcpLayer.Lemmas.Handshake.SynSent.DuePlus.RowsInvPlusOfRowsEquiv
import TcpLayer.Lemmas.Handshake.SynRecv.Due.RowsInvOfRowsEquiv
import TcpLayer.Lemmas.RowsInvPlus.FinPast
import TcpLayer.Effect.Conn.V6Arrival

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerStepClock (effNow effNow_val stepped stepped_clock step_clock_eq)
open TcpLayerTickRowForTake TcpLayerTopTimersTickSlot TcpLayerTopTimersTickRelOut
open TcpLayerTopTimersTickRtoOk (TickHeldDeferred DeferredDeadlineDue)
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
open TcpLayerTopRowsInvPlusHost (TickEnds tickEnds_of_closed)
open TcpLayerTopCloseArriveUntaken (arrive_ready_of_take_with_ce decode_received_ok_hdr_facts
  NetMatches dg_addresses_ok find_for_conn_ends toAddr)
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock sackUsed)
open TcpLayerTopCloseArriveClosingGo (below_of_dgArrival takeSeg_facts runSack runSackLen)
open TcpLayerTopCloseArriveClosingDueClose (ClosingDeferredDue)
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

/-- **Carried due open-data arrival (`ArriveOblPlus`):**
handles BOTH `hasFin = false` and `hasFin = true`, BOTH `ce = false` and `ce = true`
(via `take_route` + `fold` for `ce = false` and direct `take_with_ce` for `ce = true`),
ticking the selected row with `peerFin_due_tick_plus`, routing closing ticks through
`arrive_open_tick_closed_plus`, and routing kept ticks through `openData_classified_step_records`
+ `take_general_open_after_kept_tick_{closed,row}`. -/
theorem openData_due_arrive_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (decoded : fictionet_proto_tcp.segment.Decoded)
    (sy : Syns) (at_ : Usize) (row : conn.Conn Bf Rn) (hasFin : Bool)
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hunicast : ((match dg.delivery with | .Unicast => false | _ => true) ||
      (netSwap (netOf net)).localGroup) = false)
    (hsy : syns_of dg = ok sy)
    (hign : syn_ignored decoded.fields.flags sy net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some at_))
    (hslot : SlotSome mem s at_ row)
    (hopen : IsOpenDataState row.state)
    (hfin : hasFin = ((decoded.fields.flags.val &&& arrive.FIN.val) != 0))
    (hdue : TcpEffect.tickWakeDue row (effNow s now) = true)
    (prepare : 0 < s.owed_len.val → OwesReply mem s now)
    (deferred : ¬ row.send.una.val < row.send.max.val →
      TcpLayerTopRowsInvPlusPrepare.TickDeferredReceiptPlus laws config key cookieKey deviceMtu)
    (deferredControl : ClosingDeferredDue row (effNow s now) →
      s.owed_len = Slice.len ((owedLaw laws).view s.owed) →
      ∀ proto' dg' net' bytes' decoded' seg',
        (.Upward (.Transport proto dg) : Bl) = .Upward (.Transport proto' dg') →
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg' = ok bytes' →
        fictionet_proto_tcp.segment.decode_received net' bytes' = ok (.Ok decoded') →
        arrive.seg_of decoded' (Slice.len bytes') = ok seg' →
        ((seg'.flags &&& arrive.RST) != 0#u8) = false →
        MayOweReset (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (tcpCookieTags cookieKey) l
          (tcpReading.below (downs h) (.record (.Upward (.Transport proto' dg')))))
    (quietGo : (DataQuietGoPlusStep cookieKey deviceMtu))
    (peerFinGo : (PeerFinGoPlusStep cookieKey deviceMtu))
    (goRecords : (OpenGoRowRecords cookieKey deviceMtu))
    (v6ev : TcpEffect.V6Device net deviceMtu) :
    TcpLayerTopJoin.TakenWithWaits mem laws config key cookieKey deviceMtu s l h now
      (.Upward (.Transport proto dg)) ∨
      TickEnds mem row (effNow s now) ∧
        TcpLayerTopJoin.ArriveWithWaits mem laws config key cookieKey deviceMtu s l h now
          (.Upward (.Transport proto dg)) := by
  let b : Bl := .Upward (.Transport proto dg)
  let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
  let t := r.clock l now
  let ce : Bool := dgCeBit dg
  have hce : TcpEffect.dgCe dg = ce := ce_of_eq_dgCeBit haddr hnet
  have hunicast_fn : DestinationUnicast b := by
    intro p' d' s' t' n' hb' ha' hn'
    injection hb' with hu; injection hu with hp hd; subst hp; subst hd
    rw [haddr] at ha'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj ha')
    rw [hnet] at hn'; obtain rfl := Option.some.inj (ok_inj hn')
    exact hunicast
  have offerRead : TcpLayerTopCloseArriveTwListener.OfferTimestampsRead deviceMtu laws :=
    fun _ _ _ _ hm => hm.settings_reads.1
  obtain ⟨cs0, reads0, rowsPlus0, nb0, due0⟩ := H.witness
  have hrel0 := H.toRel
  have hrows0 := rowsPlus0.1
  have hrec0 := rowsPlus0.2
  -- 1. Unify `ce = true` (direct) and `ce = false` (`take_route` + `fold`) into a single start state.
  let prelude : List (CallsEv Msg) := if ce then [] else [.clockTick t]
  obtain ⟨start, startNow, startRel, startReads, startRowsPlus, startNb, startDue,
      startFind, startSlot, sameOwedStart, startFrame, effEq, startAt, startOnTime, publicRun⟩ :
      ∃ (start : Tcp M Bf Rn Rw Ow) (startNow : U64),
        TcpTopRel mem laws config key cookieKey deviceMtu start (l ++ prelude) h ∧
        HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
          (toHostLog (l ++ prelude)) cs0 (tcpCookieTags cookieKey) ∧
        RowsInvPlus mem laws config key cookieKey deviceMtu start cs0 (l ++ prelude) ∧
        NotBeforeInv deviceMtu mem laws start cs0 (l ++ prelude) ∧
        DueInv deviceMtu mem laws start cs0 (l ++ prelude) ∧
        Tcp.find_for mem start net decoded.fields.source_port decoded.fields.destination_port =
          ok (some at_) ∧
        SlotSome mem start at_ row ∧
        (start.owed = s.owed ∧ start.owed_len = s.owed_len) ∧
        TcpLayerTopJoin.ReadsAs mem s.rows start.rows ∧
        effNow start startNow = effNow s now ∧
        r.At t prelude ∧
        OnTime r l prelude t t ∧
        (∀ res final, Tcp.take_general_with_mtu mem start net bytes sy ce startNow deviceMtu = ok (res, final) →
          ∃ sf, Tcp.arrive_ready mem s now b = ok (.Done, sf) ∧ TcpObsEq mem { sf with flows := final.flows } final) := by
    cases hce_val : ce with
    | true =>
      have hce_true : TcpEffect.dgCe dg = true := hce.trans hce_val
      refine ⟨s, now,
        by simpa only [prelude, hce_val, ↓reduceIte, List.append_nil] using hrel0,
        by simpa only [prelude, hce_val, ↓reduceIte, List.append_nil] using reads0,
        by simpa only [prelude, hce_val, ↓reduceIte, List.append_nil] using rowsPlus0,
        by simpa only [prelude, hce_val, ↓reduceIte, List.append_nil] using nb0,
        by simpa only [prelude, hce_val, ↓reduceIte, List.append_nil] using due0,
        hfind, hslot, ⟨rfl, rfl⟩, ⟨rfl, fun _ => rfl⟩, rfl,
        by simp [prelude, hce_val, Rfc.At],
        by intro hrec; simp [prelude, hce_val, hrec],
        fun res final htake => ⟨final, ?_, TcpObsEq.refl mem final⟩⟩
      -- A CE-marked arrival is the general path at the device MTU (`take_with_mtu_ce_of_general`).
      exact TcpLayerTopCloseArriveUntaken.arrive_ready_of_take_with_mtu mem s final now proto dg haddr hnet hbytes hsy hce_true
        (by
          rw [hrel0.clock_inv.device_mtu_eq]
          exact TcpLayerCeGeneralRoute.take_with_mtu_ce_of_general mem hdec
            (by simpa only [hce_val] using htake))
        hunicast
    | false =>
      have hce_false : TcpEffect.dgCe dg = false := hce.trans hce_val
      -- The arrival at the device MTU is the general path at that MTU on a host `s0` whose rows
      -- read as the clocked host's: the row the segment finds has a timer due, so the
      -- header-predicted path declines it (`take_with_mtu_route_due`).
      have hspec := Classical.choose_spec (TcpLayerCalls.decode_received_rfc_with_options net bytes _ hdec)
      have hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val)
          (.accept (TcpLayerTopDataGeneralGoHost.takeSeg hdec)) := by
        have h1 := hspec.1; revert h1; cases net <;> exact id
      have hwake : row.timers.wake.val ≤ max (Machines.callTime now) s.clock.val ∧
          row.timers.wake < seq.FAR := by
        have hfar : (effNow s now).val < seq.FAR.val := by
          rw [effNow_val]; exact hrel0.clock_inv.call_max_lt_far now
        rcases TcpEffect.tickWakeDue_iff.mp hdue with fin | far
        · rw [← effNow_val]; exact fin
        · exact absurd (far.1 ▸ hfar) (Nat.lt_irrefl _)
      have hdue_at : ∀ j rj, Tcp.find_for mem s net decoded.fields.source_port
          decoded.fields.destination_port = ok (some j) → SlotSome mem s j rj →
          rj.timers.wake.val ≤ max (Machines.callTime now) s.clock.val ∧ rj.timers.wake < seq.FAR := by
        intro j rj hfj hsj
        rw [hfind] at hfj; obtain rfl := Option.some.inj (ok_inj hfj)
        obtain ⟨_, _, _, r1⟩ := hslot; obtain ⟨_, _, _, r2⟩ := hsj
        obtain rfl := Option.some.inj (ok_inj (r1.symm.trans r2))
        exact hwake
      obtain ⟨eff, s0, hstep_s, heq0, hroute⟩ :=
        TcpLayerCookieStash.take_with_mtu_route_due now net bytes sy false decoded
          (TcpLayerTopDataGeneralGoHost.takeSeg hdec) hrel0 hdec
          (fun j rj hfj hsj _ => hdue_at j rj hfj hsj) (fun j rj hfj hsj _ => hdue_at j rj hfj hsj)
          hrec_raw hspec.2.1
      obtain ⟨clockRel, clockAt, clockOnTime, clockReads, clockRows, clockNb, clockDue⟩ :=
        TcpLayerTopDataArrivePrep.tcpTopRel_clock_step_core_with now [] (by simp [tookBelow])
          (by simp [tookAbove]) (by simp [ups]) (by simp [downs]) hrel0 reads0 hrows0 nb0 due0
      have clockRel' := clockRel; rw [List.append_nil] at clockRel'
      have hstepEq := TcpLayerStepClock.step_clock_eq mem s now
      rw [hstep_s] at hstepEq
      have heffEq : effNow s now = eff := (Prod.mk.inj (ok_inj hstepEq)).1.symm
      have hsteppedEq : stepped s now = { s with clock := eff } := (Prod.mk.inj (ok_inj hstepEq)).2.symm
      have heq0s : TcpLayerTopHandshakeRowSpecs.TcpRowsEquiv mem s0 (stepped s now) := by
        rw [hsteppedEq]; exact heq0
      have sameRowsS : (stepped s now).rows = s.rows := by rw [hsteppedEq]
      have baseRel := TcpLayerTopHandshakeRowSpecs.tcpTopRel_of_rowsEquiv heq0s clockRel'
      have baseRowsPlus : RowsInvPlus mem laws config key cookieKey deviceMtu s0 cs0 (l ++ [.clockTick t]) :=
        TcpLayerTopHandshakeSynSentDuePlus.rowsInvPlus_of_rowsEquiv heq0s
          ⟨clockRows, recordsInv_of_rows_eq hrec0 sameRowsS⟩
      have baseNb := TcpLayerTopHandshakeSynRecvDue.notBeforeInv_of_rowsEquiv heq0s clockNb
      have baseDue := TcpLayerTopHandshakeSynRecvDue.dueInv_of_rowsEquiv heq0s clockDue
      have sameCount : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s0.rows =
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows :=
        heq0s.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (by rw [sameRowsS])
      have sameRow (j : Usize) : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s0.rows j =
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j :=
        (heq0s.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j).trans (by rw [sameRowsS])
      have baseFind : Tcp.find_for mem s0 net decoded.fields.source_port
          decoded.fields.destination_port = ok (some at_) :=
        TcpLayerTopDataTake.find_for_congr mem s s0 net _ _ sameCount sameRow _ hfind
      have baseSlot : SlotSome mem s0 at_ row := by
        simpa only [SlotSome, sameCount, sameRow] using hslot
      have baseOwed : s0.owed = s.owed ∧ s0.owed_len = s.owed_len :=
        ⟨heq0.1, heq0.2.2.1⟩
      have baseEff : effNow s0 eff = effNow s now := by
        have h2 := TcpLayerStepClock.step_clock_eq mem s0 eff
        rw [TcpLayerStepClock.step_clock_at_clock mem heq0.2.2.2.2.2.2.2.2.2.2.2.1] at h2
        rw [← (Prod.mk.inj (ok_inj h2)).1, heffEq]
      refine ⟨s0, eff,
        by simpa only [prelude, hce_val, Bool.false_eq_true, ↓reduceIte] using baseRel,
        by simpa only [prelude, hce_val, Bool.false_eq_true, ↓reduceIte] using clockReads,
        by simpa only [prelude, hce_val, Bool.false_eq_true, ↓reduceIte] using baseRowsPlus,
        by simpa only [prelude, hce_val, Bool.false_eq_true, ↓reduceIte] using baseNb,
        by simpa only [prelude, hce_val, Bool.false_eq_true, ↓reduceIte] using baseDue,
        baseFind, baseSlot, baseOwed, ⟨sameCount, sameRow⟩, baseEff,
        by simpa only [prelude, hce_val, Bool.false_eq_true, ↓reduceIte] using clockAt,
        by simpa only [prelude, hce_val, Bool.false_eq_true, ↓reduceIte] using clockOnTime,
        fun res final htake => ⟨final, ?_, TcpObsEq.refl mem final⟩⟩
      exact TcpLayerTopCloseArriveUntaken.arrive_ready_of_take_with_mtu mem s final now proto dg haddr hnet hbytes hsy hce_false
        (hroute res final (by simpa only [hce_val] using htake)) hunicast
  -- 2. Tick slot `at_` on `(start, startNow)` via `peerFin_due_tick_plus`.
  have hwakeStart : TcpEffect.tickWakeDue row (effNow start startNow) = true := by
    rw [effEq]; exact hdue
  obtain ⟨closed, after1, cT0, events1, cs1, hstep, htick, frame, curSlot, isClosed, stateOf,
      keptPlus, keptReads, keptRowsPlus, keptNb, keptDue, _, _, atTick, onTick⟩ :=
    peerFin_due_tick_plus startNow startRel startReads startRowsPlus startNb startDue startSlot hopen
      hwakeStart deferred
  let clockEvents1 : List (CallsEv Msg) :=
    if TcpLayerStepClock.clockAt startNow > start.clock then [.clockTick (TcpLayerStepClock.clockAt startNow).val]
    else []
  let fullEvents : List (CallsEv Msg) := prelude ++ (clockEvents1 ++ events1)
  have hnow1_t : (effNow start startNow).val = t := by
    rw [effEq]; exact TcpLayerTopTimersReset.effNow_eq_clock now hrel0.clock_inv
  have keptPlus' : TcpTopInvPlus mem laws config key cookieKey deviceMtu after1 (l ++ fullEvents) h := by
    simpa only [fullEvents, List.append_assoc] using keptPlus
  have keptReads' : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ fullEvents)) cs1 (tcpCookieTags cookieKey) := by
    simpa only [fullEvents, List.append_assoc] using keptReads
  have keptRowsPlus' : RowsInvPlus mem laws config key cookieKey deviceMtu after1 cs1 (l ++ fullEvents) := by
    simpa only [fullEvents, List.append_assoc] using keptRowsPlus
  have keptNb' : NotBeforeInv deviceMtu mem laws after1 cs1 (l ++ fullEvents) := by
    simpa only [fullEvents, List.append_assoc] using keptNb
  have keptDue' : DueInv deviceMtu mem laws after1 cs1 (l ++ fullEvents) := by
    simpa only [fullEvents, List.append_assoc] using keptDue
  have fullAt : r.At (effNow start startNow).val fullEvents := by
    intro ev0 hev0 at0 t0
    rcases List.mem_append.mp hev0 with hpre | htk
    · rw [hnow1_t]; exact startAt ev0 hpre at0 t0
    · exact atTick ev0 htk at0 t0
  have fullOnTime : OnTime r l fullEvents (effNow start startNow).val (effNow start startNow).val := by
    intro hrec_ok
    rw [hnow1_t] at hrec_ok ⊢
    have h1 := startOnTime hrec_ok
    have h2 := onTick (by rw [← hnow1_t] at h1; exact h1)
    rw [hnow1_t] at h2
    simpa only [fullEvents, List.append_assoc] using h2
  have startObserved : ∃ proto' dg' src' dst' decoded',
      b = .Upward (.Transport proto' dg') ∧
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg' = ok (src', dst') ∧
      network_of src' dst' = ok (some net) ∧
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg' = ok bytes ∧
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded') ∧
      syns_of dg' = ok sy ∧ syn_ignored decoded'.fields.flags sy net = ok false ∧
      Tcp.find_for mem start net decoded'.fields.source_port decoded'.fields.destination_port = ok (some at_) ∧
      SlotSome mem start at_ row ∧ TcpEffect.dgCe dg' = ce :=
    ⟨proto, dg, src, dst, decoded, rfl, haddr, hnet, hbytes, hdec, hsy, hign, startFind, startSlot, hce⟩
  have startTarget : TargetsRow mem start b at_ row hasFin :=
    ⟨proto, dg, src, dst, net, bytes, decoded, sy, rfl, haddr, hnet, hbytes, hdec, hsy, hign,
      startFind, startSlot, hfin⟩
  cases closed with
  | true =>
    have sFind_fn : ∀ proto' dg' src' dst' decoded',
        b = .Upward (.Transport proto' dg') →
        fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg' = ok (src', dst') →
        network_of src' dst' = ok (some net) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg' = ok bytes →
        fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded') →
        Tcp.find_for mem s net decoded'.fields.source_port decoded'.fields.destination_port = ok (some at_) := by
      intro p' d' s' t' dec' hb' ha' hn' hd' hdec'
      injection hb' with hu; injection hu with hp hd; subst hp; subst hd
      rw [hdec] at hdec'; injection (ok_inj hdec') with hdd; subst hdd
      exact hfind
    have sTarget : TargetsRow mem s b at_ row hasFin :=
      ⟨proto, dg, src, dst, net, bytes, decoded, sy, rfl, haddr, hnet, hbytes, hdec, hsy, hign,
        hfind, hslot, hfin⟩
    obtain ⟨-, sameRows, -, -, -, -⟩ :=
      TcpLayerTopTimersReset.step_clock_rel_with_reads startNow startRel startReads startRowsPlus.1 startNb startDue
    have steppedSlot : SlotSome mem (stepped start startNow) at_ row := by
      unfold SlotSome; rw [sameRows]; exact startSlot
    refine .inr ⟨effEq ▸ tickEnds_of_closed laws steppedSlot htick, ?_⟩
    exact arrive_open_tick_closed_plus (v6ev := TcpEffect.arrival_of_v6Device v6ev haddr hnet)
      hrel0 prepare offerRead hopen hunicast_fn sameOwedStart startFrame sFind_fn
      hslot reads0 rowsPlus0 sTarget startRel effEq startObserved startTarget publicRun hstep htick frame curSlot
      (isClosed.mp rfl) keptPlus' fullAt fullOnTime
      (rowsPlus0.finPast hslot) deferredControl
  | false =>
    -- 3. Kept tick: derive `cT0.now = now1`, `cT0.ends = row.ends`, and `rowTick cT0 now1 = ok cT0`.
    have notClosed : cT0.state ≠ .Closed := fun hc => Bool.false_ne_true (isClosed.mpr hc)
    have curState : cT0.state = row.state := stateOf.resolve_right notClosed
    have hopen1 : IsOpenDataState cT0.state := by rw [curState]; exact hopen
    have h4tA : HasFourTuple row.state := open_data_has_four_tuple hopen
    have h4t1 : HasFourTuple cT0.state := open_data_has_four_tuple hopen1
    let now1 : U64 := effNow start startNow
    have hstepped : stepped start startNow = { start with clock := now1 } := by
      unfold stepped now1 effNow; split_ifs <;> rfl
    have hclk0 : Tcp.step_clock mem start startNow = ok (now1, { start with clock := now1 }) := by
      rw [hstep, hstepped]
    have htick0 : Tcp.tick_row_for_take mem { start with clock := now1 } at_ now1 = ok (false, after1) := by
      rw [← hstepped]; exact htick
    have hfind0 : Tcp.find_for mem { start with clock := now1 } net
        decoded.fields.source_port decoded.fields.destination_port = ok (some at_) :=
      TcpLayerFindFor.find_for_same startFind rfl
    have hclk1 : after1.clock = now1 := frame.clock.trans (by rw [hstepped])
    have slotC : SlotSome mem (stepped start startNow) at_ row := by rw [hstepped]; exact startSlot
    obtain ⟨oC, backC, hreadC, hmutC⟩ := laws.rows.1 (stepped start startNow).rows at_
    obtain ⟨-, -, -, hrC⟩ := slotC
    rw [hrC] at hreadC; obtain rfl := ok_inj hreadC
    have hwfA := slotWf_of_rowsInv startRowsPlus.1 startSlot
    have a17 := (hwfA.connected h4tA).config_valid
    have a18 := (hwfA.connected h4tA).estimate_bounded
    have a26 := (hwfA.connected h4tA).congestion_wf
    have hnsA : ({ row with now := if now1 > row.now then now1 else row.now } : conn.Conn Bf Rn).incarnation.state
        ≠ .SynReceived := (open_data_state_ne hopen).2.2.2.1
    have hwakeA := startNb.timers_wake_eq at_ row startSlot
    have hleA : row.now.val ≤ now1.val := by
      have h1 : row.now.val ≤ start.clock.val := startRel.clock_inv.row_now_le at_ row startSlot
      have h2 : now1.val = max (Machines.callTime startNow) start.clock.val := effNow_val start startNow
      omega
    have hstepA : ({ row with now := if now1 > row.now then now1 else row.now } : conn.Conn Bf Rn).now.val
        ≤ now1.val := by
      show (if now1 > row.now then now1 else row.now).val ≤ now1.val
      by_cases hgt : now1 > row.now
      · simp only [hgt, ↓reduceIte]; exact Nat.le_refl _
      · simp only [hgt, ↓reduceIte]; exact hleA
    have finiteWake : row.timers.wake.val ≤ now1.val ∧ row.timers.wake.val < seq.FAR.val :=
      (TcpEffect.tickWakeDue_iff.mp hwakeStart).resolve_right (fun far =>
        Nat.lt_irrefl _ (far.1 ▸ (show now1.val < seq.FAR.val by
          rw [show now1 = effNow start startNow from rfl, effNow_val]
          exact startRel.clock_inv.call_max_lt_far startNow)))
    obtain ⟨cT, htc, -, -, -, -, -, -, -, -, -, hendsT, -, -⟩ :=
      TcpLayerTopDataTick.output_tick_spec (bufLaw laws) (runsLaw laws)
        ({ row with now := if now1 > row.now then now1 else row.now } : conn.Conn Bf Rn)
        now1 hnsA hwfA.send_ring hwfA.recv_ring a26.1 a17 a18
    have ⟨hnow1, hends1, hrowTick1, hrtoFar1⟩ :
        cT0.now = now1 ∧ cT0.ends = row.ends ∧
        TcpLayerTopDataGeneralRowWith.rowTick mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst cT0 now1 = ok cT0 ∧
        (now1 = seq.FAR → cT0.timers.retransmit = seq.FAR) := by
      have hrun : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row now1 cT := by
        unfold TickRun
        simp only [show ((row.timers.wake.val ≤ now1.val ∧ row.timers.wake.val < seq.FAR.val) ∨
          (now1 = seq.FAR ∧ row.incarnation.tw_at_far = true)) from Or.inl finiteWake, ↓reduceIte]
        exact htc
      have htickC := tick_row_for_take_spec mem (stepped start startNow) at_ now1 row cT backC hmutC hrun
      obtain ⟨-, hafter⟩ := Prod.mk.inj (ok_inj (htick.symm.trans htickC))
      obtain ⟨-, hrdC⟩ := laws.rows.2.1 (stepped start startNow).rows at_ row backC hmutC cT
      have hrow1 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after1.rows at_ = ok (some cT) := by
        rw [hafter]
        show mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (backC (some cT)) at_ = ok (some cT)
        rw [hrdC]; simp
      have hcur : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after1.rows at_ = ok (some cT0) := by
        obtain ⟨_, _, _, hr⟩ := curSlot; exact hr
      rw [hrow1] at hcur; obtain rfl := Option.some.inj (ok_inj hcur)
      have premA : TcpLayerTopCloseArriveClosingTick.TickPremises row :=
        TcpLayerTopTimersTickCloseRow.tick_premises
          (slotInv_of_invs startRel.clock_inv startRel.host_queue startRowsPlus.1 startNb startDue startSlot) h4tA
      have prem1 : TcpLayerTopCloseArriveClosingTick.TickPremises cT :=
        TcpLayerTopTimersTickCloseRow.tick_premises
          (slotInv_of_invs keptPlus'.toRel.clock_inv keptPlus'.toRel.host_queue keptRowsPlus'.1 keptNb' keptDue' curSlot) h4t1
      obtain ⟨hnow1', hset1, hka1⟩ := TcpLayerTopDataArriveDueKeep.tick_settles_open
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        ({ row with now := if now1 > row.now then now1 else row.now } : conn.Conn Bf Rn)
        cT now1 premA hopen hstepA hwakeA finiteWake htc curState
      have hfixed := TcpLayerTopDataArriveDueKeep.tick_fixed_open
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        cT now1 prem1 hopen1 hnow1' hset1 hka1
      exact ⟨hnow1', hendsT, TcpLayerTopDataCloseDueCompose.rowTick_of_tickRun_fixed
        _ _ _ _ cT now1 hnow1' hfixed, fun hn => far_of_not_reached hn hset1.2.2.2.1⟩
    -- 4. Establish `arrive_row_with` and `arrive_open_general_with` totality on `cT0`.
    obtain ⟨_, hlen_max, _, h4do, _⟩ := decode_received_ok_hdr_facts hdec
    obtain ⟨sg, hseg, -, -, hseg_fl, -, -, hseg_at, hseg_text, -⟩ :=
      TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes h4do
    have hign_seg : syn_ignored sg.flags sy net = ok false := by rw [hseg_fl]; exact hign
    have hwf1 := slotWf_of_rowsInv keptRowsPlus'.1 curSlot
    have hsound1 := keptRowsPlus'.1.cold_mask_sound _ _ curSlot
    obtain ⟨inc1, hlast1, hmatch1, _⟩ := ((keptRowsPlus'.1.slot_wf at_ cT0 curSlot).connected h4t1).matched
    have hst6 := open_data_state6 (st := cT0.state) hopen1
    have hco1 : TcpLayerTopDataGeneralEnvTrace.CrossingOffers cT0 inc1.agreed inc1.proto :=
      hmatch1.crossing_offers h4t1
    obtain ⟨rs1, env1⟩ := TcpLayerTopDataGeneralEnv.openEnv_of_slot keptRowsPlus'.1 curSlot hst6 hmatch1
      (TcpLayerTopDataGeneralEnvTrace.envTrace_of_slot_of_crossingOffers keptRowsPlus'.1 keptReads'
        curSlot hst6 hlast1 hmatch1 hco1)
      (by rw [hnow1, show now1.val = _ from effNow_val start startNow]
          exact startRel.clock_inv.call_max_lt_far startNow)
      (TcpLayerTopTimersWaits.probe_owed_late_of_slot keptPlus'.toRel.clock_inv keptReads' keptRowsPlus'.1 keptDue' curSlot hst6
        hlast1 hmatch1 (by rw [hclk1, hnow1]))
    have hsyn_est1 := TcpLayerTopDataGeneralPredictedStep.syn_acked_of_rows keptRowsPlus'.1 curSlot
    have hcT0_now_eq : ({ cT0 with now := now1 } : conn.Conn Bf Rn) = cT0 := by
      cases cT0; subst hnow1; rfl
    have hrow_arr := TcpLayerTopDataGeneralRowWith.arrive_row_with_open_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      cT0 cT0 after1.key (micros := after1.micros) decoded sg bytes net decoded.fields.source_port
      decoded.fields.destination_port ce (TcpEffect.rowSynOffer cT0 sg) now1 hrowTick1
      (open_data_open_with_state hopen1)
    obtain ⟨final, hopen_with, hrun⟩ :=
      arrive_open_with_open_data_reduce_and_total cT0 decoded sg bytes ce now1
        hopen1 (by rw [hcT0_now_eq]; exact hwf1) (by rw [hcT0_now_eq]; exact hsound1)
        (by rw [hcT0_now_eq]; exact env1) (by rw [hcT0_now_eq]; exact hsyn_est1)
        (by omega) (by omega)
    rw [hcT0_now_eq] at hopen_with
    have harr : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst cT0 after1.key after1.micros decoded sg bytes net
        decoded.fields.source_port decoded.fields.destination_port ce
        (TcpEffect.rowSynOffer cT0 sg) now1 =
          ok (.None, TcpEffect.waitedRow final) := by
      rw [hrow_arr, hopen_with, TcpEffect.thenWaits_ok]
    have hrun_cT0 : arrive.Conn.arrive_open_general_with
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        cT0 sg bytes (runSack cT0 decoded sg (dgCeBit dg))
        (runSackLen cT0 decoded sg (dgCeBit dg))
        (if sackUsed cT0 decoded sg (dgCeBit dg) then dgCeBit dg else false) =
          ok (arrive.Reply.None, final) := by
      simpa only [TcpLayerTopCloseArriveClosingGo.CloseRun, hcT0_now_eq, ce] using hrun
    -- 5. Run unified classified open-data step on `(after1, cT0)`.
    obtain ⟨hdp_eq, hsp_eq, hnet_m⟩ := find_for_conn_ends mem start net decoded.fields.source_port
      decoded.fields.destination_port at_ row startFind startSlot h4tA
    rw [← hends1] at hdp_eq hsp_eq hnet_m
    obtain ⟨rows_final, es, hcnt_f, hat_f, hother_f, hst_disj, hRel', hAt', hOT', hStep'⟩ :=
      openData_classified_step_records (hasFin := hasFin) now1 b keptPlus'.toRel keptReads'
        keptRowsPlus'.1 keptNb' keptDue' keptRowsPlus'.2 curSlot hopen1 hclk1 hnow1 hrtoFar1 rfl
        haddr hnet hbytes hdec hseg hsy hign hunicast hdp_eq hsp_eq hnet_m hfin hrun_cT0
        quietGo peerFinGo @goRecords
    -- 6. Execute `Tcp.take_general` after kept tick, compose via `publicRun` + `taken_after_events`.
    have ⟨rows_take, htake, hcount_t, hrow_t, hother_t⟩ :
        ∃ rows_take,
          Tcp.take_general mem start net bytes sy ce startNow = ok (.Row at_, { after1 with
            rows := rows_take
            reports_owed := final.reports.pending || after1.reports_owed }) ∧
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows_take =
            mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count after1.rows ∧
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_take at_ = ok (some (TcpEffect.waitedRow final)) ∧
          (∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_take j =
            mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after1.rows j) := by
      rcases hst_disj with hcl | hlive
      · exact take_general_open_after_kept_tick_closed mem laws start net bytes sy ce startNow now1
          hdec hseg hign_seg hfind0 hclk0 htick0 curSlot hopen1 harr hcl
      · exact take_general_open_after_kept_tick_row mem laws start net bytes sy ce startNow now1
          hdec hseg hign_seg hfind0 hclk0 htick0 curSlot hopen1 harr hlive
    let afterP : Tcp M Bf Rn Rw Ow := { after1 with
      rows := rows_take
      reports_owed := final.reports.pending || after1.reports_owed }
    let s' : Tcp M Bf Rn Rw Ow := { after1 with
      rows := rows_final
      reports_owed := final.reports.pending || after1.reports_owed }
    have hobs' : TcpObsEq mem afterP s' := by
      refine ⟨rfl, hcount_t.trans hcnt_f.symm, fun j => ?_⟩
      by_cases hj : j = at_
      · subst hj; rw [hrow_t, hat_f]
      · rw [hother_t j hj, hother_f j hj]
    have htakeMtu : Tcp.take_general_with_mtu mem start net bytes sy ce startNow deviceMtu =
        ok (.Row at_, afterP) :=
      -- The tick kept the open data row `cT0` (neither LISTEN nor TIME-WAIT), and its arrival
      -- reads no MTU (`arrive_row_with_mtu_open_spec`): the run at MTU 0 is the run at `deviceMtu`.
      TcpLayerTakeGeneral.of_run_with_mtu mem
        (TcpLayerArriveSynMtu.run_row_kept laws
          (fun eff s1 decoded' sg' hc hd _ => by
            rw [hclk0] at hc
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hc)
            rw [hdec] at hd
            have hdd : decoded = decoded' := by cases Result.ok_injective hd; rfl
            subst hdd
            refine ⟨at_, hfind0, fun b s2 ht => ?_⟩
            rw [htick0] at ht
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj ht)
            obtain ⟨-, -, -, hread⟩ := curSlot
            have hne := open_data_state_ne hopen1
            refine ⟨rfl, cT0, hread, hne.2.2.1, hne.2.1, ?_⟩
            intro k _ d sg2 by2 nw sp dp c tw m m'
            rw [TcpLayerTopDataGeneralRowWith.arrive_row_with_mtu_open_spec _ _ _ _ cT0 cT0 k d sg2
                by2 nw sp dp c tw now1 m hrowTick1 (open_data_open_with_state hopen1),
              TcpLayerTopDataGeneralRowWith.arrive_row_with_mtu_open_spec _ _ _ _ cT0 cT0 k d sg2
                by2 nw sp dp c tw now1 m' hrowTick1 (open_data_open_with_state hopen1)])
          (TcpLayerTakeGeneral.to_run mem htake))
    obtain ⟨sf, arrived, obsSf⟩ := publicRun _ afterP htakeMtu
    have obsTotal :=
      tcpObsEq_trans obsSf hobs'
    have hplusS' : TcpTopInvPlus mem laws config key cookieKey deviceMtu s' ((l ++ fullEvents) ++ es)
        (h ++ .below b :: answer .Done) :=
      TcpTopInvPlus.of_step hRel' hStep' keptRowsPlus'.2
    have synced : TcpEffect.Synchronized row.incarnation.state := by
      cases state : row.incarnation.state <;> simp [TcpEffect.Synchronized, conn.Conn.state, state, IsOpenDataState] at hopen ⊢
    have stayed := (TcpLayerTopJoin.RowsKept.refl s).of_arrive_ready (laws := laws) arrived
    obtain ⟨final, events, finished, related, timed, onTime⟩ :=
      taken_after_events now now1 b hnow1_t fullAt fullOnTime arrived obsTotal hplusS' hAt' hOT'
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj (finished.symm.trans arrived))
    refine .inl ⟨_, events, arrived, ⟨related, ?_⟩, timed, onTime⟩
    exact TcpLayerTopJoin.RetiresWaits.of_synchronized_slot hslot synced stayed fun j other =>
      (obsTotal.2.2 j).trans ((hother_f j other).trans
        ((frame.other j other).trans (by rw [hstepped]; exact startFrame.2 j)))

#print axioms openData_due_arrive_plus

end TcpLayerTopRowsInvPlusArriveOpenData
