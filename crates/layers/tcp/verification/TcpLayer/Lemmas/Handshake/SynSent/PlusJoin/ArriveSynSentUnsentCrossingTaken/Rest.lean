import TcpLayer.Lemmas.Handshake.Arrive.Base.CeRoute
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
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Arrive.RecoveryAckedFrame
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Facts
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeWithCePhase3ToGeneralReceived
import TcpLayer.Lemmas.Data.General.Defs
import TcpLayer.Lemmas.Data.General.Go.Take.ConnectionPortsOkSnocRx
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Proc.Row
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.PhaseSelect.Plus
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Data.Take.FindForCongr
import TcpLayer.Lemmas.Data.User.Helpers.RetransRtoSnocDataUser
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynSpec
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.AcceptSynShiftOn
import TcpLayer.Lemmas.Handshake.PreEstRxTrace.ValidTraceUntimedSnocRx
import TcpLayer.Lemmas.Handshake.SynSent.Agreed
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Event.Common
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Event.Trace
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Arrive.CrossingHostReads
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Compose.CrossingShiftNative
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Compose.SelectedCrossingAwaitedReads
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Compose.SelectedCrossingRecovery
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Fields.CrossingHrest
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Fields.CrossingOurFinSeqNone
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Recv
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Row
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Row.Ok.CrossingHrow
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Row.Ok.CrossingProbeAt
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Step
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Sync.CrossingRetransSync
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Sync.CrossingSyncNative
import TcpLayer.Lemmas.Handshake.SynSent.Est.Facts.SynAckOfferedRowFacts
import TcpLayer.Lemmas.Handshake.SynSent.Est.Fields.SynAckAgreedSackSync
import TcpLayer.Lemmas.Handshake.SynSent.Est.Fields.SynAckRxUrgentFloor
import TcpLayer.Lemmas.Handshake.SynSent.Est.NoProc
import TcpLayer.Lemmas.Handshake.SynSent.Est.PreLog
import TcpLayer.Lemmas.Handshake.SynSent.Owed
import TcpLayer.Lemmas.Handshake.SynSent.PlusJoin.CrossingRowReadsUnsent
import TcpLayer.Lemmas.Handshake.SynSent.PlusJoin.SeatUnsentSynSentOnBase
import TcpLayer.Lemmas.Handshake.SynSent.PlusJoin.SlotInvSeatSynIssUnsentSynSent
import TcpLayer.Lemmas.Handshake.SynSent.PlusJoin.SynSentDeferredRetryWaitingFields
import TcpLayer.Lemmas.Handshake.SynSent.PlusJoin.SynSentUnsentIdleFar
import TcpLayer.Lemmas.Handshake.SynSent.SynTrace
import TcpLayer.Lemmas.Handshake.SynSent.ZeroMss
import TcpLayer.Lemmas.Recoverable.Tags
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Edge.Unsent
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynSentSteps.SynSentCrossingStepRecords
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Newest
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.Closed.ClosuresKeptOne
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Timers.OfferRow.Inputs
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Retry
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Frame.SmssLeSendMss

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopHandshakeSynSentFolded
open TcpLayerStepClock (effNow)
open TcpLayerTopRowsInvPlus
open TcpLayerArrive (ok_inj)
open TcpLayerTopHandshakeArriveBase (netOf)
open TcpLayerTopDataGeneralDefs (TcpObsEq)
open TcpLayerTopHandshakeSynSentDropStep (SynSentDropGuard)
open TcpLayerTopHandshakeSynRecvArmRstItem (rstStamp rstMore tx_tos_rst_spec owedItem_replyRst)
open TcpLayerTopHandshakeSynRecvRstObs (rstHeld rstHeld_ok)
open TcpLayerTopHandshakeSpecs (step_noop_event_with)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopHandshakeSynSentPlusJoin

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}


namespace ArriveSynSentUnsentCrossingInternal

theorem crossing_hrest_unsent {Bf Rn Secret : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {l l' : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn}
    {inc : Inc Msg} {a' : Agreed} {x : Rx} {m : RecvMore}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hst : row.state = .SynSent)
    (huna0 : row.send.una = row.send.iss) (hmax0 : row.send.max = row.send.iss)
    (hst' : row'.state = .SynReceived)
    (hnp : TcpLayerTopHandshakeSynSentAgreedBase.NoProc inc.proto)
    (hnoSyns : ourSyns inc.proto = [])
    (hfin : ourFinSeq inc.proto = none)
    (hph0 : phase inc.agreed inc.proto = .start)
    (hopenCall : (entries inc.log).any Entry.openCall = true)
    (hact : x.d.action = .process) (answered : x.replyWithheld = false)
    (hackf : x.seg.header.flags.ack = false)
    (_hrstf : x.seg.header.flags.rst = false)
    (hsyn : x.seg.isSyn = true)
    (hinit : x.seg.isInitialSyn = true) (hq : x.d.queued = [])
    (hrcv : receiveState a' (inc.proto ++ [.received x]) =
      some { next := x.seg.header.seq + 1, queued := x.d.queued, fin := none, finDone := false })
    (howed0 : owedReplies inc.agreed inc.proto = [])
    (hsa0 : sentAcks inc.agreed inc.proto = [])
    (hrs : receivedStream (entries inc.log) = [])
    (hnoCong : ∀ j, congestionNow ((entries inc.log).take j) = none)
    (hpass : passiveOpen (inc.proto ++ [.received x]) = false)
    (hreo : reopenedLog (inc.proto ++ [.received x]) = false)
    (hstart : inc.start = .fresh ∨ inc.start = .listen)
    (hup0 : rcvUpOffset a' (inc.proto ++ [.received x]) = none)
    (hv : ValidTraceUntimed cfgOf secret net tolPpm a' (inc.proto ++ [.received x]))
    (hno : NoPendingEndpointObligations tcpEndpointConfig a' (entries inc.log ++ [.received x m])
      inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt))
    (low : row'.send.edge.val ≤ 4294967296) (narrow : row'.send.taken.val ≤ 65535)
    (hiss : row'.send.iss = row.send.iss) (huna : row'.send.una = row.send.una)
    (hmx : row'.send.max = row.send.max) (hfinr : row'.send.fin = row.send.fin)
    (hbuf : row'.send_buffer = row.send_buffer) (hnext : row'.send.next = row'.send.iss)
    (hirs : x.seg.header.seq = UInt32.ofNat row'.recv.irs.val)
    (hrnext : row'.recv.next.val = row'.recv.irs.val + 1)
    (hurg : row'.recv.urgent = row'.recv.next)
    (hrfin : row'.recv.fin = false) (hkf : keptPeerFin row' = none)
    (hefar : row'.recv_cold.early_fin = seq.FAR)
    (hlen0 : row'.recv_buffer.len = 0#usize) (hearly : row'.early.len = 0#usize)
    (hsig : row'.recv_cold.urgent_signaled = false)
    (hunack : row'.recv.unacknowledged = 0#u8) (hackt : row'.timers.ack = seq.FAR)
    (hhas : row'.has_rx_ack_window = row.has_rx_ack_window)
    (hlast : row'.last_rx_ack_window = row.last_rx_ack_window)
    (hrt : row'.timers.retransmit = row.timers.retransmit) (hrtt : row'.rtt = row.rtt)
    (hmss : row'.agreed.receive_mss = TcpEffect.deviceMss row'.ends.network deviceMtu)
    (hopen : row'.opened = conn.Opened.Active) (htw : row'.reopen.from_tw = false)
    (hsettled : row'.send_cold.crossing = .Settled)
    (hecn : row'.agreed.ecn = .On → x.seg.isEcnSetupSyn = true)
    (hscale : row'.agreed.scaling = conn.Scaling.On ↔ x.seg.wsValues.isEmpty = false)
    (hshift : row'.agreed.scaling = conn.Scaling.On →
      ∃ sc ∈ x.seg.wsValues, row'.agreed.send_shift.val = effectiveShift sc)
    (hts : row'.agreed.stamps = conn.Stamps.On → x.seg.tsValues ≠ [])
    (hsack : row'.agreed.sack = conn.Sack.On ↔ x.seg.hasSackPermitted = true)
    (hrepair : row'.congestion.repair = .Sack → row'.agreed.sack = .On)
    (hsm : row'.agreed.send_mss.val ≤
      min a'.sendMss (TcpEffect.deviceMss row'.ends.network deviceMtu).val -
        (match row'.agreed.stamps with | .On => 12 | .Off => 0))
    (hsendPos : row'.agreed.send_mss ≠ 0#u64)
    (hcmss : row'.congestion.mss = row'.agreed.send_mss)
    (hr : a'.rcvShift = row'.agreed.receive_shift.val)
    (hsd : a'.sndShift = row'.agreed.send_shift.val)
    (htsok : a'.tsOk = (match row'.agreed.stamps with | .On => true | .Off => false))
    (hpaws : a'.pawsEnabled = true)
    (hTs : TcpLayerTopFrame.Fld.ts_sync.holds deviceMtu lwB lwE l' nm row'
      (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a' x m))
    (hEcn : TcpLayerTopFrame.Fld.ecn_sync.holds deviceMtu lwB lwE l' nm row'
      (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a' x m))
    (hAlive : TcpLayerTopFrame.Fld.alive_sync.holds deviceMtu lwB lwE l' nm row'
      (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a' x m))
    (hKarn : TcpLayerTopFrame.Fld.karn_sync.holds deviceMtu lwB lwE l' nm row'
      (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a' x m))
    (hoffer : TcpLayerUser.connSynTimestampOffer row' = TcpLayerUser.connSynTimestampOffer row)
    (hmw : peerWindow x.seg 0 = row'.send.max_window.val)
    (hwl1 : row'.send.wl1 = row'.recv.irs)
    (hwl2 : UInt32.ofNat row'.send.wl2.val = x.seg.header.ack)
    (hstampsX : (match row'.agreed.stamps with | .On => true | .Off => false) =
      (tsOfferSetting inc.agreed (entries inc.log) inc.start.isReopened &&
        !x.seg.tsValues.isEmpty))
    (hprobeAt : row'.retrans.probe_at = row.retrans.probe_at) :
    ∀ f ∈ TcpLayerTopHandshakeSynSentCrossingRowOk.crossingNeeds,
      f.holds deviceMtu lwB lwE l' nm row'
        (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a' x m) := by
  have hnoSyns' : ourSyns (inc.proto ++ [.received x]) = [] := by
    rw [TcpLayerTopDataRfcRx.ourSyns_snoc_received, hnoSyns]
  have hnest : established a' (inc.proto ++ [.received x]) = false := by
    have hsa := sndState_synAcked_false_of_ourSyns_nil a' _ hnoSyns'
    simp [established, hsa]
  have hps' := TcpLayerTopHandshakeSynSentCrossingFields.peerSyn_snoc_crossing hnp hsyn hact
  have hfin' : ourFinSeq (inc.proto ++ [.received x]) = none := by
    unfold ourFinSeq
    rw [TcpLayerTopHandshakePreEstRxTrace.txs_snoc_rx]
    exact hfin
  have hph' : phase a' (inc.proto ++ [.received x]) = .synReceived := by
    unfold phase
    rw [hnest, hps']
    simp [hfin']
  have hpass' : passiveOpen
      (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a' x m).proto = false := by
    rw [TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_proto]; exact hpass
  have hupv : row'.recv.urgent.val = row'.recv.irs.val + 1 := by rw [hurg]; exact hrnext
  have hmaxEqIss' : row'.send.max = row'.send.iss := by rw [hmx, hmax0, hiss]
  have hunaEqMax' : row'.send.una = row'.send.max := by rw [huna, huna0, hmx, hmax0]
  intro f hf
  rw [TcpLayerTopHandshakeSynSentCrossingRowOk.crossingNeeds_eq] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact TcpLayerTopHandshakeSynSentCrossingFields.crossing_no_owed_rst hm hnp hact
  · exact TcpLayerTopHandshakeSynSentCrossingFields.crossing_no_pending_obl hno
  · simp only [TcpLayerTopFrame.Fld.holds,
      crossingInc_agreed,
      TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_proto]
    rw [hph']; unfold rowPhase; rw [hst']
  · exact (TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_syn_recv_fields hopen htw hpass'
      hstart).1
  · exact (TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_syn_recv_fields hopen htw hpass'
      hstart).2.1
  · exact TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_syn_recv_reopen_log htw
      (by rw [TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_proto]; exact hreo)
  · exact (TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_syn_recv_fields hopen htw hpass'
      hstart).2.2.1
  · exact (TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_syn_recv_fields hopen htw hpass'
      hstart).2.2.2
  · exact TcpLayerTopHandshakeSynSentCrossingFields.crossing_agreed_scaling_sync hnp hact hsyn hscale hshift hts
  · exact TcpLayerTopHandshakeSynSentCrossingFields.crossing_agreed_sack_sync hm hst hnp hact hsyn
      hsack
  · exact fun _ => hrepair
  · simp only [TcpLayerTopFrame.Fld.holds]
    intro _
    refine ⟨?_, fun hs => by rw [hst'] at hs; cases hs⟩
    have hproj : proj (entries (TcpLayerTopHandshakeSynSentCrossingStep.crossingInc inc a' x m).log) =
        inc.proto ++ [.received x] :=
      TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_proto inc a' x m
    have hend0 : ended inc.proto = false := hm.not_ended
    unfold connectionLive
    have hrx : ([Entry.received x m] : List (Entry Msg)).any Entry.openCall = false := by
      simp [Entry.openCall]
    rw [hproj, TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_entries,
      crossingInc_agreed,
      crossingInc_start,
      List.any_append, hopenCall, hrx, Bool.true_or,
      TcpLayerTopHandshakePreEstRxTrace.ended_snoc_rx, hact]
    simp [hend0]
  · simp only [TcpLayerTopFrame.Fld.holds]
    intro _ hlt; rw [hmaxEqIss'] at hlt; exact (Nat.lt_irrefl _ hlt).elim
  · simp only [TcpLayerTopFrame.Fld.holds, crossingInc_agreed,
      TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_proto]
    exact fun _ _ => .of_no_syn hnoSyns' low (narrow.trans (by decide)) (by rw [huna, huna0, hiss])
  · simp only [TcpLayerTopFrame.Fld.holds,
      TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_proto]
    intro _ _
    have hpsx := TcpLayerTopHandshakeSynSentCrossingFields.peerSyn_snoc_crossing hnp hsyn hact
    refine ⟨hnoSyns', ?_, ?_⟩
    · rw [hpsx]
      exact hmw.symm
    · -- the peer's SYN taken in SYN-SENT (an active open, `hpass`): WL1 = IRS and WL2 =
      -- the SYN's SEG.ACK (native arrive.rs SYN-SENT -> SYN-RECEIVED), its SEQ is IRS
      have hact_open : x.d.activeOpen = true := by
        have h := hpass
        rw [passiveOpen, hpsx] at h
        simpa using h
      intro p hp _
      rw [hpsx] at hp
      obtain rfl := Option.some.inj hp
      refine ⟨hwl1, ?_, hirs⟩
      rw [hwl2]
      unfold initialWl2
      rw [hact_open]
      rfl
  · exact TcpLayerTopHandshakeSynSentCrossingFields.crossing_rcv_sync hnp hrcv hq hsa0 hirs
      hrnext hrfin hkf
  · exact TcpLayerTopHandshakeSynSentCrossingFields.crossing_rx_ack_window_sync hm hst hackf hhas hlast
  · exact TcpLayerTopHandshakeSynSentCrossingFields.crossing_rx_urgent_sync hup0 hsig (by omega)
  · simp only [TcpLayerTopFrame.Fld.holds,
      crossingInc_agreed,
      TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_proto]
    intro _ _
    exact ⟨hsm, hr, hsd, htsok, hpaws, fun he => by rw [hnest] at he; cases he⟩
  · exact hTs
  · simp only [TcpLayerTopFrame.Fld.holds,
      crossingInc_agreed,
      TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_proto]
    intro _ he; rw [hnest] at he; cases he
  · exact hEcn
  · simp only [TcpLayerTopFrame.Fld.holds]
    intro _ r hr0
    rw [crossingInc_agreed,
      TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_proto,
      TcpLayerTopHandshakeSynSentEstFields.owedReplies_synAck hnp hact, howed0] at hr0
    have hphA : phase a' inc.proto = .start := by
      rw [← TcpLayerTopHandshakeSynSentAgreedEventCommon.phase_agreed inc.agreed a' hnp, hph0]
    cases hd : demandedReply a' inc.proto x with
    | none => rw [hd] at hr0; cases hr0
    | some q =>
      rw [hd] at hr0
      simp only [List.nil_append, List.mem_singleton] at hr0
      subst hr0
      unfold demandedReply at hd
      rw [hact, hphA] at hd
      cases hd
      exact Or.inr (Or.inr ⟨rfl, hnext⟩)
  · exact TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_receive_mss_ok hmss
  · exact TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_device_mss_sync hsm hsendPos
  · exact TcpLayerTopFrame.smss_le_send_mss_of_eq hcmss
  · exact TcpLayerTopHandshakeSynSentCrossingFields.crossing_syn_ack_peer_sync hnp hsyn hact
      (by rw [hrnext, TcpLayerTopHandshakeSynSentEstFields.ofNat_succ, hirs])
  · exact TcpLayerTopHandshakeSynSentCrossingFields.crossing_ecn_setup_syn_ack hnp hinit hact hecn
  · exact hAlive
  · exact TcpLayerTopHandshakeSynSentCrossingFields.crossing_ack_allowance_sync hunack answered
  · exact TcpLayerTopHandshakeSynSentCrossingFields.crossing_ack_owed_read answered
  · exact TcpLayerTopHandshakeSynSentCrossingFields.crossing_ack_timer_unacked hackt
  · simp only [TcpLayerTopFrame.Fld.holds]
    intro _ hlt; rw [hunaEqMax'] at hlt; exact (Nat.lt_irrefl _ hlt).elim
  · have hfar := TcpLayerTopFrame.probeAt_presync_far hm.probe_at_sync (Or.inl hst)
    exact TcpLayerTopFrame.probeAt_far (hprobeAt.trans hfar) (fun _ _ => by
      rw [crossingInc_agreed, TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_proto]
      exact TcpLayerTopInv.probeLatched_snoc_received_of_false _ _ _
        (TcpLayerTopInv.probeLatched_eq_false_of_not_synAcked _ _
          (TcpLayerTopHandshakeSynSentEstFields.wnd_synAcked_noProc _ _ hnp).2))
  · exact TcpLayerTopHandshakeSynSentCrossingFields.crossing_rto_sync hm hst hnp hnest hrtt
  · exact TcpLayerTopHandshakeSynSentCrossingFields.crossing_retrans_timer_ge_lastSend hm hst hnp
      hrt huna hmx hnest
  · simp only [TcpLayerTopFrame.Fld.holds,
      crossingInc_agreed,
      TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_proto]
    intro _ he; rw [hnest] at he; cases he
  · exact hKarn
  · simp only [TcpLayerTopFrame.Fld.holds,
      crossingInc_agreed,
      TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_proto]
    intro _ y hy hlt
    have hts : textStart row' = row'.send.iss.val + 1 := by
      unfold textStart
      rw [hunaEqMax', hmaxEqIss']
      exact Nat.max_eq_right (Nat.le_succ _)
    have hissNone : (sndState a' (inc.proto ++ [.received x])).iss = none :=
      TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil a' _ hnoSyns'
    have hfalse : sentBefore a' (inc.proto ++ [.received x]) (UInt32.ofNat y) = false :=
      TcpLayerTopDataUserHelpers.sentBefore_false_of_ge_max hv
        (una := row'.send.una.val) (max := row'.send.max.val)
        (Or.inl hissNone)
        (by rw [hmaxEqIss']; omega)
        (by
          have h1 := Nat.lt_of_lt_of_le hlt (Nat.min_le_right _ _)
          rw [hunaEqMax'] at h1
          omega)
    rw [hfalse]
    have hge : row'.send.max.val ≤ y := by rw [hmaxEqIss']; omega
    simp only [Bool.false_eq, decide_eq_false_iff_not, Nat.not_lt]
    exact hge
  · exact TcpLayerTopHandshakeSynSentCrossingFields.crossing_written_eq hm hst hnp hiss huna hmx hbuf
  · exact TcpLayerTopHandshakeSynSentCrossingFields.crossing_send_buf_bytes hm hst hiss huna hfinr hbuf
  · exact TcpLayerTopHandshakeSynSentCrossingFields.crossing_recv_buf_bytes
      (TcpLayerTopHandshakeSynSentCrossingFields.rcvdData_crossing hnp hrcv) hrs hlen0 hrfin
      hrnext hsig
  · exact TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_recv_early_bytes hearly
  · exact TcpLayerTopHandshakeSynSentCrossingRowOk.crossing_early_above_next hearly
  · exact TcpLayerTopHandshakeSynSentCrossingFields.crossing_kept_fin_backed hkf
  · exact TcpLayerTopHandshakeSynSentCrossingFields.crossing_rx_urgent_floor hup0 (by omega)
  · simp only [TcpLayerTopFrame.Fld.holds,
      TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_proto]
    intro _ _ hcr
    unfold crossingSyns at hcr
    rw [hnoSyns'] at hcr
    simp at hcr
  · exact TcpLayerTopHandshakeSynSentCrossingFields.crossing_syn_recv_crossing_offer hm hst
      (Or.inr hsettled) hoffer
  · exact fun _ _ => Or.inl hefar
  · exact TcpLayerTopHandshakeSynSentCrossingFields.crossing_syn_unacked_syn_acks hnp hact hinit hv
  · exact TcpLayerTopInv.syn_ack_ts_stamps_of_synSent hm hst (by rw [TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_proto, TcpLayerTopHandshakePreEstRxTrace.ourSyns_snoc_rx])
  · intro _ _ _ _ syn hpi
    rw [TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_proto] at hpi
    have hnone : peerInitialSyn inc.proto = none := by
      unfold peerInitialSyn
      rw [Option.map_eq_none_iff, List.find?_eq_none]
      intro r hr
      simp [hnp r hr]
    rw [peerInitialSyn_append, hnone] at hpi
    simp [peerInitialSyn, rxs, Event.rx?, hinit, hact] at hpi
    subst hpi
    refine ⟨entries inc.log, .received x m, ?_, ?_⟩
    · rw [TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_entries]
      refine synTaken_find_snoc_of_noProc ?_ (by simp [synTakenPe, hinit, hact])
      intro y hy
      exact hnp y (List.mem_filterMap.mpr ⟨_, hy, rfl⟩)
    · exact hstampsX
  · exact TcpLayerTopHandshakeSynSentCrossingFields.crossing_unacked_rx_le hnp hrcv hst'
  · show StreamClosed deviceMtu _ _ _
    rw [TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_entries]
    exact StreamClosed.noCong_snoc hnoCong
      (fun h => by unfold twLive at h; simp only [show proj (entries inc.log) = inc.proto from rfl, TcpLayerTopHandshakeSynSentAgreedEventCommon.timeWait_false _ hnp, Bool.false_and] at h; cases h)
      (TcpLayerTopHandshakeSynSentAgreedEventCommon.established_false _ hnp)
  · exact TcpLayerTopSackNewest.earlyLastNewest_of_len_zero (by rw [hearly]; rfl)
  · intro hft' _ _ hp
    have ha := (hAlive hft').1
    rw [crossingInc_agreed,
      TcpLayerTopHandshakeSynSentCrossingStep.crossingInc_proto,
      TcpLayerTopHandshakeSynSentEstFields.keepAlivesUnanswered_snoc_proc _ _ _ hact] at ha
    omega


end ArriveSynSentUnsentCrossingInternal

end TcpLayerTopHandshakeSynSentPlusJoin
