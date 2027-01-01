import TcpLayer.Lemmas.Close.Arrive.Fin.LastAckUnacked
import TcpLayer.Lemmas.Data.General.Rx.PacedChallenge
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
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.ArriveRfc
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Closing.Arms.LastAckClosedRunChecks
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.CloseRun
import TcpLayer.Lemmas.Close.Arrive.Closing.LastAck.DecodeReceivedSegFacts
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.Fin.AckRfc
import TcpLayer.Lemmas.Close.Arrive.LastAck.Burst
import TcpLayer.Lemmas.Close.Arrive.LastAck.FinLog.FinAckedLogOfRecvOk
import TcpLayer.Lemmas.Close.Arrive.LastAck.FinLog.RepOfDecodeReceived
import TcpLayer.Lemmas.Close.Arrive.LastAck.Finish.ClosedAction
import TcpLayer.Lemmas.Close.Arrive.LastAck.Row
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Close.Arrive.PeerFin.PeerFinGoStep
import TcpLayer.Lemmas.Close.Arrive.Total
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaInnerTimerFrame
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakePhase3
import TcpLayer.Lemmas.Close.Frame
import TcpLayer.Lemmas.Close.Helpers.SlotWfOtherSlot
import TcpLayer.Lemmas.Data.Arrive.Ack.ArriveResetCheckSyncSpec
import TcpLayer.Lemmas.Data.Arrive.Core.ArriveNoteUrgentSpec
import TcpLayer.Lemmas.Data.CloseDueCompose.ArriveOpenSyncTotalEstData
import TcpLayer.Lemmas.Data.Fast.ArriveSackRecoverySpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Env
import TcpLayer.Lemmas.Data.General.Env.Trace
import TcpLayer.Lemmas.Data.General.Env.Trace.Syn
import TcpLayer.Lemmas.Data.General.Go.Ack.Seq
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.Take.ConnectionPortsOkSnocRx
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwAck
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Predicted.General
import TcpLayer.Lemmas.Data.General.Predicted.Spec
import TcpLayer.Lemmas.Data.General.Predicted.Step.SynAckedOfRows
import TcpLayer.Lemmas.Data.General.RowWith
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.Specs
import TcpLayer.Lemmas.Recoverable.Extend
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Tick.Rfc.RmiEcnHoldClear
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.ArriveOpenGeneral
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopTimersChosen
open TcpLayerStepClock
open TcpLayerTopAssembly
open TcpLayerTopCloseArriveUntaken hiding netSwap
open TcpLayerTickRowForTake TcpLayerTopTimersTickSlot TcpLayerTopTimersTickRelOut
open TcpLayerTopCloseArriveCommon TcpLayerTopHandshakeArriveBase
open TcpLayerTopCloseArrivalRoute
open TcpLayerTopCloseArriveClosingLastAck
open TcpLayerTopCloseArriveClosingArms
open TcpLayerTopCloseArriveClosingGo TcpLayerTopCloseArriveClosingDueClose
open TcpLayerTopCloseArriveLastAckFinLog
open TcpLayerTopCloseArrivePeerFin TcpLayerTopCloseArrivePeerFinDue
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopDataGeneralClassify TcpLayerTopDataGeneralProcEvs
open TcpLayerTopDataGeneralGo (segRel_of_take connectionPortsOk_snoc_rx)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataArriveDueKeep
open TcpLayerTopTimersTickReturnRun (R2Hit)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataCloseDueCompose

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section LastAckClosed

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-! ## Section 3: `lastAckFinAckedLog` discharge (due and quiet `LAST-ACK`) -/

/-- **Unconditional `FinAckedLog` from `FinAckedRun` (no `quiet` hypothesis)**:
proves the endpoint-log witness of a `LAST-ACK` arrival that acknowledges our
FIN without requiring `¬ (row.timers.wake ≤ arrivalClock s now ∧ ...)`, using
`lastAck_close_row_fin_acked` directly for `final.state = .Closed` and
`TcpLayerTopCloseArriveLastAckFinLog.finAckedLog_of_recvOk` for the log. -/
theorem lastAck_finAckedLog_of_run
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (i : Usize) (row : conn.Conn Bf Rn) (hasFin : Bool)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (selected : SelectedCloseArrival mem laws config key cookieKey deviceMtu s l b i row hasFin)
    (state : row.state = .LastAck)
    (cs : Nat → List (Inc Msg)) (inc : Inc Msg)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hact : ActiveRowInc deviceMtu mem laws s cs l i row inc)
    (late : row.retrans.probe_owed = .Owed → 0 < row.now.val)
    (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8)
    (decoded : fictionet_proto_tcp.segment.Decoded)
    (sg : arrive.Seg)
    (segSpec : TcpProtoSpec.Segment)
    (harrival : DecodedArrival b dg src dst net bytes decoded sg)
    (hrecv : Received (netSwap (TcpSegmentRfc.netOf net)) (tcpOcts bytes.val) (.accept segSpec))
    (hrun_fin : FinAckedRun mem row decoded sg bytes (TcpEffect.ceOf dg.traffic_class) (arrivalClock s now)) :
    ∃ (x : Rx) (rsE : List (Entry Msg)),
      x.t = (arrivalClock s now).val ∧
      x.bytes = tcpOcts bytes.val ∧
      x.arrival = dgArrival dg net segSpec ∧
      x.d.action = .process ∧
      FinAckedLog deviceMtu (config.receive_bytes (slotRecordId i row)) key net dst (dg.traffic_class.val / 4) inc x rsE
        (hostStaleOffer (toHostLog l) cs (slotRecordId i row) inc)
        (hostHandedOff (toHostLog l) cs (slotRecordId i row) inc) (inc.own.any Ev.isRebuilt) := by
  let now1 : U64 := arrivalClock s now
  have hnow1_eq : now1.val = max (callTime now) s.clock.val := arrivalClock_val s now
  have hclk_le : s.clock.val ≤ now1.val := by omega
  obtain ⟨proto0, dg0, src0, dst0, net0, bytes0, decoded0, sy, hb_eq0, haddr0, hnet0, hbytes0,
    hdec0, hsy, hign, hfind, hslot, _⟩ := selected.target
  obtain ⟨_, _, _, h4do0, _⟩ := decode_received_ok_hdr_facts hdec0
  obtain ⟨sg0, hseg0, -, -, hseg_fl0, -, -, -, -, -⟩ := seg_of_spec decoded0 bytes0 h4do0
  have harrival0 : DecodedArrival b dg0 src0 dst0 net0 bytes0 decoded0 sg0 :=
    ⟨⟨proto0, hb_eq0⟩, haddr0, hnet0, hbytes0, hdec0, hseg0⟩
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
    decodedArrival_unique harrival0 harrival
  obtain ⟨cs0, reads0, hRows0, _, _⟩ := rel.witness
  have h4t : HasFourTuple row.state := by rw [state]; trivial
  have hrmi := hact.2.2.2
  have hinc_last := hact.2.2.1
  have hinc_mem := List.mem_of_getLast? hinc_last
  have hle : row.now.val ≤ now1.val :=
    Nat.le_trans (rel.clock_inv.row_now_le i row hslot) hclk_le
  have hwf0 := hRows0.slot_wf i row hslot
  have hiss_lo := (hwf0.connected h4t).iss_min
  have hiss_una := (hwf0.connected h4t).iss_le_una
  have huna_nxt := (hwf0.connected h4t).una_le_next
  have hnxt_max := (hwf0.connected h4t).next_le_max
  have hmax_lim := (hwf0.connected h4t).max_lt_limit
  have hflight := (hwf0.connected h4t).send_room
  have hmaxw := (hwf0.connected h4t).max_window_limit
  have hfin_wf := (hwf0.connected h4t).fin_sent
  have hmax_buf := hRows0.send_max_le_buf i row hslot h4t
  have huna_iss := (hRows0.syn_una_iss_sync i row hslot h4t).2
  have hiss_lt_una : row.send.iss.val < row.send.una.val := by
    rcases Nat.lt_or_eq_of_le hiss_una with hlt | heq
    · exact hlt
    · exfalso
      rcases huna_iss (UScalar.eq_of_val_eq heq.symm) with h1 | h1 | h1 | h1 <;>
        rw [state] at h1 <;> cases h1
  have hiss_lt_max : row.send.iss.val < row.send.max.val := by omega
  obtain ⟨hdp_eq, hsp_eq, hnet_m⟩ := find_for_conn_ends mem s net0 decoded0.fields.source_port
    decoded0.fields.destination_port i row hfind hslot h4t
  have hnet_m_sym : NetMatches net0 row.ends.network := by
    cases h1 : net0 <;> cases h2 : row.ends.network <;> rw [h1, h2] at hnet_m <;>
      unfold NetMatches at hnet_m ⊢ <;> first | exact False.elim hnet_m | exact ⟨hnet_m.2.symm, hnet_m.1.symm⟩
  obtain ⟨_, _, _, haddr_dg, hnet_dg, _, _, hfam⟩ := dg_addresses_ok dg0
  rw [haddr0] at haddr_dg; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective haddr_dg)
  rw [hnet0] at hnet_dg; obtain rfl := Option.some.inj (Result.ok_injective hnet_dg)
  obtain ⟨hrem_a, hloc_a, hnet_pair⟩ := pair_addrs_and_network_of_match hfam hnet_m_sym
  have hpair_eq := hrmi.pair_eq h4t
  rw [hpair_eq] at hrem_a hloc_a hnet_pair
  have hrep : TcpSegmentRfc.Rep decoded0.options segSpec.options :=
    rep_of_decode_received hdec0 hrecv
  obtain ⟨hseg_rel, -, -, -⟩ := segRel_of_take hdec0 hseg0 hrecv hrep
  have hhdr_eq : segSpec.header = parseHeader (tcpOcts bytes0.val) := hrecv.2.2.2.2.2.1
  have hsrcp_s : segSpec.header.srcPort = UInt16.ofNat decoded0.fields.source_port.val := by
    have h0 := TcpLayerCalls.decode_received_rfc_with_options net0 bytes0 _ hdec0
    dsimp only at h0
    obtain ⟨sS, hrecS, hhdrS, _⟩ := h0
    have hsS_hdr : sS.header = parseHeader (tcpOcts bytes0.val) := by
      cases net0 <;> exact hrecS.2.2.2.2.2.1
    rw [hhdr_eq, ← hsS_hdr, hhdrS]
  have hdstp_s : segSpec.header.dstPort = UInt16.ofNat decoded0.fields.destination_port.val := by
    have h0 := TcpLayerCalls.decode_received_rfc_with_options net0 bytes0 _ hdec0
    dsimp only at h0
    obtain ⟨sS, hrecS, hhdrS, _⟩ := h0
    have hsS_hdr : sS.header = parseHeader (tcpOcts bytes0.val) := by
      cases net0 <;> exact hrecS.2.2.2.2.2.1
    rw [hhdr_eq, ← hsS_hdr, hhdrS]
  have hloc_port : segSpec.header.dstPort = inc.pair.localSocket.port := by
    rw [← hpair_eq, hdstp_s]; unfold endsToPair; rw [hdp_eq]
  have hrem_port : segSpec.header.srcPort = inc.pair.remoteSocket.port := by
    rw [← hpair_eq, hsrcp_s]; unfold endsToPair; rw [hsp_eq]
  obtain ⟨net_inc, hnet_inc, _, hev_inc⟩ :=
    (hR.1 (slotRecordId i row) hrmi.in_names).2.2.2.2.2.2.2.2 inc hinc_mem
  rw [hnet_pair] at hnet_inc; obtain rfl := Option.some.inj hnet_inc
  have hph : phase inc.agreed inc.proto = .synchronized := by
    rw [hrmi.phase_eq]; unfold rowPhase; rw [state]
  have hpeer_syn := TcpLayerTopDataGeneralEnv.peerSyn_of_sync _ _ hph
  have hsynack := (hrmi.snd_sync h4t hiss_lt_max).2.2.2.1
  have hest : established inc.agreed inc.proto = true := by
    unfold established; rw [hpeer_syn, hsynack]; simp [hiss_lt_una]
  have hst6 : row.state = .Established ∨ row.state = .FinWait1 ∨ row.state = .FinWait2 ∨
      row.state = .CloseWait ∨ row.state = .Closing ∨ row.state = .LastAck :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr state))))
  have hvu : ValidTraceUntimed (tcpLocalConfigOf (config.receive_bytes (slotRecordId i row)) deviceMtu) key
      (netSwap (TcpSegmentRfc.netOf net0)) 0 inc.agreed inc.proto := hev_inc.2.2.2.2.1
  have hsyns_ne : ourSyns inc.proto ≠ [] :=
    TcpLayerTopDataGeneralEnvTraceSyn.ourSyns_ne_nil_of_synchronized hvu hrmi.not_ended hph
  have hhs_seen : handshakeSeen inc.proto = true := by
    unfold handshakeSeen; rw [hpeer_syn]
    cases h0 : ourSyns inc.proto with
    | nil => exact absurd h0 hsyns_ne
    | cons _ _ => rfl
  have hAg := TcpLayerTopDataGeneralEnvTraceSyn.agreedOk_of_valid hvu
    (by intro h0; rw [h0] at hpeer_syn; simp [peerSyn, rxs] at hpeer_syn)
  have hnss : row.state ≠ .SynSent := by rw [state]; exact conn.State.noConfusion
  obtain ⟨-, hag_rcv, -, hag_ts, -, hag_set⟩ := hrmi.agreed_sync h4t hnss
  have hsettled_ag := TcpLayerTopDataGeneralEnvTraceSyn.agreed_shifts_and_tsOk_of_settled
    hAg hhs_seen (hag_set hest)
  have henv_tr : TcpLayerTopDataGeneralEnv.EnvTrace (bufLaw laws) row inc.agreed inc.proto :=
    { ts_now := hsettled_ag.2.2.trans hag_ts
      lr_le := TcpLayerTopDataGeneralEnvTrace.lr_le_of_slot hR hst6 hinc_last hrmi
      in_window := TcpLayerTopDataGeneralEnvTrace.in_window_of_slot hst6 hrmi
      eff_wnd := TcpLayerTopDataGeneralEnvTrace.eff_wnd_of_slot hst6 hrmi
      rcv_shift := hsettled_ag.1.trans hag_rcv
      iss_lt_max := hiss_lt_max
      acked := TcpLayerTopDataGeneralEnvTrace.acked_of_match (bufLaw laws) (runsLaw laws) hev_inc hrmi h4t
        hiss_lt_max (hwf0.connected h4t).iss_le_una
        (by have := (hwf0.connected h4t).una_le_next; have := (hwf0.connected h4t).next_le_max; omega)
        (hwf0.connected h4t).send_room.1 hmax_buf (hwf0.connected h4t).fin_sent }
  obtain ⟨ackState, env⟩ := TcpLayerTopDataGeneralEnv.openEnv_of_slot hRows0 hslot hst6 hrmi henv_tr
    (Nat.lt_of_le_of_lt (rel.clock_inv.row_now_le i row hslot) rel.clock_inv.clock_lt_far) late
  let row0 : conn.Conn Bf Rn := { row with now := now1 }
  have env0 : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) row0 inc.agreed inc.proto ackState :=
    openEnv_now env hle
      (by have := TcpLayerStepClock.callTime_lt_far now; have := rel.clock_inv.clock_lt_far; show now1.val < seq.FAR.val; omega)
  have hrmi0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row0 inc :=
    TcpLayerTopTimersTickRfc.rmi_now_bump hrmi hle
  -- Unpack `FinAckedRun` and get `final.state = .Closed` without requiring `quiet`
  obtain ⟨hrst, hchecks, hsyn, hack_flag, ack, reply, final, hlift, hin, hfin, hrun⟩ :=
    hrun_fin
  have hreset := hRows0.live_no_reset i row hslot (by rw [state]; exact conn.State.noConfusion)
  have hwf_now : TcpLayerTopCloseFrame.SlotWf laws (config.places (slotRecordId i row)) deviceMtu cs0 l i row0 :=
    TcpLayerTopCloseFrame.slotWf_now laws (config.places _) hwf0 rfl hle
  have inactive0 : row0.state ≠ .SynReceived := by rw [state]; exact conn.State.noConfusion
  have hunsent0 := TcpLayerArrive.syn_ack_unsent_false
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row0 (.inl inactive0)
  obtain ⟨step, ackRow, hack, hstop, -⟩ := TcpLayerTopDataGeneralOpenBranch.aogw_ack
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row0 sg0 bytes0 _ _ _ reply final row0 hrun hrst hunsent0 hchecks
    (TcpLayerTopDataGeneralOpenBranch.post_syn_of_no_syn _ _ _ _ row0 sg0 hsyn) hack_flag
  obtain ⟨hdrop, -, -, hclose0⟩ := TcpLayerTopCloseArriveLastAckRow.lastAck_close_row_fin_acked
    laws (config.places (slotRecordId i row)) hwf_now env0 state hreset (now1 := now1) (le_refl _) hack hlift ⟨hin.low, hin.high⟩
    (TcpLayerTopCloseArriveFinAckRfc.lastAck_unacked (row := row) reads0 hRows0 hslot state) hfin
  have hnotgo : step ≠ .Go := by rw [hdrop]; exact arrive.Step.noConfusion
  obtain ⟨-, hframe⟩ := hstop hnotgo
  have hfinal_closed : final.state = .Closed := by
    rw [hframe]; exact hclose0.state
  let bts : Bytes := tcpOcts bytes0.val
  let arv : Arrival := dgArrival dg0 net0 segSpec
  have hfl_s : segSpec.header.flags = TcpProtoSpec.Flags.ofNat sg0.flags.val := hseg_rel.flags
  have hign_seg : syn_ignored sg0.flags sy net0 = ok false := by rw [hseg_fl0]; exact hign
  obtain ⟨hdis_f, hsyn_lg⟩ := syn_ignored_false_facts hsy hign_seg hfl_s
  have hdisc : (discardsSyn arv ||
      (arv.segment.header.flags.syn && (netSwap (TcpSegmentRfc.netOf net0)).localGroup)) = false := by
    change (discardsSyn arv ||
      (segSpec.header.flags.syn && (TcpLayerTopCloseArriveUntaken.netSwap (TcpSegmentRfc.netOf net0)).localGroup)) = false
    rw [hdis_f, hsyn_lg]; rfl
  have hce' : (if sackUsed row decoded0 sg0 (TcpEffect.ceOf dg0.traffic_class) = true then TcpEffect.ceOf
      dg0.traffic_class else false) = true →
      arv.ce = true := by
    intro hc; change TcpEffect.ceOf dg0.traffic_class = true
    split at hc
    · exact hc
    · exact absurd hc Bool.false_ne_true
  obtain ⟨⟨_, hv2⟩, ⟨hrst_a, hsyn_a, hack_a⟩, hact_ok⟩ :=
    TcpLayerTopCloseArriveLastAckFinish.lastAck_closed_action
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (config.receive_bytes (slotRecordId i row)) key (netSwap (TcpSegmentRfc.netOf net0))
      (bufLaw laws) (runsLaw laws) env0 bts arv hseg_rel hrecv hdisc hce'
      state hfinal_closed hrst hrun
      (by have := TcpLayerStepClock.callTime_lt_far now; have := rel.clock_inv.clock_lt_far; show now1.val < seq.FAR.val; omega)
  let x : Rx := openRx row0 row0.now.val bts arv .process (arv.ce && ecnOn row0) [] none
  have hrq : ReceiveQueueOk inc.agreed inc.proto x := by
    unfold ReceiveQueueOk; split
    · rfl
    · intro y hy; cases hy
  have hrecvx : RecvOk (netSwap (TcpSegmentRfc.netOf net0))
      (tcpLocalConfigOf (config.receive_bytes (slotRecordId i row)) deviceMtu key) inc.agreed inc.proto x :=
    TcpLayerTopDataGeneralGoTextRecv.recvOk_go (config.receive_bytes (slotRecordId i row)) key
      (netSwap (TcpSegmentRfc.netOf net0)) env0 row0.now.val bts arv
      hrecv rfl hdisc hv2 hrst_a hsyn_a hack_a arv.ce (fun h0 => h0) (fun h0 _ _ => h0)
      (fun h0 => (hrmi0.ecn_sync h4t).2.2.1 h0 env0.peer_syn) [] none (hact_ok _ _ _) hrq (fun _ h0 => by cases h0)
  have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  obtain ⟨at', hsent, hle_at, hmax_at, hof⟩ :=
    TcpLayerTopCloseArriveFinAckRfc.lastAck_fin_position hrmi state hev_inc hiss_una (by omega)
      hfin_wf hmax_buf
  obtain ⟨at2, hsent2, hlt_at⟩ := hfin
  rw [hsent] at hsent2
  obtain rfl : at' = at2 := by cases hsent2; rfl
  have hadv_ack : row.send.una.val < ack.val := by
    split_ifs at hlt_at with hlt
    · exact hlt
    · omega
  obtain ⟨hst_iss, hst_una, hst_nxt, -⟩ := hrmi.snd_sync h4t hiss_lt_max
  have hiss_some : (sndState inc.agreed inc.proto).iss.isSome = true := by rw [hst_iss]; rfl
  have hlift_v : ack.val = TcpLayerAcceptable.lifted row.send.una.val sg0.ack.val := by
    have spec := TcpLayerAcceptable.lift_seq_spec row.send.una sg0.ack (by omega)
    rw [hlift] at spec
    simpa using spec
  have hx_ack : x.seg.header.ack = UInt32.ofNat sg0.ack.val := hseg_rel.ack
  have hcmp := TcpLayerTopDataGeneralGoAckSeq.lifted_ack_cmp row.send.una.val row.send.max.val
    row.send.max_window.val sg0.ack.val (by omega) (by omega) (by omega) hmaxw sg0.ack.hBounds
    (by rw [← hlift_v]; exact hin.window_low) (by rw [← hlift_v]; exact hin.high)
  have hnew : acksNew inc.agreed inc.proto x = true := by
    rw [TcpLayerTopCloseArriveOpenFinRfc.acksNew_iff_process_ack inc.agreed inc.proto x rfl hack_a
      hiss_some, hst_una, hst_nxt, hx_ack, hcmp.2.1, hcmp.2.2.2.1, ← hlift_v]
    simp [hadv_ack]
  have hports : ConnectionPortsOk (inc.proto ++ [.received x]) :=
    connectionPortsOk_snoc_rx hR hrmi.in_names hinc_mem ⟨hloc_port, hrem_port⟩
  have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ x.t := by
    intro ev hev te hte
    have h1 := rel.clock_inv.host_time_le ev hev te hte
    show te ≤ now1.val
    omega
  have htime : ∀ y ∈ entries inc.log, y.time ≤ x.t :=
    TcpLayerTopCloseHelpers.entries_time_le_of_host hR hrmi.in_names hinc_mem htimeH
  have hlocal : ({ localAddress := toAddr dst0, ipOptions := [], diffserv := dg0.traffic_class.val / 4 } : RecvMore).localAddress =
      (netSwap (TcpSegmentRfc.netOf net0)).localAddress :=
    hloc_a.symm.trans (TcpLayerTopRecoverable.network_localAddress hnet_pair).symm
  have hret : x.arrival.returnRoute.isSome → ([] : List (Nat × List UInt8)).any ipOptionUnderstood := by
    intro hrr
    change (dgArrival dg0 net0 segSpec).returnRoute.isSome = true at hrr
    unfold dgArrival at hrr
    cases hrr
  obtain ⟨rsE, hlog⟩ := finAckedLog_of_recvOk (config.receive_bytes (slotRecordId i row)) key net0 dst0 _
    env0 hrmi0 state hiss_lt_una (Nat.le_trans huna_nxt hnxt_max) (span_of_room hflight) hev_inc hrecvx rfl
    hsyn_a hnew hports htime hlocal hret
    (TcpLayerPacedLog.challenge_process env0.invalid_ack_sync env0.clock_far rfl (config.receive_bytes (slotRecordId i row)) key)
  exact ⟨x, rsE, rfl, rfl, rfl, rfl, hlog⟩

end LastAckClosed

section DataStillDue

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

private theorem arrive_open_sync_total_est_ack
    (c : conn.Conn Bf Rn) (seg : arrive.Seg) (bytes : Slice U8)
    (hEst : c.state = .Established)
    (hf : c.incarnation.send.fin = .None)
    (hi : c.incarnation.idle = .Off)
    (htz : ¬ seg.text > 0#usize)
    (wfTx : RingWf (bufLaw laws) c.send_buffer)
    (flightWf : RowFlightWf (runsLaw laws) c)
    (hsacked : TcpLayerSackInv.SackBoardInv (runsLaw laws) c)
    (sound : ColdMaskSound c)
    (issLo : seq.CYCLE.val ≤ c.send.iss.val)
    (issUna : c.send.iss.val ≤ c.send.una.val)
    (unaMax : c.send.una.val ≤ c.send.max.val)
    (maxLim : c.send.max.val < seq.LIMIT.val)
    (span : c.send.max.val - c.send.una.val ≤ 1073741826)
    (sendShift : c.agreed.send_shift.val ≤ 14)
    (hrecvLim : c.recv.next.val < seq.LIMIT.val)
    (rttCfg : (RttProofs.config c.rtt_config).Valid)
    (rttB : (RttProofs.tcp c.rtt).Bounded)
    (congWf : CongestionWf c.congestion c.cc.cubic)
    (hgen : ∃ final, arrive.Conn.arrive_open_general mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c seg bytes = ok (.None, final)) :
    ∃ final, arrive.Conn.arrive_open mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c seg bytes = ok (.None, final) := by
  have hlimv : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  have hunaLim : c.send.una.val < seq.LIMIT.val := unaMax.trans_lt maxLim
  have hissLim : c.send.iss.val < seq.LIMIT.val := issUna.trans_lt hunaLim
  have sendShift' : c.incarnation.agreed.send_shift.val ≤ 14 := sendShift
  unfold arrive.Conn.arrive_open
  obtain ⟨i7, hi7, -⟩ := TcpLayerArrive.wire_val c.incarnation.recv.next
  obtain ⟨b5, hb5, -⟩ := TcpLayerTopHandshakeSynRecvSpecs.paws_rejects_fields_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    c seg.flags seg.stamps
  have hce : ∀ (s : conn.State) (i8 : conn.Idle) (s1 : conn.Stamps) (f : conn.Fin),
      s = c.incarnation.state → i8 = c.incarnation.idle →
      s1 = c.incarnation.agreed.stamps → f = c.incarnation.send.fin →
      ({ c with incarnation := { c.incarnation with
          state := s, idle := i8,
          agreed := { c.incarnation.agreed with stamps := s1 },
          send := { c.incarnation.send with fin := f } } } : conn.Conn Bf Rn) = c := by
    intro s i8 s1 f hs' hi' hst' hf'; subst hs' hi' hst' hf'; rfl
  have hceW : ∀ (s : conn.State) (i8 : conn.Idle) (s1 : conn.Stamps) (f : conn.Fin) (mw : U64),
      s = c.incarnation.state → i8 = c.incarnation.idle →
      s1 = c.incarnation.agreed.stamps → f = c.incarnation.send.fin →
      ({ c with incarnation := { c.incarnation with
          state := s, idle := i8,
          has_rx_ack_window := true, last_rx_ack_window := seg.window,
          agreed := { c.incarnation.agreed with stamps := s1 },
          send := { c.incarnation.send with max_window := mw, fin := f } } } : conn.Conn Bf Rn) =
      { c with incarnation := { c.incarnation with
          has_rx_ack_window := true, last_rx_ack_window := seg.window,
          send := { c.incarnation.send with max_window := mw } } } := by
    intro s i8 s1 f mw hs' hi' hst' hf'; subst hs' hi' hst' hf'; rfl
  dsimp only at hce hceW
  cases hst : c.incarnation.agreed.stamps with
  | Off =>
    simp only [hEst, hf, hi, hst, lift, bind_ok, uncurry_apply_pair, hi7]
    rw [hce _ _ _ _ hEst.symm hi.symm hst.symm hf.symm, hb5, bind_ok]
    simp only [Bool.false_eq_true, not_false_eq_true, decide_true, Bool.or_true]
    split
    · obtain ⟨ack, hack, -⟩ := TcpLayerAcceptable.ok_of_spec
        (TcpLayerAcceptable.lift_seq_spec c.incarnation.send.una seg.ack
          (by change c.send.una.val < 2 ^ 62; omega))
      rw [hack, bind_ok]
      split
      · rename_i hpa
        have hpa' := hpa
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hpa'
        obtain ⟨offered, hoff, -, -⟩ := TcpLayerAcceptable.ok_of_spec
          (UScalar.ShiftLeft_spec (core.convert.num.FromU64U16.from seg.window)
            c.incarnation.agreed.send_shift (UScalar.size .U64)
            (by simp only [UScalarTy.numBits]; omega) rfl)
        simp only [lift, hoff, bind_ok]
        let i10 : U64 := if offered > c.incarnation.send.max_window then offered else c.incarnation.send.max_window
        have hi10 : (if offered > c.incarnation.send.max_window then ok offered
            else ok c.incarnation.send.max_window) = ok i10 := by
          dsimp only [i10]; split <;> rfl
        rw [hi10, bind_ok]
        let cW : conn.Conn Bf Rn := { c with
          incarnation := { c.incarnation with
            has_rx_ack_window := true
            last_rx_ack_window := seg.window
            send := { c.incarnation.send with max_window := i10 } } }
        have hcmsW : ColdMaskSound cW := sound
        have huna_lt : cW.incarnation.send.una.val < ack.val := hpa'.1
        have hack_le : ack.val ≤ cW.incarnation.send.max.val := hpa'.2
        have hacked_u : min ack.val (match cW.incarnation.send.fin with
              | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
            max cW.incarnation.send.una.val (cW.incarnation.send.iss.val + 1) <
            2 ^ UScalarTy.Usize.numBits := by
          rw [UScalarTy.Usize_numBits_eq]
          have hmin : min ack.val (match cW.incarnation.send.fin with
                | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) ≤ ack.val :=
            Nat.min_le_left _ _
          have hmax : cW.incarnation.send.una.val ≤ max cW.incarnation.send.una.val (cW.incarnation.send.iss.val + 1) :=
            Nat.le_max_left _ _
          have h1 : cW.incarnation.send.una.val = c.send.una.val := rfl
          have h2 : cW.incarnation.send.max.val = c.send.max.val := rfl
          rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
        obtain ⟨self1, hadv, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hs1_ag,
          -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hs1_recv, -⟩ :=
          TcpLayerTopCloseArriveUnaSpec.advance_una_inner_total_spec
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
            (bufLaw laws) (runsLaw laws) { cW with recovery_exit := none } ack seg.stamps false hcmsW
            wfTx flightWf hsacked issLo hissLim
            issUna huna_lt hack_le (Nat.le_of_lt maxLim) congWf rttCfg rttB hacked_u
        have hadv' : arrive.Conn.advance_una mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst cW ack seg.stamps = ok self1 := by
          rw [TcpLayerTopDataGeneralPredictedSpec.advance_una_eq]; exact hadv
        rw [hceW _ _ _ _ i10 hEst.symm hi.symm hst.symm hf.symm, hadv', bind_ok]
        obtain ⟨c1, hc1, -⟩ := TcpLayerTopCloseArriveAckSpec.record_window_spec
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          self1 self1.incarnation.recv.next ack offered
        have htw_spec := TcpLayerTopCloseArriveAckSpec.take_window_spec
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          self1 c1 self1.incarnation.recv.next c.incarnation.send.una ack offered
          (Nat.le_of_lt huna_lt) hc1
        obtain ⟨self2, htw_run, hs2_recv, hs2_ag⟩ : ∃ self2,
            arrive.Conn.take_window mem.coreconvertAsRefSelf_BufferSliceU8Inst
              mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
              mem.coreconvertAsMutSelf_RunsSliceRunInst self1 self1.incarnation.recv.next
              c.incarnation.send.una ack offered = ok self2 ∧
            self2.incarnation.recv = c.incarnation.recv ∧
            self2.incarnation.agreed = c.incarnation.agreed := by
          by_cases hwl : c1.incarnation.send.wl1 = self1.incarnation.recv.next ∧
              c1.incarnation.send.wl2 = ack
          · have h1 := htw_spec.1 hwl
            obtain ⟨c1', hc1', hc1_eq, -⟩ := TcpLayerTopDataArriveCore.arrive_record_window_spec
              mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
              self1 self1.incarnation.recv.next ack offered
            rw [hc1] at hc1'; obtain rfl := Result.ok_injective hc1'
            exact ⟨_, h1, by rw [hc1_eq]; exact hs1_recv, by rw [hc1_eq]; exact hs1_ag⟩
          · obtain ⟨w, -, hnz, hz⟩ := htw_spec.2 hwl
            obtain ⟨c1', hc1', hc1_eq, -⟩ := TcpLayerTopDataArriveCore.arrive_record_window_spec
              mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
              self1 self1.incarnation.recv.next ack offered
            rw [hc1] at hc1'; obtain rfl := Result.ok_injective hc1'
            by_cases hw0 : w.val = 0
            · have htw0 := hz hw0
              obtain ⟨z, hz_run, hz_eq, -, -, -⟩ := TcpLayerTopDataArriveAck.alive_zwp_acked_spec
                mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
                { c1 with incarnation.send := { c1.incarnation.send with window := w } }
              exact ⟨_, htw0 _ hz_run,
                by rw [hz_eq]; show c1.incarnation.recv = _; rw [hc1_eq]; exact hs1_recv,
                by rw [hz_eq]; show c1.incarnation.agreed = _; rw [hc1_eq]; exact hs1_ag⟩
            · exact ⟨_, hnz hw0,
                by show c1.incarnation.recv = _; rw [hc1_eq]; exact hs1_recv,
                by show c1.incarnation.agreed = _; rw [hc1_eq]; exact hs1_ag⟩
        rw [htw_run, bind_ok]
        have hr_lt : ¬ (self2.incarnation.recv.next >= seq.LIMIT) := by
          intro hge
          have hv : seq.LIMIT.val ≤ self2.incarnation.recv.next.val := hge
          rw [hs2_recv] at hv
          exact Nat.not_le_of_gt hrecvLim hv
        have hs2_st : self2.incarnation.agreed.stamps = .Off := by rw [hs2_ag]; exact hst
        rw [hs2_st]
        simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hr_lt]
        refine exists_bind_none (by
          obtain ⟨i12, hi12, -⟩ := TcpLayerTopDataFast.conn_unsent_spec
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst _
          exact ⟨i12, hi12⟩) (fun i12 => ?_)
        cases self2.incarnation.resend <;> cases self2.incarnation.keep_alive_owed <;>
          (simp only [bind_ok, uncurry_apply_pair]; split <;> exact ⟨_, rfl⟩)
      · exact hgen
    · exact hgen
  | On =>
    cases hss : seg.stamps with
    | none =>
      rw [hss] at hb5
      simp only [hEst, hf, hi, hst, hss, core.option.Option.is_some, Option.isSome_none, lift,
        bind_ok, uncurry_apply_pair, hi7]
      rw [hce _ _ _ _ hEst.symm hi.symm hst.symm hf.symm, hb5, bind_ok]
      simp only [not_true_eq_false, decide_false, Bool.or_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      exact hgen
    | some p =>
      rcases p with ⟨value, ecr⟩
      rw [hss] at hb5
      simp only [hEst, hf, hi, hst, hss, core.option.Option.is_some, Option.isSome_some, lift,
        bind_ok, uncurry_apply_pair, hi7]
      rw [hce _ _ _ _ hEst.symm hi.symm hst.symm hf.symm, hb5, bind_ok]
      simp only [Bool.true_or]
      split
      · obtain ⟨ack, hack, -⟩ := TcpLayerAcceptable.ok_of_spec
          (TcpLayerAcceptable.lift_seq_spec c.incarnation.send.una seg.ack
            (by change c.send.una.val < 2 ^ 62; omega))
        rw [hack, bind_ok]
        split
        · rename_i hpa
          have hpa' := hpa
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hpa'
          obtain ⟨offered, hoff, -, -⟩ := TcpLayerAcceptable.ok_of_spec
            (UScalar.ShiftLeft_spec (core.convert.num.FromU64U16.from seg.window)
              c.incarnation.agreed.send_shift (UScalar.size .U64)
              (by simp only [UScalarTy.numBits]; omega) rfl)
          simp only [lift, hoff, bind_ok]
          let i10 : U64 := if offered > c.incarnation.send.max_window then offered else c.incarnation.send.max_window
          have hi10 : (if offered > c.incarnation.send.max_window then ok offered
              else ok c.incarnation.send.max_window) = ok i10 := by
            dsimp only [i10]; split <;> rfl
          rw [hi10, bind_ok]
          let cW : conn.Conn Bf Rn := { c with
            incarnation := { c.incarnation with
              has_rx_ack_window := true
              last_rx_ack_window := seg.window
              send := { c.incarnation.send with max_window := i10 } } }
          have hcmsW : ColdMaskSound cW := sound
          have huna_lt : cW.incarnation.send.una.val < ack.val := hpa'.1
          have hack_le : ack.val ≤ cW.incarnation.send.max.val := hpa'.2
          have hacked_u : min ack.val (match cW.incarnation.send.fin with
                | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) -
              max cW.incarnation.send.una.val (cW.incarnation.send.iss.val + 1) <
              2 ^ UScalarTy.Usize.numBits := by
            rw [UScalarTy.Usize_numBits_eq]
            have hmin : min ack.val (match cW.incarnation.send.fin with
                  | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) ≤ ack.val :=
              Nat.min_le_left _ _
            have hmax : cW.incarnation.send.una.val ≤ max cW.incarnation.send.una.val (cW.incarnation.send.iss.val + 1) :=
              Nat.le_max_left _ _
            have h1 : cW.incarnation.send.una.val = c.send.una.val := rfl
            have h2 : cW.incarnation.send.max.val = c.send.max.val := rfl
            rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
          obtain ⟨self1, hadv, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hs1_ag,
            -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hs1_recv, -⟩ :=
            TcpLayerTopCloseArriveUnaSpec.advance_una_inner_total_spec
              mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
              (bufLaw laws) (runsLaw laws) { cW with recovery_exit := none } ack (some (value, ecr)) false
              hcmsW wfTx flightWf hsacked issLo hissLim
              issUna huna_lt hack_le (Nat.le_of_lt maxLim) congWf rttCfg rttB hacked_u
          have hadv' : arrive.Conn.advance_una mem.coreconvertAsRefSelf_BufferSliceU8Inst
              mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
              mem.coreconvertAsMutSelf_RunsSliceRunInst cW ack (some (value, ecr)) = ok self1 := by
            rw [TcpLayerTopDataGeneralPredictedSpec.advance_una_eq]; exact hadv
          rw [hceW _ _ _ _ i10 hEst.symm hi.symm hst.symm hf.symm, hadv', bind_ok]
          obtain ⟨c1, hc1, -⟩ := TcpLayerTopCloseArriveAckSpec.record_window_spec
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
            self1 self1.incarnation.recv.next ack offered
          have htw_spec := TcpLayerTopCloseArriveAckSpec.take_window_spec
            mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
            self1 c1 self1.incarnation.recv.next c.incarnation.send.una ack offered
            (Nat.le_of_lt huna_lt) hc1
          obtain ⟨self2, htw_run, hs2_recv, hs2_ag⟩ : ∃ self2,
              arrive.Conn.take_window mem.coreconvertAsRefSelf_BufferSliceU8Inst
                mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
                mem.coreconvertAsMutSelf_RunsSliceRunInst self1 self1.incarnation.recv.next
                c.incarnation.send.una ack offered = ok self2 ∧
              self2.incarnation.recv = c.incarnation.recv ∧
              self2.incarnation.agreed = c.incarnation.agreed := by
            by_cases hwl : c1.incarnation.send.wl1 = self1.incarnation.recv.next ∧
                c1.incarnation.send.wl2 = ack
            · have h1 := htw_spec.1 hwl
              obtain ⟨c1', hc1', hc1_eq, -⟩ := TcpLayerTopDataArriveCore.arrive_record_window_spec
                mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
                self1 self1.incarnation.recv.next ack offered
              rw [hc1] at hc1'; obtain rfl := Result.ok_injective hc1'
              exact ⟨_, h1, by rw [hc1_eq]; exact hs1_recv, by rw [hc1_eq]; exact hs1_ag⟩
            · obtain ⟨w, -, hnz, hz⟩ := htw_spec.2 hwl
              obtain ⟨c1', hc1', hc1_eq, -⟩ := TcpLayerTopDataArriveCore.arrive_record_window_spec
                mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
                self1 self1.incarnation.recv.next ack offered
              rw [hc1] at hc1'; obtain rfl := Result.ok_injective hc1'
              by_cases hw0 : w.val = 0
              · have htw0 := hz hw0
                obtain ⟨z, hz_run, hz_eq, -, -, -⟩ := TcpLayerTopDataArriveAck.alive_zwp_acked_spec
                  mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                  mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
                  { c1 with incarnation.send := { c1.incarnation.send with window := w } }
                exact ⟨_, htw0 _ hz_run,
                  by rw [hz_eq]; show c1.incarnation.recv = _; rw [hc1_eq]; exact hs1_recv,
                  by rw [hz_eq]; show c1.incarnation.agreed = _; rw [hc1_eq]; exact hs1_ag⟩
              · exact ⟨_, hnz hw0,
                  by show c1.incarnation.recv = _; rw [hc1_eq]; exact hs1_recv,
                  by show c1.incarnation.agreed = _; rw [hc1_eq]; exact hs1_ag⟩
          rw [htw_run, bind_ok]
          have hr_lt : ¬ (self2.incarnation.recv.next >= seq.LIMIT) := by
            intro hge
            have hv : seq.LIMIT.val ≤ self2.incarnation.recv.next.val := hge
            rw [hs2_recv] at hv
            exact Nat.not_le_of_gt hrecvLim hv
          have hs2_st : self2.incarnation.agreed.stamps = .On := by rw [hs2_ag]; exact hst
          obtain ⟨ts', rc', hts_step⟩ := arrive_open_ts_step_total self2 value
          rw [hs2_st]
          simp only [hts_step, bind_ok, uncurry_apply_pair, hr_lt, ↓reduceIte]
          refine exists_bind_none (by
            obtain ⟨i12, hi12, -⟩ := TcpLayerTopDataFast.conn_unsent_spec
              mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst _
            exact ⟨i12, hi12⟩) (fun i12 => ?_)
          cases self2.incarnation.resend <;> cases self2.incarnation.keep_alive_owed <;>
            (simp only [bind_ok, uncurry_apply_pair]; split <;> exact ⟨_, rfl⟩)
        · exact hgen
      · exact hgen

/-- **Totality of `arrive.Conn.arrive_open`** on any open data row
(`Established`, `FinWait1`, `FinWait2`, `CloseWait`), including both
header-predicted branches (`PredData` and `PredAck`). -/
theorem arrive_open_sync_total {config : RowPlaces}
    {last : Option (Inc Msg)} {l : List (CallsEv Msg)} {nm : Nat}
    (c : conn.Conn Bf Rn) (seg : arrive.Seg) (bytes : Slice U8)
    (hopen : IsOpenDataState c.state)
    (wf : TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf deviceMtu laws config last l nm c)
    (sound : ColdMaskSound c)
    (fit : seg.at.val + seg.text.val ≤ bytes.length)
    (text : seg.text.val ≤ 65535) :
    ∃ final, arrive.Conn.arrive_open mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c seg bytes = ok (.None, final) := by
  have h4t : HasFourTuple c.state := open_four hopen
  have hwf0 := wf
  have wfRx := wf.recv_wf (open_data_held hopen)
  have wfTx := wf.send_wf (open_data_held hopen)
  have hsacked := wf.sack_board
  have bounds := wf.connected
  obtain ⟨issLo, issUna, unaNext, nextMax, maxLim, span, -, -, sendShift, -, -, -, recvEdge,
    -, -, edgeLim, rttCfg, rttB, -, -, -, -, -, -, -, congWf, -⟩ := bounds h4t
  have unaMax := unaNext.trans nextMax
  have hlimv : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  have hrecvLim : c.recv.next.val < seq.LIMIT.val := by omega
  have hgen : ∃ final, arrive.Conn.arrive_open_general mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c seg bytes = ok (.None, final) := by
    rw [TcpEffect.arrive_open_general_eq]
    exact TcpLayerTopCloseArriveTotal.arrive_open_general_with_sync_total_spec
      (mem := mem) (laws := laws) c seg bytes
      (Array.repeat 4#usize { left := 0#u32, right := 0#u32 }) 0#u8 false
      (open_data_sync_state hopen) hwf0 sound fit text
  by_cases hfast : c.state = .Established ∧ c.incarnation.send.fin = .None ∧ c.incarnation.idle = .Off
  · obtain ⟨hEst, hf, hi⟩ := hfast
    by_cases htpos : seg.text > 0#usize
    · exact arrive_open_sync_total_est_data c seg bytes hEst hf hi htpos
        wfRx wfTx sendShift hrecvLim fit text hgen
    · exact arrive_open_sync_total_est_ack c seg bytes hEst hf hi htpos
        wfTx wf.flight.planning.bounds hsacked sound issLo issUna unaMax maxLim (span_of_room span) sendShift hrecvLim rttCfg rttB congWf hgen
  · exact arrive_open_sync_total_fallback c seg bytes hopen hfast hgen

/-- On any open data row, `arrive_open_with` completes with `.None` and agrees
with `arrive_open_general_with` using `(runSack, runSackLen, if sackUsed then ce else false)`
— covering both SACK/CE and plain/header-predicted segments uniformly. -/
theorem arrive_open_with_sync_total_general {config : RowPlaces}
    {last : Option (Inc Msg)} {l : List (CallsEv Msg)} {nm : Nat}
    {a : Agreed} {p : List Event} {rs : ReceiveState}
    (c : conn.Conn Bf Rn) (decoded : fictionet_proto_tcp.segment.Decoded)
    (seg : arrive.Seg) (bytes : Slice U8) (_ends : conn.Ends) (ce : Bool) (_now : U64)
    (hopen : IsOpenDataState c.state)
    (wf : TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf deviceMtu laws config last l nm c)
    (sound : ColdMaskSound c)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c a p rs)
    (hsyn : c.state = .Established → c.send.una ≠ c.send.iss)
    (fit : seg.at.val + seg.text.val ≤ bytes.length)
    (text : seg.text.val ≤ 65535) :
    ∃ final,
      arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c decoded seg bytes ce (TcpEffect.rowSynOffer c seg) = ok (.None, final) ∧
      arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c seg bytes
        (runSack c decoded seg ce) (runSackLen c decoded seg ce)
        (if sackUsed c decoded seg ce then ce else false) = ok (.None, final) := by
  rw [TcpLayerTopDataGeneralRowWith.arrive_open_with_open_spec _ _ _ _ c decoded seg bytes
    ce (TcpEffect.rowSynOffer c seg) (open_data_state_ne hopen).2.1 (.inl (open_data_state_ne hopen).2.2.2.1)]
  by_cases hsel : (((match c.incarnation.agreed.sack with | .On => true | .Off => false) &&
        decide (decoded.options.sack_len > 0#u8) && ((seg.flags &&& arrive.ACK) != 0#u8)) ||
      (ce && (match c.incarnation.agreed.ecn with | .On => true | .Off => false))) = true
  · have hsu : sackUsed c decoded seg ce = true := hsel
    obtain ⟨final, hrun⟩ := TcpLayerTopCloseArriveTotal.arrive_open_general_with_sync_total_spec
      (mem := mem) (laws := laws) c seg bytes decoded.options.sack decoded.options.sack_len ce
      (open_data_sync_state hopen) wf sound fit text
    refine ⟨final, ?_, ?_⟩
    · split_ifs with hc
      · exact hrun
      · exact absurd hsel hc
    · simp only [runSack, runSackLen, hsu, ↓reduceIte]; exact hrun
  · have hselF : (((match c.incarnation.agreed.sack with | .On => true | .Off => false) &&
        decide (decoded.options.sack_len > 0#u8) && ((seg.flags &&& arrive.ACK) != 0#u8)) ||
      (ce && (match c.incarnation.agreed.ecn with | .On => true | .Off => false))) = false :=
      Bool.eq_false_iff.mpr hsel
    have hsu : sackUsed c decoded seg ce = false := hselF
    obtain ⟨final, hopen_run⟩ := arrive_open_sync_total c seg bytes hopen wf sound fit text
    have hgen_run := TcpLayerTopDataGeneralPredictedStep.arrive_open_general_of_env
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      c final .None seg bytes env hsyn text hopen_run
    refine ⟨final, ?_, ?_⟩
    · split_ifs with hc
      · exact absurd hc hsel
      · exact hopen_run
    · simp only [runSack, runSackLen, hsu, Bool.false_eq_true, ↓reduceIte]; exact hgen_run

end DataStillDue

#print axioms lastAck_finAckedLog_of_run
#print axioms arrive_open_sync_total
#print axioms arrive_open_with_sync_total_general
end TcpLayerTopDataCloseDueCompose
