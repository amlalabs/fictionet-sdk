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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Challenge.Wire.ConnectedSynRecvOfRoutesOfTcpTopInvPlus
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.CloseRun
import TcpLayer.Lemmas.Close.Arrive.Closing.LastAck.DecodeReceivedSegFacts
import TcpLayer.Lemmas.Close.Arrive.Closing.Tick
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import (TcpLayer.Lemmas.Close.Arrive.PeerFin.PeerFinGoStep cookieKey)
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeWithCePhase3ToGeneralReceived
import TcpLayer.Lemmas.Close.Helpers.StateOfSnocAbortRstTcbs
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Due.Keep.PreludeStep
import TcpLayer.Lemmas.Data.Arrive.Due.Keep.TakeGeneralRetake
import TcpLayer.Lemmas.Data.Arrive.Prep.TcpTopRelClockStepCore
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.DataQuietOpenStepPlus
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCongSyncAny
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCubicSync
import TcpLayer.Lemmas.Data.Arrive.RfcCore.Step.ArriveNonProcessStepRel
import TcpLayer.Lemmas.Data.Arrive.Rst.ArriveResetStepRel
import TcpLayer.Lemmas.Data.CloseDueCompose.ArriveOpenSyncTotalEstData
import TcpLayer.Lemmas.Data.CloseDueCompose.LastAckFinAckedLogOfRun
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Classify.Run.ArriveOpenOptionsAdvancingAckWithBackedFin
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
import TcpLayer.Lemmas.Data.Take.FindForCongr
import TcpLayer.Lemmas.Data.Tick.OutputTickSpec
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Other.Rx
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Tick.Close.Row
import TcpLayer.Lemmas.Timers.Tick.Rel.Out
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Tcp.FindFor
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopDataArriveDuePlus: dataStillDue_plus and open_data_kept_arm_plus -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus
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
open TcpLayerTopTimersTickCloseLog
open TcpLayerTopCloseArriveCommon
open TcpLayerTopDataArriveDueKeep
open TcpLayerTopDataCloseDueCompose
open TcpLayerTopDataArriveQuietInputs
open TcpLayerScoreboard (ok_inj)
set_option autoImplicit false

namespace TcpLayerTopDataArriveDuePlus

variable {cookieKey : Option TcpCookieKey}

/-! ## Section 2: `dataStillDue_plus` and `open_data_kept_arm_plus` -/

section StillDuePlus

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **Still-due persist branch over `TcpTopInvPlus`**, powered by `DataQuietGoPlusStep`
(eliminating `challengeCountOk`, `unaIssCrossingOffers`, and `OpenDataGoInputs`). -/
theorem dataStillDue_plus
    (goPlus : (DataQuietGoPlusStep cookieKey))
    (now : U64) (b : Bl)
    (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (sy : Syns) (ce : Bool)
    (base : Tcp M Bf Rn Rw Ow) (effective : U64) (at_ : Usize) (row : conn.Conn Bf Rn)
    {l : List (CallsEv Msg)} {h : List LayerEv}
    (hb_eq : b = .Upward (.Transport proto dg))
    (haddr : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hnet : network_of src dst = ok (some net))
    (hbytes : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hsy : syns_of dg = ok sy)
    (hce : ce_of net dg = ok ce)
    (unicast : DestinationUnicast b)
    (hclk_le : base.clock.val ≤ effective.val)
    (hfar : effective.val < seq.FAR.val)
    (Hplus : TcpTopInvPlus mem laws config key cookieKey base
      (l ++ (if ce then [] else [.clockTick ((tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now)])) h)
    (clockP : (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock
      (l ++ (if ce then [] else [.clockTick ((tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now)]))
      effective = (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock l now)
    (targets : TargetsRow mem base b at_ row false)
    (openRow : IsOpenDataState row.state)
    (hfixed : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row effective row)
    (hper : row.timers.persist.val ≤ effective.val ∧ row.timers.persist.val < seq.FAR.val)
    [noCookie : NoCookieKey cookieKey] :
    let r := tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)
    let t := r.clock l now
    let prelude : List (CallsEv Msg) := if ce then [] else [.clockTick t]
    ∃ i after es, Tcp.take_general mem base net bytes sy ce effective = ok (.Row i, after) ∧
      TcpTopRel mem laws config key cookieKey after ((l ++ prelude) ++ es) (h ++ [.below b]) ∧
      r.At t es ∧ OnTime r (l ++ prelude) es t t := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  dsimp only
  let r := tcpHostForm config.receive_bytes key (tcpCookieTags none)
  let t := r.clock l now
  let prelude : List (CallsEv Msg) := if ce then [] else [.clockTick t]
  let L1 : List (CallsEv Msg) := l ++ prelude
  have relP := Hplus.toRel
  have hce_eq : ce = TcpLayerTopCloseArriveCommon.dgCeBit dg :=
    Result.ok_injective (hce.symm.trans (TcpLayerTopCloseArriveCommon.ce_of_eq_dgCeBit haddr hnet))
  subst hce_eq
  obtain ⟨cs, hR, hRowsPlus, hNb, hDue⟩ := Hplus.witness
  have hRows := hRowsPlus.1
  have h4t : HasFourTuple row.state := open_four openRow
  obtain ⟨p', d', a', z', n', bs', decoded, sy', hb', ha', hn', hd', hdec, hsy', hign, hfind, hslot,
    hfin_eq⟩ := targets
  rw [hb_eq] at hb'; injection hb' with hu; injection hu with _ hdg; subst hdg
  rw [haddr] at ha'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective ha')
  rw [hnet] at hn'; obtain rfl := Option.some.inj (Result.ok_injective hn')
  rw [hbytes] at hd'; obtain rfl := Result.ok_injective hd'
  rw [hsy] at hsy'; obtain rfl := Result.ok_injective hsy'
  have hwake_eq := hNb.timers_wake_eq at_ row hslot
  have hdue : row.timers.wake.val ≤ effective.val ∧ row.timers.wake.val < seq.FAR.val := by
    have : row.timers.wake.val ≤ row.timers.persist.val := by rw [hwake_eq]; omega
    omega
  have hwf := TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv hRows hslot
  have a17 := (hwf.connected h4t).config_valid
  have a18 := (hwf.connected h4t).estimate_bounded
  have a26 := (hwf.connected h4t).congestion_wf
  have hns : ({ row with now := if effective > row.now then effective else row.now } : conn.Conn Bf Rn).incarnation.state
      ≠ .SynReceived := (open_ne openRow).2.2.1
  have htc : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      ({ row with now := if effective > row.now then effective else row.now } : conn.Conn Bf Rn)
      effective = ok row := by
    unfold TickRun at hfixed
    simp only [show ((row.timers.wake.val ≤ effective.val ∧ row.timers.wake.val < seq.FAR.val) ∨
      (effective = seq.FAR ∧ row.incarnation.tw_at_far = true)) from Or.inl hdue, ↓reduceIte] at hfixed
    exact hfixed
  obtain ⟨cT, htc', -, -, -, -, -, -, -, -, -, -, hnow_cT, -⟩ :=
    TcpLayerTopDataTick.output_tick_spec (bufLaw laws) (runsLaw laws)
      ({ row with now := if effective > row.now then effective else row.now } : conn.Conn Bf Rn)
      effective hns hwf.send_ring hwf.recv_ring a26.1 a17 a18
  have hcT_eq : cT = row := TcpLayerArrive.ok_inj (htc'.symm.trans htc)
  subst cT
  have hrow_le_eff : row.now.val ≤ effective.val :=
    Nat.le_trans (relP.clock_inv.row_now_le at_ row hslot) hclk_le
  have hnow_eq : row.now = effective := by
    apply UScalar.eq_of_val_eq
    have hstep_v : ({ row with now := if effective > row.now then effective else row.now } : conn.Conn Bf Rn).now.val
        = effective.val := by
      show (if effective > row.now then effective else row.now).val = effective.val
      by_cases hgt : effective > row.now
      · simp only [hgt, ↓reduceIte]
      · have hnotlt : ¬ (row.now.val < effective.val) := hgt
        simp only [hgt, ↓reduceIte]; omega
    rw [hnow_cT, hstep_v]; exact Nat.max_self _
  have hrowTick : TcpLayerTopDataGeneralRowWith.rowTick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row effective = ok row :=
    rowTick_of_tickRun_fixed _ _ _ _ row effective hnow_eq hfixed
  have heff_t : effective.val = t := by
    change effective.val = r.clock l now
    rw [← clockP]
    change effective.val = max (Machines.callTime effective) (r.latest L1)
    rw [← relP.clock_inv.clock_eq, TcpLayerStepClock.callTime_of_lt hfar]
    exact (Nat.max_eq_left hclk_le).symm
  have hnow0 : row.now.val = r.clock L1 effective := by rw [clockP, hnow_eq, heff_t]
  obtain ⟨inc, hlast, hmatch, _⟩ := ((hRows.slot_wf at_ row hslot).connected h4t).matched
  obtain ⟨init, hcs_eq⟩ := List.getLast?_eq_some_iff.1 hlast
  have hst6 := TcpLayerTopCloseArrivePeerFin.open_data_state6 (st := row.state) openRow
  have hco : TcpLayerTopDataGeneralEnvTrace.CrossingOffers row inc.agreed inc.proto :=
    hmatch.crossing_offers h4t
  obtain ⟨rs, env⟩ := TcpLayerTopDataGeneralEnv.openEnv_of_slot hRows hslot hst6 hmatch
    (TcpLayerTopDataGeneralEnvTrace.envTrace_of_slot_of_crossingOffers hRows hR hslot hst6
      hlast hmatch hco)
  obtain ⟨hdp_eq, hsp_eq, hnet_m⟩ := TcpLayerTopCloseArriveUntaken.find_for_conn_ends mem base net
    decoded.fields.source_port decoded.fields.destination_port at_ row hfind hslot h4t
  have hnet_m_sym : TcpLayerTopCloseArriveUntaken.NetMatches net row.ends.network := by
    cases h1 : net <;> cases h2 : row.ends.network <;> rw [h1, h2] at hnet_m <;>
      unfold TcpLayerTopCloseArriveUntaken.NetMatches at hnet_m ⊢ <;>
      first | exact False.elim hnet_m | exact ⟨hnet_m.2.symm, hnet_m.1.symm⟩
  obtain ⟨_, _, _, haddr0, hnet0, _, _, hfam⟩ := TcpLayerTopCloseArriveUntaken.dg_addresses_ok dg
  rw [haddr] at haddr0; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective haddr0)
  rw [hnet] at hnet0; obtain rfl := Option.some.inj (Result.ok_injective hnet0)
  obtain ⟨hrem_a, hloc_a, hnet_pair⟩ :=
    TcpLayerTopCloseArriveCommon.pair_addrs_and_network_of_match hfam hnet_m_sym
  have hpair_eq : endsToPair row.ends = inc.pair := hmatch.pair_eq h4t
  rw [hpair_eq] at hrem_a hloc_a hnet_pair
  obtain ⟨_, hbytes_le, _, h4do, _⟩ := TcpLayerTopCloseArriveUntaken.decode_received_ok_hdr_facts hdec
  obtain ⟨sg, hseg, -, -, hseg_fl, -, -, hsg_at, hsg_text, -⟩ :=
    TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes h4do
  have hign_seg : syn_ignored sg.flags sy net = ok false := by rw [hseg_fl]; exact hign
  obtain ⟨hrecv, hrep, hsr, hsrcp, hdstp⟩ := TcpLayerTopCloseArriveClosingGo.takeSeg_facts hdec hseg
  let segSpec : Segment := TcpLayerTopDataGeneralGoHost.takeSeg hdec
  let arv : Arrival := TcpLayerTopCloseArriveCommon.dgArrival dg net segSpec
  let m : RecvMore := { localAddress := TcpLayerTopCloseArriveUntaken.toAddr dst, ipOptions := [] }
  have hloc_port : arv.segment.header.dstPort = inc.pair.localSocket.port := by
    rw [← hpair_eq]; change segSpec.header.dstPort = _; rw [hdstp]; unfold endsToPair; rw [hdp_eq]
  have hrem_port : arv.segment.header.srcPort = inc.pair.remoteSocket.port := by
    rw [← hpair_eq]; change segSpec.header.srcPort = _; rw [hsrcp]; unfold endsToPair; rw [hsp_eq]
  have hfl : segSpec.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val := hsr.flags
  have hfin_arv : arv.segment.header.flags.fin = false := by
    change segSpec.header.flags.fin = false
    rw [hfl, hseg_fl]
    have h1 := TcpLayerArrive.has_fin decoded.fields.flags
    rw [TcpLayerHas.has_eq] at h1
    have h0 : ((decoded.fields.flags &&& arrive.FIN) != 0#u8) = false := by
      apply Bool.eq_false_iff.mpr
      intro ht
      have hne : (decoded.fields.flags &&& arrive.FIN) ≠ 0#u8 := bne_iff_ne.mp ht
      have hv : (decoded.fields.flags.val &&& arrive.FIN.val) = 0 := by
        have hf := hfin_eq.symm; simp only [bne_eq_false_iff_eq] at hf; exact hf
      apply hne; apply UScalar.eq_of_val_eq; rw [UScalar.val_and]; exact hv
    rw [h0] at h1; exact (Result.ok_injective h1).symm
  obtain ⟨hdis_f, hsyn_lg⟩ := TcpLayerTopCloseArriveCommon.syn_ignored_false_facts hsy hign_seg hfl
  have hdisc : (TcpProtoSpec.discardsSyn arv ||
      (arv.segment.header.flags.syn && (TcpLayerTopCloseArriveUntaken.netSwap (TcpSegmentRfc.netOf net)).localGroup)) = false := by
    change (TcpProtoSpec.discardsSyn arv ||
      (segSpec.header.flags.syn && (TcpLayerTopCloseArriveUntaken.netSwap (TcpSegmentRfc.netOf net)).localGroup)) = false
    rw [hdis_f, hsyn_lg]; rfl
  have hnc : ∀ x : Rx, x.arrival = arv → TcpProtoSpec.crossingSynAck inc.proto x = false :=
    fun x _ => TcpProtoSpec.crossingSynAck_false_of_synchronized inc.agreed inc.proto x env.phase
  have hnd : TcpProtoSpec.Lookup.discardsIngress arv = false := by
    change (_ || TcpProtoSpec.discardsSyn (TcpLayerTopCloseArriveCommon.dgArrival dg net segSpec)) = false
    exact Bool.or_eq_false_iff.mpr ⟨unicast _ _ _ _ _ hb_eq haddr hnet, hdis_f⟩
  have hce' : (if TcpLayerTopCloseArriveClosingLastAck.sackUsed row decoded sg (TcpLayerTopCloseArriveCommon.dgCeBit dg) = true
      then TcpLayerTopCloseArriveCommon.dgCeBit dg else false) = true → arv.ce = true := by
    intro hc; change TcpLayerTopCloseArriveCommon.dgCeBit dg = true
    split at hc
    · exact hc
    · exact absurd hc (by decide)
  obtain ⟨ends, -, -, -, -⟩ := TcpLayerTopHandshakeRowSpecs.ends_of_spec net
    decoded.fields.source_port decoded.fields.destination_port
  obtain ⟨final, hopen_with, hrun⟩ := TcpLayerTopDataCloseDueCompose.arrive_open_with_sync_total_general
    row decoded sg bytes ends (TcpLayerTopCloseArriveCommon.dgCeBit dg) effective openRow hwf
    (hRows.cold_mask_sound _ _ hslot) env (TcpLayerTopDataGeneralPredictedStep.syn_acked_of_rows hRows hslot)
    (by omega) (by omega)
  have hrow_arr := TcpLayerTopDataGeneralRowWith.arrive_row_with_open_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row row base.key decoded sg bytes net decoded.fields.source_port decoded.fields.destination_port
    (TcpLayerTopCloseArriveCommon.dgCeBit dg) (TcpEffect.rowSynOffer row sg) effective hrowTick (TcpLayerTopCloseArrivePeerFin.open_data_open_with_state openRow)
  have harr : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row base.key decoded sg bytes net
      decoded.fields.source_port decoded.fields.destination_port (TcpLayerTopCloseArriveCommon.dgCeBit dg)
      (TcpEffect.rowSynOffer row sg) effective =
        ok (arrive.Reply.None, final) := by
    rw [hrow_arr]; exact hopen_with
  have hrow_far : row.now.val < seq.FAR.val := by rw [hnow_eq]; exact hfar
  have outcome := TcpLayerTopDataGeneralClassifyRun.classify_general_with config.receive_bytes key
    (TcpLayerTopCloseArriveUntaken.netSwap (TcpSegmentRfc.netOf net)) (bufLaw laws) (runsLaw laws) env effective.val
    (tcpOcts bytes.val) arv hsr (congrArg UScalar.val hnow_eq).symm hrecv hdisc hce' hrun hrow_far
  have hadvice : (row.retrans.negative_advice_owed || base.advice_owed) = base.advice_owed := by
    cases he : base.advice_owed with
    | false => rw [relP.host_queue.advice_owed_sound he at_ row hslot]; rfl
    | true => exact Bool.or_true _
  have hrep_base : (row.reports.pending || base.reports_owed) = base.reports_owed := by
    cases hro : base.reports_owed with
    | true => exact Bool.or_true _
    | false => rw [relP.host_queue.reports_owed_sound hro at_ row hslot]; rfl
  have hchallCount : row.incarnation.challenge.count.val ≤
      TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf config.receive_bytes key) inc.agreed
        (entries inc.log) row.incarnation.challenge.window_ms.val :=
    TcpLayerTopChallengeWire.challengeCount_of_rowReads config.receive_bytes key
      (hRowsPlus.reads hslot hlast) h4t
  cases outcome with
  | reset hnone hrecvR hseq hrst =>
    have hrst' : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = true := by rw [← hfl]; exact hrst
    obtain ⟨-, hres⟩ := TcpLayerTopDataGeneralOpenBranch.aogw_rst
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row sg bytes _ _ _ _ final hrun hrst'
    have hns' : row.incarnation.state ≠ conn.State.SynReceived := (TcpLayerTopCloseArrivePeerFin.open_data_state_ne openRow).2.2.2.1
    obtain ⟨pos, hpos, c', hres', hat, -, -⟩ := TcpLayerTopCloseArriveSyncSpec.arrive_reset_sync_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row sg.seq hns' env.next_lim env.wnd_le
    rw [hres] at hres'; obtain rfl := Result.ok_injective hres'
    have hsq : sg.seq.val < 4294967296 := by have := sg.seq.hBounds; simpa using this
    have hseq' : sg.seq.val = row.recv.next.val % 4294967296 := by
      have e : segSpec.header.seq = TcpLayerTopDataGeneralRx.rxRcvNxt row := hseq
      rw [hsr.seq, TcpLayerTopDataGeneralRx.rxRcvNxt, TcpLayerArrive.ofNat32_eq,
        Nat.mod_eq_of_lt hsq] at e; exact e
    have hpos_v : pos.val = row.recv.next.val := by
      have hlimv : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
      obtain ⟨p, hp, hpv⟩ := TcpLayerAcceptable.ok_of_spec
        (TcpLayerAcceptable.lift_seq_spec row.recv.next sg.seq (by have := env.next_lim; omega))
      rw [hpos] at hp; obtain rfl := TcpLayerArrive.ok_inj hp
      rw [hpv]; exact (TcpLayerAcceptable.at_next _ _ env.next_lo hsq).mpr hseq'
    obtain ⟨cm, hc', hdef0, hsound⟩ := hat (UScalar.eq_of_val_eq hpos_v)
    subst hc'
    obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ :=
      take_general_open_fixed_closed mem laws base net bytes sy (TcpLayerTopCloseArriveCommon.dgCeBit dg) effective
        hdec hseg hign_seg hfind hslot openRow hclk_le hfar hfixed harr rfl
    let xR : Rx := TcpLayerTopDataGeneralRx.openRx row effective.val (tcpOcts bytes.val) arv .reset
      false rs.queued none
    have hb : tcpReading.below (downs h) (.record b) =
        .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (xR.input m)) := by
      rw [hb_eq]; exact TcpLayerTopCloseArriveClosingGo.below_of_dgArrival h proto dg haddr hnet hbytes rfl rfl hrem_a.symm hloc_a.symm
    have hchallenge := TcpLayerTopHandshakeSynRecvArmOtherRx.challengeArrivalOk_openRx
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row (tcpOcts bytes.val) arv .reset false rs.queued false
      (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig inc.agreed (entries inc.log)
      hmatch.settings_reads.2.1 hmatch.settings_reads.2.2.1 hchallCount
      (fun ht => absurd ht (by decide)) (fun ht => absurd ht (by decide))
    rw [hnow_eq] at hchallenge
    have hnr : row.reset = conn.Reset.None := hRows.live_no_reset at_ row hslot (TcpLayerTopCloseArrivePeerFin.open_data_state_ne openRow).1
    let afterR : Tcp M Bf Rn Rw Ow := { base with
      clock := effective
      rows := rows_final
      reports_owed := true || (row.reports.pending || base.reports_owed)
      advice_owed := row.retrans.negative_advice_owed || base.advice_owed }
    have H := TcpLayerTopDataArriveRst.arrive_reset_step_rel (x := xR) (m := m) (s' := afterR)
      (now := effective) (b := b) (rep := .aborted) (crep := .Aborted)
      relP hR hRows hNb hDue hslot h4t (TcpLayerTopCloseArrivePeerFin.open_data_state_ne openRow).2.1
      (by rw [env.phase]; intro h0; cases h0) hcs_eq hmatch rfl
      ((congrArg UScalar.val hnow_eq).symm.trans hnow0)
      hb ⟨hloc_port, hrem_port, hloc_a.symm⟩
      (fun hr => absurd hr (by simp [xR, arv, TcpLayerTopCloseArriveCommon.dgArrival,
        TcpLayerTopDataGeneralRx.openRx]))
      ⟨hnd, rfl, (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff hR hRows inc.pair).mpr
        ⟨at_, row, hslot, h4t, hpair_eq⟩⟩
      hchallenge
      (fun net' hnet' => by rw [hnet_pair] at hnet'; obtain rfl := Option.some.inj hnet'; exact hrecvR)
      (by
        change effective.val = max (Machines.callTime effective) base.clock.val
        rw [TcpLayerStepClock.callTime_of_lt hfar]; exact (Nat.max_eq_left hclk_le).symm)
      rfl rfl rfl rfl rfl rfl hadvice rfl rfl hcount hotherF hrowF
      rfl rfl (by show TcpLayerTopCloseSpec.resetOwes row.reset = false; rw [hnr]; rfl) rfl
      (fun hadv => relP.host_queue.advice_owed_sound hadv at_ row hslot)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hwf.challenge_le rfl (Or.inl ⟨rfl, rfl⟩)
      (by unfold resetReport; rw [env.phase]; rfl) rfl rfl rfl
      (TcpLayerTopCloseHelpers.ringWf_clear hwf.recv_ring) (TcpLayerTopCloseHelpers.ringWf_clear hwf.send_ring)
      rfl rfl rfl rfl rfl rfl hdef0 hsound hrow_le_eff
    obtain ⟨hR1, hAt, hOT⟩ := H
    let ev1 : CallsEv Msg :=
      .host (.conn (slotRecordId at_ row) ⟨some inc.pair, none, .entry (.received xR m)⟩)
    let ev2 : CallsEv Msg :=
      .queueReport (slotRecordId at_ row) ((tcpHostForm config.receive_bytes key (tcpCookieTags none)).clock l now) .aborted
    rw [clockP] at hR1 hAt hOT
    exact ⟨at_, afterR, [ev1, ev2], htake, hR1, hAt, hOT⟩
  | nonProc act ceHon throttled _ hact hrecvN hrowN hece hreply hthrottle hinv_at =>
    have hne : act ≠ .process := by rcases hact with rfl | rfl <;> decide
    obtain ⟨ak, ow, ch, ece, cm, invAt, rfl⟩ : ∃ ak ow ch ece cm invAt,
        final = TcpLayerTopDataGeneralClassify.owing row ak ow ch ece cm invAt :=
      ⟨_, _, _, _, _, _, hrowN.eq⟩
    obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ :=
      take_general_open_fixed_row mem laws base net bytes sy (TcpLayerTopCloseArriveCommon.dgCeBit dg) effective
        hdec hseg hign_seg hfind hslot openRow hclk_le hfar hfixed harr
        ⟨(TcpLayerTopCloseArrivePeerFin.open_data_state_ne openRow).1,
         (TcpLayerTopCloseArrivePeerFin.open_data_state_ne openRow).2.2.1⟩
    let xN : Rx := TcpLayerTopDataGeneralRx.openRxWithThrottle row effective.val
      (tcpOcts bytes.val) arv act ceHon rs.queued none throttled
    have hb_read : tcpReading.below (downs h) (.record b) =
        .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (xN.input m)) := by
      rw [hb_eq]
      exact TcpLayerTopCloseArriveClosingGo.below_of_dgArrival h proto dg haddr hnet hbytes rfl rfl hrem_a.symm hloc_a.symm
    have hchallenge := TcpLayerTopHandshakeSynRecvArmOtherRx.challengeArrivalOk_openRx
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row (tcpOcts bytes.val) arv act ceHon rs.queued throttled
      (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig inc.agreed (entries inc.log)
      hmatch.settings_reads.2.1 hmatch.settings_reads.2.2.1 hchallCount
      (fun _ hp => by
        change TcpProtoSpec.invalidAckPaced _ _ inc.proto _ = true
        rw [← TcpLayerTopInv.invalidAckWithinPace_eq_paced hmatch.invalid_ack_sync h4t hrow_far
          config.receive_bytes key rfl]
        exact hp)
      (fun ht => (hthrottle ht).2.2)
    rw [hnow_eq] at hchallenge
    have hon_of : row.agreed.stamps = conn.Stamps.On → TcpLayerTopDataGeneralRx.rxTsOn row = true := by
      intro hst
      show (match row.agreed.stamps with | .On => true | .Off => false) = true
      rw [hst]
    have hnss : row.state ≠ .SynSent := (TcpLayerTopCloseArrivePeerFin.open_data_state_ne openRow).2.2.2.2
    have hts' : (TcpLayerTopDataGeneralClassify.owing row ak ow ch ece cm invAt).agreed.stamps =
        conn.Stamps.On →
        ∀ tc, TcpProtoSpec.tsState inc.agreed (inc.proto ++ [.received xN]) = some tc →
          tc.st.tsRecent = UInt32.ofNat
            (TcpLayerTopDataGeneralClassify.owing row ak ow ch ece cm invAt).ts_recent.val ∧
          tc.st.lastAckSent = UInt32.ofNat
            (TcpLayerTopDataGeneralClassify.owing row ak ow ch ece cm invAt).last_ack_sent.val ∧
          tc.lastRecordMs =
            (TcpLayerTopDataGeneralClassify.owing row ak ow ch ece cm invAt).recv_cold.ts_recent_at.val ∧
          (tc.st.tsRecentValid = false →
            TcpProtoSpec.tsIdleLimitMs <
              (TcpLayerTopDataGeneralClassify.owing row ak ow ch ece cm invAt).now.val -
              (TcpLayerTopDataGeneralClassify.owing row ak ow ch ece cm invAt).recv_cold.ts_recent_at.val) ∧
          (TcpLayerTopDataGeneralClassify.owing row ak ow ch ece cm invAt).last_ack_sent.val ≤
            (TcpLayerTopDataGeneralClassify.owing row ak ow ch ece cm invAt).recv.next.val ∧
          (TcpLayerTopDataGeneralClassify.owing row ak ow ch ece cm invAt).recv.edge.val -
            (TcpLayerTopDataGeneralClassify.owing row ak ow ch ece cm invAt).last_ack_sent.val ≤ 1073741824 := by
      intro hst tc htc
      have hT := TcpLayerTopDataGeneralRx.tsState_snoc_open_stay inc.agreed inc.proto row
        (TcpLayerTopDataGeneralClassify.owing row ak ow ch ece cm invAt) _
        env.peer_syn env.paws env.ts_now env.ts_some env.ts_sync rfl hne rfl rfl rfl (Nat.le_refl _)
        (hon_of hst) tc htc
      have hts := hmatch.ts_sync h4t hst
      obtain ⟨tc0, htc0⟩ := Option.isSome_iff_exists.mp (hts.1 hnss)
      have h6 := hts.2.2.2.2.2.2 tc0 htc0
      exact ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2, h6.2.2.2.2.1, h6.2.2.2.2.2⟩
    have hece' : eceOn (inc.proto ++ [.received xN]) = true ↔
        (TcpLayerTopDataGeneralClassify.owing row ak ow ch ece cm invAt).ecn.ece_owed = true := by
      show eceOn (inc.proto ++ [.received _]) = true ↔ ece = true
      rw [TcpLayerTopCloseArriveOpenFinRfc.eceOn_snoc_received_open]
      simp only [xN, TcpLayerTopDataGeneralRx.openRxWithThrottle, TcpLayerTopDataGeneralRx.openRx]
      have hece2 : ece = (row.ecn.ece_owed || ceHon) := hece
      have hbeq : (act == .process) = false := by simpa using hne
      cases ceHon with
      | true => simp [hece2]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, hbeq, Bool.and_false]
        rw [hece2, Bool.or_false]
        exact (hmatch.ecn_sync h4t).2.2.2.1
    have hrep_owed : ((TcpLayerTopDataGeneralClassify.owing row ak ow ch ece cm invAt).reports.pending ||
        (row.reports.pending || base.reports_owed)) = base.reports_owed := by
      show (row.reports.pending || (row.reports.pending || base.reports_owed)) = base.reports_owed
      rw [hrep_base, hrep_base]
    let afterN : Tcp M Bf Rn Rw Ow := { base with
      clock := effective
      rows := rows_final
      reports_owed := (TcpLayerTopDataGeneralClassify.owing row ak ow ch ece cm invAt).reports.pending ||
        (row.reports.pending || base.reports_owed)
      advice_owed := row.retrans.negative_advice_owed || base.advice_owed }
    have H := TcpLayerTopDataArriveRfcCore.arrive_nonProcess_step_rel (hlast_ka := rfl)
      (hdrop_ack := fun _ received => absurd received (TcpLayerTopCloseArrivePeerFin.open_data_state_ne openRow).2.2.2.1)
      (x := xN) (m := m)
      (s' := afterN) (now := effective) (b := b)
      relP hR hRows hNb hDue hslot h4t (TcpLayerTopCloseArrivePeerFin.open_data_state_ne openRow).2.1
      (by rw [env.phase]; intro h0; cases h0) hcs_eq hmatch hact.symm
      (fun _ => TcpLayerTopDataGeneralRxAction.passiveSynRetry_of_synchronized _ _ _ env.phase) (hnc xN rfl)
      (fun rs' hrs' => by rw [env.rcv] at hrs'; obtain rfl := Option.some.inj hrs'; rfl)
      ((congrArg UScalar.val hnow_eq).symm.trans hnow0) hb_read ⟨hloc_port, hrem_port, hloc_a.symm⟩
      (fun hr => absurd hr (by simp [xN, arv, TcpLayerTopCloseArriveCommon.dgArrival,
        TcpLayerTopDataGeneralRx.openRxWithThrottle, TcpLayerTopDataGeneralRx.openRx]))
      ⟨hnd, rfl, (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff hR hRows inc.pair).mpr
        ⟨at_, row, hslot, h4t, hpair_eq⟩⟩
      hchallenge
      (fun net' hnet' => by rw [hnet_pair] at hnet'; obtain rfl := Option.some.inj hnet'; exact hrecvN)
      (by
        change effective.val = max (Machines.callTime effective) base.clock.val
        rw [TcpLayerStepClock.callTime_of_lt hfar]; exact (Nat.max_eq_left hclk_le).symm)
      rfl rfl rfl rfl rfl hrep_owed hadvice rfl rfl hcount
      hotherF hrowF
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl
      hrowN.challenge_le (by change row.now.val ≤ effective.val; rw [hnow_eq])
      (Nat.le_refl _) hrowN.deferred hrowN.cold hrowN.owes_mono
      hrowN.ack_mono (fun h0 => Or.inl (hreply h0).1) (fun h0 => (hreply h0).2) hts' hece'
      (TcpLayerTopInv.invalidAckSync_snoc_received_proto hmatch.invalid_ack_sync h4t hrow_far
        (congrArg UScalar.val hnow_eq).symm hinv_at)
    obtain ⟨hR1, hAt, hOT⟩ := H
    let evN : CallsEv Msg :=
      .host (.conn (slotRecordId at_ row) ⟨some inc.pair, none, .entry (.received xN m)⟩)
    rw [clockP] at hAt hOT
    exact ⟨at_, afterN, [evN], htake, hR1, hAt, hOT⟩
  | ackStage hverd hflags hact hstep _ hchecks =>
    obtain ⟨ack, step, c2, hgo, hlift, hlo, hhi, -, -⟩ := hstep
    have hstepGo : step = .Go :=
      TcpLayerTopCloseArrivePeerFin.open_data_ack_always_go (c := row) openRow hwf
        (hRows.cold_mask_sound _ _ hslot) hlift ⟨hlo, hhi⟩ hgo
    subst hstepGo
    obtain ⟨o', back', erow', emut'⟩ := laws.rows.1 base.rows at_
    have hr0 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row base.rows at_ = ok (some row) := by
      obtain ⟨_, _, _, hr⟩ := hslot; exact hr
    rw [hr0] at erow'; obtain rfl := TcpLayerArrive.ok_inj erow'
    obtain ⟨ecount', eread'⟩ := laws.rows.2.1 base.rows at_ row back' emut' final
    let s' : Tcp M Bf Rn Rw Ow := { base with
      clock := effective
      rows := back' (some final)
      reports_owed := final.reports.pending || (row.reports.pending || base.reports_owed)
      advice_owed := row.retrans.negative_advice_owed || base.advice_owed }
    have hrep' : s'.reports_owed = (base.reports_owed || row.reports.pending || final.reports.pending) := by
      change (final.reports.pending || (row.reports.pending || base.reports_owed)) =
        (base.reports_owed || row.reports.pending || final.reports.pending)
      cases final.reports.pending <;> cases row.reports.pending <;> cases base.reports_owed <;> rfl
    have hclk' : s'.clock.val = r.clock L1 effective := by rw [clockP]; exact heff_t
    have hother' : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row base.rows j := by
      intro j hj; change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back' (some final)) j = _
      rw [eread']; simp only [hj, ↓reduceIte]
    have hat' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some final) := by
      change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back' (some final)) at_ = _
      rw [eread']; simp
    have hRecs_row : RowRecords (runsLaw laws) row inc :=
      ⟨hRowsPlus.recovery hslot hlast, hRowsPlus.reads hslot hlast,
       hRowsPlus.path hslot hlast, hRowsPlus.sack hslot hlast⟩
    have hce_back : (if TcpLayerTopCloseArriveClosingLastAck.sackUsed row decoded sg (TcpLayerTopCloseArriveCommon.dgCeBit dg) = true
        then TcpLayerTopCloseArriveCommon.dgCeBit dg else false) = true → arv.ce = true := hce'
    have hce_fwd : arv.ce = true → row.agreed.ecn = .On →
        (if TcpLayerTopCloseArriveClosingLastAck.sackUsed row decoded sg (TcpLayerTopCloseArriveCommon.dgCeBit dg) = true
        then TcpLayerTopCloseArriveCommon.dgCeBit dg else false) = true :=
      fun harv hecn => sackUsed_ce_back row decoded sg (TcpLayerTopCloseArriveCommon.dgCeBit dg)
        (by exact harv) hecn
    obtain ⟨ceHon, q, samp, rest, inc', urg, hout⟩ :=
      goPlus (m := m) relP hR hRows hNb hDue hslot openRow hcs_eq hmatch hRecs_row env
        hnow0 hrecv hdec hseg rfl rfl hrep hdisc hce_back hce_fwd hnet_pair hloc_a.symm
        hloc_port hrem_port rfl hverd.1 hverd.2
        hflags.1 hflags.2.1 hflags.2.2 hfin_arv hnd (by rw [hnow_eq]; exact hact) hgo hrun
        (TcpLayerTopDataArriveQuietInputs.runSack_arg_of_take _ _ hdec hseg hflags.2.2)
        hclk' rfl rfl rfl rfl rfl
        hrep' hadvice rfl rfl ecount' hother' hat'
    have hb : tcpReading.below (downs h) (.record b) =
        .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address
          ((TcpLayerTopDataGeneralRx.openRx row row.now.val (tcpOcts bytes.val) arv .process
            ceHon q samp).input m)) := by
      rw [hb_eq]; exact TcpLayerTopCloseArriveClosingGo.below_of_dgArrival h proto dg haddr hnet hbytes rfl rfl hrem_a.symm hloc_a.symm
    obtain ⟨relS', atS', onS'⟩ := TcpLayerTopDataGeneralGo.arrive_process_step_rel_of_out (hss := Or.inl (TcpLayerTopCloseArrivePeerFin.open_data_state_ne openRow).2.2.2.2) (handoffIssued := Or.inl (TcpLayerTopCloseArrivePeerFin.open_data_state_ne openRow).2.2.2.1) relP hR
      hRows hNb hDue hslot h4t hcs_eq hmatch hb hout
      (by
        change effective.val = max (Machines.callTime effective) base.clock.val
        rw [TcpLayerStepClock.callTime_of_lt hfar]; exact (Nat.max_eq_left hclk_le).symm)
      rfl rfl rfl rfl rfl hrep' hadvice rfl rfl ecount' hother' hat'
    obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ :=
      take_general_open_fixed_row mem laws base net bytes sy (TcpLayerTopCloseArriveCommon.dgCeBit dg) effective
        hdec hseg hign_seg hfind hslot openRow hclk_le hfar hfixed harr
        ⟨hout.not_closed, hout.not_listen⟩
    let afterP : Tcp M Bf Rn Rw Ow := { base with
      clock := effective
      rows := rows_final
      reports_owed := final.reports.pending || (row.reports.pending || base.reports_owed)
      advice_owed := row.retrans.negative_advice_owed || base.advice_owed }
    have hobs' : TcpLayerTopDataGeneralDefs.TcpObsEq mem afterP s' := by
      refine ⟨rfl, hcount.trans ecount'.symm, fun j => ?_⟩
      by_cases hj : j = at_
      · subst hj; rw [hrowF, hat']
      · rw [hotherF j hj, hother' j hj]
    let esP : List (CallsEv Msg) := TcpLayerTopDataGeneralProcEvs.procEv (slotRecordId at_ row) inc.pair
      (TcpLayerTopDataGeneralRx.openRx row row.now.val (tcpOcts bytes.val) arv .process ceHon q samp) m ::
      rest
    have relA : TcpTopRel mem laws config key none afterP (L1 ++ esP) (h ++ [.below b]) :=
      TcpLayerTopDataGeneralDefs.tcpTopRel_of_obsEq hobs' relS'
    rw [clockP] at atS' onS'
    exact ⟨at_, afterP, esP, htake, relA, atS', onS'⟩

/-- **Kept-tick arm over `TcpTopInvPlus`**: dispatches a non-closing due tick on
an open data row (`Established`, `FinWait1`, `FinWait2`, `CloseWait`) to
`dataStillDue_plus` or the shared quiet arrival at `after1`. -/
theorem open_data_kept_arm_plus
    (goPlus : (DataQuietGoPlusStep cookieKey))
    {s after1 : Tcp M Bf Rn Rw Ow} {l events : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) {at_ : Usize} {row current : conn.Conn Bf Rn}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {sy : Syns} {ce : Bool} {rows : Rw}
    (openRow : IsOpenDataState row.state)
    (due : row.timers.wake.val ≤ (effNow s now).val ∧ row.timers.wake.val < seq.FAR.val)
    (unicast : DestinationUnicast b)
    (relS : TcpTopRel mem laws config key cookieKey { s with rows := rows } l h)
    (hex : ∃ proto dg src dst decoded,
      b = .Upward (.Transport proto dg) ∧
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) ∧
      network_of src dst = ok (some net) ∧
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes ∧
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) ∧
      syns_of dg = ok sy ∧ syn_ignored decoded.fields.flags sy net = ok false ∧
      Tcp.find_for mem { s with rows := rows } net decoded.fields.source_port
        decoded.fields.destination_port = ok (some at_) ∧
      SlotSome mem { s with rows := rows } at_ row ∧ ce_of net dg = ok ce)
    (targetS : TargetsRow mem { s with rows := rows } b at_ row false)
    (publicRun : ∀ r final, Tcp.take_general mem { s with rows := rows } net bytes sy ce now =
        ok (r, final) →
      (tcpTakes mem).arrive s now b = ok (.Done, final))
    (hstep : Tcp.step_clock mem { s with rows := rows } now =
      ok (effNow ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now,
        stepped ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now))
    (htick : Tcp.tick_row_for_take mem (stepped ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now) at_
      (effNow ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now) = ok (false, after1))
    (frame : TickFrame mem (stepped ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now) after1 at_)
    (curSlot : SlotSome mem after1 at_ current)
    (curState : current.state = row.state)
    (Hplus : TcpTopInvPlus mem laws config key cookieKey after1 (l ++ events) h)
    (at1 : (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).At
      (effNow ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now).val events)
    (on1 : OnTime (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)) l events
      (effNow ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now).val
      (effNow ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) now).val)
    [noCookie : NoCookieKey cookieKey] :
    ArriveObl mem laws config key cookieKey s l h now b := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  have rel1 := Hplus.toRel
  obtain ⟨cs1, reads1, rowsPlus1, nb1, due1⟩ := Hplus.witness
  have rows1 := rowsPlus1.1
  obtain ⟨proto, dg, src, dst, decoded, hb, ha, hn, hd, hdecode, hsy, hign, hfind, hslot, hce⟩ := hex
  generalize hbase : ({ s with rows := rows } : Tcp M Bf Rn Rw Ow) = base
    at relS hstep htick frame hfind hslot targetS publicRun at1 on1
  have heffs : effNow base now = effNow s now := by rw [← hbase]; rfl
  have due' : row.timers.wake.val ≤ (effNow base now).val ∧ row.timers.wake.val < seq.FAR.val := by
    rw [heffs]; exact due
  have hstepped : stepped base now = { base with clock := effNow base now } := by
    unfold stepped effNow; split_ifs <;> rfl
  have heffT : (effNow base now).val = (tcpHostForm config.receive_bytes key (tcpCookieTags none)).clock l now := by
    rw [effNow_val]; unfold Machines.Rfc.clock; rw [← relS.clock_inv.clock_eq]
  have slotC : SlotSome mem (stepped base now) at_ row := by rw [hstepped]; exact hslot
  obtain ⟨oC, backC, hreadC, hmutC⟩ := laws.rows.1 (stepped base now).rows at_
  obtain ⟨-, -, -, hrC⟩ := slotC
  rw [hrC] at hreadC
  obtain rfl := ok_inj hreadC
  obtain ⟨csA, -, hRowsA, hNbA, hDueA⟩ := relS.witness
  have h4t : HasFourTuple row.state := open_four openRow
  have hwfA := TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv hRowsA hslot
  have a17 := (hwfA.connected h4t).config_valid
  have a18 := (hwfA.connected h4t).estimate_bounded
  have a26 := (hwfA.connected h4t).congestion_wf
  have hnsA : ({ row with now := if effNow base now > row.now then effNow base now else row.now } :
      conn.Conn Bf Rn).incarnation.state ≠ .SynReceived := (open_ne openRow).2.2.1
  obtain ⟨cT, htc, -, -, -, -, -, -, -, -, -, hendsT, -, -⟩ :=
    TcpLayerTopDataTick.output_tick_spec (bufLaw laws) (runsLaw laws)
      ({ row with now := if effNow base now > row.now then effNow base now else row.now } : conn.Conn Bf Rn)
      (effNow base now) hnsA hwfA.send_ring hwfA.recv_ring a26.1 a17 a18
  have hrun : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row (effNow base now) cT := by
    unfold TickRun
    simp only [show ((row.timers.wake.val ≤ (effNow base now).val ∧ row.timers.wake.val < seq.FAR.val) ∨
      (effNow base now = seq.FAR ∧ row.incarnation.tw_at_far = true)) from Or.inl due', ↓reduceIte]
    exact htc
  have htickC := tick_row_for_take_spec mem (stepped base now) at_ (effNow base now) row cT backC hmutC hrun
  obtain ⟨-, hafter⟩ := Prod.mk.inj (ok_inj (htick.symm.trans htickC))
  have hclk1 : after1.clock = effNow base now := frame.clock.trans (by rw [hstepped])
  obtain ⟨-, hrdC⟩ := laws.rows.2.1 (stepped base now).rows at_ row backC hmutC cT
  have hrow1 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after1.rows at_ = ok (some cT) := by
    rw [hafter]; change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (backC (some cT)) at_ = ok (some cT)
    rw [hrdC]; simp
  obtain ⟨o1, back1, hread1, hmut1⟩ := laws.rows.1 after1.rows at_
  rw [hrow1] at hread1; obtain rfl := ok_inj hread1
  obtain ⟨n1, hn1, hlt1, hcur⟩ := curSlot
  rw [hrow1] at hcur; obtain rfl := Option.some.inj (ok_inj hcur)
  have cSlot1 : SlotSome mem after1 at_ cT := ⟨n1, hn1, hlt1, hrow1⟩
  have hkept : cT.state = row.state := curState
  have open1 : IsOpenDataState cT.state := by rw [hkept]; exact openRow
  have premA : TcpLayerTopCloseArriveClosingTick.TickPremises row :=
    TcpLayerTopTimersTickCloseRow.tick_premises
      (slotInv_of_invs relS.clock_inv relS.host_queue hRowsA hNbA hDueA hslot) h4t
  have prem1 : TcpLayerTopCloseArriveClosingTick.TickPremises cT :=
    TcpLayerTopTimersTickCloseRow.tick_premises
      (slotInv_of_invs rel1.clock_inv rel1.host_queue rows1 nb1 due1 cSlot1) (open_four open1)
  have hwakeA := hNbA.timers_wake_eq at_ row hslot
  have hleA : row.now.val ≤ (effNow base now).val := by
    have h1 := relS.clock_inv.row_now_le at_ row hslot
    rw [effNow_val]; omega
  have hstepA : ({ row with now := if effNow base now > row.now then effNow base now else row.now } :
      conn.Conn Bf Rn).now.val ≤ (effNow base now).val := by
    show (if effNow base now > row.now then effNow base now else row.now).val ≤ _
    by_cases hgt : effNow base now > row.now
    · simp only [hgt, ↓reduceIte]; exact Nat.le_refl _
    · simp only [hgt, ↓reduceIte]; exact hleA
  obtain ⟨hnow1, hset1, hka1⟩ := tick_settles_open
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    ({ row with now := if effNow base now > row.now then effNow base now else row.now } : conn.Conn Bf Rn)
    cT (effNow base now) premA openRow hstepA hwakeA due' htc hkept
  have hfixed := tick_fixed_open
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    cT (effNow base now) prem1 open1 hnow1 hset1 hka1
  have hfindAfter : ∀ (net' : fictionet_proto_tcp.segment.Network) (sp dp : U16),
      Tcp.find_for mem base net' sp dp = ok (some at_) →
      Tcp.find_for mem after1 net' sp dp = ok (some at_) := by
    intro net' sp dp hf
    have hfC : Tcp.find_for mem (stepped base now) net' sp dp = ok (some at_) := by
      rw [hstepped]
      exact TcpLayerTopDataTake.find_for_congr mem base _ net' _ _ rfl (fun _ => rfl) _ hf
    refine find_for_congr_match mem net' _ _ frame.count ?_ hfC
    intro j
    by_cases hj : j = at_
    · subst hj
      exact Or.inr ⟨cT, row, hrow1, hrC,
        matches_peer_open_congr cT row net' _ _ hkept hendsT openRow⟩
    · exact Or.inl (frame.other j hj)
  have hfind1 := hfindAfter net _ _ hfind
  have targets1 : TargetsRow mem after1 b at_ cT false := by
    obtain ⟨p', d', a', z', n', bs', dec', sy'', hb', ha', hn', hd', hdec', hsy', hign', hfind',
      -, hfin'⟩ := targetS
    exact ⟨p', d', a', z', n', bs', dec', sy'', hb', ha', hn', hd', hdec', hsy', hign',
      hfindAfter n' _ _ hfind', cSlot1, hfin'⟩
  obtain ⟨relP, atP, onP, clockP⟩ := prelude_step rel1 hclk1 ce _ rfl
  have HplusP : TcpTopInvPlus mem laws config key none after1
      ((l ++ events) ++ if ce then [] else [.clockTick ((tcpHostForm config.receive_bytes key (tcpCookieTags none)).clock (l ++ events) (effNow base now))])
      h := by
    cases ce with
    | true => simpa only [↓reduceIte, List.append_nil] using Hplus
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hcsStep := TcpLayerTopDataArrivePrep.tcpTopRel_clock_step_core_with (effNow base now) []
        rfl rfl rfl rfl rel1 reads1 rows1 nb1 due1
      have hsClk : TcpLayerStepClock.stepped after1 (effNow base now) = after1 :=
        TcpLayerStepClock.stepped_of_le after1 _ (by rw [hclk1]; exact TcpLayerStepClock.callTime_le _)
      rw [hsClk, List.append_nil] at hcsStep
      exact ⟨hcsStep.1.kept, hcsStep.1.clock_inv, hcsStep.1.host_queue,
        ⟨cs1, hcsStep.2.2.2.1, ⟨hcsStep.2.2.2.2.1, rowsPlus1.2⟩,
          hcsStep.2.2.2.2.2.1, hcsStep.2.2.2.2.2.2⟩, hcsStep.1.no_wire_close, hcsStep.1.no_rtt_cleared, hcsStep.1.open_first⟩
  have heffAfter1 : (effNow after1 (effNow base now)).val = (effNow base now).val := by
    rw [effNow_val, hclk1]; clock_max
  have notdue : ¬ (cT.timers.persist.val ≤ (effNow base now).val ∧ cT.timers.persist.val < seq.FAR.val) →
      ¬ (cT.timers.wake.val ≤ (effNow after1 (effNow base now)).val ∧
        cT.timers.wake.val < seq.FAR.val) := by
    rw [heffAfter1]
    intro hper hw
    obtain ⟨-, sUt, -, sRet, sAck, -, sWake⟩ := hset1
    obtain ⟨-, -, -, -, -, -, -, -, -, pIdle, -, -⟩ := prem1
    have twQuiet := TcpLayerTopDataArriveDueKeep.openClosingTimer_not_reached cT (effNow base now)
      (open_ne open1).2.1 (fun inactive => (nb1.time_wait_only at_ cT cSlot1 inactive).1) hka1.2
    have hka' : ¬ (cT.keep_alive_at.val ≤ (effNow base now).val ∧ cT.keep_alive_at.val < seq.FAR.val) := hka1.1
    omega
  obtain ⟨i', A', es', htake1, relA, atA, onA⟩ :=
    if hper : cT.timers.persist.val ≤ (effNow base now).val ∧ cT.timers.persist.val < seq.FAR.val then
      dataStillDue_plus goPlus (effNow base now) b proto dg src dst net bytes sy ce after1
        (effNow base now) at_ cT hb ha hn hd hsy hce unicast
        (le_of_eq (congrArg UScalar.val hclk1)) (by rw [← hclk1]; exact rel1.clock_inv.clock_lt_far)
        HplusP clockP targets1 open1 hfixed hper
    else
      dataQuiet_open_step_plus (effNow base now) (effNow base now) b
        proto dg src dst net bytes sy ce at_ cT hb ha hn hd unicast hsy hce
        HplusP clockP targets1 open1 (notdue hper) goPlus
  have hclk0 : Tcp.step_clock mem base now =
      ok (effNow base now, { base with clock := effNow base now }) := by
    rw [hstep, hstepped]
  have hfind0 : Tcp.find_for mem { base with clock := effNow base now } net
      decoded.fields.source_port decoded.fields.destination_port = ok (some at_) :=
    TcpLayerTopDataTake.find_for_congr mem base _ net _ _ rfl (fun _ => rfl) _ hfind
  have htick0 : Tcp.tick_row_for_take mem { base with clock := effNow base now } at_
      (effNow base now) = ok (false, after1) := by
    rw [← hstepped]; exact htick
  obtain ⟨_, _, _, h4do, _⟩ := TcpLayerTopCloseArriveUntaken.decode_received_ok_hdr_facts hdecode
  obtain ⟨sg, hseg, -, -, hseg_fl, -⟩ := TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes h4do
  have hign_seg : syn_ignored sg.flags sy net = ok false := by rw [hseg_fl]; exact hign
  have hrep : cT.reports.pending = true → after1.reports_owed = true := by
    intro hp; rw [hafter]; simp [TcpLayerTickRowForTake.raiseFlags, hp]
  have hadv : cT.retrans.negative_advice_owed = true → after1.advice_owed = true := by
    intro hp; rw [hafter]; simp [TcpLayerTickRowForTake.raiseFlags, hp]
  obtain ⟨A, htake0, obs⟩ := take_general_retake mem laws base after1 net bytes sy ce now
    (effNow base now) hdecode hseg hign_seg hclk0 hfind0 htick0 hclk1 hmut1 open1 hfixed hrep hadv
    rel1.clock_inv.owed_cap_pos rel1.clock_inv.owed_cap_ok rel1.clock_inv.owed_len_le
    rel1.clock_inv.owed_start_lt hfind1 htake1
  obtain ⟨i2, A2, es, htake2, relF, atF, onF⟩ :=
    keep_finish (L0 := l) htake0 obs relA at1 on1 atP onP atA onA heffT
      ((clock_of_rel rel1 hclk1).trans heffT)
  exact ⟨.Done, A2, publicRun _ _ htake2, trivial,
    Or.inl ⟨es, relF, atF, onF, (fun h => by cases h), (fun _ h => by cases h)⟩⟩

end StillDuePlus

section TopPlus

variable {cookieKey : Option TcpCookieKey}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

#print axioms dataStillDue_plus

#print axioms open_data_kept_arm_plus

end TopPlus

end TcpLayerTopDataArriveDuePlus
