import TcpLayer.Lemmas.Timers.ProbeOwedLate
import TcpLayer.Lemmas.Handshake.Arrive.Base.CeRouteQuiet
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
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Challenge.Wire.ConnectedSynRecvOfRoutesOfTcpTopInvPlus
import TcpLayer.Lemmas.Close.Arrival.Route.ArriveCloseTransport
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.CloseRun
import TcpLayer.Lemmas.Close.Arrive.Closing.LastAck.DecodeReceivedSegFacts
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinKeptJoinStep
import TcpLayer.Lemmas.Close.Arrive.PeerFin.PeerFinGoStep
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveOpenGeneralWithSyncSpec
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeWithCePhase3ToGeneralReceived
import TcpLayer.Lemmas.Close.Helpers.StateOfSnocAbortRstTcbs
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCubicSync
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvRtoHold
import TcpLayer.Lemmas.Data.Arrive.RfcCore.Step.ArriveNonProcessStepRel
import TcpLayer.Lemmas.Data.Arrive.Rst.ArriveResetStepRel
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Classify.Run.ArriveOpenOptionsAdvancingAckWithBackedFin
import TcpLayer.Lemmas.Data.General.Defs
import TcpLayer.Lemmas.Data.General.Env
import TcpLayer.Lemmas.Data.General.Env.Trace
import TcpLayer.Lemmas.Data.General.Env.Trace.Syn
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.RowWith
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.Take.FindForCongr
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveReadyOfTakeWithCe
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
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Timers.Tick.Now
import TcpLayer.Lemmas.Timers.Tick.Rfc.RmiEcnHoldClear
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Effect.Tcp.TransportNetwork

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralDefs
  (TcpObsEq tcpTopRel_of_obsEq)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (ProcOut UrgentSet segRel_of_take connectionPortsOk_snoc_rx)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep)
open TcpLayerTopDataGeneralGoAdvReact
  (AdvReactionOk CrossingAckCompatible burstEs advRest)
open TcpLayerTopDataGeneralGoAdvCong
  (OpenAck open_ack_step adv_open_congestion headEs headEs_quiet3)
open TcpLayerTopDataGeneralGoAdvCongCc (LossKeep adv_open_congestion_cc adv_ece_congestion
  adv_cong_sync_open_cc adv_cong_sync_quiet adv_prev_loss_proc cc_ack_of PartialAck FullAck
  adv_fast_congestion adv_cong_sync_partial adv_cong_sync_full adv_prev_loss_partial
  adv_prev_loss_full advEntered entryReaction adv_prev_loss_finish adv_prev_loss)
open TcpLayerTopDataGeneralGoSameAckCong
  (ColdKeep quietReaction same_ack_quiet_cong same_ack_round_cold same_ack_cong_sync_quiet)
open TcpLayerTopDataGeneralGoRttInputs (sampOf rttOf open_ts_sample)
open TcpLayerTopDataGeneralGoReactInputs (adv_reaction_ok_open_all adv_reaction_rest_open)
open TcpLayerTopDataArriveQuietInputs
  (recordsInv_of_now_bump tcpTopInvPlus_of_obsEq tcpTopInvPlus_clock_step
   open_go_ack_lift open_go_records_bundle est_adv_saved_loss_flight)
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock sackUsed DecodedArrival)
open TcpLayerTopCloseArriveClosingGo (below_of_dgArrival takeSeg_facts runSack runSackLen)
open TcpLayerTopCloseArriveClosingGoFields (go_snd_sync_open)
open TcpLayerTopCloseArrivePeerFin (PeerFinGoStep open_data_state_ne open_data_state6
  open_data_has_four_tuple open_data_sync_state open_data_open_with_state open_data_ack_go_fields
  open_data_ack_always_go take_general_open_ticked take_general_open_ticked_closed arrivalClock_val
  fin_bit_u8_of_nat flags_fin_of_u8 peer_fin_returns peer_fin_acks_new)
open TcpLayerTopCloseArrivePeerFinGoRow (peerFin_go_row_fields)
open TcpLayerTopCloseArriveClosingGoTailAny (pre_text_shape_any)
open TcpLayerTopDataGeneralGo (aogw_go_tail_shape)
open TcpLayerTopCloseArriveFinLog (FinInOrder bare_fin_in_order)
open TcpLayerTopCloseArriveFinTake (finTail_fin)
open TcpLayerTopHandshakeSynRecvEndNextDefs (slotWf_of_rowsInv)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowsInvPlus
  (RowRecords LiveRecords RecordsInv TcpTopInvPlus)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArrivePeerFinInputs

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! ## Section 4: `TcpTopInvPlus` (`RowRecords`) peer-`<FIN>` quiet/full arrival producers -/

variable {M Bf Rn Rw Ow : Type}

/-- **Quiet peer-`<FIN>` arrival over `TcpTopInvPlus`**:
automatically extracts `RowRecords` on the bumped row `row0` (via `TcpLayerTopDataArriveQuietInputs`'s
`tcpTopInvPlus_clock_step`, `tcpTopInvPlus_of_obsEq`, and `recordsInv_of_now_bump`), discharges
RFC 5961 `challenge` via `TcpLayerTopChallengeWire.challengeCount_of_rowReads`, discharges
`CrossingOffers` via `RowMatchesInc.crossing_offers`, and routes the `.Go` branch through
`PeerFinGoPlusStep` (zero `challengeCountOk`, zero `unaIssCrossingOffers`). -/
theorem peerFin_arrival_quiet_plus
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (relPlus : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    {i : Usize} {row : conn.Conn Bf Rn}
    (selected : TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key cookieKey deviceMtu s l b i row true)
    (openRow : IsOpenDataState row.state)
    (quiet : ¬ (row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR))
    (goPlus : (PeerFinGoPlusStep cookieKey deviceMtu)) :
    ArriveObl mem laws config key cookieKey deviceMtu s l h now b := by
  have rel := relPlus.toRel
  have hphase3 : IsPhase3Arrival mem s b :=
    ⟨i, row, true, selected.target, .inr ⟨openRow, rfl⟩⟩
  refine TcpLayerTopCloseArrivalRoute.arrive_close_transport now b rel hphase3 fun unicast => ?_
  let now1 : U64 := arrivalClock s now
  let t : Nat := (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now
  have hnow1_eq : now1.val = max (callTime now) s.clock.val := arrivalClock_val s now
  have hclk_le : s.clock.val ≤ now1.val := by omega
  have hnow1_t : now1.val = t := by
    show now1.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now
    unfold Machines.Rfc.clock; rw [← rel.clock_inv.clock_eq]; omega
  obtain ⟨proto, dg, src, dst, net, bytes, decoded, sy, hb_eq, haddr, hnet, hbytes, hdec, hsy,
    hign, hfind, hslot, hfin_eq⟩ := selected.target
  obtain ⟨_, _, -, -, hNb0, -, -⟩ := selected.active
  obtain ⟨_, hlen_max, _, h4do, _⟩ := decode_received_ok_hdr_facts hdec
  obtain ⟨sg, hseg, -, -, hseg_fl, -, -, -, hseg_text, -⟩ := seg_of_spec decoded bytes h4do
  have harrival : DecodedArrival b dg src dst net bytes decoded sg :=
    ⟨⟨proto, hb_eq⟩, haddr, hnet, hbytes, hdec, hseg⟩
  have hign_seg : syn_ignored sg.flags sy net = ok false := by rw [hseg_fl]; exact hign
  have hfin_u8 : ((sg.flags &&& arrive.FIN) != 0#u8) = true := by
    rw [hseg_fl]
    exact fin_bit_u8_of_nat decoded.fields.flags hfin_eq.symm
  have hfin_flag_sg : (TcpProtoSpec.Flags.ofNat sg.flags.val).fin = true :=
    flags_fin_of_u8 sg.flags hfin_u8
  have hce : TcpEffect.dgCe dg = (dgCeBit dg) := ce_of_eq_dgCeBit haddr hnet
  have h4t : HasFourTuple row.state := open_data_has_four_tuple openRow
  have hp3 : IsClosingState row.state ∨ (IsOpenDataState row.state ∧ true = true) :=
    Or.inr ⟨openRow, rfl⟩
  obtain ⟨rows', hsame, htwc⟩ := take_with_ce_phase3_to_general_received mem laws s net bytes sy
    (dgCeBit dg) now hdec hfind hslot hfin_eq hp3
    (fun h _ => by rcases h with h | h <;> simp [h, IsOpenDataState] at openRow)
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := now1, rows := rows' }
  let L : List (CallsEv Msg) := l ++ [.clockTick t]
  obtain ⟨relPlusClk, atC, onC⟩ := tcpTopInvPlus_clock_step now relPlus
  have hobs : TcpObsEq mem s1 (TcpLayerStepClock.stepped s now) := by
    have hrows : (TcpLayerStepClock.stepped s now).rows = s.rows := by
      unfold TcpLayerStepClock.stepped; split <;> rfl
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [s1, now1, arrivalClock, TcpLayerStepClock.stepped]
      by_cases hgt : TcpLayerStepClock.clockAt now > s.clock <;> simp only [hgt, ↓reduceIte]
    · rw [hrows]; exact hsame.1
    · intro j; rw [hrows]; exact hsame.2 j
  have relPlus1 : TcpTopInvPlus mem laws config key cookieKey deviceMtu s1 L h :=
    tcpTopInvPlus_of_obsEq hobs relPlusClk
  have rel1 := relPlus1.toRel
  have hL : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock L now1 = t := by
    have latestClock : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest L = t :=
      TcpLayerTopDataKept.latest_snoc_at
        (TcpLayerTopDataKept.latest_le_clock (receiveBytes := config.receive_bytes) (key := key) l now) rfl
    unfold Machines.Rfc.clock
    rw [latestClock]
    have := TcpLayerStepClock.callTime_le now1
    omega
  have hle : row.now.val ≤ now1.val :=
    Nat.le_trans (rel.clock_inv.row_now_le i row hslot) hclk_le
  let row0 : conn.Conn Bf Rn := { row with now := now1 }
  have hslot1 : SlotSome mem s1 i row := by
    obtain ⟨n, hcount, hi, hread⟩ := hslot
    exact ⟨n, hsame.1.trans hcount, hi, (hsame.2 i).trans hread⟩
  obtain ⟨n1, hcount1, hi1, hread1⟩ := hslot1
  obtain ⟨o, back, erow, emut⟩ := laws.rows.1 s1.rows i
  rw [hread1] at erow
  obtain rfl := TcpLayerArrive.ok_inj erow
  obtain ⟨ecount, eread⟩ := laws.rows.2.1 s1.rows i row back emut row0
  let s1b : Tcp M Bf Rn Rw Ow := { s1 with rows := back (some row0) }
  have hup : TcpLayerTopTimersTickFrame.SlotUpdate mem s1 s1b i row0 :=
    { clock := rfl
      owed := rfl
      owed_start := rfl
      owed_len := rfl
      key_eq := rfl
      turn := rfl
      deferred_mask := rfl
      deferred_at := rfl
      count := ecount
      other := fun j hj => by
        change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row0)) j = _
        rw [eread]; simp only [hj, ↓reduceIte]
      at_row := by
        change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row0)) i = _
        rw [eread]; simp }
  obtain ⟨cs, hR, hRows1, hNb1, hDue1, hRec1⟩ := relPlus1.witness_records
  obtain ⟨rel1b, hRows, hNb, hDue⟩ :=
    TcpLayerTopTimersTickFrame.rel_of_slot_update_with_records rel1 hR hRows1 hNb1 hDue1
      ⟨n1, hcount1, hi1, hread1⟩ hup id id rfl rfl rfl rfl rfl rfl rfl rfl
      (fun _ hm => TcpLayerTopTimersTickRfc.rmi_now_bump hm hle)
      (fun hsi => TcpLayerTopTimersTickFrame.slotInv_host
        (TcpLayerTopTimersTickNow.slotInv_now_bump hsi hle (le_refl _)) hup.clock id id)
  have hRec1b : RecordsInv deviceMtu laws s1b cs :=
    recordsInv_of_now_bump hRec1 ⟨n1, hcount1, hi1, hread1⟩ hle ecount hup.other hup.at_row
  have hslot1b : SlotSome mem s1b i row0 :=
    ⟨n1, ecount.trans hcount1, hi1, hup.at_row⟩
  have h4t0 : HasFourTuple row0.state := h4t
  obtain ⟨inc, hlast, hmatch, _⟩ := ((hRows.slot_wf i row0 hslot1b).connected h4t0).matched
  have hrec0 : LiveRecords deviceMtu (runsLaw laws) row0 inc := (hRec1b.records i row0 hslot1b).live hlast
  obtain ⟨init, hcs_eq⟩ : ∃ init, cs (slotRecordId i row0) = init ++ [inc] := by
    cases h0 : cs (slotRecordId i row0) with
    | nil => rw [h0] at hlast; simp at hlast
    | cons a rest =>
      rw [h0] at hlast
      have hne : (a :: rest) ≠ [] := List.cons_ne_nil _ _
      rw [List.getLast?_eq_some_getLast hne] at hlast
      obtain rfl := Option.some.inj hlast
      exact ⟨(a :: rest).dropLast, (List.dropLast_append_getLast hne).symm⟩
  have hst6 := open_data_state6 (st := row0.state) openRow
  have hco : TcpLayerTopDataGeneralEnvTrace.CrossingOffers row0 inc.agreed inc.proto :=
    hmatch.crossing_offers h4t0
  obtain ⟨rs, env⟩ := TcpLayerTopDataGeneralEnv.openEnv_of_slot hRows hslot1b hst6 hmatch
    (TcpLayerTopDataGeneralEnvTrace.envTrace_of_slot_of_crossingOffers hRows hR hslot1b hst6
      hlast hmatch hco)
    (Nat.lt_of_le_of_lt (rel1b.clock_inv.row_now_le i row0 hslot1b)
      rel1b.clock_inv.clock_lt_far)
    (TcpLayerTopTimersWaits.probe_owed_late_of_slot rel1b.clock_inv hR hRows hDue hslot1b hst6 hlast hmatch le_rfl)
  obtain ⟨hdp_eq, hsp_eq, hnet_m⟩ := find_for_conn_ends mem s net decoded.fields.source_port
    decoded.fields.destination_port i row hfind hslot h4t
  have hnet_m_sym : NetMatches net row.ends.network := by
    cases h1 : net <;> cases h2 : row.ends.network <;> rw [h1, h2] at hnet_m <;>
      unfold NetMatches at hnet_m ⊢ <;> first | exact False.elim hnet_m | exact ⟨hnet_m.2.symm, hnet_m.1.symm⟩
  obtain ⟨_, _, _, haddr0, hnet0, _, _, hfam⟩ := dg_addresses_ok dg
  rw [haddr] at haddr0; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective haddr0)
  rw [hnet] at hnet0; obtain rfl := Option.some.inj (Result.ok_injective hnet0)
  obtain ⟨hrem_a, hloc_a, hnet_pair⟩ := pair_addrs_and_network_of_match hfam hnet_m_sym
  have hpair_eq : endsToPair row.ends = inc.pair := hmatch.pair_eq h4t0
  rw [hpair_eq] at hrem_a hloc_a hnet_pair
  obtain ⟨hrecv, hrep, hsr, hsrcp, hdstp⟩ := takeSeg_facts hdec hseg
  let segSpec : Segment := TcpLayerTopDataGeneralGoHost.takeSeg hdec
  let arv : Arrival := dgArrival dg net segSpec
  let m : RecvMore := { localAddress := toAddr dst, ipOptions := [] }
  have hloc_port : arv.segment.header.dstPort = inc.pair.localSocket.port := by
    rw [← hpair_eq]; change segSpec.header.dstPort = _; rw [hdstp]; unfold endsToPair; rw [hdp_eq]
  have hrem_port : arv.segment.header.srcPort = inc.pair.remoteSocket.port := by
    rw [← hpair_eq]; change segSpec.header.srcPort = _; rw [hsrcp]; unfold endsToPair; rw [hsp_eq]
  have hfl : segSpec.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val := hsr.flags
  have hfin_arv : arv.segment.header.flags.fin = true := by
    change segSpec.header.flags.fin = true
    rw [hfl]; exact hfin_flag_sg
  obtain ⟨hdis_f, hsyn_lg⟩ := syn_ignored_false_facts hsy hign_seg hfl
  have hdisc : (discardsSyn arv ||
      (arv.segment.header.flags.syn && (netSwap (TcpSegmentRfc.netOf net)).localGroup)) = false := by
    change (discardsSyn arv || (segSpec.header.flags.syn && _)) = false
    rw [hdis_f, hsyn_lg]; rfl
  have hnc : ∀ x : Rx, x.arrival = arv → crossingSynAck inc.proto x = false :=
    fun x _ => crossingSynAck_false_of_synchronized inc.agreed inc.proto x env.phase
  have hnd : Lookup.discardsIngress arv = false := by
    change (_ || discardsSyn (dgArrival dg net segSpec)) = false
    exact Bool.or_eq_false_iff.mpr ⟨unicast _ _ _ _ _ hb_eq haddr hnet, hdis_f⟩
  have hce' : (if sackUsed row decoded sg (dgCeBit dg) = true then dgCeBit dg else false) = true →
      arv.ce = true := by
    intro hc
    change dgCeBit dg = true
    split at hc
    · exact hc
    · exact absurd hc Bool.false_ne_true
  have hcnt_bound := TcpLayerTopChallengeWire.challengeCount_of_rowReads
    (config.receive_bytes (slotRecordId i row0)) key hrec0.records.2.1 h4t0
  have htick : TcpLayerTopDataGeneralRowWith.rowTick
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row0 now1 = ok row0 := by
    have hng : ¬ (now1 > row0.now) := Nat.lt_irrefl _
    have hwake0 : ¬ (row0.timers.wake ≤ now1 ∧ row0.timers.wake < seq.FAR) := quiet
    simp only [TcpLayerTopDataGeneralRowWith.rowTick, hng, ↓reduceIte,
      Bool.and_eq_true, decide_eq_true_eq, hwake0]
  have hrow := TcpLayerTopDataGeneralRowWith.arrive_row_with_open_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row0 row0 s.key (micros := s.micros) decoded sg bytes net decoded.fields.source_port decoded.fields.destination_port
    (dgCeBit dg) (TcpEffect.rowSynOffer row0 sg) now1 htick (open_data_open_with_state openRow)
  have hroute := TcpLayerTopCloseArriveSyncSpec.arrive_open_with_reduce_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row0 decoded sg bytes (dgCeBit dg) (TcpEffect.rowSynOffer row0 sg)
    (TcpLayerTier1.timeWaitDonorDiscards_of_scope_false (TcpEffect.rowSynOffer row0 sg)
      (TcpLayerTopCloseArriveSpec.reopenTwScope_false_of_state row0 sg
        (open_data_state_ne openRow).2.1))
    (Or.inr hfin_u8)
    (open_data_state_ne openRow).2.2.2.1
  dsimp only at hroute
  have hclk1 : Tcp.step_clock mem s1 now1 = ok (now1, { s1 with clock := now1 }) :=
    TcpLayerStepClock.step_clock_at_clock mem rfl
  have hfind1 : Tcp.find_for mem { s1 with clock := now1 } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i) :=
    TcpLayerTopDataTake.find_for_congr mem s { s1 with clock := now1 } net _ _ hsame.1 hsame.2 _ hfind
  have htw : ¬ (now1 = seq.FAR ∧ row.tw_at_far = true) :=
    fun far => Nat.lt_irrefl _ (far.1 ▸ (show now1.val < seq.FAR.val from rel1.clock_inv.clock_lt_far))
  have hadvice : (row.retrans.negative_advice_owed || s.advice_owed) = s.advice_owed := by
    cases he : s.advice_owed with
    | false => rw [rel.host_queue.advice_owed_sound he i row hslot]; rfl
    | true => exact Bool.or_true _
  have harrive_of : ∀ (after : Tcp M Bf Rn Rw Ow),
      Tcp.take_general mem s1 net bytes sy (dgCeBit dg) now1 = ok (.Row i, after) →
      Tcp.arrive_ready mem s now b = ok (.Done, after) := by
    intro after htake
    rw [hb_eq]
    have route := TcpLayerArriveSynMtu.ceRoute_of_quiet rel selected.target
      (open_data_state_ne openRow).2.2.1 (open_data_state_ne openRow).2.1 (open_data_state_ne openRow).1
      (fun due => quiet ⟨by
        show row.timers.wake.val ≤ (arrivalClock s now).val
        rw [arrivalClock_val]; exact due.1, due.2⟩)
    rw [hb_eq] at route
    exact TcpLayerArriveSynMtu.arrive_ready_of_ceRoute route haddr hnet hbytes hsy hce
      (htwc.trans htake) (unicast _ _ _ _ _ hb_eq haddr hnet)
  obtain ⟨reply, final, hrun⟩ := peer_fin_returns now b rel selected openRow dg src dst net bytes decoded sg harrival
  have harr : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row0 s.key s.micros decoded sg bytes net
      decoded.fields.source_port decoded.fields.destination_port (dgCeBit dg)
      (TcpEffect.rowSynOffer row0 sg) now1 =
        ok (reply, TcpEffect.waitedRow final) := by
    rw [hrow, hroute.trans hrun, TcpEffect.thenWaits_ok]
  have hnow0_far : row0.now.val < seq.FAR.val :=
    Nat.lt_of_le_of_lt (rel1b.clock_inv.row_now_le i row0 hslot1b) rel1b.clock_inv.clock_lt_far
  have outcome := TcpLayerTopDataGeneralClassifyRun.classify_general_with (config.receive_bytes (slotRecordId i row0)) key
    (netSwap (TcpSegmentRfc.netOf net)) (bufLaw laws) (runsLaw laws) env now1.val (tcpOcts bytes.val)
    arv hsr rfl hrecv hdisc hce' hrun hnow0_far
  have hnow0 : row0.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock L now1 := by
    rw [hL]; exact hnow1_t
  cases outcome with
  | reset hnone hrecvR hseq hrst =>
    subst hnone
    have hrst' : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = true := by rw [← hfl]; exact hrst
    obtain ⟨-, hres⟩ := TcpLayerTopDataGeneralOpenBranch.aogw_rst
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row0 sg bytes _ _ _ _ final hrun hrst'
    have hns : row0.incarnation.state ≠ conn.State.SynReceived := (open_data_state_ne openRow).2.2.2.1
    obtain ⟨pos, hpos, c', hres', hat, -, -⟩ := TcpLayerTopCloseArriveSyncSpec.arrive_reset_sync_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row0 sg.seq hns (TcpLayerReset.closeReport_aborted hns (open_data_state_ne openRow).2.1) env.next_lim env.wnd_le
    rw [hres] at hres'
    obtain rfl := Result.ok_injective hres'
    have hsq : sg.seq.val < 4294967296 := by have := sg.seq.hBounds; simpa using this
    have hseq' : sg.seq.val = row0.recv.next.val % 4294967296 := by
      have e : segSpec.header.seq = rxRcvNxt row0 := hseq
      rw [hsr.seq, rxRcvNxt, TcpLayerArrive.ofNat32_eq, Nat.mod_eq_of_lt hsq] at e
      exact e
    have hpos_v : pos.val = row0.recv.next.val := by
      have hlimv : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
      obtain ⟨p, hp, hpv⟩ := TcpLayerAcceptable.ok_of_spec
        (TcpLayerAcceptable.lift_seq_spec row0.recv.next sg.seq (by have := env.next_lim; omega))
      rw [hpos] at hp
      obtain rfl := TcpLayerArrive.ok_inj hp
      rw [hpv]
      exact (TcpLayerAcceptable.at_next _ _ env.next_lo hsq).mpr hseq'
    obtain ⟨cm, hc', hdef0, hsound⟩ := hat (UScalar.eq_of_val_eq hpos_v)
    have idle : TcpEffect.waitedRow final = final := TcpEffect.waitedRow_idle (by subst hc'; rfl)
      (TcpEffect.finUnsent_none final (by subst hc'; rfl))
    rw [idle] at harr
    subst hc'
    obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ := take_general_open_ticked_closed mem laws
      s1 net bytes sy (dgCeBit dg) now1 now1 hdec hseg hign_seg hfind1 ⟨n1, hcount1, hi1, hread1⟩
      openRow hclk1 hle quiet htw harr rfl
    let xR : Rx := openRx row0 now1.val (tcpOcts bytes.val) arv .reset false rs.queued none
    have hb : tcpReading.below (downs h) (.record b) =
        .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (xR.input m)) := by
      rw [hb_eq]
      exact below_of_dgArrival h proto dg haddr hnet hbytes rfl rfl hrem_a.symm hloc_a.symm
    have hchallenge := TcpLayerTopHandshakeSynRecvArmOtherRx.challengeArrivalOk_openRx
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row0 (tcpOcts bytes.val) arv .reset false rs.queued false
      (tcpLocalConfigOf (config.receive_bytes (slotRecordId i row0)) deviceMtu key) tcpEndpointConfig inc.agreed (entries inc.log)
      hmatch.settings_reads.2.1 hmatch.settings_reads.2.2.1 hcnt_bound
      (fun ht => absurd ht Bool.false_ne_true) (fun ht => absurd ht Bool.false_ne_true)
    have hwf := hRows.slot_wf i row0 hslot1b
    have hnr : row0.reset = conn.Reset.None := hRows.live_no_reset i row0 hslot1b (open_data_state_ne openRow).1
    let afterR : Tcp M Bf Rn Rw Ow := { s1 with
      clock := now1
      rows := rows_final
      reports_owed := true || (row.reports.pending || s1.reports_owed)
      advice_owed := row.retrans.negative_advice_owed || s1.advice_owed }
    have H := TcpLayerTopDataArriveRst.arrive_reset_step_rel (x := xR) (m := m) (s' := afterR)
      (now := now1) (b := b) (rep := .aborted) (crep := .Aborted)
      rel1b hR hRows hNb hDue hslot1b h4t0 (open_data_state_ne openRow).2.1
      (by rw [env.phase]; intro h0; cases h0) hcs_eq hmatch rfl hnow0 hb ⟨hloc_port, hrem_port, hloc_a.symm⟩
      (fun hr => absurd hr (by simp [xR, arv, dgArrival, openRx]))
      ⟨hnd, rfl, (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff hR hRows inc.pair).mpr
        ⟨i, row0, hslot1b, h4t0, hpair_eq⟩⟩
      hchallenge
      (fun net' hnet' => by rw [hnet_pair] at hnet'; obtain rfl := Option.some.inj hnet'; exact hrecvR)
      (by change now1.val = max (Machines.callTime now1) now1.val; exact (TcpLayerStepClock.max_callTime_self now1).symm)
      rfl rfl rfl rfl rfl rfl hadvice rfl rfl (hcount.trans ecount.symm)
      (fun j hj => (hotherF j hj).trans (hup.other j hj).symm) hrowF
      rfl rfl (by show TcpLayerTopCloseSpec.resetOwes row0.reset = false; rw [hnr]; rfl) rfl
      (fun hadv => rel1b.host_queue.advice_owed_sound hadv i row0 hslot1b)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl (Or.inl ⟨rfl, rfl⟩)
      (by rw [env.phase]; rfl) rfl rfl rfl
      hwf.recv_ring (TcpLayerTopCloseHelpers.ringWf_clear hwf.send_ring)
      rfl rfl rfl rfl rfl rfl hdef0 hsound (le_refl _)
    obtain ⟨hR1, hAt, hOT⟩ := H
    rw [hL] at hR1 hAt hOT
    let ev1 : CallsEv Msg :=
      .host (.conn (slotRecordId i row0) ⟨some inc.pair, none, .entry (.received xR m)⟩)
    let ev2 : CallsEv Msg :=
      .queueReport (slotRecordId i row0) t .aborted
    refine ⟨.Done, afterR, harrive_of afterR htake, trivial, Or.inl ⟨[.clockTick t] ++ [ev1, ev2], ?_, ?_,
      ?_, (fun h => by cases h), (fun _ h => by cases h)⟩⟩
    · exact (by simpa only [L, List.append_assoc] using hR1 :
        TcpTopRel mem laws config key cookieKey deviceMtu afterR (l ++ ([.clockTick t] ++ [ev1, ev2])) (h ++ [.below b]))
    · intro event member at' time
      rcases List.mem_append.mp member with inClock | inStep
      · exact atC event inClock at' time
      · exact hAt event inStep at' time
    · intro recover
      simpa only [L, List.append_assoc] using hOT (onC recover)
  | nonProc act ceHon throttled hnone hact hrecvN hrowN hece hreply hthrottle hinv_at =>
    subst hnone
    have hne : act ≠ .process := by rcases hact with rfl | rfl <;> decide
    obtain ⟨ak, ow, ch, ece, cm, invAt, rfl⟩ : ∃ ak ow ch ece cm invAt,
        final = owing row0 ak ow ch ece cm invAt := ⟨_, _, _, _, _, _, hrowN.eq⟩
    obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ := take_general_open_ticked mem laws s1 net
      bytes sy (dgCeBit dg) now1 now1 hdec hseg hign_seg hfind1 ⟨n1, hcount1, hi1, hread1⟩ openRow hclk1
      hle quiet htw harr ⟨(open_data_state_ne openRow).1, (open_data_state_ne openRow).2.2.1⟩
    let xN : Rx := openRxWithThrottle row0 now1.val (tcpOcts bytes.val) arv
      act ceHon rs.queued none throttled
    have hb : tcpReading.below (downs h) (.record b) =
        .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (xN.input m)) := by
      rw [hb_eq]
      exact below_of_dgArrival h proto dg haddr hnet hbytes rfl rfl hrem_a.symm hloc_a.symm
    have hchallenge := TcpLayerTopHandshakeSynRecvArmOtherRx.challengeArrivalOk_openRx
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row0 (tcpOcts bytes.val) arv act ceHon rs.queued throttled
      (tcpLocalConfigOf (config.receive_bytes (slotRecordId i row0)) deviceMtu key) tcpEndpointConfig inc.agreed (entries inc.log)
      hmatch.settings_reads.2.1 hmatch.settings_reads.2.2.1 hcnt_bound
      (fun _ hp => by
        change TcpProtoSpec.invalidAckPaced _ _ inc.proto _ = true
        rw [← TcpLayerTopInv.invalidAckWithinPace_eq_paced hmatch.invalid_ack_sync h4t0 hnow0_far
          (config.receive_bytes (slotRecordId i row0)) key rfl]
        exact hp)
      (fun ht => (hthrottle ht).2.2)
    have hon_of : row.agreed.stamps = conn.Stamps.On → rxTsOn row0 = true := by
      intro hst
      show (match row.agreed.stamps with | .On => true | .Off => false) = true
      rw [hst]
    have hnss : row0.state ≠ .SynSent := (open_data_state_ne openRow).2.2.2.2
    have hts' : (owing row0 ak ow ch ece cm invAt).agreed.stamps = conn.Stamps.On →
        ∀ tc, tsState inc.agreed (inc.proto ++ [.received xN]) = some tc →
          tc.st.tsRecent = UInt32.ofNat (owing row0 ak ow ch ece cm invAt).ts_recent.val ∧
          tc.st.lastAckSent = UInt32.ofNat (owing row0 ak ow ch ece cm invAt).last_ack_sent.val ∧
          tc.lastRecordMs = (owing row0 ak ow ch ece cm invAt).recv_cold.ts_recent_at.val ∧
          (tc.st.tsRecentValid = false →
            TcpProtoSpec.tsIdleLimitMs <
              (owing row0 ak ow ch ece cm invAt).now.val -
              (owing row0 ak ow ch ece cm invAt).recv_cold.ts_recent_at.val) ∧
          (owing row0 ak ow ch ece cm invAt).last_ack_sent.val ≤
            (owing row0 ak ow ch ece cm invAt).recv.next.val ∧
          (owing row0 ak ow ch ece cm invAt).recv.edge.val -
            (owing row0 ak ow ch ece cm invAt).last_ack_sent.val ≤ 1073741824 := by
      intro hst tc htc
      have hT := tsState_snoc_open_stay inc.agreed inc.proto row0
        (owing row0 ak ow ch ece cm invAt) _
        env.peer_syn env.paws env.ts_now env.ts_some env.ts_sync rfl hne rfl rfl rfl (Nat.le_refl _)
        (hon_of hst) tc htc
      have hts := hmatch.ts_sync h4t0 hst
      obtain ⟨tc0, htc0⟩ := Option.isSome_iff_exists.mp (hts.1 hnss)
      have h6 := hts.2.2.2.2.2.2 tc0 htc0
      exact ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2, h6.2.2.2.2.1, h6.2.2.2.2.2⟩
    have hece' : row0.agreed.ecn = .On ∨ row0.state = .SynSent →
        (eceOn (inc.proto ++ [.received xN]) = true ↔
          (owing row0 ak ow ch ece cm invAt).ecn.ece_owed = true) := by
      intro on
      show eceOn (inc.proto ++ [.received _]) = true ↔ ece = true
      rw [TcpLayerTopCloseArriveOpenFinRfc.eceOn_snoc_received_open]
      simp only [xN, openRxWithThrottle, openRx]
      have hece2 : ece = (row.ecn.ece_owed || ceHon) := hece
      have hbeq : (act == .process) = false := by simpa using hne
      cases ceHon with
      | true => simp [hece2]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, hbeq, Bool.and_false]
        rw [hece2, Bool.or_false]
        exact (hmatch.ecn_sync h4t0).2.2.2.1 on
    have hrep : ((owing row0 ak ow ch ece cm invAt).reports.pending ||
        (row.reports.pending || s.reports_owed)) = s.reports_owed := by
      show (row.reports.pending || (row.reports.pending || s.reports_owed)) = s.reports_owed
      cases hp : row.reports.pending with
      | false => rfl
      | true =>
        cases hro : s.reports_owed with
        | true => rfl
        | false =>
          have := rel.host_queue.reports_owed_sound hro i row hslot
          rw [hp] at this; cases this
    let afterN : Tcp M Bf Rn Rw Ow := { s1 with
      clock := now1
      rows := rows_final
      reports_owed := (owing row0 ak ow ch ece cm invAt).reports.pending ||
        (row.reports.pending || s1.reports_owed)
      advice_owed := row.retrans.negative_advice_owed || s1.advice_owed }
    have H := TcpLayerTopDataArriveRfcCore.arrive_nonProcess_step_rel (hlast_ka := rfl)
      (hdrop_ack := fun _ received => absurd received (open_data_state_ne openRow).2.2.2.1)
      (x := xN) (m := m)
      (s' := afterN) (now := now1) (b := b)
      rel1b hR hRows hNb hDue hslot1b h4t0 (open_data_state_ne openRow).2.1
      (by rw [env.phase]; intro h0; cases h0) hcs_eq hmatch hact.symm
      (fun _ => TcpLayerTopDataGeneralRxAction.passiveSynRetry_of_synchronized _ _ _ env.phase) (hnc xN rfl)
      (fun rs' hrs' => by rw [env.rcv] at hrs'; obtain rfl := Option.some.inj hrs'; rfl)
      hnow0 hb ⟨hloc_port, hrem_port, hloc_a.symm⟩
      (fun hr => absurd hr (by simp [xN, arv, dgArrival, openRxWithThrottle, openRx]))
      ⟨hnd, rfl, (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff hR hRows inc.pair).mpr
        ⟨i, row0, hslot1b, h4t0, hpair_eq⟩⟩
      hchallenge
      (fun net' hnet' => by rw [hnet_pair] at hnet'; obtain rfl := Option.some.inj hnet'; exact hrecvN)
      (by change now1.val = max (Machines.callTime now1) now1.val; exact (TcpLayerStepClock.max_callTime_self now1).symm)
      rfl rfl rfl rfl rfl hrep hadvice rfl rfl (hcount.trans ecount.symm)
      (fun j hj => (hotherF j hj).trans (hup.other j hj).symm) hrowF
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl
      hrowN.challenge_le rfl (Nat.le_refl _) hrowN.deferred hrowN.cold hrowN.owes_mono
      hrowN.ack_mono (fun h0 => Or.inl (hreply h0).1) (fun h0 => (hreply h0).2) hts' hece'
      (TcpLayerTopInv.invalidAckSync_snoc_received_proto hmatch.invalid_ack_sync h4t0 hnow0_far rfl hinv_at)
    obtain ⟨hR1, hAt, hOT⟩ := H
    let evN : CallsEv Msg :=
      .host (.conn (slotRecordId i row0) ⟨some inc.pair, none, .entry (.received xN m)⟩)
    refine ⟨.Done, afterN, harrive_of afterN htake, trivial, Or.inl ⟨[.clockTick t] ++ [evN], ?_, ?_, ?_,
      (fun h => by cases h), (fun _ h => by cases h)⟩⟩
    · exact (by simpa only [L, List.append_assoc] using hR1 :
        TcpTopRel mem laws config key cookieKey deviceMtu afterN (l ++ ([.clockTick t] ++ [evN])) (h ++ [.below b]))
    · intro event member at' time
      rcases List.mem_append.mp member with inClock | inStep
      · exact atC event inClock at' time
      · rw [hL] at hAt
        exact hAt event inStep at' time
    · intro recover
      rw [hL] at hOT
      simpa only [L, List.append_assoc] using hOT (onC recover)
  | ackStage hverd hflags hact hstep _ hchecks =>
    obtain ⟨ack, step, c2, hgo, hlift, hlo, hhi, -, hgo_reply⟩ := hstep
    have hwf1b := slotWf_of_rowsInv hRows hslot1b
    have hstepGo : step = .Go :=
      open_data_ack_always_go (c := row0) openRow hwf1b (hRows.cold_mask_sound _ _ hslot1b)
        hlift ⟨hlo, hhi⟩ hgo
    subst hstepGo
    have hnone := hgo_reply rfl
    subst hnone
    obtain ⟨o', back', erow', emut'⟩ := laws.rows.1 s1b.rows i
    rw [hup.at_row] at erow'
    obtain rfl := TcpLayerArrive.ok_inj erow'
    obtain ⟨ecount', eread'⟩ := laws.rows.2.1 s1b.rows i row0 back' emut' (TcpEffect.waitedRow final)
    let s' : Tcp M Bf Rn Rw Ow := { s1b with
      rows := back' (some (TcpEffect.waitedRow final))
      reports_owed := final.reports.pending || (row.reports.pending || s1.reports_owed)
      advice_owed := row.retrans.negative_advice_owed || s1.advice_owed }
    have hrep' : s'.reports_owed =
        (s1b.reports_owed || row0.reports.pending || final.reports.pending) := by
      change (final.reports.pending || (row.reports.pending || s.reports_owed)) =
        (s.reports_owed || row.reports.pending || final.reports.pending)
      cases final.reports.pending <;> cases row.reports.pending <;> cases s.reports_owed <;> rfl
    have hadv' : s'.advice_owed = s1b.advice_owed := hadvice
    have hclk' : s'.clock.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock L now1 := by
      rw [hL]; exact hnow1_t
    have hcnt' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1b.rows := ecount'
    have hother' : ∀ j, j ≠ i → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1b.rows j := by
      intro j hj
      change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back' (some (TcpEffect.waitedRow final))) j = _
      rw [eread']; simp only [hj, ↓reduceIte]
    have hat' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows i = ok (some (TcpEffect.waitedRow final)) := by
      change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back' (some (TcpEffect.waitedRow final))) i = _
      rw [eread']; simp
    obtain ⟨ceHon, q, samp, rest, inc', urg, hout⟩ := goPlus (m := m) rel1b hR hRows hNb hDue hslot1b
      openRow hcs_eq hmatch hrec0 env hco hnow0 hrecv hdec hseg rfl rfl hrep hdisc hnc hnet_pair hloc_a.symm
      hloc_port hrem_port (by simp [arv, dgArrival])
      hverd.1 hverd.2 hflags.1 hflags.2.1 hflags.2.2 hfin_arv hchecks hnd hact
      hgo hrun hclk' rfl rfl rfl rfl rfl hrep' hadv' rfl rfl hcnt' hother' hat'
    have hb : tcpReading.below (downs h) (.record b) =
        .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address
          ((openRx row0 row0.now.val (tcpOcts bytes.val) arv .process ceHon q samp).input m)) := by
      rw [hb_eq]
      exact below_of_dgArrival h proto dg haddr hnet hbytes rfl rfl hrem_a.symm hloc_a.symm
    obtain ⟨relS, atS, onS⟩ := TcpLayerTopDataGeneralGo.arrive_process_step_rel_of_out (hss := Or.inl (TcpLayerTopCloseArrivePeerFin.open_data_state_ne openRow).2.2.2.2) (handoffIssued := Or.inl (TcpLayerTopCloseArrivePeerFin.open_data_state_ne openRow).2.2.2.1) rel1b hR
      hRows hNb hDue hslot1b h4t0 hcs_eq hmatch hb hout
      (by change now1.val = max (Machines.callTime now1) now1.val; exact (TcpLayerStepClock.max_callTime_self now1).symm) rfl rfl rfl rfl rfl hrep'
      hadv' rfl rfl hcnt' hother' hat'
    obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ := take_general_open_ticked mem laws s1
      net bytes sy (dgCeBit dg) now1 now1 hdec hseg hign_seg hfind1 ⟨n1, hcount1, hi1, hread1⟩
      openRow hclk1 hle quiet htw harr ⟨hout.not_closed, hout.not_listen⟩
    let after : Tcp M Bf Rn Rw Ow := { s1 with
      clock := now1
      rows := rows_final
      reports_owed := final.reports.pending || (row.reports.pending || s1.reports_owed)
      advice_owed := row.retrans.negative_advice_owed || s1.advice_owed }
    have hobs' : TcpObsEq mem after s' := by
      refine ⟨rfl, ?_, ?_⟩
      · rw [hcount, hcnt', ecount]
      · intro j
        by_cases hj : j = i
        · subst hj; rw [hrowF, hat']
        · rw [hotherF j hj, hother' j hj, hup.other j hj]
    let es : List (CallsEv Msg) := procEv (slotRecordId i row0) inc.pair
      (openRx row0 row0.now.val (tcpOcts bytes.val) arv .process ceHon q samp) m :: rest
    have relA : TcpTopRel mem laws config key cookieKey deviceMtu after (L ++ es) (h ++ [.below b]) :=
      tcpTopRel_of_obsEq hobs' relS
    refine ⟨.Done, after, harrive_of after htake, trivial, Or.inl ⟨[.clockTick t] ++ es, ?_, ?_, ?_,
      (fun h => by cases h), (fun _ h => by cases h)⟩⟩
    · exact (by simpa only [L, List.append_assoc] using relA :
        TcpTopRel mem laws config key cookieKey deviceMtu after (l ++ ([.clockTick t] ++ es)) (h ++ [.below b]))
    · intro event member at' time
      rcases List.mem_append.mp member with inClock | inStep
      · exact atC event inClock at' time
      · rw [hL] at atS
        exact atS event inStep at' time
    · intro recover
      rw [hL] at onS
      simpa only [L, List.append_assoc] using onS (onC recover)

/-- **Top-level peer-`<FIN>` arrival over `TcpTopInvPlus`**: combines
`peerFin_arrival_quiet_plus` on the quiet branch with `onDue` on the due branch
(zero `challengeCountOk`, zero `unaIssCrossingOffers`). -/
theorem peerFin_arrival_plus
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (relPlus : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    {i : Usize} {row : conn.Conn Bf Rn}
    (selected : TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key cookieKey deviceMtu s l b i row true)
    (openRow : IsOpenDataState row.state)
    (goPlus : (PeerFinGoPlusStep cookieKey deviceMtu))
    (onDue : row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR →
      ArriveObl mem laws config key cookieKey deviceMtu s l h now b) :
    ArriveObl mem laws config key cookieKey deviceMtu s l h now b := by
  by_cases quiet : ¬ (row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR)
  · exact peerFin_arrival_quiet_plus now b relPlus selected openRow quiet goPlus
  · exact onDue (Classical.not_not.mp quiet)

#print axioms peerFin_arrival_quiet_plus
#print axioms peerFin_arrival_plus

end TcpLayerTopCloseArrivePeerFinInputs
