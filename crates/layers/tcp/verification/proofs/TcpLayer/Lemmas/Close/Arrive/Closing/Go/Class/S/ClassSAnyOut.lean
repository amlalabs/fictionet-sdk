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
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Class.S.OutOfPartsIss
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Classes.ClassBAdvOut
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Classes.NonadvFinKept
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.CloseRun
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Fields.GenMonoProc
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Rest.CloseGoReceivedSender
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Timing.CloseGoTimingFields
import TcpLayer.Lemmas.Close.Arrive.Fin.AckRfc
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Inputs.PeerFinCloseWaitDupOutsideEcn
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.BurstLists
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.NonAdv
import TcpLayer.Lemmas.Close.Arrive.Tw.Rfc.State
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCubicSync
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Entry.SameAckEntryFacts
import TcpLayer.Lemmas.Data.General.Go.Adv.React.AdvSettle
import TcpLayer.Lemmas.Data.General.Go.Adv.React.ProcOutOfAdv
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.React.Inputs.AdvReactionOkOpenAll
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.RttInputs.OpenRttInputs
import TcpLayer.Lemmas.Data.General.Go.RttInputs.RttInputsCore
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.RefreshColdMaskCold
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Spec
import TcpLayer.Lemmas.Data.General.Go.SameAck.React.ReactFrame
import TcpLayer.Lemmas.Data.General.Go.Take.ConnectionPortsOkSnocRx
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.EceCutReaction
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Cong.Fw1IssMaxLe
import TcpLayer.Lemmas.Handshake.SynRecv.Go.React
import TcpLayer.Lemmas.Handshake.Tick.Trace.CongestionNowNoneOfNotEstablished
import TcpLayer.Lemmas.Recoverable.Tags
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.Closed.Close
import TcpLayer.Lemmas.Stream.Closed.IdleExpiry
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Cookie.NoRebuiltKeyless

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralOpenBranch
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep)
open TcpLayerTopDataGeneralGoAdvReact (AdvReactionOk burstEs advRest)
open TcpLayerTopDataGeneralGoRttInputs (sampOf rttOf)
open TcpLayerTopDataGeneralGoSameAckFields (eceCut)
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)
open TcpLayerTopDataGeneralGoSameAckCong (ColdKeep)

open TcpLayerTopCloseArriveClosingGoClasses

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArriveClosingGoClassS

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section Classes

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState}
  {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
  {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
  {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
  {ack : U64} {tv : U32}

set_option hygiene false in
local notation "CTX" => Ctx mem laws config key cookieKey deviceMtu s s' cs l h now at_ c c2 c' init inc rs net bts arv
  m sg bytes netR decoded sack sack_len ce ack tv

set_option hygiene false in
local notation "OUT" => Out mem laws (config.places (slotRecordId at_ c)) key cookieKey deviceMtu s' l at_ c c' inc net bts arv m sg ack tv

set_option hygiene false in
local notation "X" => xOf (runsLaw laws) c bts arv sg ack tv

set_option hygiene false in
local notation "NM" => slotRecordId at_ c

/-- **Class S** (SND.UNA = ISS), whose ACK is of our SYN: the first congestion record, at
most the old window (`classS_stage`), within the initial window of its SMSS and at one SMSS after
a lost SYN or SYN,ACK (`RowReads.fw1_syn_cong`, RFC 5681 section 3.1); no `cwndReduced`: at
SND.UNA = ISS there is no ECN-Echo cut (`not_eceCut_of_una_iss`, RFC 3168 section 6.1.1). -/
theorem classS_any_out (H : CTX) (hS : ClassS c c2 sg ack) :
    ∃ optCong emit rr, OUT (rttOf (runsLaw laws) c sg.stamps ack tv) optCong emit rr := by
  have hcl := classS_closing H hS
  have hft : HasFourTuple c.state := by rw [hcl]; trivial
  have hntw : c.state ≠ .TimeWait := by rw [hcl]; intro h0; cases h0
  have hnss : c.state ≠ .SynSent := by rw [hcl]; intro h0; cases h0
  have hrec : TcpLayerTopRowsInvPlus.LiveRecords deviceMtu (runsLaw laws) c inc := H.recs
  obtain ⟨hcong0, hlost0, hiss_max, -, -⟩ := classS_rows H hS
  obtain ⟨-, hack_le, n_mss, n_nf, n_cwnd, n_prev, -, hadv, n_dup, n_rec⟩ :=
    classS_stage H hS
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  obtain ⟨hkeepC, hunaq, -, -, -, -, -, -, -, hsa', hc'una, hc'max, -, hc'agr, hc'ends, hc'has,
    hc'last, hc'cold⟩ := adv_tail_iss H hS hadv
  have hmem : inc ∈ cs (slotRecordId at_ c) := by rw [H.cs_nm]; simp
  obtain ⟨net', hnet', -, htr⟩ := (H.reads.1 _ H.match0.in_names).2.2.2.2.2.2.2.2 inc hmem
  rw [H.net_eq] at hnet'
  obtain rfl := Option.some.inj hnet'
  have hss0 := H.match0.snd_sync hft hiss_max
  have hnest : established inc.agreed inc.proto = false := by
    unfold established; rw [hss0.2.2.2.1, hS]; simp
  have records := htr.congestion_records
  have noCong : ∀ j, congestionNow ((entries inc.log).take j) = none :=
    TcpLayerTopHandshakeTickTrace.congestionNow_none_of_not_established records hnest
  have hnoCong : congestionNow (entries inc.log) = none := by
    have h0 := noCong (entries inc.log).length
    rwa [List.take_length] at h0
  have noLoss := TcpLayerTopDataGeneralGoReactInputs.noLoss_before_establishment records hnest
    H.match0.no_pending_obl
  have hsynx : (X).seg.header.flags.syn = false := H.syn
  have hsyn' : (X).seg.isSyn = false := by simpa [Segment.isSyn] using hsynx
  have hest' : established inc.agreed (inc.proto ++ [.received X]) = true := by
    unfold established
    rw [TcpLayerTopCloseArriveTwRfc.peerSyn_snoc_tw (Or.inl hsyn'), H.env.peer_syn, hsa']
    rfl
  -- the RTT witnesses (Karn, RFC 6298 section 3)
  have hrtt := TcpLayerTopDataGeneralGoRttInputs.open_rtt_witness (tv := tv) H.match0 hrec.retry
    H.env hseg H.ackf H.go H.lift
  have htime : ∀ e ∈ entries inc.log, e.time ≤ c.now.val := by
    have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
      intro ev hev te hte
      have h1 := H.rel.clock_inv.host_time_le ev hev te hte
      have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
        rw [H.rel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
      rw [H.now_eq]; omega
    exact TcpLayerTopRecoverable.entries_time_le_of_hostReads H.reads htimeH H.match0.in_names inc
      hmem
  have tsAfter : tsOkNow inc.agreed (inc.proto ++ [.received X]) = tsOkNow inc.agreed inc.proto := by
    unfold tsOkNow handshakeSeen
    rw [TcpLayerTopCloseArriveTwRfc.peerSyn_snoc_tw (Or.inl hsyn'),
      TcpLayerTopCloseArriveTwRfc.peerSyns_snoc_tw (Or.inl hsyn')
        (TcpLayerTopCloseArriveClosingGo.crossingSynAck_false_of_no_syn _ _ hsynx),
      TcpLayerTopDataRfcRx.ourSyns_snoc_received]
  have hports := TcpLayerTopDataGeneralGo.connectionPortsOk_snoc_rx (x := X) H.reads
    H.match0.in_names hmem ⟨H.dst, H.src⟩
  unfold ConnectionPortsOk at hports
  dsimp only at hports
  have honce := TcpLayerTopDataGeneralGoRttInputs.honce_open (x := X) (m := m) H.match0 hrec.records.1 hft
    htr H.env.ts_now tsAfter H.env.snd_una H.env.snd_nxt H.env.una_le_max
    (by have := H.env.flight_le; omega) hadv hack_le hunaq htime hseg rfl
    (TcpLayerTopDataGeneralGoRttInputs.ts_offset_of_pair H.rows H.slot hft (H.match0.pair_eq hft)
      H.net_eq H.dst H.src)
    (fun y hy => hports y (by rw [List.filterMap_append]; exact List.mem_append_left _ hy) _
      (by
        rw [List.filterMap_append]
        exact List.mem_append_right _
          (List.mem_filterMap.mpr ⟨.received X, List.mem_singleton_self _, rfl⟩)))
    H.tsval
  -- SMSS within the cap (the congestion SMSS is the send MSS, `SynUnackedCong.mss_eq`)
  have hrb := TcpLayerTopDataArriveQuietInputs.open_go_records_bundle (now := c.now) (bts := bts)
    (arv := arv) (m := m) (sg := sg) H.rel H.reads H.rows H.slot
    (H.st.imp_left fun hcw => by rw [hcw]; trivial) H.cs_nm H.match0 hrec H.net_eq H.syn
  have hcap0 : c.congestion.mss.val ≤
      smssCap (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) net inc.agreed (entries inc.log) :=
    TcpLayerTopRowPath.RowPathCong.smss_le_smssCap_of_cap H.match0 hrec.records.2.2.1 hrb.routes_empty hft
      hntw hnss (by show (peerSyn inc.proto).isSome = true; rw [H.env.peer_syn])
      (by rw [hcong0.mss_eq]; exact (H.match0.agreed_sync hft hnss).1)
      (config.receive_bytes (slotRecordId at_ c)) key net H.net_eq
  have quiet := TcpLayerTopHandshakeSynRecvGoReact.synRecv_adv_reaction_none (config.receive_bytes (slotRecordId at_ c))
    key net (m := m) (optRtt := rttOf (runsLaw laws) c sg.stamps ack tv) (optUrg := none) (cv := congOf c')
    htr H.match0 hnest hest' (.of_no_syn H.syn) H.ret
    (by show c'.congestion.mss.val ≤ _; rw [hkeepC, n_mss]; exact hcap0)
    (by
      show c'.congestion.cwnd.val ≤ initialWindow c'.congestion.mss.val
      rw [hkeepC, n_mss]; exact le_trans n_cwnd hcong0.iw_cap)
    (fun hl => by
      show c'.congestion.cwnd.val ≤ c'.congestion.mss.val
      rw [hkeepC, n_mss]; exact le_trans n_cwnd (hlost0 hl))
    (fun r hr => hrtt bts (arv.ce && rxInWin c arv.segment && ecnOn c) [] r hr) honce
  -- SND.UNA = ISS: no ECN-Echo cut (`handle_ece`'s guard, RFC 3168 section 6.1.1)
  have hnc : ¬ eceCut c sg :=
    TcpLayerTopDataGeneralGoSameAckFields.not_eceCut_of_una_iss (congrArg UScalar.val hS)
  have hreact := TcpLayerTopEceCutReaction.adv_reaction_ece_cut (c := c) (sg := sg) quiet
    (fun hc => absurd hc hnc)
  -- `cong_sync`: the first congestion record (`synRecv_go_cong_sync`)
  have hcong : Fld.cong_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) (some (congOf c')) (decide (eceCut c sg)) [])
        NM c'
      (incOf inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) (some (congOf c')) (decide (eceCut c sg)) []) := by
    have heq : incOf inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) (some (congOf c')) (decide (eceCut c sg))
        [] = procInc inc (Entry.received X m ::
          (TcpLayerTopDataGeneralGoAdvCong.headEs (X).t (rttOf (runsLaw laws) c sg.stamps ack tv) none ++
            [Entry.congestion (X).t (congOf c')] ++
            TcpLayerTopDataProcBurst.optCwnd (decide (eceCut c sg)) (X).t)) := by
      simp [incOf, burstEs, TcpLayerTopDataGeneralGoAdvCong.headEs,
        TcpLayerTopDataProcBurst.optEntry]
    rw [heq]
    have hiss_some : (sndState inc.agreed inc.proto).iss.isSome = true := by rw [hss0.1]; rfl
    have hnew : acksNew inc.agreed inc.proto X = true := by
      rw [TcpLayerTopCloseArrivePeerFinInputs.peerFin_go_acks_new (mem := mem) (laws := laws)
        H.env hiss_some hseg H.ackf H.go H.lift]
      exact decide_eq_true hadv
    have hlastw : c'.last_rx_ack_window.val = (X).seg.header.window.toNat := by
      rw [hc'last]
      change sg.window.val = arv.segment.header.window.toNat
      rw [hseg.window, UInt16.toNat_ofNat']
      have hb : sg.window.val < 65536 := sg.window.hBounds
      exact (Nat.mod_eq_of_lt hb).symm
    exact TcpLayerTopHandshakeSynRecvGoCong.synRecv_go_cong_sync H.match0.butKarn hrec.records.1.rto_sync hft hnss
      hcong0.mss_eq hcong0.prev_loss_zero noLoss noCong hS
      (by have := H.env.flight_le; omega) rfl H.ackf hnew (by rw [hc'una]; exact hunaq)
      (by rw [hc'una]; exact hadv) (by rw [hc'una, hc'max]; exact hack_le) hc'max
      (congrArg conn.Agreed.send_mss hc'agr)
      (congrArg conn.Agreed.stamps hc'agr) hc'ends
      (by rw [hkeepC]; exact n_mss) (by rw [hkeepC]; exact n_dup) (by rw [hkeepC]; exact n_nf)
      (by rw [hc'cold, n_prev])
      (fun _ => by rw [hkeepC]; exact n_rec) hc'has hlastw
  exact ⟨_, _, _, out_of_parts_iss H hS hcong0.not_fast (classS_epoch H hS)
    (close_go_retransmit_armed H) (some (congOf c')) (decide (eceCut c sg)) []
    (fun _ h0 => nomatch h0) (fun _ h0 => nomatch h0) (fun _ _ h0 => nomatch h0)
    (TcpLayerTopCloseArrivePeerFinResidual.burst_single (Or.inr rfl))
    (TcpLayerTopDataGeneralGoReact.reactionStep_nil (config.receive_bytes (slotRecordId at_ c)) key net inc.agreed
      inc.start.isReopened _)
    hreact hcong (adv_ecn_iss H hS hadv (fun h0 => n_nf h0.1) hnoCong)
    (TcpLayerTopStreamClosedClose.rxClosed_noCong hnoCong)
    (TcpLayerTopCloseArriveClosingGoClasses.adv_es_closed H _ _ (Or.inr (Or.inl fun pc hpc => by
      rw [hnoCong] at hpc; cases hpc)))⟩

#print axioms classS_any_out

end Classes
end TcpLayerTopCloseArriveClosingGoClassS
