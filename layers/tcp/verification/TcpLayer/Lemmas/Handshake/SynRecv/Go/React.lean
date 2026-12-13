import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Rfc.ActiveCloseOfOurFinSeqSomePeerFinSeqNone
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Data.General.Go.Adv.React.ProcOutOfAdv
import TcpLayer.Lemmas.Data.General.Go.React.Inputs.AdvReactionOkOpenAll
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Slice.SameAckEcnSyncLoss
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Handshake.PreEstRxTrace.ValidTraceUntimedSnocRx
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Rfc
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Cong.Fw1IssMaxLe
import TcpLayer.Lemmas.Handshake.SynSent.Est.Fields.SynAckRxUrgentFloor
import TcpLayer.Lemmas.Handshake.Tick.Trace.CongestionNowNoneOfNotEstablished
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Scoreboard

/-! # The receive's own reactions on the ACK that establishes from SYN-RECEIVED (`TcpLayerTopHandshakeSynRecvGoReact`)

RFC 9293 section 3.10.7.4, fifth check, SYN-RECEIVED STATE: "If SND.UNA <
SEG.ACK =< SND.NXT, then enter ESTABLISHED state and continue processing".
The old log is not established, so it holds no congestion record and no loss;
the arrival's congestion record is the first one (RFC 5681 section 3.1).

* `synRecv_smss_le_cap`: SMSS is within the spec's cap on the SYN-RECEIVED log
  (RFC 5681 section 2), the congestion SMSS being the send MSS
  (`SynRecvCong.mss_eq`) that `agreed_sync` bounds.
* `synRecv_adv_reaction_none`: `AdvReactionOk` of the receive's own reactions
  without a window cut, by `adv_reaction_ok_initial` (RFC 5681 section 3.1:
  the first congestion record, at most the initial window, one segment after
  a lost SYN or SYN,ACK).
* `synRecv_first_window`: the processed row's window as that record needs it.
* `synRecv_adv_reaction`: `AdvReactionOk` with the run's record, `cwndReduced`
  exactly on a `handle_ece` cut (RFC 3168 section 6.1.2), given that the
  window is not yet reduced on a cut.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopHandshakeSynRecvGoReact

open TcpLayerTopDataGeneralGoSameAckFields (eceBlock eceCut ece_bit)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoAdvCong (headEs)

section React

variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- A received segment without <SYN> is no lost SYN or SYN,ACK (RFC 5681
section 3.1, `synLost`): it is neither an initial SYN nor a SYN,ACK, and it
is not one of ours. -/
theorem synLost_snoc_nonsyn (p : List Event) (x : Rx) (hsyn : x.seg.header.flags.syn = false) :
    synLost (p ++ [.received x]) = synLost p := by
  have hinit : x.seg.isInitialSyn = false := by simp [Segment.isInitialSyn, hsyn]
  have hsa : x.seg.isSynAck = false := by simp [Segment.isSynAck, hsyn]
  unfold synLost
  rw [TcpLayerTopDataRfcRx.ourSyns_snoc_received, TcpLayerTopDataRfcRx.rxs_snoc_received,
    List.filter_append, List.filter_append]
  simp [hinit, hsa]

#print axioms synLost_snoc_nonsyn

/-- **SMSS within the spec's cap on the SYN-RECEIVED log** (RFC 5681 section
2: SMSS "is the size of the largest segment that the sender can transmit"):
`RowPathCong.smss_le_smssCap_of_cap` with the congestion SMSS the send MSS
(`SynRecvCong.mss_eq`, `RowReads.syn_recv_fresh`), which `agreed_sync` bounds
by SendMSS and the opening MMS_S less the options in use; the peer's SYN is
in the log (`phase` is SYN-RECEIVED). -/
theorem synRecv_smss_le_cap {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (rmi : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hp : TcpLayerTopRowPath.RowPathCong deviceMtu row inc)
    (hroute : returnRoutes (entries inc.log) = [] ∧ userRoute (entries inc.log) = none)
    (hst : row.state = .SynReceived) (hph : phase inc.agreed inc.proto = .synReceived)
    (fresh : TcpLayerTopRowReads.SynRecvCong row)
    (rb : Usize) (key : Std.Array U8 32#usize) (net : Network) (hnet : network inc.pair = some net) :
    row.congestion.mss.val ≤ smssCap (tcpLocalConfigOf rb deviceMtu key) net inc.agreed (entries inc.log) := by
  have four : HasFourTuple row.state := by rw [hst]; trivial
  have hss : row.state ≠ .SynSent := by rw [hst]; intro h; cases h
  have live : row.state ≠ .TimeWait := by rw [hst]; intro h; cases h
  exact TcpLayerTopRowPath.RowPathCong.smss_le_smssCap_of_cap rmi hp hroute four live hss
    (TcpLayerTopHandshakeSynRecvClassifyRfc.peerSyn_of_sr _ _ hph)
    (by rw [fresh.mss_eq]; exact (rmi.agreed_sync four hss).1) rb key net hnet

#print axioms synRecv_smss_le_cap

/-- **`AdvReactionOk` of the ACK that establishes the connection from
SYN-RECEIVED, without a window cut** (`adv_reaction_ok_initial`). The old log
is not established, so it holds no congestion record and no loss
(`noLoss_before_establishment`), and the ACK repairs nothing. The congestion
record `cv` is the first one (RFC 5681 section 3.1): the log is established
after the arrival (`hest'`), `cv` within the initial window of its SMSS
(`hiw`) and at one SMSS after a lost SYN or SYN,ACK (`hlost`; the arrival
itself is no SYN, `synLost_snoc_nonsyn`), and its SMSS within the cap
(`hcap`; the arrival and its RTT sample and urgent report keep the cap,
`smssCap_snoc_received`, `smssCap_append_headEs`). `rttWitness` and
`rttObligation` are `TcpLayerTopDataGeneralGoRttInputs.synRecv_rtt_inputs` and
`honce_open`. -/
theorem synRecv_adv_reaction_none (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn Bf Rn} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {optRtt optUrg : Option Nat} {cv : CongestionVars}
    {offer : Nat → List (Option Bool)} {handed cookie : Bool}
    (htr : EndpointTraceUntimed (tcpLocalConfigOf rb deviceMtu) key net 0 tcpEndpointConfig inc.agreed
      (entries inc.log) inc.start.isReopened offer handed cookie)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hnest : established inc.agreed inc.proto = false)
    (hest' : established inc.agreed (inc.proto ++ [.received x]) = true)
    (hsynx : x.seg.header.flags.syn = false) (hroute : x.arrival.returnRoute = none)
    (hcap : cv.smss ≤ smssCap (tcpLocalConfigOf rb deviceMtu key) net inc.agreed (entries inc.log))
    (hiw : cv.cwnd ≤ initialWindow cv.smss)
    (hlost : synLost inc.proto = true → cv.cwnd ≤ cv.smss)
    (rttWitness : ∀ r, optRtt = some r → TcpLayerTopDataProcBurst.ReceiveRttWitness inc.agreed (entries inc.log) x r)
    (rttObligation : ∀ i s n, i < (entries inc.log).length → (entries inc.log)[i]? = some (.sent s n) →
      (inc.own.any Ev.isRebuilt = false ∨ s.seg.header.flags.syn = false) →
      streamSend inc.agreed (proj ((entries inc.log).take i)) s.seg = true →
      sentOnce inc.agreed (entries inc.log) i s →
      (∃ y, occupies s.seg y = true ∧
        outstanding (sndState inc.agreed (proj (entries inc.log))) y = true ∧
        lt32 y (sndState inc.agreed (proj (entries inc.log) ++ [Event.received x])).una = true) →
      RttSamplingPossible inc.agreed (entries inc.log ++ [.received x m]) i (entries inc.log).length →
      (∃ k t r, i < k ∧ k < (entries inc.log).length ∧ (entries inc.log)[k]? = some (.rtt t r)) ∨
        ∃ r, optRtt = some r) :
    TcpLayerTopDataGeneralGoAdvReact.AdvReactionOk (tcpLocalConfigOf rb deviceMtu key) net inc.agreed
      (entries inc.log) x m optRtt optUrg (some cv) false (inc.own.any Ev.isRebuilt) := by
  have records := htr.congestion_records
  have noLoss := TcpLayerTopDataGeneralGoReactInputs.noLoss_before_establishment records hnest
    hm.no_pending_obl
  have hnoCong : congestionNow (entries inc.log) = none := by
    have h := TcpLayerTopHandshakeTickTrace.congestionNow_none_of_not_established records hnest
      (entries inc.log).length
    rwa [List.take_length] at h
  have hprojH : proj (headEs x.t optRtt optUrg : List (Entry Msg)) = [] := by
    unfold proj
    apply List.filterMap_eq_nil_iff.mpr
    intro e he
    rcases (TcpLayerTopDataGeneralGoAdvCong.headEs_quiet3 x.t optRtt optUrg e he).1 with
      ⟨t, r, rfl⟩ | ⟨t, rep, rfl⟩ | ⟨t, c, rfl⟩ <;> rfl
  have hsplit : entries inc.log ++ Entry.received x m :: headEs x.t optRtt optUrg =
      (entries inc.log ++ [Entry.received x m]) ++ headEs x.t optRtt optUrg := by simp
  have hproj3 : proj (entries inc.log ++ Entry.received x m :: headEs x.t optRtt optUrg) =
      inc.proto ++ [.received x] := by
    rw [hsplit, TcpLayerTopDataRfc.proj_append, hprojH, List.append_nil,
      TcpLayerTopDataRfc.proj_append]
    rfl
  have hcong3 : congestionNow (entries inc.log ++ Entry.received x m :: headEs x.t optRtt optUrg) =
      none := by
    rw [TcpLayerTopDataGeneralGoAdvCong.congestionNow_head, hnoCong]
  have hcap3 : smssCap (tcpLocalConfigOf rb deviceMtu key) net inc.agreed
      (entries inc.log ++ Entry.received x m :: headEs x.t optRtt optUrg) =
      smssCap (tcpLocalConfigOf rb deviceMtu key) net inc.agreed (entries inc.log) := by
    rw [hsplit, TcpLayerTopDataGeneralGoReactInputs.smssCap_append_headEs,
      TcpLayerTopDataGeneralGoReactInputs.smssCap_snoc_received _ _ _ _ _ _ hsynx hroute]
  refine TcpLayerTopDataGeneralGoReactInputs.adv_reaction_ok_initial (tcpLocalConfigOf rb deviceMtu key) net
    records hnest ?_ ?_ rttWitness rttObligation
  · refine ⟨?_, by rw [hcap3]; exact hcap, fun pc h => by rw [hcong3] at h; cases h⟩
    rw [hcong3]
    show established inc.agreed (proj _) = true ∧ cv.cwnd ≤ initialWindow cv.smss ∧
      (synLost (proj _) = true → cv.cwnd ≤ cv.smss)
    rw [hproj3, synLost_snoc_nonsyn _ _ hsynx]
    exact ⟨hest', hiw, hlost⟩
  · simp [repairs, TcpLayerTopHandshakeSynSentEstFields.lossEpisode_none_none _ _ noLoss]

#print axioms synRecv_adv_reaction_none

/-- **The first congestion record's window** (`synRecv_adv_reaction_none`'s `hiw`
and `hlost`, RFC 5681 section 3.1), for the record `cv` of the processed row
`c'`: the ACK stage does not grow cwnd and keeps SMSS (`SynRecvGoCongNative`),
and the old row's window is within the initial window
(`RowReads.syn_recv_fresh`, `SynRecvCong.iw_cap`) and at one SMSS after a lost
SYN or SYN,ACK (`RowReads.syn_recv_lost`). -/
theorem synRecv_first_window {c c' : conn.Conn Bf Rn} {inc : Inc Msg}
    (reads : TcpLayerTopRowReads.RowReads deviceMtu c inc) (hst : c.state = .SynReceived)
    (nat : TcpLayerTopHandshakeSynRecvGoCong.SynRecvGoCongNative c c') :
    c'.congestion.cwnd.val ≤ initialWindow c'.congestion.mss.val ∧
      (synLost inc.proto = true → c'.congestion.cwnd.val ≤ c'.congestion.mss.val) := by
  have fresh := reads.syn_recv_fresh hst
  have hm : c'.congestion.mss.val = c.congestion.mss.val := congrArg UScalar.val nat.mss
  refine ⟨?_, fun hl => ?_⟩
  · rw [hm]; exact Nat.le_trans nat.cwnd_le fresh.iw_cap
  · have h := (reads.syn_recv_lost hst).2 hl
    rw [hm]; exact Nat.le_trans nat.cwnd_le h

#print axioms synRecv_first_window

/-- **`AdvReactionOk` of the ACK that first establishes the log** (our SYN acknowledged by this
arrival: SYN-RECEIVED, or the FIN-WAIT-1 row a CLOSE in SYN-RECEIVED left), with the record the
run leaves: the congestion record is the processed row's congestion state `c'`, the first one
(RFC 5681 section 3.1: within the initial window `hiw`, one SMSS after a lost SYN or SYN,ACK
`hlost`, SMSS within the cap `hcap`), and `cwndReduced` follows exactly on a `handle_ece` cut
(`eceCut`, RFC 3168 section 6.1.2). Without a cut it is `synRecv_adv_reaction_none`. A cut
answers an ECN-Echo (`ece_bit`) on a connection that may mark (`hmay`), after an arrival that
leaves the connection open (it is processed, and the log after it is not LAST-ACK: `hla`), and
the window is not yet reduced (`hcut`): `adv_reaction_initial_ecn_cut`. -/
theorem first_adv_reaction (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {sg : arrive.Seg} {seg : Segment} {x : Rx} {m : RecvMore} {optRtt optUrg : Option Nat}
    {offer : Nat → List (Option Bool)} {handed cookie : Bool}
    (htr : EndpointTraceUntimed (tcpLocalConfigOf rb deviceMtu) key net 0 tcpEndpointConfig inc.agreed
      (entries inc.log) inc.start.isReopened offer handed cookie)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hnest : established inc.agreed inc.proto = false)
    (hest' : established inc.agreed (inc.proto ++ [.received x]) = true)
    (hseg : SegRel sg seg) (hxseg : x.seg = seg)
    (hsynx : x.seg.header.flags.syn = false) (hact : x.d.action = .process)
    (hroute : x.arrival.returnRoute = none)
    (hcap : c'.congestion.mss.val ≤ smssCap (tcpLocalConfigOf rb deviceMtu key) net inc.agreed (entries inc.log))
    (hiw : c'.congestion.cwnd.val ≤ initialWindow c'.congestion.mss.val)
    (hlost : synLost inc.proto = true → c'.congestion.cwnd.val ≤ c'.congestion.mss.val)
    (hla : lastAck inc.agreed (inc.proto ++ [Event.received x]) = false)
    (hmay : eceCut c sg → ecnMayMark inc.proto = true)
    (rttWitness : ∀ r, optRtt = some r → TcpLayerTopDataProcBurst.ReceiveRttWitness inc.agreed (entries inc.log) x r)
    (rttObligation : ∀ i s n, i < (entries inc.log).length → (entries inc.log)[i]? = some (.sent s n) →
      (inc.own.any Ev.isRebuilt = false ∨ s.seg.header.flags.syn = false) →
      streamSend inc.agreed (proj ((entries inc.log).take i)) s.seg = true →
      sentOnce inc.agreed (entries inc.log) i s →
      (∃ y, occupies s.seg y = true ∧
        outstanding (sndState inc.agreed (proj (entries inc.log))) y = true ∧
        lt32 y (sndState inc.agreed (proj (entries inc.log) ++ [Event.received x])).una = true) →
      RttSamplingPossible inc.agreed (entries inc.log ++ [.received x m]) i (entries inc.log).length →
      (∃ k t r, i < k ∧ k < (entries inc.log).length ∧ (entries inc.log)[k]? = some (.rtt t r)) ∨
        ∃ r, optRtt = some r)
    (hcut : eceCut c sg → reducedThisWindow inc.agreed (entries inc.log) = false) :
    TcpLayerTopDataGeneralGoAdvReact.AdvReactionOk (tcpLocalConfigOf rb deviceMtu key) net inc.agreed
      (entries inc.log) x m optRtt optUrg
      (some ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩)
      (decide (eceCut c sg)) (inc.own.any Ev.isRebuilt) := by
  have quiet := synRecv_adv_reaction_none rb key net (m := m) (optRtt := optRtt) (optUrg := optUrg)
    (cv := ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩)
    htr hm hnest hest' hsynx hroute hcap hiw hlost rttWitness rttObligation
  by_cases hc : eceCut c sg
  · rw [decide_eq_true hc]
    have hblock : (ecnOn c && ((sg.flags &&& arrive.ECE) != 0#u8)) = true := hc.1
    have hbits := (Bool.and_eq_true _ _).mp hblock
    refine TcpLayerTopDataGeneralGoReactInputs.adv_reaction_initial_ecn_cut quiet ?_ ?_ (hmay hc)
      (hcut hc)
    · show ended (inc.proto ++ [Event.received x]) = false ∧
        awaitingRstClose (inc.proto ++ [Event.received x]) = false ∧
        pendingAbort inc.agreed (inc.proto ++ [Event.received x]) = false ∧
        (lastAck inc.agreed (inc.proto ++ [Event.received x]) = true →
          ourFinAcked inc.agreed (inc.proto ++ [Event.received x]) = false)
      refine ⟨?_, ?_, TcpLayerTopHandshakePreEstRxTrace.pendingAbort_snoc_rx _ _ _,
        fun h => by rw [hla] at h; cases h⟩
      · rw [TcpLayerTopHandshakePreEstRxTrace.ended_snoc_rx, hm.not_ended]; simp [hact]
      · rw [TcpLayerTopHandshakePreEstRxTrace.awaitingRstClose_snoc_rx, hact]; rfl
    · rw [hxseg, hseg.flags, ← ece_bit]
      exact hbits.2
  · rw [decide_eq_false hc]
    exact quiet

#print axioms first_adv_reaction

/-- **`AdvReactionOk` of the ACK that establishes the connection from
SYN-RECEIVED**, with the record the run leaves: `first_adv_reaction` with the
processed row's congestion state (`SynRecvGoCongNative`: at most the old row's
window, the same SMSS, `synRecv_first_window`, `synRecv_smss_le_cap`); a cut's
connection may mark (`RowReads.ecn_may_mark`, our SYN,ACK having gone) and no
FIN of ours was sent in SYN-RECEIVED (`RowMatchesInc.fin_sent_iff`), so the log
after the arrival is not LAST-ACK. -/
theorem synRecv_adv_reaction (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {sg : arrive.Seg} {seg : Segment} {x : Rx} {m : RecvMore} {optRtt optUrg : Option Nat}
    {offer : Nat → List (Option Bool)} {handed cookie : Bool}
    (htr : EndpointTraceUntimed (tcpLocalConfigOf rb deviceMtu) key net 0 tcpEndpointConfig inc.agreed
      (entries inc.log) inc.start.isReopened offer handed cookie)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (reads : TcpLayerTopRowReads.RowReads deviceMtu c inc) (hp : TcpLayerTopRowPath.RowPathCong deviceMtu c inc)
    (hroutes : returnRoutes (entries inc.log) = [] ∧ userRoute (entries inc.log) = none)
    (hst : c.state = .SynReceived) (hph : phase inc.agreed inc.proto = .synReceived)
    (hfin0 : c.send.fin = .None ∨ c.send.fin = .Queued)
    (hnet : network inc.pair = some net)
    (hiss_max : c.send.iss.val < c.send.max.val)
    (nat : TcpLayerTopHandshakeSynRecvGoCong.SynRecvGoCongNative c c')
    (hnest : established inc.agreed inc.proto = false)
    (hest' : established inc.agreed (inc.proto ++ [.received x]) = true)
    (hseg : SegRel sg seg) (hxseg : x.seg = seg)
    (hsynx : x.seg.header.flags.syn = false) (hact : x.d.action = .process)
    (hroute : x.arrival.returnRoute = none)
    (rttWitness : ∀ r, optRtt = some r → TcpLayerTopDataProcBurst.ReceiveRttWitness inc.agreed (entries inc.log) x r)
    (rttObligation : ∀ i s n, i < (entries inc.log).length → (entries inc.log)[i]? = some (.sent s n) →
      (inc.own.any Ev.isRebuilt = false ∨ s.seg.header.flags.syn = false) →
      streamSend inc.agreed (proj ((entries inc.log).take i)) s.seg = true →
      sentOnce inc.agreed (entries inc.log) i s →
      (∃ y, occupies s.seg y = true ∧
        outstanding (sndState inc.agreed (proj (entries inc.log))) y = true ∧
        lt32 y (sndState inc.agreed (proj (entries inc.log) ++ [Event.received x])).una = true) →
      RttSamplingPossible inc.agreed (entries inc.log ++ [.received x m]) i (entries inc.log).length →
      (∃ k t r, i < k ∧ k < (entries inc.log).length ∧ (entries inc.log)[k]? = some (.rtt t r)) ∨
        ∃ r, optRtt = some r)
    (hcut : eceCut c sg → reducedThisWindow inc.agreed (entries inc.log) = false) :
    TcpLayerTopDataGeneralGoAdvReact.AdvReactionOk (tcpLocalConfigOf rb deviceMtu key) net inc.agreed
      (entries inc.log) x m optRtt optUrg
      (some ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩)
      (decide (eceCut c sg)) (inc.own.any Ev.isRebuilt) := by
  have first := synRecv_first_window reads hst nat
  have hcap0 := synRecv_smss_le_cap hm hp hroutes hst hph (reads.syn_recv_fresh hst) rb key net hnet
  have hmss : c'.congestion.mss.val = c.congestion.mss.val := congrArg UScalar.val nat.mss
  have hft : HasFourTuple c.state := by rw [hst]; trivial
  have hof : ourFinSeq (inc.proto ++ [Event.received x]) = none := by
    rw [TcpLayerTopCloseArriveRfc.ourFinSeq_snoc_received]
    exact (hm.fin_sent_iff hft).2 hfin0
  refine first_adv_reaction rb key net htr hm hnest hest' hseg hxseg hsynx hact hroute
    (by rw [hmss]; exact hcap0) first.1 first.2 (by simp [lastAck, hof]) (fun hc => ?_)
    rttWitness rttObligation hcut
  have hon : c.agreed.ecn = .On := by
    have hb := hc.1
    unfold eceBlock at hb
    cases he : c.agreed.ecn with
    | On => rfl
    | Off => simp [ecnOn, he] at hb
  exact reads.ecn_may_mark hft (by rw [hst]; intro h; cases h) (fun _ => hiss_max) hon

#print axioms synRecv_adv_reaction

end React

end TcpLayerTopHandshakeSynRecvGoReact
