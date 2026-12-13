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
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.AckStay
import TcpLayer.Lemmas.Close.Arrive.Closing.LastAck.DecodeReceivedSegFacts
import TcpLayer.Lemmas.Close.Arrive.LastAck.FinLog.RepOfDecodeReceived
import TcpLayer.Lemmas.Close.Arrive.LastAck.Log
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Ack.Seq
import TcpLayer.Lemmas.Data.General.Go.Adv.React.AdvSettle
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.Burst.ProcRxReactBurstOk
import TcpLayer.Lemmas.Data.Proc.NoPend
import TcpLayer.Lemmas.Data.Proc.Tail
import TcpLayer.Lemmas.Data.Rfc.React.RecReadsSnocLastNonWireReact
import TcpLayer.Lemmas.Data.Rfc.React.Trace.ReactionEndSnocReactionEqOrEnd
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Data.Rfc.Rx.EndpointTraceUntimedSnocReceived
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Lemmas.Cookie.NoRebuilt

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseLog TcpLayerTopCloseFrame
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseHelpers TcpLayerTopCloseReopen
open TcpLayerTopCloseArriveLastAckLog TcpLayerTopCloseArriveLastAckBurst
open TcpLayerTopCloseArriveClosingLastAck
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGo (segRel_of_take)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerUser (prefixes_snoc forall_snoc)
open TcpLayerTopDataRfc TcpLayerTopDataRfcRx TcpLayerTopDataRfcReact TcpLayerTopDataRfcReactTrace
open TcpLayerTopDataProcNoPend TcpLayerTopDataProcTail
open TcpLayerTopDataProcBurst (optEntry optCwnd ReceiveRttWitness proc_rx_rtt_trace_ok)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveLastAckFinLog

section LogHelpers

variable {α : Type}

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

private def CaAckedClause {Message : Type} (a : Agreed) (tr : List (Entry Message)) (x : Rx) : Prop :=
  (∀ i s n, i < tr.length → tr[i]? = some (.sent s n) →
    streamSend a (proj (tr.take i)) s.seg = true →
    (∃ y, occupies s.seg y = true ∧ (∀ k, i < k → k ≤ tr.length → outstanding (sndState a (proj (tr.take k))) y = true) ∧
      lt32 y (sndState a (proj tr ++ [Event.received x])).una = true) →
    (((List.range tr.length).filter (fun k => decide (i < k))).map fun k =>
      match tr[k]?, congestionNow (tr.take k) with
      | some (.congestion _ c), some pc =>
        if cubicOn (tr.take k) = false ∧ pc.ssthresh < pc.cwnd ∧ caGrowth a (tr.take k) = true then c.cwnd - pc.cwnd else 0
      | _, _ => 0).sum ≤ maxSmssInRange tr i (tr.length - 1))

private theorem adv_ca_acked {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg} {x : Rx}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hestL : established inc.agreed inc.proto = true)
    (hU : (sndState inc.agreed inc.proto).una = UInt32.ofNat c.send.una.val)
    (hN : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat c.send.max.val)
    (hle : c.send.una.val ≤ c.send.max.val)
    (hspan : c.send.max.val - c.send.una.val < 4294967296) :
    CaAckedClause inc.agreed (entries inc.log) x := by
  unfold CaAckedClause
  intro i s n hi hget hss hy
  set tr := entries inc.log with htr
  obtain ⟨y, hocc, hstay, -⟩ := hy
  have hout : outstanding (sndState inc.agreed inc.proto) y = true := by
    have h := hstay _ hi (Nat.le_refl _)
    rwa [List.take_of_length_le (Nat.le_refl _)] at h
  obtain ⟨yN, h1, h2, rfl⟩ := TcpLayerTopDataGeneralGoAckSeq.outstanding_nat _ _ _ y hU hN hle
    hspan hout
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, avoid, -⟩ := hm.cong_sync hft hestL
  have hw := avoid i s n hi hget hss yN h1 h2 hocc hstay
  dsimp only at hw
  obtain ⟨hz, hb⟩ := hw
  by_cases hr : c.congestion.round_end.val ≤ yN
  · refine Nat.le_trans (sum_filter_le tr.length i _ _ ?_)
      (Nat.le_trans (Nat.le_of_eq (hz hr)) (Nat.zero_le _))
    intro k
    generalize congestionNow (tr.take k) = q
    generalize tr[k]? = o
    rcases o with _ | e
    · exact Nat.zero_le _
    · cases e <;> try exact Nat.zero_le _
      rcases q with _ | pc
      · exact Nat.zero_le _
      · dsimp only
        split_ifs with hp hq
        · exact Nat.le_refl _
        · exact absurd ⟨hp.1, Nat.le_of_lt hp.2.1, hp.2.2⟩ hq
        · exact Nat.zero_le _
        · exact Nat.zero_le _
  · refine Nat.le_trans (sum_filter_le tr.length i _ _ ?_) (hb (by omega))
    intro k
    generalize congestionNow (tr.take k) = q
    generalize tr[k]? = o
    rcases o with _ | e
    · exact Nat.zero_le _
    · cases e <;> try exact Nat.zero_le _
      rcases q with _ | pc
      · exact Nat.zero_le _
      · dsimp only
        split_ifs with hp hq
        · exact Nat.le_refl _
        · exact absurd ⟨hp.1, Nat.le_of_lt hp.2.1, hp.2.2⟩ hq
        · exact Nat.zero_le _
        · exact Nat.zero_le _

private def RepairAckedClause {Message : Type} (a : Agreed) (tr : List (Entry Message)) (x : Rx) : Prop :=
  ∀ i s n rx0 m0, i < tr.length → tr[i]? = some (.received rx0 m0) →
    repairs a (tr.take i) rx0 = true →
    ∀ i', i < i' → i' < tr.length → tr[i']? = some (.sent s n) →
    streamSend a (proj (tr.take i')) s.seg = true →
    (∃ y, occupies s.seg y = true ∧ (∀ k, i' < k → k ≤ tr.length → outstanding (sndState a (proj (tr.take k))) y = true) ∧
      lt32 y (sndState a (proj tr ++ [Event.received x])).una = true) →
    (∀ k, i < k → k < tr.length → ∀ e', tr[k]? = some e' →
      (match e' with
       | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
       | .congestion _ c' =>
           reactionEnd tr i ≤ k →
           ∀ pc', congestionNow (tr.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
       | _ => True)) →
    (((List.range tr.length).filter (fun k => decide (i' < k))).map fun k =>
      match tr[k]?, congestionNow (tr.take k) with
      | some (.congestion _ c), some pc => if cubicOn (tr.take k) = false then c.cwnd - pc.cwnd else 0
      | _, _ => 0).sum ≤ maxSmssInRange tr i' (tr.length - 1)

private theorem adv_repair_acked {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg} {x : Rx}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hestL : established inc.agreed inc.proto = true)
    (hU : (sndState inc.agreed inc.proto).una = UInt32.ofNat c.send.una.val)
    (hN : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat c.send.max.val)
    (hle : c.send.una.val ≤ c.send.max.val)
    (hspan : c.send.max.val - c.send.una.val < 4294967296) :
    RepairAckedClause inc.agreed (entries inc.log) x := by
  unfold RepairAckedClause
  intro i s n rx0 m0 hi hget hrep i' hii' hi' hget' hss hy hprem
  obtain ⟨y, hocc, hstay, -⟩ := hy
  have hout : outstanding (sndState inc.agreed inc.proto) y = true := by
    have h := hstay _ hi' (Nat.le_refl _)
    rwa [List.take_of_length_le (Nat.le_refl _)] at h
  obtain ⟨yN, h1, h2, rfl⟩ := TcpLayerTopDataGeneralGoAckSeq.outstanding_nat _ _ _ y hU hN hle
    hspan hout
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, rep⟩ := hm.cong_sync hft hestL
  unfold rowRepairHistory at rep
  dsimp only at rep
  obtain ⟨-, hsum⟩ := rep i rx0 m0 hi hget hrep (fun k h1 h2 e' he => by
    have := hprem k h1 h2 e' he
    cases e' <;> exact this)
  have hw := hsum i' s n hii' hi' hget' hss yN h1 h2 hocc hstay
  refine Nat.le_trans (sum_filter_le (entries inc.log).length i' _ _ ?_) (le_of_round_cases hw)
  intro k
  generalize congestionNow ((entries inc.log).take k) = q
  generalize (entries inc.log)[k]? = o
  rcases o with _ | e
  · exact Nat.le_refl _
  · cases e <;> rcases q with _ | pc <;> exact Nat.le_refl _

end LogHelpers

section ZeroCongTrace

variable {Message : Type}

/-- `endpointTraceUntimed_snoc_nonWireReact` with the full `LossRecoveryOk`
intermediate-entry premise forwarded to `hcong_lrec5`. -/
private theorem endpointTraceUntimed_snoc_nonWireReact_full {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {cfg : EndpointConfig} {a : Agreed}
    {tr : List (Entry Message)} {reopened : Bool} {e : Entry Message}
    {offer : Nat → List (Option Bool)} {handed cookie : Bool}
    (he : IsNonWireReactEntry e)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened offer handed cookie)
    (htime : ∀ y ∈ tr, y.time ≤ e.time)
    (hclose_tail : ∀ i, i + 1 = tr.length →
      (∀ x m, tr[i]? = some (.received x m) → x.d.action = .reset →
        ∃ t, e = .report t (resetReport a (proj (tr.take i)))) ∧
      (∀ t c, tr[i]? = some (.wire (.closed t c)) → (c = .finished ∨ c = .timeWaitDone ∨ c = .handOff) →
        ∃ t', e = .report t' .closedNormally))
    (hicmp_tail : ∀ i t ic, i + 1 = tr.length → tr[i]? = some (.icmp t ic) →
      ic.soft = true → ic.seqInFlight a (proj (tr.take i)) = true →
      reportsOn cfg (tr.take i) = true →
      ∃ t', e = .report t' (.icmp ic.ipv6 ic.type ic.code))
    (hr2_tail : ∀ i t, i + 1 = tr.length → tr[i]? = some (.timerExpired t) →
      ∀ y, earliestRtoPosition a (tr.take i) = some y →
      ∀ r2, (thresholds cfg a (tr.take i) y).2 = some r2 →
      r2ReachedAtTimeout a (tr.take i) y t r2 = true →
      probesAnswered a (proj (tr.take i)) = false → False)
    (hcloseCall_tail : ∀ i t, tr[i]? = some (.user t .close) →
      connectionLive a (tr.take i) reopened = true →
      (phase a (proj (tr.take i)) = .start ∨ phase a (proj (tr.take i)) = .synSent) →
      i + 1 < tr.length ∧ (0 < queued a (tr.take i) → i + 2 < tr.length))
    (huserTo_tail : ∀ i t, tr[i]? = some (.timerExpired t) →
      userTimeoutExpiredAt a (tr.take i) t = true → i + 2 < tr.length)
    (huserTo_close_tail : ∀ i t, i + 1 = tr.length → tr[i]? = some (.wire (.closed t .timeout)) →
      userTimeoutExpiredAt a (tr.take i) t = true →
      ∃ t', e = .report t' .userTimeout)
    (hrtt_new : ∀ t r, e = .rtt t r →
      ∃ j x m, j < tr.length ∧ lastTrigger tr = some (j, .received x m) ∧
        !(tr.drop (j + 1)).any Entry.isRtt = true ∧
        let p := proj (tr.take j)
        acksNew a p x = true ∧
        ((∃ i s n, i < j ∧ tr[i]? = some (.sent s n) ∧ streamSend a (proj (tr.take i)) s.seg = true ∧
          (∃ y, occupies s.seg y = true ∧ outstanding (sndState a p) y = true ∧
            lt32 y (sndState a (p ++ [.received x])).una = true) ∧
          r = x.t - s.t ∧ sentOnce a (tr.take j) i s) ∨
         (tsOkNow a (p ++ [.received x]) = true ∧
          ∃ ticks, x.d.rttSampleTicks = some ticks ∧ ticks.toNat < 2147483648 ∧
            r = ticks.toNat)))
    (hcong_new : ∀ t c, e = .congestion t c → CongestionRecordOk (cfgOf secret) net a tr c)
    (hcong_ca : ∀ t c, e = .congestion t c →
      ∀ i j s n x m, i < j → j < tr.length → tr[i]? = some (.sent s n) → tr[j]? = some (.received x m) →
      reactionEnd tr j = tr.length →
      streamSend a (proj (tr.take i)) s.seg = true →
      (∃ y, occupies s.seg y = true ∧ (∀ k, i < k → k ≤ j → outstanding (sndState a (proj (tr.take k))) y = true) ∧
        lt32 y (sndState a (proj (tr.take (j + 1)))).una = true) →
      (((List.range (tr.length + 1)).filter (fun k => decide (i < k ∧ k ≤ tr.length))).map fun k =>
        match (tr ++ [e])[k]?, congestionNow ((tr ++ [e]).take k) with
        | some (Entry.congestion _ c0), some pc =>
          if cubicOn ((tr ++ [e]).take k) = false ∧ pc.ssthresh < pc.cwnd ∧ caGrowth a ((tr ++ [e]).take k) = true then c0.cwnd - pc.cwnd else 0
        | _, _ => 0).sum ≤ maxSmssInRange (tr ++ [e]) i tr.length)
    (hcong_lrec4 : ∀ t c, e = .congestion t c →
      ∀ i x m, i < tr.length → tr[i]? = some (.received x m) → repairs a (tr.take i) x = true →
      reactionEnd tr i < tr.length →
      cubicOn tr = false →
      (∀ j, i < j → j < tr.length → ∀ e', tr[j]? = some e' →
        (match e' with | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False | _ => True)) →
      ∀ pc, congestionNow tr = some pc → c.cwnd ≤ pc.cwnd + c.smss)
    (hcong_lrec5 : ∀ t c, e = .congestion t c →
      ∀ i j s n x m, i < tr.length → tr[i]? = some (.received x m) → repairs a (tr.take i) x = true →
      ∀ i', i < i' → i' < j → j < tr.length → tr[i']? = some (.sent s n) →
      streamSend a (proj (tr.take i')) s.seg = true →
      ∀ x' m', tr[j]? = some (.received x' m') →
      reactionEnd tr j = tr.length →
      (∃ y, occupies s.seg y = true ∧ (∀ k, i' < k → k ≤ j → outstanding (sndState a (proj (tr.take k))) y = true) ∧
        lt32 y (sndState a (proj (tr.take (j + 1)))).una = true) →
      (∀ k, i < k → k < tr.length → ∀ e', tr[k]? = some e' →
        (match e' with
         | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
         | .congestion _ c' =>
             reactionEnd tr i ≤ k →
             ∀ pc', congestionNow (tr.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
         | _ => True)) →
      (((List.range (tr.length + 1)).filter (fun k => decide (i' < k ∧ k ≤ tr.length))).map fun k =>
        match (tr ++ [e])[k]?, congestionNow ((tr ++ [e]).take k) with
        | some (Entry.congestion _ c0), some pc => if cubicOn ((tr ++ [e]).take k) = false then c0.cwnd - pc.cwnd else 0
        | _, _ => 0).sum ≤ maxSmssInRange (tr ++ [e]) i' tr.length)
    (hicmp_rep : ∀ t ipv6 typ code, e = .report t (.icmp ipv6 typ code) →
      ¬ (ipv6 = false ∧ typ = 4))
    (hrep_sound : ∀ t r, e = .report t r →
      match r with
      | .closedNormally =>
        ∃ j tc c, inResponse (tr ++ [e]) j tr.length = true ∧ tr[j]? = some (.wire (.closed tc c)) ∧
          (c = .finished ∨ c = .timeWaitDone ∨ c = .handOff)
      | .aborted =>
        (∃ j x m, inResponse (tr ++ [e]) j tr.length = true ∧ tr[j]? = some (.received x m) ∧ x.d.action = .reset) ∨
        (∃ j tc, inResponse (tr ++ [e]) j tr.length = true ∧ tr[j]? = some (.wire (.closed tc .abort))) ∨
        (∃ j tc, inResponse (tr ++ [e]) j tr.length = true ∧ tr[j]? = some (.wire (.closed tc .timeout))) ∨
        (∃ j tu, inResponse (tr ++ [e]) j tr.length = true ∧ tr[j]? = some (.user tu .abort)) ∨
        (∃ j trc, inResponse (tr ++ [e]) j tr.length = true ∧ tr[j]? = some (.reclaimed trc))
      | .refused =>
        ∃ j x m, inResponse (tr ++ [e]) j tr.length = true ∧ tr[j]? = some (.received x m) ∧
          x.d.action = .reset ∧ phase a (proj (tr.take j)) = .synReceived
      | .closing =>
        ∃ j tu, inResponse (tr ++ [e]) j tr.length = true ∧ tr[j]? = some (.user tu .close) ∧
          (phase a (proj (tr.take j)) = .start ∨ phase a (proj (tr.take j)) = .synSent) ∧
          0 < queued a (tr.take j)
      | .urgent n =>
        ∃ j x m, j < tr.length ∧ tr.length < reactionEnd (tr ++ [e]) j ∧ tr[j]? = some (.received x m) ∧
          x.d.action = .process ∧
          let p := proj (tr.take j)
          phase a (p ++ [.received x]) = .synchronized ∧ (peerFinSeq a p).isNone = true ∧
          let consumed := (receivedStream (tr.take j)).length
          ∃ uOff, rxUrgentOffset a p x = some uOff ∧ consumed < uOff ∧
            (match rcvUpOffset a p with
             | none => true
             | some v => decide (v ≤ consumed) || decide (v < uOff)) = true ∧
            n = uOff - consumed
      | .icmp ipv6 typ code =>
        ∃ j ti ic, inResponse (tr ++ [e]) j tr.length = true ∧ tr[j]? = some (.icmp ti ic) ∧
          ic.ipv6 = ipv6 ∧ ic.type = typ ∧ ic.code = code ∧
          ic.sourceQuench = false ∧ ic.seqInFlight a (proj (tr.take j)) = true
      | .excessiveRetransmission =>
        ∃ y, (outstanding (sndState a (proj tr)) y = true ∨ earliestRtoPosition a tr = some y) ∧
          reached a tr y t (thresholds cfg a tr y).1 = true ∧
          probesAnswered a (proj tr) = false
      | .userTimeout =>
        (∃ j te, inResponse (tr ++ [e]) j tr.length = true ∧ tr[j]? = some (.timerExpired te) ∧
          userTimeoutExpiredAt a (tr.take j) te = true) ∨
        (∃ j tc, inResponse (tr ++ [e]) j tr.length = true ∧ tr[j]? = some (.wire (.closed tc .timeout)) ∧
          userTimeoutExpiredAt a (tr.take j) tc = true)
      | .abandoned n =>
        (∃ j x m, inResponse (tr ++ [e]) j tr.length = true ∧ tr[j]? = some (.received x m) ∧
          x.d.action = .toListen ∧
          0 < queued a (tr.take j) ∧ queued a (tr.take j) ≤ n) ∨
        (∃ j tc c, inResponse (tr ++ [e]) j tr.length = true ∧ tr[j]? = some (.wire (.closed tc c)) ∧
          (c = .hardIcmp true ∨ c = .toListenTimeout) ∧
          0 < queued a (tr.take j) ∧ queued a (tr.take j) ≤ n)) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [e]) reopened offer handed cookie := by
  have hproj : proj (tr ++ [e]) = proj tr := proj_snoc_none tr e (isNonWireReact_event?_none he)
  have hreact : e.isReaction = true := isNonWireReact_isReaction he
  rcases htr with
    ⟨hShape, hTimes, hCfgV, hTsNew, hValid,
     hRttClear, hRetrans, hTimeoutResend, hRttSamples, hRttPerRtt,
     hR1, hR2, hTimeoutClose, hKeepAlive,
     hCongRec, hCaPerRtt, hCwndBound, hEceTimer, hEcnResp, hCwndRed,
     hCloseRep, hUrgRep, hSendUrg, hWndUpd,
     hUserState, hOpen, hPush, hIcmp, hIpFields, hLossRec, hLocalAddr, hRetRoute,
     hSendData, hSendAfterClose, hFinAfterClose, hAbortCall, hRecvData,
     hAbortClose, hRefused, hCloseCall, hLossDet, hSynReq, hUserTimeout, hRepSound, hTsOffer, hChallenge, hIsn⟩
  refine ⟨?_, ?_, hCfgV, hTsNew, ?_,
    ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hShape x hx
    · simp only [List.mem_singleton] at hx; subst hx
      rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
  · intro i j hij x y hi hj
    by_cases hltj : j < tr.length
    · rw [getElem?_snoc_lt (by omega)] at hi
      rw [getElem?_snoc_lt hltj] at hj
      exact hTimes i j hij x y hi hj
    · by_cases heqj : j = tr.length
      · subst heqj
        simp at hj; subst hj
        rw [getElem?_snoc_lt hij] at hi
        exact htime x (List.mem_of_getElem? hi)
      · have : (tr ++ [e]).length ≤ j := by simp; omega
        rw [List.getElem?_eq_none this] at hj; cases hj
  · rw [hproj]; exact hValid
  · unfold RttClearOk; rw [forall_snoc]; refine ⟨hRttClear, ?_⟩
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
  · unfold RetransmitTimingOkFor; rw [forall_snoc]; refine ⟨hRetrans, ?_⟩
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
  · intro i j t hij hi hout
    dsimp only
    intro x m hj hsack hmid hltuna hdata hret z hz
    obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (nwr_ne_sent he x m)
    have hlti : i < tr.length := by omega
    rw [getElem?_snoc_lt hlti] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hout hsack hltuna
    rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hltuna hret hz
    have hmid' : ∀ k, i < k → k < j → ∀ r m', tr[k]? = some (.received r m') →
        r.d.action = .process → r.seg.sackValues = [] := by
      intro k hk1 hk2 r m' hk hact
      exact hmid k hk1 hk2 r m' (by rw [getElem?_snoc_lt (by omega)]; exact hk) hact
    obtain ⟨k, y, n, hk1, hk2, hk, hss, hocc⟩ :=
      hTimeoutResend i j t hij hi hout x m hj' hsack hmid' hltuna hdata hret z hz
    exact ⟨k, y, n, hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk,
      by rw [take_snoc_of_le (by omega)]; exact hss, hocc⟩
  · intro k t r hk
    by_cases hltk : k < tr.length
    · rw [getElem?_snoc_lt hltk] at hk
      obtain ⟨j, x, m, hjk, htrig, hno, hacks, hdisj⟩ := hRttSamples k t r hk
      refine ⟨j, x, m, hjk, ?_, ?_, ?_, ?_⟩
      · rw [take_snoc_of_le (Nat.le_of_lt hltk)]; exact htrig
      · rw [take_snoc_of_le (Nat.le_of_lt hltk)]; exact hno
      · rw [take_snoc_of_le (by omega)]; exact hacks
      · rcases hdisj with ⟨i, s, n, hij, hi, hss, hocc, hdt, hok⟩ | ⟨hts, hticks⟩
        · left
          refine ⟨i, s, n, hij, by rw [getElem?_snoc_lt (by omega)]; exact hi,
            by rw [take_snoc_of_le (by omega)]; exact hss,
            by rw [take_snoc_of_le (by omega)]; exact hocc,
            hdt, by rw [take_snoc_of_le (by omega)]; exact hok⟩
        · right
          exact ⟨by rw [take_snoc_of_le (by omega)]; exact hts, hticks⟩
    · by_cases heqk : k = tr.length
      · subst heqk; simp at hk
        obtain ⟨j, x, m, hjk, htrig, hno, hacks, evidence⟩ := hrtt_new t r hk
        refine ⟨j, x, m, hjk, ?_, ?_, ?_, ?_⟩
        · rw [take_snoc_of_le (Nat.le_refl _), List.take_length]; exact htrig
        · rw [take_snoc_of_le (Nat.le_refl _), List.take_length]; exact hno
        · rw [take_snoc_of_le (Nat.le_of_lt hjk)]; exact hacks
        · rcases evidence with ⟨i, s, n, hij, hi, hss, hocc, hdt, hso⟩ | ⟨hts, hticks⟩
          · left
            refine ⟨i, s, n, hij, by rw [getElem?_snoc_lt (by omega)]; exact hi,
              by rw [take_snoc_of_le (by omega)]; exact hss,
              by rw [take_snoc_of_le (Nat.le_of_lt hjk)]; exact hocc,
              hdt, by rw [take_snoc_of_le (Nat.le_of_lt hjk)]; exact hso⟩
          · right
            exact ⟨by rw [take_snoc_of_le (Nat.le_of_lt hjk)]; exact hts, hticks⟩
      · have : (tr ++ [e]).length ≤ k := by simp; omega
        rw [List.getElem?_eq_none this] at hk; cases hk
  · intro i j s n x m hij hre hi hj hck hss hso hocc hno_ret
    obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (nwr_ne_received he x m)
    obtain ⟨hre_eq, hre_lt⟩ := reactionEnd_snoc_reaction_lt hltj hreact hre
    have hlti : i < tr.length := by omega
    rw [getElem?_snoc_lt hlti] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hss
    rw [take_snoc_of_le (Nat.le_of_lt hltj), take_snoc_of_le (by omega)] at hocc
    rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hso
    have hno_ret' := (rttSamplingPossible_append a tr [e] i j hltj).mp hno_ret
    obtain ⟨k, hik, hkre, t, r, hk⟩ := hRttPerRtt i j s n x m hij hre_lt hi hj' hck hss hso hocc hno_ret'
    exact ⟨k, hik, by rw [hre_eq]; exact hkre, t, r, by rw [getElem?_snoc_lt (by omega)]; exact hk⟩
  · exact r1Ok_snoc_nonSend cfg a tr e (nwr_ne_sent he) hR1
  · refine ⟨?_, ?_, ?_⟩
    · intro j z n hj hss y hocc hout hsa r2 hr2
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (nwr_ne_sent he z n)
      rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hss hout hsa hr2 ⊢
      exact hR2.1 j z n hj' hss y hocc hout hsa r2 hr2
    · intro i t hi _ y hy r2 hr2 hreach hpa
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (nwr_ne_timer he t)
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hy hr2 hreach hpa
      by_cases hi1 : i + 1 < tr.length
      · obtain ⟨k, t', hresp, hk⟩ := hR2.2.1 i t hi' hi1 y hy r2 hr2 hreach hpa
        have hltk : k < tr.length := by
          rcases hk with hk | ⟨_, hk⟩ <;> exact (List.getElem?_eq_some_iff.mp hk).1
        refine ⟨k, t', by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hresp, ?_⟩
        rcases hk with hk | ⟨hp, hk⟩
        · exact Or.inl (by rw [getElem?_snoc_lt hltk]; exact hk)
        · exact Or.inr ⟨by rw [take_snoc_of_le (Nat.le_of_lt hlti)]; exact hp,
            by rw [getElem?_snoc_lt hltk]; exact hk⟩
      · exact False.elim (hr2_tail i t (by omega) hi' y hy r2 hr2 hreach hpa)
    · rw [prefixes_snoc, List.forall_mem_append]
      refine ⟨hR2.2.2, ?_⟩
      simp only [List.mem_singleton]
      intro pe hp
      subst pe
      cases e <;> simp_all [IsNonWireReactEntry]
  · intro i t cause hcause hi
    obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (nwr_ne_wire he _)
    rw [take_snoc_of_le (Nat.le_of_lt hlti)]
    rcases hTimeoutClose i t cause hcause hi' with ⟨j, te, y, r2, hresp, hj, hrest⟩ | h2 | h3
    · have hji := lt_of_inResponse hresp
      exact Or.inl ⟨j, te, y, r2,
        by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
        by rw [getElem?_snoc_lt (by omega)]; exact hj,
        by rw [take_snoc_of_le (by omega)]; exact hrest⟩
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
  · unfold KeepAliveOk; rw [forall_snoc]; refine ⟨hKeepAlive, ?_⟩
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
  · exact hCongRec.snoc_nonSend (nwr_ne_sent he) hcong_new
      (fun _ _ h => by rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases h)
  · intro i j s n x m hij hi hj hss hocc
    obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (nwr_ne_received he x m)
    have hlti : i < tr.length := by omega
    rw [getElem?_snoc_lt hlti] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hss
    rw [TcpLayerAckStay.ackStay_append hltj] at hocc
    dsimp only
    rcases reactionEnd_snoc_reaction_eq_or_end hltj hreact with ⟨hre_lt, hre_eq⟩ | ⟨hre_end, hre_succ⟩
    · have hre_pos : 0 < reactionEnd tr j := Nat.lt_of_le_of_lt (Nat.zero_le _) (reactionEnd_gt tr j)
      have hhi_lt : reactionEnd tr j - 1 < tr.length := by omega
      rw [hre_eq, maxSmssInRange_snoc_of_lt tr e i (reactionEnd tr j - 1) hhi_lt,
        List.length_append, List.length_singleton]
      have hflt : (List.range (tr.length + 1)).filter (fun k => decide (i < k ∧ k ≤ reactionEnd tr j - 1)) =
          (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ reactionEnd tr j - 1)) :=
        range_filter_snoc_lt tr.length _ (reactionEnd tr j - 1) hhi_lt (fun k hk => (of_decide_eq_true hk).2)
      rw [hflt]
      refine Nat.le_trans (Nat.le_of_eq ?_) (hCaPerRtt i j s n x m hij hi hj' hss hocc)
      congr 1
      apply List.map_congr_left
      intro k hk
      rw [List.mem_filter] at hk
      have hkle : k ≤ reactionEnd tr j - 1 := (of_decide_eq_true hk.2).2
      rw [getElem?_snoc_lt (by omega), take_snoc_of_le (by omega)]
    · rw [hre_succ]
      have hsub : tr.length + 1 - 1 = tr.length := by omega
      rw [hsub, List.length_append, List.length_singleton]
      rcases he with ⟨t, r, rfl⟩ | ⟨t, c, rfl⟩ | ⟨t, rep, rfl⟩
      · have hbase := hCaPerRtt i j s n x m hij hi hj' hss hocc
        rw [hre_end] at hbase
        have hmax_eq : maxSmssInRange (tr ++ [Entry.rtt t r]) i tr.length = maxSmssInRange tr i (tr.length - 1) := by
          unfold maxSmssInRange
          rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append, List.filterMap_append]
          simp only [List.filter_cons, List.filter_nil, hlti, Nat.le_refl, and_self, decide_true,
            ↓reduceIte, List.filterMap_cons, List.filterMap_nil,
            List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, List.append_nil]
          congr 1
          have hflt_eq : (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length)) =
              (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length - 1)) := by
            apply List.filter_congr; intro k hk; rw [List.mem_range] at hk
            have h1 : k ≤ tr.length := Nat.le_of_lt hk
            have h2 : k ≤ tr.length - 1 := by omega
            simp [h1, h2]
          rw [hflt_eq]
          apply List.filterMap_congr; intro k hk; rw [List.mem_filter, List.mem_range] at hk
          rw [getElem?_snoc_lt hk.1]
        rw [hmax_eq]
        refine Nat.le_trans (Nat.le_of_eq ?_) hbase
        rw [List.range_succ, List.filter_append, List.map_append, List.sum_append]
        simp only [List.filter_cons, List.filter_nil, hlti, Nat.le_refl, and_self, decide_true,
          ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, Nat.add_zero]
        have hflt_eq : (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length)) =
            (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length - 1)) := by
          apply List.filter_congr; intro k hk; rw [List.mem_range] at hk
          have h1 : k ≤ tr.length := Nat.le_of_lt hk
          have h2 : k ≤ tr.length - 1 := by omega
          simp [h1, h2]
        rw [hflt_eq]; congr 1
        apply List.map_congr_left; intro k hk; rw [List.mem_filter, List.mem_range] at hk
        rw [getElem?_snoc_lt hk.1, take_snoc_of_le (Nat.le_of_lt hk.1)]
      · exact hcong_ca t c rfl i j s n x m hij hltj hi hj' hre_end hss hocc
      · have hbase := hCaPerRtt i j s n x m hij hi hj' hss hocc
        rw [hre_end] at hbase
        have hmax_eq : maxSmssInRange (tr ++ [Entry.report t rep]) i tr.length = maxSmssInRange tr i (tr.length - 1) := by
          unfold maxSmssInRange
          rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append, List.filterMap_append]
          simp only [List.filter_cons, List.filter_nil, hlti, Nat.le_refl, and_self, decide_true,
            ↓reduceIte, List.filterMap_cons, List.filterMap_nil,
            List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, List.append_nil]
          congr 1
          have hflt_eq : (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length)) =
              (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length - 1)) := by
            apply List.filter_congr; intro k hk; rw [List.mem_range] at hk
            have h1 : k ≤ tr.length := Nat.le_of_lt hk
            have h2 : k ≤ tr.length - 1 := by omega
            simp [h1, h2]
          rw [hflt_eq]
          apply List.filterMap_congr; intro k hk; rw [List.mem_filter, List.mem_range] at hk
          rw [getElem?_snoc_lt hk.1]
        rw [hmax_eq]
        refine Nat.le_trans (Nat.le_of_eq ?_) hbase
        rw [List.range_succ, List.filter_append, List.map_append, List.sum_append]
        simp only [List.filter_cons, List.filter_nil, hlti, Nat.le_refl, and_self, decide_true,
          ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, Nat.add_zero]
        have hflt_eq : (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length)) =
            (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length - 1)) := by
          apply List.filter_congr; intro k hk; rw [List.mem_range] at hk
          have h1 : k ≤ tr.length := Nat.le_of_lt hk
          have h2 : k ≤ tr.length - 1 := by omega
          simp [h1, h2]
        rw [hflt_eq]; congr 1
        apply List.map_congr_left; intro k hk; rw [List.mem_filter, List.mem_range] at hk
        rw [getElem?_snoc_lt hk.1, take_snoc_of_le (Nat.le_of_lt hk.1)]
  · unfold CwndBoundOk; rw [forall_snoc]; refine ⟨hCwndBound, ?_⟩
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
  · refine ⟨?_, ?_⟩
    · intro i x m hi hact hece hecn hred c hcn hcw j s n hij hj hnew
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (nwr_ne_sent he s n)
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hecn hred hcn
      rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hnew
      obtain ⟨k, t, hk1, hk2, hk, hdt⟩ := hEceTimer.1 i x m hi hact hece hecn hred c hcn hcw j s n hij hj' hnew
      have hre_le_j : reactionEnd tr i ≤ j := reactionEnd_le_of_nonReaction hij hj' rfl
      refine ⟨k, t, hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk, ?_⟩
      unfold rtoAtReaction at hdt ⊢
      rw [reactionEnd_snoc_reaction_of_lt hlti (by omega), take_snoc_of_le (by omega)]
      exact hdt
    · intro i x m hi hact hece hecn hred c hcn hcw k t hik hk hno
      have hltk := ecnHoldExpiry_snoc_lt hk (by rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
      rw [getElem?_snoc_lt hltk] at hk
      obtain ⟨expiry, found, isExpiry⟩ := Option.bind_eq_some_iff.mp hk
      have nonReaction : expiry.isReaction = false := by cases expiry <;> cases isExpiry <;> rfl
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hecn hred hcn
      have hno' : ∀ j, i < j → j < k → ∀ e', tr[j]? = some e' →
          (e'.ecnHoldExpiry? = none) := by
        intro j hj1 hj2 e' hj
        exact hno j hj1 hj2 e' (by rw [getElem?_snoc_lt (by omega)]; exact hj)
      have hdt := hEceTimer.2 i x m hi hact hece hecn hred c hcn hcw k t hik hk hno'
      have hre_le_k : reactionEnd tr i ≤ k := reactionEnd_le_of_nonReaction hik found nonReaction
      unfold rtoAtReaction at hdt ⊢
      rw [reactionEnd_snoc_reaction_of_lt hlti (by omega), take_snoc_of_le (by omega)]
      exact hdt
  · intro i x m pc hi hact hece hest hecn hcn hred j s n hij hj hss hdata
    obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (nwr_ne_sent he s n)
    have hlti : i < tr.length := by omega
    rw [getElem?_snoc_lt hlti] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hest hecn hcn hred ⊢
    rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hss
    obtain ⟨k, t', c, hk1, hk2, hk, hss2, hcw2⟩ :=
      hEcnResp i x m pc hi hact hece hest hecn hcn hred j s n hij hj' hss hdata
    exact ⟨k, t', c, hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk, hss2, hcw2⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro i t c pc hi hcn hltcw hndef hect j x m hij hj hnsyn hnew hnpb
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (nwr_ne_sent he x m)
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hcn hndef hect
      rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hnew hnpb
      obtain ⟨k, t', hk1, hk2, hk⟩ := hCwndRed.1 i t c pc hi hcn hltcw hndef hect j x m hij hj' hnsyn hnew hnpb
      exact ⟨k, t', hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk⟩
    · intro i t hi hest hect heo hprobe j x m hij hj hnsyn hnew hnpb
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (nwr_ne_sent he x m)
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hest hect heo hprobe
      rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hnew hnpb
      obtain ⟨k, t', hk1, hk2, hk⟩ := hCwndRed.2.1 i t hi hest hect heo hprobe j x m hij hj' hnsyn hnew hnpb
      exact ⟨k, t', hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk⟩
    · intro i x m pc hi hact hece hest hecn hect hcn hcw hred j s n hij hj hnsyn hnew hnpb
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (nwr_ne_sent he s n)
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hest hecn hect hcn hred
      rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hnew hnpb
      obtain ⟨k, t', hk1, hk2, hk⟩ :=
        hCwndRed.2.2.1 i x m pc hi hact hece hest hecn hect hcn hcw hred j s n hij hj' hnsyn hnew hnpb
      exact ⟨k, t', hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk⟩
    · intro i t hi
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (nwr_ne_wire he _)
      obtain ⟨j, hji, hmid, hwhy⟩ := hCwndRed.2.2.2 i t hi'
      refine ⟨j, hji, ?_, ?_⟩
      · intro k hk1 hk2 t' hk
        rw [getElem?_snoc_lt (by omega)] at hk
        exact hmid k hk1 hk2 t' hk
      · rcases hwhy with ⟨t', c, pc, hj, hcn, hcw, hndef⟩ | ⟨t', hj⟩ | ⟨t', y, hj⟩ | ⟨x, m, hj, hact, hece, hecn, hred⟩
        · exact Or.inl ⟨t', c, pc, by rw [getElem?_snoc_lt (by omega)]; exact hj,
            by rw [take_snoc_of_le (by omega)]; exact hcn, hcw,
            by rw [take_snoc_of_le (by omega)]; exact hndef⟩
        · exact Or.inr (Or.inl ⟨t', by rw [getElem?_snoc_lt (by omega)]; exact hj⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨t', y, by rw [getElem?_snoc_lt (by omega)]; exact hj⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨x, m, by rw [getElem?_snoc_lt (by omega)]; exact hj, hact, hece,
            by rw [take_snoc_of_le (by omega)]; exact hecn,
            by rw [take_snoc_of_le (by omega)]; exact hred⟩))
  · intro i hi_lt
    have hlti : i < tr.length := by simp at hi_lt; omega
    refine ⟨?_, ?_⟩
    · intro x m hi hact
      rw [getElem?_snoc_lt hlti] at hi
      by_cases hi1 : i + 1 < tr.length
      · obtain ⟨k, t, hresp, hk⟩ := (hCloseRep i hi1).1 x m hi hact
        have hltk : k < tr.length := by
          by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk; cases hk
        exact ⟨k, t, by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hresp,
          by rw [getElem?_snoc_lt hltk, take_snoc_of_le (Nat.le_of_lt hlti)]; exact hk⟩
      · obtain ⟨t, he_eq⟩ := (hclose_tail i (by omega)).1 x m hi hact
        refine ⟨i + 1, t, inResponse_next _ i, ?_⟩
        have : i + 1 = tr.length := by omega
        rw [this, he_eq, take_snoc_of_le (Nat.le_of_lt hlti)]; simp
    · intro t c hi hc
      rw [getElem?_snoc_lt hlti] at hi
      by_cases hi1 : i + 1 < tr.length
      · obtain ⟨k, t', hresp, hk⟩ := (hCloseRep i hi1).2 t c hi hc
        have hltk : k < tr.length := by
          by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk; cases hk
        exact ⟨k, t', by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hresp,
          by rw [getElem?_snoc_lt hltk]; exact hk⟩
      · obtain ⟨t', he_eq⟩ := (hclose_tail i (by omega)).2 t c hi hc
        refine ⟨i + 1, t', inResponse_next _ i, ?_⟩
        have : i + 1 = tr.length := by omega
        rw [this, he_eq]; simp
  · intro i x m hi hre hact
    dsimp only
    intro hest hfin uOff hu hu_lt hup
    obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (nwr_ne_received he x m)
    obtain ⟨hre_eq, hre_lt⟩ := reactionEnd_snoc_reaction_lt hlti hreact hre
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hest hfin hu hu_lt hup ⊢
    obtain ⟨k, t, n, hik, hkre, hk, hn⟩ := hUrgRep i x m hi' hre_lt hact hest hfin uOff hu hu_lt hup
    exact ⟨k, t, n, hik, by rw [hre_eq]; exact hkre, by rw [getElem?_snoc_lt (by omega)]; exact hk, hn⟩
  · unfold SendUrgentOk; rw [forall_snoc]; refine ⟨hSendUrg, ?_⟩
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
  · intro i x m hi
    dsimp only
    intro hba hwu hall j t n hji hj hack hnsyn hnrst hmid
    obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (nwr_ne_sent he x m)
    rw [getElem?_snoc_lt (by omega)] at hj
    rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hba hwu hall ⊢
    rw [take_snoc_of_le (by omega)]
    have hmid' : ∀ k, j < k → k < i → ∀ y o, tr[k]? = some (.sent y o) →
        !(y.seg.header.flags.ack && !y.seg.header.flags.syn && !y.seg.header.flags.rst) := by
      intro k hk1 hk2 y o hk
      exact hmid k hk1 hk2 y o (by rw [getElem?_snoc_lt (by omega)]; exact hk)
    exact hWndUpd i x m hi' hba hwu hall j t n hji hj hack hnsyn hnrst hmid'
  · unfold UserCallsStateOk; rw [forall_snoc]; refine ⟨hUserState, ?_⟩
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
  · refine ⟨?_, ?_⟩
    · intro i t c hi
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (nwr_ne_user he t c)
      obtain ⟨ha, hb, hc⟩ := hOpen.1 i t c hi'
      refine ⟨?_, ?_, hc⟩
      · intro l hl
        obtain ⟨hnl, hs, hr⟩ := ha l hl
        refine ⟨hnl, ?_, ?_⟩
        · intro x m hmem
          rcases List.mem_append.mp hmem with hmem | hmem
          · exact hs x m hmem
          · simp only [List.mem_singleton] at hmem
            exact absurd hmem.symm (nwr_ne_sent he x m)
        · intro x m hmem
          rcases List.mem_append.mp hmem with hmem | hmem
          · exact hr x m hmem
          · simp only [List.mem_singleton] at hmem
            exact absurd hmem.symm (nwr_ne_received he x m)
      · intro b r hc0 hb0 hrem j x m hij hj hsyn hnosyn
        obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (nwr_ne_sent he x m)
        have hnosyn' : ∀ k, i < k → k < j → ∀ y n, tr[k]? = some (.sent y n) →
            y.seg.header.flags.syn = false := by
          intro k hk1 hk2 y n hk
          exact hnosyn k hk1 hk2 y n (by rw [getElem?_snoc_lt (by omega)]; exact hk)
        obtain ⟨k, s, addr, hk1, hk2, hk, haddr⟩ := hb b r hc0 hb0 hrem j x m hij hj' hsyn hnosyn'
        exact ⟨k, s, addr, hk1, hk2, by rw [getElem?_snoc_lt (by omega)]; exact hk,
          fun n hn => haddr n (by rw [getElem?_snoc_lt hltj] at hn; exact hn)⟩
    · intro i t c err hi l b r hc0 hinv j x m hij hj hsyn
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (nwr_ne_sent he x m)
      have hlti : i < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      obtain ⟨k, t', l', b', r', hkj, hk⟩ := hOpen.2 i t c err hi l b r hc0 hinv j x m hij hj' hsyn
      exact ⟨k, t', l', b', r', hkj, by rw [getElem?_snoc_lt (by omega)]; exact hk⟩
  · unfold PushOk; intro hpf; rw [forall_snoc]; refine ⟨hPush hpf, ?_⟩
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
  · obtain ⟨hIcmp, hPmtu⟩ := hIcmp
    refine ⟨?_, hPmtu.append_neutral [e]
      (fun i ts ic => by cases i <;> simp [nwr_ne_icmp he])
      (fun i ts limit => by cases i <;> simp [nwr_ne_wire he])⟩
    refine ⟨?_, ?_⟩
    · intro i t c hi
      by_cases hlti : i < tr.length
      · rw [getElem?_snoc_lt hlti] at hi
        exact hIcmp.1 i t c hi
      · by_cases heqi : i = tr.length
        · subst heqi; simp at hi
          exact hicmp_rep t false 4 c hi ⟨rfl, rfl⟩
        · have : (tr ++ [e]).length ≤ i := by simp; omega
          rw [List.getElem?_eq_none this] at hi; cases hi
    · intro i t ic hi _
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (nwr_ne_icmp he t ic)
      refine ⟨?_, ?_⟩
      · intro hsoft hfl hrep
        rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hfl hrep
        by_cases hi1 : i + 1 < tr.length
        · obtain ⟨t', ht'⟩ := (hIcmp.2 i t ic hi' hi1).1 hsoft hfl hrep
          exact ⟨t', by rw [getElem?_snoc_lt hi1]; exact ht'⟩
        · obtain ⟨t', he_eq⟩ := hicmp_tail i t ic (by omega) hi' hsoft hfl hrep
          refine ⟨t', ?_⟩
          have : i + 1 = tr.length := by omega
          rw [this, he_eq]; simp
      · intro hsoft k hik hmid
        by_cases hltk : k < tr.length
        · have hi1 : i + 1 < tr.length := by omega
          have hmid' : ∀ j, i < j → j < k → ∃ t' r, tr[j]? = some (.report t' r) := by
            intro j hj1 hj2
            obtain ⟨t', r, hj⟩ := hmid j hj1 hj2
            rw [getElem?_snoc_lt (by omega)] at hj
            exact ⟨t', r, hj⟩
          obtain ⟨hs1, hs2⟩ := (hIcmp.2 i t ic hi' hi1).2 hsoft k hik hmid'
          refine ⟨?_, ?_⟩
          · intro x m hk hrst
            rw [getElem?_snoc_lt hltk] at hk
            rw [take_snoc_of_le (Nat.le_of_lt hltk)]
            exact hs1 x m hk hrst
          · intro t' hk
            rw [getElem?_snoc_lt hltk] at hk
            exact hs2 t' hk
        · by_cases heqk : k = tr.length
          · subst heqk
            refine ⟨fun x m hk _ => (by simp at hk; exact absurd hk (nwr_ne_sent he x m)),
              fun t' hk => (by simp at hk; exact absurd hk (nwr_ne_wire he _))⟩
          · have hge : (tr ++ [e]).length ≤ k := by simp; omega
            refine ⟨fun x m hk _ => (by rw [List.getElem?_eq_none hge] at hk; cases hk),
              fun t' hk => (by rw [List.getElem?_eq_none hge] at hk; cases hk)⟩
  · unfold IpFieldsOk; rw [forall_snoc]; refine ⟨hIpFields, ?_⟩
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i t y hi hre hep
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (nwr_ne_loss he t y)
      obtain ⟨hre_eq, hre_lt⟩ := reactionEnd_snoc_reaction_lt hlti hreact hre
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hep ⊢
      obtain ⟨k, t', c, hik, hkre, hk, hc⟩ := hLossRec.1 i t y hi' hre_lt hep
      exact ⟨k, t', c, hik, by rw [hre_eq]; exact hkre, by rw [getElem?_snoc_lt (by omega)]; exact hk, hc⟩
    · exact recoveryRoundOk_snoc_nonSend hLossRec.2.1 (nwr_ne_sent he)
    · intro i x m hi hrep hre
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (nwr_ne_received he x m)
      obtain ⟨hre_eq, hre_lt⟩ := reactionEnd_snoc_reaction_lt hlti hreact hre
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hrep
      obtain ⟨k, t, c, hik, hkre, hk, hc⟩ := hLossRec.2.2.1 i x m hi' hrep hre_lt
      exact ⟨k, t, c, hik, by rw [hre_eq]; exact hkre, by rw [getElem?_snoc_lt (by omega)]; exact hk, hc⟩
    · intro i x m hi hrep k t c hrek hk hcub hmid pc hpc
      by_cases hltk : k < tr.length
      · rw [getElem?_snoc_lt hltk] at hk
        have hlti : i < tr.length := by have := reactionEnd_gt (tr ++ [e]) i; omega
        rw [getElem?_snoc_lt hlti] at hi
        rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hrep
        have hre_lt : reactionEnd (tr ++ [e]) i < (tr ++ [e]).length := by simp; omega
        obtain ⟨hre_eq, _⟩ := reactionEnd_snoc_reaction_lt hlti hreact hre_lt
        rw [hre_eq] at hrek
        rw [take_snoc_of_le (Nat.le_of_lt hltk)] at hcub hpc
        have hmid' : ∀ j, i < j → j < k → ∀ e', tr[j]? = some e' →
            (match e' with
             | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
             | .congestion _ c' =>
                 reactionEnd tr i ≤ j →
                 ∀ pc', congestionNow (tr.take j) = some pc' → pc'.cwnd ≤ c'.cwnd
             | _ => True) := by
          intro j hj1 hj2 e' hj
          have hm := hmid j hj1 hj2 e' (by rw [getElem?_snoc_lt (by omega)]; exact hj)
          cases e' with
          | congestion t' c' =>
            intro hle pc' hpc'
            exact hm (by rw [hre_eq]; exact hle) pc' (by rw [take_snoc_of_le (by omega)]; exact hpc')
          | _ => exact hm
        exact hLossRec.2.2.2.1 i x m hi hrep k t c hrek hk hcub hmid' pc hpc
      · by_cases heqk : k = tr.length
        · subst heqk; simp at hk
          have hlti : i < tr.length := by have := reactionEnd_gt (tr ++ [e]) i; omega
          rw [getElem?_snoc_lt hlti] at hi
          rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hrep
          rw [take_snoc_of_le (Nat.le_refl _), List.take_length] at hcub hpc
          have hre_lt : reactionEnd (tr ++ [e]) i < (tr ++ [e]).length := by simp; omega
          obtain ⟨_, hre_lt_tr⟩ := reactionEnd_snoc_reaction_lt hlti hreact hre_lt
          have hmid' : ∀ j, i < j → j < tr.length → ∀ e', tr[j]? = some e' →
              (match e' with | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False | _ => True) := by
            intro j hj1 hj2 e' hj
            have hm := hmid j hj1 hj2 e' (by rw [getElem?_snoc_lt hj2]; exact hj)
            cases e' <;> first | exact hm | trivial
          exact hcong_lrec4 t c hk i x m hlti hi hrep hre_lt_tr hcub hmid' pc hpc
        · have : (tr ++ [e]).length ≤ k := by simp; omega
          rw [List.getElem?_eq_none this] at hk; cases hk
    · intro i j s n x m hi hrep i' hii' hi'j hi' hss x' m' hj hocc
      dsimp only
      intro hmid
      obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (nwr_ne_received he x' m')
      have hlti : i < tr.length := by omega
      have hlti' : i' < tr.length := by omega
      rw [getElem?_snoc_lt hlti] at hi
      rw [getElem?_snoc_lt hlti'] at hi'
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hrep
      rw [take_snoc_of_le (Nat.le_of_lt hlti')] at hss
      rw [TcpLayerAckStay.ackStay_append hltj] at hocc
      rcases reactionEnd_snoc_reaction_eq_or_end hltj hreact with ⟨hre_lt, hre_eq⟩ | ⟨hre_end, hre_succ⟩
      · have hre_pos : 0 < reactionEnd tr j := Nat.lt_of_le_of_lt (Nat.zero_le _) (reactionEnd_gt tr j)
        have hhi_lt : reactionEnd tr j - 1 < tr.length := by omega
        rw [hre_eq] at hmid ⊢
        have hmid' : ∀ k, i < k → k ≤ reactionEnd tr j - 1 → ∀ e', tr[k]? = some e' →
            (match e' with
             | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
             | .congestion _ c' =>
                 reactionEnd tr i ≤ k →
                 ∀ pc', congestionNow (tr.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
             | _ => True) := by
          intro k hk1 hk2 e' hk
          have hm := hmid k hk1 hk2 e' (by rw [getElem?_snoc_lt (by omega)]; exact hk)
          cases e' with
          | congestion t' c' =>
            intro hle pc' hpc'
            have hre_i_eq : reactionEnd (tr ++ [e]) i = reactionEnd tr i :=
              reactionEnd_snoc_reaction_of_lt hlti (by omega)
            exact hm (by rw [hre_i_eq]; exact hle) pc' (by rw [take_snoc_of_le (by omega)]; exact hpc')
          | _ => exact hm
        rw [maxSmssInRange_snoc_of_lt tr e i' (reactionEnd tr j - 1) hhi_lt,
          List.length_append, List.length_singleton]
        have hflt : (List.range (tr.length + 1)).filter (fun k => decide (i' < k ∧ k ≤ reactionEnd tr j - 1)) =
            (List.range tr.length).filter (fun k => decide (i' < k ∧ k ≤ reactionEnd tr j - 1)) :=
          range_filter_snoc_lt tr.length _ (reactionEnd tr j - 1) hhi_lt (fun k hk => (of_decide_eq_true hk).2)
        rw [hflt]
        refine Nat.le_trans (Nat.le_of_eq ?_)
          (hLossRec.2.2.2.2.1 i j s n x m hi hrep i' hii' hi'j hi' hss x' m' hj' hocc hmid')
        congr 1
        apply List.map_congr_left
        intro k hk
        rw [List.mem_filter] at hk
        have hkle : k ≤ reactionEnd tr j - 1 := (of_decide_eq_true hk.2).2
        rw [getElem?_snoc_lt (by omega), take_snoc_of_le (by omega)]
      · rw [hre_succ] at hmid ⊢
        have hsub : tr.length + 1 - 1 = tr.length := by omega
        rw [hsub] at hmid ⊢
        have hmid_full : ∀ k, i < k → k < tr.length → ∀ e', tr[k]? = some e' →
            (match e' with
             | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
             | .congestion _ c' =>
                 reactionEnd tr i ≤ k →
                 ∀ pc', congestionNow (tr.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
             | _ => True) := by
          intro k hk1 hk2 e' hk
          have hm := hmid k hk1 (Nat.le_of_lt hk2) e' (by rw [getElem?_snoc_lt hk2]; exact hk)
          cases e' with
          | congestion t' c' =>
            intro hle pc' hpc'
            have hre_i_eq : reactionEnd (tr ++ [e]) i = reactionEnd tr i :=
              reactionEnd_snoc_reaction_of_lt hlti (by omega)
            exact hm (by rw [hre_i_eq]; exact hle) pc' (by rw [take_snoc_of_le (Nat.le_of_lt hk2)]; exact hpc')
          | _ => exact hm
        rw [List.length_append, List.length_singleton]
        rcases he with ⟨t, r, rfl⟩ | ⟨t, c, rfl⟩ | ⟨t, rep, rfl⟩
        · have hbase := hLossRec.2.2.2.2.1 i j s n x m hi hrep i' hii' hi'j hi' hss x' m' hj' hocc
            (fun k hk1 hk2 e' hk => by rw [hre_end] at hk2; exact hmid_full k hk1 (by omega) e' hk)
          rw [hre_end] at hbase
          have hmax_eq : maxSmssInRange (tr ++ [Entry.rtt t r]) i' tr.length = maxSmssInRange tr i' (tr.length - 1) := by
            unfold maxSmssInRange
            rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append, List.filterMap_append]
            simp only [List.filter_cons, List.filter_nil, hlti', Nat.le_refl, and_self, decide_true,
              ↓reduceIte, List.filterMap_cons, List.filterMap_nil,
              List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, List.append_nil]
            congr 1
            have hflt_eq : (List.range tr.length).filter (fun k => decide (i' < k ∧ k ≤ tr.length)) =
                (List.range tr.length).filter (fun k => decide (i' < k ∧ k ≤ tr.length - 1)) := by
              apply List.filter_congr; intro k hk; rw [List.mem_range] at hk
              have h1 : k ≤ tr.length := Nat.le_of_lt hk
              have h2 : k ≤ tr.length - 1 := by omega
              simp [h1, h2]
            rw [hflt_eq]
            apply List.filterMap_congr; intro k hk; rw [List.mem_filter, List.mem_range] at hk
            rw [getElem?_snoc_lt hk.1]
          rw [hmax_eq]
          refine Nat.le_trans (Nat.le_of_eq ?_) hbase
          rw [List.range_succ, List.filter_append, List.map_append, List.sum_append]
          simp only [List.filter_cons, List.filter_nil, hlti', Nat.le_refl, and_self, decide_true,
            ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, Nat.add_zero]
          have hflt_eq : (List.range tr.length).filter (fun k => decide (i' < k ∧ k ≤ tr.length)) =
              (List.range tr.length).filter (fun k => decide (i' < k ∧ k ≤ tr.length - 1)) := by
            apply List.filter_congr; intro k hk; rw [List.mem_range] at hk
            have h1 : k ≤ tr.length := Nat.le_of_lt hk
            have h2 : k ≤ tr.length - 1 := by omega
            simp [h1, h2]
          rw [hflt_eq]; congr 1
          apply List.map_congr_left; intro k hk; rw [List.mem_filter, List.mem_range] at hk
          rw [getElem?_snoc_lt hk.1, take_snoc_of_le (Nat.le_of_lt hk.1)]
        · exact hcong_lrec5 t c rfl i j s n x m hlti hi hrep i' hii' hi'j hltj hi' hss x' m' hj' hre_end hocc hmid_full
        · have hbase := hLossRec.2.2.2.2.1 i j s n x m hi hrep i' hii' hi'j hi' hss x' m' hj' hocc
            (fun k hk1 hk2 e' hk => by rw [hre_end] at hk2; exact hmid_full k hk1 (by omega) e' hk)
          rw [hre_end] at hbase
          have hmax_eq : maxSmssInRange (tr ++ [Entry.report t rep]) i' tr.length = maxSmssInRange tr i' (tr.length - 1) := by
            unfold maxSmssInRange
            rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append, List.filterMap_append]
            simp only [List.filter_cons, List.filter_nil, hlti', Nat.le_refl, and_self, decide_true,
              ↓reduceIte, List.filterMap_cons, List.filterMap_nil,
              List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, List.append_nil]
            congr 1
            have hflt_eq : (List.range tr.length).filter (fun k => decide (i' < k ∧ k ≤ tr.length)) =
                (List.range tr.length).filter (fun k => decide (i' < k ∧ k ≤ tr.length - 1)) := by
              apply List.filter_congr; intro k hk; rw [List.mem_range] at hk
              have h1 : k ≤ tr.length := Nat.le_of_lt hk
              have h2 : k ≤ tr.length - 1 := by omega
              simp [h1, h2]
            rw [hflt_eq]
            apply List.filterMap_congr; intro k hk; rw [List.mem_filter, List.mem_range] at hk
            rw [getElem?_snoc_lt hk.1]
          rw [hmax_eq]
          refine Nat.le_trans (Nat.le_of_eq ?_) hbase
          rw [List.range_succ, List.filter_append, List.map_append, List.sum_append]
          simp only [List.filter_cons, List.filter_nil, hlti', Nat.le_refl, and_self, decide_true,
            ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, Nat.add_zero]
          have hflt_eq : (List.range tr.length).filter (fun k => decide (i' < k ∧ k ≤ tr.length)) =
              (List.range tr.length).filter (fun k => decide (i' < k ∧ k ≤ tr.length - 1)) := by
            apply List.filter_congr; intro k hk; rw [List.mem_range] at hk
            have h1 : k ≤ tr.length := Nat.le_of_lt hk
            have h2 : k ≤ tr.length - 1 := by omega
            simp [h1, h2]
          rw [hflt_eq]; congr 1
          apply List.map_congr_left; intro k hk; rw [List.mem_filter, List.mem_range] at hk
          rw [getElem?_snoc_lt hk.1, take_snoc_of_le (Nat.le_of_lt hk.1)]
    · intro i t y hi hre
      dsimp only
      intro hcond
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (nwr_ne_loss he t y)
      obtain ⟨hre_eq, hre_lt⟩ := reactionEnd_snoc_reaction_lt hlti hreact hre
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hcond ⊢
      obtain ⟨k, t', c, pc, hik, hkre, hk, hpc, hcw, hss, hcw2, hss2⟩ := hLossRec.2.2.2.2.2.1 i t y hi' hre_lt hcond
      exact ⟨k, t', c, pc, hik, by rw [hre_eq]; exact hkre, by rw [getElem?_snoc_lt (by omega)]; exact hk,
        hpc, hcw, hss, hcw2, hss2⟩
    · intro i s n ep r hi hss hep hmin hlen7
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (nwr_ne_sent he s n)
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hss hep hmin
      refine Nat.le_trans (Nat.le_of_eq (minRttWindowCount_snoc_noStreamSend hlti ?_))
        (hLossRec.2.2.2.2.2.2 i s n ep r hi' hss hep hmin hlen7)
      intro s0 n0 h0
      exact absurd h0 (nwr_ne_sent he s0 n0)
  · intro i j x m hij hj
    obtain ⟨hltj, hj'⟩ := lt_length_of_getElem?_snoc_ne hj (nwr_ne_sent he x m)
    have hlti : i < tr.length := by omega
    obtain ⟨hs, hr⟩ := hLocalAddr i j x m hij hj'
    exact ⟨fun y n hi => hs y n (by rw [getElem?_snoc_lt hlti] at hi; exact hi),
      fun y n hi => hr y n (by rw [getElem?_snoc_lt hlti] at hi; exact hi)⟩
  · intro x m hmem
    rcases List.mem_append.mp hmem with hmem | hmem
    · exact hRetRoute x m hmem
    · simp only [List.mem_singleton] at hmem
      exact absurd hmem.symm (nwr_ne_received he x m)
  · unfold SendDataOk; rw [forall_snoc]; refine ⟨hSendData, ?_⟩
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
  · unfold SendAfterCloseOk; rw [forall_snoc]; refine ⟨hSendAfterClose, ?_⟩
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
  · unfold FinAfterCloseOk; rw [forall_snoc]; refine ⟨hFinAfterClose, ?_⟩
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
  · unfold AbortCallOk; rw [forall_snoc]; refine ⟨hAbortCall, fun _ => ?_⟩
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
  · unfold ReceiveDataOk; rw [forall_snoc]; refine ⟨hRecvData, ?_⟩
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
  · intro i t hi
    obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (nwr_ne_wire he _)
    rw [hproj, take_snoc_of_le (Nat.le_of_lt hlti)]
    rcases hAbortClose i t hi' with
      ⟨j, hji, t', hj⟩ | ⟨j, hji, t', bs, err, hj, hrx, htx, hrxs⟩ |
      ⟨j, hji, t', ic, hj, hh, hfl⟩ | ⟨j, hji, t', hj, hlen⟩ | ⟨j, hji, t', hj⟩ | ⟨j, hji, xr, mr, hj, hab⟩ | ⟨cfg', hcfg', hka⟩
    · exact Or.inl ⟨j, hji, t', by rw [getElem?_snoc_lt (by omega)]; exact hj⟩
    · exact Or.inr (Or.inl ⟨j, hji, t', bs, err, by rw [getElem?_snoc_lt (by omega)]; exact hj, hrx, htx, hrxs⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨j, hji, t', ic, by rw [getElem?_snoc_lt (by omega)]; exact hj, hh,
        by rw [take_snoc_of_le (by omega)]; exact hfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hji, t', by rw [getElem?_snoc_lt (by omega)]; exact hj,
        by rw [take_snoc_of_le (by omega)]; exact hlen⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hji, t', by rw [getElem?_snoc_lt (by omega)]; exact hj⟩))))
    · have hjl := TcpProtoSpec.lt_of_inResponse hji
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j,
        by rw [TcpProtoSpec.inResponse_append _ _ j i (by omega)]; exact hji, xr, mr, by rw [getElem?_snoc_lt (by omega)]; exact hj,
        by rw [take_snoc_of_le (by omega)]; exact hab⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨cfg', hcfg',
        keepAliveAbortCause_append_right (hlt := by omega) hka⟩)))))
  · unfold RefusedOk; rw [forall_snoc]; refine ⟨hRefused, ?_⟩
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
  · refine ⟨?_, ?_⟩
    · intro i t hi
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (nwr_ne_wire he _)
      obtain ⟨j, t', hij, hj, hlive⟩ := hCloseCall.1 i t hi'
      exact ⟨j, t', hij, by rw [getElem?_snoc_lt (by omega)]; exact hj,
        by rw [take_snoc_of_le (by omega)]; exact hlive⟩
    · intro i t hi hlive hph
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (nwr_ne_user he t .close)
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hlive hph ⊢
      obtain ⟨hi1, hi2⟩ := hcloseCall_tail i t hi' hlive hph
      obtain ⟨ha, hb⟩ := hCloseCall.2 i t hi' hlive hph
      refine ⟨fun _ => ?_, fun hq _ => ?_⟩
      · obtain ⟨k, t', hresp, hk⟩ := ha hi1
        have hltk : k < tr.length := by
          by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk; cases hk
        exact ⟨k, t', by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hresp,
          by rw [getElem?_snoc_lt hltk]; exact hk⟩
      · obtain ⟨k, t', hresp, hk⟩ := hb hq (hi2 hq)
        have hltk : k < tr.length := by
          by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk; cases hk
        exact ⟨k, t', by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hresp,
          by rw [getElem?_snoc_lt hltk]; exact hk⟩
  · unfold LossDetectedOk; rw [forall_snoc]; refine ⟨hLossDet, ?_⟩
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
  · unfold SynRequiresOpenOk; rw [forall_snoc]; refine ⟨hSynReq, ?_⟩
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
  · refine ⟨?_, ?_⟩
    · intro i t hi hexp
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (nwr_ne_timer he t)
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hexp
      have hi2 := huserTo_tail i t hi' hexp
      obtain ⟨ha, hb⟩ := hUserTimeout.1 i t hi' hexp
      refine ⟨fun _ => ?_, fun _ => ?_⟩
      · obtain ⟨k, t', hresp, hk, hnos⟩ := ha (by omega)
        have hltk : k < tr.length := by
          by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk; cases hk
        refine ⟨k, t', by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hresp,
          by rw [getElem?_snoc_lt hltk]; exact hk, fun j hj1 hj2 x m hj => ?_⟩
        rw [getElem?_snoc_lt (by omega)] at hj
        exact hnos j hj1 hj2 x m hj
      · obtain ⟨k, t', hresp, hk⟩ := hb hi2
        have hltk : k < tr.length := by
          by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk; cases hk
        exact ⟨k, t', by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hresp,
          by rw [getElem?_snoc_lt hltk]; exact hk⟩
    · intro i t hi hexp _
      obtain ⟨hlti, hi'⟩ := lt_length_of_getElem?_snoc_ne hi (nwr_ne_wire he _)
      rw [take_snoc_of_le (Nat.le_of_lt hlti)] at hexp
      by_cases hi1 : i + 1 < tr.length
      · obtain ⟨k, t', hk, hresp⟩ := hUserTimeout.2 i t hi' hexp hi1
        have hltk : k < tr.length := by
          by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk; cases hk
        refine ⟨k, t', by rw [getElem?_snoc_lt hltk]; exact hk, ?_⟩
        rcases hresp with hri | ⟨j, te, hji, hj, hr1, hr2⟩
        · exact Or.inl (by rw [inResponse_snoc_of_le tr e i k (Nat.le_of_lt hltk)]; exact hri)
        · exact Or.inr ⟨j, te, hji, by rw [getElem?_snoc_lt (by omega)]; exact hj,
            by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hr1,
            by rw [inResponse_snoc_of_le tr e j k (Nat.le_of_lt hltk)]; exact hr2⟩
      · have heq : i + 1 = tr.length := by omega
        obtain ⟨t', he_eq⟩ := huserTo_close_tail i t heq hi' hexp
        refine ⟨tr.length, t', by rw [he_eq]; simp, Or.inl ?_⟩
        rw [← heq]; exact inResponse_next _ i
  · intro i t r hi
    by_cases hlti : i < tr.length
    · rw [getElem?_snoc_lt hlti] at hi
      have hsound := hRepSound i t r hi
      cases r with
      | closedNormally =>
        obtain ⟨j, tc, c, hresp, hj, hc⟩ := hsound
        have hji := lt_of_inResponse hresp
        exact ⟨j, tc, c, by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
          by rw [getElem?_snoc_lt (by omega)]; exact hj, hc⟩
      | aborted =>
        rcases hsound with ⟨j, x, m, hresp, hj, hact⟩ | ⟨j, tc, hresp, hj⟩ | ⟨j, tc, hresp, hj⟩ |
          ⟨j, tu, hresp, hj⟩ | ⟨j, trc, hresp, hj⟩
        · have hji := lt_of_inResponse hresp
          exact Or.inl ⟨j, x, m, by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
            by rw [getElem?_snoc_lt (by omega)]; exact hj, hact⟩
        · have hji := lt_of_inResponse hresp
          exact Or.inr (Or.inl ⟨j, tc, by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
            by rw [getElem?_snoc_lt (by omega)]; exact hj⟩)
        · have hji := lt_of_inResponse hresp
          exact Or.inr (Or.inr (Or.inl ⟨j, tc, by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
            by rw [getElem?_snoc_lt (by omega)]; exact hj⟩))
        · have hji := lt_of_inResponse hresp
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, tu, by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
            by rw [getElem?_snoc_lt (by omega)]; exact hj⟩)))
        · have hji := lt_of_inResponse hresp
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, trc, by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
            by rw [getElem?_snoc_lt (by omega)]; exact hj⟩)))
      | refused =>
        obtain ⟨j, x, m, hresp, hj, hact, hph⟩ := hsound
        have hji := lt_of_inResponse hresp
        exact ⟨j, x, m, by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
          by rw [getElem?_snoc_lt (by omega)]; exact hj, hact,
          by rw [take_snoc_of_le (by omega)]; exact hph⟩
      | closing =>
        obtain ⟨j, tu, hresp, hj, hph, hq⟩ := hsound
        have hji := lt_of_inResponse hresp
        exact ⟨j, tu, by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
          by rw [getElem?_snoc_lt (by omega)]; exact hj,
          by rw [take_snoc_of_le (by omega)]; exact hph,
          by rw [take_snoc_of_le (by omega)]; exact hq⟩
      | urgent n =>
        obtain ⟨j, x, m, hji, hire, hj, hact, hest, hfin, uOff, hu, hlt, hup, hn⟩ := hsound
        have hmono := reactionEnd_mono_reaction (e := e) (by omega : j < tr.length) hreact
        exact ⟨j, x, m, hji, Nat.lt_of_lt_of_le hire hmono,
          by rw [getElem?_snoc_lt (by omega)]; exact hj, hact,
          by rw [take_snoc_of_le (by omega)]; exact hest,
          by rw [take_snoc_of_le (by omega)]; exact hfin,
          uOff, by rw [take_snoc_of_le (by omega)]; exact hu,
          by rw [take_snoc_of_le (by omega)]; exact hlt,
          by rw [take_snoc_of_le (by omega)]; exact hup,
          by rw [take_snoc_of_le (by omega)]; exact hn⟩
      | icmp ipv6 typ code =>
        obtain ⟨j, ti, ic, hresp, hj, h1, h2, h3, h4, h5⟩ := hsound
        have hji := lt_of_inResponse hresp
        exact ⟨j, ti, ic, by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
          by rw [getElem?_snoc_lt (by omega)]; exact hj, h1, h2, h3, h4,
          by rw [take_snoc_of_le (by omega)]; exact h5⟩
      | excessiveRetransmission =>
        rw [take_snoc_of_le (Nat.le_of_lt hlti)]
        exact hsound
      | userTimeout =>
        rcases hsound with ⟨j, te, hresp, hj, hexp⟩ | ⟨j, tc, hresp, hj, hexp⟩
        · have hji := lt_of_inResponse hresp
          exact Or.inl ⟨j, te, by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
            by rw [getElem?_snoc_lt (by omega)]; exact hj,
            by rw [take_snoc_of_le (by omega)]; exact hexp⟩
        · have hji := lt_of_inResponse hresp
          exact Or.inr ⟨j, tc, by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
            by rw [getElem?_snoc_lt (by omega)]; exact hj,
            by rw [take_snoc_of_le (by omega)]; exact hexp⟩
      | abandoned n =>
        rcases hsound with ⟨j, x, m, hresp, hj, hact, hposq, hleq⟩ |
            ⟨j, tc, c, hresp, hj, hc, hposq, hleq⟩
        · have hji := lt_of_inResponse hresp
          exact Or.inl ⟨j, x, m, by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
            by rw [getElem?_snoc_lt (by omega)]; exact hj, hact,
            by rw [take_snoc_of_le (by omega)]; exact hposq,
            by rw [take_snoc_of_le (by omega)]; exact hleq⟩
        · have hji := lt_of_inResponse hresp
          exact Or.inr ⟨j, tc, c, by rw [inResponse_snoc_of_le tr e j i (Nat.le_of_lt hlti)]; exact hresp,
            by rw [getElem?_snoc_lt (by omega)]; exact hj, hc,
            by rw [take_snoc_of_le (by omega)]; exact hposq,
            by rw [take_snoc_of_le (by omega)]; exact hleq⟩
    · by_cases heqi : i = tr.length
      · subst heqi; simp at hi
        have hs := hrep_sound t r hi
        cases r with
        | closedNormally =>
          obtain ⟨j, tc, c, hresp, hj, hc⟩ := hs
          have hji := lt_of_inResponse hresp
          exact ⟨j, tc, c, hresp, by rw [getElem?_snoc_lt hji]; exact hj, hc⟩
        | aborted =>
          rcases hs with ⟨j, x, m, hresp, hj, hact⟩ | ⟨j, tc, hresp, hj⟩ | ⟨j, tc, hresp, hj⟩ |
            ⟨j, tu, hresp, hj⟩ | ⟨j, trc, hresp, hj⟩
          · have hji := lt_of_inResponse hresp
            exact Or.inl ⟨j, x, m, hresp, by rw [getElem?_snoc_lt hji]; exact hj, hact⟩
          · have hji := lt_of_inResponse hresp
            exact Or.inr (Or.inl ⟨j, tc, hresp, by rw [getElem?_snoc_lt hji]; exact hj⟩)
          · have hji := lt_of_inResponse hresp
            exact Or.inr (Or.inr (Or.inl ⟨j, tc, hresp, by rw [getElem?_snoc_lt hji]; exact hj⟩))
          · have hji := lt_of_inResponse hresp
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, tu, hresp, by rw [getElem?_snoc_lt hji]; exact hj⟩)))
          · have hji := lt_of_inResponse hresp
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, trc, hresp, by rw [getElem?_snoc_lt hji]; exact hj⟩)))
        | refused =>
          obtain ⟨j, x, m, hresp, hj, hact, hph⟩ := hs
          have hji := lt_of_inResponse hresp
          exact ⟨j, x, m, hresp,
            by rw [getElem?_snoc_lt hji]; exact hj, hact,
            by rw [take_snoc_of_le (Nat.le_of_lt hji)]; exact hph⟩
        | closing =>
          obtain ⟨j, tu, hresp, hj, hph, hq⟩ := hs
          have hji := lt_of_inResponse hresp
          exact ⟨j, tu, hresp, by rw [getElem?_snoc_lt hji]; exact hj,
            by rw [take_snoc_of_le (Nat.le_of_lt hji)]; exact hph,
            by rw [take_snoc_of_le (Nat.le_of_lt hji)]; exact hq⟩
        | urgent n =>
          obtain ⟨j, x, m, hji, hire, hj, hact, hest, hfin, uOff, hu, hlt, hup, hn⟩ := hs
          exact ⟨j, x, m, hji, hire, by rw [getElem?_snoc_lt hji]; exact hj, hact,
            by rw [take_snoc_of_le (Nat.le_of_lt hji)]; exact hest,
            by rw [take_snoc_of_le (Nat.le_of_lt hji)]; exact hfin,
            uOff, by rw [take_snoc_of_le (Nat.le_of_lt hji)]; exact hu,
            by rw [take_snoc_of_le (Nat.le_of_lt hji)]; exact hlt,
            by rw [take_snoc_of_le (Nat.le_of_lt hji)]; exact hup,
            by rw [take_snoc_of_le (Nat.le_of_lt hji)]; exact hn⟩
        | icmp ipv6 typ code =>
          obtain ⟨j, ti, ic, hresp, hj, h1, h2, h3, h4, h5⟩ := hs
          have hji := lt_of_inResponse hresp
          exact ⟨j, ti, ic, hresp, by rw [getElem?_snoc_lt hji]; exact hj, h1, h2, h3, h4,
            by rw [take_snoc_of_le (Nat.le_of_lt hji)]; exact h5⟩
        | excessiveRetransmission =>
          rw [take_snoc_of_le (Nat.le_refl _), List.take_length]; exact hs
        | userTimeout =>
          rcases hs with ⟨j, te, hresp, hj, hexp⟩ | ⟨j, tc, hresp, hj, hexp⟩
          · have hji := lt_of_inResponse hresp
            exact Or.inl ⟨j, te, hresp, by rw [getElem?_snoc_lt hji]; exact hj,
              by rw [take_snoc_of_le (Nat.le_of_lt hji)]; exact hexp⟩
          · have hji := lt_of_inResponse hresp
            exact Or.inr ⟨j, tc, hresp, by rw [getElem?_snoc_lt hji]; exact hj,
              by rw [take_snoc_of_le (Nat.le_of_lt hji)]; exact hexp⟩
        | abandoned n =>
          rcases hs with ⟨j, x, m, hresp, hj, hact, hposq, hleq⟩ |
              ⟨j, tc, c, hresp, hj, hc, hposq, hleq⟩
          · have hji := lt_of_inResponse hresp
            exact Or.inl ⟨j, x, m, hresp,
              by rw [getElem?_snoc_lt hji]; exact hj, hact,
              by rw [take_snoc_of_le (Nat.le_of_lt hji)]; exact hposq,
              by rw [take_snoc_of_le (Nat.le_of_lt hji)]; exact hleq⟩
          · have hji := lt_of_inResponse hresp
            exact Or.inr ⟨j, tc, c, hresp,
              by rw [getElem?_snoc_lt hji]; exact hj, hc,
              by rw [take_snoc_of_le (Nat.le_of_lt hji)]; exact hposq,
              by rw [take_snoc_of_le (Nat.le_of_lt hji)]; exact hleq⟩
      · have : (tr ++ [e]).length ≤ i := by simp; omega
        rw [List.getElem?_eq_none this] at hi; cases hi
  · exact timestampOfferOkWith_snoc (fun x m h => (nwr_ne_sent he x m h).elim)
      (fun x m h => (nwr_ne_received he x m h).elim) hTsOffer
  · exact hChallenge.snoc_nonReceive (nwr_ne_received he)
  · exact ⟨hIsn.1.snoc_nonSend (nwr_ne_sent he),
      hIsn.2.snoc (fun t => nwr_ne_wire he (.closed t .orphanExpired))⟩

end ZeroCongTrace

def CongWitnessClauses {Message : Type} (lcfg : LocalConfig) (net : Network)
    (a : Agreed) (tr3 : List (Entry Message)) (t : Nat) (cv : CongestionVars) : Prop :=
  CongestionRecordOk lcfg net a tr3 cv ∧
  (∀ i j s n x0 m0, i < j → j < tr3.length → tr3[i]? = some (.sent s n) → tr3[j]? = some (.received x0 m0) →
    reactionEnd tr3 j = tr3.length →
    streamSend a (proj (tr3.take i)) s.seg = true →
    (∃ y, occupies s.seg y = true ∧ (∀ k, i < k → k ≤ j → outstanding (sndState a (proj (tr3.take k))) y = true) ∧
      lt32 y (sndState a (proj (tr3.take (j + 1)))).una = true) →
    (((List.range (tr3.length + 1)).filter (fun k => decide (i < k ∧ k ≤ tr3.length))).map fun k =>
      match (tr3 ++ [Entry.congestion t cv])[k]?, congestionNow ((tr3 ++ [Entry.congestion t cv]).take k) with
      | some (Entry.congestion _ c0), some pc =>
        if cubicOn ((tr3 ++ [Entry.congestion t cv]).take k) = false ∧ pc.ssthresh < pc.cwnd ∧
           caGrowth a ((tr3 ++ [Entry.congestion t cv]).take k) = true then c0.cwnd - pc.cwnd else 0
      | _, _ => 0).sum ≤ maxSmssInRange (tr3 ++ [Entry.congestion t cv]) i tr3.length) ∧
  (∀ i x0 m0, i < tr3.length → tr3[i]? = some (.received x0 m0) → repairs a (tr3.take i) x0 = true →
    reactionEnd tr3 i < tr3.length →
    cubicOn tr3 = false →
    (∀ j, i < j → j < tr3.length → ∀ e', tr3[j]? = some e' →
      (match e' with | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False | _ => True)) →
    ∀ pc, congestionNow tr3 = some pc → cv.cwnd ≤ pc.cwnd + cv.smss) ∧
  (∀ i j s n x0 m0, i < tr3.length → tr3[i]? = some (.received x0 m0) → repairs a (tr3.take i) x0 = true →
    ∀ i', i < i' → i' < j → j < tr3.length → tr3[i']? = some (.sent s n) →
    streamSend a (proj (tr3.take i')) s.seg = true →
    ∀ x' m', tr3[j]? = some (.received x' m') →
    reactionEnd tr3 j = tr3.length →
    (∃ y, occupies s.seg y = true ∧ (∀ k, i' < k → k ≤ j → outstanding (sndState a (proj (tr3.take k))) y = true) ∧
      lt32 y (sndState a (proj (tr3.take (j + 1)))).una = true) →
    (∀ k, i < k → k < tr3.length → ∀ e', tr3[k]? = some e' →
      (match e' with
       | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
       | .congestion _ c' =>
           reactionEnd tr3 i ≤ k →
           ∀ pc', congestionNow (tr3.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
       | _ => True)) →
    (((List.range (tr3.length + 1)).filter (fun k => decide (i' < k ∧ k ≤ tr3.length))).map fun k =>
      match (tr3 ++ [Entry.congestion t cv])[k]?, congestionNow ((tr3 ++ [Entry.congestion t cv]).take k) with
      | some (Entry.congestion _ c0), some pc => if cubicOn ((tr3 ++ [Entry.congestion t cv]).take k) = false then c0.cwnd - pc.cwnd else 0
      | _, _ => 0).sum ≤ maxSmssInRange (tr3 ++ [Entry.congestion t cv]) i' tr3.length)

theorem witnessOptCong_ok {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    (lcfg : LocalConfig) (net : Network)
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {optRtt : Option Nat}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hestL : established inc.agreed inc.proto = true)
    (hnew : acksNew inc.agreed inc.proto x = true)
    (hU : (sndState inc.agreed inc.proto).una = UInt32.ofNat c.send.una.val)
    (hN : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat c.send.max.val)
    (hle : c.send.una.val ≤ c.send.max.val)
    (hspan : c.send.max.val - c.send.una.val < 4294967296) :
    ∀ cv, witnessOptCong inc.agreed (entries inc.log) x = some cv →
      CongWitnessClauses lcfg net inc.agreed
        (entries inc.log ++ Entry.received x m :: headEs x.t optRtt none) x.t cv := by
  intro cv hcv
  unfold CongWitnessClauses
  unfold witnessOptCong at hcv
  split_ifs at hcv with hrep
  obtain rfl := (Option.some.inj hcv).symm
  let hs : List (Entry Msg) := headEs x.t optRtt none
  have hhs : hs = headEs x.t optRtt none := rfl
  generalize htr3_def' : entries inc.log ++ Entry.received x m :: headEs x.t optRtt none = tr3
  have htr3_def : tr3 = entries inc.log ++ Entry.received x m :: hs := htr3_def'.symm
  obtain ⟨⟨pc, hpc, -⟩, -⟩ := hm.cong_sync hft hestL
  have hnow : congestionNow tr3 = some pc := by
    rw [htr3_def, hhs, congestionNow_head]; exact hpc
  have hlen3 : tr3.length = (entries inc.log).length + (1 + hs.length) := by
    simp [htr3_def, List.length_append, List.length_cons]; omega
  have htail_zero : ∀ k, (entries inc.log).length ≤ k → k < tr3.length + 1 →
      (∀ t0 c0, (tr3 ++ [Entry.congestion x.t ⟨0, 0, 0⟩])[k]? = some (Entry.congestion t0 c0) →
        c0.cwnd = 0) := by
    intro k hk1 hk2 t0 c0 hget
    by_cases hk3 : k < tr3.length
    · rw [List.getElem?_append_left hk3] at hget
      rcases index_split hk1 with rfl | ⟨j, rfl⟩
      · rw [htr3_def, get_at_arrival] at hget; cases hget
      · rw [htr3_def, get_after_arrival] at hget
        rcases (headEs_quiet3 (M := Msg) x.t optRtt none _ (List.mem_of_getElem? hget)).1 with
          ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
        · cases h
        · cases h
        · exact absurd h ((headEs_quiet3 (M := Msg) x.t optRtt none _
            (List.mem_of_getElem? hget)).2 _ _)
    · have hk_eq : k = tr3.length := by omega
      subst hk_eq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hget
      obtain ⟨_, rfl⟩ := Entry.congestion.inj (Option.some.inj hget)
      rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, Nat.zero_le _, fun _ _ => Or.inl (Nat.zero_le _)⟩
    rw [hnow]
    unfold CongestionStepOk
    rw [htr3_def, TcpLayerTopDataProcTail.lastTrigger_append_head_react (entries inc.log) (.received x m) hs rfl
      (headEs_react _ _ _)]
    dsimp only
    rw [TcpLayerTopDataProcTail.drop_append_head_react,
      TcpLayerTopDataProcTail.take_append_head_react]
    have hnc : hs.any Entry.isCongestion = false := headEs_noCong _ _ _
    have hnew' : acksNew inc.agreed (proj (entries inc.log)) x = true := hnew
    refine ⟨Or.inl (Nat.zero_le _), ?_⟩
    simp only [hnc, Bool.false_eq_true, ↓reduceIte, hnew']
    split_ifs <;>
      first
      | exact Nat.zero_le _
      | exact ⟨Or.inl (Nat.zero_le _), Nat.zero_le _⟩
  · intro i j s n x0 m0 hij hj hgi hgj hre hss hy
    have hjL : j = (entries inc.log).length := by
      rcases Nat.lt_trichotomy j (entries inc.log).length with h | h | h
      · have := reactionEnd_le_last (entries inc.log) hs x m j h
        rw [← htr3_def, hre] at this
        omega
      · exact h
      · exfalso
        rw [htr3_def] at hgj
        obtain ⟨k, rfl⟩ : ∃ k, j = (entries inc.log).length + 1 + k := ⟨j - (entries inc.log).length - 1, by omega⟩
        rw [get_after_arrival] at hgj
        rcases (headEs_quiet3 (M := Msg) x.t optRtt none _ (List.mem_of_getElem? hgj)).1 with
          ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
    subst hjL
    have hi : i < (entries inc.log).length := hij
    have htakeJ : tr3.take (entries inc.log).length = entries inc.log := by rw [htr3_def]; exact List.take_left' rfl
    have hget : (entries inc.log)[i]? = some (.sent s n) := by
      rw [htr3_def, List.getElem?_append_left hi] at hgi; exact hgi
    have htakeI : tr3.take i = (entries inc.log).take i := by
      rw [htr3_def, List.take_append_of_le_length (Nat.le_of_lt hi)]
    rw [htakeI] at hss
    have htakeJ1 : proj (tr3.take ((entries inc.log).length + 1)) = proj (entries inc.log) ++ [Event.received x] := by
      rw [htr3_def, show entries inc.log ++ Entry.received x m :: hs = (entries inc.log ++ [Entry.received x m]) ++ hs by simp,
        List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
      exact TcpLayerTopCloseArriveOpenFinRfc.proj_snoc_received (entries inc.log) x m
    rw [htakeJ1] at hy
    obtain ⟨y0, hy1, hy2, hy3⟩ := hy
    have hca0 := adv_ca_acked (x := x) hm hft hestL hU hN hle hspan i s n hi hget hss
      ⟨y0, hy1, fun k hk1 hk2 => by
        have h := hy2 k hk1 hk2; rwa [htr3_def, List.take_append_of_le_length hk2] at h, hy3⟩
    have hmax_le : maxSmssInRange (entries inc.log) i ((entries inc.log).length - 1) ≤
        maxSmssInRange (tr3 ++ [Entry.congestion x.t ⟨0, 0, 0⟩]) i tr3.length := by
      have h1 := maxSmss_append_le (entries inc.log) (Entry.received x m :: hs ++ [Entry.congestion x.t ⟨0, 0, 0⟩]) i
      have h2 : entries inc.log ++ (Entry.received x m :: hs ++ [Entry.congestion x.t ⟨0, 0, 0⟩]) =
          tr3 ++ [Entry.congestion x.t ⟨0, 0, 0⟩] := by simp [htr3_def]
      rw [h2, List.length_append, List.length_singleton, Nat.add_sub_cancel] at h1
      exact h1
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans hca0 hmax_le)
    rw [show tr3.length + 1 = (entries inc.log).length + (1 + hs.length + 1) by omega]
    exact sum_range_add (entries inc.log).length (1 + hs.length + 1) _ _ _ _
      (fun k hk => by simp only [decide_eq_decide]; omega)
      (fun k hk => by
        have hk3 : k < tr3.length := by omega
        rw [List.getElem?_append_left hk3, List.take_append_of_le_length (Nat.le_of_lt hk3),
          htr3_def, List.getElem?_append_left hk, List.take_append_of_le_length (Nat.le_of_lt hk)])
      (fun k hk1 hk2 => by
        cases hgetk : (tr3 ++ [Entry.congestion x.t ⟨0, 0, 0⟩])[k]? with
        | none => rfl
        | some ek =>
          cases ek with
          | congestion t0 c0 =>
            have hcw0 : c0.cwnd = 0 := htail_zero k hk1 (by omega) t0 c0 hgetk
            cases congestionNow ((tr3 ++ [Entry.congestion x.t ⟨0, 0, 0⟩]).take k) with
            | none => rfl
            | some pc0 => simp [hcw0]
          | _ => rfl)
  · intro _ _ _ _ _ _ _ _ _ _ _; exact Nat.zero_le _
  · intro i j s n x0 m0 hi hgi hrepi i' hii' hi'j hj hgi' hss x' m' hgj hre hy hprem
    have hjL : j = (entries inc.log).length := by
      rcases Nat.lt_trichotomy j (entries inc.log).length with h | h | h
      · have := reactionEnd_le_last (entries inc.log) hs x m j h
        rw [← htr3_def, hre] at this
        omega
      · exact h
      · exfalso
        rw [htr3_def] at hgj
        obtain ⟨k, rfl⟩ : ∃ k, j = (entries inc.log).length + 1 + k := ⟨j - (entries inc.log).length - 1, by omega⟩
        rw [get_after_arrival] at hgj
        rcases (headEs_quiet3 (M := Msg) x.t optRtt none _ (List.mem_of_getElem? hgj)).1 with
          ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
    subst hjL
    have hiL : i < (entries inc.log).length := Nat.lt_trans hii' hi'j
    have hget_i : (entries inc.log)[i]? = some (.received x0 m0) := by
      rw [htr3_def, List.getElem?_append_left hiL] at hgi; exact hgi
    have htake_i : tr3.take i = (entries inc.log).take i := by
      rw [htr3_def, List.take_append_of_le_length (Nat.le_of_lt hiL)]
    rw [htake_i] at hrepi
    have hget_i' : (entries inc.log)[i']? = some (.sent s n) := by
      rw [htr3_def, List.getElem?_append_left hi'j] at hgi'; exact hgi'
    have htake_i' : tr3.take i' = (entries inc.log).take i' := by
      rw [htr3_def, List.take_append_of_le_length (Nat.le_of_lt hi'j)]
    rw [htake_i'] at hss
    have htakeJ : tr3.take (entries inc.log).length = entries inc.log := by rw [htr3_def]; exact List.take_left' rfl
    have htakeJ1 : proj (tr3.take ((entries inc.log).length + 1)) = proj (entries inc.log) ++ [Event.received x] := by
      rw [htr3_def, show entries inc.log ++ Entry.received x m :: hs = (entries inc.log ++ [Entry.received x m]) ++ hs by simp,
        List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
      exact TcpLayerTopCloseArriveOpenFinRfc.proj_snoc_received (entries inc.log) x m
    rw [htakeJ1] at hy
    obtain ⟨y0, hy1, hy2, hy3⟩ := hy
    have hrep0 := adv_repair_acked (x := x) hm hft hestL hU hN hle hspan i s n x0 m0 hiL hget_i hrepi
      i' hii' hi'j hget_i' hss ⟨y0, hy1, fun k hk1 hk2 => by
        have h := hy2 k hk1 hk2; rwa [htr3_def, List.take_append_of_le_length hk2] at h, hy3⟩ (fun k hk1 hk2 e' he => by
        have hk3 : k < tr3.length := by omega
        have h := hprem k hk1 hk3 e' (by rw [htr3_def, List.getElem?_append_left hk2]; exact he)
        cases e' <;> try exact h
        intro hre' pc' hpc'
        exact h (by rw [htr3_def, TcpLayerTopInv.repairHist_reactionEnd_append _ _ _ (by omega)]; exact hre') pc'
          (by rw [htr3_def, List.take_append_of_le_length (Nat.le_of_lt hk2)]; exact hpc'))
    have hmax_le : maxSmssInRange (entries inc.log) i' ((entries inc.log).length - 1) ≤
        maxSmssInRange (tr3 ++ [Entry.congestion x.t ⟨0, 0, 0⟩]) i' tr3.length := by
      have h1 := maxSmss_append_le (entries inc.log) (Entry.received x m :: hs ++ [Entry.congestion x.t ⟨0, 0, 0⟩]) i'
      have h2 : entries inc.log ++ (Entry.received x m :: hs ++ [Entry.congestion x.t ⟨0, 0, 0⟩]) =
          tr3 ++ [Entry.congestion x.t ⟨0, 0, 0⟩] := by simp [htr3_def]
      rw [h2, List.length_append, List.length_singleton, Nat.add_sub_cancel] at h1
      exact h1
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans hrep0 hmax_le)
    rw [show tr3.length + 1 = (entries inc.log).length + (1 + hs.length + 1) by omega]
    exact sum_range_add (entries inc.log).length (1 + hs.length + 1) _ _ _ _
      (fun k hk => by simp only [decide_eq_decide]; omega)
      (fun k hk => by
        have hk3 : k < tr3.length := by omega
        rw [List.getElem?_append_left hk3, List.take_append_of_le_length (Nat.le_of_lt hk3),
          htr3_def, List.getElem?_append_left hk, List.take_append_of_le_length (Nat.le_of_lt hk)])
      (fun k hk1 hk2 => by
        cases hgetk : (tr3 ++ [Entry.congestion x.t ⟨0, 0, 0⟩])[k]? with
        | none => rfl
        | some ek =>
          cases ek with
          | congestion t0 c0 =>
            have hcw0 : c0.cwnd = 0 := htail_zero k hk1 (by omega) t0 c0 hgetk
            cases congestionNow ((tr3 ++ [Entry.congestion x.t ⟨0, 0, 0⟩]).take k) with
            | none => rfl
            | some pc0 => simp [hcw0]
          | _ => rfl)

theorem finAckedLog_of_recvOk {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    (rb : Usize) (key : Std.Array U8 32#usize)
    (net : fictionet_proto_tcp.segment.Network) (dst : fictionet_core.addresses.Address)
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {rs0 : ReceiveState} {x : Rx}
    {offer : Nat → List (Option Bool)} {handed : Bool}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs0)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hst : c.state = .LastAck)
    (hiss_lt_una : c.send.iss.val < c.send.una.val)
    (huna_le_max : c.send.una.val ≤ c.send.max.val)
    (hflight : c.send.max.val - c.send.una.val ≤ 1073741826)
    (htr : EndpointTraceUntimed (tcpLocalConfigOf rb deviceMtu) key (netSwap (TcpSegmentRfc.netOf net)) 0
      tcpEndpointConfig inc.agreed (entries inc.log) inc.start.isReopened offer handed (inc.own.any Ev.isRebuilt))
    (hrecv : RecvOk (netSwap (TcpSegmentRfc.netOf net)) (tcpLocalConfigOf rb deviceMtu key)
      inc.agreed inc.proto x)
    (hact : x.d.action = .process)
    (hsyn : x.seg.header.flags.syn = false)
    (hnew : acksNew inc.agreed inc.proto x = true)
    (hports : ConnectionPortsOk (inc.proto ++ [.received x]))
    (htime : ∀ y ∈ entries inc.log, y.time ≤ x.t)
    (hlocal : ({ localAddress := toAddr dst, ipOptions := [] } : RecvMore).localAddress =
      (netSwap (TcpSegmentRfc.netOf net)).localAddress)
    (hret : x.arrival.returnRoute.isSome → ([] : List (Nat × List UInt8)).any ipOptionUnderstood)
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf rb deviceMtu key) tcpEndpointConfig
      inc.agreed (entries inc.log) x) :
    ∃ rsE : List (Entry Msg), FinAckedLog deviceMtu rb key net dst inc x rsE offer handed (inc.own.any Ev.isRebuilt) := by
  let net' := netSwap (TcpSegmentRfc.netOf net)
  let m : RecvMore := { localAddress := toAddr dst, ipOptions := [] }
  let tr := entries inc.log
  let optRtt := witnessOptRtt inc.agreed tr x
  let optCong := witnessOptCong inc.agreed tr x
  let rsE : List (Entry Msg) :=
    optEntry optRtt (Entry.rtt x.t) ++ optEntry optCong (Entry.congestion x.t)
  have hft : HasFourTuple c.state := by rw [hst]; trivial
  have hnss : c.state ≠ .SynSent := by rw [hst]; exact conn.State.noConfusion
  have hiss_lt_max : c.send.iss.val < c.send.max.val := by omega
  obtain ⟨-, hst_una, hst_nxt, hsynack, -⟩ := hm.snd_sync hft hiss_lt_max
  have hestL : established inc.agreed inc.proto = true := by
    unfold established; rw [env.peer_syn, hsynack]; simp [hiss_lt_una]
  have hsettled : crossingSyns inc.proto = true → crossingOptionsSettled inc.proto = true :=
    (hm.agreed_sync hft hnss).2.2.2.2.2 hestL
  have hla : lastAck inc.agreed inc.proto = true → ourFinAcked inc.agreed inc.proto = false := by
    intro _
    have h0 := (hm.state_sync hft).2.2.2
    rw [hst] at h0
    exact h0
  have hpeer : (peerFinSeq inc.agreed inc.proto).isSome = true := by
    have h0 := (hm.state_sync hft).2.2.1
    rw [hst] at h0
    unfold lastAck at h0
    simp only [Bool.and_eq_true] at h0
    exact h0.2
  have hV := TcpLayerTopDataGeneralGoAdvReact.validTraceUntimed_snoc_process_open_lastAck
    htr.2.2.2.2.1 hm.not_ended hm.not_awaiting_rst hm.not_pending_abort hla env.time_wait hports
    rfl (fun last hl => TcpLayerTopHandshakeReclaim.entry_time_le_of_proj htime last
      (List.mem_of_getLast? hl)) hsyn hsettled hrecv
  have hca_rx := adv_ca_acked (x := x) hm hft hestL hst_una hst_nxt huna_le_max (by omega)
  have hloss_rec5_rx := adv_repair_acked (x := x) hm hft hestL hst_una hst_nxt huna_le_max (by omega)
  have hrtt_ok := witnessOptRtt_ok inc.agreed tr x
  have hrtt_new := witnessOptRtt_new (cookie := inc.own.any Ev.isRebuilt) inc.agreed tr x m hnew
  have hrep_new := witnessOptCong_rep_new inc.agreed tr x
  have hcong_ok := witnessOptCong_ok (optRtt := optRtt) (m := m)
    (tcpLocalConfigOf rb deviceMtu key) net' hm hft hestL hnew hst_una hst_nxt huna_le_max (by omega)
  -- Step 1: `.received x m` (`k = 0`)
  have htsTw : timeWait inc.agreed (proj tr) = true →
      x.d.timestampOffer = tsOfferSetting inc.agreed tr inc.start.isReopened := by
    intro waiting
    have h : timeWait inc.agreed inc.proto = true := waiting
    rw [env.time_wait] at h; cases h
  have hnot_start : phase inc.agreed (proj tr) ≠ .start := by
    intro hp
    have h2 : phase inc.agreed inc.proto = .start := hp
    rw [env.phase] at h2; cases h2
  set tr1 := tr ++ [Entry.received x m]
  have htr1 : EndpointTraceUntimed (tcpLocalConfigOf rb deviceMtu) key net' 0 tcpEndpointConfig
      inc.agreed tr1 inc.start.isReopened offer handed (inc.own.any Ev.isRebuilt) :=
    endpointTraceUntimed_snoc_received htr hm.no_pending_obl
      (fun
        | .inl h => htsTw h
        | .inr ⟨hp, _, _⟩ => absurd hp hnot_start)
      hchallenge hm.not_ended htime hV hlocal hret hm.no_abort_call
      (fun hp _ => absurd hp hnot_start)
      (fun _ hs _ => by simp [Segment.isSyn, hsyn] at hs)
      hca_rx hloss_rec5_rx (Or.inl (by simp [isTwSynDrop, hact]))
  -- Step 2: optional `.rtt x.t r`
  set tr2 := tr1 ++ optEntry optRtt (Entry.rtt x.t)
  have htr2 : EndpointTraceUntimed (tcpLocalConfigOf rb deviceMtu) key net' 0 tcpEndpointConfig
      inc.agreed tr2 inc.start.isReopened offer handed (inc.own.any Ev.isRebuilt) := by
    cases hr_opt : optRtt with
    | none =>
      have : tr2 = tr1 := by simp [tr2, hr_opt]
      rw [this]; exact htr1
    | some r =>
      have htr2_eq : tr2 = tr1 ++ [Entry.rtt x.t r] := by simp [tr2, hr_opt]
      rw [htr2_eq]
      exact proc_rx_rtt_trace_ok htr1 hm.no_pending_obl hact htime (hrtt_ok r hr_opt)
  -- Step 3: optional `.congestion x.t c`
  have hne_rst : x.d.action ≠ .reset := by rw [hact]; decide
  have htime1 : ∀ y ∈ tr1, y.time ≤ x.t := time_le_append_const htime (by simp [Entry.time])
  have htime2 : ∀ y ∈ tr2, y.time ≤ x.t := by
    refine time_le_append_const htime1 ?_
    intro y hy
    cases hr_opt : optRtt with
    | none => simp [hr_opt] at hy
    | some r => simp [hr_opt] at hy; subst hy; rfl
  have htr2_eq : tr2 = tr ++ Entry.received x m :: headEs x.t optRtt none := by
    simp [tr2, tr1, headEs, optEntry]
  have hreact2 : ∀ e : Entry Msg, e ∈ headEs x.t optRtt none → e.isReaction = true :=
    headEs_react x.t optRtt none
  set tr4 := tr2 ++ optEntry optCong (Entry.congestion x.t)
  have htr4 : EndpointTraceUntimed (tcpLocalConfigOf rb deviceMtu) key net' 0 tcpEndpointConfig
      inc.agreed tr4 inc.start.isReopened offer handed (inc.own.any Ev.isRebuilt) := by
    cases hc_opt : optCong with
    | none =>
      have : tr4 = tr2 := by simp [tr4, hc_opt]
      rw [this]; exact htr2
    | some c =>
      have htr4_eq : tr4 = tr2 ++ [Entry.congestion x.t c] := by simp [tr4, hc_opt]
      rw [htr4_eq]
      have htail2 := burst_tail_obligations (head := Entry.received x m)
        (rs := headEs x.t optRtt none)
        hm.no_pending_obl hreact2
        (fun x0 m0 h => by obtain ⟨rfl, rfl⟩ := Entry.received.inj h; exact hne_rst)
        (fun _ _ h => by cases h) (fun _ _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      rw [← htr2_eq] at htail2
      obtain ⟨hrecord, hca, hlrec4, hlrec5⟩ := hcong_ok c hc_opt
      rw [← htr2_eq] at hrecord hca hlrec4 hlrec5
      exact endpointTraceUntimed_snoc_nonWireReact_full (e := Entry.congestion x.t c)
        (Or.inr (Or.inl ⟨x.t, c, rfl⟩)) htr2 (by simpa [Entry.time] using htime2)
        (fun i hi => ⟨fun x0 m0 h hr => False.elim ((htail2.1 i hi).1 x0 m0 h hr),
                      fun t0 c0 h hc => False.elim ((htail2.1 i hi).2 t0 c0 h hc)⟩)
        (fun i t0 ic hi h h1 h2 h3 => False.elim (htail2.2.1 i t0 ic hi h h1 h2 h3))
        htail2.2.2.1 htail2.2.2.2.1 htail2.2.2.2.2.1
        (fun i t0 hi h hexp => False.elim (htail2.2.2.2.2.2 i t0 hi h hexp))
        (fun _ _ h => by cases h)
        (fun _ c0 hc0 => by obtain ⟨rfl, rfl⟩ := Entry.congestion.inj hc0; exact hrecord)
        (fun _ c0 hc0 => by obtain ⟨rfl, rfl⟩ := Entry.congestion.inj hc0; exact hca)
        (fun _ c0 hc0 => by obtain ⟨rfl, rfl⟩ := Entry.congestion.inj hc0; exact hlrec4)
        (fun _ c0 hc0 => by obtain ⟨rfl, rfl⟩ := Entry.congestion.inj hc0; exact hlrec5)
        (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h)
  have hrsE_info : ∀ e ∈ rsE, IsAckReact e ∧ e.time = x.t := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · cases hr_opt : optRtt with
      | none => simp [hr_opt] at he
      | some r => simp [hr_opt] at he; subst he; exact ⟨Or.inl ⟨x.t, r, rfl⟩, rfl⟩
    · cases hc_opt : optCong with
      | none => simp [hc_opt] at he
      | some c => simp [hc_opt] at he; subst he; exact ⟨Or.inr ⟨x.t, c, rfl⟩, rfl⟩
  have hrsE_react : ∀ e ∈ rsE, e.isReaction = true := by
    intro e he
    rcases (hrsE_info e he).1 with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  have htr_full : EndpointTraceUntimed (tcpLocalConfigOf rb deviceMtu) key net' 0 tcpEndpointConfig
      inc.agreed (tr ++ Entry.received x m :: rsE) inc.start.isReopened offer handed (inc.own.any Ev.isRebuilt) := by
    have heq : tr ++ Entry.received x m :: rsE = tr4 := by
      simp [tr4, tr2, tr1, rsE, List.append_assoc]
    rw [heq]; exact htr4
  have htrk : ∀ k, k ≤ rsE.length →
      EndpointTraceUntimed (tcpLocalConfigOf rb deviceMtu) key net' 0 tcpEndpointConfig
        inc.agreed (tr ++ Entry.received x m :: rsE.take k) inc.start.isReopened offer handed (inc.own.any Ev.isRebuilt) := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0
      simpa using htr1
    · by_cases hkl : k = rsE.length
      · subst hkl
        rw [List.take_length]
        exact htr_full
      · have hlt : 0 < k ∧ k < rsE.length := ⟨by omega, by omega⟩
        cases hr_opt : optRtt with
        | none =>
          cases hc_opt : optCong <;> simp [rsE, hr_opt, hc_opt] at hlt; omega
        | some r =>
          cases hc_opt : optCong with
          | none =>
            simp [rsE, hr_opt, hc_opt] at hlt
            omega
          | some c =>
            have hk1 : k = 1 := by
              simp [rsE, hr_opt, hc_opt] at hlt
              omega
            subst hk1
            have htake1 : rsE.take 1 = [Entry.rtt x.t r] := by
              simp [rsE, hr_opt, hc_opt]
            rw [htake1]
            have htr2_r : tr2 = tr ++ Entry.received x m :: [Entry.rtt x.t r] := by
              simp [tr2, tr1, hr_opt]
            rw [← htr2_r]
            exact htr2
  have hnp_full : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (tr ++ Entry.received x m :: rsE) inc.start.isReopened (inc.own.any Ev.isRebuilt) := by
    refine noPendingEndpointObligations_snoc_process_react hact hrsE_react (by exact_flag hm.no_pending_obl)
      ?_ ?_ ?_
    · dsimp only
      intro _ hnone
      exfalso
      change (peerFinSeq inc.agreed inc.proto).isNone = true at hnone
      cases hp : peerFinSeq inc.agreed inc.proto with
      | none => rw [hp] at hpeer; cases hpeer
      | some v => rw [hp] at hnone; cases hnone
    · intro hrep
      obtain ⟨c, hc_opt, hcw_le⟩ := hrep_new hrep
      refine ⟨(optEntry optRtt (Entry.rtt x.t)).length, x.t, c, by simp [rsE, optCong, hc_opt]; omega, ?_, hcw_le⟩
      cases hr_opt : optRtt <;> simp [rsE, optCong, hr_opt, hc_opt]
    · intro i s n hilt hi hck hss hso hocc sampling
      rcases hrtt_new i s n hilt hi hck hss hso hocc sampling with hold | ⟨r, hr_opt⟩
      · exact Or.inl hold
      · refine Or.inr ⟨0, x.t, r, by simp [rsE, optRtt, hr_opt], ?_⟩
        simp [rsE, optRtt, hr_opt]
  exact ⟨rsE, hrsE_info, htrk, (by exact_flag hnp_full)⟩

#print axioms witnessOptCong_ok
#print axioms finAckedLog_of_recvOk
end TcpLayerTopCloseArriveLastAckFinLog
