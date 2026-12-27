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

import TcpLayer.Lemmas.Close.Arrive.LastAck.FinLog.FinAckedLogOfRecvOk.NonWireReactTail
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

section ZeroCongTrace

variable {Message : Type}

theorem endpointTraceUntimed_snoc_nonWireReact_full {Secret : Type}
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
        (∃ j tc c, inResponse (tr ++ [e]) j tr.length = true ∧ tr[j]? = some (.wire (.closed tc c)) ∧
          (c = .finished ∨ c = .timeWaitDone ∨ c = .handOff)) ∨
        (∃ j x m, inResponse (tr ++ [e]) j tr.length = true ∧ tr[j]? = some (.received x m) ∧
          x.d.action = .reset ∧ timeWait a (proj (tr.take j)) = true)
      | .aborted =>
        (∃ j x m, inResponse (tr ++ [e]) j tr.length = true ∧ tr[j]? = some (.received x m) ∧
          x.d.action = .reset ∧ timeWait a (proj (tr.take j)) = false) ∨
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
  have hTail := endpointTraceUntimed_snoc_nonWireReact_full_tail he htr htime hclose_tail hicmp_tail hr2_tail hcloseCall_tail huserTo_tail huserTo_close_tail hrtt_new hcong_new hcong_ca hcong_lrec4 hcong_lrec5 hicmp_rep hrep_sound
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
    ?_, ?_, ?_, ?_, ?_, hTail⟩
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

end ZeroCongTrace

end TcpLayerTopCloseArriveLastAckFinLog
