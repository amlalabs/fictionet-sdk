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

section ZeroCongTrace

variable {Message : Type}

theorem endpointTraceUntimed_snoc_nonWireReact_full_tail {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {cfg : EndpointConfig} {a : Agreed}
    {tr : List (Entry Message)} {reopened : Bool} {e : Entry Message}
    {offer : Nat → List (Option Bool)} {handed cookie : Bool}
    (he : IsNonWireReactEntry e)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened offer handed cookie)
    (_htime : ∀ y ∈ tr, y.time ≤ e.time)
    (_hclose_tail : ∀ i, i + 1 = tr.length →
      (∀ x m, tr[i]? = some (.received x m) → x.d.action = .reset →
        ∃ t, e = .report t (resetReport a (proj (tr.take i)))) ∧
      (∀ t c, tr[i]? = some (.wire (.closed t c)) → (c = .finished ∨ c = .timeWaitDone ∨ c = .handOff) →
        ∃ t', e = .report t' .closedNormally))
    (_hicmp_tail : ∀ i t ic, i + 1 = tr.length → tr[i]? = some (.icmp t ic) →
      ic.soft = true → ic.seqInFlight a (proj (tr.take i)) = true →
      reportsOn cfg (tr.take i) = true →
      ∃ t', e = .report t' (.icmp ic.ipv6 ic.type ic.code))
    (_hr2_tail : ∀ i t, i + 1 = tr.length → tr[i]? = some (.timerExpired t) →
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
    (_hrtt_new : ∀ t r, e = .rtt t r →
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
    (_hcong_new : ∀ t c, e = .congestion t c → CongestionRecordOk (cfgOf secret) net a tr c)
    (_hcong_ca : ∀ t c, e = .congestion t c →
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
    (_hicmp_rep : ∀ t ipv6 typ code, e = .report t (.icmp ipv6 typ code) →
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
    LossRecoveryOk a (tr ++ [e]) cfg.rto ∧ LocalAddressOk (tr ++ [e]) ∧ ReturnRouteFromOptionOk (tr ++ [e]) ∧
    SendDataOk a (tr ++ [e]) ∧ SendAfterCloseOk (tr ++ [e]) ∧ FinAfterCloseOk a (tr ++ [e]) ∧
    AbortCallOk (tr ++ [e]) ∧ ReceiveDataOk a (tr ++ [e]) ∧
    AbortCloseOk net (cfgOf secret) a (tr ++ [e]) (if (cfgOf secret).keepAliveAbortRst then some cfg else none) ∧
    RefusedOk net a (tr ++ [e]) reopened ∧ CloseCallOk a (tr ++ [e]) reopened ∧
    LossDetectedOk a (tr ++ [e]) ∧ SynRequiresOpenOk a (tr ++ [e]) reopened ∧ UserTimeoutOk a (tr ++ [e]) ∧
    ReportSoundOk cfg a (tr ++ [e]) ∧ TimestampOfferOkWith offer a (tr ++ [e]) reopened ∧
    ChallengeThrottleOk (cfgOf secret) cfg a (tr ++ [e]) ∧
    IsnClockDrivenOkWith handed cookie net (cfgOf secret) a (tr ++ [e]) reopened ∧
    OrphanCloseOk cfg a (tr ++ [e]) := by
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
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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

end TcpLayerTopCloseArriveLastAckFinLog
