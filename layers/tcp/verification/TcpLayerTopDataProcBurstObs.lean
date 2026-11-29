import TcpLayerTopDataRfcLossHost
import TcpLayerTopDataRfcTick
import TcpLayerTopDataProcSnd
import RttSpec
import TcpProtoSpec.Progress

/-! # Pure `TcpProtoSpec` observer snoc lemmas for reaction, loss, and ECN burst entries (`TcpLayerTopDataProcBurstObs`)

Pure `TcpProtoSpec` / `HostForm` observer update lemmas for appending:
* `.wire (.cwndReduced t)` (protocol + endpoint observers, `cwrPending = true`, `reducedThisWindow = true`)
* `IsNonWireReactEntry e` (`.rtt`, `.congestion`, `.report`)
* `.lossDetected t y`
* `rtoAfter`, `ackAllowance`, `keepAlivesUnanswered`, `lastKeepAliveTime` across
  `.received`, `.rtt`, `.timerExpired`, `.negativeAdvice`, `.wire (.cwndReduced)`, `.congestion`, `.report`, `.lossDetected`.

100% independent of Aeneas layer structs and `RowMatchesInc`.
-/

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerUser (prefixes_snoc)
open TcpLayerTopDataRfc TcpLayerTopDataRfcRx TcpLayerTopDataRfcReact
open TcpLayerTopDataRfcLoss TcpLayerTopDataRfcLossHost TcpLayerTopDataRfcTick

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataProcBurstObs

variable {Message : Type}

private theorem lastCall_snoc_of_none {α : Type} (tr : List (Entry Message)) (e : Entry Message)
    (f : UserCall → Option α)
    (h : match e with | .user _ c => f c = none | _ => True) :
    lastCall (tr ++ [e]) f = lastCall tr f := by
  unfold lastCall
  rw [List.reverse_append]
  cases e with
  | user t c => simp at h; simp [h]
  | _ => simp

/-! ## Protocol-level observers for `.cwndReduced t` -/

theorem cwndReduced_proto_obs (a : Agreed) (p : List Event) (t : Nat) :
    receiveState a (p ++ [.cwndReduced t]) = receiveState a p ∧
    peerFinSeq a (p ++ [.cwndReduced t]) = peerFinSeq a p ∧
    rcvdData a (p ++ [.cwndReduced t]) = rcvdData a p ∧
    recvOctets a (p ++ [.cwndReduced t]) = recvOctets a p ∧
    peerOctets a (p ++ [.cwndReduced t]) = peerOctets a p ∧
    acceptedBytes a (p ++ [.cwndReduced t]) = acceptedBytes a p ∧
    rcvUpOffset a (p ++ [.cwndReduced t]) = rcvUpOffset a p ∧
    tsState a (p ++ [.cwndReduced t]) = tsState a p ∧
    sentAcks a (p ++ [.cwndReduced t]) = sentAcks a p ∧
    owedReplies a (p ++ [.cwndReduced t]) = owedReplies a p ∧
    awaitingRstClose (p ++ [.cwndReduced t]) = awaitingRstClose p ∧
    pendingAbort a (p ++ [.cwndReduced t]) = false ∧
    peerSyns (p ++ [.cwndReduced t]) = peerSyns p ∧
    crossingSyns (p ++ [.cwndReduced t]) = crossingSyns p ∧
    crossingAckSeen (p ++ [.cwndReduced t]) = crossingAckSeen p ∧
    activeClose a (p ++ [.cwndReduced t]) = activeClose a p ∧
    established a (p ++ [.cwndReduced t]) = established a p ∧
    timeWait a (p ++ [.cwndReduced t]) = timeWait a p ∧
    closing a (p ++ [.cwndReduced t]) = closing a p ∧
    lastAck a (p ++ [.cwndReduced t]) = lastAck a p ∧
    ourFinAcked a (p ++ [.cwndReduced t]) = ourFinAcked a p ∧
    ectEver (p ++ [.cwndReduced t]) = ectEver p ∧
    ecnMayMark (p ++ [.cwndReduced t]) = ecnMayMark p ∧
    eceOn (p ++ [.cwndReduced t]) = eceOn p ∧
    cwrPending a (p ++ [.cwndReduced t]) = true ∧
    (∀ y, sentBefore a (p ++ [.cwndReduced t]) y = sentBefore a p y) ∧
    ackedStreamOffset a (p ++ [.cwndReduced t]) = ackedStreamOffset a p := by
  have hrs : receiveState a (p ++ [.cwndReduced t]) = receiveState a p := by
    unfold receiveState; rw [withPrefix_snoc, List.foldl_append]; rfl
  have hpfin : peerFinSeq a (p ++ [.cwndReduced t]) = peerFinSeq a p := by
    unfold peerFinSeq; rw [hrs]
  have hrcvd : rcvdData a (p ++ [.cwndReduced t]) = rcvdData a p := by
    unfold rcvdData; rw [withPrefix_snoc, List.map_append, List.sum_append]; simp
  have hro : recvOctets a (p ++ [.cwndReduced t]) = recvOctets a p := by
    unfold recvOctets; rw [withPrefix_snoc, List.foldl_append]; rfl
  have hpo : peerOctets a (p ++ [.cwndReduced t]) = peerOctets a p := by
    unfold peerOctets; rw [hro]
  have hab : acceptedBytes a (p ++ [.cwndReduced t]) = acceptedBytes a p := by
    unfold acceptedBytes; rw [withPrefix_snoc, List.foldl_append]; rfl
  have hrup : rcvUpOffset a (p ++ [.cwndReduced t]) = rcvUpOffset a p := by
    unfold rcvUpOffset; rw [withPrefix_snoc, List.foldl_append]; rfl
  have hts : tsState a (p ++ [.cwndReduced t]) = tsState a p := by
    unfold tsState; rw [withPrefix_snoc, List.foldl_append]; rfl
  have hsa : sentAcks a (p ++ [.cwndReduced t]) = sentAcks a p := by
    unfold sentAcks; rw [withPrefix_snoc, List.foldl_append]; rfl
  have how : owedReplies a (p ++ [.cwndReduced t]) = owedReplies a p := by
    unfold owedReplies; rw [withPrefix_snoc, List.foldl_append]; rfl
  have har : awaitingRstClose (p ++ [.cwndReduced t]) = awaitingRstClose p := by
    unfold awaitingRstClose lastRxTx; rw [List.filter_append]; simp
  have hpa : pendingAbort a (p ++ [.cwndReduced t]) = false := by
    unfold pendingAbort; simp
  have htx := txs_snoc_cwndReduced p t
  have hrx := rxs_snoc_cwndReduced p t
  have hos := ourSyns_snoc_cwndReduced p t
  have hps := peerSyn_snoc_cwndReduced p t
  have hof := ourFinSeq_snoc_cwndReduced p t
  have hsnd := sndState_snoc_cwndReduced a p t
  have hpss : peerSyns (p ++ [.cwndReduced t]) = peerSyns p := by
    unfold peerSyns; rw [hrx, withPrefix_snoc, List.findSome?_append]; simp
  have hcs : crossingSyns (p ++ [.cwndReduced t]) = crossingSyns p := by
    unfold crossingSyns; rw [hos, hrx]
  have hcas : crossingAckSeen (p ++ [.cwndReduced t]) = crossingAckSeen p :=
    TcpProtoSpec.Progress.crossingAckSeen_snoc_other p _ rfl rfl
  have hac : activeClose a (p ++ [.cwndReduced t]) = activeClose a p := by
    unfold activeClose; rw [withPrefix_snoc, List.find?_append]
    simp only [List.find?_cons, List.find?_nil, Option.or_none]
  have hest : established a (p ++ [.cwndReduced t]) = established a p := by
    unfold established; rw [hps, hsnd]
  have hofa : ourFinAcked a (p ++ [.cwndReduced t]) = ourFinAcked a p := by
    unfold ourFinAcked; rw [hof, hsnd]
  have htw : timeWait a (p ++ [.cwndReduced t]) = timeWait a p := by
    unfold timeWait; rw [hac, hofa, hpfin]
  have hcl : closing a (p ++ [.cwndReduced t]) = closing a p := by
    unfold closing; rw [hac, hpfin, hofa]
  have hla : lastAck a (p ++ [.cwndReduced t]) = lastAck a p := by
    unfold lastAck; rw [hac, hof, hpfin]
  have hect : ectEver (p ++ [.cwndReduced t]) = ectEver p := by
    unfold ectEver; rw [htx]
  have hecn : ecnMayMark (p ++ [.cwndReduced t]) = ecnMayMark p := by
    unfold ecnMayMark; rw [htx, hpss]
  have hece : eceOn (p ++ [.cwndReduced t]) = eceOn p := by
    unfold eceOn; rw [hrx]
  have hcwr : cwrPending a (p ++ [.cwndReduced t]) = true := by
    unfold cwrPending; rw [withPrefix_snoc, List.foldl_append]; rfl
  have hsb : ∀ y, sentBefore a (p ++ [.cwndReduced t]) y = sentBefore a p y := fun y => by
    unfold sentBefore sentOctets; rw [withPrefix_snoc, List.foldl_append]; rfl
  have haso : ackedStreamOffset a (p ++ [.cwndReduced t]) = ackedStreamOffset a p := by
    unfold ackedStreamOffset
    rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [sndStep]
    have hlt : lt32 (sndState a p).una (sndState a p).una = false := by
      rw [TcpLayerArrive.lt32_nat]; simp
    simp [hlt]
  exact ⟨hrs, hpfin, hrcvd, hro, hpo, hab, hrup, hts, hsa, how, har, hpa,
    hpss, hcs, hcas, hac, hest, htw, hcl, hla, hofa, hect, hecn, hece, hcwr, hsb, haso⟩

theorem ackAllowance_and_keepAlives_snoc_cwndReduced (a : Agreed) (p : List Event) (t : Nat) :
    ackAllowance a (p ++ [.cwndReduced t]) = ackAllowance a p ∧
    keepAlivesUnanswered a (p ++ [.cwndReduced t]) = keepAlivesUnanswered a p ∧
    lastKeepAliveTime a (p ++ [.cwndReduced t]) = lastKeepAliveTime a p := by
  refine ⟨?_, ?_, ?_⟩
  · unfold ackAllowance; rw [withPrefix_snoc, List.foldl_append]; rfl
  · unfold keepAlivesUnanswered; rw [withPrefix_snoc, List.foldl_append]; rfl
  · unfold lastKeepAliveTime; rw [withPrefix_snoc, List.foldl_append]; rfl

theorem cwndReduced_endpoint_obs (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry Message)) (reopened : Bool) (t : Nat)
    (signal : congestionSignal a tr = true) :
    dupAcks a (tr ++ [.wire (.cwndReduced t)]) = dupAcks a tr ∧
    inRecovery a (tr ++ [.wire (.cwndReduced t)]) = inRecovery a tr ∧
    lossEpisode a (tr ++ [.wire (.cwndReduced t)]) = lossEpisode a tr ∧
    sackedBlocksSinceRto a (tr ++ [.wire (.cwndReduced t)]) = sackedBlocksSinceRto a tr ∧
    congestionNow (tr ++ [.wire (.cwndReduced t)]) = congestionNow tr ∧
    sendStream (tr ++ [.wire (.cwndReduced t)]) = sendStream tr ∧
    written (tr ++ [.wire (.cwndReduced t)]) = written tr ∧
    sentNew a (tr ++ [.wire (.cwndReduced t)]) = sentNew a tr ∧
    receivedStream (tr ++ [.wire (.cwndReduced t)]) = receivedStream tr ∧
    lastReductionOffset a (tr ++ [.wire (.cwndReduced t)]) = some (sentNew a tr) ∧
    reducedThisWindow a (tr ++ [.wire (.cwndReduced t)]) = true ∧
    nagleOn cfg (tr ++ [.wire (.cwndReduced t)]) = nagleOn cfg tr ∧
    cubicOn (tr ++ [.wire (.cwndReduced t)]) = cubicOn tr ∧
    r2Now cfg (tr ++ [.wire (.cwndReduced t)]) = r2Now cfg tr ∧
    userTimeoutNow (tr ++ [.wire (.cwndReduced t)]) = userTimeoutNow tr ∧
    keepAliveNow cfg (tr ++ [.wire (.cwndReduced t)]) = keepAliveNow cfg tr ∧
    reportsOn cfg (tr ++ [.wire (.cwndReduced t)]) = reportsOn cfg tr ∧
    diffservNow cfg (tr ++ [.wire (.cwndReduced t)]) = diffservNow cfg tr ∧
    ttlNow cfg (tr ++ [.wire (.cwndReduced t)]) = ttlNow cfg tr ∧
    openedPassively (tr ++ [.wire (.cwndReduced t)]) = openedPassively tr ∧
    listening (tr ++ [.wire (.cwndReduced t)]) = listening tr ∧
    (tr ++ [Entry.wire (.cwndReduced t)]).any Entry.closeCall = tr.any Entry.closeCall ∧
    (tr ++ [Entry.wire (.cwndReduced t)]).any Entry.abortCall = tr.any Entry.abortCall ∧
    connectionLive a (tr ++ [.wire (.cwndReduced t)]) reopened = connectionLive a tr reopened := by
  have hlc : ∀ {α : Type} (f : UserCall → Option α), lastCall (tr ++ [.wire (.cwndReduced t)]) f = lastCall tr f :=
    fun f => lastCall_snoc_of_none tr _ f trivial
  have hsn : sentNew a (tr ++ [.wire (.cwndReduced t)]) = sentNew a tr := by
    unfold sentNew; rw [prefixes_snoc, List.map_append, List.sum_append]; simp
  have hss : sendStream (tr ++ [.wire (.cwndReduced t)]) = sendStream tr := by
    unfold sendStream; rw [List.filterMap_append]; simp
  have hlro : lastReductionOffset a (tr ++ [.wire (.cwndReduced t)]) = some (sentNew a tr) := by
    unfold lastReductionOffset; rw [prefixes_snoc, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, signal, ↓reduceIte]
  refine ⟨?_, ?_, ?_, ?_, ?_, hss, ?_, hsn, ?_, hlro, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold dupAcks; rw [prefixes_snoc, List.foldl_append]; rfl
  · unfold inRecovery; rw [prefixes_snoc, List.foldl_append]; rfl
  · unfold lossEpisode; rw [prefixes_snoc, List.foldl_append]; rfl
  · rw [sackedBlocksSinceRto_snoc]; rfl
  · unfold congestionNow; simp
  · unfold written; rw [hss]
  · unfold receivedStream; rw [List.filterMap_append]; simp
  · unfold reducedThisWindow; rw [hlro, hsn]; simp
  · simp only [nagleOn, settingsNow, hlc]
  · simp only [cubicOn, Settings.read, hlc]
  · simp only [r2Now, settingsNow, hlc]
  · simp only [userTimeoutNow, Settings.read, hlc]
  · simp only [keepAliveNow, settingsNow, hlc]
  · simp only [reportsOn, settingsNow, hlc]
  · simp only [diffservNow, settingsNow, hlc]
  · simp only [ttlNow, settingsNow, hlc]
  · unfold openedPassively; rw [hlc]
  · unfold listening
    rw [hlc, proj_snoc_cwndReduced, ended_snoc_cwndReduced, peerSyn_snoc_cwndReduced, ourSyns_snoc_cwndReduced]
  · rw [List.any_append]; simp [Entry.closeCall]
  · rw [List.any_append]; simp [Entry.abortCall]
  · unfold connectionLive
    rw [List.any_append, proj_snoc_cwndReduced, ended_snoc_cwndReduced, phase_snoc_cwndReduced]
    simp [Entry.openCall]

theorem listens_snoc_cwndReduced (l : List (Ev Message)) (t : Nat) :
    listens (l ++ [.entry (.wire (.cwndReduced t))]) = listens l := by
  unfold listens; rw [entries_snoc_entry, lastCall_snoc_of_none _ _ _ trivial]

/-! ## Non-wire reaction entries (`IsNonWireReactEntry`: `.rtt`, `.congestion`, `.report`) -/

theorem nonWireReact_common_obs (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry Message)) (reopened : Bool) (e : Entry Message)
    (he : IsNonWireReactEntry e) :
    proj (tr ++ [e]) = proj tr ∧
    dupAcks a (tr ++ [e]) = dupAcks a tr ∧
    lossEpisode a (tr ++ [e]) = lossEpisode a tr ∧
    sackedBlocksSinceRto a (tr ++ [e]) = sackedBlocksSinceRto a tr ∧
    sendStream (tr ++ [e]) = sendStream tr ∧
    written (tr ++ [e]) = written tr ∧
    sentNew a (tr ++ [e]) = sentNew a tr ∧
    receivedStream (tr ++ [e]) = receivedStream tr ∧
    nagleOn cfg (tr ++ [e]) = nagleOn cfg tr ∧
    cubicOn (tr ++ [e]) = cubicOn tr ∧
    r2Now cfg (tr ++ [e]) = r2Now cfg tr ∧
    userTimeoutNow (tr ++ [e]) = userTimeoutNow tr ∧
    keepAliveNow cfg (tr ++ [e]) = keepAliveNow cfg tr ∧
    reportsOn cfg (tr ++ [e]) = reportsOn cfg tr ∧
    diffservNow cfg (tr ++ [e]) = diffservNow cfg tr ∧
    ttlNow cfg (tr ++ [e]) = ttlNow cfg tr ∧
    openedPassively (tr ++ [e]) = openedPassively tr ∧
    listening (tr ++ [e]) = listening tr ∧
    (tr ++ [e]).any Entry.closeCall = tr.any Entry.closeCall ∧
    (tr ++ [e]).any Entry.abortCall = tr.any Entry.abortCall ∧
    connectionLive a (tr ++ [e]) reopened = connectionLive a tr reopened := by
  have hproj : proj (tr ++ [e]) = proj tr := proj_snoc_none tr e (isNonWireReact_event?_none he)
  have hlc : ∀ {α : Type} (f : UserCall → Option α), lastCall (tr ++ [e]) f = lastCall tr f := fun f =>
    lastCall_snoc_of_none tr e f (by rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial)
  have hss : sendStream (tr ++ [e]) = sendStream tr := by
    unfold sendStream; rw [List.filterMap_append]
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp
  have hsn : sentNew a (tr ++ [e]) = sentNew a tr := by
    unfold sentNew; rw [prefixes_snoc, List.map_append, List.sum_append]
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp
  refine ⟨hproj, ?_, ?_, ?_, hss, ?_, hsn, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold dupAcks; rw [prefixes_snoc, List.foldl_append]
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  · unfold lossEpisode; rw [prefixes_snoc, List.foldl_append]
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  · rw [sackedBlocksSinceRto_snoc]
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  · unfold written; rw [hss]
  · unfold receivedStream; rw [List.filterMap_append]
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp
  · simp only [nagleOn, settingsNow, hlc]
  · simp only [cubicOn, Settings.read, hlc]
  · simp only [r2Now, settingsNow, hlc]
  · simp only [userTimeoutNow, Settings.read, hlc]
  · simp only [keepAliveNow, settingsNow, hlc]
  · simp only [reportsOn, settingsNow, hlc]
  · simp only [diffservNow, settingsNow, hlc]
  · simp only [ttlNow, settingsNow, hlc]
  · unfold openedPassively; rw [hlc]
  · unfold listening; rw [hlc, hproj]
  · rw [List.any_append]
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [Entry.closeCall]
  · rw [List.any_append]
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [Entry.abortCall]
  · unfold connectionLive; rw [List.any_append, hproj]
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [Entry.openCall]

theorem rtt_specific_obs (a : Agreed) (tr : List (Entry Message)) (t r : Nat) :
    congestionNow (tr ++ [.rtt t r]) = congestionNow tr ∧
    inRecovery a (tr ++ [.rtt t r]) = inRecovery a tr ∧
    lastReductionOffset a (tr ++ [.rtt t r]) = lastReductionOffset a tr ∧
    reducedThisWindow a (tr ++ [.rtt t r]) = reducedThisWindow a tr := by
  have hlro : lastReductionOffset a (tr ++ [.rtt t r]) = lastReductionOffset a tr := by
    unfold lastReductionOffset; rw [prefixes_snoc, List.foldl_append]; rfl
  have hproj : proj (tr ++ [.rtt t r]) = proj tr := proj_snoc_none tr _ rfl
  have hsn : sentNew a (tr ++ [.rtt t r]) = sentNew a tr := by
    unfold sentNew; rw [prefixes_snoc, List.map_append, List.sum_append]; simp
  refine ⟨by unfold congestionNow; simp, by unfold inRecovery; rw [prefixes_snoc, List.foldl_append]; rfl,
    hlro, ?_⟩
  unfold reducedThisWindow; rw [hlro, hproj, hsn]

theorem report_specific_obs (a : Agreed) (tr : List (Entry Message)) (t : Nat) (rep : Report) :
    congestionNow (tr ++ [.report t rep]) = congestionNow tr ∧
    inRecovery a (tr ++ [.report t rep]) = inRecovery a tr ∧
    lastReductionOffset a (tr ++ [.report t rep]) = lastReductionOffset a tr ∧
    reducedThisWindow a (tr ++ [.report t rep]) = reducedThisWindow a tr := by
  have hlro : lastReductionOffset a (tr ++ [.report t rep]) = lastReductionOffset a tr := by
    unfold lastReductionOffset; rw [prefixes_snoc, List.foldl_append]; rfl
  have hproj : proj (tr ++ [.report t rep]) = proj tr := proj_snoc_none tr _ rfl
  have hsn : sentNew a (tr ++ [.report t rep]) = sentNew a tr := by
    unfold sentNew; rw [prefixes_snoc, List.map_append, List.sum_append]; simp
  refine ⟨by unfold congestionNow; simp, by unfold inRecovery; rw [prefixes_snoc, List.foldl_append]; rfl,
    hlro, ?_⟩
  unfold reducedThisWindow; rw [hlro, hproj, hsn]

theorem congestion_specific_obs (a : Agreed) (tr : List (Entry Message)) (t : Nat) (c : CongestionVars) :
    congestionNow (tr ++ [.congestion t c]) = some c ∧
    inRecovery a (tr ++ [.congestion t c]) = (inRecovery a tr || fastRetransmitRecord a tr) ∧
    lastReductionOffset a (tr ++ [.congestion t c]) =
      (match congestionNow tr with
       | some pc =>
         let strictDrop := decide (c.cwnd < pc.cwnd) && !isRecoveryDeflation a tr && congestionSignal a tr
         let floorEce := decide (c.cwnd ≤ c.smss) &&
           (match lastTrigger tr with
            | some (j, .received x _) =>
              x.d.action == .process && x.seg.header.flags.ece && ecnMayMark (proj (tr.take j)) &&
                (match lastReductionOffset a tr with
                 | some off => !(decide (ackedStreamOffset a (proj (tr.take j)) < off ∨
                     sentNew a (tr.take j) ≤ off))
                 | none => true)
            | some (_, .timerExpired _) => true
            | _ => false)
         if strictDrop || floorEce then some (sentNew a tr) else lastReductionOffset a tr
       | none => lastReductionOffset a tr) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold congestionNow; simp
  · unfold inRecovery; rw [prefixes_snoc, List.foldl_append]; rfl
  · unfold lastReductionOffset; rw [prefixes_snoc, List.foldl_append]; rfl

theorem reducedThisWindow_snoc_congestion_of_unchanged (a : Agreed) (tr : List (Entry Message))
    (t : Nat) (c : CongestionVars)
    (hunch : lastReductionOffset a (tr ++ [.congestion t c]) = lastReductionOffset a tr) :
    reducedThisWindow a (tr ++ [.congestion t c]) = reducedThisWindow a tr := by
  have hproj : proj (tr ++ [.congestion t c]) = proj tr := proj_snoc_none tr _ rfl
  have hsn : sentNew a (tr ++ [.congestion t c]) = sentNew a tr := by
    unfold sentNew; rw [prefixes_snoc, List.map_append, List.sum_append]; simp
  unfold reducedThisWindow; rw [hunch, hproj, hsn]

theorem reducedThisWindow_snoc_congestion_of_set (a : Agreed) (tr : List (Entry Message))
    (t : Nat) (c : CongestionVars)
    (hset : lastReductionOffset a (tr ++ [.congestion t c]) = some (sentNew a tr)) :
    reducedThisWindow a (tr ++ [.congestion t c]) = true := by
  have hsn : sentNew a (tr ++ [.congestion t c]) = sentNew a tr := by
    unfold sentNew; rw [prefixes_snoc, List.map_append, List.sum_append]; simp
  unfold reducedThisWindow; rw [hset, hsn]; simp

/-! ## `.lossDetected t y` observers -/

theorem lossDetected_obs (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry Message)) (reopened : Bool) (t : Nat) (y : UInt32) :
    proj (tr ++ [.lossDetected t y]) = proj tr ∧
    dupAcks a (tr ++ [.lossDetected t y]) = dupAcks a tr ∧
    inRecovery a (tr ++ [.lossDetected t y]) = inRecovery a tr ∧
    lossEpisode a (tr ++ [.lossDetected t y]) =
      (match (lossEpisode a tr).1 with
       | some _ => lossEpisode a tr
       | none =>
         let st := sndState a (proj tr)
         (some { recover := st.nxt, segments := outstandingSegments a tr,
                 flight := if st.iss.isSome then (st.nxt - st.una).toNat else 0 },
          (lossEpisode a tr).2)) ∧
    sackedBlocksSinceRto a (tr ++ [.lossDetected t y]) = sackedBlocksSinceRto a tr ∧
    congestionNow (tr ++ [.lossDetected t y]) = congestionNow tr ∧
    sendStream (tr ++ [.lossDetected t y]) = sendStream tr ∧
    written (tr ++ [.lossDetected t y]) = written tr ∧
    sentNew a (tr ++ [.lossDetected t y]) = sentNew a tr ∧
    receivedStream (tr ++ [.lossDetected t y]) = receivedStream tr ∧
    lastReductionOffset a (tr ++ [.lossDetected t y]) = some (sentNew a tr) ∧
    reducedThisWindow a (tr ++ [.lossDetected t y]) = true ∧
    nagleOn cfg (tr ++ [.lossDetected t y]) = nagleOn cfg tr ∧
    cubicOn (tr ++ [.lossDetected t y]) = cubicOn tr ∧
    r2Now cfg (tr ++ [.lossDetected t y]) = r2Now cfg tr ∧
    userTimeoutNow (tr ++ [.lossDetected t y]) = userTimeoutNow tr ∧
    keepAliveNow cfg (tr ++ [.lossDetected t y]) = keepAliveNow cfg tr ∧
    reportsOn cfg (tr ++ [.lossDetected t y]) = reportsOn cfg tr ∧
    diffservNow cfg (tr ++ [.lossDetected t y]) = diffservNow cfg tr ∧
    ttlNow cfg (tr ++ [.lossDetected t y]) = ttlNow cfg tr ∧
    openedPassively (tr ++ [.lossDetected t y]) = openedPassively tr ∧
    listening (tr ++ [.lossDetected t y]) = listening tr ∧
    (tr ++ [Entry.lossDetected t y]).any Entry.closeCall = tr.any Entry.closeCall ∧
    (tr ++ [Entry.lossDetected t y]).any Entry.abortCall = tr.any Entry.abortCall ∧
    connectionLive a (tr ++ [.lossDetected t y]) reopened = connectionLive a tr reopened := by
  have hproj : proj (tr ++ [.lossDetected t y]) = proj tr := proj_snoc_none tr _ rfl
  have hlc : ∀ {α : Type} (f : UserCall → Option α), lastCall (tr ++ [.lossDetected t y]) f = lastCall tr f :=
    fun f => lastCall_snoc_of_none tr _ f trivial
  have hss : sendStream (tr ++ [.lossDetected t y]) = sendStream tr := by
    unfold sendStream; rw [List.filterMap_append]; simp
  have hsn : sentNew a (tr ++ [.lossDetected t y]) = sentNew a tr := by
    unfold sentNew; rw [prefixes_snoc, List.map_append, List.sum_append]; simp
  have hlro : lastReductionOffset a (tr ++ [.lossDetected t y]) = some (sentNew a tr) := by
    unfold lastReductionOffset; rw [prefixes_snoc, List.foldl_append]; rfl
  refine ⟨hproj, ?_, ?_, ?_, ?_, ?_, hss, ?_, hsn, ?_, hlro, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold dupAcks; rw [prefixes_snoc, List.foldl_append]; rfl
  · unfold inRecovery; rw [prefixes_snoc, List.foldl_append]; rfl
  · unfold lossEpisode; rw [prefixes_snoc, List.foldl_append]; rfl
  · rw [sackedBlocksSinceRto_snoc]; rfl
  · unfold congestionNow; simp
  · unfold written; rw [hss]
  · unfold receivedStream; rw [List.filterMap_append]; simp
  · unfold reducedThisWindow; rw [hlro, hsn]; simp
  · simp only [nagleOn, settingsNow, hlc]
  · simp only [cubicOn, Settings.read, hlc]
  · simp only [r2Now, settingsNow, hlc]
  · simp only [userTimeoutNow, Settings.read, hlc]
  · simp only [keepAliveNow, settingsNow, hlc]
  · simp only [reportsOn, settingsNow, hlc]
  · simp only [diffservNow, settingsNow, hlc]
  · simp only [ttlNow, settingsNow, hlc]
  · unfold openedPassively; rw [hlc]
  · unfold listening; rw [hlc, hproj]
  · rw [List.any_append]; simp [Entry.closeCall]
  · rw [List.any_append]; simp [Entry.abortCall]
  · unfold connectionLive; rw [List.any_append, hproj]; simp [Entry.openCall]

theorem listens_snoc_lossDetected (l : List (Ev Message)) (t : Nat) (y : UInt32) :
    listens (l ++ [.entry (.lossDetected t y)]) = listens l := by
  unfold listens; rw [entries_snoc_entry, lastCall_snoc_of_none _ _ _ trivial]

/-! ## `rtoAfter`, `ackAllowance`, and `keepAlives` snoc lemmas on established rows -/

theorem rtoAfter_snoc_unchanged_est (p : RtoProfile) (a : Agreed)
    (tr : List (Entry Message)) (e : Entry Message)
    (hest : established a (proj tr) = true)
    (hkind : (match e with | .rtt _ _ | .rttCleared _ | .timerExpired _ => False | _ => True)) :
    rtoAfter p a (tr ++ [e]) = rtoAfter p a tr := by
  unfold rtoAfter
  rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  unfold rtoStep
  cases e <;> simp at hkind ⊢ <;> simp [hest]

theorem rtoAfter_snoc_rtt_est (p : RtoProfile) (a : Agreed)
    (tr : List (Entry Message)) (t r : Nat)
    (hest : established a (proj tr) = true) :
    let st := rtoAfter p a tr
    let v : Rat := r
    let (s, var) := match st.estimate with
      | none => (v, v / 2)
      | some (s0, v0) => ((1 - p.alpha) * s0 + p.alpha * v, (1 - p.beta) * v0 + p.beta * max (s0 - v) (v - s0))
    rtoAfter p a (tr ++ [.rtt t r]) =
      { st with estimate := some (s, var), rto := p.bound (s + max p.granularity (4 * var)), backoffs := 0 } := by
  dsimp only
  conv_lhs => unfold rtoAfter
  rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  change rtoStep p a (rtoAfter p a tr) (tr, .rtt t r) = _
  unfold rtoStep
  simp only [hest, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- A real eligible estimator observation preserves the endpoint history's
estimate containment and conservative timeout through one established sample. -/
theorem rtoAfter_snoc_rtt_observe (p : RtoProfile) (a : Agreed)
    (tr : List (Entry Message)) (t r : Nat) (cfg : RttSpec.Tcp.Config.Checked)
    (before after : RttSpec.FiniteTcp.State) (observation : RttSpec.Tcp.Sample)
    (established : established a (proj tr) = true)
    (alpha : p.alpha = 1 / 8) (beta : p.beta = 1 / 4)
    (granularity : p.granularity = (cfg.val.granularity : Rat))
    (floor : p.floor = (cfg.val.minimum : Rat))
    (cap : p.cap = cfg.val.maximum.map (fun n => (n : Rat)))
    (contains : RttSpec.Precision.ContainsEstimate before.estimate (rtoAfter p a tr).estimate)
    (short : before.shortSynTimeout = (rtoAfter p a tr).shortSyn)
    (eligible : observation.Eligible)
    (delta : observation.acknowledgedAt - observation.sentAt = r)
    (observed : after = RttSpec.FiniteTcp.observe cfg before observation)
    (horizon : (rtoAfter p a (tr ++ [.rtt t r])).rto ≤ (RttSpec.clockLimit : Rat)) :
    RttSpec.Precision.ContainsEstimate after.estimate (rtoAfter p a (tr ++ [.rtt t r])).estimate ∧
      after.shortSynTimeout = (rtoAfter p a (tr ++ [.rtt t r])).shortSyn ∧
      (rtoAfter p a (tr ++ [.rtt t r])).rto ≤ (after.rto : Rat) := by
  let exactBefore : RttSpec.Tcp.State := { estimate := (rtoAfter p a tr).estimate }
  let exactAfter := RttSpec.Tcp.measure cfg exactBefore r
  have history := rtoAfter_snoc_rtt_est p a tr t r established
  have estimates : (rtoAfter p a (tr ++ [.rtt t r])).estimate = exactAfter.estimate := by
    rw [history]
    dsimp only [exactAfter, exactBefore, RttSpec.Tcp.measure]
    cases h : (rtoAfter p a tr).estimate with
    | none => rfl
    | some pair =>
      rcases pair with ⟨mean, variation⟩
      simp only [alpha, beta]
      congr 2 <;> ring
  have retained := RttSpec.Precision.measure_contains cfg exactBefore before.estimate r contains
  have native : after = RttSpec.FiniteTcp.measure cfg before r := by
    simp only [observed, RttSpec.FiniteTcp.observe, eligible, ↓reduceIte, delta]
  have boundCompatible (duration : Rat) : p.bound duration = RttSpec.Tcp.bound cfg duration := by
    unfold RtoProfile.bound RttSpec.Tcp.bound
    rw [floor, cap]
    cases cfg.val.maximum <;> rfl
  obtain ⟨mean, variation, pair⟩ : ∃ mean variation, exactAfter.estimate = some (mean, variation) := by
    dsimp only [exactAfter, exactBefore, RttSpec.Tcp.measure]
    cases (rtoAfter p a tr).estimate <;> exact ⟨_, _, rfl⟩
  have historyTimeout : (rtoAfter p a (tr ++ [.rtt t r])).rto =
      RttSpec.Tcp.bound cfg (RttSpec.Tcp.rawRto cfg mean variation) := by
    have exactPair := estimates.trans pair
    rw [history] at exactPair ⊢
    cases h : (rtoAfter p a tr).estimate <;>
      simp only [h, Option.some.injEq, Prod.mk.injEq] at exactPair ⊢
    all_goals obtain ⟨rfl, rfl⟩ := exactPair
    all_goals rw [boundCompatible, granularity]
    all_goals rfl
  have contained : (RttSpec.Precision.update before.estimate r).Contains mean variation := by
    change RttSpec.Precision.ContainsEstimate
      (some (RttSpec.Precision.update before.estimate r)) exactAfter.estimate at retained
    rw [pair] at retained
    exact retained
  have conservative := RttSpec.Precision.timeout_conservative cfg
    (RttSpec.Precision.update before.estimate r) mean variation contained
  refine ⟨?_, ?_, ?_⟩
  · rw [estimates, native]
    exact retained
  · rw [native, history]
    exact short
  · rw [historyTimeout] at horizon ⊢
    rw [native]
    change RttSpec.Tcp.bound cfg (RttSpec.Tcp.rawRto cfg mean variation) ≤
      ((min RttSpec.clockLimit (RttSpec.Precision.timeout cfg
        (RttSpec.Precision.update before.estimate r)) : Nat) : Rat)
    rw [RttSpec.Precision.cast_min]
    exact le_min horizon conservative

#print axioms rtoAfter_snoc_rtt_observe

theorem rtoAfter_snoc_timerExpired_est (p : RtoProfile) (a : Agreed)
    (tr : List (Entry Message)) (t : Nat)
    (hest : established a (proj tr) = true)
    (hno_syn : awaitingSynAck a (proj tr) = false)
    (htimer : (earliestRtoPosition a tr).isSome = true)
    (hno_deferred_syn : (deferredRtoOrigin a tr).any (·.syn) = false) :
    let st := rtoAfter p a tr
    rtoAfter p a (tr ++ [.timerExpired t]) =
      { st with
        rto := (match p.cap with | none => 2 * st.rto | some c => min c (2 * st.rto))
        backoffs := st.backoffs + 1 } := by
  dsimp only
  conv_lhs => unfold rtoAfter
  rw [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  change rtoStep p a (rtoAfter p a tr) (tr, .timerExpired t) = _
  unfold rtoStep
  simp only [hest, hno_syn, htimer, hno_deferred_syn, Bool.not_true, Bool.and_false,
    Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem ackAllowance_and_keepAlives_snoc_received (a : Agreed) (p : List Event) (x : Rx)
    (hact : x.d.action = .process) :
    ackAllowance a (p ++ [.received x]) =
      (if (ackAllowance a p).2 then (1, false) else ((ackAllowance a p).1 + 1, false)) ∧
    keepAlivesUnanswered a (p ++ [.received x]) = 0 ∧
    lastKeepAliveTime a (p ++ [.received x]) = none := by
  refine ⟨?_, ?_, ?_⟩
  · unfold ackAllowance; rw [withPrefix_snoc, List.foldl_append]; rfl
  · unfold keepAlivesUnanswered; rw [withPrefix_snoc, List.foldl_append]; simp [hact]
  · unfold lastKeepAliveTime; rw [withPrefix_snoc, List.foldl_append]; simp [hact]

#print axioms cwndReduced_proto_obs
#print axioms ackAllowance_and_keepAlives_snoc_cwndReduced
#print axioms cwndReduced_endpoint_obs
#print axioms listens_snoc_cwndReduced
#print axioms nonWireReact_common_obs
#print axioms rtt_specific_obs
#print axioms report_specific_obs
#print axioms congestion_specific_obs
#print axioms reducedThisWindow_snoc_congestion_of_unchanged
#print axioms reducedThisWindow_snoc_congestion_of_set
#print axioms lossDetected_obs
#print axioms listens_snoc_lossDetected
#print axioms rtoAfter_snoc_unchanged_est
#print axioms rtoAfter_snoc_rtt_est
#print axioms rtoAfter_snoc_timerExpired_est
#print axioms ackAllowance_and_keepAlives_snoc_received

end TcpLayerTopDataProcBurstObs
