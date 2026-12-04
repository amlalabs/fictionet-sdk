import TcpLayer.Lemmas.Data.Rfc.Loss.Host
import TcpLayer.Lemmas.Data.Rfc.Tick
import TcpLayer.Lemmas.Data.Proc.Snd
import RttSpec
import TcpProtoSpec.Progress
import TcpLayer.Lemmas.Data.Proc.Burst.Obs.LastCall
/-! # TcpLayerTopDataProcBurstObs: protocol and endpoint observers for .cwndReduced -/

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerUser (prefixes_snoc)
open TcpLayerTopDataRfc TcpLayerTopDataRfcRx TcpLayerTopDataRfcReact
open TcpLayerTopDataRfcLoss TcpLayerTopDataRfcLossHost TcpLayerTopDataRfcTick
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataProcBurstObs
variable {Message : Type}

/-! ## Protocol-level observers for `.cwndReduced t` -/

/-- Protocol observations after appending a congestion-window reduction. -/
structure CwndReducedProtoObs (a : Agreed) (p : List Event) (t : Nat) : Prop where
  receive_state : receiveState a (p ++ [.cwndReduced t]) = receiveState a p
  peer_fin_seq : peerFinSeq a (p ++ [.cwndReduced t]) = peerFinSeq a p
  received_data : rcvdData a (p ++ [.cwndReduced t]) = rcvdData a p
  recv_octets : recvOctets a (p ++ [.cwndReduced t]) = recvOctets a p
  peer_octets : peerOctets a (p ++ [.cwndReduced t]) = peerOctets a p
  accepted_bytes : acceptedBytes a (p ++ [.cwndReduced t]) = acceptedBytes a p
  rcv_up_offset : rcvUpOffset a (p ++ [.cwndReduced t]) = rcvUpOffset a p
  timestamp_state : tsState a (p ++ [.cwndReduced t]) = tsState a p
  sent_acks : sentAcks a (p ++ [.cwndReduced t]) = sentAcks a p
  owed_replies : owedReplies a (p ++ [.cwndReduced t]) = owedReplies a p
  awaiting_rst_close : awaitingRstClose (p ++ [.cwndReduced t]) = awaitingRstClose p
  pending_abort : pendingAbort a (p ++ [.cwndReduced t]) = false
  peer_syns : peerSyns (p ++ [.cwndReduced t]) = peerSyns p
  crossing_syns : crossingSyns (p ++ [.cwndReduced t]) = crossingSyns p
  crossing_ack_seen : crossingAckSeen (p ++ [.cwndReduced t]) = crossingAckSeen p
  active_close : activeClose a (p ++ [.cwndReduced t]) = activeClose a p
  established : established a (p ++ [.cwndReduced t]) = established a p
  time_wait : timeWait a (p ++ [.cwndReduced t]) = timeWait a p
  closing : closing a (p ++ [.cwndReduced t]) = closing a p
  last_ack : lastAck a (p ++ [.cwndReduced t]) = lastAck a p
  our_fin_acked : ourFinAcked a (p ++ [.cwndReduced t]) = ourFinAcked a p
  ect_ever : ectEver (p ++ [.cwndReduced t]) = ectEver p
  ecn_may_mark : ecnMayMark (p ++ [.cwndReduced t]) = ecnMayMark p
  ece_on : eceOn (p ++ [.cwndReduced t]) = eceOn p
  cwr_pending : cwrPending a (p ++ [.cwndReduced t]) = true
  sent_before : (∀ y, sentBefore a (p ++ [.cwndReduced t]) y = sentBefore a p y)
  acked_stream_offset : ackedStreamOffset a (p ++ [.cwndReduced t]) = ackedStreamOffset a p

theorem cwndReduced_proto_obs (a : Agreed) (p : List Event) (t : Nat) :
    CwndReducedProtoObs a p t := by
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

#print axioms cwndReduced_proto_obs

#print axioms ackAllowance_and_keepAlives_snoc_cwndReduced

#print axioms cwndReduced_endpoint_obs

#print axioms listens_snoc_cwndReduced

end TcpLayerTopDataProcBurstObs
