import TcpLayer.Lemmas.Data.EcnRefused
import RttSpec
import TcpProtoSpec.Progress
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Data.Rfc.Loss.Host.RecReadsSnocLastCwndReduced
import TcpLayer.Lemmas.Data.Rfc.Loss.ValidTraceUntimedSnocCwndReduced
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopDataRfc TcpLayerTopDataRfcRx
open TcpLayerTopDataRfcLoss TcpLayerTopDataRfcLossHost
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataProcBurstObs
variable {Message : Type}

/-! # TcpLayerTopDataProcBurstObs: protocol and endpoint observers for .cwndReduced -/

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
  have hecn : ecnMayMark (p ++ [.cwndReduced t]) = ecnMayMark p :=
    TcpLayerEcnRefused.ecnMayMark_quiet ⟨rfl, rfl⟩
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

/-- A `cwndReduced` event keeps the delayed-ACK credit, and the count and time of the
unanswered keep-alives (read on the endpoint log). -/
theorem ackAllowance_and_keepAlives_snoc_cwndReduced (a : Agreed) (p : List Event) (t : Nat) :
    ackAllowance a (p ++ [.cwndReduced t]) = ackAllowance a p ∧
    ∀ {M : Type} (tr : List (Entry M)),
      keepAlivesUnanswered a (tr ++ [.wire (.cwndReduced t)]) = keepAlivesUnanswered a tr ∧
      lastKeepAliveTime a (tr ++ [.wire (.cwndReduced t)]) = lastKeepAliveTime a tr := by
  refine ⟨?_, fun tr => ⟨?_, ?_⟩⟩
  · unfold ackAllowance; rw [withPrefix_snoc, List.foldl_append]; rfl
  · unfold keepAlivesUnanswered; rw [prefixes_append_singleton, List.foldl_append]; rfl
  · unfold lastKeepAliveTime; rw [prefixes_append_singleton, List.foldl_append]; rfl

#print axioms cwndReduced_proto_obs

#print axioms ackAllowance_and_keepAlives_snoc_cwndReduced

end TcpLayerTopDataProcBurstObs
