import TcpLayer.Lemmas.Data.EcnRefused
import TcpProtoSpec.Progress
import RfcFormTcpUniq
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Timers.Rto.Rfc.SynRetryHistoryAfterBackoff
import TcpLayer.Lemmas.Timers.UserTimeout.ReportSoundUserTimeoutAfterClose

/-! # Phase 4 (`TcpLayerTopTimersTickRtoRmiQuiet`): the protocol log after an RTO backoff

An RTO backoff (`TcpLayerTopTimersRtoRfc.rtoBackoffEntries`) adds at most one protocol
event, `.cwndReduced t` (RFC 3168 §6.1.2). `cwOpt cr t p` is the protocol log `p` with
that event when `cr` holds. Every protocol-log function that `RowMatchesInc` reads is
the same on `cwOpt cr t p` as on `p`, except `cwrPending`, which becomes `true` when
the event is there.
-/

open TcpProtoSpec
open TcpProtoSpec.Progress (Quiet)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersTickRtoRmiQuiet

/-- The protocol log `p`, with `.cwndReduced t` appended when `cr` holds. -/
def cwOpt : Bool → Nat → List Event → List Event
  | true, t, p => p ++ [.cwndReduced t]
  | false, _, p => p

theorem quiet_cwndReduced (t : Nat) : Quiet (.cwndReduced t) := ⟨rfl, rfl⟩

theorem proj_backoff {M : Type} (tr : List (Entry M)) (t : Nat)
    (cong : Option CongestionVars) (cr na rep : Bool) :
    proj (tr ++ TcpLayerTopTimersRtoRfc.rtoBackoffEntries t cong cr na rep) = cwOpt cr t (proj tr) := by
  rw [TcpLayerTopTimersRtoRfc.proj_rtoBackoffEntries]
  cases cr <;> rfl

section
variable (cr : Bool) (t : Nat) (p : List Event) (a : Agreed)

private theorem wp (e : Event) : withPrefix (p ++ [e]) = withPrefix p ++ [(p, e)] :=
  TcpLayerTopHandshakeReclaim.withPrefix_snoc p e

theorem txs_cw : txs (cwOpt cr t p) = txs p := by
  cases cr
  · rfl
  · exact TcpProtoSpec.Progress.txs_quiet (quiet_cwndReduced t) p

theorem rxs_cw : rxs (cwOpt cr t p) = rxs p := by
  cases cr
  · rfl
  · exact TcpProtoSpec.Progress.rxs_quiet (quiet_cwndReduced t) p

theorem peerSyn_cw : peerSyn (cwOpt cr t p) = peerSyn p := by
  cases cr
  · rfl
  · exact TcpProtoSpec.Progress.peerSyn_quiet (quiet_cwndReduced t) p

theorem ourSyns_cw : ourSyns (cwOpt cr t p) = ourSyns p := by
  cases cr
  · rfl
  · exact TcpProtoSpec.Progress.ourSyns_quiet (quiet_cwndReduced t) p

theorem peerSyns_cw : peerSyns (cwOpt cr t p) = peerSyns p := by
  cases cr
  · rfl
  · exact TcpProtoSpec.Progress.peerSyns_quiet (quiet_cwndReduced t) p

theorem sndState_cw : sndState a (cwOpt cr t p) = sndState a p := by
  cases cr
  · rfl
  · exact TcpProtoSpec.Progress.sndState_quiet (quiet_cwndReduced t) p a

theorem bytesSent_cw : bytesSent (cwOpt cr t p) = bytesSent p := by
  cases cr
  · rfl
  · exact TcpProtoSpec.Progress.bytesSent_quiet (quiet_cwndReduced t) p

theorem receiveState_cw : receiveState a (cwOpt cr t p) = receiveState a p := by
  cases cr
  · rfl
  · exact TcpProtoSpec.Progress.receiveState_quiet (quiet_cwndReduced t) p a

theorem ourFinSeq_cw : ourFinSeq (cwOpt cr t p) = ourFinSeq p := by
  cases cr
  · rfl
  · exact TcpProtoSpec.Progress.ourFinSeq_quiet (quiet_cwndReduced t) p

theorem peerFinSeq_cw : peerFinSeq a (cwOpt cr t p) = peerFinSeq a p := by
  cases cr
  · rfl
  · exact TcpProtoSpec.Progress.peerFinSeq_quiet (quiet_cwndReduced t) p a

theorem ourFinAcked_cw : ourFinAcked a (cwOpt cr t p) = ourFinAcked a p := by
  cases cr
  · rfl
  · exact TcpProtoSpec.Progress.ourFinAcked_quiet (quiet_cwndReduced t) p a

theorem lastAck_cw : lastAck a (cwOpt cr t p) = lastAck a p := by
  cases cr
  · rfl
  · exact TcpProtoSpec.Progress.lastAck_quiet (quiet_cwndReduced t) p a

theorem timeWait_cw : timeWait a (cwOpt cr t p) = timeWait a p := by
  cases cr
  · rfl
  · exact TcpProtoSpec.Progress.timeWait_quiet (quiet_cwndReduced t) p a

theorem closing_cw : closing a (cwOpt cr t p) = closing a p := by
  cases cr
  · rfl
  · show closing a (p ++ [Event.cwndReduced t]) = _
    have hq := quiet_cwndReduced t
    unfold closing
    rw [TcpProtoSpec.Progress.activeClose_quiet hq, TcpProtoSpec.Progress.peerFinSeq_quiet hq,
      TcpProtoSpec.Progress.ourFinAcked_quiet hq]

theorem established_cw : established a (cwOpt cr t p) = established a p := by
  unfold established; rw [peerSyn_cw, sndState_cw]

theorem phase_cw : phase a (cwOpt cr t p) = phase a p := by
  unfold phase; rw [established_cw, peerSyn_cw, ourFinSeq_cw, ourSyns_cw]

theorem passiveOpen_cw : passiveOpen (cwOpt cr t p) = passiveOpen p := by
  unfold passiveOpen; rw [peerSyn_cw]

theorem crossingSyns_cw : crossingSyns (cwOpt cr t p) = crossingSyns p := by
  unfold crossingSyns; rw [ourSyns_cw, rxs_cw]

theorem crossingOptionsSettled_cw : crossingOptionsSettled (cwOpt cr t p) = crossingOptionsSettled p := by
  cases cr
  · rfl
  · show crossingOptionsSettled (p ++ [Event.cwndReduced t]) = _
    have hq := quiet_cwndReduced t
    unfold crossingOptionsSettled
    rw [TcpProtoSpec.Progress.crossingAckSeen_quiet hq, TcpProtoSpec.Progress.ourSyns_quiet hq,
      TcpProtoSpec.Progress.peerSyns_quiet hq]

theorem ectEver_cw : ectEver (cwOpt cr t p) = ectEver p := by
  unfold ectEver; rw [txs_cw]

theorem ecnMayMark_cw : ecnMayMark (cwOpt cr t p) = ecnMayMark p := by
  cases cr
  · rfl
  · exact TcpLayerEcnRefused.ecnMayMark_quiet (quiet_cwndReduced t)

theorem ecnRefused_cw : ecnRefused (cwOpt cr t p) = ecnRefused p := by
  cases cr
  · rfl
  · exact TcpLayerEcnRefused.ecnRefused_quiet (quiet_cwndReduced t)

theorem ecnRequired_cw : ecnRequired (cwOpt cr t p) = ecnRequired p := by
  cases cr
  · rfl
  · exact TcpLayerEcnRefused.ecnRequired_quiet (quiet_cwndReduced t)

theorem eceOn_cw : eceOn (cwOpt cr t p) = eceOn p := by
  unfold eceOn; rw [rxs_cw]

theorem peerAckWindow_cw : peerAckWindow a (cwOpt cr t p) = peerAckWindow a p := by
  unfold peerAckWindow; rw [sndState_cw]

theorem earliestOutstanding_cw : earliestOutstanding a (cwOpt cr t p) = earliestOutstanding a p := by
  unfold earliestOutstanding; rw [sndState_cw]

theorem probesAnswered_cw : probesAnswered a (cwOpt cr t p) = probesAnswered a p := by
  cases cr
  · rfl
  · exact TcpLayerTopTimersUserTimeout.probesAnswered_snoc_nonTxRx a p (.cwndReduced t)
      (fun _ h => by cases h) (fun _ h => by cases h)

theorem ended_cw : ended (cwOpt cr t p) = ended p := by
  cases cr
  · rfl
  · unfold ended
    change (withPrefix (p ++ [.cwndReduced t])).any _ = _
    rw [wp, List.any_append]; simp

theorem awaitingRstClose_cw : awaitingRstClose (cwOpt cr t p) = awaitingRstClose p := by
  cases cr
  · rfl
  · unfold awaitingRstClose lastRxTx
    show (match ((p ++ [Event.cwndReduced t]).filter _).getLast? with
      | some (.received r) => r.d.action == RxAction.rstClose | _ => false) = _
    rw [List.filter_append]; simp; rfl

theorem pendingAbort_cr : pendingAbort a (p ++ [Event.cwndReduced t]) = false := by
  unfold pendingAbort; simp

theorem pendingAbort_cw (h : pendingAbort a p = false) : pendingAbort a (cwOpt cr t p) = false := by
  cases cr
  · exact h
  · exact pendingAbort_cr t p a

theorem owedReplies_cw : owedReplies a (cwOpt cr t p) = owedReplies a p := by
  cases cr
  · rfl
  · unfold owedReplies
    change (withPrefix (p ++ [.cwndReduced t])).foldl (owedStep a) [] = _
    rw [wp, List.foldl_append]; rfl

theorem sentAcks_cw : sentAcks a (cwOpt cr t p) = sentAcks a p := by
  cases cr
  · rfl
  · unfold sentAcks
    change (withPrefix (p ++ [.cwndReduced t])).foldl _ [] = _
    rw [wp, List.foldl_append]; rfl

theorem rcvUpOffset_cw : rcvUpOffset a (cwOpt cr t p) = rcvUpOffset a p := by
  cases cr
  · rfl
  · unfold rcvUpOffset
    change (withPrefix (p ++ [.cwndReduced t])).foldl _ none = _
    rw [wp, List.foldl_append]; rfl

theorem tsState_cw : tsState a (cwOpt cr t p) = tsState a p := by
  cases cr
  · rfl
  · unfold tsState
    change (withPrefix (p ++ [.cwndReduced t])).foldl (tsStep a) none = _
    rw [wp, List.foldl_append]; rfl

theorem keepAlivesUnanswered_cw : keepAlivesUnanswered a (cwOpt cr t p) = keepAlivesUnanswered a p := by
  cases cr
  · rfl
  · unfold keepAlivesUnanswered
    change (withPrefix (p ++ [.cwndReduced t])).foldl _ 0 = _
    rw [wp, List.foldl_append]; rfl

theorem lastKeepAliveTime_cw : lastKeepAliveTime a (cwOpt cr t p) = lastKeepAliveTime a p := by
  cases cr
  · rfl
  · unfold lastKeepAliveTime
    change (withPrefix (p ++ [.cwndReduced t])).foldl _ none = _
    rw [wp, List.foldl_append]; rfl

theorem ackAllowance_cw : ackAllowance a (cwOpt cr t p) = ackAllowance a p := by
  cases cr
  · rfl
  · unfold ackAllowance
    change (withPrefix (p ++ [.cwndReduced t])).foldl _ (0, false) = _
    rw [wp, List.foldl_append]; rfl

theorem sentBefore_cw (y : UInt32) : sentBefore a (cwOpt cr t p) y = sentBefore a p y := by
  cases cr
  · rfl
  · unfold sentBefore sentOctets
    change ((withPrefix (p ++ [.cwndReduced t])).foldl _ []).any _ = _
    rw [wp, List.foldl_append]; rfl

theorem ackedStreamOffset_cw : ackedStreamOffset a (cwOpt cr t p) = ackedStreamOffset a p := by
  cases cr
  · rfl
  · unfold ackedStreamOffset
    change (withPrefix (p ++ [.cwndReduced t])).foldl _ 0 = _
    rw [wp, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize (withPrefix p).foldl _ 0 = acc
    have hstep : sndStep a (sndState a p) (p, .cwndReduced t) = sndState a p := rfl
    simp only [hstep, TcpProtoSpec.HostCalls.Uniq.lt32_irrefl, Bool.and_false, Bool.false_eq_true,
      ↓reduceIte]

theorem rcvdData_cw : rcvdData a (cwOpt cr t p) = rcvdData a p := by
  cases cr
  · rfl
  · unfold rcvdData
    change ((withPrefix (p ++ [.cwndReduced t])).map _).sum = _
    rw [wp, List.map_append, List.sum_append]; simp

theorem recvOctets_cw : recvOctets a (cwOpt cr t p) = recvOctets a p := by
  cases cr
  · rfl
  · unfold recvOctets
    change (withPrefix (p ++ [.cwndReduced t])).foldl (recvOctetStep a) _ = _
    rw [wp, List.foldl_append]; rfl

theorem peerOctets_cw : peerOctets a (cwOpt cr t p) = peerOctets a p := by
  unfold peerOctets; rw [recvOctets_cw]

theorem acceptedBytes_cw : acceptedBytes a (cwOpt cr t p) = acceptedBytes a p := by
  cases cr
  · rfl
  · unfold acceptedBytes
    change ((withPrefix (p ++ [Event.cwndReduced t])).foldl _ (0, [])).2 = _
    rw [wp, List.foldl_append]; rfl

theorem cwrPending_cr : cwrPending a (p ++ [.cwndReduced t]) = true := by
  unfold cwrPending
  rw [wp, List.foldl_append]; rfl

theorem cwrPending_cw_false : cwrPending a (cwOpt false t p) = cwrPending a p := rfl

theorem mem_cw {e : Event} (h : e ∈ cwOpt cr t p) : e ∈ p ∨ e = Event.cwndReduced t := by
  cases cr
  · exact Or.inl h
  · rcases List.mem_append.mp h with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (List.mem_singleton.mp h1)

end

#print axioms proj_backoff
#print axioms closing_cw
#print axioms phase_cw
#print axioms ackedStreamOffset_cw
#print axioms cwrPending_cr

end TcpLayerTopTimersTickRtoRmiQuiet
