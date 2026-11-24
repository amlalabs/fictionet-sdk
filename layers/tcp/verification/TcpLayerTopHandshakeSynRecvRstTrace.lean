import TcpLayerTopHandshakePreEstRxTrace
import TcpLayerTopHandshakeSynRecvRstRfc

/-! # A bad ACK and its reset, as the protocol log of `connRstOwe`

`CallsEv.connRstOwe t nm pair x m tx more` puts two events in the record's
log: the arrival `x` (`RxAction.replyRst`, RFC 9293 §3.10.7.3 / §3.10.7.4:
"If the segment acknowledgment is not acceptable, form a reset segment
<SEQ=SEG.ACK><CTL=RST> and send it") and the reset `tx` that answers it.
With no reply owed before the arrival, the arrival owes exactly `.rst SEG`
and the reset answers it:

* `owedReplies_snoc_rx_replyRst`: `owedReplies` after the arrival is `[.rst x.seg]`.
* `validTraceUntimed_connRst`: `ValidTraceUntimed` across both events.
* `connRst_after`: after both events no reply is owed, the log has not ended,
  no reset is pending, no ABORT reset is pending, and `SND` is unchanged.
-/

open TcpProtoSpec
open TcpLayerTopHandshakePreEstRxTrace TcpLayerTopHandshakeSynRecvRstRfc

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvRstTrace

theorem owedReplies_snoc_rx_replyRst (a : Agreed) (p : List Event) (x : Rx)
    (h0 : owedReplies a p = []) (hact : x.d.action = .replyRst) :
    owedReplies a (p ++ [Event.received x]) = [.rst x.seg] := by
  rw [owedReplies_snoc_rx, h0]
  simp [owedStep, demandedReply, hact]

theorem awaitingRstClose_snoc_sent (p : List Event) (tx : Tx) :
    awaitingRstClose (p ++ [.sent tx]) = false := by
  unfold awaitingRstClose lastRxTx
  rw [List.filter_append]
  simp [List.getLast?_append_of_ne_nil]

/-- The arrival (`.replyRst`) and the reset that answers it keep the protocol
log valid, when no reply was owed before the arrival. -/
theorem validTraceUntimed_connRst {Secret : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret) (net : Network) (tolPpm : Nat)
    (a : Agreed) (p : List Event) (x : Rx) (t : Nat) (held : UInt32 → Bool)
    (hvu : ValidTraceUntimed cfgOf secret net tolPpm a p)
    (ht : ∀ ev ∈ p, ev.time ≤ x.t)
    (hxt : x.t ≤ t)
    (hne : ended p = false)
    (hnrst : awaitingRstClose p = false)
    (hnpab : pendingAbort a p = false)
    (hnla : lastAck a p = false)
    (hntw : timeWait a p = false)
    (hports : ConnectionPortsOk (p ++ [Event.received x]))
    (hcap : ∀ cap, (cfgOf secret).maxSndWndCap = some cap →
      (sndState a (p ++ [Event.received x])).maxWnd ≤ cap)
    (hag : AgreedOk net.version (cfgOf secret).rcvShiftWanted (p ++ [Event.received x]) a)
    (hrecv : RecvOk net (cfgOf secret) a p x)
    (h0 : owedReplies a p = [])
    (hact : x.d.action = .replyRst)
    (hack : x.seg.header.flags.ack = true)
    (hnla' : ¬ (lastAck a (p ++ [Event.received x]) = true ∧ ourFinAcked a (p ++ [Event.received x]) = true))
    (hntw' : ¬ (timeWait a (p ++ [Event.received x]) = true ∧
      twAnchor a (p ++ [Event.received x]) + 2 * mslMs ≤ t))
    (hheld : ∀ y, held y = true →
      ∃ q, receiveState a (p ++ [Event.received x]) = some q ∧ y ∈ q.queued ∧ q.fin ≠ some y)
    (hports' : ∀ pe ∈ (p ++ [Event.received x]).filterMap (fun ev => match ev with
        | .sent x => some (x.seg.header.srcPort, x.seg.header.dstPort)
        | .received x => some (x.seg.header.dstPort, x.seg.header.srcPort)
        | _ => none),
      pe = (x.seg.header.dstPort, x.seg.header.srcPort)) :
    ValidTraceUntimed cfgOf secret net tolPpm a
      ((p ++ [Event.received x]) ++ [Event.sent (replyRstTx net x.seg t held)]) := by
  have hv1 := validTraceUntimed_snoc_rx cfgOf secret net tolPpm a p x hvu ht hne hnrst hnpab hnla
    hntw hports hcap hag hrecv
  have hne1 : ended (p ++ [Event.received x]) = false := by
    rw [ended_snoc_rx, hne, hact]; rfl
  have hnrst1 : awaitingRstClose (p ++ [Event.received x]) = false := by
    rw [awaitingRstClose_snoc_rx, hact]; rfl
  have ht1 : ∀ ev ∈ p ++ [Event.received x], ev.time ≤ t := by
    intro ev hev
    rw [List.mem_append, List.mem_singleton] at hev
    rcases hev with h | rfl
    · exact Nat.le_trans (ht ev h) hxt
    · exact hxt
  exact validTraceUntimed_snoc_replyRst cfgOf secret net tolPpm a (p ++ [Event.received x]) x.seg t held []
    hv1 ht1 hne1 hnrst1 (pendingAbort_snoc_rx a p x) hnla' hntw'
    (owedReplies_snoc_rx_replyRst a p x h0 hact) hack hheld hports'

/-- After the arrival and its reset: no reply owed, not ended, no reset or
ABORT reset pending, `SND` as before the arrival's own `sndState` step. -/
theorem connRst_after (net : Network) (a : Agreed) (p : List Event) (x : Rx) (t : Nat)
    (held : UInt32 → Bool) (h0 : owedReplies a p = []) (hact : x.d.action = .replyRst)
    (hack : x.seg.header.flags.ack = true) (hne : ended p = false) :
    let p' := (p ++ [Event.received x]) ++ [Event.sent (replyRstTx net x.seg t held)]
    owedReplies a p' = [] ∧ ended p' = false ∧ awaitingRstClose p' = false ∧
    pendingAbort a p' = false ∧
    sndState a p' = sndState a (p ++ [Event.received x]) := by
  intro p'
  have hne1 : ended (p ++ [Event.received x]) = false := by
    rw [ended_snoc_rx, hne, hact]; rfl
  have hnrst1 : awaitingRstClose (p ++ [Event.received x]) = false := by
    rw [awaitingRstClose_snoc_rx, hact]; rfl
  have howed1 := owedReplies_snoc_rx_replyRst a p x h0 hact
  refine ⟨owedReplies_snoc_replyRst net x.seg t held a _ [] howed1,
    ended_snoc_replyRst net x.seg t held _ hne1 hnrst1, ?_,
    pendingAbort_snoc_replyRst net x.seg t held a _ [] howed1 hack,
    sndState_snoc_replyRst net x.seg t held a _⟩
  exact awaitingRstClose_snoc_sent _ _

end TcpLayerTopHandshakeSynRecvRstTrace
