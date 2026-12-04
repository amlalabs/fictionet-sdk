import TcpProtoSpec.SendStream
import RfcFormTcpHost
import TcpLayer.Lemmas.Handshake.PreEstRxTrace.ValidTraceUntimedSnocRx
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Rfc.ValidTraceUntimedSnocReplyRst
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Trace.ConnRstAfter

open TcpProtoSpec
open TcpLayerTopHandshakePreEstRxTrace TcpLayerTopHandshakeSynRecvRstRfc

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvRstTrace

/-- The arrival (`.replyRst`) and the reset that answers it keep the protocol
log valid, whatever replies (`o`) were owed before the arrival. -/
theorem validTraceUntimed_connRst {Secret : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret) (net : Network) (tolPpm : Nat)
    (a : Agreed) (p : List Event) (x : Rx) (t : Nat) (stamp : Option UInt32) (held : UInt32 → Bool) (o : List Reply)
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
    (h0 : owedReplies a p = o)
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
      pe = (x.seg.header.dstPort, x.seg.header.srcPort))
    (hpl : rstLen stamp ≤ pathLimit ((cfgOf secret).pathVersion net.version) (p ++ [Event.received x]))
    (hoff : stamp.isSome = true → tsOkNow a (p ++ [Event.received x]) = false) :
    ValidTraceUntimed cfgOf secret net tolPpm a
      ((p ++ [Event.received x]) ++ [Event.sent (replyRstTx net x.seg t stamp held)]) := by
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
  exact validTraceUntimed_snoc_replyRst cfgOf secret net tolPpm a (p ++ [Event.received x]) x.seg t
    stamp held o [] hv1 ht1 hne1 hnrst1 (pendingAbort_snoc_rx a p x) hnla' hntw'
    (owedReplies_snoc_rx_replyRst a p x o h0 hact) hack hheld hports' hpl hoff

end TcpLayerTopHandshakeSynRecvRstTrace
