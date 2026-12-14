import TcpProtoSpec.SendStream
import RfcFormTcpHost
import RfcFormTcpHost.Facts4
import TcpLayer.Lemmas.Handshake.PreEstRxTrace.ValidTraceUntimedSnocRx
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Rfc.ValidTraceUntimedSnocReplyRst

open TcpProtoSpec
open TcpLayerTopHandshakePreEstRxTrace TcpLayerTopHandshakeSynRecvRstRfc

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvRstTrace

/-! # A bad ACK and its reset, as the protocol log of `connRstOwe`

`CallsEv.connRstOwe t nm pair x m tx more` puts two events in the record's
log: the arrival `x` (`RxAction.replyRst`, RFC 9293 §3.10.7.3 / §3.10.7.4:
"If the segment acknowledgment is not acceptable, form a reset segment
<SEQ=SEG.ACK><CTL=RST> and send it") and the reset `tx` that answers it.
The arrival owes `.rst SEG` behind the replies already owed (`o`, none of
them a reset), and the reset answers it, leaving `o` owed in order:

* `owedReplies_snoc_rx_replyRst`: `owedReplies` after the arrival is `o ++ [.rst x.seg]`.
* `validTraceUntimed_connRst`: `ValidTraceUntimed` across both events.
* `connRst_after`: after both events `o` is owed, the log has not ended,
  no reset is pending, no ABORT reset is pending, and `SND` is unchanged.
-/

theorem owedReplies_snoc_rx_replyRst (a : Agreed) (p : List Event) (x : Rx) (o : List Reply)
    (h0 : owedReplies a p = o) (hact : x.d.action = .replyRst) :
    owedReplies a (p ++ [Event.received x]) = o ++ [.rst x.seg] := by
  rw [owedReplies_snoc_rx, h0]
  simp [owedStep, demandedReply, hact, settleOwed_of_not_process, queueDemand_ordinary]

theorem awaitingRstClose_snoc_sent (p : List Event) (tx : Tx) :
    awaitingRstClose (p ++ [.sent tx]) = false := by
  unfold awaitingRstClose lastRxTx
  rw [List.filter_append]
  simp [List.getLast?_append_of_ne_nil]

/-- After the arrival and its reset `rstTx` (either form): the replies owed before the arrival
(`o`, none of them a reset) are owed again, the log has not ended, no reset
or ABORT reset is pending, and `SND` is as after the arrival. -/
theorem connRst_after_rstTx (net : Network) (a : Agreed) (p : List Event) (x : Rx) (t : Nat)
    (stamp : Option UInt32) (held : UInt32 → Bool) (o : List Reply) (h0 : owedReplies a p = o)
    (hno : ∀ q, Reply.rst q ∉ o) (hact : x.d.action = .replyRst)
    (hne : ended p = false) (tsval : UInt32 := 0) :
    let p' := (p ++ [Event.received x]) ++ [Event.sent (rstTx net x.seg t stamp held (tsval := tsval))]
    owedReplies a p' = o ∧ ended p' = false ∧ awaitingRstClose p' = false ∧
    pendingAbort a p' = false ∧
    sndState a p' = sndState a (p ++ [Event.received x]) := by
  intro p'
  have hne1 : ended (p ++ [Event.received x]) = false := by
    rw [ended_snoc_rx, hne, hact]; rfl
  have hnrst1 : awaitingRstClose (p ++ [Event.received x]) = false := by
    rw [awaitingRstClose_snoc_rx, hact]; rfl
  have howed1 := owedReplies_snoc_rx_replyRst a p x o h0 hact
  have howed1' : owedReplies a (p ++ [Event.received x]) = o ++ Reply.rst x.seg :: [] := howed1
  have hfin := owedReplies_snoc_rstTx net x.seg t stamp held (tsval := tsval) a _ o [] howed1' hno
  rw [List.append_nil] at hfin
  refine ⟨hfin, ended_snoc_rstTx net x.seg t stamp held (tsval := tsval) _ hne1 hnrst1, ?_,
    pendingAbort_snoc_rstTx net x.seg t stamp held (tsval := tsval) a _ o [] howed1',
    sndState_snoc_rstTx net x.seg t stamp held (tsval := tsval) a _⟩
  exact awaitingRstClose_snoc_sent _ _

/-- After the arrival and its reset: the replies owed before the arrival
(`o`, none of them a reset) are owed again, the log has not ended, no reset
or ABORT reset is pending, and `SND` is as after the arrival. -/
theorem connRst_after (net : Network) (a : Agreed) (p : List Event) (x : Rx) (t : Nat)
    (stamp : Option UInt32) (held : UInt32 → Bool) (o : List Reply) (h0 : owedReplies a p = o)
    (hno : ∀ q, Reply.rst q ∉ o) (hact : x.d.action = .replyRst)
    (hack : x.seg.header.flags.ack = true) (hne : ended p = false) (tsval : UInt32 := 0) :
    let p' := (p ++ [Event.received x]) ++
      [Event.sent (replyRstTx net x.seg t stamp held (tsval := tsval))]
    owedReplies a p' = o ∧ ended p' = false ∧ awaitingRstClose p' = false ∧
    pendingAbort a p' = false ∧
    sndState a p' = sndState a (p ++ [Event.received x]) := by
  rw [← rstTx_of_ack net x.seg t stamp held hack tsval]
  exact connRst_after_rstTx net a p x t stamp held o h0 hno hact hne tsval

end TcpLayerTopHandshakeSynRecvRstTrace
