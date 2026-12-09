import TcpProtoSpec.RetryAckOwedWitnesses

/-! # A sent segment that answers a held <SYN,ACK> with a bare ACK

`TcpLayerTopEmitSendHOwedReply.owed_of_ctx` used to conclude with three cases for the head of
the owed replies: the segment answers it (`ReplyOk`), or it is one of the two resets. A row
whose <SYN,ACK> retransmission is held by the R2 limit sends the acknowledgment it owes alone
(`plan_row`, `retransmission_allowed`), which `SendRules` allows as its fourth case
(`retryAckForm`). The ninth event of `TcpProtoSpec.RetryAckOwedWitnesses.run` is such a send,
correct after the events before it (`e9`): the <SYN,ACK> heads the owed replies, the segment
carries no SYN and no RST, so none of the three old cases holds, and the fourth does. -/

open TcpProtoSpec TcpProtoSpec.HandshakeRun TcpProtoSpec.RetryAckOwedWitnesses

namespace TcpLayerTopEmitSendHOwedReply.Witness

/-- The <SYN,ACK> heads the owed replies before the bare ACK of 1004 goes out. -/
theorem head : owedReplies peerAgreed l9 = [.synAck, .ack 1001, .ack 1004] := owed9

/-- The bare ACK is a correct send there. -/
theorem sent_ok : EventOk peerNet peerConfig peerAgreed (l9, .sent (bare 14)) := e9

/-- It does not answer the <SYN,ACK>, it is no reset, and it is the acknowledgment sent
while the <SYN,ACK> is held. -/
theorem bare_ack_is_fourth_case :
    ¬ ReplyOk peerAgreed l9 (bare 14).seg .synAck ∧
      (bare 14).seg.header.flags.rst = false ∧
      retryAckForm peerAgreed l9 (bare 14).seg (.synAck :: [.ack 1001, .ack 1004]) = true := by
  refine ⟨fun answered => ?_, by decide +kernel, by rw [← head]; exact retry9⟩
  have syn : (bare 14).seg.header.flags.syn = true := answered.1
  exact absurd syn (by decide +kernel)

#print axioms bare_ack_is_fourth_case

end TcpLayerTopEmitSendHOwedReply.Witness
