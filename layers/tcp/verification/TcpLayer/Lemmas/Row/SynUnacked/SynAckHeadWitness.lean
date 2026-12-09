import TcpProtoSpec.RetryAckOwedWitnesses
import TcpProtoSpec.SendStream
import TcpLayer.Lemmas.Row.SynUnacked.MemAppendSynced

/-! # The owed <SYN,ACK> reads do not survive an arbitrary suffix

`TcpLayerTopOpenGoReads.reads_synackHead` used to take any suffix `es` of the log after the
peer's SYN (`hp : inc'.proto = inc.proto ++ es`) and was proved by `head_append_synced`:
`(peerSyn p).isSome → SynAckHeadLog a p → SynAckHeadLog a (p ++ es)`. That statement is false
once a repeated passive <SYN> owes the <SYN,ACK> again (`passiveSynRetry`,
`demandedReply`). The run below is the first six events of
`TcpProtoSpec.RetryAckOwedWitnesses.run`, each correct after the ones before it:

1. the peer's <SYN> is taken and the <SYN,ACK> sent (`l2`): nothing is owed, the reads hold;
2. a segment outside the window arrives;
3. the peer repeats its <SYN> (`dupSyn`: `.replyAck`, `passiveSynRetry = true`): the
   <SYN,ACK> is owed again;
4. the user calls CLOSE and the <FIN,ACK> goes out, which leaves the <SYN,ACK> owed.

After it the <SYN,ACK> is owed with our FIN in the log, so `SynAckHeadLog.before_fin` fails.
`reads_synackHead` now takes one arrival that is no passive SYN retry, followed by
congestion reductions. -/

open TcpProtoSpec TcpProtoSpec.HandshakeRun TcpProtoSpec.RetryAckOwedWitnesses

namespace TcpLayerTopRowSynUnacked.SynAckHeadWitness

/-- The suffix: a segment outside the window, the peer's <SYN> again, CLOSE, our <FIN,ACK>. -/
def suffix : List Event :=
  [.received (outside 7 1001), .received dupSyn, .closeRequested 9, .sent finAck]

theorem log_eq : l2 ++ suffix = l6 := rfl

/-- The suffix holds a repeated passive <SYN> answered with an ACK. -/
theorem suffix_retry : Event.received dupSyn ∈ suffix ∧ dupSyn.d.action = .replyAck ∧
    passiveSynRetry peerAgreed l3 dupSyn = true :=
  ⟨by simp [suffix], rfl, by decide +kernel⟩

/-- Every event of the run is correct after the ones before it. -/
theorem suffix_events :
    ∀ pe ∈ withPrefix (l2 ++ suffix), EventOk peerNet peerConfig peerAgreed pe := by
  intro pe member
  rw [log_eq] at member
  have whole : run = l6 ++ [.received (outside 11 1001), .received text,
      .received (outside 13 1004), .sent (bare 14), .received (outside 15 1004),
      .sent (bare 16)] := by
    simp [run, l11, l10, l9, l8, l7]
  exact run_events pe (by rw [whole]; exact SendStream.withPrefix_append_mem member)

/-- Before the suffix the peer's SYN is in the log, nothing is owed and the reads hold. -/
theorem before : (peerSyn l2).isSome = true ∧ SynAckHeadLog peerAgreed l2 := by
  have owed2 : owedReplies peerAgreed l2 = [] := by decide +kernel
  have none : Reply.synAck ∉ owedReplies peerAgreed l2 := by
    rw [owed2]
    exact List.not_mem_nil
  exact ⟨by decide +kernel,
    { before_fin := fun member => absurd member none
      first_order := fun _ member => absurd member none }⟩

/-- After the suffix the <SYN,ACK> is owed with our FIN in the log. -/
theorem after : ¬ SynAckHeadLog peerAgreed (l2 ++ suffix) := by
  intro reads
  have fin := reads.before_fin (by rw [log_eq, owed6]; exact List.mem_singleton_self _)
  rw [log_eq] at fin
  exact absurd fin (by decide +kernel)

/-- The old text is false: the reads do not extend over every suffix after the peer's SYN. -/
theorem head_append_any_false :
    ¬ ∀ (a : Agreed) (p es : List Event), (peerSyn p).isSome = true →
      SynAckHeadLog a p → SynAckHeadLog a (p ++ es) :=
  fun all => after (all peerAgreed l2 suffix before.1 before.2)

#print axioms head_append_any_false

end TcpLayerTopRowSynUnacked.SynAckHeadWitness
