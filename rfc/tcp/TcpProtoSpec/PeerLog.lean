import TcpProtoSpec.HandshakeRun
import TcpProtoSpec.EndpointSatisfiable

/-!
# The other end of the satisfiable connection

`Satisfiable.conn` is the log of the active side, 10.0.0.1 port 12345.
Here is the log of its peer, 10.0.0.2 port 80, taking every segment the
active side sent and sending every segment the active side took, octet for
octet: it opens passively (LISTEN), takes "hello", sends "world!", takes the
active side's FIN in ESTABLISHED (CLOSE-WAIT), sends its own FIN (LAST-ACK)
and deletes the connection when that FIN is acknowledged (RFC 9293 §3.10.7.4,
"LAST-ACK STATE ... If our FIN is now acknowledged, delete the TCB, enter
the CLOSED state, and return"). The log is correct and finished
(`peerConn_finished`), and it does real work (`peerConn_does_work`).

Each segment is taken no earlier than it was sent: the times of the two logs
are on one clock.
-/

namespace TcpProtoSpec.PeerLog

open TcpProtoSpec TcpProtoSpec.Decide TcpProtoSpec.Satisfiable TcpProtoSpec.HandshakeRun

/-- A segment the active side sent, as the peer takes it at `t`, with
RCV.NXT `rcvNxt` before it. -/
def taken (t : Nat) (x : Tx) (rcvNxt : UInt32) : Rx :=
  { t := t, bytes := x.bytes, arrival := { segment := x.seg },
    d := { rcvNxt := rcvNxt, rcvWnd := 65535, inWindow := true, tsVal := none,
           invalidate := false, verdict := .accept, action := .process, ceHonored := false } }

/-- A segment the active side took, as the peer sends it at `t`. -/
def sending (t : Nat) (x : Rx) : Tx :=
  { t := t, bytes := x.bytes, seg := x.seg, ect := false, loc := loc }

def helloTaken : Rx := taken 12 hello 1001
def helloAckSent : Tx := sending 20 helloAcked
def worldSent : Tx := sending 21 world
def worldAckTaken : Rx := taken 23 worldAck 1006
def finTaken : Rx := taken 31 ourFin 1006
def finAckSent : Tx := sending 40 finAcked
def peerFinSent : Tx := sending 50 peerFin
def lastAckTaken : Rx := taken 52 peerFinAck 1007

/-- The peer's log. -/
def peerConn : List Event :=
  [.received synTaken, .sent synAckSent, .received helloTaken, .sent helloAckSent, .sent worldSent,
   .received worldAckTaken, .received finTaken, .sent finAckSent, .sent peerFinSent,
   .received lastAckTaken, .closed 52 .finished]

/-! ## Each entry meets the rules after the ones before it -/

theorem p0 : EventOk peerNet peerConfig peerAgreed ([], .received synTaken) := b0

theorem p1 : EventOk peerNet peerConfig peerAgreed (peerConn.take 1, .sent synAckSent) := b1

theorem p2 : EventOk peerNet peerConfig peerAgreed (peerConn.take 2, .received helloTaken) := by
  event_rules []

theorem p3 : EventOk peerNet peerConfig peerAgreed (peerConn.take 3, .sent helloAckSent) := by
  have h1 : helloAckSent.loc.held = fun _ => false := rfl
  have h2 : helloAckSent.seg.sackValues = [] := rfl
  have h3 : helloAckSent.seg.tsValues = [] := rfl
  have h4 : owedReplies peerAgreed (peerConn.take 3) = [] := by decide +kernel
  event_rules [h1, h2, h3, h4]

theorem p4 : EventOk peerNet peerConfig peerAgreed (peerConn.take 4, .sent worldSent) := by
  have h1 : worldSent.loc.held = fun _ => false := rfl
  have h2 : worldSent.seg.sackValues = [] := rfl
  have h3 : worldSent.seg.tsValues = [] := rfl
  have h4 : owedReplies peerAgreed (peerConn.take 4) = [] := by decide +kernel
  event_rules [h1, h2, h3, h4]

theorem p5 : EventOk peerNet peerConfig peerAgreed (peerConn.take 5, .received worldAckTaken) := by
  event_rules []

theorem p6 : EventOk peerNet peerConfig peerAgreed (peerConn.take 6, .received finTaken) := by
  event_rules []

theorem p7 : EventOk peerNet peerConfig peerAgreed (peerConn.take 7, .sent finAckSent) := by
  have h1 : finAckSent.loc.held = fun _ => false := rfl
  have h2 : finAckSent.seg.sackValues = [] := rfl
  have h3 : finAckSent.seg.tsValues = [] := rfl
  have h4 : owedReplies peerAgreed (peerConn.take 7) = [] := by decide +kernel
  event_rules [h1, h2, h3, h4]

theorem p8 : EventOk peerNet peerConfig peerAgreed (peerConn.take 8, .sent peerFinSent) := by
  have h1 : peerFinSent.loc.held = fun _ => false := rfl
  have h2 : peerFinSent.seg.sackValues = [] := rfl
  have h3 : peerFinSent.seg.tsValues = [] := rfl
  have h4 : owedReplies peerAgreed (peerConn.take 8) = [] := by decide +kernel
  event_rules [h1, h2, h3, h4]

theorem p9 : EventOk peerNet peerConfig peerAgreed (peerConn.take 9, .received lastAckTaken) := by
  event_rules []

theorem p10 : EventOk peerNet peerConfig peerAgreed (peerConn.take 10, .closed 52 .finished) := by
  event_rules []

theorem peerConn_withPrefix : withPrefix peerConn =
    [([], .received synTaken), (peerConn.take 1, .sent synAckSent), (peerConn.take 2, .received helloTaken),
     (peerConn.take 3, .sent helloAckSent), (peerConn.take 4, .sent worldSent),
     (peerConn.take 5, .received worldAckTaken), (peerConn.take 6, .received finTaken),
     (peerConn.take 7, .sent finAckSent), (peerConn.take 8, .sent peerFinSent),
     (peerConn.take 9, .received lastAckTaken), (peerConn.take 10, .closed 52 .finished)] := rfl

/-! ## The peer's log is a correct, finished log -/

theorem peerConn_valid : ValidTrace peerCfgOf 0 peerNet 0 peerAgreed peerConn := by
  unfold ValidTrace
  rw [peerCfgOf_zero]
  refine ⟨by unfold ConnectionPortsOk; decide +kernel, by decide, by decide, by decide, by decide, by decide,
    by decide +kernel, ?_, fun _ => ⟨isnClockOk_exact _, peerKeyed⟩, ?_, ?_, ?_⟩
  · intro h
    exact absurd h (by decide +kernel)
  · apply ackDeadlinesOk_of_acked
    decide +kernel
  · apply ackCountOk_of_bounded
    decide +kernel
  · rw [peerConn_withPrefix]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩

/-- **The passive side's whole connection** meets every MUST rule and
finishes with nothing owed. -/
theorem peerConn_finished : ValidFinishedTrace peerCfgOf 0 peerNet 0 peerAgreed peerConn := by
  refine ⟨peerConn_valid, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩
  apply finishedAcks_of_acked
  decide +kernel

/-- The log does real work: the handshake completed, the active side's five
octets and FIN were taken (RCV.NXT from 1001 to 1007), this side's six octets
and FIN were acknowledged (SND.UNA from 5000 to 5008), and the connection
was deleted in LAST-ACK. -/
theorem peerConn_does_work :
    established peerAgreed (peerConn.take 4) = true ∧
    (receiveState peerAgreed (peerConn.take 1)).map (·.next) = some 1001 ∧
    (receiveState peerAgreed peerConn).map (·.next) = some 1007 ∧
    (sndState peerAgreed peerConn).iss = some 5000 ∧ (sndState peerAgreed peerConn).una = 5008 ∧
    (txs peerConn).map (·.seg.data.length) = [0, 0, 6, 0, 0] ∧
    (rxs peerConn).map (·.seg.data.length) = [0, 5, 0, 0, 0] ∧
    lastAck peerAgreed (peerConn.take 9) = true ∧ ended peerConn = true := by
  decide +kernel

/-- The two logs carry the same segments: every segment the peer took is one
the active side sent, at the same or a later time, and every segment the
active side took is one the peer sent, at the same or a later time; and each
side took every segment the other sent. -/
theorem peerConn_matches :
    (∀ y ∈ rxs peerConn, ∃ x ∈ txs conn, y.bytes = x.bytes ∧ y.seg = x.seg ∧ x.t ≤ y.t) ∧
    (∀ y ∈ rxs conn, ∃ x ∈ txs peerConn, y.bytes = x.bytes ∧ y.seg = x.seg ∧ x.t ≤ y.t) ∧
    (∀ x ∈ txs conn, ∃ y ∈ rxs peerConn, y.bytes = x.bytes ∧ y.seg = x.seg) ∧
    (∀ x ∈ txs peerConn, ∃ y ∈ rxs conn, y.bytes = x.bytes ∧ y.seg = x.seg) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y hy
    simp only [rxs, peerConn, List.filterMap_cons, List.filterMap_nil, Event.rx?, List.mem_cons,
      List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl
    · exact ⟨openSyn, by simp [txs, conn, Event.tx?], rfl, rfl, by decide⟩
    · exact ⟨hello, by simp [txs, conn, Event.tx?], rfl, rfl, by decide⟩
    · exact ⟨worldAck, by simp [txs, conn, Event.tx?], rfl, rfl, by decide⟩
    · exact ⟨ourFin, by simp [txs, conn, Event.tx?], rfl, rfl, by decide⟩
    · exact ⟨peerFinAck, by simp [txs, conn, Event.tx?], rfl, rfl, by decide⟩
  · intro y hy
    simp only [rxs, conn, List.filterMap_cons, List.filterMap_nil, Event.rx?, List.mem_cons,
      List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl
    · exact ⟨synAckSent, by simp [txs, peerConn, Event.tx?], rfl, rfl, by decide⟩
    · exact ⟨helloAckSent, by simp [txs, peerConn, Event.tx?], rfl, rfl, by decide⟩
    · exact ⟨worldSent, by simp [txs, peerConn, Event.tx?], rfl, rfl, by decide⟩
    · exact ⟨finAckSent, by simp [txs, peerConn, Event.tx?], rfl, rfl, by decide⟩
    · exact ⟨peerFinSent, by simp [txs, peerConn, Event.tx?], rfl, rfl, by decide⟩
  · intro x hx
    simp only [txs, conn, List.filterMap_cons, List.filterMap_nil, Event.tx?, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact ⟨synTaken, by simp [rxs, peerConn, Event.rx?], rfl, rfl⟩
    · exact ⟨helloTaken, by simp [rxs, peerConn, Event.rx?], rfl, rfl⟩
    · exact ⟨worldAckTaken, by simp [rxs, peerConn, Event.rx?], rfl, rfl⟩
    · exact ⟨finTaken, by simp [rxs, peerConn, Event.rx?], rfl, rfl⟩
    · exact ⟨lastAckTaken, by simp [rxs, peerConn, Event.rx?], rfl, rfl⟩
  · intro x hx
    simp only [txs, peerConn, List.filterMap_cons, List.filterMap_nil, Event.tx?, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact ⟨peerSynAck, by simp [rxs, conn, Event.rx?], rfl, rfl⟩
    · exact ⟨helloAcked, by simp [rxs, conn, Event.rx?], rfl, rfl⟩
    · exact ⟨world, by simp [rxs, conn, Event.rx?], rfl, rfl⟩
    · exact ⟨finAcked, by simp [rxs, conn, Event.rx?], rfl, rfl⟩
    · exact ⟨peerFin, by simp [rxs, conn, Event.rx?], rfl, rfl⟩


/-! ## The peer with its application

The same log with the application on top: it opens passively, SENDs
"world!" once "hello" is in, RECEIVEs "hello", and CLOSEs after the active
side's FIN. -/

/-- The IP fields of the peer's segments: its address is 10.0.0.2. -/
def peerSendMore : SendMore :=
  { diffserv := 0, ttl := 64, sourceRoute := none, rcvBuff := 65535, rcvUser := 0,
    localAddress := .v4 0x0a000002#32 }

def peerRecvMore : RecvMore := { localAddress := .v4 0x0a000002#32, ipOptions := [] }

open TcpProtoSpec.EndpointSatisfiable in
/-- The peer's endpoint log: the application opens passively, SENDs "world!"
once "hello" is in, RECEIVEs "hello" and CLOSEs after the active side's FIN;
an RTT measurement on each acknowledgment of a segment sent once, the
congestion state set when the connection is established, and the report of
the normal close. Its IP address is 10.0.0.2. -/
def peerWit : List (Entry Unit) :=
  [.user 0 (.openPassive none),
   .received synTaken peerRecvMore,
   .sent synAckSent peerSendMore,
   .received helloTaken peerRecvMore,
   .rtt 12 6,
   .congestion 12 cwnd0,
   .sent helloAckSent peerSendMore,
   .user 21 (.send world6 false true),
   .sent worldSent peerSendMore,
   .received worldAckTaken peerRecvMore,
   .rtt 23 2,
   .user 24 (.receive hello5),
   .received finTaken peerRecvMore,
   .sent finAckSent peerSendMore,
   .user 45 .close,
   .sent peerFinSent peerSendMore,
   .received lastAckTaken peerRecvMore,
   .rtt 52 2,
   .wire (.closed 52 .finished),
   .report 52 .closedNormally]

def peerWitProto : List Event := proj peerWit

theorem peerWitProto_withPrefix : withPrefix peerWitProto =
    [([], .received synTaken), (peerWitProto.take 1, .sent synAckSent),
     (peerWitProto.take 2, .received helloTaken), (peerWitProto.take 3, .sent helloAckSent),
     (peerWitProto.take 4, .sent worldSent), (peerWitProto.take 5, .received worldAckTaken),
     (peerWitProto.take 6, .received finTaken), (peerWitProto.take 7, .sent finAckSent),
     (peerWitProto.take 8, .closeRequested 45), (peerWitProto.take 9, .sent peerFinSent),
     (peerWitProto.take 10, .received lastAckTaken), (peerWitProto.take 11, .closed 52 .finished)] := rfl

private theorem pw8 : EventOk peerNet peerConfig peerAgreed (peerWitProto.take 8, .closeRequested 45) := by
  event_rules []

private theorem pw9 : EventOk peerNet peerConfig peerAgreed (peerWitProto.take 9, .sent peerFinSent) := by
  have h1 : peerFinSent.loc.held = fun _ => false := rfl
  have h2 : peerFinSent.seg.sackValues = [] := rfl
  have h3 : peerFinSent.seg.tsValues = [] := rfl
  have h4 : owedReplies peerAgreed (peerWitProto.take 9) = [] := by decide +kernel
  event_rules [h1, h2, h3, h4]

private theorem pw10 : EventOk peerNet peerConfig peerAgreed (peerWitProto.take 10, .received lastAckTaken) := by
  event_rules []

private theorem pw11 : EventOk peerNet peerConfig peerAgreed (peerWitProto.take 11, .closed 52 .finished) := by
  event_rules []

theorem peerWit_proto_valid : ValidTrace peerCfgOf 0 peerNet 0 peerAgreed (proj peerWit) := by
  show ValidTrace peerCfgOf 0 peerNet 0 peerAgreed peerWitProto
  unfold ValidTrace
  rw [peerCfgOf_zero]
  refine ⟨by unfold ConnectionPortsOk; decide +kernel, by decide, by decide, by decide, by decide, by decide,
    by decide +kernel, ?_, fun _ => ⟨isnClockOk_exact _, peerKeyed⟩, ?_, ?_, ?_⟩
  · intro h
    exact absurd h (by decide +kernel)
  · apply ackDeadlinesOk_of_acked
    decide +kernel
  · apply ackCountOk_of_bounded
    decide +kernel
  · rw [peerWitProto_withPrefix]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨p0, p1, p2, p3, p4, p5, p6, p7, pw8, pw9, pw10, pw11⟩

theorem peerWit_proto_finished : ValidFinishedTrace peerCfgOf 0 peerNet 0 peerAgreed (proj peerWit) := by
  refine ⟨peerWit_proto_valid, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩
  apply finishedAcks_of_acked
  decide +kernel

/-- A rule over the prefixes of `peerWit`, one entry at a time. -/
macro "peer_prefix_rule" : tactic => `(tactic| (
  simp only [peerWit, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.nil_append, List.cons_append]
  and_intros
  all_goals (try dsimp only)
  all_goals (try trivial)
  all_goals decide +kernel))

theorem peerWit_shape : ShapeOk peerWit := by
  intro e he
  simp only [peerWit, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    subst h <;> trivial

theorem peerWit_sendData : SendDataOk peerAgreed peerWit := by
  unfold SendDataOk
  peer_prefix_rule

theorem peerWit_receiveData : ReceiveDataOk peerAgreed peerWit := by
  unfold ReceiveDataOk
  peer_prefix_rule

open TcpProtoSpec.EndpointSatisfiable in
theorem peerWit_keepAliveEmpty : KeepAliveEmptyOk ecfg peerAgreed peerWit := by
  unfold KeepAliveEmptyOk
  peer_prefix_rule

open TcpProtoSpec.EndpointSatisfiable in
/-- The active side's keep-alives carry no octet (it sends none). -/
theorem wit_keepAliveEmpty : KeepAliveEmptyOk ecfg agreed wit := by
  unfold KeepAliveEmptyOk
  wit_prefix_rule

open TcpProtoSpec.EndpointSatisfiable in
/-- At the application interface: the peer's application gave SEND
"world!" and its RECEIVE returned "hello"; the active side's application
gave SEND "hello" and its RECEIVE returned "world!". -/
theorem streams :
    sendStream peerWit = world6 ∧ receivedStream peerWit = hello5 ∧
    sendStream wit = hello5 ∧ receivedStream wit = world6 := by
  decide +kernel

#print axioms peerConn_finished
#print axioms peerConn_does_work
#print axioms peerConn_matches
#print axioms peerWit_sendData
#print axioms peerWit_receiveData

end TcpProtoSpec.PeerLog
