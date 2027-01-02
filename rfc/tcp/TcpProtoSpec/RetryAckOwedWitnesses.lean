import TcpProtoSpec.HandshakeRun

/-!
# No acknowledgment stays owed after the ACK credit is spent

A passive open closed before its SYN is acknowledged. Every event is correct
after the ones before it (`EventOk`), the log ends with the arrival credit of
`ackAllowance` at zero, and no acknowledgment is owed: only the held
<SYN,ACK> is.

This run is the regression for the bare ACK sent while a <SYN,ACK>
retransmission is held (`retryAckForm`). When that branch of `owedStep`
removed only the owed acknowledgment of the number it carried, this same run
ended with the credit spent and `.ack 1001` still owed, which made
`owed_noAck_of_allowance_zero` false. Acknowledgments are cumulative, so the
ACK of 1004 answers the owed ACK of 1001 too.

1. The peer's <SYN> is taken and the <SYN,ACK> sent (`HandshakeRun`).
2. A segment outside the window arrives: `.ack 1001` is owed.
3. The peer repeats its <SYN>: the <SYN,ACK> is owed again, behind that ACK.
4. The user calls CLOSE and the <FIN,ACK> goes out. It answers the ACK and
   leaves the <SYN,ACK> owed. From here RCV.NXT moves with our SYN still
   unacknowledged (`receiveArrival`: FIN-WAIT-1 entered from SYN-RECEIVED).
5. A segment outside the window arrives: `.ack 1001` is owed again.
6. Three octets arrive in order: RCV.NXT is 1004.
7. A segment outside the window arrives: `.ack 1004` is owed too. No ACK has
   gone since the octets came, so 65532 octets of the window are left.
8. A bare ACK of 1004 goes out while the <SYN,ACK> is held (`retryAckForm`).
   `owedStep` removes `.ack 1004` and `.ack 1001`; the <SYN,ACK> stays.
9. One more segment outside the window and one more such ACK: the credit is
   spent and only the <SYN,ACK> is owed.
-/

namespace TcpProtoSpec.RetryAckOwedWitnesses

open TcpProtoSpec TcpProtoSpec.Decide TcpProtoSpec.Satisfiable TcpProtoSpec.HandshakeRun

/-- The peer's <SYN> again, after our <SYN,ACK>. -/
def dupSyn : Rx :=
  { synTaken with t := 8, d := { synTaken.d with inWindow := false, verdict := .outsideWindow, action := .replyAck } }

/-- An <ACK> at sequence 500, outside the window `rcvWnd`, answered with an ACK. -/
def outside (t : Nat) (rcvNxt : UInt32) (rcvWnd : Nat := 65535) : Rx :=
  let bs := wire lp rp 500 5001 16 65535 [] []
  { t := t, bytes := bs, arrival := { segment := segOf bs [] },
    d := { rcvNxt := rcvNxt, rcvWnd := rcvWnd, inWindow := false, tsVal := none,
           invalidate := false, verdict := .outsideWindow, action := .replyAck, ceHonored := false } }

/-- Our <FIN,ACK> after CLOSE in SYN-RECEIVED. -/
def finAck : Tx :=
  let bs := wire rp lp 5001 1001 17 65535 [] []
  { t := 10, bytes := bs, seg := segOf bs [], ect := false, loc := loc }

/-- Three octets at RCV.NXT, with the duplicate acknowledgment of our ISS. -/
def text : Rx :=
  let bs := wire lp rp 1001 5000 16 65535 [] [1, 2, 3]
  { t := 12, bytes := bs, arrival := { segment := segOf bs [] },
    d := { rcvNxt := 1001, rcvWnd := 65535, inWindow := true, tsVal := none,
           invalidate := false, verdict := .accept, action := .process, ceHonored := false } }

/-- The bare ACK of 1004 at SND.NXT. -/
def bare (t : Nat) : Tx :=
  let bs := wire rp lp 5002 1004 16 65535 [] []
  { t := t, bytes := bs, seg := segOf bs [], ect := false, loc := loc }

def l2 : List Event := [.received synTaken, .sent synAckSent]
def l3 : List Event := l2 ++ [.received (outside 7 1001)]
def l4 : List Event := l3 ++ [.received dupSyn]
def l5 : List Event := l4 ++ [.closeRequested 9]
def l6 : List Event := l5 ++ [.sent finAck]
def l7 : List Event := l6 ++ [.received (outside 11 1001)]
def l8 : List Event := l7 ++ [.received text]
def l9 : List Event := l8 ++ [.received (outside 13 1004 65532)]
def l10 : List Event := l9 ++ [.sent (bare 14)]
def l11 : List Event := l10 ++ [.received (outside 15 1004)]

/-- The whole log. -/
def run : List Event := l11 ++ [.sent (bare 16)]

theorem owed4 : owedReplies peerAgreed l4 = [.ack 1001, .synAck] := by decide +kernel
theorem owed6 : owedReplies peerAgreed l6 = [.synAck] := by decide +kernel
theorem next8 : (receiveState peerAgreed l8).map (·.next) = some 1004 := by decide +kernel
theorem owed9 : owedReplies peerAgreed l9 = [.synAck, .ack 1001, .ack 1004] := by decide +kernel
theorem owed10 : owedReplies peerAgreed l10 = [.synAck] := by decide +kernel
theorem owed11 : owedReplies peerAgreed l11 = [.synAck, .ack 1004] := by decide +kernel

theorem e2 : EventOk peerNet peerConfig peerAgreed (l2, .received (outside 7 1001)) := by
  event_rules []
theorem e3 : EventOk peerNet peerConfig peerAgreed (l3, .received dupSyn) := by
  event_rules []
theorem e4 : EventOk peerNet peerConfig peerAgreed (l4, .closeRequested 9) := by
  event_rules []
theorem e5 : EventOk peerNet peerConfig peerAgreed (l5, .sent finAck) := by
  have h1 : finAck.loc.held = fun _ => false := rfl
  have h2 : finAck.seg.sackValues = [] := rfl
  have h3 : finAck.seg.tsValues = [] := rfl
  have h4 : owedReplies peerAgreed l5 = [.ack 1001, .synAck] := by decide +kernel
  event_rules [h1, h2, h3, h4]
theorem e6 : EventOk peerNet peerConfig peerAgreed (l6, .received (outside 11 1001)) := by
  event_rules []
theorem e7 : EventOk peerNet peerConfig peerAgreed (l7, .received text) := by
  event_rules []
theorem e8 : EventOk peerNet peerConfig peerAgreed (l8, .received (outside 13 1004 65532)) := by
  event_rules []
theorem e9 : EventOk peerNet peerConfig peerAgreed (l9, .sent (bare 14)) := by
  have h1 : (bare 14).loc.held = fun _ => false := rfl
  have h2 : (bare 14).seg.sackValues = [] := rfl
  have h3 : (bare 14).seg.tsValues = [] := rfl
  have h4 : owedReplies peerAgreed l9 = [.synAck, .ack 1001, .ack 1004] := owed9
  event_rules [h1, h2, h3, h4]
theorem e10 : EventOk peerNet peerConfig peerAgreed (l10, .received (outside 15 1004)) := by
  event_rules []
theorem e11 : EventOk peerNet peerConfig peerAgreed (l11, .sent (bare 16)) := by
  have h1 : (bare 16).loc.held = fun _ => false := rfl
  have h2 : (bare 16).seg.sackValues = [] := rfl
  have h3 : (bare 16).seg.tsValues = [] := rfl
  have h4 : owedReplies peerAgreed l11 = [.synAck, .ack 1004] := owed11
  event_rules [h1, h2, h3, h4]

/-- Both bare ACKs are the ACK sent while a <SYN,ACK> retransmission is held. -/
theorem retry9 : retryAckForm peerAgreed l9 (bare 14).seg (owedReplies peerAgreed l9) = true := by
  decide +kernel

theorem retry11 : retryAckForm peerAgreed l11 (bare 16).seg (owedReplies peerAgreed l11) = true := by
  decide +kernel

/-- Every event of the log is correct after the ones before it. -/
theorem run_events : ∀ pe ∈ withPrefix run, EventOk peerNet peerConfig peerAgreed pe := by
  intro pe member
  simp only [run, l11, l10, l9, l8, l7, l6, l5, l4, l3, l2, List.cons_append, List.nil_append,
    withPrefix, withPrefixAux, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact b0
  · exact b1
  · exact e2
  · exact e3
  · exact e4
  · exact e5
  · exact e6
  · exact e7
  · exact e8
  · exact e9
  · exact e10
  · exact e11

/-- The credit is spent and no acknowledgment is owed. -/
theorem no_ack_owed_without_credit :
    (∀ pe ∈ withPrefix run, EventOk peerNet peerConfig peerAgreed pe) ∧
      (ackAllowance peerAgreed run).1 = 0 ∧
      owedReplies peerAgreed run = [.synAck] ∧
      ∀ q ∈ owedReplies peerAgreed run, q.isAck = false :=
  ⟨run_events, by decide +kernel, by decide +kernel, by decide +kernel⟩

end TcpProtoSpec.RetryAckOwedWitnesses
