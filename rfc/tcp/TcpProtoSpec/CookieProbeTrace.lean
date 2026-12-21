import TcpProtoSpec.CookieTrace

/-!
# A window probe confirms the cookie and leaves the connection SYN-RECEIVED

The cookie <SYN,ACK> offers window 0, so the active side may probe the closed
window with no octet at SND.UNA-1, its ISN (`probeSent`, `<SEQ=1000><ACK=5004>`).
The probe confirms the cookie with the ISN 1000 (`probe_confirms`); the record
rebuilds the same <SYN> and <SYN,ACK> as from the <ACK>. The probe is then
not acceptable (RCV.NXT 1001, RCV.WND 0; RFC 9293 §3.10.7.4), so it is
answered with an <ACK> and dropped: the connection stays SYN-RECEIVED until
the <ACK> at SEQ 1001 establishes it.

* `probe_ok`, `probe_owes_ack`, `probe_phase`, `probeAck_ok`: the probe is
  answered with an <ACK> and leaves the connection SYN-RECEIVED.
* `probe_then_ack_ok`, `probe_then_ack_phase`: the <ACK> after it
  establishes it.
* `probeText_ok`, `probeText_owes_ack`, `probeText_phase`: the same probe
  with 5 octets of text, at RCV.WND 0, is answered the same way.
-/

namespace TcpProtoSpec.CookieTrace

open TcpProtoSpec TcpProtoSpec.Decide TcpProtoSpec.Satisfiable TcpProtoSpec.EndpointSatisfiable
  TcpProtoSpec.HandshakeRun TcpProtoSpec.PeerLog

theorem probe_rebuiltSyn : Cookie.rebuiltSyn peerNet probeSent.seg 1000 1460 = synSeg := by
  decide +kernel

theorem probe_rebuiltSynAck : Cookie.rebuiltSynAck peerNet probeSent.seg 1000 1460 = synAckSeg := by
  decide +kernel

/-- The probe as the record takes it: not in the window, answered with an <ACK>. -/
def probeTaken : Rx :=
  { t := 12, bytes := probeSent.bytes, arrival := { segment := probeSent.seg },
    d := { rcvNxt := 1001, rcvWnd := 0, inWindow := false, tsVal := none,
           invalidate := false, verdict := .outsideWindow, action := .replyAck, ceHonored := false } }

/-- The <ACK> the probe is answered with: `<SEQ=5004><ACK=1001><CTL=ACK><WND=0>`. -/
def probeAck : Tx :=
  { t := 12, bytes := wire rp lp 5004 1001 16 0 [] [],
    seg := segOf (wire rp lp 5004 1001 16 0 [] []) [], ect := false, loc := { loc with rcvWnd := 0 } }

/-- The rebuilt <SYN> and <SYN,ACK>. -/
def probePre : List Event := [.received synRebuilt, .sent synAckRebuilt]

/-- The probe is not in the window. -/
theorem probe_not_in_window : InWindowOkWith peerConfig
    { rcvNxt := 1001, rcvWnd := 0, sentAcks := sentAcks peerAgreed probePre } probeSent.seg false := by
  decide +kernel

theorem probe_in_window_false : ¬ InWindowOkWith peerConfig
    { rcvNxt := 1001, rcvWnd := 0, sentAcks := sentAcks peerAgreed probePre } probeSent.seg true := by
  decide +kernel

theorem probe_ok : EventOk peerNet peerConfig peerAgreed (probePre, .received probeTaken) := by
  event_rules []

theorem probe_owes_ack : owedReplies peerAgreed (probePre ++ [.received probeTaken]) = [.ack 1001] := by
  decide +kernel

theorem probe_phase : phase peerAgreed (probePre ++ [.received probeTaken]) = .synReceived := by
  decide +kernel

theorem probeAck_ok :
    EventOk peerNet peerConfig peerAgreed (probePre ++ [.received probeTaken], .sent probeAck) := by
  have h1 : probeAck.loc.held = fun _ => false := rfl
  have h2 : probeAck.seg.sackValues = [] := by decide +kernel
  have h3 : probeAck.seg.tsValues = [] := by decide +kernel
  have h4 : owedReplies peerAgreed (probePre ++ [.received probeTaken]) = [.ack 1001] := probe_owes_ack
  event_rules [h1, h2, h3, h4]

/-- The <ACK> at SEQ 1001 after the probe establishes the connection. -/
theorem probe_then_ack_ok : EventOk peerNet peerConfig peerAgreed
    (probePre ++ [.received probeTaken, .sent probeAck], .received ackTaken) := by
  event_rules []

theorem probe_then_ack_phase : phase peerAgreed
    (probePre ++ [.received probeTaken, .sent probeAck, .received ackTaken]) = .synchronized := by
  decide +kernel

/-! ## A probe at the ISN with text

The same segment with "hello" (`<SEQ=1000><ACK=5004>`, 5 octets) confirms the
same cookie. With RCV.WND 0 it is not acceptable either: it is answered with
an <ACK> and its text is not taken. -/

/-- The probe with text. -/
def probeTextSent : Tx := tx 12 (wire lp rp 1000 5004 24 65535 [] hello5) []

theorem probeText_confirms :
    Cookie.confirms tag peerNet 12 probeTextSent.seg = some (1460, 1000) := by
  decide +kernel

theorem probeText_rebuiltSyn :
    Cookie.rebuiltSyn peerNet probeTextSent.seg 1000 1460 = synSeg := by
  decide +kernel

theorem probeText_rebuiltSynAck :
    Cookie.rebuiltSynAck peerNet probeTextSent.seg 1000 1460 = synAckSeg := by
  decide +kernel

/-- The probe with text as the record takes it: RCV.WND 0, not in the window,
answered with an <ACK>. -/
def probeTextTaken : Rx :=
  { t := 12, bytes := probeTextSent.bytes, arrival := { segment := probeTextSent.seg },
    d := { rcvNxt := 1001, rcvWnd := 0, inWindow := false, tsVal := none,
           invalidate := false, verdict := .outsideWindow, action := .replyAck, ceHonored := false } }

theorem probeText_ok : EventOk peerNet peerConfig peerAgreed (probePre, .received probeTextTaken) := by
  event_rules []

theorem probeText_owes_ack :
    owedReplies peerAgreed (probePre ++ [.received probeTextTaken]) = [.ack 1001] := by
  decide +kernel

theorem probeText_phase :
    phase peerAgreed (probePre ++ [.received probeTextTaken]) = .synReceived := by
  decide +kernel

end TcpProtoSpec.CookieTrace
