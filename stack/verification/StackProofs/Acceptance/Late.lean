import StackProofs.Acceptance.Sent

/-! # Nothing is late

`OnTime` of a layer's form says that a deadline the record can still meet is met. It says nothing
after the first one that was missed: IP's `OnTimeLog` and `RoutedOnTimeLog`, Link's
`missedDeadline` and TCP's `AckDeadlinesOk` keep a missed one for ever. A program may poll late,
and then the stack does at once what was due, and its later duties run from there. So `Late` reads
from the records alone what is due at `now` and not done, whatever was missed before, and after a
poll that sends, nothing is.

The times are those of the RFCs: a reassembly ends at its deadline (RFC 1122 3.3.2, RFC 8200 4.5);
Neighbor Discovery's timers run out (RFC 4861 10, RFC 4862 5.4), and the first Router Solicitation goes (RFC 4861 6.3.7); and of a TCP connection
(`TcpLate`):

* an ACK is owed for less than half a second (RFC 9293 3.8.6.3, MUST-40);
* the first segment not acknowledged goes again when the retransmission timer runs out, which runs
  from the last time it was sent or put off, or the last ACK of new data (RFC 6298 5), unless R2 was reached before
  it could (RFC 9293 3.8.3 (c));
* a zero window is probed when it has stood for the retransmission timeout (RFC 9293 3.8.6.1,
  SHLD-29), and data that waits for a larger window goes when the override timeout, a second at
  most, has passed since a segment came or a poll left it waiting (3.8.6.2.1);
* TIME-WAIT ends after two MSL (3.6.1), and a connection that was not the first to close ends when
  its FIN is acknowledged (3.10.7.4);
* the time the user set for the connection ends it (3.10.8);
* the first keep-alive goes after its interval (3.8.4).

A clock of whole milliseconds may be one late on either side, so a time is over two after it ran out. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

abbrev TcpEntries := List (Entry fictionet_interface_datagrams.IcmpMessage)

noncomputable section

variable (o : Offsets) (s : Settings) (r : Records) (polledAt : List (Nat × Records)) (noRoom : Prop)

/-! ## TCP -/

/-- The ACK `x` came while nothing was in flight, and the window is zero before it or after it. A first segment that the
layer below put off then waits as a window probe does: "The transmitting host SHOULD send the first zero-window probe when a zero
window has existed for the retransmission timeout period" (RFC 9293 3.8.6.1). So its timer starts again at this ACK, as
`deferredRtoOrigin` of `rfc/tcp` has it. `TcpLate.probe` counts from the time the window closed, whatever ACKs come after. -/
def AckAtZeroWindow (a : Agreed) (before : TcpEntries) (x : Rx) (more : RecvMore) : Prop :=
  x.seg.header.flags.ack = true ∧ x.d.action = .process ∧ earliestOutstanding a (proj before) = none ∧
    (zeroWindowRegime a (proj before) = true ∨ zeroWindowRegime a (proj (before ++ [.received x more])) = true)

/-- The entry starts, or starts again, the retransmission timer of the segment at `y`. A segment that the layer below put off
starts it only if no timer ran ("if the timer is not running, start it running", RFC 6298 5.1), as in `TimerManagedOk` of
`rfc/tcp`. -/
def startsTimer (a : Agreed) (before : TcpEntries) (y : UInt32) : Entry fictionet_interface_datagrams.IcmpMessage → Prop
  | .sent x _ => occupies x.seg y = true
  | .lowerDeferred _ seq _ => seq = y ∧ earliestRtoPosition a before = none
  | .received x more => acksNew a (proj before) x = true ∨ EchoAtOneSegment a before x ∨ AckAtZeroWindow a before x more
  | .timerExpired _ => True
  | _ => False

/-- `P` held of the record at every moment from the time `since` on. -/
def HeldSince (log : TcpEntries) (since : Nat) (P : TcpEntries → Prop) : Prop :=
  ∃ k, k ≤ log.length ∧ (∀ j, k ≤ j → j ≤ log.length → P (log.take j)) ∧ ∃ e, log[k - 1]? = some e ∧ e.time ≤ since ∧ 0 < k

/-- Data or a FIN waits, and nothing is in flight. -/
def Waits (a : Agreed) (log : TcpEntries) : Prop :=
  established a (proj log) = true ∧ (sndState a (proj log)).una = (sndState a (proj log)).nxt ∧
    (0 < queued a log ∨ ((log.any fun | .user _ .close => true | _ => false) = true ∧ ourFinSeq (proj log) = none))

/-- When the next window probe is due by its interval, if two have gone since the window closed: twice the last
interval after the last one ("SHOULD increase exponentially the interval between successive probes", RFC 9293 3.8.6.1,
SHLD-30). -/
def spacedProbe (a : Agreed) (log : TcpEntries) : Nat :=
  match zeroSince a (proj log) with
  | none => 0
  | some shut =>
    match (((txs (proj log)).filter fun x => decide (shut ≤ x.t) &&
        (!x.seg.data.isEmpty || (x.seg.header.flags.fin && !x.seg.header.flags.rst))).map (·.t)).reverse with
    | last :: before :: _ => last + 2 * (last - before)
    | _ => 0

/-- When something last went, came or was asked on the connection. -/
def lastMoved (log : TcpEntries) : Nat :=
  (log.filterMap fun
    | .sent x _ => some x.t
    | .received x _ => some x.t
    | .user t _ => some t
    | _ => none).foldl max 0

/-- At `now` R2 is reached for the segment at `y`, and no answer came to a window probe. Then `R2Ok` of `rfc/tcp` lets nothing
with `y` go again, and the connection closes when the timer next expires: "When the number of transmissions of the same segment
reaches a threshold R2 greater than R1, close the connection" (RFC 9293 3.8.3 (c)). An expiry that should have closed it is no
such reason. Nor is R2 one for the first SYN,ACK after a SYN that crossed ours, which `R2Ok` always lets go. -/
def StoppedByR2 (a : Agreed) (log : TcpEntries) (y : UInt32) (now : Nat) : Prop :=
  outstanding (sndState a (proj log)) y = true ∧ probesAnswered a (proj log) = false ∧
    ¬ (phase a (proj log) = .synReceived ∧ (sndState a (proj log)).iss = some y ∧ (ourSyns (proj log)).any (·.isSynAck) = false) ∧
    (∃ r2, (thresholds tcpEndpointConfig a log y).2 = some r2 ∧ reached a log y now r2 = true) ∧
    NoPendingR2Timeout tcpEndpointConfig a log

/-- What the connection `c` with this record has not done by `now`, and could. `seen t past`: a poll that sends, at
`t`, left the record at `past`. -/
inductive TcpLate (seen : Nat → TcpEntries → Prop) (c : Inc fictionet_interface_datagrams.IcmpMessage)
    (log : TcpEntries) (now : Nat) : Prop where
  | ack (i : Nat) (x : Rx) (m : RecvMore) (came : log[i]? = some (.received x m))
      (owes : needsAck c.agreed (proj (log.take i)) x = true) (over : x.t + 500 ≤ now)
      (none_ : ∀ j t more, i < j → log[j]? = some (.sent t more) → acksRx c.agreed (proj (log.take i)) x t = false) :
      TcpLate seen c log now
  | again (y : UInt32) (waits : earliestRtoPosition c.agreed log = some y)
      (over : ∀ k e, log[k]? = some e → startsTimer c.agreed (log.take k) y e →
        (e.time : Rat) + wholeRto tcpEndpointConfig.rto c.agreed (log.take (reactionEnd log k)) + 2 ≤ now) :
      TcpLate seen c log now
  | expired (not_ : ¬ RetransmittedOnExpiry c.agreed log) (y : UInt32) (waits : earliestRtoPosition c.agreed log = some y)
      (may : ¬ StoppedByR2 c.agreed log y now) : TcpLate seen c log now
  | probe (since : Nat) (stood : HeldSince log since fun past => Waits c.agreed past ∧ zeroWindowRegime c.agreed (proj past) = true)
      (over : (since : Rat) + wholeRto tcpEndpointConfig.rto c.agreed log + 2 ≤ now)
      (spaced : spacedProbe c.agreed log + 2 ≤ now)
      (free : ¬ EcnHeld c.agreed log now) : TcpLate seen c log now
  /-- The timeout runs from a segment that came, or from a poll that left the data waiting. A call of the program has
  no time of its own: the record has it at the time of the last poll, however long ago that was. -/
  | override (since k : Nat) (some_ : k ≤ log.length)
      (stood : ∀ j, k ≤ j → j ≤ log.length → Waits c.agreed (log.take j) ∧ 0 < queued c.agreed (log.take j) ∧
        zeroWindowRegime c.agreed (proj (log.take j)) = false)
      (from_ : seen since (log.take k) ∨ ∃ x m, 0 < k ∧ log[k - 1]? = some (.received x m) ∧ x.t ≤ since)
      (over : since + 1000 + 2 ≤ now) (free : ¬ EcnHeld c.agreed log now) : TcpLate seen c log now
  | keepAlive (on : (keepAliveNow tcpEndpointConfig log).1 = true) (up : established c.agreed (proj log) = true)
      (idle : (sndState c.agreed (proj log)).una = (sndState c.agreed (proj log)).nxt ∧ queued c.agreed log = 0)
      (ends : (log.any fun | .user _ .close => true | _ => false) = false ∧ peerFinSeq c.agreed (proj log) = none)
      (first : keepAlivesUnanswered c.agreed (proj log) = 0)
      (over : lastMoved log + (keepAliveNow tcpEndpointConfig log).2 + 2 ≤ now) : TcpLate seen c log now

/-- The connection should be over by `now`. No frame stands in the way of that. -/
def ShouldEnd (c : Inc fictionet_interface_datagrams.IcmpMessage) (log : TcpEntries) (now : Nat) : Prop :=
  (timeWait c.agreed (proj log) = true ∧ twAnchor c.agreed (proj log) + 2 * mslMs + 2 ≤ now) ∨
  (activeClose c.agreed (proj log) = false ∧ ourFinAcked c.agreed (proj log) = true ∧ (peerFinSeq c.agreed (proj log)).isSome) ∨
  userTimeoutExpiredAt c.agreed log (now - 2) = true

/-! ## Neighbor Discovery -/

open Classical in
/-- A timer of Neighbor Discovery ran out before `now`. The first solicitation of a test may wait for
a random part of a second (RFC 4862 5.4.2: "SHOULD delay joining the solicited-node multicast address
by a random delay between 0 and MAX_RTR_SOLICITATION_DELAY"); no other timer has any slack. A solicitation
may be put off only in a call in which the device refused a frame. -/
def NdLate (q : LinkHost) (now : Nat) : Prop :=
  let c := q.settings s.link
  let nd := if noRoom then q.state.nd else { q.state.nd with deferrals := fun _ => none }
  nd.Overdue { c with timerSlack := 1000 } (now + 1) ∨
    ((∀ a d, nd.test a = some d → nd.dadTimes a ≠ []) ∧ nd.Overdue { c with timerSlack := 0 } (now + 1))

/-- The first Router Solicitation did not go, though the wait before it is over: "a host SHOULD
transmit up to MAX_RTR_SOLICITATIONS Router Solicitation messages", and before the first one it
"SHOULD delay the transmission for a random amount of time between 0 and
MAX_RTR_SOLICITATION_DELAY", which is a second (RFC 4861 6.3.7). For the ones after it the RFC sets no latest time. -/
def SolicitationLate (q : LinkHost) (now : Nat) : Prop :=
  let nd := q.state.nd
  nd.ipv6Disabled = false ∧ nd.own ≠ [] ∧ nd.rs = [] ∧ (∃ t, nd.enabled = some t ∧ t + 1000 < now) ∧ ¬ noRoom

/-! ## All -/

/-- Something the records owe was due at `now` and is not done, and what kept it is no refusal of a frame
(`noRoom`). -/
inductive Late (now : Nat) : Prop where
  | link (late : LinkNow s r fun q => NdLate s noRoom q now)
  | solicitation (late : LinkNow s r fun q => SolicitationLate noRoom q now)
  | ip (late : IpNow s r fun st => st.q.Overdue (now + 1))
  | tcp (nm : fictionet_interface_streams.tcp.TcpName) (late : ConnectionNow o s r nm fun c log =>
      ended (proj (entries log)) = false ∧
        TcpLate (fun t past => ∃ before, (t, before) ∈ polledAt ∧
          ConnectionNow o s before nm fun _ then_ => entries then_ = past) c (entries log) now ∧
        ¬ Held s r noRoom now (connectionPath r nm c))
  | ended (nm : fictionet_interface_streams.tcp.TcpName) (late : ConnectionNow o s r nm fun c log =>
      TcpProtoSpec.ended (proj (entries log)) = false ∧ ShouldEnd c (entries log) now)

end

end StackAccept
