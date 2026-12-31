import StackProofs.Acceptance.Rules
import StackProofs.Acceptance.Sent

/-! # The resets of a pair and its SYN leave in the order in which they came to be due

ABORT sends "a reset segment: <SEQ=SND.NXT><CTL=RST>" in the call (RFC 9293 3.10.5), a CLOSED port answers the segment that came (3.10.7.1),
and a listener answers the SYN (3.10.7.2). A device without room can hold all of these back. What is due first then still leaves
first, for the resets and the SYN or SYN,ACK of one pair:

* A reset that is due when a connection opens leaves before its SYN or SYN,ACK. After it, it would bring a sequence number of the
  old connection to a peer that has taken up the new one.
* A reset that comes to be due later need not hold them back, though it may leave before them. A stranger can make the host owe one
  before every poll, and a SYN that waited for each would never go.
* A reset that comes to be due while a SYN,ACK with a cookie waits is due after it, so the SYN,ACK does not wait for it.

There is one exception. Two packets of one pair may have two next hops: a Redirect may name another router for one type of service
alone (RFC 792, codes 2 and 3; RFC 1122 3.3.1.2). By two routers they have no order on their way, so a SYN does not wait for a
reset that goes by another next hop at that moment (`ByAnotherHop`).

## Which reset comes to be due behind a cookie

A cookie is no connection. While its SYN,ACK waits, a listener that is free again may take the next copy of the SYN, or the ACK of
an earlier cookie, and then there is a connection of the pair. When the program aborts it, or its keep-alives get no answer, a
reset is due. A dial of the pair gives none: OPEN is refused as long as the SYN,ACK waits.

The peer gets the SYN,ACK and then the reset, as from a host that sends each at once in its call. If the peer acknowledged the
earlier cookie, the reset has the number that it expects next, and ends the connection that was aborted. Linux gives the same
order there (v7.4): `tcp_conn_request` sends the SYN,ACK with the cookie, and `tcp_abort` and `tcp_disconnect` send the reset by
`tcp_send_active_reset`. If the SYN,ACK of the aborted connection never left, the reset has the number 0, and a peer resets a
connection only if the number "exactly matches the next expected sequence number" (RFC 5961 3.2). Linux sends no reset there:
`tcp_abort` drops a handshake that is not done (`TCP_NEW_SYN_RECV`). RFC 9293 3.10.5 asks for one in SYN-RECEIVED. -/

open IpLayerHost IpLayerTop Machines
open FictionetSpec.Ip.Host
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

noncomputable section

/-- A queued reply is a reset. -/
def isReset : QueuedReply → Bool
  | .reply _ _ seg _ => seg.header.flags.rst
  | .conn _ _ tx _ => tx.seg.header.flags.rst

/-- How many segments IP's record has from TCP, those that IP refused among them. -/
def segmentsIn (s : Settings) (log : List IpNativeRoutedEv) : Nat :=
  (log.flatMap (ipRules s).above).countP fun
    | .send packet => packet.protocol == 6
    | .request packet => packet.protocol == 6
    | _ => false

/-- The address that an event counts as the host's though the host only sends from it or takes it in. -/
def sentFrom : IpNativeRoutedEv → TakenAddress
  | .evolved (.routedWrap4 _ _ address ..) | .evolved (.routedWrap6 _ _ address ..) => address
  | e => takenIn e

/-- The path of the packet in `frame`. -/
def pathIn (frame : StackBoundary.Frame) : PathKey :=
  if version frame.bytes = 6 then Whole.key6 frame.bytes else Whole.key4 frame.bytes

/-- When IP takes the packet of `frame` in the event `e`, a packet on `path` has a first hop, and it is not that of the frame.
Both hops are those of one moment: the time of the event or of the last step, as in `RoutedOwn`. -/
def HopsPart (s : Settings) (st : IpEvolvedState) (e : IpNativeRoutedEv) (frame : StackBoundary.Frame) (path : PathKey) : Prop :=
  ∃ now, (now = st.q.aged ∨ ipNativeRoutedTime s.ip e = some now) ∧
    let goes := OrderedFirstHopWithStatic (hostConfigTaking (st.hostConfig s.ip) (sentFrom e)) st.tried4 st.routes6 st.q.paths now
    goes (pathIn frame) frame.nextHop ∧ (∃ hop, goes path hop) ∧ ¬ goes path frame.nextHop

/-- The segment that TCP hands down after `n` others leaves at once, and a packet between the same addresses with the type of
service `service` then goes by another next hop, in every state that the record of IP allows. -/
def ByAnotherHop (s : Settings) (r : Records) (n service : Nat) : Prop :=
  ∃ before e after frame, r.ipLog = before ++ e :: after ∧ segmentsIn s before = n ∧ segmentsIn s [e] = 1 ∧
    (ipRules s).down e = [.frame frame] ∧ (∃ st, ControlRun s.ip (ipStart s) before st) ∧
    ∀ st, ControlRun s.ip (ipStart s) before st → HopsPart s st e frame { pathIn frame with tos := service }

/-- The event opens the connection `nm`: its active OPEN, the SYN that a listener takes (RFC 9293 3.10.7.2), or the SYN that it rebuilds
from the ACK of a cookie (RFC 4987 3.6). A SYN of the peer that meets the connection's own (RFC 9293 3.5, simultaneous open) opens
nothing new. -/
def opensConnection (nm : Nat) : TcpLayerTopJoin.TcpSettleEv → Bool
  | .base (.host (.conn id ⟨_, _, .entry (.user _ (.openActive ..))⟩)) => id == nm
  | .base (.host (.conn id ⟨_, _, .entry (.received x _)⟩)) =>
      id == nm && x.seg.isInitialSyn && !x.d.activeOpen && x.d.action == .process
  | .base (.host (.conn id ⟨_, _, .rebuilt (.received ..)⟩)) => id == nm
  | _ => false

/-- The replies that the events queue, from the state `st` on, in order. An event queues one at the end or none. -/
def queuedBy (st : OwedState) : List (CallsEv fictionet_interface_datagrams.IcmpMessage) → List QueuedReply
  | [] => []
  | e :: rest => match owedStep st e with
    | some next => next.replies.drop st.replies.length ++ queuedBy next rest
    | none => []

/-- `old` is what `queue`, the replies owed after the log `done`, still has of those that were owed when the connection `nm` of `pair`
opened: what came later stands behind them. No reset of the pair waited outside the queue then. -/
def OwedAtOpening (done : List TcpLayerTopJoin.TcpSettleEv) (nm : Nat) (pair : Lookup.Pair HostForm.Address)
    (queue old : List QueuedReply) : Prop :=
  ∃ before opening since owed later, done = before ++ opening :: since ∧ opensConnection nm opening = true ∧
    (∀ e ∈ since, opensConnection nm e = false) ∧ owedState (TcpLayerTopJoin.project before) = some owed ∧
    (∀ reset ∈ owed.aborts, reset.2.pair ≠ pair) ∧ queue = old ++ later ∧
    later.Sublist (queuedBy owed (TcpLayerTopJoin.project since))

/-- When a connection sends a SYN or a SYN,ACK, the record has its pair, and no reset is owed for that pair but one in the queue
that came to be owed after the connection opened or goes by another next hop. A SYN,ACK with a cookie leaves from the queue of
replies itself (RFC 4987 3.6): when it comes to be owed, no reset of its pair waits outside the queue, and it goes after every
reply that was owed on its way before it, with no reset of its pair before it but one that goes by another next hop. -/
def ResetsFirst (o : Offsets) (s : Settings) (r : Records) : Prop :=
  ∀ done e later, r.tcpLog = done ++ .base e :: later →
    let owes := owedState (TcpLayerTopJoin.project done)
    let passes (pair : Lookup.Pair HostForm.Address) (queue : List QueuedReply) :=
      ∀ reset ∈ queue, isReset reset = true → reset.pair = pair →
        ByAnotherHop s r (done.flatMap (tcpRules o s).down).length (serviceOf reset)
    match e with
    | .host (.conn nm ⟨ends, _, .entry (.sent tx _)⟩) => tx.seg.header.flags.syn = true →
        ∃ pair owed, ends = some pair ∧ owes = some owed ∧ (∀ reset ∈ owed.aborts, reset.2.pair ≠ pair) ∧
          ∃ old, OwedAtOpening done nm pair owed.replies old ∧ passes pair old
    | .sendReply _ a diffserv reply bytes => reply.header.flags.syn = true →
        ∃ owed before a' after, owes = some owed ∧ owed.replies = before ++ .reply a' diffserv reply bytes :: after ∧
          a'.source = a.source ∧ a'.destination = a.destination ∧
          (∀ earlier ∈ before, earlier.way ≠ (a.destination, a.source, diffserv)) ∧ passes a.pair before
    | .cookieOwe _ a .. => ∃ owed, owes = some owed ∧ ∀ reset ∈ owed.aborts, reset.2.pair ≠ a.pair
    | _ => True

/-! ## A right host -/

/-- An active OPEN, an ACK with a wrong number that is answered with a reset, and the SYN while that reset waits. -/
def laterReset (t nm : Nat) (address : Option HostForm.Address) (bound : Bool) (route : Option (List Nat)) (opens : Option Opens)
    (pair : Lookup.Pair HostForm.Address) (ack : Rx) (from_ : RecvMore) (rst syn : Tx) (more more' : SendMore) :
    List TcpLayerTopJoin.TcpSettleEv :=
  [.base (.host (.conn nm ⟨none, opens, .entry (.user t (.openActive address bound route))⟩)),
    .base (.connRstOwe t nm pair ack from_ rst more), .base (.host (.conn nm ⟨some pair, none, .entry (.sent syn more')⟩))]

/-- **A reset that came to be owed after the OPEN does not hold the SYN back**, whatever hops the two go by. -/
theorem laterReset_allowed {o : Offsets} {s : Settings} {r : Records} {t nm address bound route opens pair ack from_ rst syn more more'}
    (log : r.tcpLog = laterReset t nm address bound route opens pair ack from_ rst syn more more') : ResetsFirst o s r := by
  intro done e later cut
  rw [log, laterReset] at cut
  match done, cut with
  | [], cut => cases cut; trivial
  | [_], cut => cases cut; trivial
  | [_, _], cut =>
    cases cut
    exact fun _ => ⟨pair, _, rfl, rfl, List.forall_mem_nil _, [], ⟨[], _, [_], _, _, rfl, beq_self_eq_true nm, by simp [opensConnection],
      rfl, List.forall_mem_nil _, rfl, List.Sublist.refl _⟩, List.forall_mem_nil _⟩
  | _ :: _ :: _ :: _, cut => simp at cut

/-! ## Wrong hosts -/

variable {o : Offsets} {s : Settings} {r : Records}

/-- A reset with the type of service of the packet itself never goes by another next hop. -/
theorem HopsPart.other_service {st : IpEvolvedState} {e : IpNativeRoutedEv} {frame : StackBoundary.Frame} {service : Nat}
    (part : HopsPart s st e frame { pathIn frame with tos := service }) : service ≠ (pathIn frame).tos := by
  rintro rfl
  obtain ⟨_, _, itself, _, not⟩ := part
  exact not itself

/-- **One router for both types of service gives no exception**: IP's record has a run in which the reset may go to the SYN's
next hop. -/
theorem sharedRouter_refuted {n service : Nat}
    (shared : ∀ before e after frame, r.ipLog = before ++ e :: after → segmentsIn s before = n →
      (ipRules s).down e = [.frame frame] → ∃ st, ControlRun s.ip (ipStart s) before st ∧
        ∀ now, now = st.q.aged ∨ ipNativeRoutedTime s.ip e = some now →
          OrderedFirstHopWithStatic (hostConfigTaking (st.hostConfig s.ip) (sentFrom e)) st.tried4 st.routes6 st.q.paths now
            { pathIn frame with tos := service } frame.nextHop) : ¬ ByAnotherHop s r n service := by
  rintro ⟨before, e, after, frame, cut, count, -, sent, -, every⟩
  obtain ⟨st, run, goes⟩ := shared before e after frame cut count sent
  obtain ⟨now, at_, _, _, not⟩ := every st run
  exact not (goes now at_)

/-- The last opening in a log is one event of it. -/
theorem last_opening {α : Type} {opens : α → Bool} {a b c d : List α} {x y : α} (same : a ++ x :: b = c ++ y :: d) (x_ : opens x = true)
    (y_ : opens y = true) (none_ : ∀ e ∈ b, opens e = false) (none' : ∀ e ∈ d, opens e = false) : a = c ∧ x = y ∧ b = d := by
  obtain ⟨m, rfl, right⟩ | ⟨m, rfl, right⟩ := List.append_eq_append_iff.mp same
  · cases m with
    | nil => cases right; exact ⟨(List.append_nil _).symm, rfl, rfl⟩
    | cons z m => cases right; exact absurd y_ (by simp [none_ y (by simp)])
  · cases m with
    | nil => cases right; exact ⟨List.append_nil _, rfl, rfl⟩
    | cons z m => cases right; exact absurd x_ (by simp [none' x (by simp)])

section

variable {done before since later : List TcpLayerTopJoin.TcpSettleEv} {opening : TcpLayerTopJoin.TcpSettleEv} {atOpening owed : OwedState}
  {nm : Nat} {pair : Lookup.Pair HostForm.Address} {opens : Option Opens} {tx : Tx} {more : SendMore}

open Classical in
/-- **A host whose SYN passes a reset of its pair that was owed when the connection opened is refused**, when the two have the same next
hop, whatever their types of service. The reset is one of those if the queue has it more often than it came to be owed since. -/
theorem synPasses_refuted {reset : QueuedReply} (log : r.tcpLog =
      done ++ .base (.host (.conn nm ⟨some pair, opens, .entry (.sent tx more)⟩)) :: later)
    (cut : done = before ++ opening :: since) (opened : opensConnection nm opening = true)
    (last : ∀ e ∈ since, opensConnection nm e = false) (was : owedState (TcpLayerTopJoin.project before) = some atOpening)
    (state : owedState (TcpLayerTopJoin.project done) = some owed)
    (waits : (queuedBy atOpening (TcpLayerTopJoin.project since)).count reset < owed.replies.count reset)
    (is : isReset reset = true) (its : reset.pair = pair) (syn : tx.seg.header.flags.syn = true)
    (same : ¬ ByAnotherHop s r (done.flatMap (tcpRules o s).down).length (serviceOf reset)) : ¬ ResetsFirst o s r := by
  intro first
  obtain ⟨_, _, ⟨⟩, owes, -, old, ⟨_, _, _, _, _, cut', opened', last', was', -, queue, came⟩, passes⟩ := first _ _ _ log syn
  cases state.symm.trans owes
  obtain ⟨rfl, rfl, rfl⟩ := last_opening (cut.symm.trans cut') opened opened' last last'
  cases was.symm.trans was'
  have few := came.count_le reset
  rw [queue, List.count_append] at waits
  exact same (passes _ (List.count_pos_iff.mp (by omega)) is its)

/-- **The run of `laterReset` with the reset owed before the OPEN is refused**, when the reset and the SYN have the same next hop. -/
theorem earlierReset_refuted {t id : Nat} {address : Option HostForm.Address} {bound : Bool} {route : Option (List Nat)} {ack : Rx}
    {from_ : RecvMore} {rst : Tx} {more' : SendMore} (log : r.tcpLog = [.base (.connRstOwe t id pair ack from_ rst more'),
      .base (.host (.conn nm ⟨none, opens, .entry (.user t (.openActive address bound route))⟩)),
      .base (.host (.conn nm ⟨some pair, none, .entry (.sent tx more)⟩))])
    (is : rst.seg.header.flags.rst = true) (from' : rst.seg.header.srcPort = pair.localSocket.port)
    (to_ : rst.seg.header.dstPort = pair.remoteSocket.port) (syn : tx.seg.header.flags.syn = true)
    (same : ¬ ByAnotherHop s r 0 (4 * more'.diffserv)) : ¬ ResetsFirst o s r :=
  synPasses_refuted (done := [_, _]) (before := [_]) (since := []) log rfl (beq_self_eq_true nm) (List.forall_mem_nil _) rfl rfl
    (reset := .conn pair.localSocket.address pair.remoteSocket.address rst more') (by simp [queuedBy, TcpLayerTopJoin.project])
    is (by simp only [QueuedReply.pair, from', to_]) syn same

/-- **The same after a cookie is refused**: a reset is owed, the ACK of a cookie opens the connection, and its own SYN,ACK goes first. -/
theorem cookieOpensAfterReset_refuted {t id : Nat} {ack syn_ : Rx} {from_ from' : RecvMore}
    {rst : Tx} {more' : SendMore} (log : r.tcpLog = [.base (.connRstOwe t id pair ack from_ rst more'),
      .base (.host (.conn nm ⟨some pair, none, .rebuilt (.received syn_ from')⟩)),
      .base (.host (.conn nm ⟨some pair, none, .entry (.sent tx more)⟩))])
    (is : rst.seg.header.flags.rst = true) (source : rst.seg.header.srcPort = pair.localSocket.port)
    (to_ : rst.seg.header.dstPort = pair.remoteSocket.port) (syn : tx.seg.header.flags.syn = true)
    (same : ¬ ByAnotherHop s r 0 (4 * more'.diffserv)) : ¬ ResetsFirst o s r :=
  synPasses_refuted (done := [_, _]) (before := [_]) (since := []) log rfl (beq_self_eq_true nm) (List.forall_mem_nil _) rfl rfl
    (reset := .conn pair.localSocket.address pair.remoteSocket.address rst more') (by simp [queuedBy, TcpLayerTopJoin.project])
    is (by simp only [QueuedReply.pair, source, to_]) syn same

/-- **A host that puts the reset in the queue only after the connection opened gains nothing by it.** -/
theorem resetOutsideQueue_refuted {id : Nat} {reset : QueuedReply} (log : r.tcpLog =
      done ++ .base (.host (.conn nm ⟨some pair, opens, .entry (.sent tx more)⟩)) :: later)
    (cut : done = before ++ opening :: since) (opened : opensConnection nm opening = true)
    (last : ∀ e ∈ since, opensConnection nm e = false) (was : owedState (TcpLayerTopJoin.project before) = some atOpening)
    (waits : (id, reset) ∈ atOpening.aborts) (its : reset.pair = pair) (syn : tx.seg.header.flags.syn = true) : ¬ ResetsFirst o s r := by
  intro first
  obtain ⟨_, _, ⟨⟩, -, -, _, ⟨_, _, _, _, _, cut', opened', last', was', outside, -⟩, -⟩ := first _ _ _ log syn
  obtain ⟨rfl, rfl, rfl⟩ := last_opening (cut.symm.trans cut') opened opened' last last'
  cases was.symm.trans was'
  exact outside _ waits its

end

/-- **A host that aborts a connection, dials the same pair again and sends the SYN while the reset is not even in the queue is
refused**, by whatever next hops the two go. -/
theorem dialsBeforeReset_refuted {old new : Nat} {pair : Lookup.Pair HostForm.Address} {rst syn : Tx} {more more' : SendMore}
    (log : r.tcpLog = [.base (.abortOwe 0 old pair rst more), .base
        (.host (.conn new ⟨some pair, none, .entry (.sent syn more')⟩))])
    (from_ : rst.seg.header.srcPort = pair.localSocket.port) (to_ : rst.seg.header.dstPort = pair.remoteSocket.port)
    (opens : syn.seg.header.flags.syn = true) : ¬ ResetsFirst o s r := by
  intro first
  obtain ⟨_, _, ⟨⟩, owes, row, -⟩ := first [.base (.abortOwe 0 old pair rst more)] _ [] log opens
  obtain rfl := Option.some.inj owes
  exact row _ (List.mem_singleton.mpr rfl) (by simp only [QueuedReply.pair, from_, to_])

/-- **A host that owes a cookie while an older reset of its pair is not even in the queue is refused.** -/
theorem cookieBeforeReset_refuted {nm t diffserv : Nat} {pair : Lookup.Pair HostForm.Address} {rst : Tx} {more : SendMore}
    {a : HostForm.Arriving} {reply : Segment} {bytes : Bytes}
    (log : r.tcpLog = [.base (.abortOwe 0 nm pair rst more), .base (.cookieOwe t a diffserv reply bytes)]) (its : a.pair = pair)
    (from_ : rst.seg.header.srcPort = pair.localSocket.port) (to_ : rst.seg.header.dstPort = pair.remoteSocket.port) :
    ¬ ResetsFirst o s r := by
  intro first
  obtain ⟨_, owes, row⟩ := first [.base (.abortOwe 0 nm pair rst more)] _ [] log
  obtain rfl := Option.some.inj owes
  exact row _ (List.mem_singleton.mpr rfl) (by simp only [its, QueuedReply.pair, from_, to_])

end

end StackAccept
