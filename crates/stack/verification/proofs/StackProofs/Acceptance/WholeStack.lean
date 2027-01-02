import StackProofs.Acceptance.DatagramSizes
import StackProofs.Acceptance.Late
import StackProofs.Acceptance.Messages
import StackProofs.Acceptance.NextHop6
import StackProofs.Acceptance.Reads
import StackProofs.Acceptance.ProgramTrace
import StackProofs.Acceptance.PublicNetStart
import StackProofs.Acceptance.ResetsFirst

/-! # The whole stack, from the calls a program makes

`ProgramMeetsRfc` is the statement the whole-stack proof must reach. There are functions of
the secret, the addresses and the ports, and one way to read an option that a SYN has twice (`Offsets`),
the same in every run, such that for every network the constructors make and every finite sequence of public calls on it, with whatever
arguments and each on whatever device, of whatever type, the program hands it (`ProgramTrace`), there are records of
link, IP, UDP and TCP that start empty and for which, after every call:

* each layer's record is allowed by the rules of that layer at the settings asked for, and what one
  layer handed the next is what the next one took (`Crossed`); no layer left a packet alone that its
  rules make it take (`LeftOnly`); every ICMP, IGMP and MLD message is owed for an event on record
  (`ControlRun`), and the answers to plain Echo Requests and to packets that nobody takes are read from the frames too (`MessagesAnswered`);
* a UDP datagram that goes is one packet, which its destination takes (`InOnePiece`), and of each that IP refused as too long the
  socket is told the length that would have gone (`EachTold`);
* a packet that the host sends to an address of its own crosses no link: it arrives at once, as it was sent, and neither the frames
  nor Link's record have it (`Crossed.inside`; RFC 1122 3.2.1.3). Only a bare IP device that is a loopback carries it;
* no connection and no listener ends because a resource manager asked for it: this host has none
  (`RecordsHold.unreclaimed`);
* a listener that no SYN reached is over only when its program ended it (`RecordsHold.listens`);
* the frames on record are the ones the device gave and took in that very call, and a packet that
  Link took is in a frame that went out (`CallShows.frames`, `carried`);
* an IPv4 frame on Ethernet goes to the hardware address of the next hop, by the addresses and the routes the
  program set, the neighbours that it or the wire named, and the Redirects that came: each counts only for the destination that it
  quotes, and only from the router that the host uses for it (`StationsRight`);
* every event is at the clock of its call, and no deadline is missed that the call could still meet
  (`OnClock`);
* a poll that sends does all that is due at its time, however late the program polls and whatever was
  missed before, for every connection, also one the program gave up (`Late`), and leaves nothing that
  may go (`NothingLeft`), but in a poll in which the device refused a frame (`Step.noRoom`): what stands behind
  the refused one may stay until the next poll (`Sent.lean` says why). What TCP and UDP
  have to send may stay too when 64 of their packets went inside the host in it (`InsideFull`). In any other poll
  nothing is excused, and no refused length counts that no frame could have there (`CallShows.asked`, `cause`);
* a setting changes only by the call that asks for it, and is in force after it (`SettingsAsked`,
  `InForce`);
* every answer the program got is true of the records (`Tells`), and a call that was refused has a
  reason that `Refused.lean` names;
* `poll_at` and `poll_delay` name a time that is in time for all that is owed, and in a later
  millisecond when the last poll, at this very time, left nothing (`WakesFor`); a poll that says no
  socket changed changed none (`PollSays`);
* a call that only reads gives what the program set, or for the status of a socket what TCP's and
  UDP's records say of it (`ReadsTrue`).

A run is read as a list of `Step`s: the call, its answer, the frames, the lengths the device refused,
the clock and the addresses, each as a program or its device can read it (`StepOf`). The statement is
over `shows`, what a stack shows of each run, so a stack that answers or sends otherwise is another
instance of the same text. `StepOf` is the native one.

## What it names

* From the proofs of the stack, the public interface alone: a public call with its answer
  (`PublicCall`, `loanReturned`), a sequence of them (`ProgramTrace`), what the constructors make
  (`PublicNetStart`), and the storage and the device a network may have (`PublicProfile`, with the
  laws of a storage and the state `EgressState` it is over). A call carries the equation that the
  native function gave this answer, so these are what "a run" means.
* Link's settings that change are written here (`LinkRules.lean`), over the rules of one setting in
  `crates/layers/link/verification/rfc-form`. The rules of IP, TCP and UDP stand in the same folders of their
  layers, over `rfc/`, and not in `rfc/` itself.
* Beside the calls, these functions of the code: the reads of the interface's clock and addresses; the
  calls of the public `Device` trait and its capabilities; and of a storage its number of TCP and of
  UDP rows, its list of addresses (`ReadsAs`) and its `BOOTSTRAP`.
* From the proofs of the layers, beside their rules and the readings of what passes between them:
  how IP's settings read as octets (`cidr6Of`, `routerOf`), UDP's settings and what `rfc/udp` asks to
  know of them (`UdpLayerSim.Cfg`, `hostAddressesOf`, `sendFactsOf`, `hostViewOf`), an address as UDP
  writes it (`toAddress`, `SameIp`), and the sizes TCP offers on a device (`tcpDeviceMms`,
  `tcpShiftFor`).

## What it does not say

* The two sizes `udp_max_sizes` gives: they are `ProgramCall.other`,
  and only that they change nothing is said. Of `source_for` for IPv6, that the address is one of the
  interface, and not that it is the best by RFC 6724. Of the octets a UDP socket holds to read, only
  that the next datagram is among them.
* A program that drives the `stack` crate itself, without `net`, can give a call another socket set than the
  one it gave before, or put the tables of one set into another: a run here has one interface and one set.
* That a call returns at all: that is `public_net_calls_return`.
* That a run is infinite, or that a connection makes progress for ever: a run here is finite.
* Why the permission to send from 0.0.0.0 was refused (`udpPermission`): no call reads the reason.
* Which of the routes given to `set_routes` is the default router and which are kept as routes: the
  statement takes them as the interface shows them after the call. `StationsRight` reads the routes of
  the call itself.
* That nobody can guess the offsets (RFC 6528, RFC 7323, RFC 4987, RFC 6056): that is no fact about
  one run. Link draws its reachable time at random; the statement keeps it to the range of RFC 4861
  6.3.2.
* A poll may say that something changed when the program sees no change. It is only a hint.
* A keep-alive after the first, the end of a connection for want of answers to keep-alives or probes,
  and a Router Solicitation after the first: their times are asked only by the layers' rules, so not
  after a deadline was missed.
* A poll in which the device refused a frame is excused from what it still owes to send, whichever frame that
  was. That those before the refused one went is asked in the plain case of `MessagesAnswered` for a program that never had
  a socket, where the order is known; the RFCs give none between the frames of different sockets and layers. With a socket an answer
  may stay in such a poll, and goes in the first later one without a refusal, if till then nothing else came and
  no call ended `Program.since`. Nor is it shown that the refused
  length is that of a frame that waits: only that the link carries it (`asked`), and that a host with
  nothing long to say asks for no more than 310 octets (`cause`). In both this asks less than Linux does, where only
  what stands behind the refused packet waits, and the driver refuses a packet of the queue.
* That what waits goes in the end when the device refuses a frame in every poll. For the answers in the plain case of
  `MessagesAnswered` there is only a bound on the frames of TCP and UDP that may pass them by. No clause says that a segment or
  a datagram goes that a full poll or a full device kept back. The code lets it take turns with the messages of IP and Link and
  with what other sockets send. Tests run that (`answers_in_turn.rs`, `resets_in_turn.rs`, `lookup_among_known.rs`), and it is
  not proved. IP's other messages may wait for ever behind the reports of groups, as when the program joins or leaves a group
  before each poll and the device takes one frame a poll.
* That a shorter frame goes when a longer one before it is refused.
* That a packet which IP left alone because its ring of owed messages was full (`IpBusy`) is offered
  to it again: such a packet may be lost.
* That a frame which Link left alone because its places for answers were all taken (`LinkBusy`) is offered to it again: such a
  question may be lost.
* That a segment which TCP left alone because its queue of owed resets was full is offered to it again: such a
  segment may be lost, and then no reset goes for it. TCP's rules let it leave a segment that may owe a reset for
  as long as they are not finished, so not only while that queue is full. A SYN that owes none it may leave only
  while the resets of its pair do not fit in that queue (`TcpBusy`).
* `NoSyn.over` takes an unanswered question for any next hop as a cause, not for the path's own alone.
* `LinkEvent.dropped`, a reply dropped for an address the host gave up, is an act of Link's own, and is
  allowed only when the address is not held.
* When IP is told that an ARP lookup failed, if the program took away the last IPv4 address during it (`ArpLate`).
* The clauses that read octets are the plain cases. `StreamGone` is for the first octets of a connection
  over IPv4 after an answer without options; `ResetCame` and `OctetsCame` are for bare IPv4, a
  header without options, and the first segments of a connection of which nothing came inside the host (no SYN, for a reset);
  `SynAgain` is for bare IP; the
  retransmission of a SYN on Ethernet is judged by TCP's record (`TcpLate`).
* Data that waits while the octet of a zero window probe is not acknowledged: when the window then
  opens by a few octets, no clause says how soon they go (`Waits` in `Late.lean`), so the stack's delay
  till the next probe is not refused.
* What `now` and the addresses of the interface read as is judged by the same functions of the code
  that a step is read by.
* A source the host holds only through `any_ip` counts as not held, so nothing is asked of what
  waits to go from it, but for a datagram: it waits for its next hop.
* The sizes of Link's tables are written out in `linkSettings`, but for the places for neighbours and notices, which are
  as many as the program gave: a change of a size there is a change of this text.
* A packet that IP or Link refuses to send has the reasons of their own rules (`SendRefusable`,
  `SendResultUp4`, `SendResultUp6`).
* Where a socket takes its memory when it opens: that the storage was asked, and on which table, when a call answers that
  it has no memory for a socket. Not proved, because a run shows the tables before and after a call, and neither the
  requests to the storage nor the tables between. For one TCP socket, and for a listener with a backlog of one, `deniedBy`
  says that the storage refuses on the table before the call. For a listener with a longer backlog it says only that there
  is a table on which the storage refuses, so a stack that turns such a listener down while there was memory is not
  refused here. For `accept`, and for a UDP socket opened while closed ones still have datagrams to send, it says also that
  the refusal left the table that the call left. Where places keep the memory they came with, nothing of this is open: such
  an answer means that all of them are taken or too small, whatever the backlog (`turned_down_refuted`).
* The octets of the messages IP owes are read from the frames in the plain case alone (`MessagesAnswered`): Echo
  Replies, Port Unreachable and Protocol Unreachable over bare IPv4, when nothing else came since nothing was owed. Every other
  message is judged by IP's rules (`ControlRun`), and there nothing says that the reason they give for one that left unsent is
  the true one.
* The next hop is read from the frames for IPv4 alone, and `NextHop.lean` says what else it leaves out.
* `Given6` counts an address that Link was asked to take and refused, as after four duplicates: such an
  address is shown by the interface and never tested.

## What it refuses

`WholeStackWrong.lean` and the `Wrong*.lean` files beside it have the wrong stacks this refuses, and
`real_use` is a real use. Three of them end a poll too early: `neverSends`, in which the device refused nothing;
`staleRefusal`, in which it refused nothing but had refused a frame in the poll before; and `blames`, which keeps
back a reply that stands before the refused one. The `Control*Wrong.lean` files refute less: no record of IP's rules explains a host that
is handed one datagram for a closed port and answers with those frames. No theorem carries that to this
statement. `WrongEcho.lean` and `WrongUnreachable.lean` refute such stacks from the program's calls, for the
messages of `MessagesAnswered`, and `WrongHop.lean` one whose datagram goes to a station that is not the next hop.
`WrongLeftAnswers.lean` has polls in which an answer stays behind too long.
`WrongRedirect.lean` has one that sends every datagram to one router after a Redirect for a single destination.
`WrongOldRoute.lean` has one that answers by a route that had expired before the packet came.

No wrong stack breaks a duty that needs an open connection with data in flight (`TcpLate.again`, `ack`,
`probe`, `override`, `keepAlive`, `ShouldEnd`), one of a connection given up, or one of Link's or IP's
timers (`Late.link`, `Late.ip`): they are asked, and only the native run tries them. None breaks `InForce.link6`, that Link is asked to
take every IPv6 address shown. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerHost IpLayerTop UdpLayerTop Machines Machines.Calls
open TcpProtoSpec (ended entries proj)
open TcpProtoSpec.HostForm (names)
open TcpProtoSpec.HostCalls
  (CallsBelow MayOweReset SynBehindResets tcpEndpointConfig tcpHostConfig tcpNameId toHostLog)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

noncomputable section

/-! ## The records -/

/-- When TCP may leave a segment alone: its rules are not finished, and the segment may owe a reset, or it is a SYN and the
resets that go before its answer do not all fit in the places the host has for resets. -/
def TcpBusy (o : Offsets) (s : Settings) (log : List TcpLayerTopJoin.TcpSettleEv)
    (b : CallsBelow fictionet_interface_datagrams.IcmpMessage) : Prop :=
  let log' := TcpLayerTopJoin.project log
  ¬ (tcpRules o s).Finished log ∧
    (MayOweReset (tcpHost o (s.after log)) s.tcpKey 0 tcpEndpointConfig (s.cookieKey.map o.cookie) log' b ∨
      ∃ st first, SynBehindResets log' b st first ∧ s.tcp.resets.val < st.replies.length + first.length)

/-- When Link may leave a frame alone: its rules are not finished, the places it has for the answers it owes are all taken, and
the frame asks for one more. -/
def LinkBusy (s : Settings) (log : List LinkEvent) (b : _root_.Link.Calls.Below) : Prop :=
  ¬ (linkRules s).Finished log ∧ ∃ q, Machines.Rfc.Runs (· = LinkHost.first s.link) (LinkStep s.link) log q ∧
    q.state.NoPlaceFor s.linkAnswers b

/-- The records meet the rules of the four layers. -/
structure RecordsHold (o : Offsets) (s : Settings) (r : Records) : Prop where
  crossed : Crossed o s r
  control : IpNow s r fun _ => True
  linkLeft : LeftOnly (linkRules s) _root_.Link.Calls.linkReading (LinkBusy s) r.linkLog r.linkEvents
  ipLeft : LeftOnly (ipRules s) RfcFormIpReading.ipReading (IpBusy s.ip (ipStart s)) r.ipLog r.ipEvents
  tcpLeft : LeftOnly (tcpRules o s) TcpLayerTopJoin.tcpReadingWithSettle (TcpBusy o s) r.tcpLog r.tcpEvents
  /-- Every connection on record can be read with the option values that the host takes (`Took`): of one that cannot,
  `ConnectionNow` is false for ever, and no duty would bind it. -/
  read : ∀ nm, tcpNameId nm ∈ names (toHostLog (TcpLayerTopJoin.project r.tcpLog)) →
    ConnectionNow o s r nm fun _ _ => True
  /-- No connection and no listener ends because a resource manager asked for it (`Entry.reclaimed`, RFC 6429 1): this host has none.
  With that entry on record one could end for no cause outside the record, and its program would not be told of any.
  This is a promise of this host beyond the RFC: RFC 6429 lets a system that runs short of memory abort connections, those behind
  a closed window too ("in the same way as any other connection"). -/
  unreclaimed : ∀ nm x t, .conn nm x ∈ toHostLog (TcpLayerTopJoin.project r.tcpLog) → x.ev ≠ .entry (.reclaimed t)
  /-- A listener that no SYN reached is not over unless its user closed, aborted or released it: LISTEN has no timer, and only a
  segment moves it on (RFC 9293 3.3.2, Figure 5). The RFC has one call that does so too: a SEND on a listener whose passive OPEN named
  the remote socket makes it active (3.10.2). Here a passive OPEN names none, so a SEND on a listener is answered "error: remote
  socket unspecified" and the listener stays (`rfc/tcp/DEVIATIONS.md`, "A passive OPEN names no remote socket"). -/
  listens : ∀ nm, ¬ ConnectionNow o s r nm fun _ log =>
    ended (proj (entries log)) = true ∧ pastListen log = false ∧ userEnded log = false
  /-- UDP takes every packet. -/
  udpLeft : ∀ b, .offered b ∉ (ordinaryIn r.udpLog)
  /-- A datagram that goes is one packet, which its destination takes, and of one that IP refused as too long the socket is told
  what would have gone. -/
  udpSizes : InOnePiece s r ∧ EachTold s r
  /-- No SYN of a connection passes a reset that was owed for its pair when it opened and may go by the same next hop. -/
  resetsFirst : ResetsFirst o s r

/-! ## The time -/

/-- The rules with every event that `asked` picks out as a call from above. A record is finished in time
by what the layer itself does, and a setting that nobody asked for is not that. Every duty in time is
asked both by the rules as they are and by these. -/
def withAsked {E B U W D : Type} (rules : Machines.Rfc E B U W D) (asked : E → Bool) : Machines.Rfc E B U (Option W) D where
  Allowed := rules.Allowed
  Finished := rules.Finished
  below := rules.below
  above e := if asked e then [none] else (rules.above e).map some
  up := rules.up
  down := rules.down
  time := rules.time
  Due := rules.Due
  controlOnly := rules.controlOnly
  Defers := rules.Defers
  Waits := rules.Waits

/-- An address, a route, a group, `any_ip` or the reassembly timeout, set at IP. -/
def ipAsked : IpNativeRoutedEv → Bool
  | .evolved (.commit _) | .evolved (.setting _) | .evolved (.configuredReconfig6 ..) => true
  | _ => false

/-- The rules of Link and of IP as they bind in time. -/
def linkDuties (s : Settings) := withAsked (linkRules s) LinkEvent.asked

def ipDuties (s : Settings) := withAsked (ipRules s) ipAsked

/-- The events `more` of a call at `now` milliseconds are at that time, or at the last one on
record if that is later, and no deadline is missed that could still be met. -/
structure OnClock {E B U W D : Type} (rules : Machines.Rfc E B U W D) (log more : List E) (now : Nat) : Prop where
  «at» : rules.At (max now (rules.latest log)) more
  onTime : OnTime rules log more (max now (rules.latest log)) (max now (rules.latest log))

/-- All that was due at `now` is done: what can still be finished from the next millisecond on
could be before the call only by what the call did. -/
def AllDone {E B U W D : Type} (rules : Machines.Rfc E B U W D) (log more : List E) (now : Nat) : Prop :=
  OnTime rules log more (max now (rules.latest log) + 1) (max now (rules.latest log))

/-- A poll that sends. -/
def sends : ProgramCall → Bool
  | .poll .. | .pollEgress .. => true
  | _ => false

def polls : ProgramCall → Bool
  | .poll .. | .pollEgress .. | .pollOne .. => true
  | _ => false

/-- TCP has the time of the call after it: of every poll, and of a list of addresses that is taken. That IP has heard of the
addresses after such a list is said for a program of `net` (`told` and `held` in `NetProofs/Acceptance/NetworkCalls.lean`). -/
def setsTcpClock : ProgramCall → Bool
  | .addresses _ answer => answer
  | call => polls call

/-- A connection runs: of a socket the program has, or of one it gave up that is not over. -/
def ConnectionRuns (g : Program) : Prop := g.tcps ≠ [] ∨ g.leaving ≠ []

/-- The time TCP has after the call: that of the call for every poll, whatever the device did in it, and for a list of
addresses that is taken. No other call moves it. A later call on a socket runs at this time. -/
def TcpClock (g : Program) (step : Step) (next : Nat) : Prop :=
  next = if setsTcpClock step.call then msOf step.now else g.tcpNow

/-- The clock of the call: a poll sets it to the time it was given, unless that is earlier, and no
other call moves it. -/
def Clocked (g : Program) (step : Step) : Prop :=
  step.now = match step.call with
    | .poll asked _ | .pollEgress asked _ | .pollOne asked _ => max g.now asked.micros.val
    | _ => g.now

/-! ## When it next needs a poll -/

/-- `t` milliseconds is a deadline of the layer: its record can still meet the RFC by what the
layer does before `t`, and no longer by what it does from `t` on. -/
def Deadline {E B U W D : Type} (rules : Machines.Rfc E B U W D) (log : List E) (t : Nat) : Prop :=
  rules.Recoverable log (rules.latest log) ∧ ¬ rules.Recoverable log t

/-- `due` is before `t` milliseconds, or, when `t` has passed at the time `from_`, it is `from_`.
Both are in microseconds. -/
def Before (from_ : Int) (due : Option Int) (t : Nat) : Prop :=
  ∃ at_, due = some at_ ∧ if from_ < (t : Int) * 1000 then at_ < (t : Int) * 1000 else at_ = from_

/-- The time a call counts from: the one it was given, or the interface's in whole milliseconds when
that is later. -/
def countsFrom (now asked : Int) : Int :=
  if asked / 1000 < now / 1000 then now / 1000 * 1000 else asked

/-- The answer `due` to "when is the next poll needed", counted from `from_`, is in time for all
that the records owe, missed before or not, and is `from_` when something can go now. It is in a later
millisecond than `from_` when the last poll left nothing: every duty is at a whole millisecond, and a
program that waits as long as it is told never polls for ever at one time. The last millisecond of the
clock, 2^64 - 1 microseconds, has no later one that a poll could be given.

For data that waits for a larger window the question counts as a poll at `from_`: a call of the program that left it
waiting has no time of its own (`TcpLate.override`), and the next poll must come before the timeout from now on is over. -/
structure WakesFor (o : Offsets) (s : Settings) (r : Records) (g : Program) (step : Step) (from_ : Int)
    (due : Option Int) : Prop where
  link : ∀ t, Deadline (linkRules s) r.linkLog t ∨ Deadline (linkDuties s) r.linkLog t → Before from_ due t
  ip : ∀ t, Deadline (ipRules s) r.ipLog t ∨ Deadline (ipDuties s) r.ipLog t → Before from_ due t
  tcp : ∀ t, Deadline (tcpRules o s) r.tcpLog t → Before from_ due t
  /-- What was late before `from_`, and at `from_` waits for something else or was given up, asks for no poll: none could
  send it. -/
  late : ∀ t, msOf from_ ≤ t → Late o s r (g.polledAt ++ [(msOf from_, r)]) False False t → Before from_ due (t + 1)
  now : due = some from_ ∨ NothingLeft o s r g False False step.addressing from_
  /-- A packet that waits because no request for its hop may go yet is asked for as soon as one may. Where the host may choose
  among several hops, that is asked only while Link looks up none of them, and for the time from which each may be asked for:
  the records do not say which the host took. -/
  spaced : ∀ who, (∃ hop, Wants o s r g step.addressing (msOf from_) hop who ∧ NoRequestYet s r (msOf from_) hop) →
    (∀ hop, Wants o s r g step.addressing (msOf from_) hop who → ¬ LinkWaits s r hop) →
    ∀ t, msOf from_ < t → (∀ hop, Wants o s r g step.addressing (msOf from_) hop who → ¬ NoRequestYet s r t hop) →
      Before from_ due (t + 1)
  /-- The same for the first message of IP, in one run of its rules, as in `NothingLeft.messages`: they leave open whether a
  Redirect moves a message that is owed (`RedirectRerouted4`). -/
  spacedMessage : IpNow s r fun st => ∀ f rest, st.q.owed = f :: rest →
    NoRequestYet s r (msOf from_) f.nextHop → ¬ LinkWaits s r f.nextHop →
      ∀ t, msOf from_ < t → ¬ NoRequestYet s r t f.nextHop → Before from_ due (t + 1)
  later : ∀ polled, g.settledAt = some polled → msOf polled = msOf from_ → msOf from_ < msOf (2 ^ 64 - 1) →
    ∀ at_, due = some at_ → msOf from_ < msOf at_

/-- No socket changed: TCP took no segment and has no report, and UDP handed nothing up. Closed sockets that have nothing
left to send may have given their queues back. -/
def NoSocketChanged (more : Records) : Prop :=
  belows more.tcpEvents = [] ∧ (∀ nm, reportsOn nm more.tcpEvents = []) ∧
    ∀ told ∈ ups (ordinaryIn more.udpLog), told = .answer (.inl (.inr (.refitted true)))

/-- What a poll, and a question for the next one, told the program. -/
def PollSays (o : Offsets) (s : Settings) (r more : Records) (g : Program) (step : Step) : Prop :=
  match step.call with
  | .poll _ .None | .pollEgress _ .None => NoSocketChanged more
  | .pollOne _ .None => step.read = []
  | .pollOne _ .PacketProcessed => step.read ≠ [] ∧ NoSocketChanged more
  | .pollOne _ .SocketStateChanged => step.read ≠ []
  | .wakeAt asked due => WakesFor o s r g step (countsFrom step.now asked.micros.val) (due.map (·.micros.val))
  | .wakeIn asked wait => WakesFor o s r g step (countsFrom step.now asked.micros.val)
      (wait.map fun d => countsFrom step.now asked.micros.val + ClockEnd.micros d)
  | _ => True

/-! ## The settings -/

/-- The groups a call joined or left on record, with the answer. -/
def groupsIn (log : List IpNativeRoutedEv) : List (MulticastCall × Bool) :=
  log.filterMap fun
    | .evolved (.setting (.group change)) => some (change.call, change.answer)
    | _ => none

/-- A group a host joins and leaves: 224.0.0.0/4 without 224.0.0.1, which it is always in (RFC 2236
6), or ff00::/8 without ff02::1 and the scopes 0 and 1, for which no report is ever sent (RFC 3810
6). -/
def JoinsAndLeaves (v6 : Bool) (group : Nat) : Prop :=
  if v6 then group / 2 ^ 120 = 255 ∧ 2 ≤ group / 2 ^ 112 % 16 ∧ group ≠ 0xff02 * 2 ^ 112 + 1
  else group / 2 ^ 28 = 14 ∧ group ≠ 224 * 2 ^ 24 + 1

/-- Why a join or a leave answers false: it is no such group, the host is in as many groups of the
family as it has places for, or it was not in the one it should leave; and an IPv6 group is on no link
under 1280 octets, where IPv6 does not run (RFC 8200 5). A join is refused too while every place for a report of
the family is spoken for, by a group joined or by one left whose report has not gone, `r` being the records before the call. -/
def GroupRefused (s : Settings) (r : Records) (joined : List (Bool × Nat)) : MulticastCall → Prop
  | .join4 group => ¬ JoinsAndLeaves false group.val ∨
      ((false, group.val) ∉ joined ∧ (8 ≤ (joined.filter fun x => !x.1).length ∨ IpNow s r fun st =>
        group ∉ leaving4 st.due ∧ 16 ≤ (joined.filter fun x => !x.1).length + (leaving4 st.due).length))
  | .join6 group => ¬ JoinsAndLeaves true group.val ∨ s.mtu.val < 1280 ∨
      ((true, group.val) ∉ joined ∧ (8 ≤ (joined.filter fun x => x.1).length ∨ IpNow s r fun st =>
        group ∉ leaving6 st.due ∧ 16 ≤ (joined.filter fun x => x.1).length + (leaving6 st.due).length))
  | .leave4 group => (false, group.val) ∉ joined
  | .leave6 group => (true, group.val) ∉ joined

/-- The addresses and routes of `change` are those the interface was given, and IP has as many places for IPv6 addresses as at
the start. With fewer it would give up an address that is still valid: "An address (and its association with an interface) becomes
invalid when its valid lifetime expires" (RFC 4862 5.5.4). -/
structure CommitAsked (addressing : iface.Addressing) (change : IpCommit) : Prop where
  addrs4 : change.addrs4 = addressing.v4.val.take addressing.n4.val
  configured6 : change.six.configured.map (·.cidr) =
    (addressing.v6.val.take addressing.n6.val).map IpLayerSend.cidr6Of
  gateway4 : change.gateway4 = addressing.routing.gateway4
  gateway6 : change.six.gateway = IpLayerSend.routerOf addressing.routing.gateway6
  routes4 : change.routes4 = addressing.routing.routes4.val.take addressing.routing.routes4_len.val
  routes6 : change.routes6 = addressing.routing.routes6.val.take addressing.routing.routes6_len.val
  places6 : change.room = noSix.places

/-- `a` is the broadcast address of the network of `c` (RFC 1122 3.2.1.3 (d)); a prefix of 31 or 32
has none (RFC 3021). -/
def BroadcastOf (c : fictionet_core.addresses.Cidr) (a : Nat) : Prop :=
  let size := 2 ^ (32 - c.length.val)
  isV6 c.address = false ∧ c.length.val < 31 ∧ a = valueOf c.address / size * size + (size - 1)

/-- A host may not hold it: a prefix longer than the address; for IPv4 an address of 0/8 or 127/8, a
group, a reserved one, the broadcast address of a network in the list, a network that takes in
255.255.255.255 (RFC 1122 3.2.1.3), or 169.254.255.255, the broadcast address of the Link-Local prefix (RFC 3927 2.6.2); for IPv6 the unspecified or the loopback address or a group (RFC 4291 2.5, 2.7). -/
def NotForHosts (all : List fictionet_core.addresses.Cidr) (c : fictionet_core.addresses.Cidr) : Prop :=
  let a := valueOf c.address
  widthOf (isV6 c.address) < c.length.val ∨
    (if isV6 c.address then a ≤ 1 ∨ a / 2 ^ 120 = 255
      else a / 2 ^ 24 = 0 ∨ a / 2 ^ 24 = 127 ∨ 224 ≤ a / 2 ^ 24 ∨ BroadcastOf c (2 ^ 32 - 1) ∨ a = 0xA9FEFFFF ∨
        ∃ other ∈ all, BroadcastOf other a)

/-- The addresses of one family that a call asked for, in order. -/
def askedOf (asked : List fictionet_core.addresses.Cidr) (v6 : Bool) : List (Nat × Nat) :=
  (asked.filter fun c => isV6 c.address = v6).map fun c => (valueOf c.address, c.length.val)

/-- A hardware address of one station (IEEE 802). -/
def OneStation (address : Std.Array U8 6#usize) : Prop :=
  octet address.val 0 % 2 = 0 ∧ ∃ b ∈ address.val, b ≠ 0#u8

/-- The IPv4 addresses the interface shows, its IPv6 addresses, and the broadcast addresses of its
IPv4 networks (RFC 1122 3.2.1.3 (d); a prefix of 31 or 32 has none, RFC 3021), in octets. -/
def shown4 (addressing : iface.Addressing) : List (List UInt8) :=
  (heldBy addressing false).map fun c => FictionetSpec.Ip.natBytes 4 c.1

def shown6 (addressing : iface.Addressing) : List (List UInt8) :=
  (heldBy addressing true).map fun c => FictionetSpec.Ip.natBytes 16 c.1

def broadcasts4 (addressing : iface.Addressing) : List (List UInt8) :=
  ((heldBy addressing false).filter (·.2 < 31)).map fun c =>
    FictionetSpec.Ip.natBytes 4 (c.1 / 2 ^ (32 - c.2) * 2 ^ (32 - c.2) + (2 ^ (32 - c.2) - 1))

/-- The interface's addresses go to Link in this call: it set them, or routes were set and no poll
came since. -/
def Resets (g : Program) (call : ProgramCall) : Prop :=
  (∃ asked, call = .addresses asked true) ∨ (g.routesSet = true ∧ match call with
    | .poll .. | .pollEgress .. | .pollOne .. => True
    | _ => False)

/-- Why Link did not learn a neighbour the program named: there is no Ethernet, the address is not of
one station, the table has this same pair already, confirmed and merged at this very time, or the places of the table
are all taken: by a pair, by a request with no answer, or by the time of a request made less than a second ago, which
spaces the next one (RFC 1122 2.3.2.1). -/
def NotLearned (s : Settings) (r : Records) (address mac : List UInt8) : Prop :=
  s.medium = .Ip ∨ 224 ≤ (address.headD 0).toNat ∨ LinkNow s r fun q => address ∈ q.broadcasts ∨
    (∃ entry ∈ q.state.arp.table, entry.1 = ⟨_root_.Link.Eth.etherTypeIPv4, address, mac⟩ ∧
      entry.2.confirmed = true ∧ q.state.arp.clock ≤ entry.2.merged) ∨
    ((∀ entry ∈ q.state.arp.table, entry.1.spa ≠ address) ∧
      s.neighbours ≤ q.state.arp.table.length + q.state.arp.unanswered.length +
      (q.state.arp.asked.filter fun x => decide (q.state.arp.clock < x.2 + 1000 ∧ x.1 ∉ q.state.arp.unanswered.map Prod.fst ∧
        x.1 ∉ q.state.arp.table.map (·.1.spa))).length)

/-- A setting changes on record only as the call, or an earlier one, asked; and one that was
refused was one no host may have. -/
structure SettingsAsked (s : Settings) (g : Program) (r : Records) (step : Step) (more : Records) : Prop where
  groups : ∀ change answer, (change, answer) ∈ groupsIn more.ipLog → step.call = .group change answer
  joined : ∀ change answer, step.call = .group change answer →
    (groupsIn more.ipLog = [(change, answer)] ∨ (answer = false ∧ groupsIn more.ipLog = [])) ∧
      (answer = false ↔ GroupRefused s r g.groups change)
  commits : ∀ change, .evolved (.commit change) ∈ more.ipLog → CommitAsked step.addressing change
  anyIp : ∀ on reading, .evolved (.setting (.anyIp on reading)) ∈ more.ipLog → step.call = .anyIp on
  timeout : ∀ ms answer, .evolved (.setting (.timeout ms answer)) ∈ more.ipLog →
    ∃ asked, step.call = .reassemblyTimeout asked answer ∧ ms.val = wholeMs asked
  /-- "false ... when that is zero". -/
  noTimeout : ∀ asked, step.call = .reassemblyTimeout asked false → wholeMs asked = 0
  /-- The interface shows the addresses the call gave, and keeps them till another one. -/
  addresses : ∀ v6, heldBy step.addressing v6 = (match step.call with
    | .addresses asked true => askedOf asked v6
    | _ => g.addrs v6)
  /-- IP and Link hold four of each family, and IPv6 runs on no link under 1280 octets (RFC 8200 5). -/
  noAddresses : ∀ asked, step.call = .addresses asked false →
    4 < (askedOf asked true).length ∨ 4 < (askedOf asked false).length ∨
      (s.mtu.val < 1280 ∧ askedOf asked true ≠ []) ∨ ∃ c ∈ asked, NotForHosts asked c
  /-- IP holds eight routes, each by an address a router can have. -/
  noRoutes : ∀ asked, step.call = .routes asked false → 8 < asked.length ∨ ∃ route ∈ asked, NotForRouters route.via_router
  /-- Link's station changes by the call alone. -/
  station : ∀ new, .station new ∈ more.linkLog → ∃ asked, step.call = .hardware (some asked) true ∧
    new.hw = asked.val.map _root_.Link.ofWire ∧ new.mac = _root_.Link.Calls.linkMacOrDefault asked
  noStation : ∀ asked, step.call = .hardware asked false → match s.medium with
    | .Ethernet => ∀ address, asked = some address → ¬ OneStation address
    | .Ip => asked ≠ none
  /-- It learns the pair the program gave, and no other. -/
  learned : ∀ address mac, .neighbour address mac ∈ more.linkLog → ∃ a m, step.call = .learn4 a m ∧
    address = FictionetSpec.Ip.natBytes 4 a.val ∧ mac = m.val.map _root_.Link.ofWire
  learns : ∀ a m, step.call = .learn4 a m →
    let address := FictionetSpec.Ip.natBytes 4 a.val
    let mac := m.val.map _root_.Link.ofWire
    .neighbour address mac ∈ more.linkLog ∨ NotLearned s r address mac
  /-- Link's addresses change only when the interface's do: in the call that sets them, and in the
  first poll after new routes. It then holds the ones shown: an IPv6 address it holds already stays
  as it is, and a new one is tested. -/
  link4 : ∀ asked, .address4 asked ∈ more.linkLog → Resets g step.call ∧
    ∀ a, asked = .install a → a ∈ shown4 step.addressing
  link6 : ∀ t asked own reports, .address6 t asked own reports ∈ more.linkLog → Resets g step.call ∧
    (match asked with
      | .install a anycast preferred valid => anycast = false ∧ preferred = none ∧ valid = none ∧ a ∈ shown6 step.addressing ∧
          LinkNow s r fun q => ∀ own ∈ q.state.nd.own, own.address.toList ≠ a
      | .withdraw a => a ∉ shown6 step.addressing)
  broadcasts : ∀ all, .broadcasts all ∈ more.linkLog → Resets g step.call ∧ ∀ a, a ∈ all ↔ a ∈ broadcasts4 step.addressing

/-- What Link was last asked about the IPv6 address `a` is to take it. -/
def Given6 (log : List LinkEvent) (a : List UInt8) : Prop :=
  (log.filterMap fun
    | .address6 _ (.install b ..) _ _ => if b = a then some true else none
    | .address6 _ (.withdraw b) _ _ => if b = a then some false else none
    | _ => none).getLast? = some true

/-- What the calls asked is in force: `any_ip` and the reassembly timeout at once, addresses and
routes from the next poll on, at IP and at Link, or at IP from the call that applies the routes. -/
structure InForce (s : Settings) (r : Records) (step : Step) : Prop where
  settings : IpNow s r fun st =>
    match step.call with
    | .anyIp on => st.anyIp = on
    | .reassemblyTimeout asked true => st.timeout4.val = wholeMs asked
    | .poll .. | .pollEgress .. | .pollOne .. | .routesApplied =>
      st.addrs4 = step.addressing.v4.val.take step.addressing.n4.val ∧
      st.q.six.configured.map (·.cidr) =
        (step.addressing.v6.val.take step.addressing.n6.val).map IpLayerSend.cidr6Of ∧
      st.gateway4 = step.addressing.routing.gateway4 ∧
      st.routes4 = step.addressing.routing.routes4.val.take step.addressing.routing.routes4_len.val ∧
      st.routes6 = step.addressing.routing.routes6.val.take step.addressing.routing.routes6_len.val
    | _ => True
  /-- Link answers ARP for the addresses of the interface and for no other, and tests and answers
  for no other IPv6 address. -/
  link : s.medium = .Ethernet → LinkNow s r fun q =>
    match step.call with
    | .hardware (some address) true => q.station.hw = address.val.map _root_.Link.ofWire
    | .poll .. | .pollEgress .. | .pollOne .. =>
      (∀ a, a ∈ q.state.addrs4.map Prod.snd ↔ a ∈ shown4 step.addressing) ∧
      (∀ a, a ∈ q.broadcasts ↔ a ∈ broadcasts4 step.addressing) ∧
      ∀ own ∈ q.state.nd.own, own.address.toList ∈ shown6 step.addressing
    | _ => True
  /-- Link was given every IPv6 address the interface shows, and did not have to give it up since. It
  may have found it a duplicate (RFC 4862 5.4.5), and then no longer holds it. -/
  link6 : s.medium = .Ethernet → polls step.call = true → ∀ a ∈ shown6 step.addressing, Given6 r.linkLog a

/-! ## One call -/

/-- A frame that passed at Link's lower side: one that came, or one that went out. -/
inductive Passed where
  | came (frame : List U8)
  | went (frame : List U8)

/-- The frames that passed, in order. One that Link left alone had come too. -/
def framesPassed (events : List LinkEv) : List Passed :=
  events.filterMap fun
    | .below frame | .offered frame => some (.came frame.bytes.val)
    | .down (.unit _ frame) => some (.went frame)
    | _ => none

/-- The packets Link took from IP. -/
def packetsTaken (events : List LinkEv) : List (List U8) :=
  events.filterMap fun
    | .above (.unit _ octets) => some octets
    | _ => none

/-- Nothing passed TCP but the calls of its user and their answers. -/
def CallsOnly (more : Records) : Prop := ∀ x ∈ more.tcpEvents, (∃ call, x = .above (.call call)) ∨ ∃ answer, x = .up (.answer answer)

/-- A place for a UDP socket is made only when the program adds one and every place is taken: that one place,
for the new socket. It stays when the memory for the socket's queues is refused. -/
def MakesPlace (s : Settings) (r more : Records) (g : Program) (call : ProgramCall) : Prop :=
  more.udpMade = 0 ∨ more.udpMade = 1 ∧ ∃ buffers answer, call = .udpAdd buffers answer ∧
    (∀ h, answer = .Ok h → h.row.val = udpPlacesNow s r) ∧ ∀ row : U32, row.val < udpPlacesNow s r → UdpPlaceTaken r g row

/-- Places for TCP sockets are made only when the program opens one, itself or with a listener, and each when all others are
taken: by a socket from before, or by one that this call added. So each new one is for a socket of this call. `told` is what the program knows after the call. -/
def MakesTcpPlace (s : Settings) (r more : Records) (g told : Program) (call : ProgramCall) : Prop :=
  tcpPlacesNow s (r.and more) = tcpPlacesNow s r ∨ tcpPlacesNow s r < tcpPlacesNow s (r.and more) ∧
    (∃ given, told.tcpRows = given ++ g.tcpRows ∧
      ∀ row : U32, row.val < tcpPlacesNow s (r.and more) → TcpPlaceTaken g row ∨ row ∈ given) ∧
    match call with
    | .tcpAdd _ (.Ok h) => h.row.val + 1 = tcpPlacesNow s (r.and more)
    | .tcpAccept .. | .listenerOpen .. => True
    | _ => False

/-- What came on record in the call, `more`, is what the program, the device and the clock saw.
`r` is the record before it, `g` what the program knew, and `told` what the sockets told it since; `tcpNow` is the time TCP has after it. -/
structure CallShows (o : Offsets) (s : Settings) (g told : Program) (r more : Records) (step : Step) (tcpNow : Nat) : Prop where
  /-- A frame past the receive limit, and no other, is not read. -/
  frames : framesPassed more.linkEvents = (step.read.filter (·.length ≤ g.limit.val)).map .came ++ step.wrote.map .went
  /-- Each packet Link took is in a frame of its own, in order. -/
  carried : ∃ carriers, List.Sublist carriers step.wrote ∧
    List.Forall₂ (fun packet frame => packet <+: packetIn s.medium frame) (packetsTaken more.linkEvents) carriers
  link : OnClock (linkRules s) r.linkLog more.linkLog (msOf step.now) ∧ OnClock (linkDuties s) r.linkLog more.linkLog (msOf step.now)
  ip : OnClock (ipRules s) r.ipLog more.ipLog (msOf step.now) ∧ OnClock (ipDuties s) r.ipLog more.ipLog (msOf step.now)
  tcp : OnClock (tcpRules o s) r.tcpLog more.tcpLog (if setsTcpClock step.call then msOf step.now else g.tcpNow)
  /-- A frame the device refused is no longer than the link carries; the shortest on Ethernet has 60
  octets. -/
  asked : ∀ len ∈ step.refused, len ≤ max (linkHeader s.medium + s.mtu.val) 60
  /-- A host that read no frame, never had a UDP socket and gave no octets to a connection has only short frames
  to send: a segment without data, a question for a link address, a report of its groups. The longest is a report of
  twelve IPv6 groups, eight joined and those of four addresses (RFC 3810 5.2: 8 octets and 20 for each), of 310
  octets with its headers. -/
  cause : ∀ len ∈ step.refused, 310 < len →
    g.got.map Prod.snd ++ step.read ≠ [] ∨ g.udpRows ≠ [] ∨ g.leaving ≠ [] ∨ ∃ h, g.gave h ≠ []
  /-- The messages of IP that were lost for want of octets have the requests which the memory of its messages refused in this very
  call, each its own and in order. This reads one record of the memory, any it has (`StepOf.messagesRefused`,
  `Machines.Storage.Reaches.same_gain`). A memory without a record ties no loss to a refusal: there a loss is held only to the rules,
  by which the message had no room and the request was no larger than it may be (`Whole.State.Asks`, `Whole.State.MayAsk`). In a
  memory that never grows none is lost.
  Which these may be, `Whole.Lost` lists: the answer to a packet, the error for a datagram handed back, the answer to a datagram
  put together, and the Time Exceeded of a reassembly; and `LossDue` that it was due. -/
  lost : ∀ no ∈ step.messagesRefused, more.ipLog.filterMap refusalOf = no
  /-- An ARP reply is for an address of the interface: "putting the local hardware and protocol
  addresses in the sender fields" (RFC 826). -/
  arp : s.medium = .Ethernet → ∀ frame ∈ step.wrote, ∀ a, saysOurs frame = some a → a ∈ (heldBy step.addressing false).map Prod.fst
  /-- A datagram whose source was left to the interface goes from an address of the interface. -/
  sources : ∀ request wire, .down (.unit request wire) ∈ passedIn more.udpLog → request.initializing = false →
    g.anyIp = true ∨ HoldsNow step.addressing request.source
  /-- One that waited to go from 0.0.0.0 when the permission ended does not go. -/
  stale : ∀ n wire, (n, .sent wire) ∈ more.ended → n ∉ g.stale
  /-- Plain Echo Requests and packets that nobody takes are answered, in order, and no other ICMPv4 message goes
  out in that poll. -/
  messages : sends step.call = true → MessagesAnswered s g step
  stations : StationsRight s g step
  stations6 : StationsRight6 s g r more step
  /-- Link's record has a frame of its own as refused only when the device refused one in this call. So every address
  that Link asked for on record it asked for on the device, or tried to. -/
  refusedOwn : step.refused = [] → ∀ why frame, .rule (.deviceRefusedOwn why frame) ∉ more.linkLog
  places : MakesPlace s r more g step.call
  tcpPlaces : MakesTcpPlace s r more g told step.call
  clock : Clocked g step
  tcpClock : TcpClock g step tcpNow
  /-- In a call that leaves TCP its clock only calls and answers pass between the program and TCP. A notice that the program refuses
  would stand in the record as an ABORT, and beside it a connection could have opened that the program was told it does not have. -/
  calls : setsTcpClock step.call = false → CallsOnly more
  settings : SettingsAsked s g r step more
  inForce : InForce s (r.and more) step
  polled : PollSays o s (r.and more) more g step
  reads : ∀ what, step.call = .reads what → ReadsTrue o s (r.and more) g step what

/-- A poll that sends did all that was due and all that could go, but for what stayed because the device
refused a frame in it, or because it sent all it has to inside the host. `g` is what the program knows after it. -/
structure PollDoes (o : Offsets) (s : Settings) (g : Program) (r more : Records) (step : Step) : Prop where
  late : ¬ Late o s (r.and more) g.polledAt step.noRoom (InsideFull more) (msOf step.now)
  left : NothingLeft o s (r.and more) g step.noRoom (InsideFull more) step.addressing step.now
  /-- What could go to a neighbor went before Link gave its place to a lookup. -/
  answered : ¬ (step.noRoom ∨ InsideFull more) → ∀ a who, ¬ LeftBehind o s r g more step.addressing (msOf step.now) a who
  /-- The same for IP: when Link gave up the place of `a`, there was a time in that poll at which the first message IP owed, if it
  owed one, was not for `a`. So none that could go stood first all through the poll. -/
  answeredMessage : ¬ step.noRoom → ∀ a, GaveUp s r more a → ∃ part, part <+: more.ipLog ∧
    IpNow s { r with ipLog := r.ipLog ++ part } fun st => ∀ f rest, st.q.owed = f :: rest → f.nextHop ≠ a.toList
  link : step.refused = [] → AllDone (linkRules s) r.linkLog more.linkLog (msOf step.now) ∧
    AllDone (linkDuties s) r.linkLog more.linkLog (msOf step.now)
  ip : step.refused = [] → AllDone (ipRules s) r.ipLog more.ipLog (msOf step.now) ∧
    AllDone (ipDuties s) r.ipLog more.ipLog (msOf step.now)
  tcp : step.refused = [] → ¬ InsideFull more → ConnectionRuns g → AllDone (tcpRules o s) r.tcpLog more.tcpLog (msOf step.now)

/-! ## The sequence of calls -/

/-- The records of a sequence of calls, with what the program knows after it. -/
inductive Replay (o : Offsets) (s : Settings) : List Step → Program → Records → Prop where
  | nil : Replay o s [] { limit := s.receiveLimit, now := s.started } {}
  | next {steps : List Step} {g : Program} {r : Records} (before : Replay o s steps g r)
      (step : Step) (more : Records) (told : Program) (tcpNow : Nat)
      (hold : RecordsHold o s (r.and more)) (shown : CallShows o s g told r more step tcpNow)
      (tells : Tells o s r more g told step)
      (does : sends step.call = true →
        PollDoes o s (told.after o s step (r.and more) more tcpNow) r more step) :
      Replay o s (steps ++ [step]) (told.after o s step (r.and more) more tcpNow) (r.and more)

/-- There are records that these steps may have. -/
def Allowed (o : Offsets) (s : Settings) (steps : List Step) : Prop := ∃ g r, Replay o s steps g r

/-- The settings are the ones the constructors were given. -/
structure MadeAsAsked {p : PublicProfile} {state : p.State} (o : Offsets) (start : PublicNetStart p state) (s : Settings) :
    Prop where
  /-- The device says what it carries. With an Ethernet device and an address the medium is
  Ethernet, whose header has 14 octets. The MTU is the device's, up to the longest packet the program asked for and
  the 65,535 octets of the longest datagram (RFC 791 3.1). -/
  device : ∃ caps, p.driver.capabilities start.device = ok caps ∧
    s.medium = (match caps.medium, start.address with | .Ethernet, some _ => .Ethernet | _, _ => .Ip) ∧
    s.mtu.val = min (caps.max_transmission_unit.val - match s.medium with | .Ethernet => 14 | .Ip => 0)
      (min start.packetBytes.val 65535) ∧
    s.ip = {
      gateway4 := 0#u32, gateway6 := 0#u128, hop_limit := 64#u8, mtu := s.ip.mtu
      path_mtu_expiry_ms := s.ip.path_mtu_expiry_ms, reassembly_timeout_ms := 60000#u64
      any_ip := false, loopback := caps.loopback, ipv4_id_key := start.ipv4Ids.seed }
  ipMtu : s.ip.mtu.val = s.mtu.val
  /-- An estimate of a path's MTU is tried again after ten minutes (RFC 1191 6.3, RFC 8201 5.3). -/
  expiry : s.ip.path_mtu_expiry_ms = (600000#u64, 600000#u64)
  /-- IP has as many places for ICMP replies and errors as the program asked for: those it was given, but for the four
  that wait for the Time Exceeded of the datagrams in reassembly. -/
  messages : (_root_.Link.Calls.placesOf p.ip.messagesRef start.ipArenas.messages).length = s.messages + 4
  /-- The hardware address is the one asked for, and Link draws a reachable time between a half and
  one and a half of 30 s (RFC 4861 6.3.2). It has as many places for notices as the program gave. -/
  link : ∃ (address : Std.Array U8 6#usize) (reachable : Nat), s.link = linkSettings s.medium address s.mtu.val reachable
      (_root_.Link.Calls.placesOf p.link.noticesRef start.linkArenas.owed_up).length ∧
    15000 ≤ reachable ∧ reachable ≤ 45000 ∧ (s.medium = .Ethernet → start.address = some address)
  /-- Link has as many places for neighbours as the program gave. -/
  neighbours : s.neighbours = (_root_.Link.Calls.placesOf p.link.neighboursRef start.linkArenas.neighbours).length
  neighbours6 : s.neighbours6 = (_root_.Link.Calls.placesOf p.link.neighbours6Ref start.linkArenas.neighbours6).length
  /-- Link has as many places for its own frames as it was given. -/
  linkAnswers : s.linkAnswers = start.linkArenas.owed.val.length
  /-- The rows are the ones given, each with its own buffers and run tables. -/
  tcp : s.tcp = tcpHostConfig p.tcp.fictionet_layer_tcpmemoryMemoryInst start.tcpCfg start.tcpArenas.rows
  tcpAtOpen : p.tcp.AT_OPEN = ok s.tcpAtOpen
  tcpKey : s.tcpKey = start.tcpKey
  cookieKey : s.cookieKey = start.cookieKey
  udp : s.udp = start.udpCfg
  /-- The tables have as many rows as the storage given, and at least as many as asked for. -/
  tcpPlaces : ∃ n, p.tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count
    start.tcpArenas.rows = ok n ∧ s.tcpPlaces = n.val ∧ start.tcpCfg.connections.val ≤ n.val
  udpPlaces : ∃ n, p.udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count start.udpArenas.rows = ok n ∧ s.udpPlaces = n.val ∧
    start.udpCfg.sockets.val ≤ n.val
  /-- UDP holds the addresses it was given, and sends from the first when none was named. -/
  udpAddresses : UdpEffect.ReadsAs p.udp.fictionet_layer_udpmemoryMemoryInst.AddressListInst start.udpArenas.addresses
      s.udpStart.addrs ∧ s.udpStart.addrs.any_ip = false ∧ s.udpStart.s6 = start.udpHost.source6 ∧
    s.udpStart.s4 = (if start.udpHost.source4 ≠ 0#u32 then start.udpHost.source4
      else (s.udpStart.addrs.v4.val.find? (· ≠ 0#u32)).getD 0#u32)
  /-- Whether a socket may send from 0.0.0.0 while the host has no address, as DHCP does. -/
  udpBootstrap : p.udp.fictionet_layer_udpmemoryMemoryInst.BOOTSTRAP = ok s.udpStart.boot
  udpAtOpen : p.udp.AT_OPEN = ok s.udpAtOpen
  /-- Each place begins with the queues of the row given for it. -/
  udpQueues : ∀ row : Usize, row.val < s.udpPlaces → ∃ socket,
    p.udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row start.udpArenas.rows row =
      ok (some socket) ∧
    fictionet_layer_udp.Queue.sizes p.udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst
      p.udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_MetaSliceMetaInst
      p.udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_PayloadSliceU8Inst
      p.udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_PayloadSliceU8Inst socket.rx =
      ok (s.udpQueues row.val)
  udpKey : s.udpStart.ephemeralKey = start.udpHost.ephemeral_key
  udpFacts : UdpFactsOf o s.udpStart
    (UdpLayerTop.socketsMade p.udp.fictionet_layer_udpmemoryMemoryInst start.udpArenas.rows) s.udpFacts
  receiveLimit : s.receiveLimit = start.receiveLimit
  started : s.started = start.now.micros.val

/-! ## The statement -/

/-- What a stack shows the program, its device and its clock of each of its runs. -/
abbrev Shows (p : PublicProfile) := ∀ before after : p.State, PublicCall p before after → Step → Prop

/-- The steps a sequence of calls on one type of device shows. The proofs use it; the statement has `ProgramSteps`. -/
inductive StepsOf {p : PublicProfile} (shows : Shows p) :
    {before after : p.State} → PublicTrace p before after → List Step → Prop where
  | nil (state : p.State) : StepsOf shows (.nil state) []
  | cons {before middle after : p.State} {call : PublicCall p before middle} {rest : PublicTrace p middle after}
      {step : Step} {steps : List Step} (shown : shows _ _ call step) (more : StepsOf shows rest steps) :
      StepsOf shows (.cons call rest) (step :: steps)

/-- The steps the calls of a program show, each on its own device. -/
inductive ProgramSteps {p : PublicProfile} (shows : ∀ p, Shows p) :
    {iface last : p.Iface} → {sockets final : p.Sockets} → ProgramTrace p iface sockets last final → List Step → Prop where
  | nil (iface : p.Iface) (sockets : p.Sockets) : ProgramSteps shows (.nil iface sockets) []
  | cons {iface iface' last : p.Iface} {sockets sockets' final : p.Sockets} {D : Type} {driver : device.Device D}
      {device left : D} {call : PublicCall (p.on driver) ⟨iface, device, sockets⟩ ⟨iface', left, sockets'⟩}
      {rest : ProgramTrace p iface' sockets' last final} {step : Step} {steps : List Step}
      (shown : shows (p.on driver) _ _ call step) (more : ProgramSteps shows rest steps) :
      ProgramSteps shows (.cons driver call rest) (step :: steps)

/-- The statement, for a stack that shows `shows`. The device of `p` is the one the network was made with. -/
def MeetsRfc (shows : ∀ p, Shows p) : Prop :=
  ∃ o : Offsets, ∀ (p : PublicProfile) {initial : p.State} (start : PublicNetStart p initial) {last : p.Iface}
    {final : p.Sockets} (calls : ProgramTrace p initial.ifaceState initial.sockets last final),
    ∃ s steps, MadeAsAsked o start s ∧ ProgramSteps shows calls steps ∧ Allowed o s steps

/-- **The whole stack.** The stack that runs. It does not say that what waits goes in the end when the
device refuses a frame in every poll. -/
def ProgramMeetsRfc : Prop := MeetsRfc fun _ _ _ => StepOf

/-! ## Reading a replay -/

/-- The last step of a replay, with the replay before it. -/
theorem Replay.last {o : Offsets} {s : Settings} {steps : List Step} {step : Step} {g : Program} {r : Records}
    (replay : Replay o s (steps ++ [step]) g r) :
    ∃ g₀ r₀ more told tcpNow, Replay o s steps g₀ r₀ ∧ r = r₀.and more ∧
      g = told.after o s step (r₀.and more) more tcpNow ∧ RecordsHold o s (r₀.and more) ∧
      CallShows o s g₀ told r₀ more step tcpNow ∧ Tells o s r₀ more g₀ told step ∧
      (sends step.call = true → PollDoes o s g r₀ more step) := by
  generalize list : steps ++ [step] = all at replay
  cases replay with
  | nil => simp at list
  | next before step' more told tcpNow hold shown tells does =>
    obtain ⟨rfl, same⟩ := List.append_inj' list rfl
    cases same
    exact ⟨_, _, _, _, _, before, rfl, rfl, hold, shown, tells, does⟩

/-- **After every sequence of calls** each UDP socket of the program has queues of the size it was opened with, whatever was
opened, closed or sent in between. `rfc/udp` judges it by just that size (`UdpLayerTop.octets_of_run`). -/
theorem Replay.udpSizes {o : Offsets} {s : Settings} {steps : List Step} {g : Program} {r : Records}
    (replay : Replay o s steps g r) : ∀ h ∈ g.udps, UdpSizesInForce s r h.row (g.udpQueues h) := by
  cases replay with
  | nil => simp
  | next before step more told tcpNow hold shown tells does => exact tells.2.2.2.2

/-- **After every sequence of calls** each TCP socket of the program has memory of the size it was opened with, whatever was
opened, closed or sent in between. -/
theorem Replay.tcpSizes {o : Offsets} {s : Settings} {steps : List Step} {g : Program} {r : Records}
    (replay : Replay o s steps g r) : ∀ h ∈ g.tcps, g.memory s r h = g.tcpMemory h := by
  cases replay with
  | nil => simp
  | next before step more told tcpNow hold shown tells does => exact tells.2.2.1

end

end StackAccept
