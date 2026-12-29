import StackProofs.Acceptance.Refused
import TcpLayer.Top.Join.NumbersKept
import StackProofs.Top.Accept.RunAhead
import StackProofs.Top.Accept.ShownReceivable
import StackProofs.Top.Accept.UdpHeadIs
import FictionetStack.Groups.sockets_tcp_TcpSockets_rows
import StackProofs.Top.Glue.PollPublicClockContextObservationsWake

/-! # What the program knows, the native socket set and the records

`ProgramOf o s state g r` relates the ledger `g` of the text of the whole-stack statement (`Program`) to the native
state and
to the records `r`. Every part of the ledger that a clause of `Tells`, `Refused` or `Reads` compares with
a native answer is here, against the place that holds it.

Against the stack's own entries (`sockets.TcpEntry`, `sockets.UdpEntry`), found as `row_of` finds them:
`tcps`, `udps`, `nm`, `listens`, `icmp`, `abandoned`, `options`, `room`, `udpOptions`, `udpError`, `draft`,
`leaving`, `tcpRows`, `udpRows`.

Against the receive queues of the UDP layer's rows: `next` (the datagram shown and not taken is the first one there).

Against the interface: `limit`, `anyIp`, `now`, `addrs`, and `tcpNow` (the clock of the TCP table).

Against TCP's record: `over` (a connection said over takes no more data) and `shown` (what was shown is
what a RECEIVE may give, or the connection is over and nothing waits). `ahead` holds what was shown against the receive
ring and the count of shown octets in the entry.

Against UDP's record, because the UDP layer holds them in its rows and its Top speaks of them through
its record alone: `port` and `bound` (the last bind since the last close of the slot), `permitted` (the
last answer about the slot's permission), `drafted`.

NOT STATED, because no read exists for it:
* The octets of the draft and of the room: they lie in the layers' buffers. Missing: a Top read of UDP
  ("the place `send_room` lent holds what was written", NET_CALLS) and of TCP (the same for the send
  buffer, TCP_TOP). Only the lengths and the ends are here.

NOT CHECKED by a run: `settled` (part 4 runs it), `tcpNow`, `permitted` (that the public permission calls come on UDP's
record as `PermitBootstrap` and `EndBootstrap` items), `over` for a reset, `room` (the epoch is an open question).

The parts of the ledger that are not here, and why no clause needs them kept against the native state:
each is set by `Tells` or `Program.after` as a function of the ledger before, the call and the records,
and no clause compares it with an answer.
* `sent`, `got`: the frames of the calls. `tcpConnect` copies their lengths into a `Dial`.
* `dials`, `moved`, `answered`, `gave`: read by `Sent` and `PollDoes` to say which frames may go.
* `stale`: written by `udpPermission`, read by `NothingLeft`.
* `named`, `groups`, `asked`, `routes`, `routesSet`, `idle`: the settings clauses, each against the
  records of its layer. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open UdpLayerSim UdpLayerTop
open fictionet_interface_streams.tcp (TcpName)
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv (SlotSome)
open TcpLayerTopJoin (RowsHeldBut)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile}

/-- The entry of a TCP row. -/
def TcpEntryAt (set : p.Sockets) (row : U32) (e : sockets.TcpEntry) : Prop :=
  ∃ es, p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref set.tcp.entries = ok es ∧
    es.val[row.val]? = some e

/-- The entry of a UDP row. -/
def UdpEntryAt (set : p.Sockets) (row : U32) (e : sockets.UdpEntry) : Prop :=
  ∃ es, p.udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref set.udp.entries = ok es ∧
    es.val[row.val]? = some e

/-- The entry a TCP handle names: the one `row_of` reads for it. -/
def TcpNamed (set : p.Sockets) (h : sockets.TcpHandle) (e : sockets.TcpEntry) : Prop :=
  h.tag ≠ 0#u64 ∧ TcpEntryAt set h.row e ∧ e.tag = h.tag

/-- The entry a UDP handle names. -/
def UdpNamed (set : p.Sockets) (h : sockets.UdpHandle) (e : sockets.UdpEntry) : Prop :=
  h.tag ≠ 0#u64 ∧ UdpEntryAt set h.row e ∧ e.tag = h.tag

/-- The settings the stack makes of the options a program asked for (`set_options`). -/
structure SettingsOf (asked : sockets.tcp.TcpOptions) (kept : sockets.tcp.Settings) : Prop where
  ackDelay : kept.ack_delay_ms.val = min 200 (asked.ack_delay.elim 0 (·.micros.val / 1000))
  timestamps : kept.timestamps = asked.timestamps
  nagle : kept.nagle = asked.nagle_enabled
  hopLimit : kept.hop_limit = asked.hop_limit
  tos : kept.tos = asked.tos
  algorithm : kept.algorithm = asked.congestion_control
  /-- In microseconds, as the program asked for it; the longest is one less, since `U64.max` stands for none. -/
  userTimeout : kept.user_timeout_us.val = asked.timeout.elim U64.max (fun d => min d.micros.val (U64.max - 1))
  keepAlive : kept.keep_alive_ms.val = millisOf asked.keep_alive

/-- The entry `e` of the handle `h` holds what the program knows of its TCP socket. -/
structure TcpSocketOf (set : p.Sockets) (g : Program) (h : sockets.TcpHandle) (e : sockets.TcpEntry) : Prop where
  named : e.state = .Named
  /-- The connection it last opened: the row with the generation the entry keeps. -/
  nm : g.nm h = e.opened.map fun generation => ⟨UScalar.cast .Usize h.row, generation⟩
  listens : e.listen = (g.listens h).getD ⟨none, 0#u16⟩
  icmp : e.icmp = g.icmp h
  abandoned : e.abandoned.val = min (g.abandoned h) U64.max
  options : SettingsOf (g.options h) e.settings
  /-- The room it was given since the last poll that ended the rooms. -/
  room : (g.room h).length = if e.room_epoch = set.tcp.epoch then e.room.val else 0
  /-- No room is of a later poll count: where the count starts again at zero, the rooms are ended. -/
  dated : e.room ≠ 0#usize → e.room_epoch.val ≤ set.tcp.epoch.val

/-- The entry `e` of the handle `h` holds what the program knows of its UDP socket. -/
structure UdpSocketOf (g : Program) (h : sockets.UdpHandle) (e : sockets.UdpEntry) : Prop where
  named : e.state = .Named
  options : g.udpOptions h = ⟨e.hop_limit, e.df_mode⟩
  error : g.udpError h = e.error
  /-- A bound handle is bound in its own row. -/
  slot : ∀ slot port, g.port h = some (slot, port) → slot.val = h.row.val
  /-- A datagram is placed exactly when the entry holds one (`Pending::NONE` has the length
  `usize::MAX`). -/
  placed : (g.draft h).isSome ↔ e.pending.len ≠ core.num.Usize.MAX
  /-- The placed datagram has the length the entry keeps, and goes where the entry says. -/
  draft : ∀ data to_, g.draft h = some (data, to_) → e.pending.len.val = data.length ∧ e.pending.to = to_

/-- What the slot is bound to by the calls on record: the last bind since its last close. -/
def boundAt (slot : Usize) (calls : List UdpCall) : Option (Option addresses.Address × U16) :=
  calls.foldl (fun now call => match call with
    | .bound _ port at_ => if at_ = slot then some (port.address, port.port) else now
    | .closed at_ => if at_ = slot then none else now
    | .received .. => now) none

/-- Whether the slot may send from 0.0.0.0 by the answers on record: the last one about its
permission, and none since its last bind or close. -/
def permittedAt (slot : Usize) : List UdpEv → Bool → Bool
  | .above (.call (.inl (.inl call))) :: .up (.answer (.inl (.inl answer))) :: rest, now =>
    permittedAt slot rest (match call, answer with
      | (.PermitBootstrap _, _), (some (.Bootstrap at_ .Permitted), _) => if at_ = slot then true else now
      | (.EndBootstrap _, _), (some (.Bootstrap at_ .Ended), _) => if at_ = slot then false else now
      | (.Bind _, _), (some (.Bound (.Bound _) (some at_)), _) => if at_ = slot then false else now
      | (.Close _, _), (some (.Closed at_), _) => if at_ = slot then false else now
      | _, _ => now)
  | _ :: rest, now => permittedAt slot rest now
  | [], now => now

/-- What the program gave the interface, as the interface answers it: the groups it joined, and the
addresses and the routes it set last. -/
structure GivenOf {im : IpMemory} (face : ifaceOn! lm im) (g : Program) : Prop where
  groups4 : ∀ n, (false, n) ∈ g.groups ↔
    ∃ group : U32, group.val = n ∧ Stack.has_group4 lm.mem im.mem face.stack group = ok true
  groups6 : ∀ n, (true, n) ∈ g.groups ↔
    ∃ group : U128, group.val = n ∧ Stack.has_group6 lm.mem im.mem face.stack group = ok true
  asked : ∃ list, iface.InterfaceOf.ip_addrs lm.mem im.mem face = ok list ∧ list.val = g.asked
  routes : ∃ list, iface.InterfaceOf.routes lm.mem im.mem face = ok list ∧ list.val = g.routes

/-- The TCP table has as many places as the settings say: TCP's own rows, and the entries. A handle
can name each of them (`SocketSet::new` refuses more rows than a `u32` counts). -/
def TcpPlaces (s : Settings) (table : p.TcpTable) : Prop :=
  (∃ n, sockets.tcp.TcpSockets.rows p.tcp table = ok n ∧ n.val = s.tcpPlaces) ∧
    (∃ es, p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref table.entries = ok es ∧
      es.length = s.tcpPlaces) ∧
    s.tcpPlaces ≤ U32.max

/-- The row a socket left still holds the connection the socket had. -/
def LeftRow (table : p.TcpTable) (x : U32 × TcpName) : Prop :=
  x.2.row = UScalar.cast .Usize x.1 ∧ ∀ row,
    SlotSome p.tcp.fictionet_layer_tcpmemoryMemoryInst table.host x.2.row row → row.generation = x.2.generation

theorem LeftRow.step {one two : p.TcpTable} {x : U32 × TcpName} {opens : Usize → Prop} (left : LeftRow one x)
    (held : RowsHeldBut p.tcp.fictionet_layer_tcpmemoryMemoryInst opens one.host two.host) (other : ¬ opens x.2.row) :
    LeftRow two x :=
  ⟨left.1, fun row slot => by
    obtain ⟨old, was, same⟩ := held x.2.row row slot other
    exact same.generation.trans (left.2 old was)⟩

/-- What the log says of a connection the program knows the end of: it is over, or, after a CLOSE, its user ended
it. An ABORT and a reset leave no connection (RFC 9293 3.10.5, 3.10.7.4). -/
def OverAs (how : Ending) (log : List (TcpProtoSpec.Ev fictionet_interface_datagrams.IcmpMessage)) : Prop :=
  ended (proj (entries log)) = true ∨ how = .closing ∧ userEnded log = true

/-- The native state and the records hold what the program knows. -/
structure ProgramOf (o : Offsets) (s : Settings) (state : p.State) (g : Program) (r : Records) : Prop where
  tcps : ∀ h, h ∈ g.tcps ↔ ∃ e, TcpNamed state.sockets h e
  tcpOnce : g.tcps.Nodup
  /-- A handle the program does not hold has no connection. -/
  unheld : ∀ h, h ∉ g.tcps → g.nm h = none
  tcpPlaces : TcpPlaces s state.sockets.tcp
  tcp : ∀ h e, TcpNamed state.sockets h e → TcpSocketOf state.sockets g h e
  /-- A row left by its socket is one the program knows of, with its connection. The other way is false:
  `free_if_settled` frees a row that owes nothing in the call that left it, and the ledger drops it at the next poll. -/
  leaving : ∀ row e, TcpEntryAt state.sockets row e → e.state = .Leaving →
    ∃ x ∈ g.leaving, x.1 = row ∧ LeftRow state.sockets.tcp x
  /-- A row was given out as often as its entry counts. -/
  tcpRows : ∀ row e, TcpEntryAt state.sockets row e → e.generation.val = g.tcpRows.count row
  /-- A connection the program ended, or that the peer reset, is so on record. -/
  over : ∀ {how} h nm, g.over h = some how → g.nm h = some nm → ConnectionNow o s r nm fun _ log => OverAs how log
  /-- What was shown and not taken is what a RECEIVE may give, or the connection is over and nothing waits. -/
  shown : ShownReceivable o s g r
  /-- What was shown lies in one run of the receive ring, or its count is written in the entry. -/
  ahead : ∀ h e nm, TcpNamed state.sockets h e → g.nm h = some nm →
    RunAhead p.tcp.fictionet_layer_tcpmemoryMemoryInst s.tcp r.tcpLog state.sockets.tcp.host nm (g.shown h).length e.shown.val
  /-- A connection runs with the options of its socket, by the settings its user gave it on record. -/
  runs : ∀ h nm, g.nm h = some nm → RunsWith (userCalls r.tcpEvents) nm (g.options h)
  udps : ∀ h, h ∈ g.udps ↔ ∃ e, UdpNamed state.sockets h e
  udpOnce : g.udps.Nodup
  udp : ∀ h e, UdpNamed state.sockets h e → UdpSocketOf g h e
  udpRows : ∀ row e, UdpEntryAt state.sockets row e → e.generation.val = g.udpRows.count row
  /-- A row that was given out is in the table. -/
  udpGiven : ∀ row ∈ g.udpRows, ∃ e, UdpEntryAt state.sockets row e
  /-- The port and the address of a socket are those of the last bind of its slot on record. -/
  bound : ∀ h ∈ g.udps, ∀ slot : Usize, slot.val = h.row.val →
    boundAt slot (udpCalls (ordinaryIn r.udpLog)) = (g.port h).map fun at_ => (g.bound h, at_.2)
  /-- An unbound socket has no address and no permission. -/
  unbound : ∀ h, g.port h = none → g.bound h = none ∧ g.permitted h = false
  permitted : ∀ h ∈ g.udps, ∀ slot : Usize, slot.val = h.row.val →
    g.permitted h = permittedAt slot (ordinaryIn r.udpLog) false
  /-- A slot no socket of the program has is bound to nothing on record, and has no permission. -/
  vacant : ∀ slot : Usize, (∀ h ∈ g.udps, slot.val ≠ h.row.val) →
    boundAt slot (udpCalls (ordinaryIn r.udpLog)) = none ∧ permittedAt slot (ordinaryIn r.udpLog) false = false
  /-- What was shown and not taken is of the first datagram in the queue of a socket the program holds. -/
  next : ∀ h, g.next h ≠ {} → h ∈ g.udps ∧ UdpShownIs state.sockets.udp h (g.next h)
  drafted : ∀ h, g.drafted h ≤ r.ended.length
  limit : g.limit = state.ifaceState.stack.link.receive_limit
  anyIp : g.anyIp = state.ifaceState.stack.ip.host.config.any_ip
  now : ∃ clock, iface.InterfaceOf.impl.now p.link.mem p.ip.mem state.ifaceState = ok clock ∧ g.now = clock.micros.val
  addrs : ∃ addressing, iface.InterfaceOf.addressing p.link.mem p.ip.mem state.ifaceState = ok addressing ∧ g.addrs = heldBy addressing
  given : GivenOf state.ifaceState g
  /-- The clock of the TCP table, in milliseconds. -/
  tcpNow : g.tcpNow = state.sockets.tcp.now.val
  /-- The last poll left nothing to do at its time: it was at the interface's time, and the wake the
  stack selects is past the stack's clock. Part 4's statement; not run, not proved kept. -/
  settled : ∀ polled, g.settledAt = some polled →
    polled = state.ifaceState.now.micros.val ∧
    ∀ wake, PublicWakeSelected p.tcp p.udp state.ifaceState state.sockets wake →
      state.ifaceState.stack.last_now.val < wake.val

end StackAccept
