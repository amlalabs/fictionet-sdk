import NetProofs.Lemmas.Calls.Base
import StackProofs.Acceptance.RoutesRight
import StackProofs.Acceptance.WholeStack
import UdpLayer.Lemmas.QueueChecked

/-! # What `set_routes` leaves of what waits

`set_routes` puts the routes in force and tells the sockets, as `set_ip_addrs` does for the addresses: `RoutesPut`.

It ends no socket, drops no datagram and no octet that waits to be sent, takes no frame and moves no clock. Each
equation below writes the state after as the one before with the fields that may differ named, so all else is the same.
The network holds no device: a call without one sends and receives nothing. A datagram that waits and has no way by the new
routes is dropped by the next poll, which tells its socket: `ProgramMeetsRfc` says so of the poll.

Of TCP it says which two of its calls are made: the device's MTU is set, and the layer below lets go (`Layer::unblocked`).
What a connection then answers, sends and waits for is what TCP makes of these two calls, and nothing is done to it besides:
`RoutesPutWrong.lean` has what comes of a segment or a keep-alive time that is lost.

Not said here: a message that the host itself owes (ICMP) may end when its source or its way is gone, and what a router
or a neighbor told may be asked again. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetCalls

set_option autoImplicit false

namespace NetAccept

/-- The two tables have as many rows, something in the same ones, and `E` holds of what was there and what is. -/
structure EachHeld {Rows Row : Type} (rows : layer.Rows Rows Row) (E : Row → Row → Prop) (before after : Rows) : Prop where
  count : rows.count after = rows.count before
  none_ : ∀ i, rows.row before i = ok none → rows.row after i = ok none
  some_ : ∀ i old, rows.row before i = ok (some old) → ∃ new, rows.row after i = ok (some new) ∧ E old new

/-- A UDP socket that is told the addresses and that it may send. The datagrams it received are the same. Those it queued are
the same in the same order, and of each only the check of its source against the addresses may differ. -/
structure UdpTold {X M P R A : Type} (mem : fictionet_layer_udp.memory.Memory X M P R A)
    (old new : fictionet_layer_udp.Socket M P) : Prop where
  rest : new = { old with
    waiting := new.waiting, checked4 := new.checked4, checked6 := new.checked6, tx := { old.tx with «meta» := new.tx.meta } }
  queued : ∀ {sent table octets}, UdpQueue.View mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst old.tx sent table octets →
    ∃ sent' table', UdpQueue.View mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst new.tx sent' table' octets ∧ sent'.length = sent.length ∧
      ∀ (k : Nat) m, sent[k]? = some m → ∃ m', sent'[k]? = some m' ∧ UdpQueue.OnlyCheck m m'

section

variable {p : PublicProfile}

/-- The sockets are told the addresses and sizes that `core` has in force, and that they may send.
The set asks TCP again when it is next due (`due_at`, `input`, `touched`). All other fields of the set and of UDP are the same:
the handles, the clock and the refusals to report among them. -/
structure SocketsTold (core : p.Iface) (before after : p.Sockets) : Prop where
  tcp : let mem := p.tcp.fictionet_layer_tcpmemoryMemoryInst
    ∃ sized, fictionet_layer_tcp.Tcp.set_device_mtu mem before.tcp.host (iface.context.Context.device_ip_mtu core.cx) = ok sized ∧
      fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unblocked mem sized =
        ok after.tcp.host
  rest : after = { before with
    config_gen := after.config_gen
    tcp := { before.tcp with
      due_at := after.tcp.due_at, input := after.tcp.input, touched := after.tcp.touched, host := after.tcp.host }
    udp := { before.udp with
      udp := { before.udp.udp with
        rows := after.udp.udp.rows, source4 := after.udp.udp.source4, source6 := after.udp.udp.source6
        addresses := after.udp.udp.addresses, deferred_at := after.udp.udp.deferred_at } } }
  udpRows : EachHeld p.udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst
    (UdpTold p.udp.fictionet_layer_udpmemoryMemoryInst) before.udp.udp.rows after.udp.udp.rows

/-- What was set since the last poll is in force, and nothing else changed. -/
structure RoutesPut (before after : NetOf p) : Prop where
  /-- With nothing set the network is the same. -/
  still : before.iface.core.changed = false → after = before
  /-- The stack takes the addresses, gateways and routes the program last set: the addresses are those it reads back, and
  the routing is what IP makes of the routes and addresses kept. For every destination and at every time that table gives the
  router that the list of the program has (`RoutesRight`). -/
  taken : before.iface.core.changed = true →
    ∃ a cidrs list, iface.context.Context.addressing before.iface.core.cx = ok a ∧
      iface.InterfaceOf.ip_addrs p.link.mem p.ip.mem before.iface.core = ok cidrs ∧
      (∀ v6, StackAccept.heldBy a v6 = StackAccept.askedOf cidrs.val v6) ∧
      fictionet_layer_ip.given.GivenRoutes.routing before.iface.core.cx.given_routes before.iface.core.cx.given_addrs =
        ok a.routing ∧
      iface.InterfaceOf.routes p.link.mem p.ip.mem before.iface.core = ok list ∧ StackAccept.RoutesRight list.val a.routing ∧
      Stack.configure p.link.mem p.ip.mem before.iface.core.stack a.v4 a.n4 a.v6 a.n6 a.routing = ok (true, after.iface.core.stack)
  /-- What the program set stays as it set it, and nothing waits for a poll. -/
  iface : after.iface.core = { before.iface.core with changed := false, stack := after.iface.core.stack }
  clock : after.iface.core.stack.last_now = before.iface.core.stack.last_now
  /-- The fragments that wait for the rest of their packet. -/
  fragments : after.iface.core.stack.ip.reasm = before.iface.core.stack.ip.reasm
  /-- There is no "if the sockets have not heard of it yet": on a network that a program can reach, routes that are newly put
  in force always reach them (`set_routes_puts`, in `Top/RoutesPut.lean`). -/
  sockets : before.iface.core.changed = true → SocketsTold after.iface.core before.sockets after.sockets

/-- The network with the routes given last in force. -/
def routed (n : NetOf p) : Result (NetOf p) := do
  let (core, ss) ← iface.InterfaceOf.apply_routes p.link.mem p.ip.mem p.tcp p.udp n.iface.core n.sockets
  ok { n with iface := { core }, sockets := ss }

end

end NetAccept
