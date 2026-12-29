import NetProofs.Lemmas.Calls.Base
import StackProofs.Top.Glue.PollPublicTcpSplitSendInterleavingsState
import UdpLayer.Lemmas.QueueChecked

/-! # What a refused `connect` leaves of the network

`connect` puts the addresses, gateways and routes set since the last poll in force before it opens, and tells the
sockets, as the next poll would: `RoutesPut`. Then it takes a free row, is refused, and gives the row back: `RowTried`.

Neither ends a socket, drops a datagram or an octet that waits to be sent, takes a frame or moves a clock. Each
equation below writes the state after as the one before with the fields that may differ named, so all else is the same.
The network holds no device: a call without one sends and receives nothing.

Not said here, of the new addresses and routes: a message that the host itself owes (ICMP) may end when its source or
its way is gone, and what a router or a neighbor told may be asked again, as at the next poll; and a connection that is
told may work out anew when its keep-alive or its user timeout is due (`TcpTold`). Nor, of the row tried: the octets that
other connections received, their timers, and the host's own list of resets and reports, of which `RefusalsMeet` says that no
reset is new. That the program still reads the octets, and what a timer may do, is `ProgramMeetsRfc`, which holds of the
stack's calls that `RunsMeet` names. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetCalls

set_option autoImplicit false

namespace NetAccept

/-- The two tables have as many rows, something in the same ones, and `E` holds of what was there and what is. -/
structure EachHeld {Rows Row : Type} (rows : layer.Rows Rows Row) (E : Row → Row → Prop) (before after : Rows) : Prop where
  count : rows.count after = rows.count before
  none_ : ∀ i, rows.row before i = ok none → rows.row after i = ok none
  some_ : ∀ i old, rows.row before i = ok (some old) → ∃ new, rows.row after i = ok (some new) ∧ E old new

/-- A connection that is told it may send: what may differ is whether it owes a segment, the mark that it waits, and the
timers that hang on that mark. -/
def TcpTold {B G : Type} (old new : fictionet_layer_tcp.conn.Conn B G) : Prop :=
  new = { old with
    owes := new.owes
    incarnation := { old.incarnation with
      cold_mask := new.incarnation.cold_mask
      keep_alive_at := new.incarnation.keep_alive_at
      user_timeout_at := new.incarnation.user_timeout_at
      timers := { old.incarnation.timers with
        idle := new.incarnation.timers.idle, wake := new.incarnation.timers.wake } } }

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

/-- The sockets are told the addresses and sizes in force, and that they may send. TCP reads its input again and works out
anew when it is next due (`due_at`, `input`, `touched`). All other fields of the set and of the two layers are the same: the
handles, the clock, the resets owed and the refusals to report among them. -/
structure SocketsTold (before after : p.Sockets) : Prop where
  rest : after = { before with
    config_gen := after.config_gen
    tcp := { before.tcp with
      due_at := after.tcp.due_at, input := after.tcp.input, touched := after.tcp.touched
      host := { before.tcp.host with
        rows := after.tcp.host.rows, device_mtu := after.tcp.host.device_mtu
        deferred_mask := after.tcp.host.deferred_mask, deferred_at := after.tcp.host.deferred_at } }
    udp := { before.udp with
      udp := { before.udp.udp with
        rows := after.udp.udp.rows, source4 := after.udp.udp.source4, source6 := after.udp.udp.source6
        addresses := after.udp.udp.addresses, size4_max := after.udp.udp.size4_max
        size6_max := after.udp.udp.size6_max, deferred_at := after.udp.udp.deferred_at } } }
  tcpRows : EachHeld p.tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst TcpTold
    before.tcp.host.rows after.tcp.host.rows
  udpRows : EachHeld p.udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst
    (UdpTold p.udp.fictionet_layer_udpmemoryMemoryInst) before.udp.udp.rows after.udp.udp.rows

/-- What was set since the last poll is in force, and nothing else changed. -/
structure RoutesPut (before after : NetOf p) : Prop where
  /-- With nothing set the network is the same. -/
  still : before.iface.core.changed = false → after = before
  /-- The stack takes the addresses, gateways and routes the program last set. -/
  taken : before.iface.core.changed = true →
    let a := before.iface.core.cx.addressing
    Stack.configure p.link.mem before.iface.core.stack a.v4 a.n4 a.v6 a.n6 a.routing = ok (true, after.iface.core.stack)
  /-- What the program set stays as it set it, and nothing waits for a poll. -/
  iface : after.iface.core = { before.iface.core with changed := false, stack := after.iface.core.stack }
  clock : after.iface.core.stack.last_now = before.iface.core.stack.last_now
  /-- The fragments that wait for the rest of their packet. -/
  fragments : after.iface.core.stack.ip.reasm = before.iface.core.stack.ip.reasm
  sockets : SocketsTold before.sockets after.sockets

/-- A row that was in use has the handle it had, and the same connection behind it: the ends, the state, the octets to
send, what is acknowledged and the reset it owes (`TcpConnSendKept`). -/
def InUseKept (before after : p.TcpTable) : Prop :=
  ∀ {entries : Slice sockets.TcpEntry} {i : Usize} {e : sockets.TcpEntry},
    p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref before.entries = ok entries →
    entries[i]? = some e → e.state ≠ .Free →
      (∃ (entries' : Slice sockets.TcpEntry) (e' : sockets.TcpEntry),
        p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref after.entries = ok entries' ∧
          entries'[i]? = some e' ∧ e'.tag = e.tag ∧ e'.opened = e.opened) ∧
      ∀ old, p.tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
          before.host.rows i = ok (some old) →
        ∃ new, p.tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
          after.host.rows i = ok (some new) ∧ TcpConnSendKept old new

/-- A free row was taken and given back. UDP, IP and the link are the same, and the interface may have drawn a port. -/
structure RowTried (before after : NetOf p) : Prop where
  iface : after.iface.core =
    { before.iface.core with cx := { before.iface.core.cx with ports := after.iface.core.cx.ports } }
  sockets : after.sockets = { before.sockets with tcp := after.sockets.tcp }
  clock : after.sockets.tcp.now = before.sockets.tcp.now
  tcpRows : InUseKept before.sockets.tcp after.sockets.tcp

end

end NetAccept
