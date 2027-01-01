import NetProofs.Lemmas.Calls.Base
import StackProofs.Top.Glue.PollPublicTcpSplitSendInterleavingsState

/-! # What a refused open leaves of the network

`connect` takes a free row, `listen` one for each client that can wait, and `bind_udp` one. Refused, each gives back what
it took: `RowsTried`, `UdpRowTried`.

It ends no socket, drops no datagram and no octet that waits to be sent, takes no frame and moves no clock. Each
equation below writes the state after as the one before with the fields that may differ named, so all else is the same.
The network holds no device: a call without one sends and receives nothing.

Not said here, of the rows tried: the octets that other connections received, their timers, and the host's own list of
resets and reports, of which `RefusalsMeet` says that no reset is new. That the program still reads the octets, and what a
timer may do, is `ProgramMeetsRfc`, which holds of the stack's calls that `RunsMeet` names. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetCalls

set_option autoImplicit false

namespace NetAccept

section

variable {p : PublicProfile}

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

/-- Free rows were taken and given back. UDP, IP and the link are the same, and the interface may have drawn a port. -/
structure RowsTried (before after : NetOf p) : Prop where
  iface : after.iface.core =
    { before.iface.core with cx := { before.iface.core.cx with ports := after.iface.core.cx.ports } }
  onlyTcp : after.sockets = { before.sockets with tcp := after.sockets.tcp }
  clock : after.sockets.tcp.now = before.sockets.tcp.now
  tcpRows : InUseKept before.sockets.tcp after.sockets.tcp

/-- What a queue has on a datagram to send, but for whether the host has its source: both ends, its place among the octets,
its length, and what the send asked for. -/
def asSent (datagram : fictionet_layer_udp.Meta) : fictionet_layer_udp.Meta :=
  match datagram.entry with
  | .Outbound port _ tos hop_limit df_mode opts => { datagram with entry := .Outbound port .Unchecked tos hop_limit df_mode opts }
  | .Datagram .. => datagram

/-- A UDP socket has its port, its addresses, its queues and all that waits in them. An open tells UDP the addresses of the
interface, which looks each source up again (RFC 1122 3.3.4.2). So one thing may change of a datagram that waits to be sent,
whether the host has its source (`asSent`). -/
structure UdpSocketKept (old new : fictionet_layer_udp.Socket p.U p.P) : Prop where
  same : new = { old with checked4 := new.checked4, checked6 := new.checked6, tx := { old.tx with «meta» := new.tx.«meta» } }
  waiting : ∀ {was : Slice fictionet_layer_udp.Meta},
    p.udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst.as_ref old.tx.«meta» = ok was →
      ∃ is : Slice fictionet_layer_udp.Meta,
        p.udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst.as_ref new.tx.«meta» = ok is ∧
        is.val.length = was.val.length ∧ ∀ k < old.tx.len.val,
          let slot := (old.tx.start.val + k) % was.val.length
          is.val[slot]?.map asSent = was.val[slot]?.map asSent

/-- A free row was taken and given back. TCP and the interface are the same, and so is each row that a socket has, or a
closed one whose datagrams wait to be sent. -/
structure UdpRowTried (before after : NetOf p) : Prop where
  iface : after.iface = before.iface
  onlyUdp : after.sockets = { before.sockets with udp := after.sockets.udp }
  udpRows : ∀ {entries : Slice sockets.UdpEntry} {i : Usize} {e : sockets.UdpEntry}
    {old : fictionet_layer_udp.Socket p.U p.P},
    p.udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref before.sockets.udp.entries = ok entries →
    entries[i]? = some e →
    p.udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row before.sockets.udp.udp.rows i =
      ok (some old) →
    e.state = .Named ∨ e.state = .Leaving ∧ old.tx.len ≠ 0#usize →
      (∃ entries' : Slice sockets.UdpEntry,
        p.udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref after.sockets.udp.entries = ok entries' ∧
          entries'[i]? = some e) ∧
      ∃ new, p.udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
        after.sockets.udp.udp.rows i = ok (some new) ∧ UdpSocketKept old new

end

end NetAccept
