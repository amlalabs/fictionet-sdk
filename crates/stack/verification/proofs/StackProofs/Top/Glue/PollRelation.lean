import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Driven.States
import CoreProofs.Lemmas.RowsAgree
import FictionetCore.Groups.layer_Either
import FictionetCore.Groups.layer_Pending
import FictionetStack.Groups.iface_InterfaceOf
import FictionetCore.Groups.layer_Chain

/-! The shared state at a typed poll step and the corresponding joined call. -/

open Aeneas Aeneas.Std
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_interface_datagrams fictionet_interface_packets fictionet_stack

set_option autoImplicit false

open Machines.Storage (RowsAgree)

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

/-- Link and IP share the pending reservation for the frame at the device. -/
abbrev Network (lm : _root_.Link.Calls.LinkMemory) (im : IpMemory) :=
  layer.Chain lm.State (StackDriven.IpState im)
    (IpSend U32 fictionet_interface_datagrams.Leading) (Frame U32) SendRefusal

/-- The same TCP/UDP pair used by `StackDriven.Prepare.transportsTakes`. -/
abbrev TransportPair (TM UM B Runs Rows Owed Meta Payload UdpRows Addresses : Type) :=
  layer.Pair (fictionet_layer_tcp.Tcp TM B Runs Rows Owed)
    (fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses)
    (Up (Datagram (Slice U8)) (Errored (Slice U8)))
    (fictionet_interface_streams.Notice fictionet_interface_streams.tcp.TcpRowReport
      fictionet_interface_streams.tcp.TcpError)
    (PortUnreachable (Datagram (Slice U8))) fictionet_interface_streams.tcp.TcpError
    layer.NoUnit (IpSend U32 fictionet_interface_datagrams.Leading) SendRefusal Unit
    (fictionet_interface_datagrams_with_ports.FromUdp Usize (Slice U8) IcmpMessage)
    fictionet_interface_datagrams_with_ports.RecvError
    layer.NoUnit (IpSend U32 fictionet_interface_datagrams.Leading) SendRefusal Unit layer.NoUnit

/-- The actual nested chain used by the existing composition theorems. -/
abbrev Joined (lm : _root_.Link.Calls.LinkMemory) (im : IpMemory) (TM UM B Runs Rows Owed Meta Payload UdpRows Addresses : Type) :=
  layer.Chain (Network lm im)
    (TransportPair TM UM B Runs Rows Owed Meta Payload UdpRows Addresses)
    (layer.Either layer.NoUnit layer.NoUnit) (IpSend U32 fictionet_interface_datagrams.Leading) SendRefusal

/-- Control kept by the generic join and represented by the current call
and its receipts in the fused poll. These values are threaded through
each matched call, including a prepare that is followed by TX denial. The
turn is the join's own: poll asks one transport, and the join is given
that one's turn before it. -/
structure Control where
  turn : layer.Turn
  chosen : layer.Turn
  holder : layer.Turn
  networkPending : layer.Pending (Frame U32)
  transportPending : layer.Pending (IpSend U32 fictionet_interface_datagrams.Leading)

variable {im : IpMemory}
variable {TM UM TE UE B Runs Rows Owed Meta Payload UdpRows Addresses : Type}

/-- Project the entire native Link, IP, TCP and UDP states to the join. A
socket entry, deadline cache and device stay with the concrete run and are
accounted for by the operations that read or update them. -/
def joinedView (s : ifaceOn! lm im)
    (sockets : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (control : Control) :
    Joined lm im TM UM B Runs Rows Owed Meta Payload UdpRows Addresses :=
  ⟨⟨s.stack.link, s.stack.ip, control.networkPending⟩,
    ⟨sockets.tcp.host, fictionet_layer_tcp.PROTOCOL, sockets.udp.udp,
      fictionet_layer_udp.PROTOCOL, control.turn, control.chosen, control.holder⟩,
    control.transportPending⟩

/-- A step matches the complete layer states, protocol numbers, turn and
the join control from its incoming or outgoing receipts. -/
def Related (s : ifaceOn! lm im)
    (sockets : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (control : Control) (joined : Joined lm im TM UM B Runs Rows Owed Meta Payload UdpRows Addresses) :
    Prop :=
  joined = joinedView s sockets control

/-- Change the TCP table in a joined view, retaining all other state. -/
def withTcpRows (joined : Joined lm im TM UM B Runs Rows Owed Meta Payload UdpRows Addresses)
    (rows : Rows) : Joined lm im TM UM B Runs Rows Owed Meta Payload UdpRows Addresses :=
  { joined with upper := { joined.upper with first := { joined.upper.first with rows } } }

/-- The matching state keeps every field of the native view except that
the joined TCP table may have an observationally equivalent writeback. -/
def RelatedByRows (rowOps : layer.Rows Rows (fictionet_layer_tcp.conn.Conn B Runs))
    (s : ifaceOn! lm im)
    (sockets : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (control : Control)
    (joined : Joined lm im TM UM B Runs Rows Owed Meta Payload UdpRows Addresses) : Prop :=
  RowsAgree rowOps sockets.tcp.host.rows joined.upper.first.rows ∧
    joined = withTcpRows (joinedView s sockets control) joined.upper.first.rows

theorem Related.byRows
    {rowOps : layer.Rows Rows (fictionet_layer_tcp.conn.Conn B Runs)}
    {s : ifaceOn! lm im}
    {sockets : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
    {control : Control} {joined : Joined lm im TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
    (related : Related s sockets control joined) :
    RelatedByRows rowOps s sockets control joined := by
  rw [related]
  exact ⟨Machines.Storage.RowsAgree.refl _ _, rfl⟩

/-- Use the actual TCP row writeback in the joined state. The native
socket set is the original value, and the two table views still agree. -/
theorem RelatedByRows.writeTcpRows
    {rowOps : layer.Rows Rows (fictionet_layer_tcp.conn.Conn B Runs)}
    {s : ifaceOn! lm im}
    {sockets : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
    {control : Control} {joined : Joined lm im TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
    {rows : Rows}
    (related : RelatedByRows rowOps s sockets control joined)
    (same : RowsAgree rowOps joined.upper.first.rows rows) :
    RelatedByRows rowOps s sockets control (withTcpRows joined rows) := by
  refine ⟨related.1.trans same, ?_⟩
  conv_lhs => rw [related.2]
  rfl

#print axioms RelatedByRows.writeTcpRows

/-- Frame a step by updating the existing joined state with exactly the
change to the public view. This also applies to a facade-only stutter. -/
theorem Related.frame
    {s s' : ifaceOn! lm im}
    {before after : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
    {control control' : Control}
    {joined : Joined lm im TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
    (related : Related s before control joined)
    (update : Joined lm im TM UM B Runs Rows Owed Meta Payload UdpRows Addresses →
      Joined lm im TM UM B Runs Rows Owed Meta Payload UdpRows Addresses)
    (view : update (joinedView s before control) = joinedView s' after control') :
    Related s' after control' (update joined) := by
  exact (congrArg update related).trans view

end StackGlue.Poll
