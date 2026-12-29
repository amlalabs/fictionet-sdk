import NetProofs.Lemmas.Calls.Base
import NetProofs.Lemmas.Calls.InterfaceCore
import NetProofs.Lemmas.Calls.References
import StackProofs.Effect.SocketSetMut
import StackProofs.Effect.SocketSetTcp
import StackProofs.Effect.SocketSetUdp

/-! # The views `net` lends of a socket

A view is the table of the net's sockets and the socket's handle. The calls that
lend one run nothing of the stack. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll

set_option autoImplicit false

namespace NetCalls

/-! ## TCP -/

/-- `Net::tcp` lends the TCP table, with the stream's handle. -/
theorem net_tcp_eq {p : PublicProfile} (n : NetOf p) (stream : fictionet_net.net.handles.TcpStream) :
    fictionet_net.net.Net.tcp p.tcp p.udp p.link.mem p.ip.mem n stream = ok { table := n.sockets.tcp, h := stream.h } := by
  simp only [fictionet_net.net.Net.tcp, StackEffect.socket_set_tcp_eq, Std.bind_ok]

/-- `Net::tcp_mut` lends the TCP table, with the stream's handle. The table left
in the view is the net's afterwards, and nothing else of the net changes. -/
theorem net_tcp_mut_eq {p : PublicProfile} (n : NetOf p) (stream : fictionet_net.net.handles.TcpStream) :
    fictionet_net.net.Net.tcp_mut p.tcp p.udp p.link.mem p.ip.mem n stream = ok ({ table := n.sockets.tcp, h := stream.h },
      fun view => { n with sockets := { n.sockets with tcp := view.table } }) := by
  simp only [fictionet_net.net.Net.tcp_mut, StackEffect.socket_set_tcp_mut_eq, Std.bind_ok, Std.uncurry]

/-- A view given back and taken again is the same view. So a program that keeps
one view for several calls makes the same calls as one that takes it anew for
each. -/
theorem net_tcp_mut_again {p : PublicProfile} {n : NetOf p} {stream : fictionet_net.net.handles.TcpStream}
    {first : fictionet_net.net.view.Tcp p.TcpTable} {back} (view : fictionet_net.net.view.Tcp p.TcpTable)
    (lent : fictionet_net.net.Net.tcp_mut p.tcp p.udp p.link.mem p.ip.mem n stream = ok (first, back)) (same : view.h = first.h) :
    fictionet_net.net.Net.tcp_mut p.tcp p.udp p.link.mem p.ip.mem (back view) stream = ok (view, back) := by
  rw [net_tcp_mut_eq] at lent
  simp only [ok.injEq, Prod.mk.injEq] at lent
  obtain ⟨rfl, rfl⟩ := lent
  rw [net_tcp_mut_eq, ← show view.h = stream.h from same]

/-- `Net::listener` lends the TCP table and the listener itself. -/
theorem net_listener_eq {p : PublicProfile} (n : NetOf p) (listener : fictionet_net.net.handles.TcpListener) :
    fictionet_net.net.Net.listener p.tcp p.udp p.link.mem p.ip.mem n listener = ok { handle := listener, table := n.sockets.tcp } := by
  simp only [fictionet_net.net.Net.listener, StackEffect.socket_set_tcp_eq, Std.bind_ok]

/-- `Net::listener_mut` lends the same two. What is left in the view is the net's table and the
listener afterwards, and nothing else of the net changes. -/
theorem net_listener_mut_eq {p : PublicProfile} (n : NetOf p) (listener : fictionet_net.net.handles.TcpListener) :
    fictionet_net.net.Net.listener_mut p.tcp p.udp p.link.mem p.ip.mem n listener = ok ({ handle := listener, table := n.sockets.tcp },
      fun view => ({ n with sockets := { n.sockets with tcp := view.table } }, view.handle)) := by
  simp only [fictionet_net.net.Net.listener_mut, StackEffect.socket_set_tcp_mut_eq, Std.bind_ok, Std.uncurry]

/-! ## UDP -/

/-- `Net::udp` lends the UDP table, with the socket's handle. -/
theorem net_udp_eq {p : PublicProfile} {S : Type} (bound : fictionet_net.net.handles.BoundUdp S) (n : NetOf p)
    {socket : S} {h : sockets.UdpHandle} (names : bound.privateUdpInst.handle socket () = ok h) :
    fictionet_net.net.Net.udp p.tcp p.udp p.link.mem p.ip.mem bound n socket = ok { table := n.sockets.udp, h := h } := by
  simp only [fictionet_net.net.Net.udp, StackEffect.socket_set_udp_eq, Std.bind_ok, names]

/-- `Net::udp_mut` lends the UDP table and shows the interface, with the socket's handle.
The table left in the view is the net's afterwards, and nothing else of the net
changes. -/
theorem net_udp_mut_eq {p : PublicProfile} {S : Type} (bound : fictionet_net.net.handles.BoundUdp S) (n : NetOf p)
    {socket : S} {h : sockets.UdpHandle} (names : bound.privateUdpInst.handle socket () = ok h) :
    fictionet_net.net.Net.udp_mut p.tcp p.udp p.link.mem p.ip.mem bound n socket =
      ok ({ table := { sockets := n.sockets.udp, iface := n.iface.core }, h := h },
        fun view => { n with sockets := { n.sockets with udp := view.table.sockets } }) := by
  simp only [fictionet_net.net.Net.udp_mut, StackEffect.socket_set_udp_mut_eq,
    interface_core_eq, Std.bind_ok, Std.uncurry, names]

/-- A view given back and taken again is the same view, as for TCP. The interface in
it is shared, so no call changes it. -/
theorem net_udp_mut_again {p : PublicProfile} {S : Type} {bound : fictionet_net.net.handles.BoundUdp S} {n : NetOf p}
    {socket : S} {h : sockets.UdpHandle} (names : bound.privateUdpInst.handle socket () = ok h)
    {first : fictionet_net.net.view.Udp (fictionet_net.net.view.SocketsOn p.UdpTable p.Iface)} {back}
    (view : fictionet_net.net.view.Udp (fictionet_net.net.view.SocketsOn p.UdpTable p.Iface))
    (lent : fictionet_net.net.Net.udp_mut p.tcp p.udp p.link.mem p.ip.mem bound n socket = ok (first, back)) (same : view.h = first.h)
    (shared : view.table.iface = first.table.iface) :
    fictionet_net.net.Net.udp_mut p.tcp p.udp p.link.mem p.ip.mem bound (back view) socket = ok (view, back) := by
  rw [net_udp_mut_eq bound n names] at lent
  simp only [ok.injEq, Prod.mk.injEq] at lent
  obtain ⟨rfl, rfl⟩ := lent
  rw [net_udp_mut_eq bound _ names, ← show view.h = h from same,
    ← show view.table.iface = n.iface.core from shared]

/-- The handle of a `UdpSocket`. -/
theorem udp_socket_handle (socket : fictionet_net.net.handles.UdpSocket) :
    fictionet_net.net.handles.UdpSocket.Insts.Fictionet_netNetHandlesBoundUdp.privateUdpInst.handle socket () =
      ok socket.h := by
  simp only [fictionet_net.net.handles.UdpSocket.Insts.Fictionet_netNetHandlesPrivateUdp.handle]

/-- The handle of a `BootstrapSocket`. -/
theorem bootstrap_socket_handle (socket : fictionet_net.net.handles.BootstrapSocket) :
    fictionet_net.net.handles.BootstrapSocket.Insts.Fictionet_netNetHandlesBoundUdp.privateUdpInst.handle socket () =
      ok socket.h := by
  simp only [fictionet_net.net.handles.BootstrapSocket.Insts.Fictionet_netNetHandlesPrivateUdp.handle]

end NetCalls
