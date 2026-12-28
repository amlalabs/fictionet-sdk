import NetProofs.Acceptance.DataCalls

/-! # Reading through a view that can write

A program may read a socket through `tcp_mut`, `udp_mut` or `listener_mut`, as through `tcp`, `udp`
and `listener`. It then gets the same, and the network and the listener stay as they were. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetCalls

set_option autoImplicit false

namespace NetAccept

/-- The reads through a view that can write, with the network after the view is given back. -/
structure ReadsThrough where
  stream : ∀ (p : PublicProfile) {α : Type}, (core.ops.deref.Deref p.TcpTable p.TcpTable →
    fictionet_net.net.view.Tcp p.TcpTable → Result α) → NetOf p → TcpStream → Result (α × NetOf p)
  datagrams : ∀ (p : PublicProfile) {S α : Type}, BoundUdp S →
    (∀ {T : Type}, core.ops.deref.Deref T p.UdpTable → fictionet_net.net.view.Udp T → Result α) →
      NetOf p → S → Result (α × NetOf p)
  listener : ∀ (p : PublicProfile) {α : Type}, (core.ops.deref.Deref TcpListener TcpListener →
    core.ops.deref.Deref p.TcpTable p.TcpTable → fictionet_net.net.view.Listener TcpListener p.TcpTable → Result α) →
      NetOf p → TcpListener → Result (α × NetOf p × TcpListener)

/-- The ones that run: `read` is any call of the view that takes it by `&self`. -/
def nativeReads : ReadsThrough where
  stream p _ read n stream := do
    let (view, back) ← fictionet_net.net.Net.tcp_mut p.tcp p.udp n stream
    let got ← read (sockets.calls.TcpCalls.Insts.CoreOpsDerefDeref (mutRef _).derefInst) view
    ok (got, back view)
  datagrams p _ _ bound read n socket := do
    let (view, back) ← fictionet_net.net.Net.udp_mut p.tcp p.udp bound n socket
    let got ← read (fictionet_net.net.view.SocketsOn.Insts.CoreOpsDerefDeref _
      (sockets.calls.UdpCalls.Insts.CoreOpsDerefDeref (mutRef _).derefInst)) view
    ok (got, back view)
  listener p _ read n listener := do
    let (view, back) ← fictionet_net.net.Net.listener_mut p.tcp p.udp n listener
    let got ← read (mutRef _).derefInst (sockets.calls.TcpCalls.Insts.CoreOpsDerefDeref (mutRef _).derefInst) view
    ok (got, back view)

/-- The stack's answer as the program gets it, with what the call was lent as it was. -/
def lentBy {E α β κ : Type} (run : Result (core.result.Result α E)) (called : E → Error) (shown : α → β) (kept : κ) :
    Result (SocketAnswer β × κ) :=
  showing run fun answer => (told called shown answer, kept)

/-- As `ReadsMeet`, `StreamMeets` and `DatagramsMeet` have it for the views that only read. -/
structure ReadsThroughMeet (reads : ReadsThrough) : Prop where
  tcpStatus : ∀ (p : PublicProfile) (n : NetOf p) (stream : TcpStream),
    reads.stream p (fictionet_net.net.view.Tcp.status p.tcp) n stream =
      lentBy (sockets.tcp.TcpSockets.status p.tcp n.sockets.tcp stream.h) dead id n
  tcpOptions : ∀ (p : PublicProfile) (n : NetOf p) (stream : TcpStream),
    reads.stream p (fictionet_net.net.view.Tcp.options p.tcp) n stream =
      lentBy (sockets.tcp.TcpSockets.options p.tcp n.sockets.tcp stream.h) dead id n
  fillBuf : ∀ (p : PublicProfile) (n : NetOf p) (stream : TcpStream),
    reads.stream p (fictionet_net.net.view.Tcp.fill_buf p.tcp) n stream =
      lentBy (sockets.tcp_data.TcpSockets.readable p.tcp n.sockets.tcp stream.h) recvRefused id n
  tcpPeek : ∀ (p : PublicProfile) (n : NetOf p) (stream : TcpStream) (max : Usize),
    reads.stream p (fun table view => fictionet_net.net.view.Tcp.peek p.tcp table view max) n stream =
      lentBy (sockets.tcp_data.TcpSockets.peek p.tcp n.sockets.tcp stream.h max) recvRefused id n
  udpStatus : ∀ (p : PublicProfile) {S : Type} (bound : BoundUdp S) (n : NetOf p) (socket : S) (h : sockets.UdpHandle),
    bound.privateUdpInst.handle socket () = ok h →
      reads.datagrams p bound (fictionet_net.net.view.Udp.status p.udp) n socket =
        lentBy (sockets.udp_calls.UdpSockets.status p.udp n.sockets.udp h) dead id n
  udpOptions : ∀ (p : PublicProfile) {S : Type} (bound : BoundUdp S) (n : NetOf p) (socket : S) (h : sockets.UdpHandle),
    bound.privateUdpInst.handle socket () = ok h →
      reads.datagrams p bound (fictionet_net.net.view.Udp.options p.udp) n socket =
        lentBy (sockets.udp_calls.UdpSockets.options p.udp n.sockets.udp h) dead id n
  udpPeek : ∀ (p : PublicProfile) {S : Type} (bound : BoundUdp S) (n : NetOf p) (socket : S) (h : sockets.UdpHandle),
    bound.privateUdpInst.handle socket () = ok h →
      reads.datagrams p bound (fictionet_net.net.view.Udp.peek p.udp) n socket =
        lentBy (sockets.udp_calls.UdpSockets.peek p.udp n.sockets.udp h) udpRecvRefused id n
  udpPeekOptions : ∀ (p : PublicProfile) {S : Type} (bound : BoundUdp S) (n : NetOf p) (socket : S)
    (h : sockets.UdpHandle), bound.privateUdpInst.handle socket () = ok h →
      reads.datagrams p bound (fictionet_net.net.view.Udp.peek_options p.udp) n socket =
        lentBy (sockets.udp_calls.UdpSockets.peek_options p.udp n.sockets.udp h) udpRecvRefused id n
  udpPeekSlice : ∀ (p : PublicProfile) {S : Type} (bound : BoundUdp S) (n : NetOf p) (socket : S) (h : sockets.UdpHandle)
    (out : Slice U8), bound.privateUdpInst.handle socket () = ok h →
      reads.datagrams p bound (fun table view => fictionet_net.net.view.Udp.peek_slice p.udp table view out) n socket =
        showing (sockets.udp_calls.UdpSockets.peek_slice p.udp n.sockets.udp h out) fun got =>
          ((told udpRecvRefused id got.1, got.2), n)
  /-- A listener that waits for a free row. -/
  waiting : ∀ (p : PublicProfile) (n : NetOf p) (listener : TcpListener), listener.listening.row = none →
    reads.listener p (fictionet_net.net.view.Listener.status p.tcp) n listener = ok (.Ok none, n, listener) ∧
    reads.listener p (fictionet_net.net.view.Listener.is_listening p.tcp) n listener = ok (.Ok false, n, listener) ∧
    reads.listener p (fictionet_net.net.view.Listener.options p.tcp) n listener =
      ok (.Ok listener.listening.options, n, listener)
  listenerStatus : ∀ (p : PublicProfile) (n : NetOf p) (listener : TcpListener) (h : sockets.TcpHandle),
    listener.listening.row = some h → reads.listener p (fictionet_net.net.view.Listener.status p.tcp) n listener =
      lentBy (sockets.tcp.TcpSockets.status p.tcp n.sockets.tcp h) dead some (n, listener)
  isListening : ∀ (p : PublicProfile) (n : NetOf p) (listener : TcpListener) (h : sockets.TcpHandle),
    listener.listening.row = some h → reads.listener p (fictionet_net.net.view.Listener.is_listening p.tcp) n listener =
      lentBy (sockets.tcp.TcpSockets.status p.tcp n.sockets.tcp h) dead (takes ·.state) (n, listener)
  listenerOptions : ∀ (p : PublicProfile) (n : NetOf p) (listener : TcpListener) (h : sockets.TcpHandle),
    listener.listening.row = some h → reads.listener p (fictionet_net.net.view.Listener.options p.tcp) n listener =
      lentBy (sockets.tcp.TcpSockets.options p.tcp n.sockets.tcp h) dead (fun _ => listener.listening.options) (n, listener)

/-- The views that can write read as the others do. -/
def ReadsThroughAreTheSame : Prop := ReadsThroughMeet nativeReads

end NetAccept
