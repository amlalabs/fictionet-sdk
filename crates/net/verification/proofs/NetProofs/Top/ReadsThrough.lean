import NetProofs.Acceptance.ReadsThrough
import NetProofs.Lemmas.Calls.Refused
import NetProofs.Lemmas.Calls.SocketsOn
import NetProofs.Lemmas.Calls.Views
import NetProofs.Top.Calls.ListenerView
import NetProofs.Top.Calls.SocketView
import NetProofs.Top.Calls.TcpRead
import NetProofs.Top.Calls.UdpRead

/-! # A socket reads the same through a view that can write -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetCalls

set_option autoImplicit false

namespace NetAccept

section

variable {p : PublicProfile} {α : Type}

/-- A view lends its table to read as the reference it holds does. -/
private theorem tcp_lent {T Table : Type} (inst : core.ops.deref.Deref T Table) :
    sockets.calls.TcpCalls.Insts.CoreOpsDerefDeref inst = inst := rfl

private theorem udp_lent {T Table : Type} (inst : core.ops.deref.Deref T Table) :
    sockets.calls.UdpCalls.Insts.CoreOpsDerefDeref inst = inst := rfl

/-- A call on a `Tcp` view that gives `got` when the table is the network's gives `got` through
`tcp_mut`, with the network as it was. -/
private theorem stream_through {read : core.ops.deref.Deref p.TcpTable p.TcpTable →
      fictionet_net.net.view.Tcp p.TcpTable → Result α} {n : NetOf p} {stream : TcpStream} {got : Result α}
    (reads : read (sharedRef _) { table := n.sockets.tcp, h := stream.h } = got) :
    nativeReads.stream p read n stream = (do let a ← got; ok (a, n)) := by
  simp only [nativeReads, tcp_lent, net_tcp_mut_eq, Std.bind_ok, Std.uncurry, mutRef, reads]

private theorem listener_through {read : core.ops.deref.Deref TcpListener TcpListener →
      core.ops.deref.Deref p.TcpTable p.TcpTable → fictionet_net.net.view.Listener TcpListener p.TcpTable → Result α}
    {n : NetOf p} {listener : TcpListener} {got : Result α}
    (reads : read (sharedRef _) (sharedRef _) { handle := listener, table := n.sockets.tcp } = got) :
    nativeReads.listener p read n listener = (do let a ← got; ok (a, n, listener)) := by
  simp only [nativeReads, tcp_lent, net_listener_mut_eq, Std.bind_ok, Std.uncurry, mutRef, reads]

end

/-- The table a `SocketsOn` lends to read. -/
private theorem read_on {Table K : Type} (held : fictionet_net.net.view.SocketsOn Table K) :
    (fictionet_net.net.view.SocketsOn.Insts.CoreOpsDerefDeref K (mutRef Table).derefInst).deref held =
      ok held.sockets := by
  simp only [sockets_on_deref_eq, mutRef, sharedRef]

private theorem through_meets : ReadsThroughMeet nativeReads where
  tcpStatus _ n stream := by
    simp only [stream_through (tcp_view_status_eq (sharedRef _) rfl), showing, Std.bind_assoc, Std.bind_ok, lentBy]
  tcpOptions _ n stream := by
    simp only [stream_through (tcp_view_options_eq (sharedRef _) rfl), showing, Std.bind_assoc, Std.bind_ok, lentBy]
  fillBuf _ n stream := by
    obtain ⟨view, back, lent, same, reads⟩ := tcp_mut_fill_buf n stream
    simp only [nativeReads, tcp_lent, lent, Std.bind_ok, Std.uncurry, reads, same, tcp_fill_buf_eq, answerOf_eq,
      recvError_eq, Std.bind_assoc, lentBy, showing]
  tcpPeek _ n stream max := by
    obtain ⟨view, back, lent, same, reads⟩ := tcp_mut_peek n stream max
    simp only [nativeReads, tcp_lent, lent, Std.bind_ok, Std.uncurry, reads, same, tcp_peek_eq, answerOf_eq,
      recvError_eq, Std.bind_assoc, lentBy, showing]
  udpStatus _ _ bound n _ _ names := by
    simp only [nativeReads, udp_lent, net_udp_mut_eq bound n names, Std.bind_ok, Std.uncurry,
      udp_view_status_eq _ (read_on _), showing, Std.bind_assoc, lentBy]
  udpOptions _ _ bound n _ _ names := by
    simp only [nativeReads, udp_lent, net_udp_mut_eq bound n names, Std.bind_ok, Std.uncurry,
      udp_view_options_eq _ (read_on _), showing, Std.bind_assoc, lentBy]
  udpPeek _ _ bound n _ _ names := by
    obtain ⟨view, back, lent, same, reads⟩ := udp_mut_peek n names
    simp only [nativeReads, udp_lent, lent, Std.bind_ok, Std.uncurry, reads, same, udp_peek_eq n names, answerOf_eq,
      udpRecvError_eq, Std.bind_assoc, lentBy, showing]
  udpPeekOptions _ _ bound n _ _ names := by
    obtain ⟨view, back, lent, same, reads⟩ := udp_mut_peek_options n names
    simp only [nativeReads, udp_lent, lent, Std.bind_ok, Std.uncurry, reads, same, udp_peek_options_eq n names,
      answerOf_eq, udpRecvError_eq, Std.bind_assoc, lentBy, showing]
  udpPeekSlice _ _ bound n _ _ out names := by
    obtain ⟨view, back, lent, same, reads⟩ := udp_mut_peek_slice n out names
    simp only [nativeReads, udp_lent, lent, Std.bind_ok, Std.uncurry, reads, same, udp_peek_slice_eq n out names,
      answerOf_eq, udpRecvError_eq, Std.bind_assoc, showing]
  waiting _ n listener none := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [listener_through (listener_view_status_eq (sharedRef _) (sharedRef _) rfl rfl), none, Std.bind_ok]
    · simp only [listener_through (listener_view_is_listening_eq (sharedRef _) (sharedRef _) rfl rfl), none, Std.bind_ok]
    · simp only [listener_through (listener_view_options_eq (sharedRef _) (sharedRef _) rfl rfl), none, Std.bind_ok]
  listenerStatus _ n listener _ row := by
    simp only [listener_through (listener_view_status_eq (sharedRef _) (sharedRef _) rfl rfl), row, showing,
      Std.bind_assoc, Std.bind_ok, lentBy]
  isListening _ n listener _ row := by
    simp only [listener_through (listener_view_is_listening_eq (sharedRef _) (sharedRef _) rfl rfl), row, showing,
      Std.bind_assoc, Std.bind_ok, lentBy]
  listenerOptions _ n listener _ row := by
    simp only [listener_through (listener_view_options_eq (sharedRef _) (sharedRef _) rfl rfl), row, showing,
      Std.bind_assoc, Std.bind_ok, lentBy]

/-- A program that reads a socket through `tcp_mut`, `udp_mut` or `listener_mut` gets what the stack's call
gives, and the network and the listener stay as they were. -/
theorem reads_through_are_the_same : ReadsThroughAreTheSame := through_meets

#print axioms reads_through_are_the_same

end NetAccept
