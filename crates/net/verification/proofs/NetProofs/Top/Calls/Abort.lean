import NetProofs.Acceptance.SocketCalls

/-! # `Net::abort` is the stack's removal of the socket's row -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetCalls

set_option autoImplicit false

namespace NetAccept

/-- Aborting a stream runs the stack's `remove_tcp` on its row and nothing else. -/
theorem abort_stream_eq {p : PublicProfile} (n : NetOf p) (stream : TcpStream) :
    fictionet_net.net.Net.abort p.tcp p.udp p.link.mem p.ip.mem
        fictionet_net.net.handles.TcpStream.Insts.Fictionet_netNetHandlesTcpSocket n stream = (do
      let r ← sockets.SocketSet.remove_tcp p.tcp p.udp n.sockets stream.h
      ok (gives stream () r.1, { n with sockets := r.2 })) := by
  simp only [fictionet_net.net.Net.abort,
    fictionet_net.net.handles.TcpStream.Insts.Fictionet_netNetHandlesPrivateReset.reset]
  congr 1
  funext ⟨given, _⟩
  cases given <;> simp [gives, fictionet_net.net.error.SocketError.new]

/-- Aborting a listener does the same with its row, if it has one, and else nothing. -/
theorem abort_listener_eq {p : PublicProfile} (n : NetOf p) (listener : TcpListener) :
    fictionet_net.net.Net.abort p.tcp p.udp p.link.mem p.ip.mem
        fictionet_net.net.handles.TcpListener.Insts.Fictionet_netNetHandlesTcpSocket n listener =
      match listener.listening.row with
      | none => ok (.Ok (), n)
      | some h => (do
        let r ← sockets.SocketSet.remove_tcp p.tcp p.udp n.sockets h
        ok (gives listener () r.1, { n with sockets := r.2 })) := by
  simp only [fictionet_net.net.Net.abort,
    fictionet_net.net.handles.TcpListener.Insts.Fictionet_netNetHandlesPrivateReset.reset]
  cases listener.listening.row with
  | none => simp
  | some h =>
    dsimp only
    congr 1
    funext ⟨given, _⟩
    cases given <;> simp [gives, fictionet_net.net.error.SocketError.new]

end NetAccept
