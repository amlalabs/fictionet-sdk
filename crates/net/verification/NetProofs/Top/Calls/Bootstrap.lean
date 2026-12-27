import NetProofs.Lemmas.Calls.Refused

/-! # The calls that start and end a socket's search for an address are the stack's -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetCalls

set_option autoImplicit false

namespace NetAccept

/-- `Net::start_bootstrap` is the stack's `permit_ipv4_bootstrap` on the socket's row. -/
theorem start_bootstrap_eq {p : PublicProfile} (n : NetOf p) (socket : fictionet_net.net.handles.UdpSocket) :
    fictionet_net.net.Net.start_bootstrap p.tcp p.udp n socket = (do
      let r ← sockets.SocketSet.permit_ipv4_bootstrap p.tcp p.udp n.sockets socket.h
      ok (gives socket bootstrapRefused { h := socket.h } r.1, { n with sockets := r.2 })) := by
  simp only [fictionet_net.net.Net.start_bootstrap]
  congr 1
  funext ⟨given, _⟩
  cases given <;> simp [gives, core.convert.IntoFrom.into, from_bootstrap_error_eq,
    fictionet_net.net.error.SocketError.new]

/-- `Net::end_bootstrap` is the stack's `end_ipv4_bootstrap` on the socket's row. -/
theorem end_bootstrap_eq {p : PublicProfile} (n : NetOf p) (socket : fictionet_net.net.handles.BootstrapSocket) :
    fictionet_net.net.Net.end_bootstrap p.tcp p.udp n socket = (do
      let r ← sockets.SocketSet.end_ipv4_bootstrap p.tcp p.udp n.sockets socket.h
      ok (gives socket dead { h := socket.h } r.1, { n with sockets := r.2 })) := by
  simp only [fictionet_net.net.Net.end_bootstrap]
  congr 1
  funext ⟨given, _⟩
  cases given <;> simp [gives, core.convert.IntoFrom.into, from_dead_eq, fictionet_net.net.error.SocketError.new]

end NetAccept
