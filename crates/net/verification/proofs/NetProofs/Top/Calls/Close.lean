import NetProofs.Acceptance.SocketCalls

/-! # `Net::close` is the stack's release or removal of the socket -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetAccept

set_option autoImplicit false

namespace NetCalls

/-! ## A stream -/

/-- Closing a stream runs the stack's `release_tcp` on its row and nothing else. -/
theorem close_stream_eq {p : PublicProfile} (n : NetOf p) (stream : fictionet_net.net.handles.TcpStream) :
    fictionet_net.net.Net.close p.tcp p.udp p.link.mem p.ip.mem
        fictionet_net.net.handles.TcpStream.Insts.Fictionet_netNetHandlesSocket n stream = (do
      let r ← sockets.SocketSet.release_tcp p.tcp p.udp n.sockets stream.h
      ok (gives stream () r.1, { n with sockets := r.2 })) := by
  simp only [fictionet_net.net.Net.close,
    fictionet_net.net.handles.TcpStream.Insts.Fictionet_netNetHandlesPrivateSealed.give_up]
  congr 1
  funext ⟨a, ss⟩
  cases a <;> simp [gives, fictionet_net.net.error.SocketError.new]

/-- So it is one public `release_tcp`, whose answer the user gets. -/
theorem close_stream {p : PublicProfile} {n n' : NetOf p} {dev : p.D} {stream : fictionet_net.net.handles.TcpStream}
    {answer} (minted : stream.h.tag ≠ 0#u64)
    (ran : fictionet_net.net.Net.close p.tcp p.udp p.link.mem p.ip.mem
      fictionet_net.net.handles.TcpStream.Insts.Fictionet_netNetHandlesSocket n stream = ok (answer, n')) :
    ∃ given next below, answer = gives stream () given ∧
      Leaves (before := stateOf n dev) (one (.releaseTcp stream.h minted given next below)) (stateOf n' dev) := by
  rw [close_stream_eq] at ran
  obtain ⟨r, run, rest⟩ := Counted.bind_ok_inv ran
  simp only [ok.injEq, Prod.mk.injEq] at rest
  obtain ⟨rfl, rfl⟩ := rest
  exact ⟨r.1, r.2, run, rfl, rfl⟩

/-! ## A UDP socket -/

/-- Closing a UDP socket runs the stack's `remove_udp` on its row and nothing else. -/
theorem close_udp_eq {p : PublicProfile} (n : NetOf p) (socket : fictionet_net.net.handles.UdpSocket) :
    fictionet_net.net.Net.close p.tcp p.udp p.link.mem p.ip.mem
        fictionet_net.net.handles.UdpSocket.Insts.Fictionet_netNetHandlesSocket n socket = (do
      let r ← sockets.SocketSet.remove_udp p.tcp p.udp n.sockets socket.h
      ok (gives socket () r.1, { n with sockets := r.2 })) := by
  simp only [fictionet_net.net.Net.close,
    fictionet_net.net.handles.UdpSocket.Insts.Fictionet_netNetHandlesPrivateSealed.give_up]
  congr 1
  funext ⟨a, ss⟩
  cases a <;> simp [gives, fictionet_net.net.error.SocketError.new]

/-- So it is one public `remove_udp`, whose answer the user gets. -/
theorem close_udp {p : PublicProfile} {n n' : NetOf p} {dev : p.D} {socket : fictionet_net.net.handles.UdpSocket}
    {answer} (minted : socket.h.tag ≠ 0#u64)
    (ran : fictionet_net.net.Net.close p.tcp p.udp p.link.mem p.ip.mem
      fictionet_net.net.handles.UdpSocket.Insts.Fictionet_netNetHandlesSocket n socket = ok (answer, n')) :
    ∃ given next below, answer = gives socket () given ∧
      Leaves (before := stateOf n dev) (one (.removeUdp socket.h minted given next below)) (stateOf n' dev) := by
  rw [close_udp_eq] at ran
  obtain ⟨r, run, rest⟩ := Counted.bind_ok_inv ran
  simp only [ok.injEq, Prod.mk.injEq] at rest
  obtain ⟨rfl, rfl⟩ := rest
  exact ⟨r.1, r.2, run, rfl, rfl⟩

/-- Closing a socket that looks for an address runs the stack's `remove_udp` on its row and nothing else. -/
theorem close_bootstrap_eq {p : PublicProfile} (n : NetOf p) (socket : fictionet_net.net.handles.BootstrapSocket) :
    fictionet_net.net.Net.close p.tcp p.udp p.link.mem p.ip.mem
        fictionet_net.net.handles.BootstrapSocket.Insts.Fictionet_netNetHandlesSocket n socket = (do
      let r ← sockets.SocketSet.remove_udp p.tcp p.udp n.sockets socket.h
      ok (gives socket () r.1, { n with sockets := r.2 })) := by
  simp only [fictionet_net.net.Net.close,
    fictionet_net.net.handles.BootstrapSocket.Insts.Fictionet_netNetHandlesPrivateSealed.give_up]
  congr 1
  funext ⟨a, ss⟩
  cases a <;> simp [gives, fictionet_net.net.error.SocketError.new]

/-- So it is one public `remove_udp`, whose answer the user gets. -/
theorem close_bootstrap {p : PublicProfile} {n n' : NetOf p} {dev : p.D}
    {socket : fictionet_net.net.handles.BootstrapSocket} {answer} (minted : socket.h.tag ≠ 0#u64)
    (ran : fictionet_net.net.Net.close p.tcp p.udp p.link.mem p.ip.mem
      fictionet_net.net.handles.BootstrapSocket.Insts.Fictionet_netNetHandlesSocket n socket = ok (answer, n')) :
    ∃ given next below, answer = gives socket () given ∧
      Leaves (before := stateOf n dev) (one (.removeUdp socket.h minted given next below)) (stateOf n' dev) := by
  rw [close_bootstrap_eq] at ran
  obtain ⟨r, run, rest⟩ := Counted.bind_ok_inv ran
  simp only [ok.injEq, Prod.mk.injEq] at rest
  obtain ⟨rfl, rfl⟩ := rest
  exact ⟨r.1, r.2, run, rfl, rfl⟩

/-! ## A listener -/

/-- Closing a listener runs the stack's `close_listener` on it and nothing else. -/
theorem close_listener_eq {p : PublicProfile} (n : NetOf p) (listener : fictionet_net.net.handles.TcpListener) :
    fictionet_net.net.Net.close p.tcp p.udp p.link.mem p.ip.mem
        fictionet_net.net.handles.TcpListener.Insts.Fictionet_netNetHandlesSocket n listener = (do
      let r ← sockets.listener.SocketSet.close_listener p.tcp p.udp n.sockets listener.listening
      ok (gives listener () r.1, { n with sockets := r.2 })) := by
  simp only [fictionet_net.net.Net.close,
    fictionet_net.net.handles.TcpListener.Insts.Fictionet_netNetHandlesPrivateSealed.give_up]
  congr 1
  funext ⟨a, ss⟩
  cases a <;> simp [gives, fictionet_net.net.error.SocketError.new]

/-- So it is one public `close_listener`, whose answer the user gets. -/
theorem close_listener {p : PublicProfile} {n n' : NetOf p} {dev : p.D} {listener : fictionet_net.net.handles.TcpListener}
    {answer} (minted : ListenerMinted listener.listening)
    (ran : fictionet_net.net.Net.close p.tcp p.udp p.link.mem p.ip.mem
      fictionet_net.net.handles.TcpListener.Insts.Fictionet_netNetHandlesSocket n listener = ok (answer, n')) :
    ∃ given next below, answer = gives listener () given ∧
      Leaves (before := stateOf n dev) (one (.closeListener listener.listening minted given next below)) (stateOf n' dev) := by
  rw [close_listener_eq] at ran
  obtain ⟨r, run, rest⟩ := Counted.bind_ok_inv ran
  simp only [ok.injEq, Prod.mk.injEq] at rest
  obtain ⟨rfl, rfl⟩ := rest
  exact ⟨r.1, r.2, run, rfl, rfl⟩

end NetCalls
