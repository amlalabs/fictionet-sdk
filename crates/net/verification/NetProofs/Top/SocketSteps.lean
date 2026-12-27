import NetProofs.Top.SocketCalls

/-! # Each call on a socket that changes the network is a step of the stack's public trace

`SocketCalls.lean` says that a call of `net` equals a call of the stack. Here that call is the step the
network takes: from `stateOf n dev`, with any device, the named `PublicCall` leaves `stateOf n' dev`, and
its answer is the program's. So a network of `PublicNetStart` after any calls stays one after these
(`reached_after`), and the stack's theorem over `PublicTrace`, `public_net_trace_correspondence`, holds of it.

`minted` says that the socket's handle has a tag other than 0. The ones `listen`, `connect`, `bind_udp` and `accept`
give have one (`listen_names`, `connect_names`, `bind_udp_names`, `accept_stream`, `accept_listener`), and
the program has no other way to a socket. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetCalls

set_option autoImplicit false

namespace NetAccept

variable {p : PublicProfile} {n n' : NetOf p} {dev : p.D}

private def joined {a b c : p.State} : PublicTrace p a b → PublicTrace p b c → PublicTrace p a c
  | .nil _, more => more
  | .cons call rest, more => .cons call (joined rest more)

/-- A network that public calls led to is one after more of them. -/
theorem reached_after {initial last : p.State} {dev' : p.D} {steps : PublicTrace p (stateOf n dev) last}
    (reached : Nonempty (PublicTrace p initial (stateOf n dev))) (leaves : Leaves steps (stateOf n' dev')) :
    Nonempty (PublicTrace p initial (stateOf n' dev')) := by
  have ends : last = stateOf n' dev' := leaves
  rw [← ends]
  exact reached.map (joined · steps)

/-! ## TCP -/

section

variable {stream : TcpStream} (minted : stream.h.tag ≠ 0#u64)
include minted

theorem tcp_set_options {options : sockets.tcp.TcpOptions} {answer}
    (ran : nativeSockets.setTcpOptions p n stream options = ok (answer, n')) :
    ∃ given next below, answer = told tcpOptionRefused id given ∧ Leaves (before := stateOf n dev)
      (one (.setTcpOptions stream.h minted options given next below)) (stateOf n' dev) := by
  rw [socket_calls_are_the_stacks.2.1.setTcpOptions] at ran
  obtain ⟨r, run, rest⟩ := Counted.bind_ok_inv ran
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj rest)
  exact ⟨r.1, r.2, run, rfl, rfl⟩

theorem tcp_shutdown {answer} (ran : nativeSockets.shutdown p n stream = ok (answer, n')) :
    ∃ given next below, answer = told closeRefused id given ∧ Leaves (before := stateOf n dev)
      (one (.closeTcp stream.h minted given next below)) (stateOf n' dev) := by
  rw [socket_calls_are_the_stacks.2.1.shutdown] at ran
  obtain ⟨r, run, rest⟩ := Counted.bind_ok_inv ran
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj rest)
  exact ⟨r.1, r.2, run, rfl, rfl⟩

theorem tcp_take_error {answer} (ran : nativeSockets.takeTcpError p n stream = ok (answer, n')) :
    ∃ given next below, answer = told dead id given ∧ Leaves (before := stateOf n dev)
      (one (.takeTcpIcmpError stream.h minted given next below)) (stateOf n' dev) := by
  rw [socket_calls_are_the_stacks.2.1.takeTcpError] at ran
  obtain ⟨r, run, rest⟩ := Counted.bind_ok_inv ran
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj rest)
  exact ⟨r.1, r.2, run, rfl, rfl⟩

/-- The count leaves out octets lost to a reset or a timeout. -/
theorem tcp_take_abandoned {answer} (ran : nativeSockets.takeAbandoned p n stream = ok (answer, n')) :
    ∃ given next below, answer = told dead id given ∧ Leaves (before := stateOf n dev)
      (one (.takeAbandoned stream.h minted given next below)) (stateOf n' dev) := by
  rw [socket_calls_are_the_stacks.2.1.takeAbandoned] at ran
  obtain ⟨r, run, rest⟩ := Counted.bind_ok_inv ran
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj rest)
  exact ⟨r.1, r.2, run, rfl, rfl⟩

theorem abort_stream {answer} (ran : nativeSockets.abortStream p n stream = ok (answer, n')) :
    ∃ given next below, answer = gives stream dead () given ∧ Leaves (before := stateOf n dev)
      (one (.removeTcp stream.h minted given next below)) (stateOf n' dev) := by
  rw [socket_calls_are_the_stacks.2.1.abortStream] at ran
  obtain ⟨r, run, rest⟩ := Counted.bind_ok_inv ran
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj rest)
  exact ⟨r.1, r.2, run, rfl, rfl⟩

end

/-! ## A listener

One with no row runs nothing of the stack, and the network stays as it was. -/

section

variable {listener : TcpListener}

theorem listener_set_options_waiting {options : sockets.tcp.TcpOptions} {answer kept}
    (row : listener.listening.row = none)
    (ran : nativeSockets.setListenerOptions p n listener options = ok (answer, n', kept)) : n' = n := by
  rw [socket_calls_are_the_stacks.2.1.setWaitingOptions p n listener options row] at ran
  split at ran <;> exact (Prod.mk.inj (Prod.mk.inj (Library.ok_inj ran)).2).1.symm

theorem listener_set_options {h : sockets.TcpHandle} {options : sockets.tcp.TcpOptions} {answer kept}
    (row : listener.listening.row = some h) (minted : h.tag ≠ 0#u64)
    (ran : nativeSockets.setListenerOptions p n listener options = ok (answer, n', kept)) :
    ∃ given next below, answer = told tcpOptionRefused id given ∧ kept.listening.row = some h ∧
      Leaves (before := stateOf n dev) (one (.setTcpOptions h minted options given next below)) (stateOf n' dev) := by
  rw [socket_calls_are_the_stacks.2.1.setListenerOptions p n listener h options row] at ran
  obtain ⟨r, run, rest⟩ := Counted.bind_ok_inv ran
  obtain ⟨rfl, left⟩ := Prod.mk.inj (Library.ok_inj rest)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj left
  refine ⟨r.1, r.2, run, rfl, ?_, rfl⟩
  obtain ⟨given, _⟩ := r
  cases given <;> exact row

theorem abort_listener_waiting {answer} (row : listener.listening.row = none)
    (ran : nativeSockets.abortListener p n listener = ok (answer, n')) : answer = .Ok () ∧ n' = n := by
  rw [socket_calls_are_the_stacks.2.1.abortWaiting p n listener row] at ran
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
  exact ⟨rfl, rfl⟩

theorem abort_listener {h : sockets.TcpHandle} {answer} (row : listener.listening.row = some h) (minted : h.tag ≠ 0#u64)
    (ran : nativeSockets.abortListener p n listener = ok (answer, n')) :
    ∃ given next below, answer = gives listener dead () given ∧ Leaves (before := stateOf n dev)
      (one (.removeTcp h minted given next below)) (stateOf n' dev) := by
  rw [socket_calls_are_the_stacks.2.1.abortListener p n listener h row] at ran
  obtain ⟨r, run, rest⟩ := Counted.bind_ok_inv ran
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj rest)
  exact ⟨r.1, r.2, run, rfl, rfl⟩

end

/-! ## UDP -/

section

variable {S : Type} {bound : BoundUdp S} {socket : S} {h : sockets.UdpHandle}
  (names : bound.privateUdpInst.handle socket () = ok h) (minted : h.tag ≠ 0#u64)
include names

theorem udp_set_options {options : sockets.udp.UdpOptions} {answer}
    (ran : nativeSockets.setUdpOptions p bound n socket options = ok (answer, n')) :
    ∃ given next below, answer = told udpOptionRefused id given ∧ Leaves (before := stateOf n dev)
      (one (.setUdpOptions h minted options given next below)) (stateOf n' dev) := by
  rw [socket_calls_are_the_stacks.2.1.setUdpOptions p bound n socket h options names] at ran
  obtain ⟨r, run, rest⟩ := Counted.bind_ok_inv ran
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj rest)
  exact ⟨r.1, r.2, run, rfl, rfl⟩

theorem udp_take_error {answer} (ran : nativeSockets.takeUdpError p bound n socket = ok (answer, n')) :
    ∃ given next below, answer = told dead id given ∧ Leaves (before := stateOf n dev)
      (one (.takeUdpError h minted given next below)) (stateOf n' dev) := by
  rw [socket_calls_are_the_stacks.2.1.takeUdpError p bound n socket h names] at ran
  obtain ⟨r, run, rest⟩ := Counted.bind_ok_inv ran
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj rest)
  exact ⟨r.1, r.2, run, rfl, rfl⟩

end

/-- The socket the program gets back, of either kind, has the same handle. -/
theorem start_bootstrap {socket : fictionet_net.net.handles.UdpSocket} {answer} (minted : socket.h.tag ≠ 0#u64)
    (ran : nativeSockets.startBootstrap p n socket = ok (answer, n')) :
    ∃ given next below, answer = gives socket bootstrapRefused { h := socket.h } given ∧
      Leaves (before := stateOf n dev) (one (.permitBootstrap socket.h minted given next below)) (stateOf n' dev) := by
  rw [socket_calls_are_the_stacks.2.1.startBootstrap] at ran
  obtain ⟨r, run, rest⟩ := Counted.bind_ok_inv ran
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj rest)
  exact ⟨r.1, r.2, run, rfl, rfl⟩

theorem end_bootstrap {socket : fictionet_net.net.handles.BootstrapSocket} {answer} (minted : socket.h.tag ≠ 0#u64)
    (ran : nativeSockets.endBootstrap p n socket = ok (answer, n')) :
    ∃ given next below, answer = gives socket dead { h := socket.h } given ∧
      Leaves (before := stateOf n dev) (one (.endBootstrap socket.h minted given next below)) (stateOf n' dev) := by
  rw [socket_calls_are_the_stacks.2.1.endBootstrap] at ran
  obtain ⟨r, run, rest⟩ := Counted.bind_ok_inv ran
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj rest)
  exact ⟨r.1, r.2, run, rfl, rfl⟩

/-! ## The network -/

theorem poll_maintenance {now : time.Instant} (ran : nativeSockets.pollMaintenance p n now = ok n') :
    ∃ next nextSockets below, Leaves (before := stateOf n dev)
      (one (.pollMaintenance now next nextSockets below)) (stateOf n' dev) := by
  rw [socket_calls_are_the_stacks.2.1.pollMaintenance] at ran
  obtain ⟨r, run, rest⟩ := Counted.bind_ok_inv ran
  obtain rfl := Library.ok_inj rest
  exact ⟨r.1, r.2, run, rfl⟩

end NetAccept
