import NetProofs.Lemmas.Calls.Base
import StackProofs.Effect.SocketSetTcp
import StackProofs.Effect.TcpStateEq

/-! # `Net::close` is the stack's release or removal of the socket's row -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll

set_option autoImplicit false

namespace NetCalls

/-- What the user reads of the stack's answer: a refused `socket` comes back with
the error. -/
def closeAnswer {S : Type} (socket : S) : core.result.Result Unit sockets.InvalidHandle →
    core.result.Result Unit (fictionet_net.net.error.SocketError S)
  | .Ok _ => .Ok ()
  | .Err _ => .Err { socket := socket, error := .InvalidHandle }

/-! ## A stream -/

/-- Closing a stream runs the stack's `release_tcp` on its row and nothing else. -/
theorem close_stream_eq {p : PublicProfile} (n : NetOf p) (stream : fictionet_net.net.handles.TcpStream) :
    fictionet_net.net.Net.close p.tcp p.udp
        fictionet_net.net.handles.TcpStream.Insts.Fictionet_netNetHandlesSocket n stream = (do
      let r ← sockets.SocketSet.release_tcp p.tcp p.udp n.sockets stream.h
      ok (closeAnswer stream r.1, { n with sockets := r.2 })) := by
  simp only [fictionet_net.net.Net.close,
    fictionet_net.net.handles.TcpStream.Insts.Fictionet_netNetHandlesPrivateSealed.give_up, Std.bind_assoc]
  congr 1
  funext ⟨a, ss⟩
  cases a <;> simp [core.result.Result.Insts.CoreOpsTry.branch, closeAnswer,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    fictionet_net.net.error.Error.Insts.CoreConvertFromInvalidHandle.from, fictionet_net.net.error.SocketError.new]

/-- So it is one public `release_tcp`, whose answer the user gets. -/
theorem close_stream {p : PublicProfile} {n n' : NetOf p} {dev : p.D} {stream : fictionet_net.net.handles.TcpStream}
    {answer} (minted : stream.h.tag ≠ 0#u64)
    (ran : fictionet_net.net.Net.close p.tcp p.udp
      fictionet_net.net.handles.TcpStream.Insts.Fictionet_netNetHandlesSocket n stream = ok (answer, n')) :
    ∃ given next below, answer = closeAnswer stream given ∧
      Leaves (before := stateOf n dev) (one (.releaseTcp stream.h minted given next below)) (stateOf n' dev) := by
  rw [close_stream_eq] at ran
  obtain ⟨r, run, rest⟩ := Counted.bind_ok_inv ran
  simp only [ok.injEq, Prod.mk.injEq] at rest
  obtain ⟨rfl, rfl⟩ := rest
  exact ⟨r.1, r.2, run, rfl, rfl⟩

/-! ## A UDP socket -/

/-- Closing a UDP socket runs the stack's `remove_udp` on its row and nothing else. -/
theorem close_udp_eq {p : PublicProfile} (n : NetOf p) (socket : fictionet_net.net.handles.UdpSocket) :
    fictionet_net.net.Net.close p.tcp p.udp
        fictionet_net.net.handles.UdpSocket.Insts.Fictionet_netNetHandlesSocket n socket = (do
      let r ← sockets.SocketSet.remove_udp p.tcp p.udp n.sockets socket.h
      ok (closeAnswer socket r.1, { n with sockets := r.2 })) := by
  simp only [fictionet_net.net.Net.close,
    fictionet_net.net.handles.UdpSocket.Insts.Fictionet_netNetHandlesPrivateSealed.give_up, Std.bind_assoc]
  congr 1
  funext ⟨a, ss⟩
  cases a <;> simp [core.result.Result.Insts.CoreOpsTry.branch, closeAnswer,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    fictionet_net.net.error.Error.Insts.CoreConvertFromInvalidHandle.from, fictionet_net.net.error.SocketError.new]

/-- So it is one public `remove_udp`, whose answer the user gets. -/
theorem close_udp {p : PublicProfile} {n n' : NetOf p} {dev : p.D} {socket : fictionet_net.net.handles.UdpSocket}
    {answer} (minted : socket.h.tag ≠ 0#u64)
    (ran : fictionet_net.net.Net.close p.tcp p.udp
      fictionet_net.net.handles.UdpSocket.Insts.Fictionet_netNetHandlesSocket n socket = ok (answer, n')) :
    ∃ given next below, answer = closeAnswer socket given ∧
      Leaves (before := stateOf n dev) (one (.removeUdp socket.h minted given next below)) (stateOf n' dev) := by
  rw [close_udp_eq] at ran
  obtain ⟨r, run, rest⟩ := Counted.bind_ok_inv ran
  simp only [ok.injEq, Prod.mk.injEq] at rest
  obtain ⟨rfl, rfl⟩ := rest
  exact ⟨r.1, r.2, run, rfl, rfl⟩

/-- Closing a socket that looks for an address runs the stack's `remove_udp` on its row and nothing else. -/
theorem close_bootstrap_eq {p : PublicProfile} (n : NetOf p) (socket : fictionet_net.net.handles.BootstrapSocket) :
    fictionet_net.net.Net.close p.tcp p.udp
        fictionet_net.net.handles.BootstrapSocket.Insts.Fictionet_netNetHandlesSocket n socket = (do
      let r ← sockets.SocketSet.remove_udp p.tcp p.udp n.sockets socket.h
      ok (closeAnswer socket r.1, { n with sockets := r.2 })) := by
  simp only [fictionet_net.net.Net.close,
    fictionet_net.net.handles.BootstrapSocket.Insts.Fictionet_netNetHandlesPrivateSealed.give_up, Std.bind_assoc]
  congr 1
  funext ⟨a, ss⟩
  cases a <;> simp [core.result.Result.Insts.CoreOpsTry.branch, closeAnswer,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    fictionet_net.net.error.Error.Insts.CoreConvertFromInvalidHandle.from, fictionet_net.net.error.SocketError.new]

/-- So it is one public `remove_udp`, whose answer the user gets. -/
theorem close_bootstrap {p : PublicProfile} {n n' : NetOf p} {dev : p.D}
    {socket : fictionet_net.net.handles.BootstrapSocket} {answer} (minted : socket.h.tag ≠ 0#u64)
    (ran : fictionet_net.net.Net.close p.tcp p.udp
      fictionet_net.net.handles.BootstrapSocket.Insts.Fictionet_netNetHandlesSocket n socket = ok (answer, n')) :
    ∃ given next below, answer = closeAnswer socket given ∧
      Leaves (before := stateOf n dev) (one (.removeUdp socket.h minted given next below)) (stateOf n' dev) := by
  rw [close_bootstrap_eq] at ran
  obtain ⟨r, run, rest⟩ := Counted.bind_ok_inv ran
  simp only [ok.injEq, Prod.mk.injEq] at rest
  obtain ⟨rfl, rfl⟩ := rest
  exact ⟨r.1, r.2, run, rfl, rfl⟩

/-! ## A listener -/

/-- What the native test for SYN-RECEIVED answers. -/
private theorem synReceived_eq (state : sockets.tcp.State) :
    sockets.tcp.State.Insts.CoreCmpPartialEqState.eq state .SynReceived =
      ok (match state with
        | .SynReceived => true
        | _ => false) := by
  obtain ⟨same, run, means⟩ := StackEffect.tcp_state_eq state .SynReceived
  rw [run]
  cases state <;> simp_all

/-- Closing a listener with no row calls nothing. With a row it reads the row's
status; a row in SYN-RECEIVED is released, any other removed. -/
theorem close_listener_eq {p : PublicProfile} (n : NetOf p) (listener : fictionet_net.net.handles.TcpListener) :
    fictionet_net.net.Net.close p.tcp p.udp
        fictionet_net.net.handles.TcpListener.Insts.Fictionet_netNetHandlesSocket n listener =
      (match listener.listening.row with
      | none => ok (.Ok (), n)
      | some h => do
        let status ← sockets.tcp.TcpSockets.status p.tcp n.sockets.tcp h
        match status with
        | .Err e => ok (closeAnswer listener (.Err e), n)
        | .Ok read =>
          let r ← match read.state with
            | .SynReceived => sockets.SocketSet.release_tcp p.tcp p.udp n.sockets h
            | _ => sockets.SocketSet.remove_tcp p.tcp p.udp n.sockets h
          ok (closeAnswer listener r.1, { n with sockets := r.2 })) := by
  simp only [fictionet_net.net.Net.close,
    fictionet_net.net.handles.TcpListener.Insts.Fictionet_netNetHandlesPrivateSealed.give_up]
  cases listener.listening.row with
  | none => simp
  | some h =>
    simp only [StackEffect.socket_set_tcp_eq, Std.bind_ok, Std.bind_assoc]
    congr 1
    funext status
    cases status with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, closeAnswer,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        fictionet_net.net.error.Error.Insts.CoreConvertFromInvalidHandle.from, fictionet_net.net.error.SocketError.new]
    | Ok read =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, synReceived_eq]
      cases read.state <;> simp only [Bool.false_eq_true, ite_true, ite_false, Std.bind_assoc] <;>
      · congr 1
        funext ⟨a, ss⟩
        cases a <;> simp [closeAnswer, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          fictionet_net.net.error.Error.Insts.CoreConvertFromInvalidHandle.from,
          fictionet_net.net.error.SocketError.new]

/-- Closing a listener with no row changes nothing and is never refused. -/
theorem close_listener_none {p : PublicProfile} {n n' : NetOf p} {dev : p.D}
    {listener : fictionet_net.net.handles.TcpListener} {answer} (row : listener.listening.row = none)
    (ran : fictionet_net.net.Net.close p.tcp p.udp
      fictionet_net.net.handles.TcpListener.Insts.Fictionet_netNetHandlesSocket n listener = ok (answer, n')) :
    answer = .Ok () ∧ Leaves (.nil (stateOf n dev)) (stateOf n' dev) := by
  rw [close_listener_eq, row] at ran
  simp only [ok.injEq, Prod.mk.injEq] at ran
  obtain ⟨rfl, rfl⟩ := ran
  exact ⟨rfl, rfl⟩

/-- Closing a listener with a row is a public `status`, and then, unless that
refused the handle, one public call more: `release_tcp` for a row in SYN-RECEIVED,
`remove_tcp` for any other. The user gets the last answer. -/
theorem close_listener_some {p : PublicProfile} {n n' : NetOf p} {dev : p.D}
    {listener : fictionet_net.net.handles.TcpListener} {h : sockets.TcpHandle} {answer}
    (row : listener.listening.row = some h) (minted : h.tag ≠ 0#u64)
    (ran : fictionet_net.net.Net.close p.tcp p.udp
      fictionet_net.net.handles.TcpListener.Insts.Fictionet_netNetHandlesSocket n listener = ok (answer, n')) :
    ∃ status, ∃ read : sockets.tcp.TcpSockets.status p.tcp n.sockets.tcp h = ok status, match status with
      | .Err e => answer = closeAnswer listener (.Err e) ∧
        Leaves (before := stateOf n dev) (one (.tcpStatus h minted (.Err e) read)) (stateOf n' dev)
      | .Ok seen => ∃ given next, answer = closeAnswer listener given ∧
        ((seen.state = sockets.tcp.State.SynReceived ∧ ∃ below, Leaves (before := stateOf n dev)
            (.cons (.tcpStatus h minted (.Ok seen) read) (one (.releaseTcp h minted given next below)))
            (stateOf n' dev)) ∨
          (seen.state ≠ sockets.tcp.State.SynReceived ∧ ∃ below, Leaves (before := stateOf n dev)
            (.cons (.tcpStatus h minted (.Ok seen) read) (one (.removeTcp h minted given next below)))
            (stateOf n' dev))) := by
  rw [close_listener_eq, row] at ran
  obtain ⟨status, read, ran⟩ := Counted.bind_ok_inv ran
  refine ⟨status, read, ?_⟩
  cases status with
  | Err e =>
    simp only [ok.injEq, Prod.mk.injEq] at ran
    obtain ⟨rfl, rfl⟩ := ran
    exact ⟨rfl, rfl⟩
  | Ok seen =>
    obtain ⟨r, run, rest⟩ := Counted.bind_ok_inv ran
    simp only [ok.injEq, Prod.mk.injEq] at rest
    obtain ⟨rfl, rfl⟩ := rest
    refine ⟨r.1, r.2, rfl, ?_⟩
    split at run
    · exact .inl ⟨‹_›, run, rfl⟩
    · exact .inr ⟨‹_›, run, rfl⟩

end NetCalls
