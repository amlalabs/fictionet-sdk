import NetProofs.Acceptance.OpenCalls

/-! # `Net::listen` is the stack's opening of a listener -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetAccept

set_option autoImplicit false

namespace NetCalls

/-- The listener as the program gets it, or net's name for the refusal. -/
def openedListener : core.result.Result sockets.listener.Listening sockets.listener.OpenError →
    SocketAnswer TcpListener ListenError
  | .Ok listening => .Ok { listening }
  | .Err e => .Err (listenRefused e)

/-- `net.listen(local, backlog, buffers, options)` is the stack's `listen`, whether or not it returns. -/
theorem listen_eq (p : PublicProfile) {T : Type} (into : core.convert.Into T ListenEnd) (n : NetOf p) (at_ : T)
    (backlog : Usize) (buffers : TcpBuffers) (options : TcpOptions) :
    nativeOpens.listen p into n at_ backlog buffers options = (do
      let named ← into.into at_
      let (answer, ss) ← sockets.listener.SocketSet.listen p.tcp p.udp n.sockets named backlog buffers options
      ok (openedListener answer, withSockets n ss)) := by
  unfold nativeOpens fictionet_net.net.Net.listen
  refine congrArg (Std.bind _) (funext fun named => congrArg (Std.bind _) (funext fun ⟨answer, next⟩ => ?_))
  rcases answer with _ | _ | _ | _ <;> rfl

/-- So it is one public `openListener`, whose answer the user gets. -/
theorem listen {p : PublicProfile} {T : Type} {into : core.convert.Into T ListenEnd} {n n' : NetOf p} {dev : p.D} {at_ : T}
    {backlog : Usize} {buffers : TcpBuffers} {options : TcpOptions} {answer}
    (ran : nativeOpens.listen p into n at_ backlog buffers options = ok (answer, n')) :
    ∃ named given next below, into.into at_ = ok named ∧ answer = openedListener given ∧ Leaves (before := stateOf n dev)
      (one (.openListener named backlog buffers options given next below)) (stateOf n' dev) := by
  rw [listen_eq] at ran
  obtain ⟨named, converted, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨given, next⟩, run, rest⟩ := Library.bind_ok_inv ran
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj rest
  exact ⟨named, given, next, run, converted, rfl, rfl⟩

end NetCalls
