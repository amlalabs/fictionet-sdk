import StackProofs.Effect.SocketViewCalls
import StackProofs.Effect.Sockets.TcpConnect
import StackProofs.Acceptance.PublicCall
import StackProofs.Effect.BindUdp
import StackProofs.Top.Glue.PollConfigGenCount
import StackProofs.Top.Glue.PollNativeGivenSetters
import StackProofs.Top.Glue.PollPublicListenerSteps
import StackProofs.Top.Glue.PollPublicWakeReads

/-! # The public calls that set the stack, and the others

A poll, a setter, `sync_sockets` and `learn_neighbour4` may change the stack below the sockets (`PublicCall.setsStack`).
Every other call leaves the stack, and the count of the configuration that the sockets took last. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

section Sockets

variable {TM UM TE UE B G C O U P Rows Addr : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {udp : sockets.UdpMemory UM UE U P Rows Addr} {ss after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}

private theorem add_tcp_count {answer} {buffers} (ran : sockets.SocketSet.add_tcp tcp udp ss buffers = ok (answer, after)) :
    after.config_gen = ss.config_gen := by
  unfold sockets.SocketSet.add_tcp at ran
  obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj ran; rfl

private theorem remove_tcp_count {handle answer}
    (ran : sockets.SocketSet.remove_tcp tcp udp ss handle = ok (answer, after)) : after.config_gen = ss.config_gen := by
  unfold sockets.SocketSet.remove_tcp at ran
  obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨found, -, ran⟩ := Library.bind_ok_inv ran
  cases found <;> (obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran; cases Library.ok_inj ran; rfl)

private theorem release_tcp_count {handle answer}
    (ran : sockets.SocketSet.release_tcp tcp udp ss handle = ok (answer, after)) : after.config_gen = ss.config_gen := by
  unfold sockets.SocketSet.release_tcp at ran
  obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨found, -, ran⟩ := Library.bind_ok_inv ran
  cases found <;> (obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran; cases Library.ok_inj ran; rfl)

private theorem ListenerSteps.count {known : sockets.TcpHandle → Prop} (steps : ListenerSteps tcp udp known ss after) :
    after.config_gen = ss.config_gen := by
  induction steps with
  | refl => rfl
  | tail _ step ih =>
    cases step with
    | add ran => exact (add_tcp_count ran).trans ih
    | release _ ran => exact (release_tcp_count ran).trans ih
    | remove _ ran => exact (remove_tcp_count ran).trans ih
    | next | setOptions | listen => exact ih

private theorem add_udp_count {buffers answer} (ran : sockets.SocketSet.add_udp tcp udp ss buffers = ok (answer, after)) :
    after.config_gen = ss.config_gen := by
  unfold sockets.SocketSet.add_udp at ran
  obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj ran; rfl

private theorem remove_udp_count {handle answer}
    (ran : sockets.SocketSet.remove_udp tcp udp ss handle = ok (answer, after)) : after.config_gen = ss.config_gen := by
  unfold sockets.SocketSet.remove_udp at ran
  obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj ran; rfl

/-- The permission is a flag beside the count. -/
private theorem permit_count {handle answer}
    (ran : sockets.SocketSet.permit_ipv4_bootstrap tcp udp ss handle = ok (answer, after)) :
    after.config_gen &&& ~~~9223372036854775808#u64 = ss.config_gen &&& ~~~9223372036854775808#u64 := by
  unfold sockets.SocketSet.permit_ipv4_bootstrap at ran
  obtain ⟨found, -, ran⟩ := Library.bind_ok_inv ran
  cases found with
  | Err => cases Library.ok_inj ran; rfl
  | Ok =>
    obtain ⟨⟨permitted, _⟩, -, ran⟩ := Library.bind_ok_inv ran
    cases permitted with
    | Err => cases Library.ok_inj ran; rfl
    | Ok =>
      obtain ⟨_, set, ran⟩ := Library.bind_ok_inv ran
      cases Library.ok_inj ran
      exact aux_gen_set_keeps_count set

private theorem end_count {handle answer}
    (ran : sockets.SocketSet.end_ipv4_bootstrap tcp udp ss handle = ok (answer, after)) :
    after.config_gen = ss.config_gen := by
  unfold sockets.SocketSet.end_ipv4_bootstrap at ran
  obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨found, -, ran⟩ := Library.bind_ok_inv ran
  cases found <;> (obtain ⟨_, -, ran⟩ := Library.bind_ok_inv ran; cases Library.ok_inj ran; rfl)

end Sockets

variable {p : PublicProfile} {before after : p.State}

/-- The calls that may change the stack, or tell the sockets of it. -/
def PublicCall.setsStack : PublicCall p before after → Bool
  | .poll .. | .pollIngressSingle .. | .pollEgress .. | .setIpAddrs .. | .applyRoutes .. | .setAnyIp ..
  | .joinGroup4 .. | .joinGroup6 .. | .leaveGroup4 .. | .leaveGroup6 .. | .setReceiveLimit ..
  | .setReassemblyTimeout .. | .setHardwareAddr .. | .learnNeighbour4 .. => true
  | _ => false

/-- The others leave the stack. -/
theorem PublicCall.leaves_stack {call : PublicCall p before after} (other : call.setsStack = false) :
    after.ifaceState.stack = before.ifaceState.stack := by
  cases call with
  | pollAt _ _ _ ran => exact congrArg (·.stack) (PollAtRead.of_run ran).2
  | pollDelay _ _ _ ran => exact congrArg (·.stack) (PollDelayRead.of_run ran).2
  | setRoutes _ _ _ ran => exact (set_routes_frame ran).1
  | connect _ _ _ _ _ _ _ ran =>
    exact congrArg (·.stack) (StackEffect.tcpSockets_connect_frame (StackEffect.tcp_view_connect p.tcp ▸ ran))
  | _ => first | rfl | cases other

/-- The others keep the count of the configuration that the sockets took last. -/
theorem PublicCall.leaves_count {call : PublicCall p before after} (other : call.setsStack = false) :
    after.sockets.config_gen &&& ~~~9223372036854775808#u64 =
      before.sockets.config_gen &&& ~~~9223372036854775808#u64 := by
  have listener on := (call.listener_steps on .any trivial fun _ _ => trivial).1.count
  cases call with
  | addTcp _ _ _ ran => exact congrArg (· &&& _) (add_tcp_count ran)
  | removeTcp _ _ _ _ ran => exact congrArg (· &&& _) (remove_tcp_count ran)
  | releaseTcp _ _ _ _ ran => exact congrArg (· &&& _) (release_tcp_count ran)
  | openListener | accept | closeListener | abortListener | setListenerOptions => exact congrArg (· &&& _) (listener rfl)
  | addUdp _ _ _ ran => exact congrArg (· &&& _) (add_udp_count ran)
  | removeUdp _ _ _ _ ran => exact congrArg (· &&& _) (remove_udp_count ran)
  | bindUdp _ _ _ _ _ ran => obtain ⟨_, _, _, -, -, -, same⟩ := StackEffect.bind_udp_iff.mp ran; rw [same]
  | permitBootstrap _ _ _ _ ran => exact permit_count ran
  | endBootstrap _ _ _ _ ran => exact congrArg (· &&& _) (end_count ran)
  | _ => first | rfl | cases other

#print axioms PublicCall.leaves_stack
#print axioms PublicCall.leaves_count

end StackGlue.Poll
