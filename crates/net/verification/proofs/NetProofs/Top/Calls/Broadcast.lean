import NetProofs.Lemmas.Calls.Base
import NetProofs.Lemmas.Calls.DataAnswers
import NetProofs.Lemmas.Calls.InterfaceCore
import StackProofs.Effect.SocketSetMut
import StackProofs.Effect.SocketViewCalls

/-! # `Net::send_broadcast` is the stack's `send_slice` to the broadcast address

`Net::send_broadcast` is a single translated function on `Net` and does not go
through `sharedRef` or `mutRef`.

The theorem about the stack's trace starts from a net call that returned, on a
handle whose tag is not 0 (`minted`), as every handle the stack gives has. That a
call returns is not proved. The `_eq` theorem has neither premise: the net call
returns exactly when the stack's does. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll

set_option autoImplicit false

namespace NetCalls

/-- From 0.0.0.0 to 255.255.255.255, port `port`: how a host with no address yet
reaches every host on its link (RFC 1122 3.2.1.3 (a) and (c)). -/
def limitedBroadcast (port : U16) : sockets.udp.UdpTo :=
  { remote := { address := .V4 (Array.repeat 4#usize 255#u8), port := port }
    «local» := some (.V4 (Array.repeat 4#usize 0#u8)) }

/-- `Net::send_broadcast` runs the stack's `send_slice` on the socket's row, from
0.0.0.0 to 255.255.255.255 and `port`, and nothing else. -/
theorem send_broadcast_eq {p : PublicProfile} (n : NetOf p) (socket : fictionet_net.net.handles.BootstrapSocket)
    (port : U16) (data : Slice U8) :
    fictionet_net.net.Net.send_broadcast p.tcp p.udp n socket port data = (do
      let r ← sockets.udp_calls.UdpSockets.send_slice p.udp n.sockets.udp n.iface.core socket.h data
        (limitedBroadcast port)
      ok (answerOf udpSendError r.1, { n with sockets := { n.sockets with udp := r.2 } })) := by
  simp only [fictionet_net.net.Net.send_broadcast, StackEffect.socket_set_udp_mut_eq, StackEffect.udp_view_send_slice, interface_core_eq,
    fictionet_net.net.broadcast, limitedBroadcast, Std.bind_ok, Std.uncurry]
  congr 1
  funext ⟨given, _⟩
  cases given <;> simp [answerOf, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, from_udp_send_error_eq]

/-- So it is one public `send_slice` from 0.0.0.0 to 255.255.255.255 and the user's
port, whose answer the user gets. -/
theorem send_broadcast {p : PublicProfile} {n n' : NetOf p} {dev : p.D}
    {socket : fictionet_net.net.handles.BootstrapSocket} {port : U16} {data : Slice U8} {answer}
    (minted : socket.h.tag ≠ 0#u64)
    (ran : fictionet_net.net.Net.send_broadcast p.tcp p.udp n socket port data = ok (answer, n')) :
    ∃ given next below, answer = answerOf udpSendError given ∧
      Leaves (before := stateOf n dev)
        (one (.udpSendSlice socket.h minted data (limitedBroadcast port) given next below))
        (stateOf n' dev) := by
  rw [send_broadcast_eq] at ran
  obtain ⟨r, run, rest⟩ := Counted.bind_ok_inv ran
  simp only [ok.injEq, Prod.mk.injEq] at rest
  obtain ⟨rfl, rfl⟩ := rest
  exact ⟨r.1, r.2, (StackEffect.udp_view_send_slice _ ▸ run), rfl, rfl⟩

end NetCalls
