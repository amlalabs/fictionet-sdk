import StackProofs.Top.Accept.TellsTcpAcceptHandover
import StackProofs.Top.Accept.TellsTcpListenRefused
import StackProofs.Top.Accept.TellsTcpOpenRefused

/-! # `Tells` for `accept`, whatever it answers -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {s : Settings}

theorem tellsCall_accept (listener kept : sockets.listener.Listening)
    (minted : ∀ h, listener.row = some h → h.tag ≠ 0#u64)
    (answer : core.result.Result (Option sockets.TcpHandle) sockets.listener.AcceptError) (next : p.Sockets)
    (ran : sockets.listener.SocketSet.accept p.tcp p.udp before.sockets listener = ok (answer, next, kept)) :
    TellsCall codeOffsets s (PublicCall.accept (p := p) (before := before) listener minted answer next kept ran) := by
  cases accept_run ran with
  | port zero => exact tellsCall_accept_port zero ran
  | hopLimit _ zero =>
    exact tellsCall_no_call (accept_unusable_no_call (.inr zero) ran) fun r' step _ =>
      ⟨_, tellsTcp_accept_option zero r' step⟩
  | stale row status => exact tellsCall_accept_unknown row status ran
  | unarmed | pending | relisten => exact tellsCall_accept_none ..
  | handover row status state closed acked arm usable =>
    exact tellsCall_accept_handover row status state closed acked arm usable ran
  | relistenRefused row status closed nothing listen mapped usable =>
    -- The handle names a socket and the port is not zero, so TCP refused.
    cases listen_err_cases listen with
    | stale at_ =>
      obtain ⟨_, found, -⟩ := tcpSockets_status_ok_spec status
      cases Library.ok_inj (at_.symm.trans found)
    | port _ zero => exact absurd zero usable.1
    | refused =>
      cases Library.ok_inj mapped
      exact tellsCall_accept_relisten_refused minted row status closed nothing listen usable ran

#print axioms tellsCall_accept

end StackAccept
