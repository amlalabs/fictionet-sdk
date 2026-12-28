import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Accept.TellsTcpListenRefused
import StackProofs.Top.Accept.TellsTcpOpen
import StackProofs.Top.Glue.PollTcpOpenErrCases

/-! # `Tells` for `listen`, whatever it answers

`tellsCall_listen` joins the answers: `Ok`, a refusal by the socket set, and a refusal by TCP. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {s : Settings}

theorem tellsCall_listen (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64) (endpoint : sockets.ListenEndpoint)
    (answer : core.result.Result Unit sockets.tcp.ListenError) (next : p.TcpTable)
    (ran : sockets.calls.TcpCallsMutATcpSockets.listen p.tcp before.sockets.tcp handle endpoint = ok (answer, next)) :
    TellsCall codeOffsets s (PublicCall.listen (p := p) (before := before) handle minted endpoint answer next ran) := by
  cases answer with
  | Ok => exact tellsCall_listen_ok ..
  | Err =>
    cases listen_err_cases (StackEffect.tcp_view_listen _ ▸ ran) with
    | stale row =>
      exact tellsCall_no_call (listen_unknown_no_call row ran) fun r' step program =>
        ⟨_, tellsTcp_listen_unknown program endpoint row r' step⟩
    | port row zero =>
      exact tellsCall_no_call (listen_port_no_call zero row ran) fun r' step _ => ⟨_, tellsTcp_listen_port zero r' step⟩
    | refused => exact tellsCall_listen_refused ..

#print axioms tellsCall_listen

end StackAccept
