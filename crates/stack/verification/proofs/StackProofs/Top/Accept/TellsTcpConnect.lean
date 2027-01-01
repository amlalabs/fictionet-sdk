import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Accept.Clocked
import StackProofs.Top.Accept.TellsTcpConnectBusy
import StackProofs.Top.Accept.TellsTcpConnectRefused
import StackProofs.Top.Accept.TellsTcpOpen
import StackProofs.Top.Glue.PollTcpOpenErrCases

/-! # `Tells` for `connect`, whatever it answers

`tellsCall_connect` joins the answers: `Ok`, a refusal by the socket set, no ends to open, and a refusal by TCP. The
interface holds the addresses it was given, as it does between any two calls (`SettingsStand`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {s : Settings}

theorem tellsCall_connect (held : AddressesHeld before.ifaceState.cx) (handle : sockets.TcpHandle)
    (minted : handle.tag ≠ 0#u64) (remote : addresses.Endpoint) (from_ : sockets.ListenEndpoint)
    (answer : core.result.Result Unit sockets.tcp.ConnectError) (next : p.TcpTable) (cx : p.Iface)
    (ran : sockets.calls.TcpCallsMutATcpSockets.connect p.tcp p.link.mem p.ip.mem before.sockets.tcp handle before.ifaceState remote from_ =
      ok (answer, next, cx)) :
    TellsCall codeOffsets s
      (PublicCall.connect (p := p) (before := before) handle minted remote from_ answer next cx ran) := by
  cases answer with
  | Ok => exact tellsCall_connect_ok ..
  | Err =>
    cases connect_err_cases (StackEffect.tcp_view_connect _ ▸ ran) with
    | stale row =>
      exact tellsCall_no_call (connect_unknown_no_call row ran) fun r' step program =>
        ⟨_, tellsTcp_connect_unknown program remote from_ row r' step⟩
    | busy row read past => exact tellsCall_connect_busy row read past ran
    | ends row read opens none_ =>
      exact tellsCall_tcp (connect_busy_no_call row read (.inr ⟨opens, _, none_⟩) ran)
        fun _ _ stands shown _ _ _ _ =>
          ⟨_, tellsTcp_connect_ends stands.reached stands.holds held none_
            (by simp [Records.and, stands.records.ipLog])
            (shown.clock_after.trans (congrArg Nat.cast (StackAcceptJoin.now_after stands.reached
              (PublicCall.connect handle minted remote from_ _ _ _ ran)))) shown.addressing⟩
    | refused row read opens chosen => exact tellsCall_connect_refused row read opens chosen ran

#print axioms tellsCall_connect

end StackAccept
