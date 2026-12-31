import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Accept.TcpRecordAfter
import StackProofs.Top.Accept.TcpRefusedOpen
import StackProofs.Top.Glue.PollTcpTableRanOpen

/-! # `Tells` for `listen` whose passive OPEN the host refused

It says `InvalidState`, and `StandsWith.listen_refused` has the reason. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {s : Settings} {handle : sockets.TcpHandle}

theorem tellsCall_listen_refused (minted : handle.tag ≠ 0#u64) (endpoint : sockets.ListenEndpoint) (next : p.TcpTable)
    (ran : sockets.calls.TcpCallsMutATcpSockets.listen p.tcp before.sockets.tcp handle endpoint =
      ok (.Err .InvalidState, next)) :
    TellsCall codeOffsets s
      (PublicCall.listen (p := p) (before := before) handle minted endpoint (.Err .InvalidState) next ran) := by
  rw [StackEffect.tcp_view_listen] at ran
  have calls_ mtu := public_tcp_listen_calls (laws := p.storage.tcpLayer) (mtu := mtu) (opens := fun _ => True)
    p.storage.tcpLayer.rows (fun _ _ => trivial) ran
  obtain ⟨calls, named, -⟩ := calls_ 0#u32
  refine tellsCall_tcp named @fun _ m g _ _ _ stands _ _ _ reached _ => ?_
  obtain ⟨_, again, made⟩ := calls_ m.base.mtu
  cases Library.ok_inj (named.symm.trans again)
  obtain ⟨_, _, -, -, unopened⟩ := public_tcp_listen_err_calls p.storage.tcpEntries ran named
  refine ⟨g, stands.around_of_refused minted made unopened, ?_, rfl⟩
  rcases stands.listen_refused minted ran made named (rel_ran stands.records stands.holds reached) with
    used | full | ⟨has, -⟩
  · exact .names used
  · exact .reset full
  · exact .busy has

#print axioms tellsCall_listen_refused

end StackAccept
