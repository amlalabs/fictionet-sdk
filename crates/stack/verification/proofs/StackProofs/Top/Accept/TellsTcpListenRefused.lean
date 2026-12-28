import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Accept.TcpRecordAfter
import StackProofs.Top.Accept.TcpRefusedOpen
import StackProofs.Top.Glue.PollTcpTableRanAccept

/-! # `Tells` for `listen` and `accept` whose passive OPEN the host refused

Both say `InvalidState`, and `StandsWith.listen_refused` has the reason. `accept` is here with a CLOSED row that it listens
on again. -/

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
  refine tellsCall_tcp named @fun _ m g _ _ _ stands _ _ reached _ => ?_
  obtain ⟨_, again, made⟩ := calls_ m.base.mtu
  cases Library.ok_inj (named.symm.trans again)
  obtain ⟨_, _, -, -, unopened⟩ := public_tcp_listen_err_calls p.storage.tcpEntries ran named
  refine ⟨g, stands.around_of_refused minted made unopened, ?_, rfl⟩
  rcases stands.listen_refused minted ran (rel_ran stands.records stands.holds reached) with
    used | full | ⟨has, -⟩
  · exact .names used
  · exact .reset full
  · exact .busy has

/-- `accept` whose CLOSED row had nothing to hand over, and `listen` on it was refused. -/
theorem tellsCall_accept_relisten_refused {listener : sockets.listener.Listening}
    (minted : ∀ h, listener.row = some h → h.tag ≠ 0#u64) {st : sockets.tcp.TcpStatus} {ts : p.TcpTable}
    (row : listener.row = some handle)
    (status : sockets.tcp.TcpSockets.status p.tcp before.sockets.tcp handle = ok (.Ok st)) (closed : st.state = .Closed)
    (nothing : sockets.listener.SocketSet.nothing_to_hand_over p.tcp p.udp before.sockets handle = ok true)
    (listen : sockets.tcp_calls.TcpSockets.listen p.tcp before.sockets.tcp handle listener.«local» =
      ok (.Err .InvalidState, ts)) (usable : ListenerUsable listener)
    (ran : sockets.listener.SocketSet.accept p.tcp p.udp before.sockets listener =
      ok (.Err .InvalidState, { before.sockets with tcp := ts }, listener)) :
    TellsCall codeOffsets s (PublicCall.accept (p := p) (before := before) listener minted (.Err .InvalidState) _ _ ran) := by
  have calls_ mtu := public_tcp_accept_calls (laws := p.storage.tcpLayer) (mtu := mtu)
    p.storage.tcpLayer.rows ran
  obtain ⟨calls, named, -⟩ := calls_ 0#u32
  refine tellsCall_tcp named @fun _ m g _ _ _ stands _ _ reached _ => ?_
  obtain ⟨_, again, made, -⟩ := calls_ m.base.mtu
  cases Library.ok_inj (named.symm.trans again)
  obtain ⟨_, _, -, -, unopened⟩ := public_tcp_listen_err_calls p.storage.tcpEntries listen
    ((tcpAcceptCalls_relisten row status closed nothing usable).symm.trans named)
  refine ⟨g, ?_, rfl, rfl, ?_⟩
  · rw [row]
    exact stands.around_of_refused (minted handle row) made unopened
  rcases stands.listen_refused (minted handle row) listen (rel_ran stands.records stands.holds reached) with
    used | full | ⟨⟨_, has, -⟩, open_⟩
  · exact .names used
  · exact .reset handle row full
  · obtain ⟨held, read, -, is, -⟩ := stands.status_row (minted handle row) has status
    rw [closed] at is
    exact absurd (by revert is; cases held.incarnation.state <;> first | exact fun _ => rfl | exact nofun) (open_ _ held has read)

#print axioms tellsCall_listen_refused
#print axioms tellsCall_accept_relisten_refused

end StackAccept
