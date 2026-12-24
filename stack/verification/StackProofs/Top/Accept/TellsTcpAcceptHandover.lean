import StackProofs.Top.Accept.TellsTcpOpen

/-! # `Tells` for `accept` that handed a stream over

`tellsCall_accept_handover`: the call has a fresh row, or found no place for one.

NOT PROVED: `accept` that handed a stream over and whose fresh row was refused (`listenRefused`, `optionsRefused`). There
the text is false of the code: it answers no row while a place is free (#1459). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {s : Settings}

/-- `accept` that handed a stream over, where the fresh row was not refused. -/
theorem tellsCall_accept_handover {listener : sockets.listener.Listening}
    {minted : ∀ h, listener.row = some h → h.tag ≠ 0#u64} {h : sockets.TcpHandle} {st : sockets.tcp.TcpStatus}
    {fresh : Option sockets.TcpHandle} {next : p.Sockets} (row : listener.row = some h)
    (status : sockets.tcp.TcpSockets.status p.tcp before.sockets.tcp h = ok (.Ok st))
    (state : st.state ≠ .Listen ∧ st.state ≠ .SynReceived)
    (closed : st.state = .Closed →
      sockets.listener.SocketSet.nothing_to_hand_over p.tcp p.udp before.sockets h = ok false)
    (arm : ListenFreshRun p.tcp p.udp before.sockets listener.«local» listener.options (.Ok fresh) next)
    (ran : sockets.listener.SocketSet.accept p.tcp p.udp before.sockets listener =
      ok (.Ok (some h), next, { listener with row := fresh })) :
    TellsCall codeOffsets s (PublicCall.accept (p := p) (before := before) listener minted (.Ok (some h)) next
      { listener with row := fresh } ran) := by
  have calls_ mtu := public_tcp_accept_calls (laws := p.storage.tcpLayer) (mtu := mtu) (timed := true)
    p.storage.tcpLayer.rows ran
  obtain ⟨calls, named, -⟩ := calls_ 0#u32
  refine tellsCall_tcp named @fun _ m _ _ steps step stands _ _ reached _ => ?_
  obtain ⟨_, again, made, -⟩ := calls_ m.base.mtu
  cases Library.ok_inj (named.symm.trans again)
  have named := (tcpAcceptCalls_handover row status state closed).symm.trans named
  obtain ⟨told, next⟩ := stands.next_row arm named made steps step
  refine ⟨told, row, rfl, rfl, next, fun listens nm has => ?_⟩
  obtain ⟨held, at_row⟩ := stands.program.tcpTable.name_row has
  exact stands.handshake_of_handover (minted h row) listens has status state closed reached made rfl rfl
    (at_row ▸ fresh_row_apart stands.program stands.reached.tcpLive arm named held)

#print axioms tellsCall_accept_handover

end StackAccept
