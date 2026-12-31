import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Accept.TellsCalls
import StackProofs.Top.Glue.PollTcpStateAtRow
import TcpLayer.Top.Calls.StillOpen

/-! # `connect` on a socket that has a connection

RFC 9293 3.10.1: an OPEN of a connection past LISTEN is answered "connection already exists". -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {s : Settings}

theorem tellsCall_connect_busy {handle : sockets.TcpHandle} {minted : handle.tag ≠ 0#u64} {remote : addresses.Endpoint}
    {from_ : sockets.ListenEndpoint} {next : p.TcpTable} {cx : p.Iface} {place : Usize}
    {state : sockets.tcp.State}
    (row : sockets.tcp.TcpSockets.row_of p.tcp before.sockets.tcp handle = ok (.Ok place))
    (read : sockets.tcp.TcpSockets.state_at p.tcp before.sockets.tcp place = ok state)
    (past : StackEffect.tcpConnectFrom state = false)
    (ran : sockets.calls.TcpCallsMutATcpSockets.connect p.tcp p.link.mem p.ip.mem before.sockets.tcp handle before.ifaceState remote from_ =
      ok (.Err .InvalidState, next, cx)) :
    TellsCall codeOffsets s (PublicCall.connect (p := p) (before := before) handle minted remote from_ _ next cx ran) :=
  tellsCall_tcp (connect_busy_no_call row read (.inl past)
    (StackEffect.tcp_view_connect _ ▸ ran)) @fun _ _ g _ _ _ stands _ silent _ _ _ => by
    obtain ⟨held, seen, owner⟩ := stands.row_at minted row
    obtain rfl := Library.ok_inj (read.symm.trans (tcp_state_at seen))
    have open_ : held.incarnation.state ≠ .Closed := fun is => by rw [is] at past; cases past
    have notListen : held.incarnation.state ≠ .Listen := fun is => by rw [is] at past; cases past
    obtain ⟨has, -, -⟩ := owner.resolve_left fun is => open_ is.2.closed
    refine ⟨g, fun _ none_ => (nomatch none_), rfl, ?_⟩
    rw [Records.and_silent _ silent rfl]
    refine .busy _ has ?_
    simp only [pastListen_log]
    exact connectionNow_of_log ((TcpTop.open_row_live
      (tcpRel_of_reached stands.reached stands.records stands.holds) seen rfl open_).mono
        fun _ _ is => ⟨is.1, is.2.1, (is.2.2 notListen).1⟩)

#print axioms tellsCall_connect_busy

end StackAccept
