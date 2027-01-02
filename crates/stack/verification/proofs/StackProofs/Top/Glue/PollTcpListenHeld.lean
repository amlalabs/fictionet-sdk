import StackProofs.Top.Glue.PollTcpOpenErrCases
import StackProofs.Top.Glue.PollTcpOpenHeld
import StackProofs.Top.Glue.PollTcpStateAtRow
import TcpLayer.Top.Answers.CloseAt

/-! # `listen` refused by the host

A row in TIME-WAIT is aborted and asked again, so a CLOSED row or one in TIME-WAIT holds its reset after the call, if
the row has memory and a name was left. A row in any other state is as it was. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName)
open TcpLayerTopJoin (LayerEvSettle)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst}
  {ts next : sockets.tcp.TcpSockets TM TE B G C O} {nm : TcpName} {state : fictionet_layer_tcp.conn.State}
  {given : U64}

/-- `abort_before_open` leaves the row of a connection that was not CLOSED, CLOSED. -/
theorem tcp_abort_before_open_left (laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    (stands : TcpTop.RowStands tcp.fictionet_layer_tcpmemoryMemoryInst ts.host given nm state) (open_ : state ≠ .Closed)
    (run : sockets.tcp_calls.TcpSockets.abort_before_open tcp ts nm.row = ok next) :
    TcpTop.RowStands tcp.fictionet_layer_tcpmemoryMemoryInst next.host given nm .Closed := by
  obtain ⟨_, host, abort, rfl⟩ := StackEffect.tcpSockets_abort_before_open_ran run
  obtain ⟨_, _⟩ := nm
  obtain ⟨_, row, slot, rfl, _, rfl⟩ := id stands
  have there := stands.of_abort laws (TcpLayerAnswers.abort_at_open laws.rows slot.choose_spec.2.2 open_ abort)
  split <;> exact there

theorem tcp_listen_refused {config : TcpProtoSpec.HostCalls.TcpHostConfig} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {mtu : U32} {log : List TcpLayerTopJoin.TcpSettleEv}
    {events : List LayerEvSettle} {handle : sockets.TcpHandle} {endpoint : sockets.ListenEndpoint}
    (rel : TcpTop.TcpRel tcp.fictionet_layer_tcpmemoryMemoryInst laws config key cookieKey mtu
      (tcpAtMtu ts.host mtu) log events)
    (at_ : sockets.tcp.TcpSockets.row_of tcp ts handle = ok (.Ok nm.row))
    (stands : TcpTop.RowStands tcp.fictionet_layer_tcpmemoryMemoryInst ts.host given nm state)
    (run : sockets.tcp_calls.TcpSockets.listen tcp ts handle endpoint = ok (.Err .InvalidState, next)) :
    (TcpTop.Bare tcp.fictionet_layer_tcpmemoryMemoryInst next.host nm ∨ given = core.num.U64.MAX ∨ TcpTop.ResetHeld laws next.host nm) ∨
      state ≠ .Closed ∧ TcpTop.RowStands tcp.fictionet_layer_tcpmemoryMemoryInst next.host given nm state := by
  cases listen_err_cases run with
  | @refused place _ _ one _ row _ _ first second =>
  cases Library.ok_inj (at_.symm.trans row)
  have still := tcp_open_passive_left rel stands first
  obtain ⟨seen, read, rest⟩ := StackEffect.tcpSockets_listen_after_time_wait_ran second
  obtain ⟨-, _, slot, -, -, is⟩ := id still
  have waits := tcp_row_state_time_wait slot.choose_spec.2.2 read
  rcases rest with ⟨-, -, rfl⟩ | ⟨rfl, mid, opened, aborted, again, said⟩
  · by_cases closed : state = .Closed
    · subst closed
      exact .inl (tcp_open_passive_held rel stands first)
    · exact .inr ⟨closed, still⟩
  · have open_ : state ≠ .Closed := by rw [← is, waits.mp rfl]; nofun
    obtain ⟨_, -, ran⟩ := tcp_open_passive_calls (mtu := mtu) (opens := fun _ => True) trivial first
    obtain ⟨_, -, ran'⟩ := tcp_abort_before_open_calls (mtu := mtu) (opens := fun _ => True) laws.rows
      aborted
    obtain ⟨_, rel'⟩ := (ran.trans ran').1.related rel
    cases opened with
    | Ok _ => cases said
    | Err _ => exact .inl (tcp_open_passive_held rel' (tcp_abort_before_open_left laws still open_ aborted) again)

#print axioms tcp_abort_before_open_left
#print axioms tcp_listen_refused

end StackGlue.Poll
