import StackProofs.Top.Glue.PollTcpOpenHeld
import StackProofs.Top.Glue.PollTcpOpenRefusedCalls
import StackProofs.Top.Glue.PollTcpStateAtRow
import TcpLayer.Top.Calls.LeftEntry

/-! # When a refused open lets a connection go

A refused `listen` or `connect` ends the connection the handle had only by an ABORT, and makes that one only where the
row was in TIME-WAIT, or for `connect` in LISTEN. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpHostCall TcpName)
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer opensCall)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O} {ts : sockets.tcp.TcpSockets TM TE B G C O}
  {nm : TcpName}

/-- A call that ends a connection, among the calls of an open that opened nothing, is an ABORT of its row. -/
theorem aborts_of_left {calls : List (TcpSettleCall × TcpSettleAnswer)} {found aborts : Usize → Prop}
    (unopened : ∀ c ∈ calls, ∃ slot, found slot ∧ TcpUnopened (opensCall · = true) slot (aborts slot) c)
    {call : TcpHostCall} {data : Slice U8} {out : List U8} (taken : (.inl (call, data), .inl (.Taken, out)) ∈ calls)
    (leaves : TcpTop.LeavesCall nm call) : aborts nm.row := by
  obtain ⟨_, -, here⟩ := unopened _ taken
  cases here with
  | abort may => cases leaves; exact may

theorem ListenAborts.time_wait {laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst}
    {config : TcpProtoSpec.HostCalls.TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
    {mtu : U32} {log : List TcpLayerTopJoin.TcpSettleEv} {events : List TcpLayerTopJoin.LayerEvSettle} {given : U64}
    {state : fictionet_layer_tcp.conn.State} (aborts : ListenAborts tcp ts nm.row)
    (rel : TcpTop.TcpRel tcp.fictionet_layer_tcpmemoryMemoryInst laws config key cookieKey mtu
      (tcpAtMtu ts.host mtu) log events)
    (stands : TcpTop.RowStands tcp.fictionet_layer_tcpmemoryMemoryInst ts.host given nm state) : state = .TimeWait := by
  obtain ⟨_, _, _, _, first, waits⟩ := aborts
  obtain ⟨-, _, slot, -, -, rfl⟩ := tcp_open_passive_left rel stands first
  exact (tcp_row_state_time_wait slot.choose_spec.2.2 waits).mp rfl

theorem ConnectAborts.state {at_ : Usize} {row : fictionet_layer_tcp.conn.Conn B G} (aborts : ConnectAborts tcp ts at_)
    (read : layer.Rows.row tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      ts.host.rows at_ = ok (some row)) : row.incarnation.state = .TimeWait ∨ row.incarnation.state = .Listen := by
  obtain ⟨_, state, aborts⟩ := aborts
  cases Library.ok_inj ((tcp_state_at read).symm.trans state)
  revert aborts
  cases row.incarnation.state <;> simp [tcpSocketState, StackEffect.tcpConnectAborts]

#print axioms ListenAborts.time_wait
#print axioms ConnectAborts.state

end StackGlue.Poll
