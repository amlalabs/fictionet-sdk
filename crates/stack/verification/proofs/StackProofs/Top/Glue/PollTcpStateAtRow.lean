import FictionetStack.Groups.sockets_tcp_TcpSockets_state_at
import StackProofs.Top.Glue.PollPublicSocketObservationsTcpLiveState
import TcpLayer.Top.Calls.RowReads

/-! # The state a socket shows is that of its row, and so is the one the host tells -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O} {ts : sockets.tcp.TcpSockets TM TE B G C O}
  {at_ : Usize} {row : conn.Conn B G}

theorem tcp_state_at
    (read : layer.Rows.row tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      ts.host.rows at_ = ok (some row)) :
    sockets.tcp.TcpSockets.state_at tcp ts at_ = ok (tcpSocketState row.incarnation.state) := by
  rw [sockets.tcp.TcpSockets.state_at, TcpTop.row_state_some read, Std.bind_ok]
  cases row.incarnation.state <;> rfl

/-- It is shown for every place. -/
theorem tcp_state_at_returns (rows : Machines.Storage.RowsLawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (ts : sockets.tcp.TcpSockets TM TE B G C O) (at_ : Usize) :
    ∃ state, sockets.tcp.TcpSockets.state_at tcp ts at_ = ok state := by
  obtain ⟨_ | row, _, read, -⟩ := rows.1 ts.host.rows at_
  · rw [sockets.tcp.TcpSockets.state_at, (TcpTop.row_reads_none read).1, Std.bind_ok]
    exact ⟨_, rfl⟩
  · exact ⟨_, tcp_state_at read⟩

theorem tcp_row_state_time_wait
    (read : layer.Rows.row tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      ts.host.rows at_ = ok (some row)) {state : Option fictionet_interface_streams.tcp.TcpState}
    (run : stream.Tcp.row_state tcp.fictionet_layer_tcpmemoryMemoryInst ts.host at_ = ok state) :
    state = some .TimeWait ↔ row.incarnation.state = .TimeWait := by
  cases Library.ok_inj ((TcpTop.row_state_some read).symm.trans run)
  cases row.incarnation.state <;> simp [TcpTop.stateTold]

#print axioms tcp_state_at
#print axioms tcp_row_state_time_wait

end StackGlue.Poll
