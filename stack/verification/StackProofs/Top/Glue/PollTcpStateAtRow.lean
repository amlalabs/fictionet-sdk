import FictionetStack.Groups.sockets_tcp_TcpSockets_state_at
import StackProofs.Top.Glue.PollPublicSocketObservationsTcpLiveState
import TcpLayer.Effect.Tcp.TcpStateOf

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
  unfold sockets.tcp.TcpSockets.state_at stream.Tcp.row_state
  simp only [read, Std.bind_ok, TcpEffect.tcp_state_of_eq]
  cases row.incarnation.state <;> simp only [Std.bind_ok, sockets.tcp.state_of, tcpSocketState]

theorem tcp_row_state_time_wait
    (read : layer.Rows.row tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      ts.host.rows at_ = ok (some row)) {state : Option fictionet_interface_streams.tcp.TcpState}
    (run : stream.Tcp.row_state tcp.fictionet_layer_tcpmemoryMemoryInst ts.host at_ = ok state) :
    state = some .TimeWait ↔ row.incarnation.state = .TimeWait := by
  unfold stream.Tcp.row_state at run
  simp only [read, Std.bind_ok, TcpEffect.tcp_state_of_eq] at run
  cases is : row.incarnation.state <;> rw [is] at run <;> cases Library.ok_inj run <;> simp

#print axioms tcp_state_at
#print axioms tcp_row_state_time_wait

end StackGlue.Poll
