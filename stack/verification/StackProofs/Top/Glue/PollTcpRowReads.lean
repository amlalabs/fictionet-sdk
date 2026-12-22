import FictionetLayerTcp.Groups.stream_Tcp_row_unread
import FictionetLayerTcp.Groups.stream_read_empty_at
import TcpLayer.Effect.User.Receive
import TcpLayer.Effect.Tcp.TcpErrorOf
import Library
import FictionetLayerTcp.Groups.stream_Tcp_row_ready

/-! # What the reads of one TCP row answer -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_tcp

set_option autoImplicit false

namespace StackGlue.Poll

variable {M B G C O : Type} {mem : memory.Memory M B G C O} {host : Tcp M B G C O} {at_ : Usize} {row : conn.Conn B G}

/-- The octets the row holds unread, in any state. -/
theorem tcp_row_unread_eq
    (place : layer.Rows.row mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst host.rows at_ = ok (some row)) :
    stream.Tcp.row_unread mem host at_ = ok row.recv_buffer.len := by
  unfold stream.Tcp.row_unread
  rw [place, Std.bind_ok]

theorem tcp_row_ready_eq
    (place : layer.Rows.row mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst host.rows at_ = ok (some row)) :
    stream.Tcp.row_ready mem host at_ = ok (decide (row.recv_buffer.len > 0#usize)) := by
  unfold stream.Tcp.row_ready
  rw [tcp_row_unread_eq place, Std.bind_ok]

/-- A read of a row whose handshake is not done is refused: there is no connection yet. -/
theorem tcp_read_empty_before_open {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef G (Slice assemble.Run)} {eM : core.convert.AsMut G (Slice assemble.Run)}
    (before : row.incarnation.state = .Listen ∨ row.incarnation.state = .SynSent ∨ row.incarnation.state = .SynReceived)
    (noFin : row.incarnation.recv.fin = false) :
    stream.read_empty_at bR bM eR eM row = ok (some .ConnectionDoesNotExist) := by
  unfold stream.read_empty_at
  rw [TcpEffect.receive_end_eq, Std.bind_ok]
  unfold TcpEffect.receiveEnd
  rcases before with state | state | state <;> simp [state, noFin]

end StackGlue.Poll
