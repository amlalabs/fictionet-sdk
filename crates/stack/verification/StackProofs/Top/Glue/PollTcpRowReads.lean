import FictionetLayerTcp.Groups.stream_Tcp_row_unread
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

end StackGlue.Poll
