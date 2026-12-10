import FictionetLayerTcpCounted.conn_Timers_NONE
import TcpWork.Keep.Tables

/-! # Closing a row

`arrive.Conn.close_row` moves the row to CLOSED and clears its flight;
`alive.Conn.discard_and_close` and `alive.Conn.delete_timed_out` clear its
tables first. None raises what a plan reads. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {B E : Type _} {i1 : core.convert.AsRef B (Slice Std.U8)}
  {i2 : core.convert.AsMut B (Slice Std.U8)} {i3 : core.convert.AsRef E (Slice assemble.Run)}
  {i4 : core.convert.AsMut E (Slice assemble.Run)}

theorem arrive.Conn.close_row.keep {self out : conn.Conn B E} {c : Nat}
    (h : (arrive.Conn.close_row i1 i2 i3 i4 self).run = ok (out, c)) : Shrinks self out := by
  unfold arrive.Conn.close_row at h
  keep_walk
  all_goals subst_vars
  keep_close

theorem alive.Conn.discard_and_close.keep {self out : conn.Conn B E} {c : Nat}
    (h : (alive.Conn.discard_and_close i1 i2 i3 i4 self).run = ok (out, c)) :
    Shrinks self out := by
  unfold alive.Conn.discard_and_close at h
  keep_walk
  keep_close

theorem alive.Conn.delete_timed_out.keep {self out : conn.Conn B E} {report : conn.CloseReport}
    {c : Nat} (h : (alive.Conn.delete_timed_out i1 i2 i3 i4 self report).run = ok (out, c)) :
    Shrinks self out := by
  unfold alive.Conn.delete_timed_out at h
  keep_walk
  keep_close

end fictionet_layer_tcp.Counted
