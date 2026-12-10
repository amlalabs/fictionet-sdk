import FictionetLayerTcpCounted.arrive_Conn_listen_again
import TcpWork.Keep.Tables

/-! # Back to LISTEN

`arrive.Conn.listen_again` and `arrive.Conn.passive_back_to_listen` return
the row to LISTEN, clearing its tables. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {B E : Type} {i1 : core.convert.AsRef B (Slice Std.U8)}
  {i2 : core.convert.AsMut B (Slice Std.U8)} {i3 : core.convert.AsRef E (Slice assemble.Run)}
  {i4 : core.convert.AsMut E (Slice assemble.Run)}

theorem arrive.Conn.listen_again.keep {self : conn.Conn B E}  {out : conn.Conn B E} {c : Nat}
    (h : (arrive.Conn.listen_again i1 i2 i3 i4 self ).run = ok (out, c)) : Shrinks self out := by
  unfold arrive.Conn.listen_again at h
  keep_chain h
  keep_close h

theorem arrive.Conn.passive_back_to_listen.keep {self : conn.Conn B E}  {out : conn.Conn B E} {c : Nat}
    (h : (arrive.Conn.passive_back_to_listen i1 i2 i3 i4 self ).run = ok (out, c)) : Shrinks self out := by
  unfold arrive.Conn.passive_back_to_listen at h
  keep_chain h
  keep_close h

end fictionet_layer_tcp.Counted
