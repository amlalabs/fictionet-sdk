import FictionetLayerTcpCounted.output_Conn_restart_after_idle
import FictionetLayerTcpCounted.arrive_Conn_check_retrans_r1_r2
import FictionetLayerTcpCounted.output_Conn_ts_byte_room
import TcpWork.Keep.Shrinks

/-! # The steps of a row's plan

`output.Conn.restart_after_idle` lowers the window,
`arrive.Conn.check_retrans_r1_r2` and `arrive.Conn.retransmission_allowed`
may stop a resend, `output.Conn.arm_persist` and `output.Conn.hold` set the
persist timer: none touches what a plan reads. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {B E : Type} {i1 : core.convert.AsRef B (Slice Std.U8)}
  {i2 : core.convert.AsMut B (Slice Std.U8)} {i3 : core.convert.AsRef E (Slice assemble.Run)}
  {i4 : core.convert.AsMut E (Slice assemble.Run)}

theorem output.Conn.restart_after_idle.keep {self : conn.Conn B E} {now : Std.U64} {p : Bool × conn.Conn B E} {c : Nat}
    (h : (output.Conn.restart_after_idle i1 i2 i3 i4 self now).run = ok (p, c)) : Shrinks self p.2 := by
  unfold output.Conn.restart_after_idle at h
  keep_chain h
  keep_close h

theorem arrive.Conn.check_retrans_r1_r2.keep {self : conn.Conn B E} {now : Std.U64} {p : Bool × conn.Conn B E} {c : Nat}
    (h : (arrive.Conn.check_retrans_r1_r2 i1 i2 i3 i4 self now).run = ok (p, c)) : Shrinks self p.2 := by
  unfold arrive.Conn.check_retrans_r1_r2 at h
  keep_chain h
  keep_close h

theorem arrive.Conn.retransmission_allowed.keep {self : conn.Conn B E} {flags : Std.U8} {now : Std.U64} {p : Bool × conn.Conn B E} {c : Nat}
    (h : (arrive.Conn.retransmission_allowed i1 i2 i3 i4 self flags now).run = ok (p, c)) : Shrinks self p.2 := by
  unfold arrive.Conn.retransmission_allowed at h
  keep_chain h
  keep_close h

theorem output.Conn.arm_persist.keep {self : conn.Conn B E} {now : Std.U64} {out : conn.Conn B E} {c : Nat}
    (h : (output.Conn.arm_persist i1 i2 i3 i4 self now).run = ok (out, c)) : Shrinks self out := by
  unfold output.Conn.arm_persist at h
  keep_chain h
  keep_close h

theorem output.Conn.hold.keep {self : conn.Conn B E} {now : Std.U64} {out : conn.Conn B E} {c : Nat}
    (h : (output.Conn.hold i1 i2 i3 i4 self now).run = ok (out, c)) : Shrinks self out := by
  unfold output.Conn.hold at h
  keep_chain h
  keep_close h

end fictionet_layer_tcp.Counted
