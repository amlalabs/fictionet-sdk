import FictionetLayerTcpCounted.PLAN_AGAIN
import TcpWork.Keep.SeatSynIss
import TcpWork.Keep.Plan

/-! # Planning a row keeps what a plan reads

`plan_row` seats a first SYN's ISS, plans, may restart the window after
idle, may stop a resend, sets timers and builds the segment: the row it
answers shrinks from the row it was given. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {B E : Type} {i1 : core.convert.AsRef B (Slice Std.U8)}
  {i2 : core.convert.AsMut B (Slice Std.U8)} {i3 : core.convert.AsRef E (Slice assemble.Run)}
  {i4 : core.convert.AsMut E (Slice assemble.Run)}

theorem plan_row.keep {row : conn.Conn B E} {key : Array Std.U8 32#usize} {built : output.Built}
    {now : Std.U64} {p : Std.U8 × conn.Conn B E × output.Built} {c : Nat}
    (h : (plan_row i1 i2 i3 i4 row key built now).run = ok (p, c)) : Shrinks row p.2.1 := by
  unfold plan_row at h
  keep_chain h
  keep_close h

end fictionet_layer_tcp.Counted
