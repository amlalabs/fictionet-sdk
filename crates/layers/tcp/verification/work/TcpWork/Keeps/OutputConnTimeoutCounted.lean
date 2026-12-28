import FictionetLayerTcpCounted.output_Conn_timeout_counted
import TcpWork.Explore.KeepWalk
import TcpWork.Explore.Shrinks
import TcpWork.Keeps.AliveConnDeleteTimedOut
import TcpWork.Keeps.ArriveConnPassiveBackToListen

/-! # What `output.Conn.timeout_counted` keeps of the row

A timeout is counted, and past R2 the row gives up (back to LISTEN, or closed). It grows no table and raises no
open span. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem output.Conn.timeout_counted.keeps {B : Type _} {E : Type _} (i1 : core.convert.AsRef B (Slice Std.U8))
    (i2 : core.convert.AsMut B (Slice Std.U8)) (i3 : core.convert.AsRef E (Slice assemble.Run))
    (i4 : core.convert.AsMut E (Slice assemble.Run)) (self : conn.Conn B E) (now : Std.U64) (syn : Bool)
    (out : Bool × conn.Conn B E) (c : Nat)
    (h : (output.Conn.timeout_counted i1 i2 i3 i4 self now syn).run = ok (out, c)) : Shrinks self out.2 := by
  unfold output.Conn.timeout_counted at h
  keep_walk h

end fictionet_layer_tcp.Counted
