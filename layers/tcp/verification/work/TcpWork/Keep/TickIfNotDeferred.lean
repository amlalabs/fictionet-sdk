import FictionetLayerTcpCounted.tick_if_not_deferred
import TcpWork.Keep.Tick

/-! # A row ticked unless deferred

`tick_if_not_deferred` leaves a deferred row as it is and ticks any other
(`output.Conn.tick`): the row it answers shrinks from the row it was given. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {B E : Type _} {i1 : core.convert.AsRef B (Slice Std.U8)}
  {i2 : core.convert.AsMut B (Slice Std.U8)} {i3 : core.convert.AsRef E (Slice assemble.Run)}
  {i4 : core.convert.AsMut E (Slice assemble.Run)}

theorem tick_if_not_deferred.keep {row : conn.Conn B E} {now : Std.U64}
    {p : (Bool × Bool) × conn.Conn B E} {c : Nat}
    (h : (tick_if_not_deferred i1 i2 i3 i4 row now).run = ok (p, c)) : Shrinks row p.2 := by
  unfold tick_if_not_deferred at h
  run_walk h
  keep_close h

end fictionet_layer_tcp.Counted
