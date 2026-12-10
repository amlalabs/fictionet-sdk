import FictionetLayerTcpCounted.user_Conn_seat_iss
import CoreProofs.Lemmas.CountedBound

/-! # Work of `user.Conn.seat_iss`

A fixed number of steps. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem user.Conn.seat_iss.work {B E : Type _} (i1 : core.convert.AsRef B (Slice Std.U8))
    (i2 : core.convert.AsMut B (Slice Std.U8)) (i3 : core.convert.AsRef E (Slice assemble.Run))
    (i4 : core.convert.AsMut E (Slice assemble.Run)) (self : conn.Conn B E) (iss : Std.U32) :
    Bounded (user.Conn.seat_iss i1 i2 i3 i4 self iss) (1 + seq.sub0.cost) := by
  unfold user.Conn.seat_iss
  bound_done

end fictionet_layer_tcp.Counted
