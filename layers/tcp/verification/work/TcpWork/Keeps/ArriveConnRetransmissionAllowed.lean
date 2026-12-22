import FictionetLayerTcpCounted.arrive_Conn_check_retrans_r1_r2
import TcpLayer.Effect.Arrive.RetransmissionAllowed
import TcpWork.Explore.Shrinks
import TcpWork.Keeps.ArriveConnCheckRetransR1R2
import FictionetLayerTcpCounted.arrive_Conn_retransmission_allowed

/-! # What `arrive.Conn.retransmission_allowed` keeps of the row

It runs the R1/R2 check, or none (`TcpEffect.retransmission_allowed_effect`). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {B E : Type} {i1 : core.convert.AsRef B (Slice Std.U8)}
  {i2 : core.convert.AsMut B (Slice Std.U8)} {i3 : core.convert.AsRef E (Slice assemble.Run)}
  {i4 : core.convert.AsMut E (Slice assemble.Run)}

theorem shrinks_retransmission_allowed {self : conn.Conn B E} {flags : Std.U8} {now : Std.U64}
    {p : Bool × conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.arrive.Conn.retransmission_allowed i1 i2 i3 i4 self flags now =
      ok p) : Shrinks self p.2 := by
  cases (TcpEffect.retransmission_allowed_effect i1 i2 i3 i4 self flags now p).mp h with
  | exempt => exact Shrinks.refl _
  | checked _ _ check => exact shrinks_check_retrans_r1_r2 check

theorem arrive.Conn.retransmission_allowed.keeps {self : conn.Conn B E} {flags : Std.U8}
    {now : Std.U64} {p : Bool × conn.Conn B E} {c : Nat}
    (h : (arrive.Conn.retransmission_allowed i1 i2 i3 i4 self flags now).run = ok (p, c)) :
    Shrinks self p.2 :=
  shrinks_retransmission_allowed
    ((arrive.Conn.retransmission_allowed.erase i1 i2 i3 i4 self flags now p).mpr ⟨c, h⟩)

end fictionet_layer_tcp.Counted
