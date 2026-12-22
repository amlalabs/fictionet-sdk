import FictionetLayerTcpCounted.arrive_Conn_check_retrans_r1_r2
import TcpLayer.Effect.Arrive.CheckRetransR1R2
import TcpWork.Explore.Shrinks
import FictionetLayerTcpCounted.arrive_Conn_retransmission_allowed

/-! # What `arrive.Conn.check_retrans_r1_r2` keeps of the row

The R1/R2 check of a retransmission sets the resend mark and nothing a plan
reads (`TcpEffect.check_retrans_r1_r2_effect`). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {B E : Type} {i1 : core.convert.AsRef B (Slice Std.U8)}
  {i2 : core.convert.AsMut B (Slice Std.U8)} {i3 : core.convert.AsRef E (Slice assemble.Run)}
  {i4 : core.convert.AsMut E (Slice assemble.Run)}

theorem shrinks_check_retrans_r1_r2 {self : conn.Conn B E} {now : Std.U64}
    {p : Bool × conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.arrive.Conn.check_retrans_r1_r2 i1 i2 i3 i4 self now = ok p) :
    Shrinks self p.2 := by
  cases (TcpEffect.check_retrans_r1_r2_effect i1 i2 i3 i4 self now p).mp h <;>
    exact Shrinks.of_eq rfl rfl rfl rfl rfl rfl

theorem arrive.Conn.check_retrans_r1_r2.keeps {self : conn.Conn B E} {now : Std.U64}
    {p : Bool × conn.Conn B E} {c : Nat}
    (h : (arrive.Conn.check_retrans_r1_r2 i1 i2 i3 i4 self now).run = ok (p, c)) :
    Shrinks self p.2 :=
  shrinks_check_retrans_r1_r2
    ((arrive.Conn.check_retrans_r1_r2.erase i1 i2 i3 i4 self now p).mpr ⟨c, h⟩)

end fictionet_layer_tcp.Counted
