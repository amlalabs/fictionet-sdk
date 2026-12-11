import FictionetLayerTcpCounted.output_Conn_restart_after_idle
import FictionetLayerTcpCounted.arrive_Conn_check_retrans_r1_r2
import FictionetLayerTcpCounted.output_Conn_ts_byte_room
import TcpLayer.Effect.Output.RestartAfterIdle
import TcpLayer.Effect.Output.ArmPersist
import TcpLayer.Effect.Output.Hold
import TcpLayer.Effect.Arrive.CheckRetransR1R2
import TcpLayer.Effect.Arrive.RetransmissionAllowed
import TcpWork.Keep.Shrinks

/-! # The steps around a plan

The steps `plan_row` takes around a plan set the congestion state, the
persist timer or the resend mark, and nothing a plan reads: a restart after
idle (`TcpEffect.restart_after_idle_shape`), the R1/R2 check of a
retransmission (`TcpEffect.check_retrans_r1_r2_effect`,
`TcpEffect.retransmission_allowed_effect`), the persist timer
(`TcpEffect.arm_persist_effect`) and a hold (`TcpEffect.hold_effect`). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {B E : Type} {i1 : core.convert.AsRef B (Slice Std.U8)}
  {i2 : core.convert.AsMut B (Slice Std.U8)} {i3 : core.convert.AsRef E (Slice assemble.Run)}
  {i4 : core.convert.AsMut E (Slice assemble.Run)}

theorem shrinks_restart_after_idle {self : conn.Conn B E} {now : Std.U64}
    {p : Bool × conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.output.Conn.restart_after_idle i1 i2 i3 i4 self now = ok p) :
    Shrinks self p.2 := by
  obtain ⟨b, out⟩ := p
  obtain ⟨_, _, -, rfl⟩ := TcpEffect.restart_after_idle_shape i1 i2 i3 i4 h
  exact Shrinks.of_eq rfl rfl rfl rfl rfl rfl

theorem shrinks_check_retrans_r1_r2 {self : conn.Conn B E} {now : Std.U64}
    {p : Bool × conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.arrive.Conn.check_retrans_r1_r2 i1 i2 i3 i4 self now = ok p) :
    Shrinks self p.2 := by
  cases (TcpEffect.check_retrans_r1_r2_effect i1 i2 i3 i4 self now p).mp h <;>
    exact Shrinks.of_eq rfl rfl rfl rfl rfl rfl

theorem shrinks_retransmission_allowed {self : conn.Conn B E} {flags : Std.U8} {now : Std.U64}
    {p : Bool × conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.arrive.Conn.retransmission_allowed i1 i2 i3 i4 self flags now =
      ok p) : Shrinks self p.2 := by
  cases (TcpEffect.retransmission_allowed_effect i1 i2 i3 i4 self flags now p).mp h with
  | exempt => exact Shrinks.refl _
  | checked _ _ check => exact shrinks_check_retrans_r1_r2 check

theorem shrinks_arm_persist {self out : conn.Conn B E} {now : Std.U64}
    (h : _root_.fictionet_layer_tcp.output.Conn.arm_persist i1 i2 i3 i4 self now = ok out) :
    Shrinks self out := by
  cases (TcpEffect.arm_persist_effect i1 i2 i3 i4 self now out).mp h <;>
    exact Shrinks.of_eq rfl rfl rfl rfl rfl rfl

theorem shrinks_hold {self out : conn.Conn B E} {now : Std.U64}
    (h : _root_.fictionet_layer_tcp.output.Conn.hold i1 i2 i3 i4 self now = ok out) :
    Shrinks self out := by
  cases (TcpEffect.hold_effect i1 i2 i3 i4 self now out).mp h with
  | mk arm _ _ => exact (shrinks_arm_persist arm).trans (Shrinks.of_eq rfl rfl rfl rfl rfl rfl)

theorem output.Conn.restart_after_idle.keep {self : conn.Conn B E} {now : Std.U64}
    {p : Bool × conn.Conn B E} {c : Nat}
    (h : (output.Conn.restart_after_idle i1 i2 i3 i4 self now).run = ok (p, c)) :
    Shrinks self p.2 :=
  shrinks_restart_after_idle
    ((output.Conn.restart_after_idle.erase i1 i2 i3 i4 self now p).mpr ⟨c, h⟩)

theorem arrive.Conn.check_retrans_r1_r2.keep {self : conn.Conn B E} {now : Std.U64}
    {p : Bool × conn.Conn B E} {c : Nat}
    (h : (arrive.Conn.check_retrans_r1_r2 i1 i2 i3 i4 self now).run = ok (p, c)) :
    Shrinks self p.2 :=
  shrinks_check_retrans_r1_r2
    ((arrive.Conn.check_retrans_r1_r2.erase i1 i2 i3 i4 self now p).mpr ⟨c, h⟩)

theorem arrive.Conn.retransmission_allowed.keep {self : conn.Conn B E} {flags : Std.U8}
    {now : Std.U64} {p : Bool × conn.Conn B E} {c : Nat}
    (h : (arrive.Conn.retransmission_allowed i1 i2 i3 i4 self flags now).run = ok (p, c)) :
    Shrinks self p.2 :=
  shrinks_retransmission_allowed
    ((arrive.Conn.retransmission_allowed.erase i1 i2 i3 i4 self flags now p).mpr ⟨c, h⟩)

theorem output.Conn.arm_persist.keep {self : conn.Conn B E} {now : Std.U64}
    {out : conn.Conn B E} {c : Nat}
    (h : (output.Conn.arm_persist i1 i2 i3 i4 self now).run = ok (out, c)) : Shrinks self out :=
  shrinks_arm_persist ((output.Conn.arm_persist.erase i1 i2 i3 i4 self now out).mpr ⟨c, h⟩)

theorem output.Conn.hold.keep {self : conn.Conn B E} {now : Std.U64} {out : conn.Conn B E}
    {c : Nat} (h : (output.Conn.hold i1 i2 i3 i4 self now).run = ok (out, c)) :
    Shrinks self out :=
  shrinks_hold ((output.Conn.hold.erase i1 i2 i3 i4 self now out).mpr ⟨c, h⟩)

end fictionet_layer_tcp.Counted
