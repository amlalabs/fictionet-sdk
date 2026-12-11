import FictionetLayerTcpCounted.output_Conn_restart_after_idle
import TcpLayer.Effect.Output.RestartAfterIdle
import TcpWork.Explore.Shrinks

/-! # What `output.Conn.restart_after_idle` keeps of the row

A restart after idle sets the congestion state and nothing a plan reads
(`TcpEffect.restart_after_idle_shape`). -/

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

theorem output.Conn.restart_after_idle.keeps {self : conn.Conn B E} {now : Std.U64}
    {p : Bool × conn.Conn B E} {c : Nat}
    (h : (output.Conn.restart_after_idle i1 i2 i3 i4 self now).run = ok (p, c)) :
    Shrinks self p.2 :=
  shrinks_restart_after_idle
    ((output.Conn.restart_after_idle.erase i1 i2 i3 i4 self now p).mpr ⟨c, h⟩)

end fictionet_layer_tcp.Counted
