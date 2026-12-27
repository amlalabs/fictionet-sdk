import FictionetLayerTcpCounted.output_Conn_ts_byte_room
import TcpLayer.Effect.Output.Hold
import TcpWork.Explore.Shrinks
import TcpWork.Keeps.OutputConnArmPersist
import FictionetLayerTcpCounted.output_Conn_hold

/-! # What `output.Conn.hold` keeps of the row

A hold sets the persist timer and nothing a plan reads
(`TcpEffect.hold_effect`). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {B E : Type} {i1 : core.convert.AsRef B (Slice Std.U8)}
  {i2 : core.convert.AsMut B (Slice Std.U8)} {i3 : core.convert.AsRef E (Slice assemble.Run)}
  {i4 : core.convert.AsMut E (Slice assemble.Run)}

theorem shrinks_hold {self out : conn.Conn B E} {now : Std.U64}
    (h : _root_.fictionet_layer_tcp.output.Conn.hold i1 i2 i3 i4 self now = ok out) :
    Shrinks self out := by
  cases (TcpEffect.hold_effect i1 i2 i3 i4 self now out).mp h with
  | mk arm _ _ => exact Shrinks.trans (shrinks_arm_persist arm) shrinks_frame

theorem output.Conn.hold.keeps {self : conn.Conn B E} {now : Std.U64} {out : conn.Conn B E}
    {c : Nat} (h : (output.Conn.hold i1 i2 i3 i4 self now).run = ok (out, c)) :
    Shrinks self out :=
  shrinks_hold ((output.Conn.hold.erase i1 i2 i3 i4 self now out).mpr ⟨c, h⟩)

end fictionet_layer_tcp.Counted
