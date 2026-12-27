import FictionetLayerTcpCounted.output_SWS_OVERRIDE_MS
import TcpLayer.Effect.Output.ArmPersist
import TcpWork.Explore.Shrinks
import FictionetLayerTcpCounted.output_Conn_arm_persist

/-! # What `output.Conn.arm_persist` keeps of the row

It sets the persist timer and nothing a plan reads
(`TcpEffect.arm_persist_effect`). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {B E : Type} {i1 : core.convert.AsRef B (Slice Std.U8)}
  {i2 : core.convert.AsMut B (Slice Std.U8)} {i3 : core.convert.AsRef E (Slice assemble.Run)}
  {i4 : core.convert.AsMut E (Slice assemble.Run)}

theorem shrinks_arm_persist {self out : conn.Conn B E} {now : Std.U64}
    (h : _root_.fictionet_layer_tcp.output.Conn.arm_persist i1 i2 i3 i4 self now = ok out) :
    Shrinks self out := by
  cases (TcpEffect.arm_persist_effect i1 i2 i3 i4 self now out).mp h <;>
    exact Shrinks.of_eq rfl rfl rfl rfl rfl rfl

theorem output.Conn.arm_persist.keeps {self : conn.Conn B E} {now : Std.U64}
    {out : conn.Conn B E} {c : Nat}
    (h : (output.Conn.arm_persist i1 i2 i3 i4 self now).run = ok (out, c)) : Shrinks self out :=
  shrinks_arm_persist ((output.Conn.arm_persist.erase i1 i2 i3 i4 self now out).mpr ⟨c, h⟩)

end fictionet_layer_tcp.Counted
