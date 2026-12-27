import FictionetLayerTcpCounted.output_Conn_resume_wait
import TcpLayer.Effect.Output.ResumeWait
import TcpWork.Explore.Shrinks

/-! # What `output.Conn.resume_wait` keeps of the row

It brings the persist timer forward and writes nothing a plan reads
(`TcpEffect.resume_wait_effect`). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {B E : Type} {i1 : core.convert.AsRef B (Slice Std.U8)}
  {i2 : core.convert.AsMut B (Slice Std.U8)} {i3 : core.convert.AsRef E (Slice assemble.Run)}
  {i4 : core.convert.AsMut E (Slice assemble.Run)}

theorem shrinks_resume_wait {self out : conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.output.Conn.resume_wait i1 i2 i3 i4 self = ok out) :
    Shrinks self out := by
  rcases ((TcpEffect.resume_wait_effect i1 i2 i3 i4 self out).mp h).sooner with rfl | ⟨_, -, -, rfl⟩
  · exact .refl _
  · exact .of_eq rfl rfl rfl rfl rfl rfl

theorem output.Conn.resume_wait.keeps {self out : conn.Conn B E} {c : Nat}
    (h : (output.Conn.resume_wait i1 i2 i3 i4 self).run = ok (out, c)) : Shrinks self out :=
  shrinks_resume_wait ((output.Conn.resume_wait.erase i1 i2 i3 i4 self out).mpr ⟨c, h⟩)

end fictionet_layer_tcp.Counted
