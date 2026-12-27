import FictionetLayerTcpCounted.PLAN_AGAIN
import TcpLayer.Effect.Tcp.PlanRow
import TcpWork.Explore.ShrinkWalk
import TcpWork.Keeps.SeatSynIss
import TcpWork.Keeps.OutputConnResumeWait
import TcpWork.Keeps.OutputConnRestartAfterIdle
import TcpWork.Keeps.OutputConnHold

/-! # What `plan_row` keeps of the row

`plan_row` (`TcpEffect.plan_row_eq`) seats a first SYN's ISS, resumes a wait for the
window, plans, and around the plan restarts after idle, holds or sets the persist timer: each step shrinks what
a plan reads, so the row it answers does. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {B E : Type} {i1 : core.convert.AsRef B (Slice Std.U8)}
  {i2 : core.convert.AsMut B (Slice Std.U8)} {i3 : core.convert.AsRef E (Slice assemble.Run)}
  {i4 : core.convert.AsMut E (Slice assemble.Run)}

theorem shrinks_plan_row {row : conn.Conn B E} {key : Array Std.U8 32#usize} {micros : Std.U64}
    {built : output.Built} {now : Std.U64} {p : Std.U8 × conn.Conn B E × output.Built}
    (h : _root_.fictionet_layer_tcp.plan_row i1 i2 i3 i4 row key micros built now = ok p) :
    Shrinks row p.2.1 := by
  rw [TcpEffect.plan_row_eq] at h
  shrink_walk h [shrinks_seat_syn_iss, shrinks_resume_wait, shrinks_restart_after_idle,
    shrinks_hold]
  all_goals keep_unfold
  all_goals omega

theorem plan_row.keeps {row : conn.Conn B E} {key : Array Std.U8 32#usize} {micros : Std.U64} {built : output.Built}
    {now : Std.U64} {p : Std.U8 × conn.Conn B E × output.Built} {c : Nat}
    (h : (plan_row i1 i2 i3 i4 row key micros built now).run = ok (p, c)) : Shrinks row p.2.1 :=
  shrinks_plan_row ((plan_row.erase i1 i2 i3 i4 row key micros built now p).mpr ⟨c, h⟩)

end fictionet_layer_tcp.Counted
