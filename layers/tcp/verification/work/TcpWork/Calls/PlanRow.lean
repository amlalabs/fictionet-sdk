import FictionetLayerTcpCounted.PLAN_AGAIN
import TcpWork.Calls.OutputConnPlan
import TcpWork.Calls.OutputConnBuild
import TcpWork.Calls.SeatSynIss
import TcpWork.Keep.PlanRow

/-! # Work of `plan_row`

A first SYN's ISS seated (`seat_syn_iss`), one `output.Conn.plan`, and at
most one of each of the steps after it: the restart after idle, the resend
check, the persist timer, an ACK's plan and one `output.Conn.build`. The
plan's work is `planWorkOf R F S` and the build's at most `80 + 8 * E` for a
row with `RowWork R E F S` (`output.Conn.plan.work`, `output.Conn.build.work`);
every step before them only shrinks what they read (`Shrinks`). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

/-- One row's `output.Conn.plan` with SACKed runs in `R` places, a flight in
`F` places and SND.MAX within `S + 2` of SND.UNA. -/
def planWorkOf (R F S : Nat) : Nat := 110 + 3 * R + (S + 3) * (13 + 15 * F + 2 * R)

/-- `plan_row` for a row with `RowWork R E F S`: its fixed steps (the ISS seated
with its SipHash, the steps after the plan, the persist timer) at most `436`,
one plan and one build of at most `80 + 8 * E` (in the `436`). -/
def planRowWorkOf (R E F S : Nat) : Nat := 436 + planWorkOf R F S + 8 * E

variable {B E : Type}

/-- A row with `RowWork R E F S` plans within `planWorkOf R F S`. -/
theorem output.Conn.plan.rowWork (i1 : core.convert.AsRef B (Slice Std.U8))
    (i2 : core.convert.AsMut B (Slice Std.U8)) (i3 : core.convert.AsRef E (Slice assemble.Run))
    (i4 : core.convert.AsMut E (Slice assemble.Run)) {R E' F S : Nat} (row : conn.Conn B E)
    (hrow : RowWork R E' F S row) :
    Bounded (output.Conn.plan i1 i2 i3 i4 row) (planWorkOf R F S) := by
  obtain ⟨hs, -, hf, ho⟩ := hrow
  refine (output.Conn.plan.work i1 i2 i3 i4 row ((S + 3) * (13 + 15 * F + 2 * R)) ?_).mono ?_
  · intro hopen
    have hspan : openSpan row =
        row.incarnation.send.max.val - row.incarnation.send.una.val := by
      unfold openSpan
      rcases hopen with e | e | e | e | e | e <;> rw [e] <;> rfl
    exact Nat.mul_le_mul (by omega) (by omega)
  · unfold planWorkOf
    omega

set_option warningAsError false in -- WIP
theorem plan_row.work (i1 : core.convert.AsRef B (Slice Std.U8))
    (i2 : core.convert.AsMut B (Slice Std.U8)) (i3 : core.convert.AsRef E (Slice assemble.Run))
    (i4 : core.convert.AsMut E (Slice assemble.Run)) (row : conn.Conn B E)
    (key : Array Std.U8 32#usize) (built : output.Built) (now : Std.U64) {R E' F S : Nat}
    (hrow : RowWork R E' F S row) :
    Bounded (plan_row i1 i2 i3 i4 row key built now) (planRowWorkOf R E' F S) := by
  sorry /- WIP:
  unfold planRowWorkOf
  have hplan := fun r => output.Conn.plan.rowWork i1 i2 i3 i4 (R := R) (E' := E') (F := F) (S := S) r
  unfold plan_row
  generalize output.Conn.plan i1 i2 i3 i4 = planF at hplan ⊢
  bound_walk
  bound_prep
  all_goals keep_walk_all
  all_goals keep_saturate
  all_goals keep_states
  all_goals keep_unfold
  all_goals first | omega | scalar_tac -/

end fictionet_layer_tcp.Counted
