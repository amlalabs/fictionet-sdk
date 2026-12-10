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

/-- The fixed steps of `plan_row` besides its plan and its build. -/
abbrev planRowFixed : Nat :=
  1 + user.Conn.syn_unsent.cost +
    (2 + addresses_of.cost + isnHashWork + seq.sub0.cost + 2 * seq.wire.cost + seq.lt32.cost +
      1 + seq.sub0.cost) +
    seq.sub0.cost + conn.Conn.rto_ms.cost + output.Conn.restart_after_idle.cost +
    arrive.Conn.retransmission_allowed.cost + seq.reached.cost + conn.Timers.settle.cost +
    output.Conn.plan_ack.cost + output.Conn.hold.cost + 80

variable {B E : Type _}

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
      rcases hopen with e | e | e | e | e | e <;> rw [e]
    exact Nat.mul_le_mul (by omega) (by omega)
  · unfold planWorkOf
    omega

theorem plan_row.work (i1 : core.convert.AsRef B (Slice Std.U8))
    (i2 : core.convert.AsMut B (Slice Std.U8)) (i3 : core.convert.AsRef E (Slice assemble.Run))
    (i4 : core.convert.AsMut E (Slice assemble.Run)) (row : conn.Conn B E)
    (key : Array Std.U8 32#usize) (built : output.Built) (now : Std.U64) {R E' F S : Nat}
    (hrow : RowWork R E' F S row) :
    Bounded (plan_row i1 i2 i3 i4 row key built now)
      (planRowFixed + planWorkOf R F S + 8 * E') := by
  have hplan := fun r => output.Conn.plan.rowWork i1 i2 i3 i4 (R := R) (E' := E') (F := F) (S := S) r
  unfold plan_row
  generalize output.Conn.plan i1 i2 i3 i4 = planF at hplan ⊢
  bound_walk
  bound_prep
  all_goals keep_walk
  all_goals keep_saturate
  all_goals (try simp only [Shrinks, RowWork, openSpan] at *)
  all_goals omega

end fictionet_layer_tcp.Counted
