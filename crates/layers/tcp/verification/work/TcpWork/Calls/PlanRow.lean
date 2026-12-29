import FictionetLayerTcpCounted.PLAN_AGAIN
import TcpWork.Calls.OutputConnPlan
import TcpWork.Calls.OutputConnBuild
import TcpWork.Calls.SeatSynIss
import TcpWork.Keeps.SeatSynIss
import TcpWork.Keeps.OutputConnResumeWait
import TcpWork.Keeps.OutputConnRestartAfterIdle
import TcpWork.Keeps.OutputConnHold
import TcpWork.Keeps.PlanRow

/-! # Work of `plan_row`

A first SYN's ISS seated (`seat_syn_iss`), a wait for the window resumed, one `output.Conn.plan`, and at
most one of each of the steps after it: the restart after idle, the resend
check, the persist timer, an ACK's plan and one `output.Conn.build`. The
plan's work is `planWorkOf R F S` and the build's at most `81 + 8 * E` for a
row with `RowWork R E F S` (`output.Conn.plan.work`, `output.Conn.build.work`);
every step before them only shrinks what they read (`Shrinks`). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

/-- One row's `output.Conn.plan` with SACKed runs in `R` places, a flight in
`F` places and SND.NXT within `S + 2` of SND.UNA. -/
def planWorkOf (R F S : Nat) : Nat := 165 + 12 * R + (S + 3) * (13 + 15 * F + 2 * R)

/-- `plan_row` for a row with `RowWork R E F S`: its fixed steps (the ISS seated
with its SipHash, a wait for the window resumed, the steps after the plan, the persist timer) at most `462`,
one plan and one build of at most `81 + 8 * E` (in the `462`). -/
def planRowWorkOf (R E F S : Nat) : Nat := 462 + planWorkOf R F S + 8 * E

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
        row.incarnation.send.next.val - row.incarnation.send.una.val := by
      unfold openSpan
      rcases hopen with e | e | e | e | e | e <;> rw [e] <;> rfl
    exact Nat.mul_le_mul (by omega) (by omega)
  · unfold planWorkOf
    omega

theorem plan_row.work (i1 : core.convert.AsRef B (Slice Std.U8))
    (i2 : core.convert.AsMut B (Slice Std.U8)) (i3 : core.convert.AsRef E (Slice assemble.Run))
    (i4 : core.convert.AsMut E (Slice assemble.Run)) (row : conn.Conn B E)
    (key : Array Std.U8 32#usize) {micros : Std.U64} (built : output.Built) (now : Std.U64) {R E' F S : Nat}
    (hrow : RowWork R E' F S row) :
    Bounded (plan_row i1 i2 i3 i4 row key micros built now) (planRowWorkOf R E' F S) := by
  -- The row's clock moves first; every number the plan reads stays.
  unfold plan_row
  have front : (if now > row.now then _root_.Counted.C.pure now else _root_.Counted.C.pure row.now) =
      _root_.Counted.C.pure (if now > row.now then now else row.now) := by split <;> rfl
  simp only [front, _root_.Counted.c_pure_bind_value]
  generalize (if now > row.now then now else row.now) = clock
  have moved : RowWork R E' F S { row with now := clock } := hrow
  clear front hrow
  generalize { row with now := clock } = row at moved ⊢
  -- The plan reads a row that shrinks from `row`; the steps before a build
  -- keep it shrinking (their `keeps` lemmas, read by the walk's saturation).
  have hplan : ∀ r, Shrinks row r → Bounded (output.Conn.plan i1 i2 i3 i4 r) (planWorkOf R F S) :=
    fun r hs => output.Conn.plan.rowWork i1 i2 i3 i4 r (moved.shrink hs)
  have hseat : ∀ (b : Bool) (r : conn.Conn B E) (c : Nat),
      (if b = true then seat_syn_iss i1 i2 i3 i4 row key micros now
        else _root_.Counted.C.pure row).run = ok (r, c) → Shrinks row r := by
    intro b r c h
    cases b
    · obtain ⟨rfl, -⟩ := _root_.Counted.run_pure_value_ok h
      exact Shrinks.refl _
    · exact seat_syn_iss.keeps (h := h)
  have hresume : ∀ (s : conn.Conn B E) out c,
      (output.Conn.resume_wait i1 i2 i3 i4 s).run = ok (out, c) → Shrinks s out :=
    fun _ _ _ h => output.Conn.resume_wait.keeps h
  have hrestart : ∀ (s : conn.Conn B E) n p c,
      (output.Conn.restart_after_idle i1 i2 i3 i4 s n).run = ok (p, c) → Shrinks s p.2 :=
    fun _ _ _ _ h => output.Conn.restart_after_idle.keeps h
  have hhold : ∀ (s : conn.Conn B E) n out c,
      (output.Conn.hold i1 i2 i3 i4 s n).run = ok (out, c) → Shrinks s out :=
    fun _ _ _ _ h => output.Conn.hold.keeps h
  unfold planRowWorkOf
  generalize output.Conn.plan i1 i2 i3 i4 = planF at hplan ⊢
  bound_walk
  all_goals (try cost_norm)
  bound_sat
  all_goals keep_unfold
  all_goals omega

end fictionet_layer_tcp.Counted
