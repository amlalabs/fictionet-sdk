import Http1Engine.Effect.Overrun.Fits

/-! # What closing puts out -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineRuns
open Http1EngineLengthBody (Ok bind_eq_ok)

set_option autoImplicit false

namespace Http1Timeout

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable {s next : Http1 B H K C HEAD LINES PENDING USER WIRE}

private theorem cancel_loop_fits :
    ∀ (s : Engine) (left : Usize), Ok (rules.Http1.cancel_requests_loop aR aM cB hH kK cC s left)
      (fun next => Fits s next 0 0) := by
  apply rules.Http1.cancel_requests_loop.fixpoint_induct aR aM cB hH kK cC
    (motive := fun f => ∀ s left, Ok (f s left) (fun next => Fits s next 0 0))
  · exact Ok.admissible2 (fun (s : Engine) _ (next : Engine) => Fits s next 0 0)
  · intro f ih s left next run
    dsimp only at run
    split at run
    · obtain ⟨⟨item, q⟩, pop, following⟩ := bind_eq_ok.mp run
      obtain ⟨mid, moved, following⟩ := bind_eq_ok.mp following
      obtain ⟨remaining, _, later⟩ := bind_eq_ok.mp following
      have rest := ih mid remaining next later
      have size := pop_cost pop
      rcases item with _ | (_ | _ | _) <;> grind only [Fits, ok.injEq, → send_fits]
    · cases Result.ok_injective run; simp [Fits]

theorem cancel_fits (run : rules.Http1.cancel_requests aR aM cB hH kK cC s = ok next) :
    Fits s next 0 0 := by
  cases (cancel_requests_iff ..).mp run with
  | popped mid loop _ _ _ pop eq =>
    have := cancel_loop_fits aR aM cB hH kK cC _ _ mid loop
    grind only [Fits, → pop_cost]
  | kept mid loop _ eq =>
    have := cancel_loop_fits aR aM cB hH kK cC _ _ mid loop
    grind only [Fits]

private theorem tail_fits (tail : CloseTail aR aM cB hH kK cC s next) : Fits s next 1 1 := by
  obtain ⟨_, clear⟩ := clear_pending_frame aR aM cB hH kK cC _ _ tail.hclear
  have sent := send_fits aR aM cB hH kK cC tail.hsend
  have told := emit_fits aR aM cB hH kK cC tail.hemit
  grind only [Fits]

theorem close_fits (run : rules.Http1.close aR aM cB hH kK cC s = ok next) :
    Fits s next 2 1 := by
  cases (close_iff ..).mp run
  all_goals
    rename_i tail
    have last := tail_fits aR aM cB hH kK cC tail
    grind only [Fits, → cancel_fits, → emit_fits]

private theorem half_exact (run : rules.Http1.half_close aR aM cB hH kK cC s = ok next) :
    Fits s next 0 (match s.write with | .Ended => 0 | _ => 1) := by
  cases (half_close_iff ..).mp run <;> grind only [Fits, → send_fits]

theorem half_fits (run : rules.Http1.half_close aR aM cB hH kK cC s = ok next) :
    Fits s next 0 1 :=
  (half_exact aR aM cB hH kK cC run).mono le_rfl (by split <;> simp)

theorem finish_closure_fits {waited}
    (run : rules.Http1.finish_closure aR aM cB hH kK cC s waited = ok next) : Fits s next 2 1 := by
  cases (finish_closure_iff ..).mp run <;> grind only [Fits, → close_fits]

theorem abandon_fits (run : rules.Http1.abandon_response aR aM cB hH kK cC s = ok next) :
    Fits s next (match s.read with | .Body _ => 1 | _ => 0) 0 ∧ next.write = s.write := by
  cases (abandon_response_iff ..).mp run
  case notBody none_ eq => subst next; cases read : s.read <;> simp_all [Fits]
  case serverDiscard eq => subst next; simp [Fits]
  all_goals
    rename_i read _ emit
    rw [‹s.read = _›]
    have told := emit_fits aR aM cB hH kK cC emit
    exact ⟨told, by cases (emit_iff ..).mp emit <;> subst next <;> rfl⟩

/-- Stopping puts out no more than the engine keeps for it. -/
theorem stop_fits (run : rules.Http1.stop aR aM cB hH kK cC s = ok next) :
    Fits s next (match s.read with | .Body _ => 3 | _ => 2)
      (match s.write with | .Ended => 1 | _ => 2) := by
  obtain ⟨h⟩ := stop_effect aR aM cB hH kK cC _ _ run
  obtain ⟨told, write⟩ := abandon_fits aR aM cB hH kK cC h.abandon
  have half := half_exact aR aM cB hH kK cC h.half_close
  have finish := finish_closure_fits aR aM cB hH kK cC h.finish_closure
  rw [write] at half
  have all := told.trans (half.trans finish)
  exact all.mono (by split <;> simp) (by split <;> simp)

theorem drop_fits (run : rules.Http1.drop_oldest aR aM cB hH kK cC s = ok next) :
    Fits s next 0 0 := by
  cases (drop_oldest_iff ..).mp run <;> grind only [Fits]

theorem stop_body_fits (run : rules.Http1.stop_body aR aM cB hH kK cC s = ok next) :
    Fits s next 1 1 := by
  cases (stop_body_iff ..).mp run <;> grind only [Fits, → cancel_fits, → send_fits, → emit_fits]

theorem hand_over_fits {hand} (run : rules.Http1.hand_over aR aM cB hH kK cC s hand = ok next) :
    Fits s next 2 0 := by
  cases (hand_over_iff ..).mp run <;> grind only [Fits, cases HandOverTail, → emit_fits]

theorem finish_sending_fits {w}
    (run : rules.Http1.finish_sending aR aM cB hH kK cC s w = ok next) : Fits s next 2 2 := by
  cases (finish_sending_iff ..).mp run <;>
    grind only [Fits, → half_fits, → finish_closure_fits, → hand_over_fits, active_eq, ok.injEq]

end Http1Timeout
