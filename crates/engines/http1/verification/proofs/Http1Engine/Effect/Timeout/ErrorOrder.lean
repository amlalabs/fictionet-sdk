import Http1Engine.ErrorOrder
import Http1Engine.Effect.Returns.RunPublic

/-! # A pending error cannot pause idle time behind an unfinished request -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineRuns Http1EngineRules
set_option autoImplicit false

namespace Http1Timeout

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

local notation "driver" => native (HEAD := HEAD) (LINES := LINES) (PENDING := PENDING)
  (USER := USER) (WIRE := WIRE) aR aM cB hH kK cC

theorem http1_error_order : ErrorOrder driver := by
  intro cfg opened turns s run live server ready _ pending
  cases Http1EngineReturns.public_invariant aR aM cB hH kK cC run with
  | client valid => rw [valid.is_client] at server; contradiction
  | server valid =>
    have active : s.rules.stop_processing = false := by
      cases hp : s.rules.stop_processing
      · rfl
      · rcases (valid.stop_shape live hp).1 with ended | ⟨w, body, _⟩
        · rw [ended] at ready; cases ready
        · rw [body] at ready; cases ready
    have rows := (valid.rules_inv.opened active).2.2
    have errors := rows.errors'
    have nonzero : s.rules.errors.val ≠ 0 := by scalar_tac
    have pos : 0 < s.rules.pending.val := by
      by_contra empty
      rw [Nat.eq_zero_of_not_pos empty, cnt_zero] at errors
      exact nonzero errors
    obtain ⟨row, atRow, _⟩ := rows.rows 0 pos
    have start := valid.rules_inv.start
    have first : Oldest s row := by
      refine ⟨by scalar_tac, start, ?_⟩
      simpa only [rowAt, Nat.add_zero, Nat.mod_eq_of_lt start] using atRow
    refine ⟨row, first, ?_⟩
    by_cases err : row.error = none
    · right
      cases done : row.received
      · have last := (valid.order live active 0 pos row atRow done).1
        rw [← last, cnt_succ_last, cnt_zero] at errors
        exact absurd (by simpa [errF, atRow, err] using errors) nonzero
      · rfl
    · exact .inl err

end Http1Timeout
