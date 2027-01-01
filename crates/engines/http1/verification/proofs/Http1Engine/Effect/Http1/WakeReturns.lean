import Millis
import Http1Engine.Effect.Http1.WakeWork
import Http1Engine.Effect.Http1.New

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (bind_eq_ok)

set_option autoImplicit false

namespace Http1EngineRuns

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)
  {s : Http1 B H K C HEAD LINES PENDING USER WIRE}

/-- A configuration that fitted at construction leaves at least five
event slots beyond the pending capacity. -/
theorem wake_capacity {opened config server knowledge clock}
    (made : Http1.new HEAD LINES PENDING USER WIRE aR aM cB hH kK cC opened config server knowledge
      clock = ok (some s)) : PENDING.val + 5 ≤ USER.val := by
  cases (http1_new_iff aR aM cB hH kK cC opened _ _ _ _ _).mp made with
  | unfit _ eq | noDecoder _ _ eq => cases eq
  | created fits _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    cases (http1_fits_iff aR aM cB hH kK cC _ _ _).mp fits with
    | pendingZero _ eq | userSmall _ _ eq | wireSmall _ _ _ _ _ eq
    | userPendingSmall _ _ _ _ _ _ _ _ eq => cases eq
    | checked _ _ _ _ _ _ sub bound _ =>
      obtain ⟨_, value⟩ := Http1EngineLengthBody.usub_ok sub
      scalar_tac

variable (s : Http1 B H K C HEAD LINES PENDING USER WIRE)

theorem wake_enabled (budget : s.rules.pending.val + 2 ≤ Usize.max) :
    ∃ b, rules.Http1.enabled aR aM cB hH kK cC s = ok b := by
  obtain ⟨_, can⟩ := wake_releasable aR aM cB hH kK cC s true
  obtain ⟨_, room⟩ := wake_room aR aM cB hH kK cC s rules.RULE_EVENTS 0#usize
  obtain ⟨_, ready⟩ := wake_readable aR aM cB hH kK cC s budget
  obtain ⟨_, work⟩ := wake_own_work aR aM cB hH kK cC s
  unfold rules.Http1.enabled
  split
  · cases below : s.below <;> simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    all_goals
      simp only [← below]
      simp only [room, ready, work, bind_ok]
      exact ⟨_, rfl⟩
  · simp only [can, bind_ok]
    exact ⟨_, rfl⟩

theorem wake_returns (budget : s.rules.pending.val + 2 ≤ Usize.max) :
    ∃ wake, rules.Http1.wake aR aM cB hH kK cC s = ok wake := by
  obtain ⟨_, enabled⟩ := wake_enabled aR aM cB hH kK cC s budget
  obtain ⟨space, room⟩ := wake_room aR aM cB hH kK cC s rules.RULE_EVENTS rules.RULE_WRITES
  obtain ⟨idle, deadline⟩ := wake_idle aR aM cB hH kK cC s
  simp only [rules.Http1.wake, enabled, bind_ok, room, Machines.zero_eq, Machines.from_micros_eq]
  split
  · exact ⟨_, rfl⟩
  split
  · cases write : s.write <;> cases space <;>
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    all_goals
      simp only [← write, deadline, bind_ok]
      repeat' first | exact ⟨_, rfl⟩ | (rw [bind_ok]; exact ⟨_, rfl⟩) | split
  · exact ⟨_, rfl⟩

end Http1EngineRuns
