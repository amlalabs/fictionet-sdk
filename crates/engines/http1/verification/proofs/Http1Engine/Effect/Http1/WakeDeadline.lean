import Millis
import FictionetEngineHttp1.Groups.rules_Http1_wake
import Http1Engine.Effect.Http1.OwnWork

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (bind_eq_ok)

set_option autoImplicit false

namespace Http1EngineRuns

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)
  {s : Http1 B H K C HEAD LINES PENDING USER WIRE}

/-- A live connection has an idle deadline, or a wait for Continue
with room for its tick. Both use the same tests as the engine's own work. -/
def Deadline (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (due : U64) : Prop :=
  s.connection.live = true ∧
    (rules.Http1.idle_deadline aR aM cB hH kK cC s = ok (some due) ∨
      ∃ w, s.write = .Body w ∧ w.waiting = some due ∧
        rules.Http1.room aR aM cB hH kK cC s rules.RULE_EVENTS rules.RULE_WRITES = ok true)

variable {wake : Option fictionet_core.Time}

theorem wake_covers (ran : rules.Http1.wake aR aM cB hH kK cC s = ok wake)
    {due} (set : Deadline aR aM cB hH kK cC s due) :
    ∃ atTime, wake = some atTime ∧ atTime.micros ≤ due := by
  obtain ⟨live, set⟩ := set
  unfold rules.Http1.wake at ran
  obtain ⟨enabled, _, ran⟩ := bind_eq_ok.mp ran
  cases enabled
  case true =>
    simp only [↓reduceIte, Machines.zero_eq, bind_ok] at ran
    cases Result.ok_injective ran
    exact ⟨_, rfl, by scalar_tac⟩
  simp only [Bool.false_eq_true, ↓reduceIte, live] at ran
  obtain ⟨pair, waiting, ran⟩ := bind_eq_ok.mp ran
  obtain ⟨write, wait⟩ := pair
  have eq : write = s.write ∧
      ((∃ w, s.write = .Body w ∧ w.waiting = some due ∧
        rules.Http1.room aR aM cB hH kK cC s rules.RULE_EVENTS rules.RULE_WRITES = ok true) →
        wait = some due) := by
    cases hw : s.write with
    | Ready | Ended =>
      rw [hw] at waiting
      cases Result.ok_injective waiting
      simp
    | Body w =>
      rw [hw] at waiting
      obtain ⟨room, read, waiting⟩ := bind_eq_ok.mp waiting
      cases room <;> simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, ok.injEq] at waiting <;>
        cases waiting <;> simp [read]
  rw [eq.1] at ran
  obtain ⟨idle, check, result⟩ := bind_eq_ok.mp ran
  have present : idle = some due ∨ wait = some due := by
    rcases set with timed | tick
    · exact .inl (Result.ok_injective (check.symm.trans timed))
    · exact .inr (eq.2 tick)
  cases wait <;> cases idle <;> simp only [Machines.from_micros_eq, bind_ok] at result <;> grind [bind_ok]

theorem disabled_before_wake (ran : rules.Http1.wake aR aM cB hH kK cC s = ok wake)
    {now : fictionet_core.Time} (early : ∀ atTime, wake = some atTime → now.micros < atTime.micros) :
    rules.Http1.enabled aR aM cB hH kK cC s = ok false := by
  unfold rules.Http1.wake at ran
  obtain ⟨enabled, read, rest⟩ := bind_eq_ok.mp ran
  cases enabled
  · exact read
  · simp only [↓reduceIte, Machines.zero_eq, bind_ok] at rest
    cases Result.ok_injective rest
    have := early _ rfl
    scalar_tac

end Http1EngineRuns
