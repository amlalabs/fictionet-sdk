import Millis
import Http1Engine.ClockLimit
import Http1Engine.Top.Timeouts

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineRuns
open Http1EngineLengthBody (Pushed bind_eq_ok)
open fictionet_core (Time)
open Http1Timeout

set_option autoImplicit false

namespace Http1Timeout

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE
local notation "driver" => native (HEAD := HEAD) (LINES := LINES) (PENDING := PENDING)
  (USER := USER) (WIRE := WIRE) aR aM cB hH kK cC

variable {s next : Http1 B H K C HEAD LINES PENDING USER WIRE}

variable {cfg : Config} {m : Times} {t : U64}

private theorem sum_of_alarm {start duration : U64}
    (sum : U64.checked_add start duration = some t) : t.val = start.val + duration.val := by
  have spec := U64.checked_add_bv_spec start duration
  rw [sum] at spec
  exact spec.2.1

theorem idle_scheduled (record : Recorded cfg m s)
    (hit : rules.Http1.idle_deadline aR aM cB hH kK cC s = ok (some t)) :
    Scheduled cfg m t := by
  obtain ⟨_, run, origin⟩ := wake_idle_origin aR aM cB hH kK cC s
  cases Result.ok_injective (run.symm.trans hit)
  rcases origin with bad | ⟨duration, set, eq⟩
  · contradiction
  rw [record.settings] at set
  rw [record.stamp] at eq
  exact .inl ⟨duration.val, by rw [set]; rfl, sum_of_alarm eq.symm⟩

theorem wait_scheduled {w : Sending} (record : Recorded cfg m s)
    (body : s.write = .Body w) (hit : w.waiting = some t) : Scheduled cfg m t := by
  have alarm := record.alarm
  cases head : m.head with
  | none =>
    rw [head, Alarm] at alarm
    rw [alarm w body] at hit
    contradiction
  | some pair =>
    obtain ⟨n, sent⟩ := pair
    rw [head, Alarm] at alarm
    obtain ⟨v, state, _, due⟩ := alarm
    cases Write.Body.inj (state.symm.trans body)
    apply Or.inr
    exact ⟨n, sent, head, sum_of_alarm (due.symm.trans hit)⟩

theorem wake_source (record : Recorded cfg m s)
    (ran : rules.Http1.wake aR aM cB hH kK cC s = ok (some (Machines.moment t))) :
    Scheduled cfg m t ∨ (t = 0#u64 ∧ rules.Http1.enabled aR aM cB hH kK cC s = ok true) := by
  unfold rules.Http1.wake at ran
  obtain ⟨enabled, check, ran⟩ := bind_eq_ok.mp ran
  cases enabled
  case true =>
    simp only [↓reduceIte, Machines.zero_eq, bind_ok] at ran
    cases Result.ok_injective ran
    exact .inr ⟨rfl, check⟩
  cases live : s.connection.live
  · simp [live] at ran
  simp only [live, Bool.false_eq_true, ↓reduceIte] at ran
  obtain ⟨⟨write, wait⟩, waiting, ran⟩ := bind_eq_ok.mp ran
  have eq : write = s.write ∧ (wait = some t → Scheduled cfg m t) := by
    cases hw : s.write with
    | Ready | Ended =>
      rw [hw] at waiting
      cases Result.ok_injective waiting
      simp
    | Body w =>
      rw [hw] at waiting
      obtain ⟨room, _, waiting⟩ := bind_eq_ok.mp waiting
      cases room <;> simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, ok.injEq] at waiting <;>
        cases waiting
      · simp
      · exact ⟨rfl, wait_scheduled record hw⟩
  rw [eq.1] at ran
  obtain ⟨idle, found, selected⟩ := bind_eq_ok.mp ran
  have one : wait = some t ∨ idle = some t := by
    cases wait <;> cases idle <;> simp only [Machines.from_micros_eq, bind_ok] at selected <;> grind [bind_ok]
  left
  rcases one with wait | deadline
  · exact eq.2 wait
  · rw [deadline] at found
    exact idle_scheduled aR aM cB hH kK cC record found

end Http1Timeout
