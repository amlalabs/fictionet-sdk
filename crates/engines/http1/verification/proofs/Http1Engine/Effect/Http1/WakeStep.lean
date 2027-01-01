import Http1Engine.Effect.Http1.WakeDeadline
import Http1Engine.Effect.Http1.Advance
import Http1Engine.Effect.Http1.Receive
import Http1Engine.Effect.Http1.SettleLoop
import Http1Engine.Effect.Http1.Time
import Http1Engine.Lemmas.LengthBody.Reading
import FictionetEngineHttp1.Groups.Http1_step

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (bind_eq_ok)

set_option autoImplicit false

namespace Http1EngineRuns

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)
  {s : Http1 B H K C HEAD LINES PENDING USER WIRE}

variable {now : U64}

/-- While neither timer has fallen due, advancing the clock cannot
enable work that was absent at the old time. -/
private theorem quiet_work (live : s.connection.live = true)
    (before : ∀ due, Deadline aR aM cB hH kK cC s due → now < due)
    (quiet : rules.Http1.own_work aR aM cB hH kK cC s = ok none) :
    rules.Http1.own_work aR aM cB hH kK cC { s with now := now } = ok none := by
  have timeout {b} (check : rules.Http1.timed_out aR aM cB hH kK cC s = ok b) :
      rules.Http1.timed_out aR aM cB hH kK cC { s with now := now } = ok false := by
    unfold rules.Http1.timed_out at check ⊢
    obtain ⟨idle, deadline, _⟩ := bind_eq_ok.mp check
    have same : rules.Http1.idle_deadline aR aM cB hH kK cC { s with now := now } = ok idle :=
      deadline
    rw [same, bind_ok]
    cases idle with
    | none => rfl
    | some due =>
      have lt := before due ⟨live, .inl deadline⟩
      exact ite_eq_right (not_le.mpr lt)
  apply (own_work_iff aR aM cB hH kK cC _ _).mpr
  cases (own_work_iff aR aM cB hH kK cC _ _).mp quiet with
  | tick _ _ eq | sendError _ _ _ _ eq | continueNow _ _ _ _ eq | finishServer _ _ _ _ _ eq => cases eq
  | noRoom room _ checked _ => exact .noRoom room false (timeout checked) rfl
  | timeoutChecked room _ server _ checked _ =>
    refine .timeoutChecked room ?_ server false (timeout checked) rfl
    change writeTickDue now s.write = false
    cases write : s.write with
    | Ready | Ended => rfl
    | Body w =>
      cases waiting : w.waiting with
      | none => simp [writeTickDue, waiting]
      | some due =>
        have lt : now < due := by
          apply before due
          refine ⟨live, .inr ?_⟩
          apply Exists.intro w
          exact ⟨write, waiting, room⟩
        simp [writeTickDue, waiting, not_le.mpr lt]

theorem advance_quiet
    (disabled : rules.Http1.enabled aR aM cB hH kK cC s = ok false)
    (work : s.connection.live = true →
      rules.Http1.own_work aR aM cB hH kK cC s = ok none →
      rules.Http1.own_work aR aM cB hH kK cC { s with now := now } = ok none) :
    let timed := { s with now := now }
    rules.Http1.advance aR aM cB hH kK cC timed = ok (false, timed) ∧
      ¬ Http1EngineLengthBody.Tmo aR aM cB hH kK cC timed := by
  intro timed
  rw [advance_iff]
  unfold rules.Http1.enabled at disabled
  cases live : s.connection.live with
  | false =>
    simp only [live, Bool.false_eq_true, ↓reduceIte] at disabled
    obtain ⟨can, release, eq⟩ := bind_eq_ok.mp disabled
    refine ⟨?_, fun tmo => Bool.false_ne_true (live.symm.trans tmo.1)⟩
    cases handed : s.handed with
    | true => exact .deadHanded live handed rfl rfl
    | false =>
      simp [handed] at eq
      subst can
      exact .deadRelease live handed ((release_segment_iff aR aM cB hH kK cC _ _ _ _).mpr
        (.kept release rfl rfl))
  | true =>
    cases below : s.below with
    | Failed =>
      have same : { s with below := .Failed } = s := by rw [← below]
      simp only [live, below, ↓reduceIte, bind_ok, uncurry_apply_pair, same] at disabled
      exact ⟨.transportNoRoom live below disabled rfl rfl, fun tmo => tmo.2.1 below⟩
    | Open | Ended _ =>
      simp only [live, below, ↓reduceIte, bind_ok, uncurry_apply_pair, Bool.false_eq_true] at disabled
      rw [← below] at disabled
      obtain ⟨own, run, disabled⟩ := bind_eq_ok.mp disabled
      obtain ⟨read, ready, eq⟩ := bind_eq_ok.mp disabled
      cases own <;> cases read <;> simp [core.option.Option.is_some] at eq
      have none := work live run
      refine ⟨.received live (by change s.below ≠ .Failed; simp [below]) timed ?_ ?_, ?_⟩
      · apply (drive_iff aR aM cB hH kK cC _ _ _).mpr
        exact .none rfl rfl none
      · exact (receive_iff aR aM cB hH kK cC _ _).mpr (.notReadable ready rfl)
      · intro tmo
        cases Result.ok_injective (none.symm.trans tmo.2.2)

/-- Before the wake, even the first pass through the settling loop is
idle. This includes every time when no wake is requested. -/
theorem step_before_wake {now : fictionet_core.Time} {wake}
    (ran : rules.Http1.wake aR aM cB hH kK cC s = ok wake)
    (early : ∀ atTime, wake = some atTime → now.micros < atTime.micros) :
    let timed := if now.micros > s.now then { s with now := now.micros } else s
    Http1.step aR aM cB hH kK cC s now = ok (false, timed) ∧
      ¬ Http1EngineLengthBody.Tmo aR aM cB hH kK cC timed := by
  have disabled := disabled_before_wake aR aM cB hH kK cC ran early
  have before : ∀ due, Deadline aR aM cB hH kK cC s due → now.micros < due := by
    intro due set
    obtain ⟨atTime, eq, le⟩ := wake_covers aR aM cB hH kK cC ran set
    exact lt_of_lt_of_le (early atTime eq) le
  dsimp only
  rw [Http1.step, http1_time_eq, bind_ok, Http1EngineLengthBody.settle_eq,
    Http1.settle_loop.eq_1]
  split
  · have idle := advance_quiet aR aM cB hH kK cC disabled
      (fun live => quiet_work aR aM cB hH kK cC live before)
    refine ⟨?_, idle.2⟩
    simp only [idle.1, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
  · have idle := advance_quiet aR aM cB hH kK cC (now := s.now) disabled (fun _ => id)
    refine ⟨?_, idle.2⟩
    simp only [idle.1, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]

end Http1EngineRuns
