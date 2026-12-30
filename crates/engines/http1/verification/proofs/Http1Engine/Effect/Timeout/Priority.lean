import Http1Engine.Effect.Timeout.Scheduled
import Http1Engine.IdleOrigin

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

open Http1EngineRules

theorem priority_iff :
    rules.Http1.timed_out aR aM cB hH kK cC s = ok true ↔
      Priority s.config s.last_activity s := by
  constructor
  · intro timed
    obtain ⟨writes, count, room⟩ := timed_out_room aR aM cB hH kK cC _ timed
    obtain ⟨users, wires⟩ := (room_count ..).mp room
    obtain ⟨idle, deadline, origin⟩ := wake_idle_origin aR aM cB hH kK cC s
    rw [rules.Http1.timed_out, deadline, bind_ok] at timed
    cases idle with
    | none => simp at timed
    | some due =>
      rcases origin with off | ⟨duration, set, sum⟩
      · contradiction
      have spec := U64.checked_add_bv_spec s.last_activity duration
      rw [← sum] at spec
      have alarm : Http1Spec.IdleAt (s.config.idle_timeout.map (·.val)) s.last_activity.val due.val :=
        ⟨duration.val, by rw [set]; rfl, spec.2.1⟩
      have late : due ≤ s.now := by simpa using timed
      have can : CanStop s := by
        refine ⟨?_, ?_, ?_⟩
        · cases r : s.read <;> simp [r, stopEvents, rules.RULE_EVENTS] at users ⊢ <;> exact users
        · cases w : s.write <;> cases pe : s.connection.peer_ended <;>
            simp [rules.Http1.stop_writes, w, pe] at count ⊢ <;> subst writes <;> exact wires
        · intro server empty openWrite
          simp only [rules.Http1.idle_deadline, set, stop_events_eq, count, room, bind_ok,
            ↓reduceIte, server, empty, rules_may_close_eq] at deadline
          cases w : s.write with
          | Ended => contradiction
          | Body => simp [w] at deadline
          | Ready =>
            have clean : s.rules.errors = 0#usize := by
              by_contra dirty
              simp [w, dirty] at deadline
            refine ⟨clean, by simp, fun row first => ?_⟩
            have head := (oldest_iff ..).mpr (.some first.1 (not_le_of_gt first.2.1) row first.2.2 rfl)
            cases got : row.received
            · rfl
            · simp [clean, w, head, got] at deadline
      exact ⟨can, due, alarm, late⟩
  · intro priority
    have enabled := priority.1
    refine priority.2.elim fun due interval => ?_
    obtain ⟨⟨_, setting, sum⟩, late⟩ := interval
    obtain ⟨duration, set, rfl⟩ := Option.map_eq_some_iff.mp setting
    have deadline := can_deadline aR aM cB hH kK cC (due := due) set sum enabled
    simp [rules.Http1.timed_out, deadline]
    exact late

end Http1Timeout
