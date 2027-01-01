import Http1Engine.Effect.Timeout.Delivery
import Http1Engine.Effect.Returns.Wake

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

open Http1EngineReturns

private theorem reserved_stop (room : Reserve s)
    (pause : s.server = true → s.front = none → s.write ≠ .Ended →
      s.rules.errors = 0#usize ∧ (∀ w, s.write ≠ .Body w) ∧
        ∀ row, Oldest s row → row.received = false) : CanStop s := by
  refine ⟨le_trans (Nat.le_add_right _ _) room.1, ?_, pause⟩
  have bound := room.2
  cases w : s.write <;> cases s.connection.peer_ended <;> simp [w] at bound ⊢ <;> omega

theorem http1_idle_without_pull (ops : Supplied aR aM cB hH kK cC) :
    IdleWithoutPull driver := by
  intro cfg opened turns s run
  have safe := history_of_run aR aM cB hH kK cC run
  obtain ⟨m, history, saved⟩ := safe.trace
  refine ⟨m, history, fun live pause due interval => ?_⟩
  have room := public_safe aR aM cB hH kK cC run
  have enabled := reserved_stop (room live).reserve pause
  obtain ⟨_, setting, sum⟩ := interval
  obtain ⟨duration, set, rfl⟩ := Option.map_eq_some_iff.mp setting
  rw [← saved.settings] at set
  rw [← saved.stamp] at sum
  have deadline := can_deadline aR aM cB hH kK cC (due := due) set sum enabled
  obtain ⟨wake, ran⟩ := Http1EngineReturns.wake_returns aR aM cB hH kK cC s run
  obtain ⟨t, hit, le⟩ := wake_covers aR aM cB hH kK cC ran ⟨live, .inl deadline⟩
  refine ⟨⟨t, hit ▸ ran, le⟩, fun below duty now late => ?_⟩
  obtain ⟨⟨did, final⟩, step⟩ := step_returns aR aM cB hH kK cC s ops run now
  have turn := checked_step aR aM cB hH kK cC run step
  obtain ⟨yes, result⟩ := idle_outcome aR aM cB hH kK cC turn live below safe.safe.1
    enabled duty set sum late
  subst did
  refine ⟨final, step, ?_⟩
  cases result
  case stopped stop => exact stop
  case blocked mid w move _ tick blocked =>
    have reserve := advance_safe aR aM cB hH kK cC
      (s := {s with now := max s.now now.micros}) room move (by rw [tick.live]; exact live)
    apply False.elim
    apply blocked
    apply reserved_stop reserve.reserve
    intro server empty
    rw [tick.client] at server
    rw [tick.front] at empty
    obtain ⟨old, body, _⟩ := tick.released.1
    change s.write = _ at body
    exact ((pause server empty (by simp [body])).2.1 old body).elim

theorem http1_idle_stop (ops : Supplied aR aM cB hH kK cC) : IdleStop driver := by
  intro cfg opened turns s run
  obtain ⟨m, history, guarantee⟩ := http1_idle_without_pull aR aM cB hH kK cC ops _ _ _ _ run
  refine ⟨m, history, fun live enabled due interval => ?_⟩
  obtain ⟨wake, step⟩ := guarantee live enabled.2.2 due interval
  refine ⟨wake, fun below duty now late => ?_⟩
  obtain ⟨final, call, stopped⟩ := step below duty now late
  exact ⟨final, call, .inl stopped⟩

end Http1Timeout
