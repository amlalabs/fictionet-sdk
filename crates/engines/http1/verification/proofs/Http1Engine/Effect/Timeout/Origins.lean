import Http1Engine.Effect.Timeout.Commands
import Http1Engine.Effect.Timeout.Admission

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

theorem http1_idle_origin : IdleOrigin driver := by
  intro cfg opened turns s run
  have safe := history_of_run aR aM cB hH kK cC run
  obtain ⟨old, history, saved⟩ := safe.trace
  refine ⟨old, history, fun a next call => ?_⟩
  obtain ⟨m, change, current⟩ := update aR aM cB hH kK cC saved safe.safe.2 call
  refine ⟨m, .more history change current, fun live => ?_⟩
  cases a with
  | above time cmd =>
    have mark := (above_mark aR aM cB hH kK cC run call).1
    simp only [← saved.clock, ← saved.stamp, ← current.stamp]
    rcases mark with ⟨_, count, stamp⟩ | output
    · change occupied next = occupied s at count
      exact ⟨fun h => (Nat.ne_of_lt h count.symm).elim, fun _ => stamp⟩
    · obtain ⟨more, stamp⟩ := output live
      exact ⟨fun _ => stamp, fun no => (no more).elim⟩
  | step =>
    simp only [← saved.clock, ← saved.stamp, ← current.stamp]
    exact interval aR aM cB hH kK cC (checked_step aR aM cB hH kK cC run call) live
  | below =>
    simp only [← saved.clock, ← saved.stamp, ← current.stamp, ← saved.settings]
    exact transport_interval aR aM cB hH kK cC run call live
  | giveBelow item =>
    rcases item with _ | (_ | _ | _) <;> simp only [Update] at change <;> rw [change]
  | _ => simp only [Update] at change; rw [change]

end Http1Timeout
