module
import Millis
public import FictionetEngineHttp1.Groups.rules_Http1_room_above
public import Http1Engine.Effect.Http1.RoomBelow
import all FictionetEngineHttp1.Groups.rules_Http1_room
import all FictionetEngineHttp1.Groups.rules_Http1_room_above
import all FictionetEngineHttp1.Groups.rules_Http1_room_below
import all FictionetEngineHttp1.Groups.rules_Http1_takes_command
import all FictionetEngineHttp1.Groups.rules_Http1_time
import all FictionetEngineHttp1.Groups.rules_HEAD_EVENTS
@[expose] public section

/-! # Effect lemma for `rules.Http1.time` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok)

namespace Http1EngineRuns

set_option autoImplicit false

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Exact equation for `rules.Http1.time`. -/
theorem http1_time_eq (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (now : fictionet_core.Time) :
    rules.Http1.time aR aM cB hH kK cC s now =
      ok (if now.micros > s.now then { s with now := now.micros } else s) := by
  unfold rules.Http1.time
  rw [Machines.as_micros_eq, bind_ok]
  split <;> rfl

theorem http1_time_core (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (now : fictionet_core.Time)
    (h : rules.Http1.time aR aM cB hH kK cC s now = ok s') :
    SameCore s s' ∧ s'.user = s.user := by
  rw [http1_time_eq, ok_eq_ok] at h
  subst h
  split <;> exact ⟨SameCore.of_rfl, rfl⟩

theorem http1_time_room_below (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (now : fictionet_core.Time)
    (h : rules.Http1.time aR aM cB hH kK cC s now = ok s') :
    rules.Http1.room_below aR aM cB hH kK cC s' = rules.Http1.room_below aR aM cB hH kK cC s := by
  rw [http1_time_eq, ok_eq_ok] at h
  subst h
  split <;> rfl

/-- The clock step preserves the admission result of the public room check. -/
theorem http1_time_room_above (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (now : fictionet_core.Time)
    (h : rules.Http1.time aR aM cB hH kK cC s now = ok s') :
    rules.Http1.takes_command aR aM cB hH kK cC s' =
      rules.Http1.room_above aR aM cB hH kK cC s := by
  rw [http1_time_eq, ok_eq_ok] at h
  subst h
  split <;> rfl

end Http1EngineRuns
