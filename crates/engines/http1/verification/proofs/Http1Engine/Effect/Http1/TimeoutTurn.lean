import Http1Engine.Effect.Http1.TimeoutRequest
import Http1Engine.Effect.Http1.RetryWriterPublic

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineRuns Http1EnginePorts
open Http1EngineLengthBody (bind_eq_ok)
open fictionet_core (Time)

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

variable {cfg : Config} {old : Times} {t : Time}

theorem time_max (s : Engine) (t : Time) :
    rules.Http1.time aR aM cB hH kK cC s t = ok { s with now := max s.now t } := by
  rw [http1_time_eq]
  split
  · rename_i later
    rw [max_eq_right (le_of_lt later)]
  · rename_i early
    rw [max_eq_left (le_of_not_gt early)]

theorem progressed (record : Recorded cfg old s)
    (tracking : Tracks (WriterSafe.originOf { s with now := max s.now t } false) next) :
    ∃ m, Progress s next old t m ∧ Recorded cfg m next := by
  obtain ⟨config, clock, stamp, keep⟩ := tracking
  simp only [WriterSafe.originOf, record.clock, record.stamp, record.settings] at config clock stamp keep
  by_cases same : next.write = s.write
  · let m : Times := { now := max old.now t, last := next.last_activity, head := old.head }
    have move : Progress s next old t m := by simp [Progress, m, same, stamp]
    exact ⟨m, move, { settings := config, clock, stamp := rfl, alarm := same.symm ▸ record.alarm }⟩
  let m : Times := { now := max old.now t, last := next.last_activity, head := none }
  have move : Progress s next old t m := by simp [Progress, m, same, stamp]
  refine ⟨m, move, { settings := config, clock, stamp := rfl, alarm := ?_ }⟩
  intro body written
  cases alarm : body.waiting with
  | none => rfl
  | some due =>
    rcases keep body due written alarm with off | before
    · cases off
    · exact False.elim (same (written.trans before.symm))

theorem step_update {did} (record : Recorded cfg old s) (safe : WriterSafe s)
    (run : Http1.step aR aM cB hH kK cC s t = ok (did, next)) :
    ∃ m, Update aR cfg s next old (.step t did) m ∧ Recorded cfg m next := by
  have settled := run
  rw [Http1.step, time_max, bind_ok] at settled
  have tracks := (WriterSafe.settle (origin := WriterSafe.originOf { s with now := max s.now t }) aR aM cB hH kK cC settled
    (WriterSafe.watch (request := false) safe)).2.1
  cases did
  · obtain ⟨config, write, last⟩ := quiet aR aM cB hH kK cC run
    exact ⟨_, rfl, {
      settings := config.trans record.settings, clock := tracks.2.1.trans (congrArg (max · t) record.clock),
      stamp := last.trans record.stamp, alarm := write.symm ▸ record.alarm}⟩
  · exact progressed record tracks

end Http1Timeout
