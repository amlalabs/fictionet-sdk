import Http1Engine.Effect.Http1.TimeoutRequest
import Http1Engine.Effect.Http1.PortIntake
import Http1Engine.Effect.Http1.RetryRest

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

def Recorded (cfg : Config) (last : Time) (head : Option (U64 × Time)) (s : Engine) : Prop :=
  s.config = cfg ∧ s.last_activity = last ∧
  ∀ n sent, head = some (n, sent) → ∃ w, s.write = .Body w ∧ w.number = n ∧
    w.waiting = U64.checked_add sent cfg.continue_wait

variable {cfg : Config} {last : Time} {head : Option (U64 × Time)}

theorem Recorded.kept (record : Recorded cfg last head s) (frame : Unchanged s next) :
    Recorded cfg last head next := by
  rwa [Recorded, frame.1, frame.2.1, frame.2.2]

private theorem unpark (run : rules.Http1.unpark aR aM cB hH kK cC s = ok next) :
    Unchanged s next := by
  cases (unpark_iff aR aM cB hH kK cC _ _).mp run <;> subst next <;> exact ⟨rfl, rfl, rfl⟩

private theorem drain {ev} (run : Http1.give_above aR aM cB hH kK cC s = ok (ev, next)) :
    Unchanged s next := by
  unfold Http1.give_above at run
  obtain ⟨⟨item, q⟩, _, run⟩ := bind_eq_ok.mp run
  cases item with
  | none => ok_simp run; grind only [Unchanged]
  | some event =>
    cases event <;> ok_simp run
    case' EndMessage => split at run <;> ok_simp run
    all_goals grind only [Unchanged, → unpark]

private theorem drained {out} (run : Http1.give_below aR aM cB hH kK cC s = ok (out, next)) :
    next.config = s.config ∧ next.write = s.write ∧
      next.last_activity = (match out with
        | some (.Write _) => if s.server then s.now else s.last_activity
        | _ => s.last_activity) := by
  cases (give_down_iff aR aM cB hH kK cC _ _ _).mp run <;> subst next <;> subst out <;>
    exact ⟨rfl, rfl, rfl⟩

private theorem active {before after : Engine}
    (run : (driver).activity before = ok after) :
    after = { before with last_activity := before.now } :=
  (Result.ok_injective run).symm

open Http1EnginePortIntake

/-- The origins in the history determine the stored clock and the wait.
No timer field is a condition on a history. -/
theorem recorded (trace : Since driver cfg last head s) : Recorded cfg last head s := by
  induction trace with
  | opened made =>
    cases (http1_new_iff aR aM cB hH kK cC _ _ _ _ _ _).mp made with
    | unfit _ eq | noDecoder _ _ eq => cases eq
    | created =>
      rename_i eq fields
      cases Option.some.inj eq
      exact ⟨fields.config_eq, fields.last_activity_eq, by simp⟩
  | active run =>
    rw [active aR aM cB hH kK cC run]
    exact ⟨rfl, rfl, by simp⟩
  | serverWrite server sent =>
    obtain ⟨config, _, stamp⟩ := drained aR aM cB hH kK cC sent
    exact ⟨config, by simpa [server] using stamp, by simp⟩
  | request ready sent started =>
    obtain ⟨config, stamp, marked⟩ := request_clock aR aM cB hH kK cC ready sent started
    refine ⟨config, stamp, ?_⟩
    split
    · rename_i yes
      intro n atTime eq
      cases Option.some.inj eq
      exact ⟨_, started, rfl, marked yes⟩
    · simp
  | waiting sent run =>
    have started := begin_wait aR aM cB hH kK cC run
    rw [active aR aM cB hH kK cC sent] at started
    obtain ⟨w, body, number, due⟩ := started.body
    refine ⟨started.config, started.stamp, ?_⟩
    intro n atTime eq
    cases Option.some.inj eq
    exact ⟨_, body, number, due rfl⟩
  | more _ run ih =>
    rw [active aR aM cB hH kK cC run]
    exact ⟨ih.1, rfl, ih.2.2⟩
  | read _ run ih => exact ih.kept (drain aR aM cB hH kK cC run)
  | @write cfg last head before after output prior run ih =>
    obtain ⟨config, write, stamp⟩ := drained aR aM cB hH kK cC run
    rw [Recorded, config, write, stamp, ih.2.1]
    rcases output with _ | (_ | _ | _) <;>
    exact ⟨ih.1, rfl, ih.2.2⟩
  | rest _ run ih =>
    rw [rest_frame aR aM cB hH kK cC run]
    split <;> exact ih
  | refusedAbove _ run ih =>
    rw [(take_above_refused aR aM cB hH kK cC run).1]
    exact ih
  | refusedBelow _ run ih =>
    rw [(take_below_refused aR aM cB hH kK cC run).2]
    exact ih
  | quiet _ run ih => exact ih.kept (quiet aR aM cB hH kK cC run)

end Http1Timeout
