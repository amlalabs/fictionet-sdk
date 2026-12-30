import Http1Engine.Effect.Http1.TimeoutQuiet
import Http1Engine.Effect.Http1.RetryWriterCommand

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineRuns
open Http1EngineLengthBody (bind_eq_ok)

set_option autoImplicit false

namespace Http1Timeout

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable {s next : Http1 B H K C HEAD LINES PENDING USER WIRE}

private theorem encoded {head line room kind wait ctx out}
    (run : rules.Http1.encode_request aR aM cB hH kK cC s head line room kind wait ctx =
      ok (out, next)) :
    next.now = s.now ∧ next.config = s.config ∧ next.write = s.write := by
  cases (encode_request_iff aR aM cB hH kK cC _ _ _ _ _ _ _ _).mp run <;> grind only

private theorem inserted {n h answer}
    (run : rules.Http1.insert aR aM cB hH kK cC s n h = ok (answer, next)) :
    next.now = s.now ∧ next.config = s.config ∧ next.write = s.write := by
  cases (http1_insert_iff aR aM cB hH kK cC _ _ _ _ _).mp run <;> subst next <;> exact ⟨rfl, rfl, rfl⟩

theorem sent_frame {w} (run : rules.Http1.send aR aM cB hH kK cC s w = ok next) :
    Unchanged s next := by
  cases (send_iff aR aM cB hH kK cC _ _ _).mp run <;> subst next <;> exact ⟨rfl, rfl, rfl⟩

theorem emit_frame {ev} (run : rules.Http1.emit aR aM cB hH kK cC s ev = ok next) :
    Unchanged s next := by
  cases (emit_iff aR aM cB hH kK cC _ _ _).mp run <;> subst next <;> exact ⟨rfl, rfl, rfl⟩

structure BodyStarted (s next : Engine) (number : U64) (wait : Bool) : Prop where
  config : next.config = s.config
  stamp : next.last_activity = s.last_activity
  body : ∃ w, next.write = .Body w ∧ w.number = number ∧
    (w.waiting = if wait then U64.checked_add s.now s.config.continue_wait else none)

theorem begin_wait {number kind wait expects}
    (run : rules.Http1.start_request_body aR aM cB hH kK cC s number kind wait expects = ok next) :
    BodyStarted s next number wait := by
  cases (start_request_body_iff aR aM cB hH kK cC _ _ _ _ _ _).mp run with
  | wait yes _ later w fields eq =>
    subst next
    refine { config := rfl, stamp := rfl, body := ?_ }
    exact ⟨w, rfl, fields.number_eq, by
      rw [yes]
      exact fields.waiting_eq.trans (Result.ok_injective later).symm⟩
  | noWait off w fields eq =>
    subst next
    refine { config := rfl, stamp := rfl, body := ?_ }
    exact ⟨w, rfl, fields.number_eq, by rw [off]; exact fields.waiting_eq⟩

private def Sent (s next : Engine) (wait : Bool) : Prop :=
  s.write = .Ready → ∀ w, next.write = .Body w →
    next.config = s.config ∧ next.last_activity = s.now ∧
    (w.waiting = if wait then U64.checked_add s.now s.config.continue_wait else none)

private theorem request_sent {head line room kind wait ctx done}
    (run : rules.Http1.client_request aR aM cB hH kK cC s head line room kind wait ctx =
      ok (done, next)) : Sent s next wait := by
  cases (client_request_iff aR aM cB hH kK cC _ _ _ _ _ _ _ _).mp run
  case sent =>
    rename_i active start send eq
    rw [active_eq, ok.injEq] at active
    split at start <;>
      grind only [Sent, → encoded, → inserted, → sent_frame, → begin_wait, cases BodyStarted, Unchanged, ok.injEq]
  all_goals grind only [Sent, → encoded, → inserted]

private theorem dispatch_sent {head context method target version room kind wait done}
    (run : CommandStepRun aR aM cB hH kK cC s next
      (.Request head context method target version room kind wait) done) :
    Sent s next wait := by
  cases run <;> grind only [→ request_sent]

private theorem command_sent {head context method target version room kind wait}
    (run : rules.Http1.command aR aM cB hH kK cC s
      (.Request head context method target version room kind wait) = ok next) :
    Sent s next wait := by
  cases (command_iff aR aM cB hH kK cC _ _ _).mp run <;>
    grind only [Sent, → dispatch_sent, → emit_frame, Unchanged]

theorem request_clock {head context method target version room kind wait now w}
    (ready : s.write = .Ready)
    (run : Http1.take_above aR aM cB hH kK cC s now
      (.Request head context method target version room kind wait) = ok (.Ok (), next))
    (body : next.write = .Body w) :
    next.config = s.config ∧ next.last_activity = max s.now now ∧
      (w.waiting = if wait then U64.checked_add (max s.now now) s.config.continue_wait else none) := by
  unfold Http1.take_above at run
  obtain ⟨space, _, run⟩ := bind_eq_ok.mp run
  cases space
  · simp at run
  obtain ⟨short, _, run⟩ := bind_eq_ok.mp run
  cases short
  case some => simp at run
  obtain ⟨_, time, run⟩ := bind_eq_ok.mp run
  obtain ⟨_, commanded, same⟩ := bind_eq_ok.mp run
  cases Result.ok_injective same
  rw [http1_time_eq, ok.injEq] at time
  subst_vars
  split at commanded
  · rename_i later
    rw [max_eq_right (le_of_lt later)]
    exact command_sent aR aM cB hH kK cC commanded ready w body
  · rename_i early
    rw [max_eq_left (le_of_not_gt early)]
    exact command_sent aR aM cB hH kK cC commanded ready w body

end Http1Timeout
