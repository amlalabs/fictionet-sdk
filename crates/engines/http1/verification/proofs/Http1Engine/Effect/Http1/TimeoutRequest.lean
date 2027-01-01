import Http1Engine.Effect.Http1.TimeoutQuiet
import Http1Engine.Effect.Http1.RetryWriterCommand
import Http1Engine.Effect.Timeout.Space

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

def NoOutput (s next : Engine) : Prop :=
  next.front.isSome = s.front.isSome ∧ next.wire.len = s.wire.len

theorem encoded {head line room kind wait ctx out}
    (run : rules.Http1.encode_request aR aM cB hH kK cC s head line room kind wait ctx =
      ok (out, next)) :
    next.now = s.now ∧ Unchanged s next ∧ NoOutput s next := by
  cases (encode_request_iff aR aM cB hH kK cC _ _ _ _ _ _ _ _).mp run <;> grind only [NoOutput, Unchanged]

theorem inserted {n h answer}
    (run : rules.Http1.insert aR aM cB hH kK cC s n h = ok (answer, next)) :
    next.now = s.now ∧ Unchanged s next ∧ NoOutput s next := by
  cases (http1_insert_iff aR aM cB hH kK cC _ _ _ _ _).mp run <;> subst next <;> simp [Unchanged, NoOutput]

private theorem sent_frame {w} (run : rules.Http1.send aR aM cB hH kK cC s w = ok next) :
    Unchanged s next ∧ (s.wire.len.val < WIRE.val → ¬ NoOutput s next) := by
  cases (send_iff aR aM cB hH kK cC _ _ _).mp run <;> subst next
  case front empty _ => simp [Unchanged, NoOutput, empty]
  case overrun =>
    rename_i full
    have filled := (Http1EngineLengthBody.push_ok _ _ _ full).resolve_right (by simp)
    exact ⟨by simp [Unchanged], fun room => absurd room (by have := filled.1; omega)⟩
  case queued =>
    rename_i q pushed
    have more := Http1EngineLengthBody.push_ok s.wire w _ pushed
    have added := (more.resolve_left (by simp)).2.2
    have changed : q.len ≠ s.wire.len := by
      intro eq
      have grows := added.len
      rw [eq] at grows
      simp at grows
    simp [Unchanged, NoOutput, changed]

private theorem emit_frame {ev} (run : rules.Http1.emit aR aM cB hH kK cC s ev = ok next) :
    Unchanged s next ∧ NoOutput s next := by
  cases (emit_iff aR aM cB hH kK cC _ _ _).mp run <;> subst next <;> simp [Unchanged, NoOutput]

structure BodyStarted (s next : Engine) (number : U64) (wait : Bool) : Prop where
  config : next.config = s.config
  stamp : next.last_activity = s.last_activity
  output : NoOutput s next
  body : ∃ w, next.write = .Body w ∧ w.number = number ∧
    (w.waiting = if wait then U64.checked_add s.now s.config.continue_wait else none)

theorem begin_wait {number kind wait expects}
    (run : rules.Http1.start_request_body aR aM cB hH kK cC s number kind wait expects = ok next) :
    BodyStarted s next number wait := by
  cases (start_request_body_iff aR aM cB hH kK cC _ _ _ _ _ _).mp run with
  | wait yes _ later w fields eq =>
    subst next
    refine { config := rfl, stamp := rfl, output := ⟨rfl, rfl⟩, body := ?_ }
    exact ⟨w, rfl, fields.number_eq, by
      rw [yes]
      exact fields.waiting_eq.trans (Result.ok_injective later).symm⟩
  | noWait off w fields eq =>
    subst next
    refine { config := rfl, stamp := rfl, output := ⟨rfl, rfl⟩, body := ?_ }
    exact ⟨w, rfl, fields.number_eq, by rw [off]; exact fields.waiting_eq⟩

private def Sent (s next : Engine) (wait : Bool) : Prop :=
  next.last_activity = (if next.front.isSome = s.front.isSome ∧
    next.wire.len = s.wire.len then s.last_activity else s.now) ∧
  (s.write = .Ready → ∀ w, next.write = .Body w →
    next.config = s.config ∧ next.last_activity = s.now ∧
    (w.waiting = if wait then U64.checked_add s.now s.config.continue_wait else none))

private theorem request_sent {head line room kind wait ctx done}
    (space : s.wire.len.val < WIRE.val)
    (run : rules.Http1.client_request aR aM cB hH kK cC s head line room kind wait ctx =
      ok (done, next)) : Sent s next wait := by
  cases (client_request_iff aR aM cB hH kK cC _ _ _ _ _ _ _ _).mp run
  case sent =>
    rename_i active start send eq
    rw [active_eq, ok.injEq] at active
    split at start <;>
      grind only [Sent, NoOutput, Unchanged, → encoded, → inserted, → sent_frame, → begin_wait, cases BodyStarted, ok.injEq]
  all_goals grind only [Sent, NoOutput, Unchanged, → encoded, → inserted]

private theorem dispatch_sent {head context method target version room kind wait done}
    (space : s.wire.len.val < WIRE.val)
    (run : CommandStepRun aR aM cB hH kK cC s next
      (.Request head context method target version room kind wait) done) :
    Sent s next wait := by
  cases run <;> grind only [→ request_sent]

private theorem command_sent {head context method target version room kind wait}
    (space : s.connection.live = true → s.wire.len.val < WIRE.val)
    (run : rules.Http1.command aR aM cB hH kK cC s
      (.Request head context method target version room kind wait) = ok next) :
    Sent s next wait := by
  cases (command_iff aR aM cB hH kK cC _ _ _).mp run <;>
    grind only [Sent, NoOutput, Unchanged, → dispatch_sent, → emit_frame]

theorem time_max (s : Engine) (t : fictionet_core.Time) :
    rules.Http1.time aR aM cB hH kK cC s t = ok { s with now := max s.now t.micros } := by
  rw [http1_time_eq]
  split
  · rename_i later
    rw [max_eq_right (le_of_lt later)]
  · rename_i early
    rw [max_eq_left (le_of_not_gt early)]

theorem request_clock {head context method target version room kind wait now}
    (run : Http1.take_above aR aM cB hH kK cC s now
      (.Request head context method target version room kind wait) = ok (.Ok (), next)) :
    Sent { s with now := max s.now now.micros } next wait := by
  obtain ⟨room, _, time, commanded⟩ :=
    Http1EngineOverPipe.take_above_readback aR aM cB hH kK cC _ _ _ _ run
  cases Result.ok_injective ((time_max ..).symm.trans time)
  refine command_sent aR aM cB hH kK cC (fun live => ?_) commanded
  have := (command_space (s := s) aR aM cB hH kK cC live room).2
  dsimp only
  omega

end Http1Timeout
