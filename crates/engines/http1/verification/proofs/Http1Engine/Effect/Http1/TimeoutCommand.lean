import Http1Engine.Effect.Http1.TimeoutTurn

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

variable {cfg : Config} {old : Times} {t : Time} {cmd : Command B H}

private def launch (w : Write) (command : Command B H) : Bool :=
  match command, w with
  | .Request .., .Ready => true
  | _, _ => false

private theorem observed_command (safe : WriterSafe s)
    (run : Http1.take_above aR aM cB hH kK cC s t cmd = ok (.Ok (), next)) :
    Tracks (WriterSafe.originOf { s with now := max s.now t.micros } (launch s.write cmd)) next := by
  unfold Http1.take_above at run
  obtain ⟨space, _, run⟩ := bind_eq_ok.mp run
  cases space
  · simp at run
  obtain ⟨short, _, run⟩ := bind_eq_ok.mp run
  cases short
  case some => simp at run
  rw [time_max, bind_ok] at run
  obtain ⟨_, commanded, same⟩ := bind_eq_ok.mp run
  cases Result.ok_injective same
  refine (WriterSafe.command aR aM cB hH kK cC rfl commanded ?_
    (WriterSafe.watch (request := launch s.write cmd) safe)).2.1
  cases cmd <;> simp [WriterSafe.MayStart, WriterSafe.originOf]
  intro ready
  simp [launch, ready]

private theorem no_start (noneYet : Committed s next cmd = none) {body}
    (written : next.write = .Body body) : launch s.write cmd = false := by
  cases cmd <;> simp [launch]
  cases w : s.write <;> simp [w, written, Committed] at noneYet ⊢

theorem command_update (record : Recorded cfg old s) (safe : WriterSafe s)
    (run : Http1.take_above aR aM cB hH kK cC s t cmd = ok (.Ok (), next)) :
    ∃ m, Update aR cfg s next old (.above t cmd) m ∧ Recorded cfg m next := by
  obtain ⟨settings, clock, stamp, keep⟩ := observed_command aR aM cB hH kK cC safe run
  simp only [Update]
  cases start : Committed s next cmd with
  | none =>
    have tracking : Tracks (WriterSafe.originOf { s with now := max s.now t.micros } false) next := by
      refine ⟨settings, clock, stamp, And.intro ?_ nofun⟩
      intro body due written alarm
      have same := keep.1 body due written alarm
      rw [WriterSafe.originOf, no_start start written] at same
      exact same
    obtain ⟨m, progress, stored⟩ := progressed record tracking
    refine ⟨m, ⟨progress, ?_⟩, stored⟩
    cases cmd <;> simp only [RequestActivity]
    have stamped := (request_clock aR aM cB hH kK cC run).1
    simpa only [stored.stamp, record.stamp, record.clock, progress.1] using stamped
  | some pair =>
    obtain ⟨wait, n⟩ := pair
    unfold Committed at start
    split at start
    all_goals try contradiction
    rename_i w ready body
    cases Option.some.inj start
    obtain ⟨_, sent, alarm⟩ := (request_clock aR aM cB hH kK cC run).2 ready w body
    simp only [WriterSafe.originOf, record.settings, record.clock] at settings clock sent alarm
    refine ⟨_, rfl, { settings, clock, stamp := sent, alarm := ?_ }⟩
    cases wait
    · intro other eq
      cases Write.Body.inj (eq.symm.trans body)
      exact alarm
    · exact ⟨w, body, rfl, alarm⟩

end Http1Timeout
