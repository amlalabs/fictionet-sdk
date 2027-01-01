import Millis
import Http1Engine.Effect.Http1.TimeoutDeadline

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineRuns
open Http1EngineLengthBody (bind_eq_ok)
open fictionet_core (Time)

set_option autoImplicit false

namespace Http1Timeout

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable {s : Http1 B H K C HEAD LINES PENDING USER WIRE}

/-- A client with no incoming message or immediate work can sleep until
the earlier of the two alarms. -/
structure QuietClient (s : Engine) : Prop where
  live : s.connection.live = true
  client : s.server = false
  read : s.read = .Head
  below : s.below = .Open
  segment : s.segment = none
  budget : s.rules.pending.val + 2 ≤ Usize.max
  room : Space s 4
  tick : writeTickDue s.now s.write = false

private theorem quiet_read (h : QuietClient s) :
    rules.Http1.readable aR aM cB hH kK cC s = ok false := by
  obtain ⟨b, read⟩ := wake_readable aR aM cB hH kK cC s h.budget
  have value : b = false := by
    simp only [rules.Http1.readable] at read
    obtain ⟨room, _, read⟩ := bind_eq_ok.mp read
    cases room <;> simp [h.read, rules.Http1.message_ready, h.segment, rules.Http1.end_ready, h.below] at read
    all_goals exact read
  rwa [value] at read

theorem no_idle (off : s.config.idle_timeout = none) :
    rules.Http1.idle_deadline aR aM cB hH kK cC s = ok none := by
  simp [rules.Http1.idle_deadline, off]

def writeAlarm : Write → Option U64
  | .Body w => w.waiting
  | _ => none

def earliest (wait idle : Option U64) : Option U64 :=
  match wait, idle with
  | none, _ => idle
  | some t, none => some t
  | some t, some u => if t ≤ u then some t else some u

theorem wake_client {idle : Option U64} (h : QuietClient s)
    (configured : rules.Http1.idle_deadline aR aM cB hH kK cC s = ok idle)
    (early : ∀ t, idle = some t → s.now < t) :
    rules.Http1.wake aR aM cB hH kK cC s = ok ((earliest (writeAlarm s.write) idle).map Machines.moment) := by
  have room := (regular_room aR aM cB hH kK cC).mpr h.room
  have noTimeout : rules.Http1.timed_out aR aM cB hH kK cC s = ok false := by
    rw [rules.Http1.timed_out, configured, bind_ok]
    cases idle
    · rfl
    · exact ite_eq_right (not_le.mpr (early _ rfl))
  have own := (own_work_iff aR aM cB hH kK cC s none).mpr
    (.timeoutChecked room h.tick (by simp [h.client]) false noTimeout rfl)
  have disabled : rules.Http1.enabled aR aM cB hH kK cC s = ok false := by
    simp only [rules.Http1.enabled, h.live, h.below, ↓reduceIte, bind_ok, uncurry_apply_pair, Bool.false_eq_true]
    rw [← h.below, own, bind_ok, quiet_read aR aM cB hH kK cC h]
    simp [core.option.Option.is_some]
  rw [rules.Http1.wake, disabled, bind_ok]
  simp only [h.live, Bool.false_eq_true, ↓reduceIte]
  cases write : s.write with
  | Ready | Ended =>
    simp only [bind_ok, uncurry_apply_pair]
    rw [← write, configured, bind_ok, write]
    cases idle <;> simp [Machines.from_micros_eq, earliest, writeAlarm]
  | Body w =>
    simp only [room, bind_ok, ↓reduceIte, uncurry_apply_pair]
    rw [← write, configured, bind_ok, write]
    cases hw : w.waiting <;> cases idle <;> simp [Machines.from_micros_eq, earliest, writeAlarm, hw]
    split <;> simp

end Http1Timeout
