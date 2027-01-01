import Http1Engine.CommandWait
import Http1Engine.StepActivity

open Aeneas Aeneas.Std Result fictionet_engine_http1
open fictionet_core (Time)
open Http1EngineLengthBody (Pushed)

set_option autoImplicit false

namespace Http1Timeout

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

/-- The more precise stop reserve allows two event places when no
unfinished body can need an error. The server pause is unchanged. -/
def CanStop (s : Engine) : Prop :=
  s.user.len.val + (match s.read with | .Body _ => 3 | _ => 2) ≤ USER.val ∧
  s.wire.len.val + (if s.connection.peer_ended && !(match s.write with | .Ended => true | _ => false)
    then 2 else 1) ≤ WIRE.val ∧
  (s.server = true → s.front = none → s.write ≠ .Ended →
    s.rules.errors = 0#usize ∧ (∀ w, s.write ≠ .Body w) ∧
      ∀ row, Oldest s row → row.received = false)

def Priority (cfg : Config) (last : U64) (s : Engine) : Prop :=
  CanStop s ∧ ∃ due : U64, Http1Spec.IdleAt (cfg.idle_timeout.map (·.val)) last.val due.val ∧
    due ≤ s.now

/-- Only a fitting nonempty fragment restarts the idle clock on arrival,
and an already enabled timeout goes first. Other stream events may
enable rules but their arrival alone is not activity. -/
def Admission (storage : core.convert.AsRef B (Slice U8)) (cfg : Config) (last : U64)
    (s : Engine) (ev : fictionet_interface_byte_stream.Event B) (fed : Engine) : Prop :=
  match ev with
  | .Data span =>
    ∃ len backing, fictionet_core.byte_stream.octets.Octets.len storage span = ok len ∧
      fictionet_core.byte_stream.octets.Octets.backing_len storage span = ok backing ∧
      if len ≤ cfg.stream_segment ∧ backing ≤ cfg.stream_backing then
        ∃ held : Held B, held.bytes = span ∧ held.at = 0#usize ∧
        ∃ origin, fed = { s with segment := some held, last_activity := origin } ∧
          (len = 0#usize ∨ Priority cfg last s → origin = last) ∧
          (len ≠ 0#usize → ¬ Priority cfg last s → origin = s.now)
      else fed = { s with below := .Failed, overrun := true }
  | .Ended e => fed = { s with below := match s.below with | .Open => .Ended e | other => other }
  | .ReadFailed _ | .WriteFailed _ | .Failed _ => fed = { s with below := .Failed }
  | .WriteFinished | .Closed => fed = s

variable (calls : Calls (Http1 B H K C HEAD LINES PENDING USER WIRE) B H K C)

/-- Follow the origin from one history entry to the next, recording
exactly the traffic seen along the way. -/
def Restart (s next : Engine) (last origin : U64) : Prop :=
  ∃ events, Pushed s.user next.user events ∧
    (Traffic s next events → origin = s.now) ∧ (¬ Traffic s next events → origin = last)

inductive Interval : Engine → U64 → Engine → U64 → Prop where
  | done {s final last origin} (stop : calls.advance s = ok (false, final))
      (law : Restart s final last origin) : Interval s last final origin
  | more {s mid final last stamp origin} (move : calls.advance s = ok (true, mid))
      (law : Restart s mid last stamp) (tail : Interval mid stamp final origin) :
      Interval s last final origin

def OriginChange (cfg : Config) (s next : Engine) (old m : Times) (a : Call B H) : Prop :=
  next.connection.live = true →
  match a with
  | .above t _ => (WritesMore s next → m.last = max old.now t.micros) ∧
      (¬ WritesMore s next → m.last = old.last)
  | .below t ev =>
    ∃ fed, Admission calls.storage cfg old.last { s with now := max old.now t.micros } ev fed ∧
      Interval calls fed fed.last_activity next m.last
  | .step t _ => Interval calls { s with now := max old.now t.micros } old.last next m.last
  | .giveBelow (some (.Write _)) => m.last = if s.server then old.now else old.last
  | _ => m.last = old.last

def IdleOrigin : Prop :=
  ∀ cfg opened turns s, Run calls cfg opened turns s →
    ∃ old, History calls.storage cfg opened turns s old ∧
      ∀ a next, Returned calls s a next →
        ∃ m, History calls.storage cfg opened ((s, a) :: turns) next m ∧
          OriginChange calls cfg s next old m a

end Http1Timeout
