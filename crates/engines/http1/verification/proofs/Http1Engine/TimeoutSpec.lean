import Millis
import Http1Engine.TimeoutCalls
import Http1Properties.Timeouts
import Queue

/-! # The configured deadlines and their effects on a public run -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open fictionet_core (Time)

set_option autoImplicit false

namespace Http1Timeout

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable (calls : Calls (Http1 B H K C HEAD LINES PENDING USER WIRE) B H K C)

/-- Reserving three application events covers the largest rule. A normal
rule reserves four queued writes. Stopping needs just the controls owed. -/
def Space (s : Engine) (writes : Nat) : Prop :=
  s.user.len.val + 3 ≤ USER.val ∧ s.wire.len.val + writes ≤ WIRE.val

def Oldest (s : Engine) (row : connection.Info) : Prop :=
  s.rules.pending ≠ 0#usize ∧ s.rules.start < PENDING ∧
    s.rules.rows.val[s.rules.start.val]? = some row

/-- Queued output and the wait after a half-close have a deadline even
when a later request needs an error response. Without queued output a
server can pause while its application supplies a head or body. -/
def IdleEnabled (s : Engine) : Prop :=
  Space s (if s.connection.peer_ended && !(match s.write with | .Ended => true | _ => false)
    then 2 else 1) ∧
  (s.server = true → s.front = none → s.write ≠ .Ended →
    s.rules.errors = 0#usize ∧ (∀ w, s.write ≠ .Body w) ∧
      ∀ row, Oldest s row → row.received = false)

/-- An immediate automatic response or server shutdown takes priority.
A transport failure supersedes both timers. -/
def IdleTurn (s : Engine) : Prop :=
  Space s 4 → s.server = true → s.write = .Ready →
    (∀ row, Oldest s row → row.error = none ∧ row.expect.continue_due = false) ∧
    ((∀ row, ¬ Oldest s row) → s.connection.peer_ended = false ∧ s.read ≠ .Discard)

/-- Step takes this rule first, then runs the rest of the turn at the
same clock. The first rule must return even if subsequent caller code
does not. Every completed step must report progress. -/
def First (s : Engine) (now : Time) (effect : Engine → Prop) : Prop :=
  ∃ mid, calls.advance { s with now := max s.now now.micros } = ok (true, mid) ∧ effect mid ∧
    ∀ did final, calls.step s now = ok (did, final) ↔
      did = true ∧ ∃ more, calls.step mid (Machines.moment 0#u64) = ok (more, final)

/-- The application receives the release after its older events. -/
def Released (s : Engine) (number : U64) (mid : Engine) : Prop :=
  (∃ w, s.write = .Body w ∧ w.number = number ∧
    mid.write = .Body { w with waiting := none }) ∧
  ∃ events, QueueProofs.Holds s.user events ∧
    QueueProofs.Holds mid.user (events ++ [.BodyMayProceed number])

/-- End the sending direction. If it was already ended, or the peer
has ended its direction, close the connection too. -/
def Stopped (s mid : Engine) : Prop :=
  mid.write = .Ended ∧
    (s.write = .Ended ∨ s.connection.peer_ended = true → mid.connection.live = false) ∧
    (s.write ≠ .Ended → s.connection.peer_ended = false →
      mid.front = some .Finish ∨
        ∃ ws, QueueProofs.Holds s.wire ws ∧ QueueProofs.Holds mid.wire (ws ++ [.Finish]))

/-- If both times have passed, release the body first and then stop in
the same step if the release left room. -/
def Expire (s : Engine) (now : Time) : Prop :=
  First calls s now (Stopped s) ∨
  First calls s now (fun mid => (∃ n, Released s n mid) ∧
    (IdleEnabled mid → First calls mid (Machines.moment 0#u64) (Stopped mid)))

def WakesBy (s : Engine) (due : U64) : Prop :=
  ∃ t, calls.wake s = ok (some t) ∧ t.micros ≤ due

/-- Both deadlines use the settings and the timestamps in the history. -/
def Deadlines (cfg : Config) (last : U64) (head : Option (U64 × U64)) (s : Engine) : Prop :=
  s.connection.live = true →
    (∀ due : U64, Http1Spec.IdleAt (cfg.idle_timeout.map (·.val)) last.val due.val →
      IdleEnabled s → WakesBy calls s due ∧
        ∀ now, due ≤ now.micros → s.below ≠ .Failed → IdleTurn s → Expire calls s now) ∧
    (∀ number sent (due : U64), head = some (number, sent) →
      Http1Spec.ContinueAt cfg.continue_wait.val sent.val due.val →
      Space s 4 → WakesBy calls s due ∧
        ∀ now, due ≤ now.micros → s.below ≠ .Failed → First calls s now (Released s number))

/-- Every run admits a clock history. The two interval guarantees apply
at every prefix because every prefix is itself a run. -/
def Timeouts : Prop :=
  ∀ cfg opened turns s, Run calls cfg opened turns s →
    ∃ m, History calls.storage cfg opened turns s m ∧ Deadlines calls cfg m.last m.head s

def native (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
    (cB : core.clone.Clone B) (hH : fields.Head H)
    (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C) :
    Calls (Http1 B H K C HEAD LINES PENDING USER WIRE) B H K C where
  new := Http1.new HEAD LINES PENDING USER WIRE aR aM cB hH kK cC
  above := Http1.take_above aR aM cB hH kK cC
  below := Http1.take_below aR aM cB hH kK cC
  giveAbove := Http1.give_above aR aM cB hH kK cC
  giveBelow := Http1.give_below aR aM cB hH kK cC
  rest := Http1.rest aR aM cB hH kK cC
  storage := aR
  wake := rules.Http1.wake aR aM cB hH kK cC
  advance := rules.Http1.advance aR aM cB hH kK cC
  step := Http1.step aR aM cB hH kK cC

end Http1Timeout
