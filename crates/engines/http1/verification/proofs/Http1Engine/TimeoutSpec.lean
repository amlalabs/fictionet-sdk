import FictionetEngineHttp1
import Http1Properties.Timeouts
import Queue

/-! # The HTTP clock at the call boundary

An interval can be checked starting at opening or at the most recent
activity. For a client, sending a head means committing the request to
the output queue. Taking the bytes out later does not restart its wait.
The two observations inside a turn are the protocol's transport activity
and the opening of the request body after the head was committed. -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open fictionet_core (Time)

set_option autoImplicit false

namespace Http1Timeout

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

/-- Calls and the first rule of a step, so that a later rule cannot hide
an omitted timeout or supply an unrelated progress bit. -/
structure Calls (S B H K C : Type) where
  new : Time → Config → Bool → K → C → Result (Option S)
  above : S → Time → fictionet_engine_http1.Command B H →
    Result (core.result.Result Unit (CommandRefused B H) × S)
  below : S → Time → fictionet_interface_byte_stream.Event B →
    Result (core.result.Result Unit (fictionet_interface_byte_stream.Event B) × S)
  giveAbove : S → Result (Option (Event B) × S)
  giveBelow : S → Result (Option (fictionet_interface_byte_stream.Command B) × S)
  rest : S → Result (Option (fictionet_core.byte_stream.octets.Octets B) × S)
  activity : S → Result S
  beginBody : S → U64 → fictionet_proto_http1.http1.head.BodyKind → Bool → Bool → Result S
  wake : S → Result (Option Time)
  advance : S → Result (Bool × S)
  step : S → Time → Result (Bool × S)

variable (calls : Calls (Http1 B H K C HEAD LINES PENDING USER WIRE) B H K C)

/-- A trace since the idle clock started or the client sent a waiting head. -/
inductive Since : Config → Time → Option (U64 × Time) → Engine → Prop where
  | opened {t cfg server knowledge clock s}
      (made : calls.new t cfg server knowledge clock = ok (some s)) :
      Since cfg t none s
  | active {s next : Engine} (ran : calls.activity s = ok next) :
      Since s.config s.now none next
  | serverWrite {s next : Engine} {bytes} (server : s.server = true)
      (sent : calls.giveBelow s = ok (some (fictionet_interface_byte_stream.Command.Write bytes), next)) :
      Since s.config s.now none next
  | request {s next : Engine} {now head context method target version room kind wait body}
      (ready : s.write = .Ready)
      (sent : calls.above s now (.Request head context method target version room kind wait) =
        ok (.Ok (), next))
      (started : next.write = .Body body) :
      Since s.config (max s.now now) (if wait then some (body.number, max s.now now) else none) next
  | waiting {s active next : Engine} {number kind}
      (sent : calls.activity s = ok active)
      (started : calls.beginBody active number kind true true = ok next) :
      Since s.config s.now (some (number, s.now)) next
  | more {cfg last head s next} (prior : Since cfg last (some head) s)
      (ran : calls.activity s = ok next) :
      Since cfg s.now (some head) next
  | read {cfg last head s next event} (prior : Since cfg last head s)
      (ran : calls.giveAbove s = ok (event, next)) : Since cfg last head next
  | write {cfg last head s next output} (prior : Since cfg last head s)
      (ran : calls.giveBelow s = ok (output, next)) :
      Since cfg (match output with
        | some (.Write _) => if s.server then s.now else last
        | _ => last) head next
  | rest {cfg last head s next bytes} (prior : Since cfg last head s)
      (ran : calls.rest s = ok (bytes, next)) : Since cfg last head next
  | refusedAbove {cfg last head s next t cmd refusal} (prior : Since cfg last head s)
      (ran : calls.above s t cmd = ok (.Err refusal, next)) : Since cfg last head next
  | refusedBelow {cfg last head s next t ev refusal} (prior : Since cfg last head s)
      (ran : calls.below s t ev = ok (.Err refusal, next)) : Since cfg last head next
  | quiet {cfg last head s next t} (prior : Since cfg last head s)
      (ran : calls.step s t = ok (false, next)) : Since cfg last head next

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
  ∃ mid, calls.advance { s with now := max s.now now } = ok (true, mid) ∧ effect mid ∧
    ∀ did final, calls.step s now = ok (did, final) ↔
      did = true ∧ ∃ more, calls.step mid 0#u64 = ok (more, final)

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
    (IdleEnabled mid → First calls mid 0#u64 (Stopped mid)))

def WakesBy (s : Engine) (due : Time) : Prop :=
  ∃ t, calls.wake s = ok (some t) ∧ t ≤ due

/-- Both deadlines use the settings and the timestamps in the history.
The validity conditions are structural queue and index bounds. -/
def Timeouts : Prop :=
  ∀ cfg last head s, Since calls cfg last head s →
    s.connection.live = true → s.rules.pending.val + 2 ≤ Usize.max →
    (∃ events, QueueProofs.Holds s.user events) → (∃ writes, QueueProofs.Holds s.wire writes) →
    (∀ due : Time, Http1Spec.IdleAt (cfg.idle_timeout.map (·.val)) last.val due.val →
      IdleEnabled s → WakesBy calls s due ∧
        ∀ now, due ≤ now → s.below ≠ .Failed → IdleTurn s → Expire calls s now) ∧
    (∀ number sent (due : Time), head = some (number, sent) →
      Http1Spec.ContinueAt cfg.continue_wait.val sent.val due.val →
      Space s 4 → WakesBy calls s due ∧
        ∀ now, due ≤ now → s.below ≠ .Failed → First calls s now (Released s number))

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
  activity := rules.Http1.active aR aM cB hH kK cC
  beginBody := rules.Http1.start_request_body aR aM cB hH kK cC
  wake := rules.Http1.wake aR aM cB hH kK cC
  advance := rules.Http1.advance aR aM cB hH kK cC
  step := Http1.step aR aM cB hH kK cC

end Http1Timeout
