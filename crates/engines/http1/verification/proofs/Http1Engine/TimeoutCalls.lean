import FictionetEngineHttp1
import Http1Engine.Effect.Core.Octets

/-! # Histories of the public HTTP calls

A history has one entry per completed call. The two origins are instants
of those calls. They must also agree with what the implementation stored.
The run itself makes no assumption about either timer. -/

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
  storage : core.convert.AsRef B (Slice U8)
  wake : S → Result (Option Time)
  advance : S → Result (Bool × S)
  step : S → Time → Result (Bool × S)

variable (calls : Calls (Http1 B H K C HEAD LINES PENDING USER WIRE) B H K C)

/-- The public input or observation, including calls that return an item. -/
inductive Call (B H : Type) where
  | above (time : Time) (cmd : Command B H)
  | below (time : Time) (event : fictionet_interface_byte_stream.Event B)
  | refusedAbove (time : Time) (cmd : Command B H) (why : CommandRefused B H)
  | refusedBelow (time : Time) (event back : fictionet_interface_byte_stream.Event B)
  | step (time : Time) (did : Bool)
  | giveAbove (event : Option (Event B))
  | giveBelow (item : Option (fictionet_interface_byte_stream.Command B))
  | rest (item : Option (fictionet_core.byte_stream.octets.Octets B))

def Returned (s : Engine) (a : Call B H) (next : Engine) : Prop :=
  match a with
  | .above t cmd => calls.above s t cmd = ok (.Ok (), next)
  | .below t ev => calls.below s t ev = ok (.Ok (), next)
  | .refusedAbove t cmd why => calls.above s t cmd = ok (.Err why, next)
  | .refusedBelow t ev back => calls.below s t ev = ok (.Err back, next)
  | .step t did => calls.step s t = ok (did, next)
  | .giveAbove ev => calls.giveAbove s = ok (ev, next)
  | .giveBelow item => calls.giveBelow s = ok (item, next)
  | .rest item => calls.rest s = ok (item, next)

/-- Newest call first. Only the constructor and returned public calls
are premises, including both outcomes of a step. -/
inductive Run (cfg : Config) (opened : Time) :
    List (Engine × Call B H) → Engine → Prop where
  | start {server knowledge clock s}
      (made : calls.new opened cfg server knowledge clock = ok (some s)) : Run cfg opened [] s
  | more {turns s a next} (prior : Run cfg opened turns s) (ran : Returned calls s a next) :
      Run cfg opened ((s, a) :: turns) next

structure Times where
  now : U64
  last : U64
  head : Option (U64 × U64)

def initial (opened : Time) : Times := ⟨opened.micros, opened.micros, none⟩

/-- No pending origin means there can be no stored alarm. The sum can
be unrepresentable even though the request is still waiting. -/
def Alarm (cfg : Config) (head : Option (U64 × U64)) (writer : Write) : Prop :=
  match head with
  | none => ∀ body, writer = .Body body → body.waiting = none
  | some (number, sent) => ∃ body, writer = .Body body ∧ body.number = number ∧
      body.waiting = U64.checked_add sent cfg.continue_wait

structure Recorded (cfg : Config) (m : Times) (s : Engine) : Prop where
  settings : s.config = cfg
  clock : s.now = m.now
  stamp : s.last_activity = m.last
  alarm : Alarm cfg m.head s.write

/-- Once processing starts, the old interval can only continue or start
anew at the current call. The writer can keep or end an existing wait. -/
def Progress (s next : Engine) (old : Times) (t : Time) (m : Times) : Prop :=
  m.now = max old.now t.micros ∧ (m.last = old.last ∨ m.last = m.now) ∧
  ((next.write = s.write ∧ m.head = old.head) ∨ (next.write ≠ s.write ∧ m.head = none))

/-- A nonempty span within the configured bounds counts as soon as it
arrives, even if there is no complete message yet. A timeout that is
already due goes first. -/
def ArrivalDue (storage : core.convert.AsRef B (Slice U8)) (cfg : Config) (old : Times) (t : Time)
    (ev : fictionet_interface_byte_stream.Event B) : Prop :=
  ∃ span len backing, ev = .Data span ∧
    fictionet_core.byte_stream.octets.Octets.len storage span = ok len ∧
    fictionet_core.byte_stream.octets.Octets.backing_len storage span = ok backing ∧
    0#usize < len ∧ len ≤ cfg.stream_segment ∧ backing ≤ cfg.stream_backing ∧
    ∀ duration, cfg.idle_timeout = some duration →
      (max old.now t.micros).val < old.last.val + duration.val

/-- A committed request head starts its own wait. Sending the bytes to
the transport later cannot move this origin. -/
def Committed (s next : Engine) (cmd : Command B H) : Option (Bool × U64) :=
  match cmd, s.write, next.write with
  | .Request _ _ _ _ _ _ _ wait, .Ready, .Body body => some (wait, body.number)
  | _, _, _ => none

/-- A request without a new body still counts if it queued a head.
An invalid request that only queued a refusal leaves the interval alone. -/
def RequestActivity (s next : Engine) (cmd : Command B H) (old m : Times) : Prop :=
  match cmd with
  | .Request .. =>
      m.last = if next.front.isSome = s.front.isSome ∧ next.wire.len = s.wire.len then old.last else m.now
  | _ => True

def Update (storage : core.convert.AsRef B (Slice U8)) (cfg : Config) (s next : Engine)
    (old : Times) (a : Call B H) (m : Times) : Prop :=
  match a with
  | .above t cmd =>
    match Committed s next cmd with
    | some (wait, n) =>
      let now := max old.now t.micros
      m = ⟨now, now, if wait then some (n, now) else none⟩
    | none => Progress s next old t m ∧ RequestActivity s next cmd old m
  | .below t ev => Progress s next old t m ∧
      (ArrivalDue storage cfg old t ev → m.last = max old.now t.micros)
  | .step t true => Progress s next old t m
  | .step t false => m = { old with now := max old.now t.micros }
  | .giveBelow (some (.Write _)) => m = { old with last := if s.server then old.now else old.last }
  | .giveBelow _ | .giveAbove _ | .rest _ | .refusedAbove .. | .refusedBelow .. => m = old

/-- A certificate for the very same call sequence, with an origin for
each clock at every prefix. All the clock checks are conclusions. -/
inductive History (storage : core.convert.AsRef B (Slice U8)) (cfg : Config) (opened : Time) :
    List (Engine × Call B H) → Engine → Times → Prop where
  | start {s} (record : Recorded cfg (initial opened) s) : History storage cfg opened [] s (initial opened)
  | more {turns s old a next m} (prior : History storage cfg opened turns s old)
      (change : Update storage cfg s next old a m) (record : Recorded cfg m next) :
      History storage cfg opened ((s, a) :: turns) next m

end Http1Timeout
