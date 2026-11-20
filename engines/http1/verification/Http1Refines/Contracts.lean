import Http1Refines.Rel

/-!
# Contracts: what each part of the translated engine owes

One `Prop` for each function the assembly (`Http1Refines.Assemble`) reads,
and one for each branch of `rules::Http1::advance`. A unit proves its
function meets its contract, with the contracts of the functions it calls as
hypotheses. The assembly discharges them with `exact`. A theorem over a
contract is not counted until the contract is proved.

Every contract is over the relation `Rel W X` for any world `W` and any codec
side `X`. A unit that needs a law of the world or the codec states it as a
hypothesis of its theorem and names it on the ledger; the codec units
discharge the codec's.

The contracts of the two steps, the two sources, the rooms, the held outputs
and the wake are in the shape of the machine (`Http1Machine.spec`):

| Function | Contract | Machine |
|---|---|---|
| `rules::Http1::time` | `Contract.Time` | `timed` |
| `rules::Http1::take_below` | `Contract.TakeBelow` | `Take` |
| `Http1::settle` | `Contract.Settle` | `Settles` |
| `rules::Http1::advance` | `Contract.Advance` | `Step` |
| `rules::Http1::enabled` | `Contract.Enabled` | `Enabled` |
| `rules::Http1::room` | `Contract.Room` | `Room` |
| `rules::Http1::command` | `Contract.Command` | `Commands` |
| `rules::Http1::takes_command`, `room_above` | `Contract.TakesCommand`, `Contract.RoomAbove` | `TakesCommand` |
| `rules::Http1::room_below` | `Contract.RoomBelow` | `RoomBelow` |
| `rules::Http1::wake` | `Contract.Wake` | `wake` |
| `rules::Http1::holds_up`, `holds_down` | `Contract.HoldsUp`, `Contract.HoldsDown` | the outlets' `holds` |
| `Source<Up<Event>>::next` | `Contract.GiveUp` | `upOut` |
| `rules::Http1::give_down` | `Contract.GiveDown` | `downOut` |
| `Http1::new` | `Contract.New` | `start` |

The branches of `advance`, one for each kind of work (`Work`):

| Function | Contract | Work |
|---|---|---|
| `rules::Http1::release_segment` on a connection that is not HTTP | `Contract.Release` | `.release` |
| `rules::Http1::transport_failed` | `Contract.TransportFailed` | `.failed` |
| `rules::Http1::drive` | `Contract.Drive` | `.tick`, `.drive` |
| `rules::Http1::receive` | `Contract.Receive` | `.read` |

Three contracts are about the machine alone: `Contract.Ends` (enabled work
runs out), `Contract.WakeLater` (a wake that is set while nothing is enabled
is in the future) and `Contract.Clock` (no work and no command moves the
clock back).
-/

namespace Http1Machine

open Machines Aeneas Aeneas.Std Result
open fictionet_engine_http1

set_option autoImplicit false

namespace Contract

variable {B H K C ε : Type} {HEAD LINES : Usize}
variable (W : World B H K C) (X : Codec K C ε HEAD LINES) (PENDING USER WIRE : Usize)

/-! ## The clock -/

/-- `rules::Http1::time`: the clock reaches the caller's time. -/
def Time : Prop :=
  ∀ (s : Engine B H K C HEAD LINES PENDING USER WIRE) (a : Conn ε) (now : fictionet_core.Time),
    Rel W X s a →
    ∃ s', rules.Http1.time W.asRef W.asMut W.clone W.head W.knowledge W.clock s now = ok s' ∧
      Rel W X s' (timed a now)

/-! ## From below -/

/-- `rules::Http1::room_below`. -/
def RoomBelow : Prop :=
  ∀ (s : Engine B H K C HEAD LINES PENDING USER WIRE) (a : Conn ε), Rel W X s a →
    ∃ r, rules.Http1.room_below W.asRef W.asMut W.clone W.head W.knowledge W.clock s = ok r ∧
      (r = true ↔ Http1Machine.RoomBelow a)

/-- `rules::Http1::take_below`: the engine keeps what the stream gave. -/
def TakeBelow : Prop :=
  ∀ (s : Engine B H K C HEAD LINES PENDING USER WIRE) (a : Conn ε)
    (event : fictionet_core.byte_stream.service.Event B),
    Rel W X s a → Http1Machine.RoomBelow a →
    ∃ s', rules.Http1.take_below W.asRef W.asMut W.clone W.head W.knowledge W.clock s event =
        ok s' ∧
      Rel W X s' (Take a.setup a (eventOf W event))

/-! ## The engine's own work -/

/-- `rules::Http1::room`: free places in the two queues. -/
def Room : Prop :=
  ∀ (s : Engine B H K C HEAD LINES PENDING USER WIRE) (a : Conn ε) (user wire : Usize),
    Rel W X s a →
    ∃ r, rules.Http1.room W.asRef W.asMut W.clone W.head W.knowledge W.clock s user wire = ok r ∧
      (r = true ↔ Http1Machine.Room a.setup a user.val wire.val)

/-- `rules::Http1::enabled`. -/
def Enabled : Prop :=
  ∀ (s : Engine B H K C HEAD LINES PENDING USER WIRE) (a : Conn ε), Rel W X s a →
    ∃ r, rules.Http1.enabled W.asRef W.asMut W.clone W.head W.knowledge W.clock s = ok r ∧
      (r = true ↔ Http1Machine.Enabled a.setup a)

/-- `rules::Http1::advance`: one piece of enabled work, or nothing when none
is enabled. -/
def Advance : Prop :=
  ∀ (s : Engine B H K C HEAD LINES PENDING USER WIRE) (a : Conn ε), Rel W X s a →
    Fits a.setup a →
    ∃ did s', rules.Http1.advance W.asRef W.asMut W.clone W.head W.knowledge W.clock s =
        ok (did, s') ∧
      ((did = true ∧ ∃ a', Step a.setup a a' ∧ Rel W X s' a') ∨
       (did = false ∧ ¬ Http1Machine.Enabled a.setup a ∧ Rel W X s' a))

/-- Enabled work runs out: no state within its capacity starts an endless
run of steps. About the machine alone. -/
def Ends (ε : Type) : Prop :=
  ∀ a : Conn ε, Acc (fun a' a : Conn ε => Fits a.setup a ∧ Step a.setup a a') a

/-- `Http1::settle`: everything that is enabled with room, until nothing
is. The flag says whether it did anything. -/
def Settle : Prop :=
  ∀ (s : Engine B H K C HEAD LINES PENDING USER WIRE) (a : Conn ε), Rel W X s a →
    Fits a.setup a →
    ∃ did s' a', Http1.settle W.asRef W.asMut W.clone W.head W.knowledge W.clock s =
        ok (did, s') ∧ Rel W X s' a' ∧
      ((did = true ∧ Http1Machine.Enabled a.setup a ∧ Settles a.setup a a') ∨
       (did = false ∧ ¬ Http1Machine.Enabled a.setup a ∧ a' = a))

/-! ### The branches of `advance` -/

/-- `rules::Http1::release_segment(true)` on a connection that is no longer
HTTP and was not handed over. -/
def Release : Prop :=
  ∀ (s : Engine B H K C HEAD LINES PENDING USER WIRE) (a : Conn ε), Rel W X s a →
    a.core.live = false → a.core.handoff = none →
    ∃ did s', rules.Http1.release_segment W.asRef W.asMut W.clone W.head W.knowledge W.clock s
        true = ok (did, s') ∧
      ((did = true ∧ Releasable a ∧ Rel W X s' (released a)) ∨
       (did = false ∧ ¬ Releasable a ∧ Rel W X s' a))

/-- `rules::Http1::transport_failed`, with room for its events. -/
def TransportFailed : Prop :=
  ∀ (s : Engine B H K C HEAD LINES PENDING USER WIRE) (a : Conn ε), Rel W X s a →
    Fits a.setup a → Guard a.setup a .failed →
    ∃ s' a', rules.Http1.transport_failed W.asRef W.asMut W.clone W.head W.knowledge W.clock s =
        ok s' ∧ Does a.setup a .failed a' ∧ Fits a.setup a' ∧ Rel W X s' a'

/-- `rules::Http1::drive` on a live connection whose stream has not failed:
the end of the wait for 100, or one piece of the server's or the timeout's
work, when one is enabled with room. -/
def Drive : Prop :=
  ∀ (s : Engine B H K C HEAD LINES PENDING USER WIRE) (a : Conn ε), Rel W X s a →
    Fits a.setup a → a.core.live = true → a.reader.below ≠ .failed →
    ∃ did s', rules.Http1.drive W.asRef W.asMut W.clone W.head W.knowledge W.clock s =
        ok (did, s') ∧
      ((did = true ∧ ∃ w a', (w = Work.tick ∨ w = Work.drive) ∧ Guard a.setup a w ∧
          Does a.setup a w a' ∧ Fits a.setup a' ∧ Rel W X s' a') ∨
       (did = false ∧ ¬ Guard a.setup a .tick ∧ ¬ Guard a.setup a .drive ∧ Rel W X s' a))

/-- `rules::Http1::receive` on a live connection whose stream has not
failed: one piece of reading, when reading does something. -/
def Receive : Prop :=
  ∀ (s : Engine B H K C HEAD LINES PENDING USER WIRE) (a : Conn ε), Rel W X s a →
    Fits a.setup a → a.core.live = true → a.reader.below ≠ .failed →
    ∃ did s', rules.Http1.receive W.asRef W.asMut W.clone W.head W.knowledge W.clock s =
        ok (did, s') ∧
      ((did = true ∧ ∃ a', Readable a.setup a ∧ Reads a.setup a a' ∧ Fits a.setup a' ∧
          Rel W X s' a') ∨
       (did = false ∧ ¬ Readable a.setup a ∧ Rel W X s' a))

/-! ## From above -/

/-- `rules::Http1::takes_command`. -/
def TakesCommand : Prop :=
  ∀ (s : Engine B H K C HEAD LINES PENDING USER WIRE) (a : Conn ε), Rel W X s a →
    ∃ r, rules.Http1.takes_command W.asRef W.asMut W.clone W.head W.knowledge W.clock s = ok r ∧
      (r = true ↔ Http1Machine.TakesCommand a.setup a)

/-- `rules::Http1::room_above`. -/
def RoomAbove : Prop :=
  ∀ (s : Engine B H K C HEAD LINES PENDING USER WIRE) (a : Conn ε), Rel W X s a →
    ∃ r, rules.Http1.room_above W.asRef W.asMut W.clone W.head W.knowledge W.clock s = ok r ∧
      (r = true ↔ Http1Machine.TakesCommand a.setup a)

/-- `rules::Http1::command`: a command the engine pulled is carried out or
refused. -/
def Command : Prop :=
  ∀ (s : Engine B H K C HEAD LINES PENDING USER WIRE) (a : Conn ε)
    (command : fictionet_engine_http1.Command B H),
    Rel W X s a → Fits a.setup a → Http1Machine.TakesCommand a.setup a →
    ∃ s' a', rules.Http1.command W.asRef W.asMut W.clone W.head W.knowledge W.clock s command =
        ok s' ∧
      Commands a.setup a (cmdOf W command) a' ∧ Rel W X s' a'

/-! ## Outputs and wake -/

/-- `rules::Http1::wake`. -/
def Wake : Prop :=
  ∀ (s : Engine B H K C HEAD LINES PENDING USER WIRE) (a : Conn ε), Rel W X s a →
    rules.Http1.wake W.asRef W.asMut W.clone W.head W.knowledge W.clock s = ok (wake a.setup a)

/-- A wake that is set while nothing is enabled is after the machine's
clock: a deadline that has come is enabled work. About the machine alone. -/
def WakeLater (ε : Type) : Prop :=
  ∀ (a : Conn ε) (t : U64), Fits a.setup a → ¬ Http1Machine.Enabled a.setup a →
    wake a.setup a = some t → a.core.now < t.val

/-- No piece of work and no command moves the machine's clock back, so within
a step the clock stays at the caller's time or later. About the machine
alone. -/
def Clock (ε : Type) : Prop :=
  (∀ (P : Setup ε) (a a' : Conn ε), Step P a a' → a.core.now ≤ a'.core.now) ∧
  (∀ (P : Setup ε) (a : Conn ε) (c : Cmd) (a' : Conn ε), Commands P a c a' →
    a.core.now ≤ a'.core.now)

/-- `rules::Http1::holds_up`. -/
def HoldsUp : Prop :=
  ∀ (s : Engine B H K C HEAD LINES PENDING USER WIRE) (a : Conn ε), Rel W X s a →
    ∃ r, rules.Http1.holds_up W.asRef W.asMut W.clone W.head W.knowledge W.clock s = ok r ∧
      (r = true ↔ a.ups ≠ [])

/-- `rules::Http1::holds_down`. -/
def HoldsDown : Prop :=
  ∀ (s : Engine B H K C HEAD LINES PENDING USER WIRE) (a : Conn ε), Rel W X s a →
    ∃ r, rules.Http1.holds_down W.asRef W.asMut W.clone W.head W.knowledge W.clock s = ok r ∧
      (r = true ↔ a.downs ≠ [])

/-- `Source<Up<Event<B>>>::next`: a pull of the application's events. -/
def GiveUp : Prop :=
  ∀ (s : Engine B H K C HEAD LINES PENDING USER WIRE) (a : Conn ε), Rel W X s a →
    ∃ o s' a', Http1.Insts.Fictionet_coreSourceUpEvent.next W.asRef W.asMut W.clone W.head
        W.knowledge W.clock s = ok (o, s') ∧
      upOut.give a (o.map (upOf W)) a' ∧ Rel W X s' a'

/-- `rules::Http1::give_down`: a pull of the writes for the stream. -/
def GiveDown : Prop :=
  ∀ (s : Engine B H K C HEAD LINES PENDING USER WIRE) (a : Conn ε), Rel W X s a →
    ∃ o s' a', rules.Http1.give_down W.asRef W.asMut W.clone W.head W.knowledge W.clock s =
        ok (o, s') ∧
      downOut.give a (o.map (streamCommandOf W)) a' ∧ Rel W X s' a'

/-! ## Construction -/

/-- `Http1::new`: an engine for every configuration it accepts, in the
machine's start; none for any other. -/
def New : Prop :=
  ∀ g : Given K C,
    ∃ r, Http1.new HEAD LINES PENDING USER WIRE W.asRef W.asMut W.clone W.head W.knowledge
        W.clock g.1 g.2.1 g.2.2.1 g.2.2.2 = ok r ∧
      match r with
      | some s => Rel W X s (start (setupOf X PENDING USER WIRE g))
      | none => ¬ Valid X PENDING USER WIRE g

end Contract

end Http1Machine
