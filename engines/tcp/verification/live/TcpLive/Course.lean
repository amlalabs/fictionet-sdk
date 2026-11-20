import TcpEngineSpec.Shell

/-!
# A course of the TCP connection machine

Liveness design (`crm/ideas/liveness-design-fable-20261119.md`), section 2.
A run is an infinite sequence of moments, numbered from zero. At each moment
the connection machine `TcpSpec.shell` makes one move or rests. A fact about
a moment is a `Nat → Prop`, so the statements of section 4 are facts about
the moments of one run.

`Course` here is the design's `Spec.Course` taken at `shell`. Unit L2 puts the
generic `Spec.Course` and `Spec.Course.Fair` into core
(`core/verification/Machine.lean` does not have them yet). These definitions
have the same fields, so the statements carry over to L2's form unchanged.
Everything here is a definition: nothing is proved.
-/

namespace TcpSpec.Live

open Machines Aeneas.Std

/-- One move of the connection machine, as a neighbor makes it (design,
section 2, `Spec.Move`): a step at `now` that takes segments and reports from
IP (`below`) or commands from the application (`above`), or a pull of the
notices for the application (`up`) or of the requests for IP (`down`). -/
inductive Move where
  | below (now : U64) (xs : List Below)
  | above (now : U64) (ws : List Command)
  | up
  | down

/-- What a move does to the machine, as `shell` specifies it. -/
def Moves (src : IssSource) (k : Reserve) (start : Shell) (s : Shell) (m : Move)
    (s' : Shell) : Prop :=
  match m with
  | .below now xs => ∃ did, (shell src k start).takeBelow s now xs did s'
  | .above now ws => ∃ did, (shell src k start).takeAbove s now ws did s'
  | .up => ∃ o, (shell src k start).up.give s o s'
  | .down => ∃ o, (shell src k start).down.give s o s'

/-- The machine's states at the moments of a run, and its move at each, if it
moved. A machine that did not move keeps its state, so several machines share
the moments of one world. -/
structure Course (src : IssSource) (k : Reserve) (start : Shell) where
  state : Nat → Shell
  move : Nat → Option Move
  init : (shell src k start).init (state 0)
  moves : ∀ n m, move n = some m → Moves src k start (state n) m (state (n + 1))
  rests : ∀ n, move n = none → state (n + 1) = state n

namespace Course

variable {src : IssSource} {k : Reserve} {start : Shell}

/-- The engine's clock at moment `n`. -/
def clock (c : Course src k start) (n : Nat) : Tick := (c.state n).engine.tcb.now

/-- The move at moment `j` is a step at a time at or after `w`. -/
def SteppedAt (c : Course src k start) (j : Nat) (w : U64) : Prop :=
  ∃ now, ((∃ xs, c.move j = some (.below now xs)) ∨ (∃ ws, c.move j = some (.above now ws))) ∧
    w ≤ now

/-- Fair scheduling of one connection machine: the driver does its job
(design, section 2, `Spec.Course.Fair`).

- `wakes`: the clock reaches every wake the machine reports. This is a clock
  that keeps advancing, in the only form a 64-bit clock allows; the network's
  `NetworkSpec.Fair` makes the same choice. TCP's wake is `none` for a
  deadline at or past `horizon` (`TcpSpec.wake`), and then nothing is owed;
  the statements carry `Exhausted` for that case.
- `up`: the application pulls its notices until none are held. This is "the
  reader reads" (RFC 9293 section 3.9.1.3: RECEIVE calls), and it is also how
  the application is told of a failure.
- `down`: IP pulls its requests until none are held (RFC 9293 section 3.9.2).

A pull that gives an item lowers the outlet's rank (`Outlet.some_lt`), so a
driver that pulls until a pull gives nothing meets `up` and `down`. -/
structure Fair (c : Course src k start) : Prop where
  wakes : ∀ i w, (shell src k start).wake (c.state i) = some w → ∃ j, i ≤ j ∧ c.SteppedAt j w
  up : ∀ i, (shell src k start).up.holds (c.state i) →
    ∃ j, i ≤ j ∧ ¬ (shell src k start).up.holds (c.state j)
  down : ∀ i, (shell src k start).down.holds (c.state i) →
    ∃ j, i ≤ j ∧ ¬ (shell src k start).down.holds (c.state j)

/-- The machine took a segment, a report from IP or a command between moments
`i` (included) and `j` (excluded). Pulls are not inputs. "Silence" in the
statements is the absence of this. -/
def Took (c : Course src k start) (i j : Nat) : Prop :=
  ∃ n, i ≤ n ∧ n < j ∧
    ((∃ now x xs, c.move n = some (.below now (x :: xs))) ∨
      (∃ now w ws, c.move n = some (.above now (w :: ws))))

/-- The commands that restart the R2 deadline: setting R1 and R2, and setting
R2 for a SYN (RFC 9293 section 3.8.3 (d), MUST-21, and MUST-23; `stepCore`
answers both with `refresh`, and `finalize` restarts `userDeadline`). A
refused one counts too: it is the application's own call either way. -/
def restartsR2 : Command → Prop
  | .setThresholds _ _ => True
  | .setSynTimeout _ => True
  | _ => False

/-- Between moments `i` (included) and `j` (excluded) the application gave a
command that restarts the R2 deadline. This is the one way the application
itself can keep an opening connection waiting (RFC 9293 section 3.8.3: "The
application can close the connection (i.e., give up on the open attempt)
sooner", and (d) lets it set R2). -/
def Restarted (c : Course src k start) (i j : Nat) : Prop :=
  ∃ n, i ≤ n ∧ n < j ∧ ∃ now ws, c.move n = some (.above now ws) ∧ ∃ w ∈ ws, restartsR2 w

/-- The connection is one life: once it has left the states that hold
sequence space (RFC 9293 section 3.3.2: every state but CLOSED, LISTEN and
the admission state `pending`), it does not enter them again. The pair
statements are written over one life of each end, as the design says
(section 4.2). A passive connection that a reset returns to LISTEN (RFC 9293
section 3.10.7.4) and that then opens again is two lives. -/
def OneLife (c : Course src k start) : Prop :=
  ∀ n m, n ≤ m → holdsSequence (c.state n).engine.tcb.state = true →
    holdsSequence (c.state m).engine.tcb.state = false →
    ∀ m', m ≤ m' → holdsSequence (c.state m').engine.tcb.state = false

/-- The application never holds the receive window shut. RFC 9293 section
3.8.6.1 (MAY-8) lets a receiver keep its window closed indefinitely, and
MUST-37 then keeps the sender connected while the probes are answered, so no
byte moves and no timeout comes. Delivery needs a reader that lets the window
open: this, with `Fair.up`. -/
def Reads (c : Course src k start) : Prop :=
  ∀ n, (c.state n).engine.tcb.holdWindow = false

end Course

end TcpSpec.Live
