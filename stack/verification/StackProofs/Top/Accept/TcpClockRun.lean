import StackProofs.Top.Accept.TcpClock
import StackProofs.Top.Accept.TcpClockKept
import StackProofs.Top.Accept.MadeAsAsked
import StackProofs.Top.Glue.PollInitialSockets

/-! # `TcpClock` (row 42 of the whole-stack statement) at every call of every trace

`CallShows.tcpClock` is `TcpClock g step tcpNow`: the time TCP has after the call is the step's time in
milliseconds after a poll, and the time it had before after any other call. `Replay.next` takes
`tcpNow` as given, so the clause alone fixes a number. Here it is said of the code: for a network the
public constructor made, at every call of every trace of public calls and every step the call shows,
the clock of the native TCP table after the call (`sockets.tcp.now`) is the time the clause names, and
the ledger goes on with that clock.

The ledger's TCP time is never chosen: `Replay.nil` starts it at 0, where a new socket set has its
clock, and `Program.after` sets it to the time given whatever the call told (`told`) and the records
are. So `TcpClockFrom` lets those be anything. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAcceptJoin

open StackGlue.Poll StackAccept

variable {p : PublicProfile}

/-- `TcpClock` holds at every call of the trace from the ledger `g`, with the native TCP table's clock
after the call as the time: for every step the call shows, and then from every ledger `Program.after`
can give for that step and that clock. -/
def TcpClockFrom (o : Offsets) (s : Settings) :
    {before after : p.State} → PublicTrace p before after → Program → Prop
  | _, _, .nil _, _ => True
  | _, _, @PublicTrace.cons _ _ middle _ call rest, g =>
    ∀ step, StepOf call step → TcpClock g step middle.sockets.tcp.now.val ∧
      ∀ (told : Program) (r more : Records),
        TcpClockFrom o s rest (told.after o s step r more middle.sockets.tcp.now.val)

/-- From a reached state whose TCP table's clock is the ledger's TCP time. -/
theorem tcpClock_from (o : Offsets) (s : Settings) {before after : p.State} (calls : PublicTrace p before after) :
    ∀ {m : PublicModel p} {g : Program}, PublicReached p before m → g.tcpNow = before.sockets.tcp.now.val →
      TcpClockFrom o s calls g := by
  induction calls with
  | nil state => intro m g _ _; trivial
  | cons call rest ih =>
    intro m g reached knew step shown
    obtain ⟨next, seen, -, there⟩ := public_call_steps call reached
    refine ⟨?_, fun told r more => ih there rfl⟩
    cases isPoll : polls (shownBy call) with
    | true => exact tcpClock_after_poll reached call shown isPoll g
    | false =>
      unfold TcpClock
      rw [shown.said, ite_eq_right (by rw [isPoll]; exact Bool.false_ne_true), knew, tcpClock_kept call isPoll]

/-- **Row 42 for the running stack.** A network the public constructor made, any trace of public
calls from it: `TcpClock` at every call with the native TCP table's clock, from the ledger of
`Replay.nil` at the start's settings.

It still needs the start clause: that `startSettings start m tcpPlaces` is the `s` of `MadeAsAsked`
(`made_as_asked`, Top/Accept/MadeAsAsked.lean). -/
theorem tcpClock_run (o : Offsets) {initial final : p.State} (start : PublicNetStart p initial)
    {m : PublicModel p} (reached : PublicReached p initial m) (tcpPlaces : Nat)
    (calls : PublicTrace p initial final) :
    TcpClockFrom o (startSettings start m tcpPlaces) calls
      { limit := (startSettings start m tcpPlaces).receiveLimit,
        now := (startSettings start m tcpPlaces).started } := by
  refine tcpClock_from o _ calls reached ?_
  rw [(socket_set_new_fields start.socketsNew).tcpNow]
  rfl

#print axioms tcpClock_run

end StackAcceptJoin
