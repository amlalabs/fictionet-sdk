import StackProofs.Top.Accept.TcpClock
import StackProofs.Top.Accept.TcpClockKept
import StackProofs.Top.Accept.ProgramTrace
import StackProofs.Top.Glue.PollNetTraceStartReached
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

/-- `TcpClock` holds at every call of the program trace from the ledger `g`, with the native TCP
table's clock after the call as the time: for every step the call shows, and then from every ledger
`Program.after` can give for that step and that clock. -/
def TcpClockFrom (o : Offsets) (s : Settings) :
    {iface last : p.Iface} → {sockets final : p.Sockets} →
      ProgramTrace p iface sockets last final → Program → Prop
  | _, _, _, _, .nil _ _, _ => True
  | _, _, _, _, @ProgramTrace.cons _ _ _ _ _ sockets' _ _ _ _ _ call rest, g =>
    ∀ step, StepOf call step → TcpClock g step sockets'.tcp.now.val ∧
      ∀ (told : Program) (r more : Records),
        TcpClockFrom o s rest (told.after o s step r more sockets'.tcp.now.val)

/-- From a reached state whose TCP table's clock is the ledger's TCP time. -/
theorem tcpClock_from (o : Offsets) (s : Settings) {iface last : p.Iface} {sockets final : p.Sockets}
    (calls : ProgramTrace p iface sockets last final) {dev : p.D} {m : PublicModel p} {g : Program}
    (reached : PublicReached p ⟨iface, dev, sockets⟩ m) (table : PublicTcpTableKept p sockets.tcp)
    (knew : g.tcpNow = sockets.tcp.now.val) : TcpClockFrom o s calls g :=
  ProgramTrace.along (p := p) (Inv := fun _ sockets _ (g : Program) => g.tcpNow = sockets.tcp.now.val)
    (Goal := fun calls _ g => TcpClockFrom o s calls g)
    (fun _ _ _ => trivial)
    (fun {iface _ _ sockets _ _ _ _ _ _ call _ _ _} reached table knew ih step shown => by
      obtain ⟨next, seen, -, there⟩ := public_call_steps call reached
      refine ⟨?_, fun told r more => ih there (reached.tcpTableKept table call) rfl⟩
      cases isPoll : polls (shownBy call) with
      | true => exact tcpClock_after_poll reached call shown isPoll _
      | false =>
        unfold TcpClock
        rw [shown.said, ite_eq_right (by rw [isPoll]; exact Bool.false_ne_true), knew, (tcpMarks_kept call isPoll).1])
    calls reached table knew

/-- **Row 42 for the running stack.** A network the public constructor made, any program trace of
public calls from it: `TcpClock` at every call with the native TCP table's clock, from the ledger of
`Replay.nil`. It holds at every settings, so at those of `made_as_asked`: the ledger's TCP time
starts at 0 whatever they are. -/
theorem tcpClock_run (o : Offsets) (s : Settings) {initial : p.State} (start : PublicNetStart p initial)
    {last : p.Iface} {final : p.Sockets}
    (calls : ProgramTrace p initial.ifaceState initial.sockets last final) :
    TcpClockFrom o s calls { limit := s.receiveLimit, now := s.started } := by
  obtain ⟨_, _, reached⟩ := public_net_constructed_reached start
  refine tcpClock_from o s calls reached (start.tcpTableKept reached) ?_
  rw [(socket_set_new_fields start.socketsNew).tcpNow]
  rfl

#print axioms tcpClock_run

end StackAcceptJoin
