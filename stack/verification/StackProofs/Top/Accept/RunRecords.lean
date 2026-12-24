import StackProofs.Acceptance.WholeStack
import StackProofs.Top.Accept.ProgramOf
import StackProofs.Top.Accept.ProgramTrace
import StackProofs.Top.Accept.RecordsOf
import StackProofs.Top.Glue.PollNetTraceSaw
import StackProofs.Top.Glue.PollNetTraceStart
import StackProofs.Top.Glue.PollNetTraceReached

/-! # The replay with the records of the run and the ledger the text fixes

The text's `Allowed o s steps` is `∃ g r, Replay o s steps g r`: the proof chooses the records, and at
each step what came on record (`more`) and what the program was told (`told`).

THE RECORDS. `RunFrom` goes along the trace with the model of the run. At each call it says both: the
call has the step its native code made (`call.Saw`, Glue/PollNetTraceSaw.lean, with `call.Valid` to a
model the state after it is reached at), and for EVERY such step the clauses of `Replay.next` hold with
`more` being what that step added (`recordsSeen`), and the rest of the trace runs from the model after
it. `RunAllowed` says the same of the start: the made network has a model, and from every one the trace
runs. Every model of the start gives the same records, since the records start empty and each call adds
what `Saw` names.

WHAT IS FIXED. For the calls `Saw` states (those that call no layer: the reads, the peeks, the wake
reads, `addTcp`, `drawPort`, `setRoutes`, `setUdpOptions`, the `take…` calls): the
step is one (`PublicCall.Saw.one`, Glue/PollNetTraceSawOne.lean), it adds nothing to any of the nine
histories, and a settlement the code never ran is not it (`addTcp_not_settled`).

WHAT IS NOT FIXED YET. `Saw` has no case for any other call (the polls, the settings that reach a
layer, the TCP and UDP calls that call their layer), so for a trace with one of them `RunFrom` cannot
hold at all: the statement is not provable for such a trace until `Saw` states that call. For those
calls two things are open. The events that crossed the layers' sides have to be named from the body of
each call. The four RFC logs (`linkLog`, `ipLog`, `tcpLog`, `udpRun`) come from each layer's own
theorem under an exists; that a layer's log is one for what crossed is asked of the layers and not
proved. The UDP items of a call are one for its log (`UdpItemsOf.unique`).

THE LEDGER. The text fixes it: `Replay.nil`, then `told` in `Tells`, then `Program.after`. One place
of `Tells` is an "or": after a refused `udpSend` or `udpRoom` the ledger keeps the datagram placed
before, or gives it up. `DraftAsPlaced` names the arm by the state after the call: the ledger holds a
placed datagram exactly when the socket's entry does. The native run (stack/tests/accept_ledger.rs,
`refused_after_a_place`): a refused `send_slice` gives the place up, a refused `send_room` keeps it.
With it `told` is one (`Tells.one`, TellsOne.lean). `tcpNow` stays under the exists here.

WAITING FOR THEIR TEXT: four stricter clauses are to be added here; none
is yet.

Nothing here is proved of the stack. `RunAllowed.allowed` gives the text's `Allowed` back. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile}

/-- After a refused `udpSend` or `udpRoom`, the ledger holds a placed datagram exactly when the entry
of the socket holds one. -/
def DraftAsPlaced (set : p.Sockets) (told : Program) : ProgramCall → Prop
  | .udpSend h _ _ (.Err _) | .udpRoom h _ _ (.Err _) =>
    ((told.draft h).isSome ↔ ∃ e, UdpNamed set h e ∧ e.pending.len ≠ core.num.Usize.MAX)
  | _ => True

/-- The program trace runs from the model `m`, the ledger `g` and the records `r` with the steps
`steps`: at each call there is the step its native code made, and for every such step the clauses
of `Replay.next` hold with what that step added to the records, and the rest runs from the model
after it. -/
def RunFrom (o : Offsets) (s : Settings) (shows : ∀ p, Shows p) :
    {iface last : p.Iface} → {sockets final : p.Sockets} →
      ProgramTrace p iface sockets last final → PublicModel p → Program → Records → List Step → Prop
  | _, _, _, _, .nil _ _, _, _, _, steps => steps = []
  | _, _, _, _, @ProgramTrace.cons _ _ iface' _ _ sockets' _ _ driver _ left call rest, m, g, r, steps =>
    call.StepsSaw (modelOn m driver) ∧
    ∀ next seen, call.Saw (modelOn m driver) next seen → call.Valid (p.on driver) (modelOn m driver) next seen →
      PublicReached (p.on driver) ⟨iface', left, sockets'⟩ next →
      ∃ step tail items told tcpNow, steps = step :: tail ∧ shows (p.on driver) _ _ call step ∧
        UdpItemsOf (PublicObservation.udps seen) items ∧
        RecordsHold o s (r.and (recordsSeen seen items)) ∧
        CallShows o s g r (recordsSeen seen items) step tcpNow ∧
        Tells o s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step ∧
        DraftAsPlaced sockets' told step.call ∧
        (sends step.call = true →
          PollDoes o s (told.after o s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow) r
            (recordsSeen seen items) step) ∧
        RunFrom o s shows rest (modelBack next)
          (told.after o s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
          (r.and (recordsSeen seen items)) tail

/-- The steps of the program trace are allowed with the records of the run: the made network has a
model, and from every model of it the trace runs, from the ledger and the records of `Replay.nil`. -/
def RunAllowed (o : Offsets) (s : Settings) (shows : ∀ p, Shows p) {initial : p.State}
    (start : PublicNetStart p initial) {last : p.Iface} {final : p.Sockets}
    (calls : ProgramTrace p initial.ifaceState initial.sockets last final) (steps : List Step) : Prop :=
  (∃ m, p.InitialModel start m ∧ PublicReached p initial m) ∧
  ∀ m, p.InitialModel start m → PublicReached p initial m →
    RunFrom o s shows calls m { limit := s.receiveLimit, now := s.started } {} steps

/-- A replay goes on through a program trace that runs. -/
theorem RunFrom.replay {o : Offsets} {s : Settings} {shows : ∀ p, Shows p}
    {iface last : p.Iface} {sockets final : p.Sockets}
    (calls : ProgramTrace p iface sockets last final) :
    ∀ {m : PublicModel p} {g : Program} {r : Records} {done steps : List Step},
      Replay o s done g r → RunFrom o s shows calls m g r steps → ∃ g' r', Replay o s (done ++ steps) g' r' := by
  induction calls with
  | nil _ _ =>
    intro m g r done steps replay runs
    obtain rfl : steps = [] := runs
    exact ⟨g, r, by simpa using replay⟩
  | cons _ call rest ih =>
    intro m g r done steps replay runs
    obtain ⟨⟨next, seen, saw, valid, reached⟩, all⟩ := runs
    obtain ⟨step, tail, items, told, tcpNow, rfl, _, _, hold, shown, tells, _, does, more⟩ :=
      all next seen saw valid reached
    obtain ⟨g', r', last⟩ := ih (replay.next step _ told tcpNow hold shown tells does) more
    exact ⟨g', r', by simpa [List.append_assoc] using last⟩

/-- The text's `Allowed` follows. -/
theorem RunAllowed.allowed {o : Offsets} {s : Settings} {shows : ∀ p, Shows p} {initial : p.State}
    {start : PublicNetStart p initial} {last : p.Iface} {final : p.Sockets}
    {calls : ProgramTrace p initial.ifaceState initial.sockets last final} {steps : List Step}
    (runs : RunAllowed o s shows start calls steps) : Allowed o s steps := by
  obtain ⟨⟨m, made, reached⟩, all⟩ := runs
  obtain ⟨g, r, replay⟩ := RunFrom.replay calls .nil (all m made reached)
  exact ⟨g, r, by simpa using replay⟩

#print axioms RunAllowed.allowed

end StackAccept
