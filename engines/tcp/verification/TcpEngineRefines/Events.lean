import TcpEngineRefines.Shell
import TcpEngineSpec.Ready
import TcpEngineSpec.Guarded
import TcpEngineSpec.Inner
import TcpEngineSpec.Words

/-! # The events a step runs, as hypotheses of the shell

Step 7 of the TCP completion plan. A translated step (lib.rs `SM::step`)
runs the clock (`time`, `time_spec`), then inputs (`below_event`,
`command_event`), then a settle (`finish_batch_event`, `dispatch_event`,
`deliver_event`), reading `dispatch_count`, `dispatch_would`, `fin_ready`
and `deliverable` on the way. The shell's proofs (`Settle.lean`,
`StepLoop.lean`) use each event and read only through the statements here.
Each statement is the trunk wrapper's conclusion for that event (`poll_event`
is `PollEvent`, Shell.lean): from the relation, the machine's between-parts
invariant `TcpSpec.Mid`, E10 (`TcpSpec.EStamp`, which the machine's `Inv`
carries) and the room the Rust tests before it, the translated event
returns and is related to the spec's event, queued by `enqueue`.

`Events` gathers them. The trunk discharges each from the event's core
(`finalize_spec` and the cores in the forks); `refines_of_events`
(`Refine.lean`) needs nothing else. The premises are what the spec machine
gives at the point the Rust runs the event: an input from below with room
for one input (`TakeBelow.mid`), a command with a clear batch as well
(`TakeAbove.mid`), the engine's own work with room for it (`Mid.own`) and
the guard the Rust tests before it (`ownWould`, `Deliverable`).
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-- An input from IP (RFC 9293 section 3.10.7): `below_event` is the
spec's `TakeBelow` (a pending batch ended first unless it is a segment,
then the input's event at the clock with the ISS the world draws). -/
def BelowEvent (W : World B S) (SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize) :
    Prop :=
  ∀ (s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (a : TcpSpec.Shell)
    (x : types.Below B) (P : TcpSpec.SocketPair) (L : UInt64),
    Rel W s a → a.engine.tcb.Within 1 → TcpSpec.Mid P L a.choice a.engine →
    TcpSpec.EStamp a.engine → a.choice.reopenTimeWait = false →
    a.engine.Free TcpSpec.engineReserve.ip TcpSpec.engineReserve.user →
    ∃ s' e', Tcp.below_event W.asRef W.asMut W.clone W.services s x = ok s' ∧
      TcpSpec.TakeBelow W.source a.choice a.engine (below W.view x) e' ∧
      Rel W s' { a with engine := e' }

/-! ## The contract of an event core (audit D3)

Every event is `before`, its core, then `finalize`. A core is proved from
the start of the event (`Rel.mid`: `Mid W s a t [] []` with nothing
released) and whatever `TcpSpec.Ready` says of the spec TCB, and ends in
the middle of the event with the guarded core's TCB, its released segments
and its own effects staged. The trunk's wrappers (`command_event_of_core`,
`below_event_of_core`) turn a core into the event's public step theorem;
no core takes any other premise. -/

/-- The core of the command `x` (`command_core`), against the guarded core
of the spec's event for `x` with an ISS the world draws. A command starts
one cycle from the margin (`Within 1`), so the machine's invariants give
`TcpSpec.Inner` at 1, as they give `BelowCore` its `Inner`. -/
def CommandCore (W : World B S) (SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize)
    (x : types.Command B) : Prop :=
  ∀ (s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (a : TcpSpec.Shell)
    (t : TcpSpec.Tcb),
    Mid W s a t [] [] → s.releasing.val = 0 → TcpSpec.Ready a.choice t →
    TcpSpec.Inner a.choice 1 t →
    ∃ iss, ((command W.view x).event iss).freshIss (W.source.forPair a.engine.pair) t.now ∧
      ((command W.view x).event iss).IssInCycle ∧
      ∃ s' fx, rules.Tcp.command_core W.asRef W.asMut W.clone W.services s x =
          ok ((TcpSpec.guardedCore t a.choice ((command W.view x).event iss)).2.2, s') ∧
        (TcpSpec.guardedCore t a.choice ((command W.view x).event iss)).2.1 =
          TcpSpec.guardedRelease t a.choice ((command W.view x).event iss) ++ fx ∧
        Mid W s' a (TcpSpec.guardedCore t a.choice ((command W.view x).event iss)).1
          (TcpSpec.guardedRelease t a.choice ((command W.view x).event iss)) fx

/-- A segment that arrived, as the input points leave it (the core clip):
both pieces of its payload lie inside their buffers and its lengths are
exact. -/
def Clipped (view : B → Slice U8) (p : types.Segment B) : Prop :=
  Formed view p.payload.first ∧ Formed view p.payload.second ∧ PayloadExact view p.payload

/-- An input from IP whose segment, if it is one, is clipped. -/
def BelowClipped (view : B → Slice U8) : types.Below B → Prop
  | .Segment a => Clipped view a.segment
  | _ => True

/-- The core of the input `x` from IP (`below_core`), the same way, for
every input: `below_core` clips a segment's payload itself before reading
it. One more premise, from the wrapper: the segments the core defers fit
the IP capacity (the machine takes an input only with `Engine.Free` room,
which counts the deferred segments; `Frame.deferFits` then gives each a
slot, where the Rust would drop one that has none). -/
def BelowCore (W : World B S) (SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize)
    (x : types.Below B) : Prop :=
  ∀ (s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (a : TcpSpec.Shell)
    (t : TcpSpec.Tcb),
    Mid W s a t [] [] → s.releasing.val = 0 → TcpSpec.Ready a.choice t →
    TcpSpec.Inner a.choice 2 t →
    (∀ iss, (TcpSpec.guardedCore t a.choice
      ((below W.view x).event iss)).1.deferredSegments.length ≤ a.engine.ipCapacity) →
    ∃ iss, ((below W.view x).event iss).freshIss (W.source.forPair a.engine.pair) t.now ∧
      ((below W.view x).event iss).IssInCycle ∧
      ∃ s' fx, rules.Tcp.below_core W.asRef W.asMut W.clone W.services s x =
          ok ((TcpSpec.guardedCore t a.choice ((below W.view x).event iss)).2.2, s') ∧
        (TcpSpec.guardedCore t a.choice ((below W.view x).event iss)).2.1 =
          TcpSpec.guardedRelease t a.choice ((below W.view x).event iss) ++ fx ∧
        Mid W s' a (TcpSpec.guardedCore t a.choice ((below W.view x).event iss)).1
          (TcpSpec.guardedRelease t a.choice ((below W.view x).event iss)) fx

/-- `BelowCore` with the counting words near their limit at the input's
start (`Tcb.WordsNear`): what the segment and probe cores give
(`below_core_all`). The machine's between-parts invariant does not yet
carry the words (ruling 5 (d) of 07:44 and its 07:48 correction), so
`BelowCore` cannot take them yet; this is the contract the cores meet
until it does. -/
def BelowCoreNear (W : World B S) (SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize)
    (x : types.Below B) : Prop :=
  ∀ (s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (a : TcpSpec.Shell)
    (t : TcpSpec.Tcb),
    Mid W s a t [] [] → s.releasing.val = 0 → TcpSpec.Ready a.choice t →
    TcpSpec.Inner a.choice 2 t → t.WordsNear →
    (∀ iss, (TcpSpec.guardedCore t a.choice
      ((below W.view x).event iss)).1.deferredSegments.length ≤ a.engine.ipCapacity) →
    ∃ iss, ((below W.view x).event iss).freshIss (W.source.forPair a.engine.pair) t.now ∧
      ((below W.view x).event iss).IssInCycle ∧
      ∃ s' fx, rules.Tcp.below_core W.asRef W.asMut W.clone W.services s x =
          ok ((TcpSpec.guardedCore t a.choice ((below W.view x).event iss)).2.2, s') ∧
        (TcpSpec.guardedCore t a.choice ((below W.view x).event iss)).2.1 =
          TcpSpec.guardedRelease t a.choice ((below W.view x).event iss) ++ fx ∧
        Mid W s' a (TcpSpec.guardedCore t a.choice ((below W.view x).event iss)).1
          (TcpSpec.guardedRelease t a.choice ((below W.view x).event iss)) fx

/-- The public step theorem of one command, using the invariants carried
by the machine between events. -/
def CommandEventAt (W : World B S) (SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize)
    (x : types.Command B) : Prop :=
  ∀ (s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (a : TcpSpec.Shell)
    (P : TcpSpec.SocketPair) (L : UInt64),
    Rel W s a → a.engine.tcb.Within 1 → TcpSpec.Mid P L a.choice a.engine →
    a.engine.tcb.Clear → TcpSpec.EStamp a.engine → a.choice.reopenTimeWait = false →
    a.engine.Free TcpSpec.engineReserve.ip TcpSpec.engineReserve.user →
    ∃ s' e', Tcp.command_event W.asRef W.asMut W.clone W.services s x = ok s' ∧
      TcpSpec.TakeAbove W.source a.choice a.engine (command W.view x) e' ∧
      Rel W s' { a with engine := e' }

/-- Every command has its public step theorem. A command is taken only
with no batch pending, so the batch is clear. -/
def CommandEvent (W : World B S) (SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize) :
    Prop :=
  ∀ x, CommandEventAt W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER x

/-- The end of a reception batch (RFC 9293 section 3.10.7.4, RFC 1122
section 4.2.3.2), as the settle runs it while a batch is pending. -/
def FinishBatchEvent (W : World B S)
    (SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize) : Prop :=
  ∀ (s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (a : TcpSpec.Shell)
    (P : TcpSpec.SocketPair) (L : UInt64),
    Rel W s a → TcpSpec.Mid P L a.choice a.engine → TcpSpec.EStamp a.engine →
    a.choice.reopenTimeWait = false → a.engine.tcb.batchPending = true →
    ∃ s', Tcp.finish_batch_event W.asRef W.asMut W.clone W.services s = ok s' ∧
      Rel W s' { a with
        engine := TcpSpec.enqueue a.engine
          (TcpSpec.step a.engine.tcb a.choice a.engine.tcb.now .finishBatch) }

/-- A send of queued text or the FIN (RFC 9293 sections 3.8.6.2.1 and
3.10.4) with the engine's own count, as the settle runs it: with room for
the engine's own work, when the count would send and the quiet time is
over (RFC 9293 section 3.4.3: the settle sends only then, and `rules::dispatch`
does not test it). -/
def DispatchEvent (W : World B S)
    (SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize) : Prop :=
  ∀ (s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (a : TcpSpec.Shell)
    (count : U64) (P : TcpSpec.SocketPair) (L : UInt64),
    Rel W s a → TcpSpec.Mid P L a.choice a.engine → a.engine.tcb.Clear →
    TcpSpec.EStamp a.engine → a.choice.reopenTimeWait = false →
    a.engine.WorkRoom TcpSpec.engineReserve →
    count.val = TcpSpec.ownCount a.engine.tcb a.choice → TcpSpec.ownWould a.engine.tcb a.choice →
    TcpSpec.quietBlocked a.engine.tcb (.dispatch count.val) = false →
    ∃ s', Tcp.dispatch_event W.asRef W.asMut W.clone W.services s count = ok s' ∧
      Rel W s' { a with
        engine := TcpSpec.enqueue a.engine
          (TcpSpec.step a.engine.tcb a.choice a.engine.tcb.now (.dispatch count.val)) }

/-- A delivery to the application (RFC 9293 sections 3.10.3 and
3.10.7.4), as the settle runs it: with room for the engine's own work and
something deliverable. -/
def DeliverEvent (W : World B S)
    (SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize) : Prop :=
  ∀ (s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (a : TcpSpec.Shell)
    (P : TcpSpec.SocketPair) (L : UInt64),
    Rel W s a → TcpSpec.Mid P L a.choice a.engine → a.engine.tcb.Clear →
    TcpSpec.EStamp a.engine → a.choice.reopenTimeWait = false →
    a.engine.WorkRoom TcpSpec.engineReserve → TcpSpec.Deliverable a.engine.tcb →
    ∃ s', Tcp.deliver_event W.asRef W.asMut W.clone W.services s = ok s' ∧
      Rel W s' { a with
        engine := TcpSpec.enqueue a.engine
          (TcpSpec.step a.engine.tcb a.choice a.engine.tcb.now .deliver) }

/-- `dispatch_count` is the spec's `ownCount` and leaves the engine as it
was (it restores the congestion state it restarts). -/
def CountRead (W : World B S) (SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize) :
    Prop :=
  ∀ (s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (a : TcpSpec.Shell)
    (P : TcpSpec.SocketPair) (L : UInt64),
    Rel W s a → TcpSpec.Mid P L a.choice a.engine → a.engine.tcb.Clear →
    ∃ count, Tcp.dispatch_count W.asRef W.asMut W.clone W.services s = ok (count, s) ∧
      count.val = TcpSpec.ownCount a.engine.tcb a.choice

/-- `dispatch_would` of the engine's count is the spec's `ownWould` and
leaves the engine as it was. The settle reads it with E10 and room for the
engine's own work, which `may_dispatch` on the restarted TCB needs. -/
def WouldRead (W : World B S) (SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize) :
    Prop :=
  ∀ (s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (a : TcpSpec.Shell)
    (count : U64) (P : TcpSpec.SocketPair) (L : UInt64),
    Rel W s a → TcpSpec.Mid P L a.choice a.engine → a.engine.tcb.Clear →
    TcpSpec.EStamp a.engine → a.engine.WorkRoom TcpSpec.engineReserve →
    count.val = TcpSpec.ownCount a.engine.tcb a.choice →
    ∃ b, Tcp.dispatch_would W.asRef W.asMut W.clone W.services s count = ok (b, s) ∧
      (b = true ↔ TcpSpec.ownWould a.engine.tcb a.choice)

/-- `fin_ready` is the spec's `finReady` (RFC 9293 section 3.10.4). -/
def FinReadyRead (W : World B S) (SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize) :
    Prop :=
  ∀ (s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (a : TcpSpec.Shell)
    (P : TcpSpec.SocketPair) (L : UInt64),
    Rel W s a → TcpSpec.Mid P L a.choice a.engine →
    rules.Tcp.fin_ready W.asRef W.asMut W.clone W.services s = ok (TcpSpec.finReady a.engine.tcb)

/-- The engine's own events and reads, each as the trunk proves it. -/
structure Events (W : World B S) (SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize) :
    Prop where
  below : BelowEvent W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER
  command : CommandEvent W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER
  poll : PollEvent W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER
  finishBatch : FinishBatchEvent W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER
  dispatch : DispatchEvent W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER
  deliver : DeliverEvent W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER
  count : CountRead W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER
  would : WouldRead W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER
  finReady : FinReadyRead W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER

end TcpEngineRefines
