import TcpEngineRefines.Contracts
import TcpEngineRefines.Batch
import TcpEngineSpec.CoreFacts

/-! # The event wrappers (unit T3)

The Fable parallel plan of 2026-11-19, unit T3. Every input event is
`before`, its core, then `finalize` (lib.rs `command_event`,
`below_event`, `finish_batch_event`). The wrappers here turn a core that
meets its contract (`CommandCore`, `BelowCore`, Events.lean) into the
event's public step theorem, over the finalizer's contract
`FinalizeContract` (unit T2), which `Assemble.lean` discharges.

This file now holds the parts that need no new spec fact:

- `finishBatch_core`: the spec's core of `.finishBatch` is `holdAcks false`
  (RFC 9293 section 3.10.7.4, RFC 1122 section 4.2.3.2).
- `BelowEventAt`, `belowEvent_iff`: the public step theorem of one input
  from IP, and `BelowEvent` as all of them.
- `below_event_unfold`: anything but a segment first ends a pending batch,
  as `TcpSpec.TakeBelow` says.
- `command_core_of`, `below_core_of`: a core of `Events/` proved against
  `stepCore` meets `CommandCore` or `BelowCore`.

The wrappers themselves (`command_event_of_core`, `finish_batch_event`,
`below_event_of_core`) read `Settled` of the core's TCB, whose SACK,
segment-count and ISS facts the machine carries once the spec service's
`Tcb.Carried` change lands; they follow here then.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-! ## The end of a batch -/

/-- The spec's core of `.finishBatch`: the deferred segments go out with
the current acknowledgment and window, and the batch is clear. -/
theorem finishBatch_core (t : TcpSpec.Tcb) (c : TcpSpec.Choice) :
    TcpSpec.stepCore t c .finishBatch =
      ({ t with batchPending := false, deferredSegments := [] }, TcpSpec.released t, false) := by
  simp only [TcpSpec.stepCore, TcpSpec.holdAcks_false, List.append_nil]

/-! ## Inputs from IP -/

/-- The public step theorem of one input `x` from IP: `BelowEvent` at `x`. -/
def BelowEventAt (W : World B S) (SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize)
    (x : types.Below B) : Prop :=
  ∀ (s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (a : TcpSpec.Shell)
    (P : TcpSpec.SocketPair) (L : UInt64),
    Rel W s a → a.engine.tcb.Within 1 → TcpSpec.Mid P L a.choice a.engine →
    TcpSpec.EStamp a.engine → a.choice.reopenTimeWait = false →
    a.engine.Free TcpSpec.engineReserve.ip TcpSpec.engineReserve.user →
    ∃ s' e', Tcp.below_event W.asRef W.asMut W.clone W.services s x = ok s' ∧
      TcpSpec.TakeBelow W.source a.choice a.engine (below W.view x) e' ∧
      Rel W s' { a with engine := e' }

/-- `BelowEvent` is `BelowEventAt` at every input. -/
theorem belowEvent_iff (W : World B S) :
    BelowEvent W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER ↔
      ∀ x, BelowEventAt W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER x :=
  ⟨fun h x s a P L => h s a x P L, fun h s a x P L => h x s a P L⟩

/-- `below_event` ends a pending batch first for anything but a segment
(lib.rs `below_event`). -/
theorem below_event_unfold (W : World B S)
    (s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (x : types.Below B) :
    Tcp.below_event W.asRef W.asMut W.clone W.services s x =
      (do
        let s1 ← if s.tcb.batch_pending && !(below W.view x).isSegment
          then Tcp.finish_batch_event W.asRef W.asMut W.clone W.services s else ok s
        let before ← rules.Tcp.before W.asRef W.asMut W.clone W.services s1
        let (refresh, s2) ← rules.Tcp.below_core W.asRef W.asMut W.clone W.services s1 x
        rules.Tcp.finalize W.asRef W.asMut W.clone W.services s2 before refresh) := by
  unfold Tcp.below_event
  cases x <;> simp [below, TcpSpec.Below.isSegment]

/-! ## Cores proved against `stepCore`

The cores of `Events/` are Mid → Mid against `TcpSpec.stepCore` for an
event with no ISS that quiet time never blocks and that releases nothing.
These two lemmas restate such a core as the contract. -/

/-- A command core against `stepCore` meets `CommandCore`. -/
theorem command_core_of (W : World B S) (x : types.Command B) (ev : TcpSpec.Event)
    (hev : ∀ iss, (command W.view x).event iss = ev) (blk : TcpSpec.blockable ev = false)
    (fresh : ∀ src now, ev.freshIss src now) (cycle : ev.IssInCycle)
    (released : ∀ t c, TcpSpec.releasedBy t c ev = [])
    (h : ∀ (s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (a : TcpSpec.Shell)
      (t : TcpSpec.Tcb), Mid W s a t [] [] → TcpSpec.Ready a.choice t →
      ∃ s', rules.Tcp.command_core W.asRef W.asMut W.clone W.services s x =
          ok ((TcpSpec.stepCore t a.choice ev).2.2, s') ∧
        Mid W s' a (TcpSpec.stepCore t a.choice ev).1 (TcpSpec.releasedBy t a.choice ev)
          (TcpSpec.stepCore t a.choice ev).2.1) :
    CommandCore W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER x := by
  intro s a t mid _ ready
  refine ⟨0, by rw [hev]; exact fresh _ _, by rw [hev]; exact cycle, ?_⟩
  obtain ⟨s', hs, m⟩ := h s a t mid ready
  rw [hev, TcpSpec.guardedCore_of_unblockable t a.choice blk,
    TcpSpec.guardedRelease_of_unblockable t a.choice blk]
  exact ⟨s', (TcpSpec.stepCore t a.choice ev).2.1, hs, by rw [released, List.nil_append], m⟩

/-- A core of an input from IP against `stepCore` meets `BelowCore`. -/
theorem below_core_of (W : World B S) (x : types.Below B) (ev : TcpSpec.Event)
    (hev : ∀ iss, (below W.view x).event iss = ev) (blk : TcpSpec.blockable ev = false)
    (fresh : ∀ src now, ev.freshIss src now) (cycle : ev.IssInCycle)
    (released : ∀ t c, TcpSpec.releasedBy t c ev = [])
    (h : ∀ (s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (a : TcpSpec.Shell)
      (t : TcpSpec.Tcb), Mid W s a t [] [] → TcpSpec.Ready a.choice t →
      ∃ s', rules.Tcp.below_core W.asRef W.asMut W.clone W.services s x =
          ok ((TcpSpec.stepCore t a.choice ev).2.2, s') ∧
        Mid W s' a (TcpSpec.stepCore t a.choice ev).1 (TcpSpec.releasedBy t a.choice ev)
          (TcpSpec.stepCore t a.choice ev).2.1) :
    BelowCore W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER x := by
  intro s a t mid _ ready _ _ _
  refine ⟨0, by rw [hev]; exact fresh _ _, by rw [hev]; exact cycle, ?_⟩
  obtain ⟨s', hs, m⟩ := h s a t mid ready
  rw [hev, TcpSpec.guardedCore_of_unblockable t a.choice blk,
    TcpSpec.guardedRelease_of_unblockable t a.choice blk]
  exact ⟨s', (TcpSpec.stepCore t a.choice ev).2.1, hs, by rw [released, List.nil_append], m⟩

#print axioms finishBatch_core
#print axioms belowEvent_iff
#print axioms below_event_unfold
#print axioms command_core_of
#print axioms below_core_of

end TcpEngineRefines
