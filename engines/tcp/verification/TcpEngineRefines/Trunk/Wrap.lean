import TcpEngineRefines.Contracts
import TcpEngineRefines.Batch
import TcpEngineSpec.CoreFacts
import TcpEngineSpec.InnerKeep

/-! # The event wrappers (unit T3)

The Fable parallel plan of 2026-11-19, unit T3. Every input event is
`before`, its core, then `finalize` (lib.rs `command_event`,
`below_event`, `finish_batch_event`). The wrappers here turn a core that
meets its contract (`CommandCore`, `BelowCore`, Events.lean) into the
event's public step theorem, over the finalizer's contract
`FinalizeContract` (unit T2), which `Assemble.lean` discharges.

- `command_event_of_core`: `CommandEventAt` for a command whose core meets
  `CommandCore`.
- `finish_batch_event`: `FinishBatchEvent`, the end of a reception batch:
  `hold_acks(false)` is the spec's `holdAcks false`, over the machine's
  margin `MidMargin` until `TcpSpec.Mid` carries it
  (`finish_batch_within` is the same from any margin inside the slack).
- `below_event_of_core`: `BelowEventAt`, an input from IP. Anything but a
  segment first ends a pending batch (`finish_batch_event`), then the
  input's core runs, as `TcpSpec.TakeBelow` says.

`Settled` of the core's TCB, which the finalizer's contract reads, comes
from the spec service's keep lemmas (`stepCore_inner`,
`SendReach.stepCore_side`) and what the machine carries (`Tcb.Carried`).

Beside them:

- `finishBatch_core`: the spec's core of `.finishBatch` is `holdAcks false`
  (RFC 9293 section 3.10.7.4, RFC 1122 section 4.2.3.2).
- `BelowEventAt`, `belowEvent_iff`: the public step theorem of one input
  from IP, and `BelowEvent` as all of them.
- `below_event_unfold`: anything but a segment first ends a pending batch,
  as `TcpSpec.TakeBelow` says.
- `command_core_of`, `below_core_of`: a core of `Events/` proved against
  `stepCore` meets `CommandCore` or `BelowCore`.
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

/-! ## The wrappers -/

/-! ## The core's TCB is `Settled` -/

/-- The guarded core of any event keeps what the finalizer reads, from
`Inner` of the TCB it starts from with room for one move. -/
theorem settled_guarded {c : TcpSpec.Choice} {n : Nat} {t : TcpSpec.Tcb} (ev : TcpSpec.Event)
    (i : TcpSpec.Inner c n t) (room : n + 1 ≤ TcpSpec.innerSlack) (cycle : ev.IssInCycle)
    {SS Y D : Nat} (side : TcpSpec.SendReach.Side SS Y D t) :
    Settled (TcpSpec.guardedCore t c ev).1 := by
  unfold TcpSpec.guardedCore
  split
  · exact Inside.settled ⟨i, SS, Y, D, side⟩
  · have st := TcpSpec.SendReach.stepCore_side t c ev
      (TcpSpec.Side.widenY side (Nat.le_max_left Y (TcpSpec.eventSize ev)))
      (TcpSpec.eventFits_size Y ev)
    exact Inside.settled ⟨TcpSpec.stepCore_inner ev i room cycle, _, _, _, st.1⟩

/-! ## The finalizer after a core -/

/-- `finalize` after a core that ends in the middle of the event, over the
finalizer's contract: from the relation at the event's start and the
machine's invariants before and after the step, the engine is related to
the spec's step queued by `enqueue`. -/
theorem finalize_core (W : World B S)
    (fin : FinalizeContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    {s s1 : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {P : TcpSpec.SocketPair} {L : UInt64} {n : Nat} {ev : TcpSpec.Event}
    {fx : List TcpSpec.Effect} {b : rules.Before} {base : Int} {text : List UInt8}
    (rel : Rel W s a) (inv : TcpSpec.Mid P L a.choice a.engine) (stamp : TcpSpec.EStamp a.engine)
    (near : a.engine.tcb.Within n) (few : n + 1 ≤ TcpSpec.innerSlack) (cycle : ev.IssInCycle)
    (off : a.choice.reopenTimeWait = false)
    (after : TcpSpec.Mid P L a.choice
      (TcpSpec.enqueue a.engine (TcpSpec.step a.engine.tcb a.choice a.engine.tcb.now ev)))
    (stamped : TcpSpec.EStamp
      (TcpSpec.enqueue a.engine (TcpSpec.step a.engine.tcb a.choice a.engine.tcb.now ev)))
    (before : BeforeRel base text b a.engine.tcb)
    (split : (TcpSpec.guardedCore a.engine.tcb a.choice ev).2.1 =
      TcpSpec.guardedRelease a.engine.tcb a.choice ev ++ fx)
    (mid : Mid W s1 a (TcpSpec.guardedCore a.engine.tcb a.choice ev).1
      (TcpSpec.guardedRelease a.engine.tcb a.choice ev) fx) :
    ∃ s', rules.Tcp.finalize W.asRef W.asMut W.clone W.services s1 b
        (TcpSpec.guardedCore a.engine.tcb a.choice ev).2.2 = ok s' ∧
      Rel W s' { a with
        engine := TcpSpec.enqueue a.engine
          (TcpSpec.step a.engine.tcb a.choice a.engine.tcb.now ev) } := by
  have inner : TcpSpec.Inner a.choice n a.engine.tcb :=
    TcpSpec.Inner.of_mid inv rel.positions rel.body.clock near (by omega)
  obtain ⟨-, SS, Y, side⟩ := stamp
  have settled := settled_guarded ev inner few cycle side.1
  have f := fin s1 a P L a.engine.tcb.now ev fx b base text
  rw [TcpSpec.advance_self] at f
  exact f inv after stamped off before split mid settled

/-! ## Commands -/

/-- A command whose core meets `CommandCore` has its public step theorem,
over the finalizer's contract. -/
theorem command_event_of_core (W : World B S) (x : types.Command B)
    (fin : FinalizeContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (core : CommandCore W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER x) :
    CommandEventAt W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER x := by
  intro s a P L rel near inv clear stamp off free
  obtain ⟨b, hb, base, text, -, -, before⟩ := before_spec W s a.engine.tcb rel.body
  obtain ⟨mid, quiet⟩ := rel.mid
  have ready := TcpSpec.Ready.of_mid inv stamp rel.positions rel.body.clock near (by norm_num)
  obtain ⟨iss, fresh, cycle, s1, fx, hcore, split, mid1⟩ := core s a a.engine.tcb mid quiet ready
  have take : TcpSpec.TakeAbove W.source a.choice a.engine (command W.view x)
      (TcpSpec.enqueue a.engine
        (TcpSpec.step a.engine.tcb a.choice a.engine.tcb.now ((command W.view x).event iss))) :=
    ⟨iss, fresh, cycle, rfl⟩
  have after := (take.mid off inv clear (near.mono (by norm_num)) free).1
  have stamped := take.stamp off inv clear (near.mono (by norm_num)) free stamp
  obtain ⟨s', hfin, rel'⟩ := finalize_core W fin rel inv stamp near
    (by simp [TcpSpec.innerSlack]) cycle off after stamped before split mid1
  refine ⟨s', _, ?_, take, rel'⟩
  unfold Tcp.command_event
  simp only [hb, bind_ok, hcore, uncurry]
  exact hfin


/-- The machine's margin between events (T0 03:40 (b), the spec service's
item): every engine `Mid` holds is at most three sequence cycles past
`Spent`'s margin. `finish_batch_event` takes it as a premise until
`TcpSpec.Mid` carries it; it is then `fun _ _ _ _ h => h.within`. -/
def MidMargin : Prop :=
  ∀ (P : TcpSpec.SocketPair) (L : UInt64) (c : TcpSpec.Choice) (e : TcpSpec.Engine),
    TcpSpec.Mid P L c e → e.tcb.Within 3

/-- The end of a reception batch from an engine whose positions lie
within `n` cycles of the margin, `n` inside the slack: the translated
`finish_batch_event` is the machine's step, over the finalizer's contract.
The end of a batch moves no position, so the core's TCB keeps the margin
the event starts with. -/
theorem finish_batch_within (W : World B S)
    (fin : FinalizeContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    {s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {P : TcpSpec.SocketPair} {L : UInt64} {n : Nat}
    (rel : Rel W s a) (inv : TcpSpec.Mid P L a.choice a.engine) (stamp : TcpSpec.EStamp a.engine)
    (off : a.choice.reopenTimeWait = false) (near : a.engine.tcb.Within n)
    (few : n ≤ TcpSpec.innerSlack) :
    ∃ s', Tcp.finish_batch_event W.asRef W.asMut W.clone W.services s = ok s' ∧
      Rel W s' { a with
        engine := TcpSpec.enqueue a.engine
          (TcpSpec.step a.engine.tcb a.choice a.engine.tcb.now .finishBatch) } := by
  set t := a.engine.tcb with ht
  obtain ⟨b, hb, base, text, -, -, before⟩ := before_spec W s t rel.body
  obtain ⟨mid, quiet⟩ := rel.mid
  obtain ⟨s1, hhold, mid1, -⟩ := hold_release_mid W mid quiet rel.positions.scale
  have core : TcpSpec.guardedCore t a.choice .finishBatch =
      ({ t with batchPending := false, deferredSegments := [] }, TcpSpec.released t, false) := by
    rw [TcpSpec.guardedCore_of_unblockable t a.choice rfl, finishBatch_core]
  have release : TcpSpec.guardedRelease t a.choice .finishBatch = TcpSpec.released t := rfl
  -- What the finalizer reads of the core's TCB.
  have hstep := finishBatch_core t a.choice
  obtain ⟨-, SS, Y, side⟩ := id stamp
  have carried := inv.carried
  have wf : (TcpSpec.stepCore t a.choice .finishBatch).1.Wf :=
    TcpSpec.stepCore_wf t a.choice .finishBatch inv.wf.1
  have opened := TcpSpec.stepCore_opened t a.choice .finishBatch carried.1
  have unacked := TcpSpec.stepCore_unacked t a.choice .finishBatch inv.wf.1 carried.2.1
  have mss := TcpSpec.stepCore_localMss t a.choice .finishBatch
  have segments := TcpSpec.stepCore_segments t a.choice .finishBatch carried.2.2.2.1
  have issBelow := TcpSpec.stepCore_issBelow t a.choice .finishBatch carried.2.2.2.2.1 trivial
  have sack := TcpSpec.stepCore_sackSafe t a.choice .finishBatch carried.2.2.2.2.2.1
  have more := TcpSpec.stepCore_deferredMore t a.choice .finishBatch carried.more.1
  have scale := TcpSpec.stepCore_scaleWord t a.choice .finishBatch carried.scaleWord
  have syn := TcpSpec.stepCore_synText t a.choice .finishBatch carried.synText
  have pending := TcpSpec.stepCore_pendingSyn t a.choice .finishBatch carried.pendingSyn
  have mtu := (TcpSpec.stepCore_more t a.choice .finishBatch carried.more).2
  have sendf := TcpSpec.SendFacts.stepCore t a.choice .finishBatch trivial carried.sendFacts
  have sides := TcpSpec.SendReach.stepCore_side t a.choice .finishBatch side.1 trivial
  rw [hstep] at wf opened unacked mss segments issBelow sack more scale syn pending mtu sendf sides
  have settled : Settled (TcpSpec.guardedCore t a.choice .finishBatch).1 := by
    rw [core]
    exact ⟨wf, rel.positions.congr wf rfl rfl rfl rfl rfl, rel.body.clock,
      ⟨opened, unacked, by rw [mss]; exact carried.2.2.1, segments, issBelow, sack, more,
        scale, syn, pending, mtu.1, mtu.2, sendf⟩,
      segments, issBelow, sack, near.mono few, _, _, _, sides.1⟩
  have ended := inv.endBatch off
  have stamped := TcpSpec.EStamp.queue (c := a.choice) (time := t.now) (ev := .finishBatch)
    stamp ended.1.fits
  have f := fin s1 a P L t.now .finishBatch [] b base text
  rw [TcpSpec.advance_self] at f
  obtain ⟨s', hfin, rel'⟩ := f inv ended.1 stamped off before
    (by rw [core, release, List.append_nil]) (by rw [core, release]; exact mid1) settled
  refine ⟨s', ?_, rel'⟩
  rw [core] at hfin
  unfold Tcp.finish_batch_event rules.Tcp.finish_batch
  simp only [hb, bind_ok, hhold]
  exact hfin

/-- RFC 9293 section 3.10.7.4 and RFC 1122 section 4.2.3.2: the translated
end of a reception batch is the machine's step for it, over the
finalizer's contract and the machine's margin. -/
theorem finish_batch_event (W : World B S)
    (fin : FinalizeContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (margin : MidMargin) :
    FinishBatchEvent W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER :=
  fun _ a P L rel inv stamp off _ =>
    finish_batch_within W fin rel inv stamp off (margin P L a.choice a.engine inv)
      (by simp [TcpSpec.innerSlack])

/-- The input's own part of `below_event` (`before`, `below_core`,
`finalize`), from an engine with no batch to end first. -/
theorem below_rest (W : World B S) (x : types.Below B)
    (fin : FinalizeContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (core : BelowCore W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER x)
    (clip : BelowClipped W.view x)
    {s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {P : TcpSpec.SocketPair} {L : UInt64}
    (rel : Rel W s a) (near : a.engine.tcb.Within 2) (inv : TcpSpec.Mid P L a.choice a.engine)
    (stamp : TcpSpec.EStamp a.engine) (off : a.choice.reopenTimeWait = false)
    (free : a.engine.Free TcpSpec.engineReserve.ip TcpSpec.engineReserve.user)
    (nb : (a.engine.tcb.batchPending && !(below W.view x).isSegment) = false) :
    ∃ iss, ((below W.view x).event iss).freshIss (W.source.forPair a.engine.pair)
        a.engine.tcb.now ∧ ((below W.view x).event iss).IssInCycle ∧
      ∃ b, rules.Tcp.before W.asRef W.asMut W.clone W.services s = ok b ∧
      ∃ refresh s2, rules.Tcp.below_core W.asRef W.asMut W.clone W.services s x =
          ok (refresh, s2) ∧
      ∃ s', rules.Tcp.finalize W.asRef W.asMut W.clone W.services s2 b refresh = ok s' ∧
        Rel W s' { a with
          engine := TcpSpec.enqueue a.engine
            (TcpSpec.step a.engine.tcb a.choice a.engine.tcb.now ((below W.view x).event iss)) } := by
  obtain ⟨b, hb, base, text, -, -, before⟩ := before_spec W s a.engine.tcb rel.body
  obtain ⟨mid, quiet⟩ := rel.mid
  have ready := TcpSpec.Ready.of_mid inv stamp rel.positions rel.body.clock near (by norm_num)
  have inner : TcpSpec.Inner a.choice 2 a.engine.tcb :=
    TcpSpec.Inner.of_mid inv rel.positions rel.body.clock near (by simp [TcpSpec.innerSlack])
  have room : ∀ iss, (TcpSpec.guardedCore a.engine.tcb a.choice
      ((below W.view x).event iss)).1.deferredSegments.length ≤ a.engine.ipCapacity := fun _ =>
    TcpSpec.guardedCore_deferred_le_now a.engine a.choice _ inv.clear
      (TcpSpec.room_fits a.engine a.choice _ inv.clear free)
  obtain ⟨iss, fresh, cycle, s1, fx, hcore, split, mid1⟩ :=
    core s a a.engine.tcb mid quiet ready inner clip room
  have take : TcpSpec.TakeBelow W.source a.choice a.engine (below W.view x)
      (TcpSpec.enqueue a.engine
        (TcpSpec.step a.engine.tcb a.choice a.engine.tcb.now ((below W.view x).event iss))) := by
    refine ⟨iss, fresh, cycle, ?_⟩
    simp only [nb, Bool.false_eq_true, ↓reduceIte]
  have after := take.mid off inv near free
  have stamped := take.stamp off inv near free stamp
  obtain ⟨s', hfin, rel'⟩ := finalize_core W fin rel inv stamp near
    (by simp [TcpSpec.innerSlack]) cycle off after stamped before split mid1
  exact ⟨iss, fresh, cycle, b, hb, _, s1, hcore, s', hfin, rel'⟩

/-- An input from IP whose core meets `BelowCore` has its public step
theorem, over the finalizer's contract: a pending batch ends first unless
the input is a segment (RFC 9293 section 3.10.7.4), then the input's
event runs. `clip` is the core clip's guarantee at the input point, `True`
for every input but a segment. -/
theorem below_event_of_core (W : World B S) (x : types.Below B)
    (fin : FinalizeContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (core : BelowCore W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER x)
    (clip : BelowClipped W.view x) :
    BelowEventAt W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER x := by
  intro s a P L rel near inv stamp off free
  have flag : s.tcb.batch_pending = a.engine.tcb.batchPending := rel.body.tcb.batchPending
  by_cases ended : (a.engine.tcb.batchPending && !(below W.view x).isSegment) = true
  · -- The batch ends first.
    obtain ⟨s1, hs1, rel1⟩ := finish_batch_within W fin rel inv stamp off near
      (by simp [TcpSpec.innerSlack])
    have endB := inv.endBatch off
    have tcb1 : (TcpSpec.enqueue a.engine
        (TcpSpec.step a.engine.tcb a.choice a.engine.tcb.now .finishBatch)).tcb =
        (TcpSpec.step a.engine.tcb a.choice a.engine.tcb.now .finishBatch).1 :=
      TcpSpec.enqueue_tcb_clear _ _ inv.clear
    have moves := TcpSpec.step_moves a.choice a.engine.tcb.now (ev := .finishBatch) inv.wf.1
      rel.positions trivial
    rw [← tcb1] at moves
    have near1 := (TcpSpec.positions_step near (by norm_num) rel.positions endB.1.wf.1 moves).2
    have stamp1 := stamp.queue endB.1.fits
    have free1 := TcpSpec.finishBatch_free a.engine a.choice inv.clear free
    have nb : ((TcpSpec.enqueue a.engine
        (TcpSpec.step a.engine.tcb a.choice a.engine.tcb.now .finishBatch)).tcb.batchPending &&
        !(below W.view x).isSegment) = false := by
      rw [endB.2.1, Bool.false_and]
    obtain ⟨iss, fresh, cycle, b, hb, refresh, s2, hcore, s', hfin, rel'⟩ :=
      below_rest W x fin core clip (a := { a with engine := _ }) rel1 near1 endB.1 stamp1 off
        free1 nb
    refine ⟨s', _, ?_, ⟨iss, ?_, cycle, ?_⟩, rel'⟩
    · rw [below_event_unfold, flag, ended]
      simp only [↓reduceIte, hs1, bind_ok, hb, hcore]
      exact hfin
    · have pair := (TcpSpec.enqueue_queues a.engine
        (TcpSpec.step a.engine.tcb a.choice a.engine.tcb.now .finishBatch)).1
      have now := TcpSpec.enqueue_step_same a.engine a.choice .finishBatch
      simp only at fresh
      rw [pair, now] at fresh
      exact fresh
    · simp only [ended, ↓reduceIte]
  · -- No batch to end.
    have nb : (a.engine.tcb.batchPending && !(below W.view x).isSegment) = false := by
      simpa using ended
    obtain ⟨iss, fresh, cycle, b, hb, refresh, s2, hcore, s', hfin, rel'⟩ :=
      below_rest W x fin core clip rel (near.mono (by norm_num)) inv stamp off free nb
    refine ⟨s', _, ?_, ⟨iss, fresh, cycle, ?_⟩, rel'⟩
    · rw [below_event_unfold, flag, nb]
      simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, hb, hcore]
      exact hfin
    · simp only [nb, Bool.false_eq_true, ↓reduceIte]

#print axioms settled_guarded
#print axioms finalize_core
#print axioms command_event_of_core
#print axioms finish_batch_within
#print axioms finish_batch_event
#print axioms below_rest
#print axioms below_event_of_core
#print axioms finishBatch_core
#print axioms belowEvent_iff
#print axioms below_event_unfold
#print axioms command_core_of
#print axioms below_core_of

end TcpEngineRefines
