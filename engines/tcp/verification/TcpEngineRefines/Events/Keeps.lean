import TcpEngineRefines.Trunk

/-! # Events that write only the TCB

Many event cores change only `control.Tcb` and stage a notice or two
(`passive_open`, the settings, the error answers). `Keeps t t'` lists the
spec fields `Body` reads besides `TcbRel`: the receive window, the send
buffer and retransmission queue, the timestamp records, the scoreboard,
the deferred segments, the retained SYN, the option costs, the queue
size and the clock. `mid_tcb` moves the relation in the middle of an
event to a new engine TCB `tc` and spec TCB `t'` that keep those fields.

`state_eq_spec` is the translated `PartialEq` of `types::State`, and
`state_closed` reads it through the view.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-- The spec fields `Body` reads besides `TcbRel`. -/
structure Keeps (t t' : TcpSpec.Tcb) : Prop where
  rcvNext : t'.rcvNext = t.rcvNext
  /-- The receive window's cursor is RCV.NXT less the FIN (fork A's
  `WindowView.next`, decision 4). -/
  peerFin : t'.peerFin = t.peerFin
  ready : t'.ready = t.ready
  held : t'.held = t.held
  outstanding : t'.outstanding = t.outstanding
  tsHistory : t'.tsHistory = t.tsHistory
  sndUna : t'.sndUna = t.sndUna
  sndNext : t'.sndNext = t.sndNext
  unsent : t'.unsent = t.unsent
  sendCapacity : t'.sendCapacity = t.sendCapacity
  peerSacks : t'.peerSacks = t.peerSacks
  deferredSegments : t'.deferredSegments = t.deferredSegments
  retainedSyn : t'.retainedSyn = t.retainedSyn
  ipOptionOctets : t'.ipOptionOctets = t.ipOptionOctets
  sentCapacity : t'.sentCapacity = t.sentCapacity
  now : t'.now = t.now
  finSeq : t'.finSeq = t.finSeq
  /-- `SendShape.fin` reads it. -/
  closeQueued : t'.closeQueued = t.closeQueued
  /-- `Body.recvFits` reads it. -/
  receiveCapacity : t'.receiveCapacity = t.receiveCapacity

/-- The send cursor keeps across a TCB edit that keeps `Keeps`' fields and
enters a state holding sequence space only from one that held it. A move
into a sending state from one that did not (the handshake) establishes the
cursor itself. -/
theorem SendCursor.keep {t t' : TcpSpec.Tcb} (k : Keeps t t')
    (st : TcpSpec.holdsSequence t'.state = true → TcpSpec.holdsSequence t.state = true)
    (base : Int) (text : List UInt8) (c : SendCursor base text t) : SendCursor base text t' := by
  intro h
  rw [k.sndNext, k.unsent, k.finSeq]
  exact c (st h)

/-- The send side's shape keeps across a TCB edit that keeps `Keeps`'
fields and neither enters nor leaves the states that hold sequence space.
An edit that does (the handshake, `flush`, `sendFin`) proves it itself. -/
theorem SendShape.keep {t t' : TcpSpec.Tcb} (k : Keeps t t')
    (st : TcpSpec.holdsSequence t'.state = TcpSpec.holdsSequence t.state)
    (base : Int) (text : List UInt8) (c : SendShape base text t) : SendShape base text t' :=
  { cursor := SendCursor.keep k (fun h => st ▸ h) base text c.cursor
    packed := by rw [k.outstanding]; exact c.packed
    fin := by rw [k.finSeq, k.closeQueued, k.unsent]; exact c.fin
    quiet := fun h => by rw [k.finSeq]; exact c.quiet (st ▸ h) }

/-- What `Body` reads besides `TcbRel` and the send side's shape: `Keeps`
less `finSeq` and `closeQueued`, which only `SendShape` reads. An edit that
queues a close (`.close`) changes `closeQueued` and proves the shape itself. -/
structure KeepsBody (t t' : TcpSpec.Tcb) : Prop where
  rcvNext : t'.rcvNext = t.rcvNext
  peerFin : t'.peerFin = t.peerFin
  ready : t'.ready = t.ready
  held : t'.held = t.held
  outstanding : t'.outstanding = t.outstanding
  tsHistory : t'.tsHistory = t.tsHistory
  sndUna : t'.sndUna = t.sndUna
  sndNext : t'.sndNext = t.sndNext
  unsent : t'.unsent = t.unsent
  sendCapacity : t'.sendCapacity = t.sendCapacity
  peerSacks : t'.peerSacks = t.peerSacks
  deferredSegments : t'.deferredSegments = t.deferredSegments
  retainedSyn : t'.retainedSyn = t.retainedSyn
  ipOptionOctets : t'.ipOptionOctets = t.ipOptionOctets
  sentCapacity : t'.sentCapacity = t.sentCapacity
  now : t'.now = t.now
  receiveCapacity : t'.receiveCapacity = t.receiveCapacity

theorem Keeps.body {t t' : TcpSpec.Tcb} (k : Keeps t t') : KeepsBody t t' :=
  ⟨k.rcvNext, k.peerFin, k.ready, k.held, k.outstanding, k.tsHistory, k.sndUna, k.sndNext,
    k.unsent, k.sendCapacity, k.peerSacks, k.deferredSegments, k.retainedSyn, k.ipOptionOctets,
    k.sentCapacity, k.now, k.receiveCapacity⟩

/-- The relation in the middle of an event moves to a new engine TCB `tc`
related to a spec TCB `t'` that keeps what the rest of `Body` reads
(`KeepsBody`), given that the send side's shape keeps. -/
theorem mid_body {W : World B S}
    {s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t t' : TcpSpec.Tcb} {rel fx : List TcpSpec.Effect} {tc : control.Tcb}
    (mid : Mid W s a t rel fx) (r : TcbRel tc t') (k : KeepsBody t t')
    (cur : ∀ base text, SendShape base text t → SendShape base text t') :
    Mid W { s with tcb := tc } a t' rel fx := by
  have b := mid.body
  have o := mid.outlets
  have f := mid.frame
  have hl : liveStamps t' = liveStamps t := by
    unfold liveStamps; rw [k.tsHistory, k.sndUna]
  have hb : TcpSpec.currentBoard t' = TcpSpec.currentBoard t := by
    unfold TcpSpec.currentBoard; rw [k.peerSacks, k.sndUna, k.sndNext]
  have w := b.window
  have bd := b.board
  refine
    { body := ⟨r, ⟨w.shape, w.runs, by rw [k.rcvNext, k.peerFin]; exact w.next,
          by rw [k.ready]; exact w.ready, by rw [k.held]; exact w.held⟩, ?_,
        by rw [k.sendCapacity]; exact b.gather,
        ⟨bd.words, by rw [k.sndNext, k.sndUna]; exact bd.span, by rw [k.sndUna]; exact bd.una,
          by rw [k.sndUna, k.sndNext, hb]; exact bd.marked,
          by rw [k.sndUna, k.sndNext]; exact bd.clear, bd.count⟩,
        b.deferredLen, b.deferredFull, by rw [k.deferredSegments]; exact b.deferred,
        b.deferredExact,
        by rw [k.retainedSyn]; exact b.retained, b.retainedExact, b.retainedFormed,
        by rw [k.ipOptionOctets]; exact b.options,
        by rw [k.sentCapacity]; exact b.sentCapacity, by rw [k.now]; exact b.clock,
        by rw [k.receiveCapacity]; exact b.recvFits, by rw [k.sendCapacity]; exact b.sackFits⟩
      outlets := ⟨o.ip, o.user⟩
      frame := ⟨f.pair, f.ipCapacity, f.userCapacity, f.batchReserve, f.choice, f.serves,
        f.recv, f.deferFits⟩
      staged := mid.staged
      releasing := mid.releasing
      released := mid.released
      owed := mid.owed }
  obtain ⟨base, text, rv, sv, hu, hu2, htext, c⟩ := b.send
  rw [hl, k.outstanding, k.unsent]
  exact ⟨base, text, rv, sv, hu, hu2, htext, cur base text c⟩

/-- `mid_body` for an edit that keeps every field of `Keeps`
(`SendShape.keep` for most edits). -/
theorem mid_tcb {W : World B S}
    {s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t t' : TcpSpec.Tcb} {rel fx : List TcpSpec.Effect} {tc : control.Tcb}
    (mid : Mid W s a t rel fx) (r : TcbRel tc t') (k : Keeps t t')
    (cur : ∀ base text, SendShape base text t → SendShape base text t') :
    Mid W { s with tcb := tc } a t' rel fx :=
  mid_body mid r k.body cur

/-- The translated `PartialEq` of `types::State`. -/
theorem state_eq_spec (x y : types.State) :
    types.State.Insts.CoreCmpPartialEqState.eq x y = ok (decide (state x = state y)) := by
  cases x <;> cases y <;> simp [types.State.Insts.CoreCmpPartialEqState.eq, types.State.read_discriminant, state]

/-- The engine compares states as the spec does. -/
theorem state_is {x y : types.State} {st : TcpSpec.State} (h : state x = st) :
    types.State.Insts.CoreCmpPartialEqState.eq x y = ok (decide (st = state y)) := by
  rw [state_eq_spec, h]

/-- RFC 6298 rule 5.7 reads the state only while the handshake is open:
`RttRel` keeps across a move to any other state. -/
theorem RttRel.leave {r : rtt.Tcp} {cfg : rtt.TcpConfig} {ceiling : Option U64}
    {a : TcpSpec.Rtt} {syn : Bool} {st st' : TcpSpec.State}
    (rel : RttRel r cfg ceiling a syn st) (opened : ¬ (st' = .synSent ∨ st' = .synReceived)) :
    RttRel r cfg ceiling a syn st' :=
  ⟨rel.valid, rel.bounded, rel.estimate, rel.rto, rel.granularity, rel.minimum, rel.maximum,
    rel.ceiling, rel.shortSyn, fun _ h => absurd h opened⟩

#print axioms mid_body
#print axioms mid_tcb
#print axioms state_eq_spec

end TcpEngineRefines
