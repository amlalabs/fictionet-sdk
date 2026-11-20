import TcpEngineRefines.Events.Keeps

/-! # The relation across a receive-side edit

`mid_tcb` moves `Mid` to a new engine TCB when the spec TCB keeps every
field the rest of `Body` reads, RCV.NXT and the receive window included. A
receive core moves RCV.NXT, `ready` and `held` with the window, and taking
the peer's FIN sets `peerFin`. `mid_recv` takes the new window with its
`WindowView` and asks `KeepsRecv`: `Keeps` less those four fields.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-- `Keeps` less RCV.NXT, `peerFin`, `ready` and `held`, which the
receive window carries (`WindowView`). -/
structure KeepsRecv (t t' : TcpSpec.Tcb) : Prop where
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
  closeQueued : t'.closeQueued = t.closeQueued
  receiveCapacity : t'.receiveCapacity = t.receiveCapacity

/-- Every `Keeps` is a `KeepsRecv`. -/
theorem Keeps.recv {t t' : TcpSpec.Tcb} (k : Keeps t t') : KeepsRecv t t' :=
  ⟨k.outstanding, k.tsHistory, k.sndUna, k.sndNext, k.unsent, k.sendCapacity, k.peerSacks,
    k.deferredSegments, k.retainedSyn, k.ipOptionOctets, k.sentCapacity, k.now, k.finSeq,
    k.closeQueued, k.receiveCapacity⟩

/-- The send side's shape keeps across a receive edit that neither enters
nor leaves the states that hold sequence space. -/
theorem SendShape.keepRecv {t t' : TcpSpec.Tcb} (k : KeepsRecv t t')
    (st : TcpSpec.holdsSequence t'.state = TcpSpec.holdsSequence t.state)
    (base : Int) (text : List UInt8) (c : SendShape base text t) : SendShape base text t' :=
  { cursor := fun h => by rw [k.sndNext, k.unsent, k.finSeq]; exact c.cursor (st ▸ h)
    packed := by rw [k.outstanding]; exact c.packed
    fin := by rw [k.finSeq, k.closeQueued, k.unsent]; exact c.fin
    quiet := fun h => by rw [k.finSeq]; exact c.quiet (st ▸ h) }

/-- The relation in the middle of an event moves to a new engine TCB and
receive window related to a spec TCB that keeps the rest of `Body`, given
that the send side's shape keeps (`SendShape.keepRecv` for most edits). -/
theorem mid_recv {W : World B S}
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t t' : TcpSpec.Tcb} {rel fx : List TcpSpec.Effect} {tc : control.Tcb}
    {w : receive.Window RECV RECV_WORDS}
    (mid : Mid W s a t rel fx) (r : TcbRel tc t') (wv : WindowView w t') (k : KeepsRecv t t')
    (cur : ∀ base text, SendShape base text t → SendShape base text t') :
    Mid W { s with tcb := tc, window := w } a t' rel fx := by
  have b := mid.body
  have o := mid.outlets
  have f := mid.frame
  have hl : liveStamps t' = liveStamps t := by
    unfold liveStamps; rw [k.tsHistory, k.sndUna]
  have hb : TcpSpec.currentBoard t' = TcpSpec.currentBoard t := by
    unfold TcpSpec.currentBoard; rw [k.peerSacks, k.sndUna, k.sndNext]
  have bd := b.board
  refine
    { body := ⟨r, wv, ?_,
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

#print axioms mid_recv

end TcpEngineRefines
