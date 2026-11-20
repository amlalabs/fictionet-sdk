import TcpEngineRefines.Rel
import TcpEngineRefines.Outlets

/-! # The two outlets against the machine, through `Rel`

`up_rel` and `down_rel` are the outlet halves of `Machines.Refines`
(`SourceRefines`, CROSS-H2: one observation through a state-changing step).
From any related pair, one translated pull of the application's notices
(of the requests for IP) returns the head of the spec machine's queue,
is the machine's `upOut.give` (`downOut.give`) of that item, and leaves
the engine related to the machine state after the give: the same
connection, the queue less its head, and the item added to the trace.
The pull changes no other part of the engine (`drainUser_refines`,
`drainIp_refines`).
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-- One pull of the application's notices is the machine's `upOut.give`
of the spec queue's head, and keeps `Rel`. -/
theorem up_rel (W : World B S) (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (a : TcpSpec.Shell) (rel : Rel W s a) :
    ∃ o s', TcpConnection.Insts.Fictionet_coreSourceUpNotice.next W.asRef W.asMut W.clone W.services s =
        ok (o, s') ∧ o.map (notice W.view) = a.engine.userQueue.head? ∧
      ∃ a', TcpSpec.upOut.give a (o.map (notice W.view)) a' ∧ Rel W s' a' := by
  obtain ⟨xs, held, queue⟩ := rel.outlets.user
  obtain ⟨o, s', next, ho, hs', held', -, -⟩ :=
    drainUser_refines W.asRef W.asMut W.clone W.services W.source s a.engine (notice W.view) xs
      held queue
  have head : o.map (notice W.view) = a.engine.userQueue.head? := by
    rw [queue, ho]; cases xs <;> rfl
  refine ⟨o, s', next, head, _, ⟨head, rfl⟩, ?_⟩
  rw [hs']
  have b := rel.body
  have f := rel.frame
  refine ⟨⟨b.tcb, b.window, b.send, b.gather, b.board, b.deferredLen, b.deferredFull, b.deferred, b.deferredExact,
    b.retained, b.retainedExact, b.retainedFormed, b.options, b.sentCapacity, b.clock, b.recvFits, b.sackFits⟩,
    ⟨rel.outlets.ip, xs.tail, held', ?_⟩,
    ⟨f.pair, f.ipCapacity, f.userCapacity, f.batchReserve, f.choice, f.serves, f.recv,
      f.deferFits⟩, rel.idle, rel.owed,
    rel.stale, rel.positions, ⟨rel.cached.spent⟩⟩
  show a.engine.userQueue.drop 1 = xs.tail.map (notice W.view)
  rw [queue]; cases xs <;> rfl

/-- One pull of the requests for IP is the machine's `downOut.give` of the
spec queue's head, and keeps `Rel`. -/
theorem down_rel (W : World B S) (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (a : TcpSpec.Shell) (rel : Rel W s a) :
    ∃ o s', TcpConnection.Insts.Fictionet_coreSourceDownIpOutput.next W.asRef W.asMut W.clone W.services s =
        ok (o, s') ∧ o.map (ipOutput W.view W.pair) = a.engine.ipQueue.head? ∧
      ∃ a', TcpSpec.downOut.give a (o.map (ipOutput W.view W.pair)) a' ∧ Rel W s' a' := by
  obtain ⟨xs, held, queue⟩ := rel.outlets.ip
  obtain ⟨o, s', next, ho, hs', held', -, -⟩ :=
    drainIp_refines W.asRef W.asMut W.clone W.services W.source s a.engine
      (ipOutput W.view W.pair) xs held queue
  have head : o.map (ipOutput W.view W.pair) = a.engine.ipQueue.head? := by
    rw [queue, ho]; cases xs <;> rfl
  refine ⟨o, s', next, head, _, ⟨head, rfl⟩, ?_⟩
  rw [hs']
  have b := rel.body
  have f := rel.frame
  refine ⟨⟨b.tcb, b.window, b.send, b.gather, b.board, b.deferredLen, b.deferredFull, b.deferred, b.deferredExact,
    b.retained, b.retainedExact, b.retainedFormed, b.options, b.sentCapacity, b.clock, b.recvFits, b.sackFits⟩,
    ⟨⟨xs.tail, held', ?_⟩, rel.outlets.user⟩,
    ⟨f.pair, f.ipCapacity, f.userCapacity, f.batchReserve, f.choice, f.serves, f.recv,
      f.deferFits⟩, rel.idle, rel.owed,
    rel.stale, rel.positions, ⟨rel.cached.spent⟩⟩
  show a.engine.ipQueue.drop 1 = xs.tail.map (ipOutput W.view W.pair)
  rw [queue]; cases xs <;> rfl

#print axioms up_rel
#print axioms down_rel

end TcpEngineRefines
