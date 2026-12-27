import FictionetLayerTcp.Groups.bound_to_peer
import CoreProofs.Lemmas.Loop.For
import Library
import FictionetLayerTcp.Groups.Tcp_persistent_listener_slot_loop

/-! # `Tcp::persistent_listener_slot`, the one place proofs read it

`persistent_listener_slot` answers the first row that still holds
`destination_port` from its passive OPEN for a segment arriving on `network`:
a row whose `listener_port` is that port, that is not released (`orphaned`),
that is not CLOSED, and whose bound local address covers the segment's
destination (`bound_to_peer`). A row in TIME-WAIT holds its port. With no
such row it answers `none`.

The search is `persistent_listener_slot_loop` from row 0, read through
`Loop.loopSearch_iff`: `SlotSkip` is what a row the search passes looks like,
`SlotHit` the row it stops at. `persistent_listener_slot_effect` states a run
as `PersistentListenerSlotRun`. It is the only proof that unfolds
`Tcp.persistent_listener_slot` or its loop. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- A row the search passes: no row, a row without a passive port, a row
holding another port, a released row, a CLOSED row, or a row whose bound
address does not cover the destination. -/
inductive SlotSkip (rows : Rw) (network : fictionet_proto_tcp.segment.Network) (port : U16) (i : Usize) :
    Prop
  | empty (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows i = ok none)
  | noPort {row : conn.Conn Bf Rn}
      (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows i = ok (some row))
      (listener : row.listener_port = none)
  | otherPort {row : conn.Conn Bf Rn} {held : U16}
      (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows i = ok (some row))
      (listener : row.listener_port = some held) (other : held ≠ port)
  | released {row : conn.Conn Bf Rn}
      (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows i = ok (some row))
      (listener : row.listener_port = some port) (orphaned : row.orphaned = true)
  | closed {row : conn.Conn Bf Rn}
      (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows i = ok (some row))
      (listener : row.listener_port = some port) (kept : row.orphaned = false)
      (state : row.incarnation.state = .Closed)
  | unbound {row : conn.Conn Bf Rn}
      (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows i = ok (some row))
      (listener : row.listener_port = some port) (kept : row.orphaned = false)
      (state : row.incarnation.state ≠ .Closed)
      (bound : bound_to_peer row.bound network = ok false)

/-- The row the search stops at: it holds the port, is kept, is not CLOSED and
covers the destination. -/
inductive SlotHit (rows : Rw) (network : fictionet_proto_tcp.segment.Network) (port : U16) (i : Usize) :
    Option Usize → Prop
  | holds {row : conn.Conn Bf Rn}
      (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows i = ok (some row))
      (listener : row.listener_port = some port) (kept : row.orphaned = false)
      (state : row.incarnation.state ≠ .Closed)
      (bound : bound_to_peer row.bound network = ok true) :
      SlotHit rows network port i (some i)

/-- A run of `Tcp::persistent_listener_slot`: the row count it read, and the
search over the rows below it from row 0. -/
inductive PersistentListenerSlotRun (s : Tcp M Bf Rn Rw Ow)
    (network : fictionet_proto_tcp.segment.Network) (port : U16) : Option Usize → Prop
  | scan {n : Usize} {out : Option Usize}
      (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
      (search : Loop.LoopFirst n (SlotSkip mem s.rows network port) (SlotHit mem s.rows network port)
        none 0#usize out) :
      PersistentListenerSlotRun s network port out

/-- One iteration of the loop, given the row count. -/
private theorem loop_iff (s : Tcp M Bf Rn Rw Ow) (network : fictionet_proto_tcp.segment.Network)
    (port : U16) {n : Usize}
    (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (start : Usize) (out : Option Usize) :
    Tcp.persistent_listener_slot_loop mem s network port start = ok out ↔
      Loop.LoopFirst n (SlotSkip mem s.rows network port) (SlotHit mem s.rows network port)
        none start out := by
  refine Loop.loopSearch_iff (Tcp.persistent_listener_slot_loop mem s network port) n
    (SlotSkip mem s.rows network port) (SlotHit mem s.rows network port) none ?_ ?_ start out
  · intro i result past
    rw [Tcp.persistent_listener_slot_loop.eq_def]
    simp only [count, bind_ok, show ¬ (i < n) from past, ↓reduceIte, Result.ok.injEq, eq_comm]
  · intro i next result below inc
    rw [Tcp.persistent_listener_slot_loop.eq_def]
    simp only [count, bind_ok, show i < n from below, ↓reduceIte]
    constructor
    · intro run
      obtain ⟨o, read, run⟩ := Library.bind_ok_inv run
      cases o with
      | none =>
        simp only [inc, bind_ok] at run
        exact Or.inr ⟨.empty read, run⟩
      | some row =>
        simp only at run
        cases listener : row.listener_port with
        | none =>
          simp only [listener, inc, bind_ok] at run
          exact Or.inr ⟨.noPort read listener, run⟩
        | some held =>
          simp only [listener] at run
          by_cases same : held = port
          · subst same
            simp only [↓reduceIte] at run
            cases kept : row.orphaned with
            | true =>
              simp only [kept, ↓reduceIte, inc, bind_ok] at run
              exact Or.inr ⟨.released read listener kept, run⟩
            | false =>
              simp only [kept, Bool.false_eq_true, ↓reduceIte] at run
              split at run
              next st =>
                simp only [bind_ok, ↓reduceIte, inc] at run
                exact Or.inr ⟨.closed read listener kept st, run⟩
              all_goals
                rename_i st
                have open_ : row.incarnation.state ≠ .Closed := by rw [st]; exact fun h => by cases h
                simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at run
                obtain ⟨b, bound, run⟩ := Library.bind_ok_inv run
                cases b with
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte, inc, bind_ok] at run
                  exact Or.inr ⟨.unbound read listener kept open_ bound, run⟩
                | true =>
                  simp only [↓reduceIte] at run
                  cases Library.ok_inj run
                  exact Or.inl (.holds read listener kept open_ bound)
          · simp only [same, ↓reduceIte, inc, bind_ok] at run
            exact Or.inr ⟨.otherPort read listener same, run⟩
    · rintro (hit | ⟨skip, rest⟩)
      · cases hit with
        | holds read listener kept state bound =>
          simp only [read, bind_ok, listener, ↓reduceIte, kept, Bool.false_eq_true]
          split
          next st => exact absurd st state
          all_goals simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, bound]
      · cases skip with
        | empty read => simpa only [read, bind_ok, inc] using rest
        | noPort read listener => simpa only [read, bind_ok, listener, inc] using rest
        | otherPort read listener other =>
          simpa only [read, bind_ok, listener, other, ↓reduceIte, inc] using rest
        | released read listener kept =>
          simpa only [read, bind_ok, listener, ↓reduceIte, kept, inc] using rest
        | closed read listener kept state =>
          simpa only [read, bind_ok, listener, ↓reduceIte, kept, Bool.false_eq_true, state, inc]
            using rest
        | unbound read listener kept state bound =>
          simp only [read, bind_ok, listener, ↓reduceIte, kept, Bool.false_eq_true]
          split
          next st => exact absurd st state
          all_goals simpa only [bind_ok, Bool.false_eq_true, ↓reduceIte, bound, inc] using rest

/-- The effect lemma of `Tcp::persistent_listener_slot`. -/
theorem persistent_listener_slot_effect (s : Tcp M Bf Rn Rw Ow)
    (network : fictionet_proto_tcp.segment.Network) (port : U16) (out : Option Usize) :
    Tcp.persistent_listener_slot mem s network port = ok out ↔
      PersistentListenerSlotRun mem s network port out := by
  unfold Tcp.persistent_listener_slot
  constructor
  · intro run
    have unfolded := run
    rw [Tcp.persistent_listener_slot_loop.eq_def] at unfolded
    obtain ⟨n, count, -⟩ := Library.bind_ok_inv unfolded
    exact .scan count ((loop_iff mem s network port count 0#usize out).mp run)
  · intro run
    cases run with
    | scan count search => exact (loop_iff mem s network port count 0#usize out).mpr search

end TcpEffect
