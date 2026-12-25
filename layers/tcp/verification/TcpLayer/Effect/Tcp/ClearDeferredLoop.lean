import FictionetLayerTcp.Groups.Tcp_clear_deferred_loop
import TcpLayer.Effect.Conn.Unblocked
import CoreProofs.Lemmas.Loop.For
import Library

/-! Read one iteration of `Tcp.clear_deferred_loop` through its translation. -/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

section Scan

variable {M B E R O : Type} (mem : memory.Memory M B E R O)

inductive ClearDeferredStep (i : Usize) (rows : R) : R → Prop
  | read {slot : Option (conn.Conn B E)} {back : Option (conn.Conn B E) → R}
      (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut rows i = ok (slot, back)) :
      ClearDeferredStep i rows (back (slot.map clearDeferredRow))

abbrev ClearDeferredLoopRun (count start : Usize) (initial out : R) : Prop :=
  Loop.LoopFold count (ClearDeferredStep mem) start initial out

theorem clear_deferred_loop_effect (count start : Usize) (initial out : R) :
    Tcp.clear_deferred_loop mem initial count start = ok out ↔
      ClearDeferredLoopRun mem count start initial out := by
  refine Loop.loopFold_iff (fun rows i => Tcp.clear_deferred_loop mem rows count i)
    count (ClearDeferredStep mem) ?_ ?_ start initial out
  · intro rows i result past
    rw [Tcp.clear_deferred_loop.eq_def]
    simp only [show ¬ (i < count) from past, ↓reduceIte, Result.ok.injEq, eq_comm]
  · intro rows i next result below inc
    rw [Tcp.clear_deferred_loop.eq_def]
    simp only [show i < count from below, ↓reduceIte]
    constructor
    · intro run
      obtain ⟨slot, back, read, run⟩ := Library.bind_pair_ok_inv run
      refine ⟨back (slot.map clearDeferredRow), .read (read := read), ?_⟩
      cases slot with
      | none => simpa only [Option.map_none, bind_ok, inc] using run
      | some row => simpa only [unblocked_eq, Option.map_some, bind_ok, inc] using run
    · rintro ⟨_, step, rest⟩
      cases step with
      | @read slot back read =>
        rw [read, Library.bind_ok_pair]
        cases slot with
        | none => simpa only [Option.map_none, bind_ok, inc] using rest
        | some row => simpa only [unblocked_eq, Option.map_some, bind_ok, inc] using rest

end Scan
end TcpEffect
