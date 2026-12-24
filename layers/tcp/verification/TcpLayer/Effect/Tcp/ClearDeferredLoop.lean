import FictionetLayerTcp.Groups.Tcp_clear_deferred_loop
import CoreProofs.Lemmas.Loop.For
import Library
import TcpLayer.Effect.Alive.PutOff

/-! Read one iteration of `Tcp.clear_deferred_loop` through its translation. -/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem Tcp.clear_deferred_loop_eq
    {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (t : Clause0_Rows) (count : Std.Usize) («at» : Std.Usize) :
    fictionet_layer_tcp.Tcp.clear_deferred_loop memoryMemoryInst t count «at» =
      ((do
      if «at» < count
      then
        let (o, row_mut_back) ←
          memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut
            t «at»
        let t1 ←
          match o with
          | none => ok (row_mut_back none)
          | some row =>
            do
            let i ← lift (row.incarnation.cold_mask &&& conn.COLD_DEFERRED)
            if i != 0#u8
            then
              let row1 ←
                alive.Conn.put_off
                  memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
                  memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
                  memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
                  memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst row false
              ok (row_mut_back (some { row1 with owes := true }))
            else ok (row_mut_back o)
        let at1 ← «at» + 1#usize
        Tcp.clear_deferred_loop memoryMemoryInst t1 count at1
      else ok t
      ) : Result Clause0_Rows) := fictionet_layer_tcp.Tcp.clear_deferred_loop.eq_def memoryMemoryInst t count «at»

section Scan

variable {M B E R O : Type} (mem : memory.Memory M B E R O)

/-- Move a deferred row into the ordinary output queue. -/
def clearDeferredRow (row : conn.Conn B E) : conn.Conn B E :=
  if (row.incarnation.cold_mask &&& conn.COLD_DEFERRED) != 0#u8 then
    { putOff false row with owes := true }
  else row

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
    rw [Tcp.clear_deferred_loop_eq]
    simp only [show ¬ (i < count) from past, ↓reduceIte, Result.ok.injEq, eq_comm]
  · intro rows i next result below inc
    rw [Tcp.clear_deferred_loop_eq]
    simp only [show i < count from below, ↓reduceIte]
    constructor
    · intro run
      obtain ⟨slot, back, read, run⟩ := Library.bind_pair_ok_inv run
      refine ⟨back (slot.map clearDeferredRow), .read (read := read), ?_⟩
      cases slot with
      | none => simpa only [Option.map_none, bind_ok, inc] using run
      | some row =>
        by_cases marked : (row.incarnation.cold_mask &&& conn.COLD_DEFERRED) != 0#u8
        · simpa only [Option.map_some, clearDeferredRow, marked, ↓reduceIte, lift, bind_ok, put_off_eq, inc] using run
        · simpa only [Option.map_some, clearDeferredRow, marked, Bool.false_eq_true, ↓reduceIte, lift, bind_ok, put_off_eq, inc] using run
    · rintro ⟨_, step, rest⟩
      cases step with
      | @read slot back read =>
        rw [read, Library.bind_ok_pair]
        cases slot with
        | none => simpa only [Option.map_none, bind_ok, inc] using rest
        | some row =>
          by_cases marked : (row.incarnation.cold_mask &&& conn.COLD_DEFERRED) != 0#u8
          · simpa only [Option.map_some, clearDeferredRow, marked, ↓reduceIte, lift, bind_ok, put_off_eq, inc] using rest
          · simpa only [Option.map_some, clearDeferredRow, marked, Bool.false_eq_true, ↓reduceIte, lift, bind_ok, put_off_eq, inc] using rest

end Scan
end TcpEffect
