import FictionetLayerTcp.Groups.bound_to
import CoreProofs.Lemmas.Loop.For
import Library
import FictionetLayerTcp.Groups.Tcp_connection_loop
import FictionetLayerTcp.Groups.matches_row

/-! Read one iteration of `Tcp.connection_loop` through its translation. -/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

theorem Tcp.connection_loop_eq
    {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (t : Clause0_Rows) (ends : conn.Ends) (count : Std.Usize) («at» : Std.Usize) :
    fictionet_layer_tcp.Tcp.connection_loop memoryMemoryInst t ends count «at» =
      ((do
      if «at» < count
      then
        let o ←
          memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
            t «at»
        match o with
        | none =>
          let at1 ← «at» + 1#usize
          Tcp.connection_loop memoryMemoryInst t ends count at1
        | some row =>
          let m ← matches_row row ends
          let b ←
            match m with
            | Match.Connection => ok true
            | Match.Listener => ok false
            | Match.No => ok false
          if b
          then ok (some «at»)
          else
            let at1 ← «at» + 1#usize
            Tcp.connection_loop memoryMemoryInst t ends count at1
      else ok none
      ) : Result (Option Std.Usize)) := fictionet_layer_tcp.Tcp.connection_loop.eq_def memoryMemoryInst t ends count «at»

section Scan

variable {M B E R O : Type} (mem : memory.Memory M B E R O)

inductive ConnectionSkip (rows : R) (ends : conn.Ends) (i : Usize) : Prop
  | empty (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows i = ok none)
  | other {row : conn.Conn B E} {kind : Match}
      (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows i = ok (some row))
      (matched : matches_row row ends = ok kind) (different : kind ≠ .Connection)

inductive ConnectionHit (rows : R) (ends : conn.Ends) (i : Usize) : Option Usize → Prop
  | found {row : conn.Conn B E}
      (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows i = ok (some row))
      (matched : matches_row row ends = ok .Connection) :
      ConnectionHit rows ends i (some i)

abbrev ConnectionLoopRun (rows : R) (ends : conn.Ends) (count start : Usize)
    (out : Option Usize) : Prop :=
  Loop.LoopFirst count (ConnectionSkip mem rows ends) (ConnectionHit mem rows ends) none start out

theorem connection_loop_effect (rows : R) (ends : conn.Ends) (count start : Usize)
    (out : Option Usize) :
    Tcp.connection_loop mem rows ends count start = ok out ↔
      ConnectionLoopRun mem rows ends count start out := by
  refine Loop.loopSearch_iff (Tcp.connection_loop mem rows ends count) count
    (ConnectionSkip mem rows ends) (ConnectionHit mem rows ends) none ?_ ?_ start out
  · intro i result past
    rw [Tcp.connection_loop_eq]
    simp only [show ¬ (i < count) from past, ↓reduceIte, Result.ok.injEq, eq_comm]
  · intro i next result below inc
    rw [Tcp.connection_loop_eq]
    simp only [show i < count from below, ↓reduceIte]
    constructor
    · intro run
      obtain ⟨row, read, run⟩ := Library.bind_ok_inv run
      cases row with
      | none =>
        rw [inc, bind_ok] at run
        exact Or.inr ⟨.empty (read := read), run⟩
      | some row =>
        obtain ⟨matchKind, matched, run⟩ := Library.bind_ok_inv run
        cases matchKind with
        | Connection =>
          simp only [bind_ok, ↓reduceIte] at run
          replace run : some i = result := Library.ok_inj run
          subst result
          exact Or.inl (.found (read := read) (matched := matched))
        | Listener | No =>
          simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, inc] at run
          exact Or.inr ⟨.other (read := read) (matched := matched) (different := by intro impossible; cases impossible), run⟩
    · intro run
      rcases run with found | ⟨skipped, rest⟩
      · match found with
        | .found (read := read) (matched := matched) =>
          simp only [read, bind_ok, matched, ↓reduceIte]
      · match skipped with
        | .empty (read := read) =>
          simpa only [read, bind_ok, inc] using rest
        | .other (kind := kind) (read := read) (matched := matched) (different := different) =>
          simp only [read, bind_ok, matched]
          cases kind
          · exact (different rfl).elim
          all_goals simpa only [bind_ok, Bool.false_eq_true, ↓reduceIte, inc] using rest

end Scan
end TcpEffect
