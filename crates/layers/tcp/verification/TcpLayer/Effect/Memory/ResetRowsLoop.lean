import FictionetLayerTcp.Groups.memory_reset_rows_loop
import CoreProofs.Lemmas.Loop.For
import Library

/-! The row reset is a fold. It keeps an empty place and resets a present
row before putting it back. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

inductive ResetRowsStep {B E R : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (rowsI : fictionet_core.layer.Rows R (conn.Conn B E)) (i : Usize) (rows : R) : R → Prop
  | empty {back : Option (conn.Conn B E) → R}
      (read : rowsI.row_mut rows i = ok (none, back)) :
      ResetRowsStep bR bM eR eM rowsI i rows (back none)
  | present {back : Option (conn.Conn B E) → R} {row cleared : conn.Conn B E}
      (read : rowsI.row_mut rows i = ok (some row, back))
      (reset : conn.Conn.reset_closed_in_place bR bM eR eM row = ok cleared) :
      ResetRowsStep bR bM eR eM rowsI i rows (back (some cleared))

abbrev ResetRowsLoopRun {B E R : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (rowsI : fictionet_core.layer.Rows R (conn.Conn B E))
    (count start : Usize) (rows out : R) : Prop :=
  Loop.LoopFold count (ResetRowsStep bR bM eR eM rowsI) start rows out

theorem reset_rows_loop_effect {B E R : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {rowsI : fictionet_core.layer.Rows R (conn.Conn B E)}
    (count start : Usize) (rows out : R) :
    memory.reset_rows_loop bR bM eR eM rowsI rows count start = ok out ↔
      ResetRowsLoopRun bR bM eR eM rowsI count start rows out := by
  refine Loop.loopFold_iff (fun current i => memory.reset_rows_loop bR bM eR eM rowsI current count i)
    count (ResetRowsStep bR bM eR eM rowsI) ?_ ?_ start rows out
  · intro current i result past
    conv_lhs => rw [memory.reset_rows_loop]
    simp only [show ¬ (i < count) from past, ↓reduceIte, Result.ok.injEq, eq_comm]
  · intro current i next result below inc
    conv_lhs => rw [memory.reset_rows_loop]
    simp only [show i < count from below, ↓reduceIte]
    constructor
    · intro run
      obtain ⟨row, back, read, run⟩ := Library.bind_pair_ok_inv run
      cases row with
      | none =>
        rw [bind_ok, inc, bind_ok] at run
        exact ⟨back none, .empty (read := read), run⟩
      | some row =>
        obtain ⟨after, changed, run⟩ := Library.bind_ok_inv run
        obtain ⟨cleared, reset, placed⟩ := Library.bind_ok_inv changed
        obtain rfl := Library.ok_inj placed
        rw [inc, bind_ok] at run
        exact ⟨back (some cleared), .present (read := read) (reset := reset), run⟩
    · rintro ⟨_, step, rest⟩
      cases step with
      | empty read =>
        rw [read, Library.bind_ok_pair]
        simpa only [bind_ok, inc] using rest
      | present read reset =>
        rw [read, Library.bind_ok_pair]
        simpa only [bind_ok, reset, inc] using rest

end TcpEffect
