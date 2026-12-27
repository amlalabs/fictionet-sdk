import TcpLayer.Effect.Memory.ResetRowsLoop
import Library

/-! The arena's row count sets the bound for resetting its occupied places. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

inductive ResetRowsRun {B E R : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (rowsI : fictionet_core.layer.Rows R (conn.Conn B E))
    (rows out : R) : Prop
  | reset {count : Usize} (count_read : rowsI.count rows = ok count)
      (fold : ResetRowsLoopRun bR bM eR eM rowsI count 0#usize rows out)

theorem reset_rows_effect {B E R : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {rowsI : fictionet_core.layer.Rows R (conn.Conn B E)}
    {rows out : R} :
    memory.reset_rows bR bM eR eM rowsI rows = ok out ↔
      ResetRowsRun bR bM eR eM rowsI rows out := by
  unfold memory.reset_rows
  constructor
  · intro run
    obtain ⟨count, read, fold⟩ := Library.bind_ok_inv run
    exact .reset (count_read := read)
      (fold := (reset_rows_loop_effect count 0#usize rows out).mp fold)
  · intro run
    match run with
    | .reset (count := count) (count_read := read) (fold := fold) =>
      rw [read, bind_ok]
      exact (reset_rows_loop_effect count 0#usize rows out).mpr fold

end TcpEffect
