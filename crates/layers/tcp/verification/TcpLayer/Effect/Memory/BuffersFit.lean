import TcpLayer.Effect.Memory.BuffersFitLoop
import Library

/-! The arena's row count sets the bound for the buffer check. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

inductive BuffersFitRun {B E R : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (rowsI : fictionet_core.layer.Rows R (conn.Conn B E))
    (rows : R) (lay : memory.Layout) (out : Bool) : Prop
  | checked {count : Usize} (count_read : rowsI.count rows = ok count)
      (scan : BuffersFitLoopRun bR bM eR eM rowsI rows lay count 0#usize out)

theorem buffers_fit_effect {B E R : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {rowsI : fictionet_core.layer.Rows R (conn.Conn B E)}
    {rows : R} {lay : memory.Layout} {out : Bool} :
    memory.buffers_fit bR bM eR eM rowsI rows lay = ok out ↔
      BuffersFitRun bR bM eR eM rowsI rows lay out := by
  unfold memory.buffers_fit
  constructor
  · intro run
    obtain ⟨count, read, scan⟩ := Library.bind_ok_inv run
    exact .checked (count_read := read)
      (scan := (buffers_fit_loop_effect rows lay count 0#usize out).mp scan)
  · intro run
    match run with
    | .checked (count := count) (count_read := read) (scan := scan) =>
      rw [read, bind_ok]
      exact (buffers_fit_loop_effect rows lay count 0#usize out).mpr scan

end TcpEffect
