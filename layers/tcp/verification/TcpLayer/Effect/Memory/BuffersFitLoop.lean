import FictionetLayerTcp.Groups.memory_Layout
import CoreProofs.Lemmas.Loop.For
import Library
import FictionetLayerTcp.Groups.memory_buffers_fit_loop

/-! Each index in the row scan skips a fitting row. The scan stops at the
first empty place or row whose capacities do not fit. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E R : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {rowsI : fictionet_core.layer.Rows R (conn.Conn B E)}

inductive BuffersFitSkip
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (rowsI : fictionet_core.layer.Rows R (conn.Conn B E))
    (rows : R) (lay : memory.Layout) (i : Usize) : Prop
  | fitting {row : conn.Conn B E} (read : rowsI.row rows i = ok (some row))
      (fits : memory.row_fits bR bM eR eM row lay = ok true) :
      BuffersFitSkip bR bM eR eM rowsI rows lay i

inductive BuffersFitStop
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (rowsI : fictionet_core.layer.Rows R (conn.Conn B E))
    (rows : R) (lay : memory.Layout) (i : Usize) : Bool → Prop
  | empty (read : rowsI.row rows i = ok none) :
      BuffersFitStop bR bM eR eM rowsI rows lay i false
  | refused {row : conn.Conn B E} (read : rowsI.row rows i = ok (some row))
      (fails : memory.row_fits bR bM eR eM row lay = ok false) :
      BuffersFitStop bR bM eR eM rowsI rows lay i false

abbrev BuffersFitLoopRun
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (rowsI : fictionet_core.layer.Rows R (conn.Conn B E))
    (rows : R) (lay : memory.Layout) (count start : Usize) (out : Bool) : Prop :=
  Loop.LoopFirst count (BuffersFitSkip bR bM eR eM rowsI rows lay)
    (BuffersFitStop bR bM eR eM rowsI rows lay) true start out

theorem buffers_fit_loop_effect (rows : R) (lay : memory.Layout) (count start : Usize)
    (out : Bool) :
    memory.buffers_fit_loop bR bM eR eM rowsI rows lay count start = ok out ↔
      BuffersFitLoopRun bR bM eR eM rowsI rows lay count start out := by
  refine Loop.loopSearch_iff (memory.buffers_fit_loop bR bM eR eM rowsI rows lay count) count
    (BuffersFitSkip bR bM eR eM rowsI rows lay) (BuffersFitStop bR bM eR eM rowsI rows lay)
    true ?_ ?_ start out
  · intro i r past
    conv_lhs => rw [memory.buffers_fit_loop]
    simp only [show ¬ (i < count) from past, ↓reduceIte, Result.ok.injEq, eq_comm]
  · intro i next r below inc
    conv_lhs => rw [memory.buffers_fit_loop]
    simp only [show i < count from below, ↓reduceIte]
    constructor
    · intro run
      obtain ⟨row, read, run⟩ := Library.bind_ok_inv run
      cases row with
      | none =>
        have result : false = r := Library.ok_inj run
        subst r
        exact Or.inl (.empty (read := read))
      | some row =>
        obtain ⟨fits, checked, run⟩ := Library.bind_ok_inv run
        cases fits with
        | false =>
          have result : false = r := Library.ok_inj run
          subst r
          exact Or.inl (.refused (read := read) (fails := checked))
        | true =>
          have nextRun : memory.buffers_fit_loop bR bM eR eM rowsI rows lay count next = ok r := by
            simpa only [↓reduceIte, inc, bind_ok] using run
          exact Or.inr ⟨.fitting (read := read) (fits := checked), nextRun⟩
    · rintro (stop | ⟨skip, rest⟩)
      · match stop with
        | .empty (read := read) =>
          simp only [read, bind_ok]
        | .refused (read := read) (fails := fails) =>
          simp only [read, bind_ok, fails, Bool.false_eq_true, ↓reduceIte]
      · match skip with
        | .fitting (read := read) (fits := fits) =>
          simpa only [read, bind_ok, fits, ↓reduceIte, inc] using rest

end TcpEffect
