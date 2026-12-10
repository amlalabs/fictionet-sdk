import StorageLaws
import CoreProofs.Lemmas.CountedBound

/-! # A row read through `row_mut` is the row `row` reads

On lawful rows (`RowsLawful`) both views read the same row: the bounds a
call's work reads of the row it takes are those of the row the state holds. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem rows_row_of_row_mut {R T : Type} {rows : fictionet_core.layer.Rows R T}
    (law : Machines.Storage.RowsLawful rows) {t : R} {i : Std.Usize} {x : T}
    {back : Option T → R} (h : rows.row_mut t i = ok (some x, back)) :
    rows.row t i = ok (some x) := by
  obtain ⟨o, back', hrow, hmut⟩ := law.1 t i
  rw [h, ok.injEq, Prod.mk.injEq] at hmut
  rw [hrow, ← hmut.1]

end fictionet_layer_tcp.Counted
