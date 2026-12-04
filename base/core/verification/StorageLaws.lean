module

public import FictionetCore

@[expose] public section

/-! # The laws of the storage a user supplies

A layer is generic in its storage: the caller hands it the memory it reads
and writes, through `AsRef` and `AsMut` views of slices and the `Rows` of a
table. These are the laws a top theorem may assume of that storage, and the
only hypotheses on it that `#stack_shape` accepts
(`rfc-acceptance/RfcAcceptance.lean`, `storageForms`), besides
`PoolProofs.Lawful` of `Pool.lean`. Each is a property of the storage's
views alone: it names no state of the layer, no input and no size.
-/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace Machines.Storage

/-- `as_ref` and `as_mut` show the same slice, and what is written back
through `as_mut` at that length is what `as_ref` then shows. -/
def SliceLawful {X T : Type} (r : core.convert.AsRef X (Slice T))
    (m : core.convert.AsMut X (Slice T)) : Prop :=
  ∀ x, ∃ s back, core.convert.AsRef.as_ref r x = ok s ∧
    core.convert.AsMut.as_mut m x = ok (s, back) ∧
    ∀ s', Slice.length s' = Slice.length s → core.convert.AsRef.as_ref r (back s') = ok s'

/-- A table's rows: `row` and `row_mut` read the same row; a row written
back through `row_mut` is read back as written, the count and every other
row unchanged (rows do not alias); there is no row from the count on; and
writing back nothing where there was nothing changes nothing. -/
def RowsLawful {R T : Type} (rows : layer.Rows R T) : Prop :=
  (∀ t i, ∃ o back, layer.Rows.row rows t i = ok o ∧ layer.Rows.row_mut rows t i = ok (o, back)) ∧
  (∀ t i s back, layer.Rows.row_mut rows t i = ok (some s, back) → ∀ s',
    layer.Rows.count rows (back (some s')) = layer.Rows.count rows t ∧
    ∀ j, layer.Rows.row rows (back (some s')) j =
      if j = i then ok (some s') else layer.Rows.row rows t j) ∧
  (∀ t n i, layer.Rows.count rows t = ok n → n.val ≤ i.val → layer.Rows.row rows t i = ok none) ∧
  (∀ t i back, layer.Rows.row_mut rows t i = ok (none, back) → back none = t)

end Machines.Storage
