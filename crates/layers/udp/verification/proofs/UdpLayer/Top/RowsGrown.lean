import CoreProofs.Lemmas.StorageSliceVec
import FictionetCore

/-! # Rows with more after them -/

open Aeneas Aeneas.Std Result
open Machines.Storage

set_option autoImplicit false

namespace UdpLayerSim

/-- `after` reads as `before` and then `added`. -/
def RowsGrown {R S : Type} (rows : fictionet_core.layer.Rows R S) (before after : R) (added : List S) : Prop :=
  ∀ n, rows.count before = ok n → ∃ n', rows.count after = ok n' ∧ n'.val = n.val + added.length ∧
    ∀ i, rows.row after i = if i.val < n.val then rows.row before i else ok added[i.val - n.val]?

/-- With nothing added it reads the same. -/
theorem RowsGrown.none {R S : Type} {rows : fictionet_core.layer.Rows R S} (lawful : RowsLawful rows) (t : R) :
    RowsGrown rows t t [] := fun n count => ⟨n, count, rfl, fun i => by
  split
  · rfl
  · simpa using lawful.2.2.1 t n i count (by omega)⟩

end UdpLayerSim
