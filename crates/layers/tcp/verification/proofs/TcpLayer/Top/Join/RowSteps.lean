import TcpLayer.Top.Join.RowsKeptHost

/-! # A relation of rows over the writes of one call

A call of TCP writes rows many times. When a relation of rows goes from step to step (`RowSteps`), it holds of every
row over the whole call as soon as it holds of each write. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

/-- What two relations say of one step. -/
theorem RowsRel.and {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {R S : Usize → conn.Conn Bf Rn → conn.Conn Bf Rn → Prop} {before after : Tcp M Bf Rn Rw Ow}
    (first : RowsRel mem R before after) (second : RowsRel mem S before after) :
    RowsRel mem (fun i old row => R i old row ∧ S i old row) before after where
  back i row slot := by
    obtain ⟨old, prior, one⟩ := first.back i row slot
    obtain ⟨_, same, two⟩ := second.back i row slot
    exact ⟨old, prior, one, SlotSome.unique same prior ▸ two⟩
  forth i old slot := by
    obtain ⟨row, late, one⟩ := first.forth i old slot
    obtain ⟨_, same, two⟩ := second.forth i old slot
    exact ⟨row, late, one, SlotSome.unique same late ▸ two⟩
  count := first.count

/-- `R` of each place goes from step to step. -/
structure RowSteps {B E : Type} (R : Usize → conn.Conn B E → conn.Conn B E → Prop) : Prop where
  refl : ∀ i row, R i row row
  trans : ∀ {i a b c}, R i a b → R i b c → R i a c

theorem RowSteps.holder {B E : Type} {opens : Usize → conn.Ends → Prop} :
    RowSteps fun i (old row : conn.Conn B E) => SameHolder old row (opens i) := ⟨fun _ => .refl, .trans⟩

namespace RowSteps

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {R : Usize → conn.Conn Bf Rn → conn.Conn Bf Rn → Prop} {origin before after : Tcp M Bf Rn Rw Ow}

theorem then_ (steps : RowSteps R) (held : RowsRel mem R origin before)
    (step : RowsRel mem R before after) : RowsRel mem R origin after :=
  held.comp step fun _ _ _ _ => steps.trans

theorem rows (steps : RowSteps R) (held : RowsRel mem R origin before)
    (same : after.rows = before.rows) : RowsRel mem R origin after :=
  steps.then_ held (.of_rows steps.refl same)

theorem write (steps : RowSteps R) (laws : TcpStorageLaws mem) {at_ : Usize} {old row : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw} (held : RowsRel mem R origin before)
    (select : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut before.rows at_ = ok (some old, back))
    (written : after.rows = back (some row)) (one : R at_ old row) : RowsRel mem R origin after :=
  steps.then_ held (.of_write laws select written steps.refl one)

end RowSteps

end TcpLayerTopJoin
