import TcpLayer.Top.Join.InPlace.HeldTextWaits
import TcpLayer.Top.Wake.TextSince

/-! # The walk of a poll that ends early keeps the time text waits from -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s s' : Tcp M Bf Rn Rw Ow}

private theorem textWaitsFrom_heldRow (clock : U64) (row : conn.Conn Bf Rn) {since : Nat}
    (waits : TextWaitsFrom row since) : TextWaitsFrom (TcpEffect.heldRow clock row) since := by
  obtain ⟨_, _, _, later, shape, sooner⟩ := TcpEffect.heldRow_shape clock row
  rw [shape]
  exact waits.of_frame id (now := later) (persist := sooner.elim (·.symm ▸ le_rfl) (Nat.le_of_lt ·.2))

/-- `held_text_waits`, on every host. -/
theorem TextSince.of_held_text_waits (laws : TcpStorageLaws mem) {nm since : Nat} (from_ : TextSince mem s nm since)
    {now : U64} (run : Tcp.held_text_waits mem s now = ok s') : TextSince mem s' nm since := by
  obtain ⟨i, row, slot, called, waits⟩ := from_
  have rows := held_text_waits_rows laws
    (R := fun i old row => slotRecordId i row = slotRecordId i old ∧ (TextWaitsFrom old since → TextWaitsFrom row since))
    (fun _ _ => ⟨rfl, id⟩) (fun _ _ _ _ one two => ⟨two.1.trans one.1, two.2 ∘ one.2⟩)
    (fun i row => ⟨(heldRow_holder _ row).id_eq i, textWaitsFrom_heldRow _ row⟩) run
  obtain ⟨row', slot', same, keeps⟩ := rows.forth i row slot
  exact ⟨i, row', slot', same.trans called, keeps waits⟩

end TcpTop
