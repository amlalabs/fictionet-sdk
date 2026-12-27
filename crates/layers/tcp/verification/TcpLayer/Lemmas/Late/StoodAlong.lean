import TcpLayer.Inv.TopInv.RowDefs.WindowWaits
import TcpLayer.Lemmas.Late.SameView

/-! # What waits in one reading of a connection waits in another

Two logs of one connection have one tail after two fronts. A condition that goes from one log to the other after every
part of the tail stands in both from the same place of the tail on (`stood_along`). That text waits is such a
condition (`textWaits_alike`). -/

open Machines TcpProtoSpec TcpProtoSpec.HostForm TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerLate

variable {Message : Type} {front₁ front₂ tail t₁ t₂ : List (Entry Message)} {a₁ a₂ : Agreed}

theorem stood_along {P₁ P₂ : List (Entry Message) → Prop}
    (alike : ∀ n, P₂ (front₂ ++ tail.take n) → P₁ (front₁ ++ tail.take n)) {k : Nat}
    (stood : StoodFrom P₂ (front₂ ++ tail) (front₂.length + k)) :
    StoodFrom P₁ (front₁ ++ tail) (front₁.length + k) := by
  obtain ⟨size, holds⟩ := stood
  rw [List.length_append] at size
  refine ⟨by rw [List.length_append]; omega, fun j low high => ?_⟩
  rw [List.length_append] at high
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (show front₁.length ≤ j by omega)
  have there := holds (front₂.length + n) (by omega) (by rw [List.length_append]; omega)
  rw [List.take_length_add_append] at there ⊢
  exact alike n there

theorem textWaits_alike (same : SameProto a₁ a₂ (proj t₁) (proj t₂)) (text : queued a₁ t₁ = queued a₂ t₂)
    (waits : TextWaits a₂ t₂) : TextWaits a₁ t₁ := by
  obtain ⟨⟨open_, idle, -⟩, some_, zero⟩ := waits
  rw [← text] at some_
  exact ⟨⟨same.established.trans open_, same.core.2.1.trans (idle.trans same.core.2.2.1.symm), .inl some_⟩, some_,
    same.zero.trans zero⟩

end TcpLayerLate
