import RfcFormTcpUniqPaws
import TcpLayer.Lemmas.Emit.OfferedEdgeInv

/-! # Two readings with the same Window Scale have the same send state and the same offered edge -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

open TcpLayerTopEmitOfferedEdgeInv (maxOfferedEdge_append)

namespace TcpLayerNothingLeft

/-- The shift in force at the front of a log, when the two agree once both sides offered a Window Scale. -/
theorem sndShiftNow_same {a₁ a₂ : Agreed} {q₁ q₂ rest : List Event}
    (scale : windowScaleSeen (q₁ ++ rest) = true → a₁.sndShift = a₂.sndShift) (same : Uniq.ProtoRel q₁ q₂) :
    sndShiftNow a₁ q₁ = sndShiftNow a₂ q₂ := by
  unfold sndShiftNow
  rw [Uniq.handshakeSeen_protoRel same, Uniq.windowScaleSeen_protoRel same]
  cases both : handshakeSeen q₂ && windowScaleSeen q₂ with
  | false => rfl
  | true =>
    exact ite_congr rfl (fun _ => scale (Uniq.windowScaleSeen_mono _ _
      ((Uniq.windowScaleSeen_protoRel same).trans (Bool.and_eq_true_iff.mp both).2))) fun _ => rfl

/-- The same events give the same send state under both. -/
theorem sndState_same_shift {a₁ a₂ : Agreed} {p : List Event}
    (scale : windowScaleSeen p = true → a₁.sndShift = a₂.sndShift) : sndState a₁ p = sndState a₂ p := by
  suffices along : ∀ q rest, p = q ++ rest → sndState a₁ q = sndState a₂ q from along p [] (List.append_nil _).symm
  intro q
  induction q using List.reverseRecOn with
  | nil => exact fun _ _ => rfl
  | append_singleton q e ih =>
    intro rest split
    rw [List.append_assoc] at split
    rw [TcpProtoSpec.ZeroWindow.sndState_append, TcpProtoSpec.ZeroWindow.sndState_append, ih _ split]
    unfold sndStep
    simp only [sndShiftNow_same (split ▸ scale) (.inl rfl)]

/-- The same events offer the same highest edge under both. -/
theorem maxOfferedEdge_same_shift {a₁ a₂ : Agreed} {p : List Event}
    (scale : windowScaleSeen p = true → a₁.sndShift = a₂.sndShift) : maxOfferedEdge a₁ p = maxOfferedEdge a₂ p := by
  induction p using List.reverseRecOn with
  | nil => rfl
  | append_singleton q e ih =>
    have before := fun seen => scale (Uniq.windowScaleSeen_mono q [e] seen)
    rw [maxOfferedEdge_append, maxOfferedEdge_append, ih before]
    unfold offeredEdge
    simp only [sndState_same_shift before, sndShiftNow_same scale (.inl rfl)]

end TcpLayerNothingLeft
