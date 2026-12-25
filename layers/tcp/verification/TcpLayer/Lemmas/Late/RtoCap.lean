import TcpLayer.Inv.TopInv.RowDefs.WholeRto

/-! # No timeout is past the largest one

"A maximum value MAY be placed on RTO" (RFC 6298 2.5): the exact timeout and the one in whole milliseconds keep to it. -/

open TcpProtoSpec TcpProtoSpec.HostForm
set_option autoImplicit false

namespace TcpLayerRtoWhole
variable {Message : Type}

theorem wholeRto_le_cap {p : RtoProfile} {cap : Rat} (is_ : p.cap = some cap) (start : p.initial ≤ cap)
    (data : 3000 ≤ cap) (a : Agreed) (tr : List (Entry Message)) :
    (rtoAfter p a tr).rto ≤ cap ∧ wholeRto p a tr ≤ cap := by
  induction tr using List.reverseRecOn with
  | nil => exact ⟨start, start⟩
  | append_singleton pre e ih =>
    have exact_ : (rtoAfter p a (pre ++ [e])).rto ≤ cap := by
      rw [rtoAfter_snoc]
      unfold rtoStep RtoProfile.bound
      rw [is_]
      cases e <;> dsimp only <;> repeat' split
      all_goals first | exact data | exact min_le_left _ _ | exact ih.1
    refine ⟨exact_, ?_⟩
    rw [wholeRto_snoc, is_]
    split
    · exact min_le_right _ _
    split
    · unfold measuredRto RtoProfile.bound
      rw [is_]
      exact min_le_left _ _
    · split
      · exact ih.2
      · exact exact_

end TcpLayerRtoWhole
