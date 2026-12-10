import TcpProtoSpec.Endpoint

/-! # The last user call past entries that are no user calls

Appending entries none of which is a user call keeps the last user call. -/

open TcpProtoSpec

set_option autoImplicit false

namespace TcpLayerTopDataGeneralGoAdvCong

theorem lastCall_append_noUser {M α : Type} (tr es : List (Entry M)) (f : UserCall → Option α)
    (hes : ∀ e ∈ es, ∀ t c, e ≠ .user t c) : lastCall (tr ++ es) f = lastCall tr f := by
  unfold lastCall
  rw [List.reverse_append, List.filterMap_append, List.filterMap_eq_nil_iff.mpr ?_,
    List.nil_append]
  intro e he
  have hne := hes e (List.mem_reverse.mp he)
  cases e <;> first | rfl | exact absurd rfl (hne _ _)

end TcpLayerTopDataGeneralGoAdvCong
