import StackProofs.Lemmas.IpLayerAnswers
import StackProofs.Lemmas.StandardMessages

/-! # The standard IP arenas admit the 1500-byte MTU -/

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => (standardMessages)

/-- The application matrix uses arenas that admit the standard 1500-byte MTU
and construct the actual native IP layer at that MTU. -/
theorem compile_time_applications_standard_arenas :
    arena_mtu R0 MB0 = ok 1500#usize ∧
    ∀ ipv4Key, ∃ ip, ip_layer R0 MB0 1500#usize ipv4Key = ok (some ip) := by
  obtain ⟨most, mtuRun, mtuVal⟩ := StackDifftest.arena_mtu_val R0 MB0
  refine ⟨mtuRun.trans (congrArg ok (UScalar.eq_of_val_eq (mtuVal.trans (by decide)))), fun ipv4Key => ?_⟩
  obtain ⟨made, ipRun, suits⟩ := StackDifftest.ip_layer_answers R0 MB0 1500#usize ipv4Key
  obtain ⟨ip, rfl⟩ := Option.isSome_iff_exists.mp (suits.mpr ⟨by decide, by constructor <;> decide⟩)
  exact ⟨ip, ipRun⟩

end StackGlue.Poll
