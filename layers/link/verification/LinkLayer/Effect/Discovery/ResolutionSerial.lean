import FictionetLayerLink.Groups.discovery_Link_resolution_for
import Library

/-! IPv6 resolution tokens increase for the lifetime of the link. -/

open Aeneas Aeneas.Std Result fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

/-- A new resolution issues the next unused value and advances the counter.
The caller checks capacity before it starts the episode. -/
theorem resolution_for_issue {M A N O N6 R6 D6 Ow OU : Type}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (s : Link M A N O N6 R6 D6 Ow OU) (previous : U64)
    (room : s.resolution_serial.val < U64.max) :
    ∃ next, discovery.Link.resolution_for mem s .Incomplete true previous =
      ok (s.resolution_serial, next) ∧ next.resolution_serial.val = s.resolution_serial.val + 1 := by
  let serial := core.num.U64.saturating_add s.resolution_serial 1#u64
  refine ⟨{ s with resolution_serial := serial }, ?_, ?_⟩
  · simp [discovery.Link.resolution_for, serial, lift, bind_ok]
  · change serial.val = s.resolution_serial.val + 1
    have value := UScalar.saturating_add_val_eq s.resolution_serial 1#u64
    change serial.val = min (UScalar.max .U64) (s.resolution_serial.val + (1#u64).val) at value
    have one : (1#u64).val = 1 := rfl
    have limit : UScalar.max .U64 = U64.max := by simp [U64.max]
    rw [limit, one] at value
    rw [value, Nat.min_eq_right (by omega)]

/-- The resolution allocations of a single Link, oldest first. Calls
that leave the serial unchanged do not add anything to this history. -/
inductive ResolutionHistory : Nat → List Nat → Prop where
  | start : ResolutionHistory 1 []
  | issue {serial issued} (history : ResolutionHistory serial issued)
      (room : serial < U64.max) : ResolutionHistory (serial + 1) (issued ++ [serial])

theorem ResolutionHistory.earlier_lt {serial issued} (history : ResolutionHistory serial issued) :
    ∀ token ∈ issued, token < serial := by
  induction history with
  | start => simp
  | issue _ _ ih =>
    intro token member
    rcases List.mem_append.mp member with member | last
    · exact Nat.lt_succ_of_lt (ih token member)
    · simpa only [List.mem_singleton.mp last] using Nat.lt_succ_self _

/-- An issued token cannot match any episode recorded earlier, even after
the earlier episode has left the cache. -/
theorem ResolutionHistory.never_reused {serial issued} (history : ResolutionHistory serial issued) :
    issued.Pairwise (· < ·) := by
  induction history with
  | start => exact .nil
  | issue prior _ ordered =>
    rw [List.pairwise_append]
    refine ⟨ordered, List.pairwise_singleton _ _, ?_⟩
    intro token previous next last
    rw [List.mem_singleton.mp last]
    exact prior.earlier_lt token previous

#print axioms resolution_for_issue
#print axioms ResolutionHistory.never_reused

end LinkEffect
