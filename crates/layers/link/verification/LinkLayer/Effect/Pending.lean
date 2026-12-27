import FictionetLayerLink

/-! # `pending`, the one place proofs read it

A row is pending when its address is being resolved: its request waits to be
written (`Kept.Wanted`) or is (`Kept.Unresolved`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

/-- Whether an address is being resolved, its request written or not. -/
def isPending : Kept → Bool
  | .Wanted | .Unresolved => true
  | .Empty | .Resolved => false

@[simp] theorem isPending_empty : isPending .Empty = false := rfl
@[simp] theorem isPending_wanted : isPending .Wanted = true := rfl
@[simp] theorem isPending_unresolved : isPending .Unresolved = true := rfl
@[simp] theorem isPending_resolved : isPending .Resolved = false := rfl

theorem isPending_ne_empty {kept : Kept} (h : isPending kept) : kept ≠ .Empty := by
  rintro rfl
  cases h

theorem isPending_ne_resolved {kept : Kept} (h : isPending kept) : kept ≠ .Resolved := by
  rintro rfl
  cases h

theorem pending_eq (kept : Kept) : pending kept = ok (isPending kept) := by
  cases kept <;> rfl

end LinkEffect
