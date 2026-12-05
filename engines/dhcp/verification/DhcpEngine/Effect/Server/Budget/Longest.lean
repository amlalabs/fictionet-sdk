import DhcpEngine.Effect.Server.Lib

/-! # The longest configured value of a code

`budget`'s `*_longest` scans keep, over a table, the longest value of a
code as one more than its length (`longestOf`; 0 when the table has none).
Nothing here names a translated function. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerBudget

/-- The longest value of `code` in a table, as one more than its length
(0 when the table has none), from `best`. -/
def longestOf {α : Type} (l : List α) (code : U8) (cd : α → U8) (ln : α → Nat) (best : Nat) : Nat :=
  l.foldl (fun b r => if cd r = code then max b (ln r + 1) else b) best

theorem longestOf_le {α : Type} (l : List α) (code : U8) (cd : α → U8) (ln : α → Nat) (best : Nat)
    (hl : ∀ r ∈ l, ln r ≤ 255) (hb : best ≤ 256) : longestOf l code cd ln best ≤ 256 := by
  induction l generalizing best with
  | nil => simpa [longestOf] using hb
  | cons a l ih =>
    simp only [longestOf, List.foldl_cons]
    apply ih _ (fun r hr => hl r (List.mem_cons_of_mem _ hr))
    split
    · have := hl a List.mem_cons_self; omega
    · exact hb

theorem longestOf_ge_best {α : Type} (l : List α) (code : U8) (cd : α → U8) (ln : α → Nat)
    (best : Nat) : best ≤ longestOf l code cd ln best := by
  induction l generalizing best with
  | nil => simp [longestOf]
  | cons a l ih =>
    simp only [longestOf, List.foldl_cons]
    refine le_trans ?_ (ih _)
    split <;> omega

theorem longestOf_ge {α : Type} (l : List α) (code : U8) (cd : α → U8) (ln : α → Nat)
    (best : Nat) (r : α) (hr : r ∈ l) (hc : cd r = code) : ln r + 1 ≤ longestOf l code cd ln best := by
  induction l generalizing best with
  | nil => cases hr
  | cons a l ih =>
    simp only [longestOf, List.foldl_cons]
    rcases List.mem_cons.mp hr with rfl | hr
    · simp only [hc, ↓reduceIte]
      exact le_trans (by omega) (longestOf_ge_best l code cd ln _)
    · exact ih _ hr

end DhcpServerBudget
