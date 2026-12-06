import FictionetEngineDhcp.Groups.server_places_less
import Library

/-! # `places::less`, the one place proofs read it

`less n`: returns `lessVal n`, one less than `n` saturating at zero.

Form: straight-line (one outcome). `less_eq` is the only proof that unfolds
`server.places.less`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerPlaces

/-- Pure model of `places::less`: `n - 1` saturating at `0`. -/
def lessVal (n : Usize) : Usize :=
  UScalar.ofNatCore (n.val - 1) (by scalar_tac)

theorem lessVal_val (n : Usize) : (lessVal n).val = n.val - 1 :=
  UScalar.ofNatCore_val_eq _

/-- The effect lemma of `places::less`. -/
theorem less_eq (n : Usize) :
    server.places.less n = ok (lessVal n) := by
  unfold server.places.less
  by_cases h : n = 0#usize
  · subst h
    simp only [↓reduceIte, ok.injEq]
    apply UScalar.eq_of_val_eq
    rw [lessVal_val]
    rfl
  · have hpos : 0 < n.val := by
      have : n.val ≠ 0 := fun hz => h (UScalar.eq_of_val_eq hz)
      omega
    obtain ⟨r, hr, hrv, -⟩ := Library.ok_of_spec
      (UScalar.sub_spec (x := n) (y := 1#usize) (by scalar_tac))
    simp only [h, ↓reduceIte, hr, ok.injEq]
    apply UScalar.eq_of_val_eq
    rw [lessVal_val]
    simpa using hrv

end DhcpServerPlaces
