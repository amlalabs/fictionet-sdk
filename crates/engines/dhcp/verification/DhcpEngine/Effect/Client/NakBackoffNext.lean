import FictionetEngineDhcp.Groups.nak_backoff_next
import Library

/-! # `nak_backoff_next`, the one place proofs read it

Form: exact `_eq` (`nakBackoffNext`, `nak_backoff_next_eq`).

`nak_backoff_next` computes the next DHCPNAK backoff wait in milliseconds:
`1000` after `0`, otherwise `2 * wait`, capped at `max`. It never overflows for
any `U64` inputs. `nak_backoff_next_eq` is the only proof that unfolds
`fictionet_engine_dhcp.nak_backoff_next`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

/-- The next backoff wait in milliseconds returned by `nak_backoff_next`:
`1000` after `0`, else `2 * wait`, capped at `max`. -/
def nakBackoffNext (wait max : U64) : U64 :=
  let next : Nat :=
    if wait.val = 0 then 1000
    else if wait.val > max.val / 2 then max.val
    else 2 * wait.val
  ⟨BitVec.ofNat 64 (min next max.val)⟩

/-- Numeric value of `nakBackoffNext`. -/
theorem nakBackoffNext_val (wait max : U64) :
    (nakBackoffNext wait max).val =
      min (if wait.val = 0 then 1000
        else if wait.val > max.val / 2 then max.val
        else 2 * wait.val) max.val := by
  unfold nakBackoffNext
  change (BitVec.ofNat 64 _).toNat = _
  rw [BitVec.toNat_ofNat]
  have hmax : max.val < 2 ^ 64 := by scalar_tac
  have hle : min (if wait.val = 0 then 1000
      else if wait.val > max.val / 2 then max.val
      else 2 * wait.val) max.val ≤ max.val := Nat.min_le_right _ _
  exact Nat.mod_eq_of_lt (by omega)

/-- `nakBackoffNext` never exceeds `max`. -/
theorem nakBackoffNext_le (wait max : U64) :
    (nakBackoffNext wait max).val ≤ max.val := by
  rw [nakBackoffNext_val]
  exact Nat.min_le_right _ _

/-- The effect lemma of `nak_backoff_next`. -/
theorem nak_backoff_next_eq (wait max : U64) :
    nak_backoff_next wait max = ok (nakBackoffNext wait max) := by
  unfold nak_backoff_next
  by_cases hw0 : wait = 0#u64
  · have h0 : (0#u64).val = 0 := rfl
    simp only [hw0, ↓reduceIte, bind_ok]
    split
    · rename_i hgt
      have hgtv : 1000 > max.val := hgt
      congr 1
      apply UScalar.eq_of_val_eq
      rw [nakBackoffNext_val, h0]
      have hite : (if (0 : Nat) = 0 then 1000 else if (0 : Nat) > max.val / 2 then max.val else 2 * 0) = 1000 := rfl
      rw [hite]
      omega
    · rename_i hgt
      have hlev : ¬ (1000 : Nat) > max.val := hgt
      congr 1
      apply UScalar.eq_of_val_eq
      rw [nakBackoffNext_val, h0]
      have hite : (if (0 : Nat) = 0 then 1000 else if (0 : Nat) > max.val / 2 then max.val else 2 * 0) = 1000 := rfl
      rw [hite]
      have h1000 : (1000#u64).val = 1000 := rfl
      omega
  · have hw0v : wait.val ≠ 0 := fun h => hw0 (UScalar.eq_of_val_eq h)
    simp only [hw0, ↓reduceIte]
    obtain ⟨half, hdiv, hhalfv⟩ := Library.ok_of_spec (U64.div_spec (x := max) (y := 2#u64) (by decide))
    have h2v : (2#u64).val = 2 := rfl
    rw [h2v] at hhalfv
    rw [hdiv, bind_ok]
    split
    · rename_i hgt
      have hgtv : wait.val > max.val / 2 := by
        have : wait.val > half.val := hgt
        omega
      rw [bind_ok]
      split
      · rename_i hgt2
        have : max.val > max.val := hgt2
        omega
      · congr 1
        apply UScalar.eq_of_val_eq
        rw [nakBackoffNext_val]
        simp only [hw0v, hgtv, ↓reduceIte]
        omega
    · rename_i hgt
      have hlev : ¬ wait.val > max.val / 2 := by
        intro h
        apply hgt
        show wait.val > half.val
        omega
      have hmax_le : max.val ≤ U64.max := by scalar_tac
      obtain ⟨dbl, hmul, hdblv⟩ := Library.ok_of_spec
        (U64.mul_spec (x := 2#u64) (y := wait) (by rw [h2v]; omega))
      rw [h2v] at hdblv
      rw [hmul, bind_ok]
      split
      · rename_i hgt2
        have : dbl.val > max.val := hgt2
        omega
      · congr 1
        apply UScalar.eq_of_val_eq
        rw [nakBackoffNext_val]
        simp only [hw0v, hlev, ↓reduceIte]
        omega

end DhcpEffect
