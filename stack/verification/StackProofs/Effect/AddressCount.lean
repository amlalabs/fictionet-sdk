import FictionetStack
import Library

/-! # `address_count`: the addresses `configure` reads

`address_count(n)` is `n`, capped at `IFACE_MAX_ADDR_COUNT` (eight). -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackEffect

/-- `IFACE_MAX_ADDR_COUNT` is eight. -/
theorem iface_max_addr_count_eq : fictionet_layer_ip.given.IFACE_MAX_ADDR_COUNT = ok 8#usize := by
  unfold fictionet_layer_ip.given.IFACE_MAX_ADDR_COUNT fictionet_layer_ip.ADDRESSES
  obtain ⟨v, hv, hvv⟩ := Library.ok_of_spec
    (Usize.mul_spec (x := 2#usize) (y := 4#usize) (by scalar_tac))
  rw [hv, Result.ok.injEq]
  exact UScalar.eq_of_val_eq (by simpa using hvv)

/-- `address_count(n)` is `min(n, 8)`. -/
theorem address_count_val {n m : Usize} (run : address_count n = ok m) : m.val = min n.val 8 := by
  unfold address_count at run
  rw [iface_max_addr_count_eq, Std.bind_ok] at run
  split at run
  · cases Library.ok_inj run
    have lt : n.val < 8 := by scalar_tac
    omega
  · cases Library.ok_inj run
    have ge : 8 ≤ n.val := by scalar_tac
    have eight : (8#usize : Usize).val = 8 := rfl
    omega

/-- The first `address_count(n)` of eight addresses are the first `n`. -/
theorem address_count_take {α : Type} {n m : Usize} (list : Array α 8#usize) (run : address_count n = ok m) :
    list.val.take m.val = list.val.take n.val := by
  rw [address_count_val run, Nat.min_comm, ← List.take_take]
  exact List.take_of_length_le ((List.length_take_le' _ _).trans list.property.le)

end StackEffect
