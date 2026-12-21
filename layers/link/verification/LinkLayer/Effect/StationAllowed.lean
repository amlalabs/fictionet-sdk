import LinkLayer.Top.StationAddress

/-! # `station_allowed`, the station-address check

`Link::new` and `Link::set_hardware_addr` both refuse an Ethernet station
address that is a group address (low bit of the first octet set) or all
zeros; on the bare IP medium every address passes. `station_allowed_spec`
states the check through `isInvalidEthAddress`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

private theorem array6_index (a : Std.Array U8 6#usize) (i : Usize) (n : Nat)
    (heq : i.val = n) (hi : n < 6) :
    Std.Array.index_usize a i = ok (a.val[n]'(by rw [a.property]; exact hi)) := by
  unfold Std.Array.index_usize
  simp only [Std.Array.getElem?_Usize_eq, heq]
  rw [List.getElem?_eq_getElem (by rw [a.property]; exact hi)]

/-- `station_allowed` passes exactly the addresses `isInvalidEthAddress` does not flag. -/
theorem station_allowed_spec (m : Medium) (a : Std.Array U8 6#usize) :
    station_allowed m a = ok (!isInvalidEthAddress m a) := by
  cases m with
  | Ip => rfl
  | Ethernet =>
    have h0 := array6_index a 0#usize 0 rfl (by decide)
    have h1 := array6_index a 1#usize 1 rfl (by decide)
    have h2 := array6_index a 2#usize 2 rfl (by decide)
    have h3 := array6_index a 3#usize 3 rfl (by decide)
    have h4 := array6_index a 4#usize 4 rfl (by decide)
    have h5 := array6_index a 5#usize 5 rfl (by decide)
    simp only [station_allowed, isInvalidEthAddress, h0, h1, h2, h3, h4, h5, Std.lift, Std.bind_ok]
    generalize (↑a : List U8)[0] &&& 1#u8 = x
    generalize (↑a : List U8)[0] ||| (↑a : List U8)[1] ||| (↑a : List U8)[2] |||
      (↑a : List U8)[3] ||| (↑a : List U8)[4] ||| (↑a : List U8)[5] = y
    by_cases hx : x = 0#u8 <;> by_cases hy : y = 0#u8 <;> simp [hx, hy]

end LinkEffect
