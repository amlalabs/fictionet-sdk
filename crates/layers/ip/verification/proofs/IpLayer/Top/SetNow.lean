import IpLayer.Lemmas.Host.StaticRouteLifetime

/-! The clock `Host.set_now` leaves: the later of the clock and the call's time. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
open FictionetSpec.Ip

set_option autoImplicit false

namespace IpLayerHost

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- With the call's time not before the clock, `set_now` installs the call's time. -/
theorem set_now_route_cache_eq_of_le
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (hle : h.now.val ≤ (callNow now).val) :
    Host.set_now mem h now = ok
      { h with
        now := callNow now
        last4 := if h.last4_until ≤ now then (0#u32, none) else h.last4
        last4_until := if h.last4_until ≤ now then core.num.U64.MAX else h.last4_until
        last6 := if h.last6_until ≤ now then (0#u128, 0#u128, none) else h.last6
        last6_until := if h.last6_until ≤ now then core.num.U64.MAX else h.last6_until } := by
  rw [set_now_route_cache_eq]
  have later : (if callNow now > h.now then callNow now else h.now) = callNow now := by
    split_ifs with ahead
    · rfl
    · have : ¬ h.now.val < (callNow now).val := ahead
      exact UScalar.eq_of_val_eq (by omega)
  rw [later]

/-- The clock after `set_now` is the later of the clock before and the call's time. -/
theorem set_now_now_val
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (run : Host.set_now mem h now = ok h') :
    h'.now.val = max h.now.val (callNow now).val := by
  rw [set_now_route_cache_eq] at run
  cases Library.ok_inj run
  dsimp only
  split_ifs with later
  · have : h.now.val < (callNow now).val := later
    omega
  · have : ¬ h.now.val < (callNow now).val := later
    omega

#print axioms set_now_route_cache_eq_of_le
#print axioms set_now_now_val

end IpLayerHost

namespace IpLayerNoRoutes

/-- The host holds a static route. -/
abbrev RouteHeld {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop :=
  h.routes4_len ≠ 0#usize ∨ h.routes6_len ≠ 0#usize

end IpLayerNoRoutes
