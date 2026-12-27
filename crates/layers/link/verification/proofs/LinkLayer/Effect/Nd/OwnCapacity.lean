import LinkLayer.Inv.State.Memory

/-! # `nd.Nd.own_capacity`: the number of places for the link's own IPv6 addresses -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkLayerNdCore

theorem own_capacity_eq (n : ArrayNd) :
    nd.Nd.own_capacity Mem n = ok 4#usize := by
  unfold nd.Nd.own_capacity
  simp only [array_as_ref_eq, Std.bind_ok, ok.injEq]
  apply UScalar.eq_of_val_eq
  simp [Slice.len, Array.val_to_slice]

end LinkLayerNdCore
