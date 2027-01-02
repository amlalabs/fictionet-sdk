import IpLayer.Lemmas.Wire
import IpLayer.Top.HeaderSizes

/-! # The IPv6 header and the ICMPv6 header -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire

set_option autoImplicit false

namespace IpLayerV6

theorem v6_header_eight : v6.HEADER + 8#usize = ok 48#usize := by
  obtain ⟨sum, add, is⟩ := ok_of_spec (UScalar.add_spec (x := 40#usize) (y := 8#usize) (by scalar_tac))
  rw [IpLayerTop.v6_header_eq, add, show sum = 48#usize from UScalar.eq_of_val_eq is]

end IpLayerV6
