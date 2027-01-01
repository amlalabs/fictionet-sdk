import IpLayer.Effect.Constants

/-! # Where the options of a received IPv4 packet start -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerV4

/-- The options stand behind the fixed header. -/
theorem options_at4 : (UScalar.cast .U8 v4.HEADER : U8) = 20#u8 := by
  rw [IpEffect.v4_HEADER_eq]
  exact UScalar.eq_of_val_eq (by simp)

end IpLayerV4
