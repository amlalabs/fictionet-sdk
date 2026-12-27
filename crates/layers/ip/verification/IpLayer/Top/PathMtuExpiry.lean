import IpLayer.Effect.Constants

/-! # The two path MTU ages of the IP layer

What the stack and the net may read of them: their values. -/

open fictionet_layer_ip
set_option autoImplicit false

namespace IpLayerTop

theorem path_mtu_expiry_ms_val : PATH_MTU_EXPIRY_MS.val = 600000 := by
  rw [IpEffect.PATH_MTU_EXPIRY_MS_eq]; rfl

theorem path_mtu_expiry_min6_ms_val : PATH_MTU_EXPIRY_MIN6_MS.val = 300000 := by
  rw [IpEffect.PATH_MTU_EXPIRY_MIN6_MS_eq]; rfl

end IpLayerTop
