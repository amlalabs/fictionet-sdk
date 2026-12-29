import RfcFormLinkReading

/-! # The released link meets `link_worth`'s premise

`linkLayerConfig` sets `timerSlack` to 1000, so every configuration the
link layer is built with has a timer slack of at least one. -/

set_option autoImplicit false

open Aeneas Aeneas.Std

namespace Link
namespace Calls

/-- The link layer's configuration, for every argument list, has a timer
slack of at least one. -/
theorem linkLayerConfig_slack (address : Std.Array Std.U8 6#usize)
    (source : fictionet_core.entropy.NdSource) (bareIp : Bool)
    (sampleFn : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20 → Std.U64 →
      Result (Std.U64 × fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20))
    (keepMs unreachableMs : Std.U64) (upwardNotices : Std.Usize) (reachableBase : Std.U64)
    (routerPlaces noticePlaces : Nat) (deviceMtu : Std.U32) :
    1 ≤ (linkLayerConfig address source bareIp sampleFn keepMs unreachableMs upwardNotices
        reachableBase routerPlaces noticePlaces deviceMtu).timerSlack ∨
      1 ≤ (linkLayerConfig address source bareIp sampleFn keepMs unreachableMs upwardNotices
        reachableBase routerPlaces noticePlaces deviceMtu).vars₀.retransTimer :=
  Or.inl (show 1 ≤ 1000 by decide)

end Calls
end Link
