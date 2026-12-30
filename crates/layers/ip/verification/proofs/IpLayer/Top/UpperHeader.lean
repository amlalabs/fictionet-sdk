/-! # The next headers that name an upper layer -/

set_option autoImplicit false

namespace IpLayerOwedSource

/-- The number names an upper layer: it is that of no extension header, and not "no next header". -/
abbrev UpperHeader (n : Nat) : Prop := n ∉ [0, 43, 44, 50, 51, 59, 60]

end IpLayerOwedSource
