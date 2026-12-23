import LinkLayer.Step.Called

/-! # The free ARP rows of a link that calls lead to -/

open LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkLayerTop

/-- Whatever calls led to the link, a free row that names a request names one a second old. -/
theorem LinkCalled.emptySpaced {s : ArrayLink} (called : LinkCalled s) : EmptySpaced s := called.ready.2.2.1

end LinkLayerTop
