import LinkLayer.Inv.ArpSpaced

/-! # A free ARP row's last request is a second old -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerArp

/-- Each free ARP row of the link that names a request names one made a second or more before the link's own
clock (RFC 1122 section 2.3.2.1). -/
def EmptySpaced (s : ArrayLink) : Prop := EmptySpacedAt s.neighbours s.now

end LinkLayerArp
