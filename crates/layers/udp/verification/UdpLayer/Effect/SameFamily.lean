import UdpLayer.Lemmas.Rfc.Find

/-! # Effect of `same_family`

Whether two addresses are of one IP version, as the RFC's addresses tell it. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc

set_option autoImplicit false

namespace UdpEffect

/-- `same_family` returns whether both addresses are of one version. -/
theorem same_family_spec (a b : fictionet_core.addresses.Address) :
    same_family a b = ok ((toAddress a).sameFamily (toAddress b)) := by
  unfold same_family
  cases a <;> cases b <;> rfl

end UdpEffect
