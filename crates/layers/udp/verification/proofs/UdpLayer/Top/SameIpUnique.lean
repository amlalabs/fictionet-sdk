import UdpLayer.Top.HostAddress

/-! # A pair of addresses names one pair of `rfc/udp` -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace UdpLayerRfc

variable {a b : fictionet_core.addresses.Address}

theorem same_ip_unique {A B : Udp.IpAddrs} (named : SameIp a b A) (also : SameIp a b B) :
    A = B := by
  match a, b, A, B, named, also with
  | .V4 _, .V4 _, .v4 _ _ _ _, .v4 _ _ _ _, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩ => rfl
  | .V6 _, .V6 _, .v6 _ _ _ _, .v6 _ _ _ _, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩ => rfl

end UdpLayerRfc
