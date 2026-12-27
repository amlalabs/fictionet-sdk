import IpLayer.Lemmas.Host.IsDirect4Loop

/-! The IPv4 broadcast addresses of a host (RFC 1122 3.3.6): the limited broadcast and the directed
broadcast of each of its prefixes. What the host reads of its addresses (`IpAdmissionView`) and what an
owed message is checked against are stated with it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerHost

/-- Whether `g` is the limited broadcast or the directed broadcast of one of
the prefixes `e4`. -/
def bcast4 (e4 : List Cidr4) (g : U32) : Bool :=
  decide (g.val = 4294967295) ||
    e4.any (fun e => decide (e.«prefix».val < 31 ∧ (directed e).toNat = g.val))

end IpLayerHost
