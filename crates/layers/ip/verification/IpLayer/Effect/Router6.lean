import FictionetLayerIp.Groups.Ip_router6
import IpLayer.Lemmas.Wire

/-! # `Ip::router6`: the default router the link names

A new one configures IP again (`router6_new`); the one it has changes nothing (`router6_same`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
set_option autoImplicit false

namespace IpLayerSix

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} {router : U128}

theorem router6_same (same : ip.host.six.router = router) : Ip.router6 mem ip now router = ok ip := by
  unfold Ip.router6
  simp [same]

theorem router6_new (new : ip.host.six.router ≠ router) :
    Ip.router6 mem ip now router =
      Ip.apply6 mem { ip with host := { ip.host with six := { ip.host.six with router } } } now := by
  unfold Ip.router6
  simp [new]

end IpLayerSix
