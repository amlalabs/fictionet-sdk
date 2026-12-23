import IpLayer.Lemmas.Wire
import IpLayer.Effect.Host.AnyIp
import IpLayer.Lemmas.Host.TakenSource4

/-! # No static route: a host may use every source

The proved host holds no static route (`IpInv0.routes4Empty`), so `any_ip`
takes no address in, whether it is on or off. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
set_option autoImplicit false

namespace IpLayerNoRoutes
variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

/-- With no static route no address is only taken in. -/
theorem ownSource4_noRoutes (laws : MemLaws mem) {h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (empty : h.routes4_len = 0#usize) (src : U32) : IpLayerHost.OwnSource4 mem h src :=
  ⟨false, any_ip_ours4_noRoutes laws empty src, fun no => Bool.noConfusion no⟩

end IpLayerNoRoutes
