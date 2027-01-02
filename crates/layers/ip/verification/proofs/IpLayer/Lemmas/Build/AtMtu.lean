import IpLayer.Effect.HostNew
import IpLayer.Effect.New

/-! # `Ip::new` at another MTU -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerBuild

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {config : Config} {limits : memory.Limits} {arenas : memory.Arenas M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

/-- The layer on a link of `mtu` octets, with the payload limits `payload`. -/
def atMtu (ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (mtu : Usize) (payload : U32 × U32) :
    Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 :=
  { ip with host := { ip.host with config := { ip.host.config with mtu }, payload_max := payload } }

/-- `Ip::new` makes the same layer on a link of another MTU, but for the MTU and the payload limits. -/
theorem ip_new_at_mtu (run : Ip.new mem config limits arenas = ok (some ip)) {mtu : Usize} {payload : U32 × U32}
    (settings : config_valid { config with mtu } = ok true) (valid : memory.limits_valid limits mtu = ok true)
    (payloads : payload_limits mtu = ok payload) :
    Ip.new mem { config with mtu } limits arenas = ok (some (atMtu ip mtu payload)) := by
  apply IpEffect.ip_new_of_run
  refine match IpEffect.ip_new_to_run mem config limits arenas (some ip) run with
  | .created (owed := owed) (hostState := host) _ layout fit newOwed newHost newReasm hostEq reasmEq deferredEq retryEq
      failureEq _ => ?_
  obtain ⟨witness, hostRun⟩ := (IpEffect.host_new_effect ..).mp newHost
  have updated : IpEffect.HostNewRun mem { config with mtu } arenas.addresses4 arenas.addresses6 arenas.routes4
      arenas.routes6 owed (arenas.path_mtu4, arenas.path_mtu6)
      { host with config := { host.config with mtu }, payload_max := payload } { witness with payloadMax := payload } :=
    { hostRun with payloadCall := payloads, outEq := by rw [hostRun.outEq]; rfl }
  exact .created valid layout fit newOwed (IpEffect.host_new_of_run _ _ _ _ _ _ _ _ _ updated) newReasm
    (by rw [atMtu, hostEq]) reasmEq deferredEq retryEq failureEq settings

end IpLayerBuild
