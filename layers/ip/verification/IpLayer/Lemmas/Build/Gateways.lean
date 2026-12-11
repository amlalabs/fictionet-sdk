import IpLayer.Effect.HostNew
import IpLayer.Effect.New

/-! `Ip::new` keeps the default gateways it is given in the host's
configuration and reads them nowhere else. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerBuild

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- `Ip::new` with other default gateways makes the same layer, those
gateways in its configuration. -/
theorem ip_new_with_gateways (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (config : Config) (limits : memory.Limits) (arenas : memory.Arenas M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (gateway4 : U32) (gateway6 : U128)
    (run : Ip.new mem config limits arenas = ok (some ip)) :
    Ip.new mem { config with gateway4, gateway6 } limits arenas =
      ok (some { ip with host := { ip.host with config := { config with gateway4, gateway6 } } }) := by
  apply IpEffect.ip_new_of_run
  refine match IpEffect.ip_new_to_run mem config limits arenas (some ip) run with
  | .created (owed := owed) (hostState := host) valid layout fit newOwed newHost newReasm hostEq reasmEq deferredEq => ?_
  obtain ⟨witness, hostRun⟩ := IpEffect.host_new_to_run mem config arenas.addresses4
    arenas.addresses6 arenas.routes4 arenas.routes6 owed (arenas.path_mtu4, arenas.path_mtu6) host newHost
  have updated : IpEffect.HostNewRun mem { config with gateway4, gateway6 } arenas.addresses4
      arenas.addresses6 arenas.routes4 arenas.routes6 owed (arenas.path_mtu4, arenas.path_mtu6)
      { host with config := { config with gateway4, gateway6 } } witness :=
    { hostRun with outEq := congrArg (fun value : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 =>
        { value with config := { config with gateway4, gateway6 } }) hostRun.outEq }
  exact .created valid layout fit newOwed
    (IpEffect.host_new_of_run _ _ _ _ _ _ _ _ _ updated) newReasm
    (congrArg (fun value : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 =>
      { value with config := { config with gateway4, gateway6 } }) hostEq) reasmEq deferredEq

end IpLayerBuild
