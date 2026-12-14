import IpLayer.Effect.Configured
import IpLayer.Effect.HostNew
import IpLayer.Effect.New
import IpLayer.Lemmas.Pmtu

/-! Applying the loopback capability during initialization preserves the IP build. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerBuild

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- Apply the loopback capability to an initialized IP layer. -/
def withLoopback (ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (loopback : Bool) :
    Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 :=
  { ip with host := { ip.host with config := { ip.host.config with loopback } } }

theorem ip_new_with_loopback (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (config : Config) (limits : memory.Limits) (arenas : memory.Arenas M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (loopback : Bool)
    (run : Ip.new mem config limits arenas = ok (some ip)) :
    Ip.new mem { config with loopback } limits arenas = ok (some (withLoopback ip loopback)) := by
  apply IpEffect.ip_new_of_run
  refine match IpEffect.ip_new_to_run mem config limits arenas (some ip) run with
  | .created (owed := owed) (hostState := host) valid layout fit newOwed newHost newReasm hostEq reasmEq
      deferredEq retryEq failureEq => ?_
  obtain ⟨witness, hostRun⟩ := IpEffect.host_new_to_run mem config arenas.addresses4
    arenas.addresses6 arenas.routes4 arenas.routes6 owed (arenas.path_mtu4, arenas.path_mtu6) host newHost
  have updated : IpEffect.HostNewRun mem { config with loopback } arenas.addresses4
      arenas.addresses6 arenas.routes4 arenas.routes6 owed (arenas.path_mtu4, arenas.path_mtu6)
      { host with config := { host.config with loopback } } witness :=
    { hostRun with outEq := congrArg (fun value : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 =>
        { value with config := { value.config with loopback } }) hostRun.outEq }
  exact .created valid layout fit newOwed
    (IpEffect.host_new_of_run _ _ _ _ _ _ _ _ _ updated) newReasm
    (congrArg (fun value : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 =>
      { value with config := { value.config with loopback } }) hostEq) reasmEq deferredEq retryEq failureEq

theorem ip_configured_with_loopback (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (ip out : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (loopback : Bool)
    (run : Ip.configured mem ip = ok out) :
    Ip.configured mem (withLoopback ip loopback) = ok (withLoopback out loopback) := by
  obtain ⟨witness, configured⟩ := IpEffect.configured_to_run mem ip out run
  apply IpEffect.configured_of_run (w := witness)
  refine {
    cacheMut := configured.cacheMut
    cacheFill := configured.cacheFill
    payload4Call := configured.payload4Call
    mtu6Call := ?_
    payload6Call := configured.payload6Call
    outEq := ?_ }
  · obtain ⟨before, readBefore, valueBefore⟩ := IpLayerPmtu.host_mtu6_spec mem
      (IpEffect.clearedHost ip.host (witness.back witness.cleared))
    obtain ⟨after, readAfter, valueAfter⟩ := IpLayerPmtu.host_mtu6_spec mem
      (IpEffect.clearedHost (withLoopback ip loopback).host (witness.back witness.cleared))
    have beforeEq := Result.ok_injective (readBefore.symm.trans configured.mtu6Call)
    have same : after.val = before.val := valueAfter.trans valueBefore.symm
    rw [UScalar.eq_of_val_eq same, beforeEq] at readAfter
    exact readAfter
  · exact congrArg (fun updated => withLoopback updated loopback) configured.outEq

end IpLayerBuild
