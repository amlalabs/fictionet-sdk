import StackProofs.Top.Glue.PollEntryNativeConfigureStages
import StackProofs.Top.Glue.PollNativeSetGateway4Stages

/-! # The gateway stage of a native `Stack.configure`

`Stack.configure` sets the IPv4 default gateway through `Ip.set_gateway4` after
`Ip.configured`. Here are that call's stages as `Stack.configure` runs them: the
Redirect taken out before is put back on the host with the new gateway written, and
the messages owed are rechecked after it. -/

open Aeneas Aeneas.Std Result fictionet_stack fictionet_layer_ip
open StackEffect.Tx (ipMem)
open StackDifftest (StackHost)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

section

variable {before out : Stack R MB} {v4 : Array Cidr4 8#usize} {n4 : Usize}
  {v6 : Array Cidr6 8#usize} {n6 : Usize} {routing : fictionet_layer_ip.given.Routing}

/-- The stages of the configuration's `Ip.set_gateway4` call. -/
noncomputable def NativeStackConfigureStages.gw
    (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing out) :
    SetGateway4Stages stages.configured before.last_now routing.gateway4 stages.redirect
      stages.gatewaySet :=
  Classical.choice (set_gateway4_stages stages.setGateway)

/-- The host `Ip.set_gateway4` hands to `Host.keep_redirect4`: the host after its own
Redirect is taken out, with the new IPv4 default gateway written and the last IPv4
route looked up forgotten. -/
noncomputable def NativeStackConfigureStages.written
    (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing out) : StackHost R MB :=
  gatewayWritten stages.gw.taken routing.gateway4

/-- The configured host with only the new IPv4 default gateway written. -/
def NativeStackConfigureStages.configuredWritten
    (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing out) : StackHost R MB :=
  { stages.configured.host with
      config := { stages.configured.host.config with gateway4 := routing.gateway4 } }

/-- The Redirect taken out before the configuration is put back, or not, on the
host with the new gateway written. -/
theorem NativeStackConfigureStages.keepWritten
    (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing out) :
    Host.keep_redirect4 (ipMem R MB) stages.written before.last_now stages.redirect =
      ok stages.gw.kept := by
  obtain ⟨_, _, configured⟩ := native_configured_readback
    (before := { before with ip := { before.ip with host := stages.routed } })
    (after := { before with ip := stages.configured }) stages.configureIp
  have unset : stages.configured.host.redirect4_set = false := by
    have field := congrArg (fun ip : StackEffect.StackIp R MB => ip.host.redirect4_set) configured
    exact field
  have takeAgain : (stages.gw.own, stages.gw.taken) = (none, stages.configured.host) :=
    Result.ok_injective (stages.gw.take.symm.trans (take_redirect4_unset stages.configured _ unset))
  have ownNone : stages.gw.own = none := congrArg Prod.fst takeAgain
  have keep := stages.gw.keep
  have learned : stages.redirect.or stages.gw.own = stages.redirect := by
    rw [ownNone]; cases stages.redirect <;> rfl
  rw [learned] at keep
  exact keep

/-- The host the Redirect step runs on is the configured host with only the new
gateway written: `Ip.configured` has already forgotten the last IPv4 route and
left no Redirect set. -/
theorem NativeStackConfigureStages.written_eq
    (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing out) :
    stages.written = stages.configuredWritten := by
  obtain ⟨_, _, configured⟩ := native_configured_readback
    (before := { before with ip := { before.ip with host := stages.routed } })
    (after := { before with ip := stages.configured }) stages.configureIp
  have unset : stages.configured.host.redirect4_set = false := by
    have field := congrArg (fun ip : StackEffect.StackIp R MB => ip.host.redirect4_set) configured
    exact field
  have takeAgain : (stages.gw.own, stages.gw.taken) = (none, stages.configured.host) :=
    Result.ok_injective (stages.gw.take.symm.trans (take_redirect4_unset stages.configured _ unset))
  have takenEq : stages.gw.taken = stages.configured.host := congrArg Prod.snd takeAgain
  have hostEq : stages.configured.host = _ :=
    congrArg (fun ip : StackEffect.StackIp R MB => ip.host) configured
  unfold NativeStackConfigureStages.written NativeStackConfigureStages.configuredWritten
  rw [takenEq]
  unfold gatewayWritten
  rw [hostEq]

/-- `keepWritten` on the configured host with only the gateway written. -/
theorem NativeStackConfigureStages.keepConfigured
    (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing out) :
    Host.keep_redirect4 (ipMem R MB) stages.configuredWritten before.last_now stages.redirect =
      ok stages.gw.kept := by
  rw [← stages.written_eq]; exact stages.keepWritten

/-- The messages owed are rechecked for IPv4 on the host the Redirect step leaves. -/
theorem NativeStackConfigureStages.recheckKept
    (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing out) :
    Host.revalidate_owed (ipMem R MB) stages.gw.kept before.last_now .V4 =
      ok stages.gatewaySet.host :=
  stages.gw.recheck

/-- `Ip.set_gateway4` changes only the host. -/
theorem NativeStackConfigureStages.gatewaySetEq
    (stages : NativeStackConfigureStages before v4 n4 v6 n6 routing out) :
    stages.gatewaySet = { stages.configured with host := stages.gatewaySet.host } :=
  stages.gw.shape

end

#print axioms NativeStackConfigureStages.keepWritten
#print axioms NativeStackConfigureStages.written_eq
#print axioms NativeStackConfigureStages.keepConfigured
#print axioms NativeStackConfigureStages.recheckKept
#print axioms NativeStackConfigureStages.gatewaySetEq

end StackGlue.Poll
