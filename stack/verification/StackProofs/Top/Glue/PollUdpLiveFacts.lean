import FictionetStack.Groups.device_Medium
import UdpLayer.Top.Form.LiveSettings
import UdpLayer.Top.Join.ReportPullForm
import FictionetLayerIp.Groups.Acquiring

/-! # The facts of the settings UDP has now

The facts of the boot settings stay true of the settings a sync installed, and a call reads alike
whether or not reports are pulled beside it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

/-- All 11 `LayerFactsOf` equations remain valid at any evolved live configuration `live`. -/
theorem layerFactsOf_effective {c₀ : Cfg} {facts₀ : Udp.Host.Facts}
    (lf : LayerFactsOf c₀ facts₀) (live : Option UdpLiveCfg) :
    LayerFactsOf (cfgWithLive c₀ live) (effectiveConfigFacts facts₀ c₀ live) := by
  cases live with
  | none => exact lf
  | some _ =>
    exact { settings := lf.settings
            send_buffer := lf.send_buffer
            max_send_options := lf.max_send_options
            max_ports := lf.max_ports
            host_addresses := rfl
            send_tunnel_ports := lf.send_tunnel_ports
            local_fragmentation := lf.local_fragmentation
            send_facts := rfl
            host := rfl
            ephemeral := lf.ephemeral
            ephemeral_draw := lf.ephemeral_draw }

/-- Extract `FactsMatchesBase` from `LayerFactsOf`. -/
theorem factsMatchesBase_of_layerFactsOf {c₀ : Cfg} {facts₀ : Udp.Host.Facts}
    (lf : LayerFactsOf c₀ facts₀) : FactsMatchesBase facts₀ c₀ :=
  ⟨lf.settings, lf.send_buffer, lf.max_send_options, lf.send_tunnel_ports,
    lf.local_fragmentation, lf.host_addresses, lf.host, lf.send_facts⟩

/-- `udpPullReading.above` on an ordinary call `.inl request` reads `callOf` over `ups (projectUdpHistory h)`. -/
theorem udpPullReading_above_call_inl (h : List UdpPullHistoryItem) (request : Qy) :
    udpPullReading.above (ups h) (.call (.inl request)) = .inl (callOf (ups (projectUdpHistory h)) request) := by
  dsimp only [udpPullReading, Udp.Host.udpResolutionReading]
  rw [← udpReading_above_call_eq (ups (projectUdpHistory h)) request]
  apply congrArg Sum.inl
  apply congrArg (fun p => Udp.Host.udpReading.above p (.call request))
  induction h with
  | nil => rfl
  | cons x xs ih =>
    unfold projectUdpHistory at ih ⊢
    cases x with
    | up t => cases t with
      | record v => exact congrArg (List.cons _) ih
      | answer a => cases a with
        | inl v => exact congrArg (List.cons _) ih
        | inr p => cases p with
          | Up v => exact congrArg (List.cons _) ih
          | Taken => exact ih
          | Nothing => exact ih
      | never r => exact congrArg (List.cons _) ih
    | above a => cases a with
      | unit _ _ | request _ | refusal _ => exact ih
      | call c => cases c <;> exact ih
    | lost t => cases t with
      | record _ | never _ => exact ih
      | answer a => cases a with
        | inl _ => exact ih
        | inr p => cases p <;> exact ih
    | below _ | offered _ | unsent _ | down _ | deferred _ | released | failedUp _ | failed _ | resolving _ | waiting _ =>
      exact ih

#print axioms layerFactsOf_effective
#print axioms factsMatchesBase_of_layerFactsOf
#print axioms udpPullReading_above_call_inl

end StackGlue.Poll
