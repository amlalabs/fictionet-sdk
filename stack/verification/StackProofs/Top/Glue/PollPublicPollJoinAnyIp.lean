import StackProofs.Top.Glue.PollNetTraceSettings

/-! # `any_ip` is off where IP's relation holds

The steps of a poll read it there. When the relation takes `any_ip` as a setting, they need
the native fact that a step keeps it, and this file goes. -/

open Aeneas Aeneas.Std
open FictionetSpec.Ip.Host IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

theorem ipNativeUnified_any_ip_off {R MB : Usize} {c₀ : fictionet_layer_ip.Config}
    {e4₀ : List fictionet_layer_ip.Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : Whole.Six}
    {ctor : Whole.State → Prop} {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv}
    (live : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h) : s.host.config.any_ip = false := by
  obtain ⟨_, _, _, _, _, _, at_⟩ := live
  have config : s.host.config = _ := at_.inv.shadowRouted.cfgEq
  rw [config]; exact at_.inv.shadowRouted.cfgOk.any_ip_off

#print axioms ipNativeUnified_any_ip_off

end StackGlue.Poll
