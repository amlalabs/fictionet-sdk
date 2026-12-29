import StackProofs.Top.Glue.PollNativeIpAdmissionCompletedTable
import StackProofs.Top.Glue.PollNativeUnifiedIpRel

/-! IP at its history keeps in each slot the first fragment of the slot's own key. -/

open Aeneas Aeneas.Std Result fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open FictionetSpec.Ip FictionetSpec.Ip.Host
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory} {ip : StackEffect.StackIp im}

/-- IP at its history has such slots. -/
theorem IpNativeUnifiedRel.reasmNamed6 {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop} {l : List IpNativeRoutedEv} {h : List IpLayerTop.IpEv}
    (live : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor ip l h) : ReasmNamed6 ip := by
  obtain ⟨_, _, _, _, _, _, atSt⟩ := live
  have routed := atSt.inv
  obtain ⟨cfg, inv⟩ := routed.reasm
  exact ⟨cfg, _, _, inv, atSt.v6_entries, routed.holdNone⟩

#print axioms IpNativeUnifiedRel.reasmNamed6

end StackGlue.Poll
