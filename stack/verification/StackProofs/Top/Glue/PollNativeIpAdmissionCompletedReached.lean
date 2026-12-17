import StackProofs.Top.Glue.PollNativeIpAdmissionCompletedTable
import StackProofs.Top.Glue.PollNativeUnifiedIpRel

/-! IP at its history keeps in each slot the first fragment of the slot's own key. -/

open Aeneas Aeneas.Std Result fictionet_layer_ip
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {ip : StackEffect.StackIp R MB}

/-- IP at its history has such slots. -/
theorem IpNativeUnifiedRel.reasmNamed6 {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop} {l : List IpNativeRoutedEv} {h : List IpLayerTop.IpEv}
    (live : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor ip l h) : ReasmNamed6 ip := by
  obtain ⟨_, _, _, _, _, _, atSt⟩ := live
  have routed := atSt.inv.shadowRouted
  obtain ⟨cfg, life, reads, inv⟩ := routed.slots.reads routed.within
  exact ⟨cfg, life, _, _, reads.six, inv, atSt.v6_entries, routed.holdNone⟩

#print axioms IpNativeUnifiedRel.reasmNamed6

end StackGlue.Poll
