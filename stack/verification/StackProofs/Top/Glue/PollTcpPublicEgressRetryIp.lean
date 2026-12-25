import StackProofs.Top.Glue.PollNativeUnifiedIpPrepared

/-! # IP's log across `want`

Asking IP to send later writes its wake times and nothing its history reads. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerPmtu IpLayerPathReport IpLayerV4 IpLayerV6 IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerSix
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- `want` keeps the routed log and the history as they are. -/
theorem IpNativeUnifiedRel.want_keeps {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32}
    {g6 : List U128} {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s next : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {now : U64}
    {rq : IpSend U32 Unit}
    (live : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (wanted : (ipLayer R MB).want s now rq = ok next) :
    IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor next l h := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := live
  obtain ⟨_, rfl⟩ := IpEffect.want_only_updates_wake (ipMem R MB) wanted
  exact ⟨c, e4, e6, r4, r6, st, { atSt with
    places := atSt.places.kept rfl
    inv := IpNativeRoutedInv.toUnified (IpNativeEvolvedInv.with_wake atSt.inv.toRoutedInv) }⟩

#print axioms IpNativeUnifiedRel.want_keeps

end StackGlue.Poll
