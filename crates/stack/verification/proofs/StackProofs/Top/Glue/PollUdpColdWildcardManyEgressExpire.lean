import StackProofs.Top.Glue.PollNativeUnifiedIpExpire
import StackProofs.Top.Glue.PollUdpColdWildcardManyStagedPull

/-! # The lower relation where the device was full

The end of the reassemblies past their deadline is silent for IP, and leaves Link alone. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open FictionetSpec.Ip.Host
open IpLayerTop LinkLayerState
open Machines
open StackEffect.Tx (ipMem)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {E : Type} {linkBase : lm.State} {mtu : U32}
variable {pack : LinkBundlePack linkBase mtu E} {laws : LinkStagedClockLaws lm im pack.Rel₁}
variable {cfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
variable {g4 : List U32} {g6 : List U128} {six : StartSix} {ctor : Whole.State → Prop}
variable {stack : stackOn! lm im} {ip : StackEffect.StackIp im} {target : U64}
variable {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}

theorem ColdWildcardIngressLower.expire
    (lower : ColdWildcardIngressLower pack cfg e4 g4 g6 six ctor stack ll lh il ih)
    (ended : Ip.expire (ipMem im) stack.ip stack.last_now = ok ip) :
    ∃ ie, ColdWildcardIngressLower pack cfg e4 g4 g6 six ctor { stack with ip } ll lh (il ++ ie) ih ∧
      (∀ e ∈ ie, IpEvQuiet e) ∧
      (ipNativeRoutedRfc cfg e4 g4 g6 six).At ((ipNativeRoutedRfc cfg e4 g4 g6 six).clock il stack.last_now) ie := by
  obtain ⟨ie, rel, clock, told⟩ := ipNativeUnifiedRel_expired lower.ip lower.clock ended
  exact ⟨ie, ⟨lower.link, rel, clock⟩, told⟩

theorem ColdWildcardLowerAt.expire
    (lower : ColdWildcardLowerAt pack laws cfg e4 g4 g6 six ctor stack target ll lh il ih)
    (ended : Ip.expire (ipMem im) stack.ip stack.last_now = ok ip) :
    ∃ ie, ColdWildcardLowerAt pack laws cfg e4 g4 g6 six ctor { stack with ip } target ll lh (il ++ ie) ih ∧
      (∀ e ∈ ie, IpEvQuiet e) ∧
      (ipNativeRoutedRfc cfg e4 g4 g6 six).At ((ipNativeRoutedRfc cfg e4 g4 g6 six).clock il stack.last_now) ie := by
  rcases lower with staged | aligned
  · obtain ⟨ie, rel, clock, told⟩ := ipNativeUnifiedRel_expired staged.ip staged.clock ended
    exact ⟨ie, .inl ⟨staged.link, staged.targetTime, rel, clock⟩, told⟩
  · obtain ⟨ie, next, told⟩ := aligned.expire ended
    exact ⟨ie, .inr next, told⟩

#print axioms ColdWildcardLowerAt.expire

end StackGlue.Poll
