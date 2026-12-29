import StackProofs.Top.Glue.PollNativeArrived6
import StackProofs.Top.Glue.PollNativeUnifiedIpArrivalHistory
import StackProofs.Top.Glue.PollNativeUnifiedIpRouted

/-! # IP's own theorems on an IPv6 fragment, read on the stack's relation

What its events leave alone. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerTop IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory} {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4}
  {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {six₀ : StartSix} {ctor : Whole.State → Prop}
  {s : StackDriven.IpState im} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}

theorem routedEv_preservesSix {ev : Whole.Ev} (ordinary : ¬ ev.Reconfig) (t : U64) (address : TakenAddress)
    (router : Option U128) : (routedEv ev t address router).PreservesSix := by
  unfold routedEv
  split
  · trivial
  · cases router <;> first | exact ordinary | trivial

/-- No step of a fragment's arrival writes the IPv6 table. -/
theorem _root_.IpLayerTop.Fragment6.preservesSix {hosted : Hosted} {now : U64} {p : List UInt8} {group : Bool}
    {a s'} {es : List IpNativeRoutedEv} {st' : IpEvolvedState} {i : Ids4}
    (post : Fragment6 (ipMem im) c₀ hosted now p group st i a s' es st') : ∀ e ∈ es, e.PreservesSix := by
  intro e member
  rcases post.events e member with between | ⟨_, _, _, ordinary, rfl⟩
  · exact IpNativeRoutedEv.preservesSix_of_time_some (between.timed (c₀ := c₀))
  · exact routedEv_preservesSix ordinary.1 _ _ _

end StackGlue.Poll
