import StackProofs.Top.Glue.PollNativeArrived6
import StackProofs.Top.Glue.PollNativeUnifiedIpArrivalHistory

/-! # IP's own theorems on an IPv6 fragment, read on the stack's relation

The two states as IP reads them, and what its events leave alone. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerTop IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : List Cidr6} {r4 : List routes.Route4}
  {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {six₀ : StartSix} {ctor : Whole.State → Prop}
  {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}

/-- The two states as IP's own theorems read them. -/
theorem IpNativeUnifiedAt.routedAt
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) :
    RoutedAt (ipMem R MB) c₀ ⟨c, e4, e6, r4, r6, st.groups4, st.groups6⟩ s st := by
  refine atSt.inv.toRoutedInv.at_ atSt.v6_entries ?_ atSt.hostConfig_eq (by rw [atSt.cfgBase]) atSt.addrs4Eq
    atSt.routes4Eq atSt.routes6Eq atSt.noStale4 atSt.clean6
  rintro ⟨k, r⟩ member ⟨n, z, finished⟩
  have held := (ipNativeRoutedRuns_specInv atSt.runsInit).2 k r n z member finished
  rw [atSt.inv.toRoutedInv.heldNone] at held
  cases held

theorem routedEv_preservesSix {ev : Whole.Ev} (ordinary : ¬ ev.Reconfig) (t : U64) (address : TakenAddress)
    (router : Option U128) : (routedEv ev t address router).PreservesSix := by
  unfold routedEv
  split
  · trivial
  · cases router <;> first | exact ordinary | trivial

/-- No step of a fragment's arrival writes the IPv6 table. -/
theorem _root_.IpLayerTop.Fragment6.preservesSix {hosted : Hosted} {now : U64} {p : List UInt8} {group : Bool}
    {a s'} {es : List IpNativeRoutedEv} {st' : IpEvolvedState}
    (post : Fragment6 (ipMem R MB) c₀ hosted now p group st a s' es st') : ∀ e ∈ es, e.PreservesSix := by
  intro e member
  rcases post.events e member with between | ⟨_, _, _, ordinary, rfl⟩
  · exact IpNativeRoutedEv.preservesSix_of_time_some (between.timed (c₀ := c₀))
  · exact routedEv_preservesSix ordinary _ _ _

#print axioms IpNativeUnifiedAt.routedAt
#print axioms IpLayerTop.Fragment6.preservesSix

end StackGlue.Poll
