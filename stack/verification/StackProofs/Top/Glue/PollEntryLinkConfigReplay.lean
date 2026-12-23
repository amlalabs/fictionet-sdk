import StackProofs.Top.Glue.PollConfigureLinkConfigRel
import StackProofs.Top.Glue.PollEntryLinkConfigDirect
import StackProofs.Top.Glue.PollEntryRoutesReplay

/-! # Direct Link configuration under the four-layer chain

Lifts a direct Link command (`PollEntryLinkConfigDirect`) and the Link half of
`Stack.configure` (`PollConfigureLinkConfigRel`) across the nested chain
invariant, with the combinators of `PollEntryRoutesSpec`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_link fictionet_layer_ip
open Machines Machines.Calls
open LinkLayerState LinkLayerTop LinkLayerArp LinkLayerNdCore LinkLayerNdBridge LinkLayerForm LinkDriven LinkEffect

set_option autoImplicit false

namespace StackGlue.Poll

/-! ## Nested four-layer chain history hooks (via `PollEntryRoutesSpec`) -/

section ChainHooks

variable {L₂ U Ab' Ab'' Rq₂ Rq₃ Ur₂ Ur₃ Q₂ A₂ Q₃ A₃ KL₂ KNet KU : Type}
  {up : layer.Takes L₂ (fictionet_interface_packets.ToIp (Slice U8)) Ab'
    fictionet_interface_packets.Taken Ur₂ Rq₂ (fictionet_interface_packets.Frame U32)
    fictionet_interface_datagrams.SendRefusal KL₂}
  {netTakes : layer.Takes
    (layer.Chain StackDriven.LinkState L₂ Rq₂ (fictionet_interface_packets.Frame U32)
      fictionet_interface_datagrams.SendRefusal)
    (fictionet_interface_frames.Wire (Slice U8)) Ab' fictionet_interface_frames.Device
    Ur₂ Rq₂ fictionet_interface_frames.Device fictionet_interface_datagrams.SendRefusal KNet}
  {transTakes : layer.Takes U Ab' Ab'' Ur₂ Ur₃ Rq₃ Rq₂
    fictionet_interface_datagrams.SendRefusal KU}
  {I₂ : L₂ → List (Ev (fictionet_interface_packets.ToIp (Slice U8)) Ab' Rq₂ Ur₂
    (fictionet_interface_packets.Frame U32) fictionet_interface_packets.Taken Q₂ A₂
    fictionet_interface_datagrams.SendRefusal) → Prop}
  {upperInv : U → List (Ev Ab' Ab'' Rq₃ Ur₃ Rq₂ Ur₂ Q₃ A₃
    fictionet_interface_datagrams.SendRefusal) → Prop}
  {ci : Q₂ → Bool} {ai : A₂ → Bool}

/-- Lift one `DirectLinkConfigCall` across the inner `Link + IP` `ChainInv`, leaving
`H_inner` unchanged. -/
theorem chain_inner_directLinkConfig_step {c₀ : _root_.Link.Calls.Config}
    {net : layer.Chain StackDriven.LinkState L₂ Rq₂ (fictionet_interface_packets.Frame U32)
      fictionet_interface_datagrams.SendRefusal}
    {link' : StackDriven.LinkState} {dc : DirectLinkConfigCall}
    {H_inner : List (Ev (fictionet_interface_frames.Wire (Slice U8)) Ab' Rq₂ Ur₂
      fictionet_interface_frames.Device fictionet_interface_frames.Device Q₂ A₂
      fictionet_interface_datagrams.SendRefusal)}
    (inv : ChainInv StackDriven.Prepare.linkTakes up (fun s h => ∃ g, LinkConfigRel c₀ s g h) I₂
      net H_inner)
    (hrun : applyDirectLinkConfig net.lower dc = ok link') :
    ChainInv StackDriven.Prepare.linkTakes up (fun s h => ∃ g, LinkConfigRel c₀ s g h) I₂
      { net with lower := link' } H_inner := by
  refine chain_inner_link_routes_step inv ?_
  rintro h₁ ⟨g₁, hrel⟩
  obtain ⟨link'', es₁, hrun', hrel'⟩ := directLinkConfig_linkRoutesStep c₀ net.lower g₁ h₁ dc hrel
  cases Library.ok_inj (hrun.symm.trans hrun')
  exact ⟨g₁ ++ es₁, hrel'⟩

/-- Lift one `DirectLinkConfigCall` across `Unlessoned (ChainInv Link IP)`, leaving `H_u` unchanged. -/
theorem unlessoned_directLinkConfig_step {c₀ : _root_.Link.Calls.Config}
    {net : layer.Chain StackDriven.LinkState L₂ Rq₂ (fictionet_interface_packets.Frame U32)
      fictionet_interface_datagrams.SendRefusal}
    {link' : StackDriven.LinkState} {dc : DirectLinkConfigCall}
    {H_u : List (Ev (fictionet_interface_frames.Wire (Slice U8)) Ab' Rq₂ Ur₂
      fictionet_interface_frames.Device fictionet_interface_frames.Device Q₂ A₂
      fictionet_interface_datagrams.SendRefusal)}
    (inv : Unlessoned ci ai
      (ChainInv StackDriven.Prepare.linkTakes up (fun s h => ∃ g, LinkConfigRel c₀ s g h) I₂)
      net H_u)
    (hrun : applyDirectLinkConfig net.lower dc = ok link') :
    Unlessoned ci ai
      (ChainInv StackDriven.Prepare.linkTakes up (fun s h => ∃ g, LinkConfigRel c₀ s g h) I₂)
      { net with lower := link' } H_u := by
  refine unlessoned_link_routes_step inv ?_
  rintro h₁ ⟨g₁, hrel⟩
  obtain ⟨link'', es₁, hrun', hrel'⟩ := directLinkConfig_linkRoutesStep c₀ net.lower g₁ h₁ dc hrel
  cases Library.ok_inj (hrun.symm.trans hrun')
  exact ⟨g₁ ++ es₁, hrel'⟩

/-- Lift one `DirectLinkConfigCall` across the full nested four-layer `ChainInv`, leaving
`H_outer` unchanged. -/
theorem chain_outer_directLinkConfig_step {c₀ : _root_.Link.Calls.Config}
    {state : layer.Chain
      (layer.Chain StackDriven.LinkState L₂ Rq₂ (fictionet_interface_packets.Frame U32)
        fictionet_interface_datagrams.SendRefusal)
      U Rq₃ Rq₂ fictionet_interface_datagrams.SendRefusal}
    {link' : StackDriven.LinkState} {dc : DirectLinkConfigCall}
    {H_outer : List (Ev (fictionet_interface_frames.Wire (Slice U8)) Ab'' Rq₃ Ur₃
      fictionet_interface_frames.Device fictionet_interface_frames.Device Q₃ A₃
      fictionet_interface_datagrams.SendRefusal)}
    (inv : ChainInv netTakes transTakes
      (Unlessoned ci ai (ChainInv StackDriven.Prepare.linkTakes up
        (fun s h => ∃ g, LinkConfigRel c₀ s g h) I₂))
      upperInv state H_outer)
    (hrun : applyDirectLinkConfig state.lower.lower dc = ok link') :
    ChainInv netTakes transTakes
      (Unlessoned ci ai (ChainInv StackDriven.Prepare.linkTakes up
        (fun s h => ∃ g, LinkConfigRel c₀ s g h) I₂))
      upperInv { state with lower := { state.lower with lower := link' } } H_outer := by
  refine chain_outer_link_routes_step inv ?_
  rintro h₁ ⟨g₁, hrel⟩
  obtain ⟨link'', es₁, hrun', hrel'⟩ :=
    directLinkConfig_linkRoutesStep c₀ state.lower.lower g₁ h₁ dc hrel
  cases Library.ok_inj (hrun.symm.trans hrun')
  exact ⟨g₁ ++ es₁, hrel'⟩

/-- Lift the full 5-stage Link half of native `Stack.configure` across the nested four-layer
`ChainInv` under its exact weakest clock premise (`addrs6Len = 0#usize ∨ self.last_now = self.link.now`),
leaving `H_outer` unchanged. -/
theorem chain_outer_stack_configure_link_step {R MB : Usize} {c₀ : _root_.Link.Calls.Config}
    {state : layer.Chain
      (layer.Chain StackDriven.LinkState L₂ Rq₂ (fictionet_interface_packets.Frame U32)
        fictionet_interface_datagrams.SendRefusal)
      U Rq₃ Rq₂ fictionet_interface_datagrams.SendRefusal}
    {self out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4Len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6Len : Usize} {routing : fictionet_layer_ip.given.Routing}
    {H_outer : List (Ev (fictionet_interface_frames.Wire (Slice U8)) Ab'' Rq₃ Ur₃
      fictionet_interface_frames.Device fictionet_interface_frames.Device Q₃ A₃
      fictionet_interface_datagrams.SendRefusal)}
    (hLinkEq : state.lower.lower = self.link)
    (inv : ChainInv netTakes transTakes
      (Unlessoned ci ai (ChainInv StackDriven.Prepare.linkTakes up
        (fun s h => ∃ g, LinkConfigRel c₀ s g h) I₂))
      upperInv state H_outer)
    (hcfg : Stack.configure self addrs4 addrs4Len addrs6 addrs6Len routing = ok (true, out))
    (hClock : addrs6Len = 0#usize ∨ self.last_now = self.link.now) :
    ChainInv netTakes transTakes
      (Unlessoned ci ai (ChainInv StackDriven.Prepare.linkTakes up
        (fun s h => ∃ g, LinkConfigRel c₀ s g h) I₂))
      upperInv { state with lower := { state.lower with lower := out.link } } H_outer := by
  refine chain_outer_link_routes_step inv ?_
  rintro h₁ ⟨g₁, hrel⟩
  rw [hLinkEq] at hrel
  obtain ⟨es₁, hrel', _, _⟩ := stack_configure_link_preserves_linkConfigRel hcfg hClock hrel
  exact ⟨g₁ ++ es₁, hrel'⟩

end ChainHooks

#print axioms chain_inner_directLinkConfig_step
#print axioms unlessoned_directLinkConfig_step
#print axioms chain_outer_directLinkConfig_step
#print axioms chain_outer_stack_configure_link_step

end StackGlue.Poll
