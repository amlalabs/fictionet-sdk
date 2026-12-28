import StackProofs.Top.Glue.PollIpExpireStep
import LinkLayer.Top.Form.DisabledV6.Pull
import StackProofs.Top.Glue.PollConfigureBareIpLink
import StackProofs.Top.Glue.PollLayerLiveHistoryParametricCore
import LinkLayer.Top.Mtu.Ipv6Up
import LinkLayer.Top.Form.BareIp.Meets
import StackProofs.Top.Glue.PollEntryBareIpConfigRel

/-! # Bare-IP configured Link: `Stack.configure` replay, chain hooks, and `ParametricJoinedBundle`

Builds on `PollEntryBareIpConfigMeets` (transitively re-exporting
`PollEntryBareIpConfigRel` and `PollEntryBareIpConfigRequest`) to provide:
1. Full 5-stage native `Stack.configure` Link replay into `BareIpConfigRel c₀`
   with zero clock premise (`stack_configure_link_preserves_bareIpConfigRel`),
   exposing unchanged `now`, `medium = .Ip`, and BOTH outgoing Link MTUs
   (`device_mtu` and `nd.link_mtu`).
2. Nested four-layer `ChainInv` hooks for direct `LinkRoutesCall` steps and
   `Stack.configure`'s Link half.
3. Bare-IP `ParametricJoinedBundle` components (`bareIpConfig_hands_v6_ok`,
   `BareIpLogRel.resolving_v6`, `bareIpConfig_joinResolution_of_ip`,
   `bareIpConfig_link_ip_resolution`, `bareIpConfig_ip_fits_link`, and
   `bareIpConfig_parametricJoinedBundle`). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_link fictionet_layer_ip
open Machines Machines.Calls
open LinkLayerState LinkLayerArp LinkLayerNdCore LinkLayerNdWire LinkLayerProgress LinkLayerBareIp LinkDriven
open LinkLayerForm

open LinkReceiveLimit (Unlimited meets_unlimited)

set_option autoImplicit false

namespace StackGlue.Poll

/-! ## Section 2: Nested four-layer chain hooks for bare-IP routes -/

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

theorem chain_inner_bareIpConfig_routes_step {c₀ : _root_.Link.Calls.Config}
    {net : layer.Chain StackDriven.LinkState L₂ Rq₂ (fictionet_interface_packets.Frame U32)
      fictionet_interface_datagrams.SendRefusal}
    {link' : StackDriven.LinkState} {lc : LinkRoutesCall}
    {H_inner : List (Ev (fictionet_interface_frames.Wire (Slice U8)) Ab' Rq₂ Ur₂
      fictionet_interface_frames.Device fictionet_interface_frames.Device Q₂ A₂
      fictionet_interface_datagrams.SendRefusal)}
    (inv : ChainInv StackDriven.Prepare.linkTakes up (fun s h => ∃ g, BareIpConfigRel c₀ s g h) I₂
      net H_inner)
    (hrun : applyLinkRoutesCall net.lower lc = ok link') :
    ChainInv StackDriven.Prepare.linkTakes up (fun s h => ∃ g, BareIpConfigRel c₀ s g h) I₂
      { net with lower := link' } H_inner := by
  refine chain_inner_link_routes_step inv ?_
  rintro h₁ ⟨g₁, hrel⟩
  obtain ⟨link'', es₁, hrun', hrel'⟩ := bareIpConfig_linkRoutesStep c₀ net.lower g₁ h₁ lc hrel
  cases Library.ok_inj (hrun.symm.trans hrun')
  exact ⟨g₁ ++ es₁, hrel'⟩

theorem unlessoned_bareIpConfig_routes_step {c₀ : _root_.Link.Calls.Config}
    {net : layer.Chain StackDriven.LinkState L₂ Rq₂ (fictionet_interface_packets.Frame U32)
      fictionet_interface_datagrams.SendRefusal}
    {link' : StackDriven.LinkState} {lc : LinkRoutesCall}
    {H_u : List (Ev (fictionet_interface_frames.Wire (Slice U8)) Ab' Rq₂ Ur₂
      fictionet_interface_frames.Device fictionet_interface_frames.Device Q₂ A₂
      fictionet_interface_datagrams.SendRefusal)}
    (inv : Unlessoned ci ai
      (ChainInv StackDriven.Prepare.linkTakes up (fun s h => ∃ g, BareIpConfigRel c₀ s g h) I₂)
      net H_u)
    (hrun : applyLinkRoutesCall net.lower lc = ok link') :
    Unlessoned ci ai
      (ChainInv StackDriven.Prepare.linkTakes up (fun s h => ∃ g, BareIpConfigRel c₀ s g h) I₂)
      { net with lower := link' } H_u := by
  refine unlessoned_link_routes_step inv ?_
  rintro h₁ ⟨g₁, hrel⟩
  obtain ⟨link'', es₁, hrun', hrel'⟩ := bareIpConfig_linkRoutesStep c₀ net.lower g₁ h₁ lc hrel
  cases Library.ok_inj (hrun.symm.trans hrun')
  exact ⟨g₁ ++ es₁, hrel'⟩

theorem chain_outer_bareIpConfig_routes_step {c₀ : _root_.Link.Calls.Config}
    {state : layer.Chain
      (layer.Chain StackDriven.LinkState L₂ Rq₂ (fictionet_interface_packets.Frame U32)
        fictionet_interface_datagrams.SendRefusal)
      U Rq₃ Rq₂ fictionet_interface_datagrams.SendRefusal}
    {link' : StackDriven.LinkState} {lc : LinkRoutesCall}
    {H_outer : List (Ev (fictionet_interface_frames.Wire (Slice U8)) Ab'' Rq₃ Ur₃
      fictionet_interface_frames.Device fictionet_interface_frames.Device Q₃ A₃
      fictionet_interface_datagrams.SendRefusal)}
    (inv : ChainInv netTakes transTakes
      (Unlessoned ci ai (ChainInv StackDriven.Prepare.linkTakes up
        (fun s h => ∃ g, BareIpConfigRel c₀ s g h) I₂))
      upperInv state H_outer)
    (hrun : applyLinkRoutesCall state.lower.lower lc = ok link') :
    ChainInv netTakes transTakes
      (Unlessoned ci ai (ChainInv StackDriven.Prepare.linkTakes up
        (fun s h => ∃ g, BareIpConfigRel c₀ s g h) I₂))
      upperInv { state with lower := { state.lower with lower := link' } } H_outer := by
  refine chain_outer_link_routes_step inv ?_
  rintro h₁ ⟨g₁, hrel⟩
  obtain ⟨link'', es₁, hrun', hrel'⟩ :=
    bareIpConfig_linkRoutesStep c₀ state.lower.lower g₁ h₁ lc hrel
  cases Library.ok_inj (hrun.symm.trans hrun')
  exact ⟨g₁ ++ es₁, hrel'⟩

theorem chain_outer_stack_configure_bareIp_link_step {R MB : Usize} {c₀ : _root_.Link.Calls.Config}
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
        (fun s h => ∃ g, BareIpConfigRel c₀ s g h) I₂))
      upperInv state H_outer)
    (hcfg : Stack.configure self addrs4 addrs4Len addrs6 addrs6Len routing = ok (true, out)) :
    ChainInv netTakes transTakes
      (Unlessoned ci ai (ChainInv StackDriven.Prepare.linkTakes up
        (fun s h => ∃ g, BareIpConfigRel c₀ s g h) I₂))
      upperInv { state with lower := { state.lower with lower := out.link } } H_outer := by
  refine chain_outer_link_routes_step inv ?_
  rintro h₁ ⟨g₁, hrel⟩
  rw [hLinkEq] at hrel
  obtain ⟨es₁, hrel', _, _, _, _⟩ := stack_configure_link_preserves_bareIpConfigRel hcfg hrel
  exact ⟨g₁ ++ es₁, hrel'⟩

end ChainHooks

/-! ## Section 3: Bare-IP `ParametricJoinedBundle` feed (`hand₁`, `resi`, `ip_fits_link`) -/

/-- IPv6 arrival-evidence handoff (`hand₁`) for `BareIpConfigRel c₀` over `linkConfigRfc c₀`. -/
theorem bareIpConfig_hands_v6_ok {c₀ : _root_.Link.Calls.Config} {deviceMtu : U32} {ahead : Prop}
    (hMtu : c₀.deviceMtu = deviceMtu.val) :
    HandsOff (fun s h => ∃ l, BareIpLogRel ahead c₀ s l h) (StackTcpHandOff.linkV6Ok deviceMtu) := by
  intro s h x ⟨l, cs, body⟩ hx b m heq
  subst heq
  have hmem : Told.record (fictionet_interface_packets.ToIp.Packet (.Ipv6 b m)) ∈ Machines.Calls.ups h :=
    List.mem_filterMap.mpr ⟨.up (.record (.Packet (.Ipv6 b m))), hx, rfl⟩
  have hup := LinkMtu.forall₂_mem_left body.kept.up hmem
  obtain ⟨u, hu_mem, hread⟩ := hup
  have hu_eq : u = _root_.Link.Calls.Up.ip (.ipv6 (b.val.map _root_.Link.ofWire) m) := by
    cases u with
    | ip pkt =>
      cases pkt with
      | ipv4 _ _ | failure _ => cases hread
      | ipv6 _ _ => simp [_root_.Link.Calls.linkReading] at hread; obtain ⟨rfl, rfl⟩ := hread; rfl
    | report _ | parameters _ | unreachable _ | answerDone | answerReport _ | answerParameters _ | sendRefused _ =>
      cases hread
  subst hu_eq
  rw [← hMtu]
  refine Nat.le_of_not_lt fun hlt => ?_
  obtain ⟨ev, hev_mem, hev_up⟩ := List.mem_flatMap.mp hu_mem
  obtain ⟨l₁, cs₁, cs₂, run₁, st₁⟩ := LinkMtu.runs_mem body.runs hev_mem
  cases ev with
  | normal e => exact LinkMtu.no_ipv6_up st₁.1 (linkConfigRuns_off hlt run₁) hev_up
  | directAddress4 _ | directSetIpv4Broadcasts _ | directRequest6 _ _ _ _
  | directSetAddress _ | directLearn4 _ _ _ =>
    simp [linkConfigRfc, Machines.Rfc.ofSteps] at hev_up

/-- Generic Link-IP `JoinResolution` (`resi`) pairing `BareIpConfigRel c₀` with
any IP relation `Rel₂` supplying `failed` and `waiting` hooks. -/
theorem bareIpConfig_joinResolution_of_ip
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 E₂ : Type}
    (mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c₀ : _root_.Link.Calls.Config)
    (Rel₂ : fictionet_layer_ip.Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → List E₂ → List PollIpEv → Prop)
    (okTime : U64 → Prop)
    (hFailed : ∀ {s : fictionet_layer_ip.Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
      {l : List E₂} {h : List PollIpEv} (token : U128),
      Rel₂ s l h → Rel₂ s l (h ++ [.failed token.val]))
    (hWaiting : ∀ {s : fictionet_layer_ip.Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
      {l : List E₂} {h : List PollIpEv} {now : Nat} (token : U128),
      Rel₂ s l (h ++ [.deferred now]) → Rel₂ s l (h ++ [.waiting token.val, .deferred now])) :
    JoinResolution
      (Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple Mem)
      (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused mem)
      (fun s h => ∃ l, Unlimited (BareIpConfigRel c₀) s l h)
      (fun s h => ∃ l, Rel₂ s l h)
      okTime where
  takeFailed := by
    rintro s h related
    exact ⟨none, s, rfl, by simpa using related⟩
  failed := by
    rintro _ _ _ s h _ token _ _ _ ⟨l, rel⟩
    exact ⟨s, rfl, l, hFailed token rel⟩
  resolving := by
    rintro s h request ⟨l, rel⟩
    obtain ⟨token, read, after⟩ := rel.1.resolving_v6 request
    exact ⟨token, s, read, l, after, rel.2⟩
  waiting := by
    intro _ _ _ s next _ _ _ _ _ token _ _ _ deferred ⟨l, rel⟩ _ _ _
    exact ⟨s, next, rfl, deferred, l, hWaiting token rel⟩

/-- Link-IP `JoinResolution` (`resi`) pairing `BareIpConfigRel c₀` with `IpRelHosts`. -/
theorem bareIpConfig_link_ip_resolution
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c₀ : _root_.Link.Calls.Config)
    (hosts : FictionetSpec.Ip.Host.Whole.Hosts)
    (ipConfig : fictionet_layer_ip.Config) (addresses4 : List fictionet_layer_ip.Cidr4)
    (groups4 : List U32) (groups6 : List U128) (initial : FictionetSpec.Ip.Host.Whole.State → Prop)
    (okTime : U64 → Prop) :
    JoinResolution
      (Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple Mem)
      (Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused mem)
      (fun s h => ∃ l, Unlimited (BareIpConfigRel c₀) s l h)
      (fun s h => ∃ l, IpLayerTop.IpRelHosts mem hosts ipConfig addresses4 groups4 groups6 initial s l h)
      okTime :=
  bareIpConfig_joinResolution_of_ip mem c₀ _ okTime
    (fun token rel => rel.record_failed token.val)
    (fun token rel => rel.record_waiting token.val)

/-- Derive `StackDriven.Own.ip_fits_link` from `BareIpConfigRel c₀` and `IpRelHosts`
using BOTH outgoing Link MTUs (`device_mtu` and `nd.link_mtu`). -/
theorem bareIpConfig_ip_fits_link
    {R MB : Usize} {c₀ : _root_.Link.Calls.Config}
    {s₀ s₁ : StackDriven.LinkState} {l₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    {H : FictionetSpec.Ip.Host.Whole.Hosts} {ipCfg : fictionet_layer_ip.Config}
    {e4 : List fictionet_layer_ip.Cidr4} {g4 : List U32} {g6 : List U128}
    {ct : FictionetSpec.Ip.Host.Whole.State → Prop}
    {s₂ : StackDriven.IpState R MB} {l₂ h₂}
    (start₁ : BareIpConfigRel c₀ s₀ [] [])
    (live₁ : BareIpConfigRel c₀ s₁ l₁ h₁)
    (live₂ : IpLayerTop.IpRelHosts (StackEffect.Tx.ipMem R MB) H ipCfg e4 g4 g6 ct s₂ l₂ h₂)
    (initMtu : s₀.device_mtu.val = ipCfg.mtu.val) :
    s₁.medium = .Ip →
      s₁.device_mtu.val = s₂.host.config.mtu.val ∧
      s₁.nd.link_mtu.val = s₂.host.config.mtu.val := by
  intro _
  obtain ⟨hDmtu, hLmtu⟩ := start₁.mtu_eq_start live₁
  obtain ⟨_, _, _, -, -, hIpMtu, -⟩ := ipInv_of_ipRelHosts live₂
  rw [hDmtu, hLmtu, hIpMtu]
  exact ⟨initMtu, initMtu⟩

end StackGlue.Poll
