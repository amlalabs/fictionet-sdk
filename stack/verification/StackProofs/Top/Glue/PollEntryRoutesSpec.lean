import StackProofs.Top.Glue.PollHeadline
import StackProofs.Top.Glue.PollEntryRoutesFactor
import StackProofs.Top.Glue.PollEntryRoutesFixed
import LayerJoin.ChainIdle

/-! Standalone outer Link/IP route & address configuration API (`chainRoutesApi`)
and nested four-layer history lift for `Stack.configure` (`RoutesApplied`).

Aligned with Lane 4 (`chainAcquireApi`) and Lane 5 (`chainSocketSyncApi`):
each outer command updates only `state.lower.lower` (Link) or `state.lower.upper`
(IP) and returns `Unit` with zero fabricated upward answer. Link commands advance
only Link's RFC log `g₁` (leaving Link-to-IP `h₁` unchanged); IP commands advance
IP's RFC log `g₂` and append at most a network-internal control event classified
by `ci` to `h₂` and the inner `Chain` history, leaving the unlessoned inner
network history, Link, TCP, UDP, merged transport history `H`, and outer chain
history unchanged. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip fictionet_layer_link
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

/-- Atomic Link-layer configuration commands executed in native order by
`Stack.configure` (at the unchanged Link clock). -/
inductive LinkRoutesCall where
  | address4 (request : fictionet_interface_packets.Address4Request)
  | setIpv4Broadcasts (broadcasts : Slice U32)
  | request6 (now : U64) (request : fictionet_interface_packets.AddressRequest)

/-- Atomic IP-layer configuration commands executed in native order by
`Stack.configure`. -/
inductive IpRoutesCall where
  | takeRedirect4 (now : U64)
  | clearAddrs4
  | add4 (cidr : Cidr4)
  | setRouter4 (router4 : U32)
  | installRoutes (routing : fictionet_layer_ip.given.Routing)
  | configured
  | keepRedirect4 (now : U64) (learned : Option Redirect4)
  | recheckOwedV4 (now : U64)
  | configure6 (now : U64) (addresses : Slice Cidr6) (router6 : U128)

/-- Combined Link/IP configuration commands for `RoutesApplied`. -/
inductive RoutesCall where
  | link (call : LinkRoutesCall)
  | ip (call : IpRoutesCall)

/-- Execute one atomic Link-layer configuration command. -/
def applyLinkRoutesCall (link : StackDriven.LinkState) :
    LinkRoutesCall → Result StackDriven.LinkState
  | .address4 rq => Link.address4 StackEffect.Tx.linkMem link rq
  | .setIpv4Broadcasts bs => Link.set_ipv4_broadcasts StackEffect.Tx.linkMem link bs
  | .request6 now rq => discovery.Link.request StackEffect.Tx.linkMem link now rq

/-- Execute one atomic IP-layer configuration command. -/
def applyIpRoutesCall {R MB : Usize} (ip : StackDriven.IpState R MB) :
    IpRoutesCall → Result (StackDriven.IpState R MB)
  | .takeRedirect4 now => do
    let (_, host') ← Host.take_redirect4 (StackEffect.Tx.ipMem R MB) ip.host now
    ok { ip with host := host' }
  | .clearAddrs4 => ok { ip with host := { ip.host with v4_len := 0#usize } }
  | .add4 cidr => do
    let (_, h') ← Host.add4 (StackEffect.Tx.ipMem R MB) ip.host cidr
    ok { ip with host := h' }
  | .setRouter4 router4 =>
    ok { ip with host := { ip.host with config := { ip.host.config with gateway4 := router4 } } }
  | .installRoutes routing => do
    let h' ← install_routes ip.host routing
    ok { ip with host := h' }
  | .configured => Ip.configured (StackEffect.Tx.ipMem R MB) ip
  | .keepRedirect4 now learned => do
    let host' ← Host.keep_redirect4 (StackEffect.Tx.ipMem R MB) ip.host now learned
    ok { ip with host := host' }
  | .recheckOwedV4 now => do
    let host' ← Host.revalidate_owed (StackEffect.Tx.ipMem R MB) ip.host now .V4
    ok { ip with host := host' }
  | .configure6 now addrs6 router6 =>
    Ip.configure6 (StackEffect.Tx.ipMem R MB) ip now addrs6 router6

/-- Extend a nested four-layer chain API with outer Link/IP configuration calls,
updating only `state.lower.lower` (Link) or `state.lower.upper` (IP). -/
def chainRoutesApiOf
    {L₁ L₂ U Rq₁ Rq₂ Rq₃ N Q A LC IC : Type}
    (applyLink : L₁ → LC → Result L₁) (applyIp : L₂ → IC → Result L₂)
    (api : Api (layer.Chain (layer.Chain L₁ L₂ Rq₂ Rq₁ N) U Rq₃ Rq₂ N) Q A) :
    Api (layer.Chain (layer.Chain L₁ L₂ Rq₂ Rq₁ N) U Rq₃ Rq₂ N)
      (Sum Q (Sum LC IC)) (Sum A Unit) where
  admits state request := match request with
    | .inl q => api.admits state q
    | .inr _ => True
  call state now request := match request with
    | .inl q => do
      let (answer, next) ← api.call state now q
      ok (.inl answer, next)
    | .inr (.inl lc) => do
      let link' ← applyLink state.lower.lower lc
      ok (.inr (), { state with lower := { state.lower with lower := link' } })
    | .inr (.inr ic) => do
      let ip' ← applyIp state.lower.upper ic
      ok (.inr (), { state with lower := { state.lower with upper := ip' } })

theorem chainRoutesApiOf.call_link
    {L₁ L₂ U Rq₁ Rq₂ Rq₃ N Q A LC IC : Type}
    {applyLink : L₁ → LC → Result L₁} {applyIp : L₂ → IC → Result L₂}
    {api : Api (layer.Chain (layer.Chain L₁ L₂ Rq₂ Rq₁ N) U Rq₃ Rq₂ N) Q A}
    {state : layer.Chain (layer.Chain L₁ L₂ Rq₂ Rq₁ N) U Rq₃ Rq₂ N}
    {link' : L₁} {now : U64} {lc : LC}
    (write : applyLink state.lower.lower lc = ok link') :
    (chainRoutesApiOf applyLink applyIp api).call state now (.inr (.inl lc)) =
      ok (.inr (), { state with lower := { state.lower with lower := link' } }) := by
  simp [chainRoutesApiOf, write]

theorem chainRoutesApiOf.call_ip
    {L₁ L₂ U Rq₁ Rq₂ Rq₃ N Q A LC IC : Type}
    {applyLink : L₁ → LC → Result L₁} {applyIp : L₂ → IC → Result L₂}
    {api : Api (layer.Chain (layer.Chain L₁ L₂ Rq₂ Rq₁ N) U Rq₃ Rq₂ N) Q A}
    {state : layer.Chain (layer.Chain L₁ L₂ Rq₂ Rq₁ N) U Rq₃ Rq₂ N}
    {ip' : L₂} {now : U64} {ic : IC}
    (write : applyIp state.lower.upper ic = ok ip') :
    (chainRoutesApiOf applyLink applyIp api).call state now (.inr (.inr ic)) =
      ok (.inr (), { state with lower := { state.lower with upper := ip' } }) := by
  simp [chainRoutesApiOf, write]

section StackApi

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr

/-- Wrap any joined-stack API with the native Link/IP route & address
configuration commands. -/
abbrev chainRoutesApi {Q A : Type} (api : Api Layers Q A) :
    Api Layers (Sum Q (Sum LinkRoutesCall IpRoutesCall)) (Sum A Unit) :=
  chainRoutesApiOf applyLinkRoutesCall (applyIpRoutesCall (R := R) (MB := MB)) api

/-- Open poll API extended with the typed Link/IP route & address commands. -/
abbrev openPollRoutesApi
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (deviceMtu : U32) :
    Api Layers
      (Sum (Sum (layer.Either TcpLayerTopJoin.TcpSettleCall UdpLayerTop.UdpPullCall)
        ChainScheduleCall) (Sum LinkRoutesCall IpRoutesCall))
      (Sum (Sum (layer.Either TcpLayerTopJoin.TcpSettleAnswer UdpLayerTop.UdpPullAnswer)
        Bool) Unit) :=
  chainRoutesApi (openPollApi tcp udp deviceMtu)

theorem chainRoutesApi.call_link
    {Q A : Type} {api : Api Layers Q A} {state : Layers}
    {link' : StackDriven.LinkState} {now : U64} {lc : LinkRoutesCall}
    (write : applyLinkRoutesCall state.lower.lower lc = ok link') :
    (chainRoutesApi api).call state now (.inr (.inl lc)) =
      ok (.inr (), { state with lower := { state.lower with lower := link' } }) :=
  chainRoutesApiOf.call_link write

theorem chainRoutesApi.call_ip
    {Q A : Type} {api : Api Layers Q A} {state : Layers}
    {ip' : StackDriven.IpState R MB} {now : U64} {ic : IpRoutesCall}
    (write : applyIpRoutesCall state.lower.upper ic = ok ip') :
    (chainRoutesApi api).call state now (.inr (.inr ic)) =
      ok (.inr (), { state with lower := { state.lower with upper := ip' } }) :=
  chainRoutesApiOf.call_ip write

end StackApi

end StackGlue.Poll

namespace Machines.Calls

/-- Lift any joined-chain `Reach` trace into `chainRoutesApiOf`. -/
theorem Reach.withRoutesCallsOf
    {L₁ L₂ U Bl Ab' Rq₁ Rq₂ Rq₃ Rd Rf Ur' Q A LC IC N K : Type}
    {applyLink : L₁ → LC → Result L₁} {applyIp : L₂ → IC → Result L₂}
    {chain : layer.Takes (layer.Chain (layer.Chain L₁ L₂ Rq₂ Rq₁ N) U Rq₃ Rq₂ N)
      Bl Ab' Rf Ur' Rq₃ Rd N K}
    {api : Api (layer.Chain (layer.Chain L₁ L₂ Rq₂ Rq₁ N) U Rq₃ Rq₂ N) Q A}
    {backUp : Ur' → Ab' → Prop} {sized : Rq₃ → Nat → Prop}
    {initial final : layer.Chain (layer.Chain L₁ L₂ Rq₂ Rq₁ N) U Rq₃ Rq₂ N}
    (run : Reach chain api backUp initial sized final) :
    Reach chain (StackGlue.Poll.chainRoutesApiOf applyLink applyIp api) backUp initial sized final := by
  refine run.oneCall
    (P := Reach chain (StackGlue.Poll.chainRoutesApiOf applyLink applyIp api) backUp initial sized)
    .start ?_
  intro before after tick kind reached step
  cases step with
  | arrive e neq => exact .arrive reached e neq
  | refused arrive backs refuse => exact .refused reached arrive backs refuse
  | release arrive release => exact .release reached arrive release
  | heldRefused arrive held backs refuse release =>
    exact .heldRefused reached arrive held backs refuse release
  | @call _ request answer admitted returned =>
    refine .call (now := tick) (q := .inl request) (x := .inl answer) reached admitted ?_
    simp [StackGlue.Poll.chainRoutesApiOf, returned]
  | pull e => exact .pull reached e
  | pulledRefused pull backs refuse => exact .pulledRefused reached pull backs refuse
  | want e => exact .want reached e
  | prepare e => exact .prepare reached e
  | emit prepare len emit => exact .emit reached prepare len emit
  | unsent prepare unsent => exact .unsent reached prepare unsent
  | deferred prepare defer => exact .deferred reached prepare defer
  | wrap header len sized wrap => exact .wrap reached header len sized wrap

/-- Lift any joined-stack `Reach` / `PollReach` trace into `chainRoutesApi`. -/
theorem Reach.withRoutesCalls
    {R MB : Usize} {TM UM B G C O U P Rows Addr Bl Ab' Rd Rf Ur' Q A K : Type}
    {chain : layer.Takes (StackGlue.Poll.Joined R MB TM UM B G C O U P Rows Addr)
      Bl Ab' Rf Ur' (layer.Either layer.NoUnit layer.NoUnit) Rd
      fictionet_interface_datagrams.SendRefusal K}
    {api : Api (StackGlue.Poll.Joined R MB TM UM B G C O U P Rows Addr) Q A}
    {backUp : Ur' → Ab' → Prop}
    {sized : layer.Either layer.NoUnit layer.NoUnit → Nat → Prop}
    {initial final : StackGlue.Poll.Joined R MB TM UM B G C O U P Rows Addr}
    (run : Reach chain api backUp initial sized final) :
    Reach chain (StackGlue.Poll.chainRoutesApi api) backUp initial sized final :=
  run.withRoutesCallsOf

end Machines.Calls

namespace StackGlue.Poll

section RoutesReach

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr

/-- One atomic Link configuration command extends `PollReach` under `chainRoutesApi`. -/
theorem link_routes_call_reaches
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {Q A : Type} {api : Api Layers Q A} {initial current : Layers}
    {link' : StackDriven.LinkState} {lc : LinkRoutesCall}
    (prior : PollReach tcp udp (chainRoutesApi api) initial current)
    (write : applyLinkRoutesCall current.lower.lower lc = ok link') :
    PollReach tcp udp (chainRoutesApi api) initial
      { current with lower := { current.lower with lower := link' } } := by
  refine Reach.call (now := 0#u64) (q := .inr (.inl lc)) (x := .inr ()) prior trivial ?_
  exact chainRoutesApi.call_link write

/-- One atomic IP configuration command extends `PollReach` under `chainRoutesApi`. -/
theorem ip_routes_call_reaches
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {Q A : Type} {api : Api Layers Q A} {initial current : Layers}
    {ip' : StackDriven.IpState R MB} {ic : IpRoutesCall}
    (prior : PollReach tcp udp (chainRoutesApi api) initial current)
    (write : applyIpRoutesCall current.lower.upper ic = ok ip') :
    PollReach tcp udp (chainRoutesApi api) initial
      { current with lower := { current.lower with upper := ip' } } := by
  refine Reach.call (now := 0#u64) (q := .inr (.inr ic)) (x := .inr ()) prior trivial ?_
  exact chainRoutesApi.call_ip write

end RoutesReach

/-! ## Narrow RFC update seams and nested four-layer history lift -/

/-- Narrow RFC update seam for Link-side configuration commands: `applyLink`
advances `Rel₁` by appending RFC events to `g₁` while leaving the Link-to-IP
boundary history `h₁` unchanged (zero Link-to-IP `Takes` records emitted). -/
def LinkRoutesStep
    {L₁ E₁ Bl Ab Rq₁ Ur₁ Rd Rf Q₁ A₁ N LC : Type}
    (applyLink : L₁ → LC → Result L₁)
    (Rel₁ : L₁ → List E₁ → List (Ev Bl Ab Rq₁ Ur₁ Rd Rf Q₁ A₁ N) → Prop) : Prop :=
  ∀ (link : L₁) (g₁ : List E₁) (h₁ : List (Ev Bl Ab Rq₁ Ur₁ Rd Rf Q₁ A₁ N)) (lc : LC),
    Rel₁ link g₁ h₁ →
    ∃ link' es₁, applyLink link lc = ok link' ∧ Rel₁ link' (g₁ ++ es₁) h₁

/-- Append an optional control-call input event to a call history. -/
def appendOptCall {Bl Ab Rq Ur Rd Rf Q A N : Type}
    (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) (oq : Option Q) :
    List (Ev Bl Ab Rq Ur Rd Rf Q A N) :=
  match oq with
  | none => h
  | some q => h ++ [.above (.call q)]

/-- Narrow RFC update seam for IP-side configuration commands: `applyIp`
advances `Rel₂` by appending RFC events to `g₂` and an optional network-internal
control call (`callOf ic`, classified by `ci`) to `h₂` (with zero fabricated answer). -/
def IpRoutesStep
    {L₂ E₂ Ab Ab' Rq₂ Ur₂ Rq₁ Ur₁ Q₂ A₂ N IC : Type}
    (applyIp : L₂ → IC → Result L₂)
    (callOf : IC → Option Q₂)
    (Rel₂ : L₂ → List E₂ → List (Ev Ab Ab' Rq₂ Ur₂ Rq₁ Ur₁ Q₂ A₂ N) → Prop) : Prop :=
  ∀ (ip : L₂) (g₂ : List E₂) (h₂ : List (Ev Ab Ab' Rq₂ Ur₂ Rq₁ Ur₁ Q₂ A₂ N)) (ic : IC),
    Rel₂ ip g₂ h₂ →
    ∃ ip' es₂, applyIp ip ic = ok ip' ∧
      Rel₂ ip' (g₂ ++ es₂) (appendOptCall h₂ (callOf ic))

section NestedHistory

variable {L₁ L₂ U Bl Ab Ab' Ab'' Rq₁ Rq₂ Rq₃ Rd Rf Ur₁ Ur₂ Ur₃ Q₁ A₁ Q₂ A₂ Q₃ A₃ N KL₁ KL₂ KNet KU KChain : Type}
  {lo : layer.Takes L₁ Bl Ab Rf Ur₁ Rq₁ Rd N KL₁}
  {up : layer.Takes L₂ Ab Ab' Ur₁ Ur₂ Rq₂ Rq₁ N KL₂}
  {netTakes : layer.Takes (layer.Chain L₁ L₂ Rq₂ Rq₁ N) Bl Ab' Rf Ur₂ Rq₂ Rd N KNet}
  {transTakes : layer.Takes U Ab' Ab'' Ur₂ Ur₃ Rq₃ Rq₂ N KU}
  {I₁ : L₁ → List (Ev Bl Ab Rq₁ Ur₁ Rd Rf Q₁ A₁ N) → Prop}
  {I₂ : L₂ → List (Ev Ab Ab' Rq₂ Ur₂ Rq₁ Ur₁ Q₂ A₂ N) → Prop}
  {upperInv : U → List (Ev Ab' Ab'' Rq₃ Ur₃ Rq₂ Ur₂ Q₃ A₃ N) → Prop}
  {ci : Q₂ → Bool} {ai : A₂ → Bool}

theorem chain_inner_link_routes_step
    {net : layer.Chain L₁ L₂ Rq₂ Rq₁ N} {link' : L₁}
    {H_inner : List (Ev Bl Ab' Rq₂ Ur₂ Rd Rf Q₂ A₂ N)}
    (inv : ChainInv lo up I₁ I₂ net H_inner)
    (hstep : ∀ h₁, I₁ net.lower h₁ → I₁ link' h₁) :
    ChainInv lo up I₁ I₂ { net with lower := link' } H_inner := by
  obtain ⟨h₁, h₂, i₁, i₂, frame⟩ := inv
  exact ⟨h₁, h₂, hstep h₁ i₁, i₂, frame⟩

theorem chain_inner_ip_routes_step
    {net : layer.Chain L₁ L₂ Rq₂ Rq₁ N} {ip' : L₂} {oq : Option Q₂}
    {H_inner : List (Ev Bl Ab' Rq₂ Ur₂ Rd Rf Q₂ A₂ N)}
    (inv : ChainInv lo up I₁ I₂ net H_inner)
    (hstep : ∀ h₂, I₂ net.upper h₂ → I₂ ip' (appendOptCall h₂ oq)) :
    ChainInv lo up I₁ I₂ { net with upper := ip' } (appendOptCall H_inner oq) := by
  obtain ⟨h₁, h₂, i₁, i₂, lk, eb, ec, ed, eu, ea, el, kd⟩ := inv
  cases oq with
  | none =>
    exact ⟨h₁, h₂, i₁, hstep h₂ i₂, lk, eb, ec, ed, eu, ea, el, kd⟩
  | some q =>
    refine ⟨h₁, h₂ ++ [.above (.call q)], i₁, hstep h₂ i₂,
      ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩⟩
    all_goals simp [appendOptCall, lk.up, lk.down, lk.failed, lk.waiting, eb, ec, ed, eu, ea, el,
      kd.lower, kd.upper, kd.resolving, kd.failed]

theorem unlessoned_link_routes_step
    {net : layer.Chain L₁ L₂ Rq₂ Rq₁ N} {link' : L₁}
    {H_u : List (Ev Bl Ab' Rq₂ Ur₂ Rd Rf Q₂ A₂ N)}
    (inv : Unlessoned ci ai (ChainInv lo up I₁ I₂) net H_u)
    (hstep : ∀ h₁, I₁ net.lower h₁ → I₁ link' h₁) :
    Unlessoned ci ai (ChainInv lo up I₁ I₂) { net with lower := link' } H_u := by
  obtain ⟨H_inner, inv_inner, heq⟩ := inv
  exact ⟨H_inner, chain_inner_link_routes_step inv_inner hstep, heq⟩

theorem unlessoned_ip_routes_step
    {net : layer.Chain L₁ L₂ Rq₂ Rq₁ N} {ip' : L₂} {oq : Option Q₂}
    {H_u : List (Ev Bl Ab' Rq₂ Ur₂ Rd Rf Q₂ A₂ N)}
    (hci : ∀ q, oq = some q → ci q = true)
    (inv : Unlessoned ci ai (ChainInv lo up I₁ I₂) net H_u)
    (hstep : ∀ h₂, I₂ net.upper h₂ → I₂ ip' (appendOptCall h₂ oq)) :
    Unlessoned ci ai (ChainInv lo up I₁ I₂) { net with upper := ip' } H_u := by
  obtain ⟨H_inner, inv_inner, heq⟩ := inv
  refine ⟨appendOptCall H_inner oq, chain_inner_ip_routes_step inv_inner hstep, ?_⟩
  cases oq with
  | none => exact heq
  | some q =>
    simp only [appendOptCall, unlesson_append, heq, unlesson_cons, unlesson_nil, lessonEv,
      hci q rfl, ↓reduceIte, List.append_nil]

theorem chain_outer_link_routes_step
    {state : layer.Chain (layer.Chain L₁ L₂ Rq₂ Rq₁ N) U Rq₃ Rq₂ N}
    {link' : L₁} {H_outer : List (Ev Bl Ab'' Rq₃ Ur₃ Rd Rf Q₃ A₃ N)}
    (inv : ChainInv netTakes transTakes (Unlessoned ci ai (ChainInv lo up I₁ I₂))
      upperInv state H_outer)
    (hstep : ∀ h₁, I₁ state.lower.lower h₁ → I₁ link' h₁) :
    ChainInv netTakes transTakes (Unlessoned ci ai (ChainInv lo up I₁ I₂)) upperInv
      { state with lower := { state.lower with lower := link' } } H_outer := by
  obtain ⟨hC, hU, iC, iU, frame⟩ := inv
  exact ⟨hC, hU, unlessoned_link_routes_step iC hstep, iU, frame⟩

theorem chain_outer_ip_routes_step
    {state : layer.Chain (layer.Chain L₁ L₂ Rq₂ Rq₁ N) U Rq₃ Rq₂ N}
    {ip' : L₂} {oq : Option Q₂} {H_outer : List (Ev Bl Ab'' Rq₃ Ur₃ Rd Rf Q₃ A₃ N)}
    (hci : ∀ q, oq = some q → ci q = true)
    (inv : ChainInv netTakes transTakes (Unlessoned ci ai (ChainInv lo up I₁ I₂))
      upperInv state H_outer)
    (hstep : ∀ h₂, I₂ state.lower.upper h₂ → I₂ ip' (appendOptCall h₂ oq)) :
    ChainInv netTakes transTakes (Unlessoned ci ai (ChainInv lo up I₁ I₂)) upperInv
      { state with lower := { state.lower with upper := ip' } } H_outer := by
  obtain ⟨hC, hU, iC, iU, frame⟩ := inv
  exact ⟨hC, hU, unlessoned_ip_routes_step hci iC hstep, iU, frame⟩

/-- Replay route calls alongside any base API that preserves the joined history. -/
theorem chain_routes_reach_of
    {LC IC : Type}
    {chain : layer.Takes (layer.Chain (layer.Chain L₁ L₂ Rq₂ Rq₁ N) U Rq₃ Rq₂ N)
      Bl Ab'' Rf Ur₃ Rq₃ Rd N KChain}
    {QBase ABase : Type}
    {baseApi : Api (layer.Chain (layer.Chain L₁ L₂ Rq₂ Rq₁ N) U Rq₃ Rq₂ N) QBase ABase}
    {backUp : Ur₃ → Ab'' → Prop} {sizedUp : Rq₃ → Nat → Prop}
    (baseStep : ∀ {before after}, Reach chain baseApi backUp before sizedUp after →
      ∀ {history}, ChainInv netTakes transTakes
        (Unlessoned ci ai (ChainInv lo up I₁ I₂)) upperInv before history →
      ∃ nextHistory, ChainInv netTakes transTakes
        (Unlessoned ci ai (ChainInv lo up I₁ I₂)) upperInv after nextHistory)
    {applyLink : L₁ → LC → Result L₁} {applyIp : L₂ → IC → Result L₂}
    {callOf : IC → Option Q₂}
    (hci : ∀ ic q, callOf ic = some q → ci q = true)
    (stepLink : ∀ link h₁ lc, I₁ link h₁ → ∃ link', applyLink link lc = ok link' ∧ I₁ link' h₁)
    (stepIp : ∀ ip h₂ ic, I₂ ip h₂ →
      ∃ ip', applyIp ip ic = ok ip' ∧ I₂ ip' (appendOptCall h₂ (callOf ic)))
    {initial final : layer.Chain (layer.Chain L₁ L₂ Rq₂ Rq₁ N) U Rq₃ Rq₂ N}
    (run : Reach chain
      (chainRoutesApiOf applyLink applyIp baseApi)
      backUp initial sizedUp final)
    {history : List (Ev Bl Ab'' Rq₃ Ur₃ Rd Rf Q₃ A₃ N)}
    (start : ChainInv netTakes transTakes (Unlessoned ci ai (ChainInv lo up I₁ I₂))
      upperInv initial history) :
    ∃ nextHistory, ChainInv netTakes transTakes (Unlessoned ci ai (ChainInv lo up I₁ I₂))
      upperInv final nextHistory := by
  refine run.oneCall
    (P := fun state => ∃ h,
      ChainInv netTakes transTakes (Unlessoned ci ai (ChainInv lo up I₁ I₂)) upperInv state h)
    ⟨history, start⟩ ?_
  intro before after now kind witnessed step
  obtain ⟨h, inv⟩ := witnessed
  have replay (one : Reach chain baseApi backUp before sizedUp after) :
      ∃ h', ChainInv netTakes transTakes
        (Unlessoned ci ai (ChainInv lo up I₁ I₂)) upperInv after h' :=
    baseStep one inv
  cases step with
  | @call _ request answer admitted returned =>
    cases request with
    | inl q =>
      change baseApi.admits before q at admitted
      change (do
        let (value, state) ← baseApi.call before now q
        ok (Sum.inl value, state)) = ok (answer, after) at returned
      obtain ⟨⟨value, state⟩, called, hok⟩ := Library.bind_ok_inv returned
      have hstate : state = after := congrArg Prod.snd (Library.ok_inj hok)
      subst hstate
      exact replay (.call (now := now) (q := q) (x := value) .start admitted called)
    | inr rcall =>
      cases rcall with
      | inl lc =>
        change (do
          let link' ← applyLink before.lower.lower lc
          ok (Sum.inr (), { before with lower := { before.lower with lower := link' } })) =
            ok (answer, after) at returned
        obtain ⟨link', hset, hok⟩ := Library.bind_ok_inv returned
        have hafter : { before with lower := { before.lower with lower := link' } } = after :=
          congrArg Prod.snd (Library.ok_inj hok)
        subst hafter
        refine ⟨h, chain_outer_link_routes_step inv ?_⟩
        intro h₁ hi₁
        obtain ⟨link'', hset'', hi₁'⟩ := stepLink before.lower.lower h₁ lc hi₁
        cases Library.ok_inj (hset.symm.trans hset'')
        exact hi₁'
      | inr ic =>
        change (do
          let ip' ← applyIp before.lower.upper ic
          ok (Sum.inr (), { before with lower := { before.lower with upper := ip' } })) =
            ok (answer, after) at returned
        obtain ⟨ip', hset, hok⟩ := Library.bind_ok_inv returned
        have hafter : { before with lower := { before.lower with upper := ip' } } = after :=
          congrArg Prod.snd (Library.ok_inj hok)
        subst hafter
        refine ⟨h, chain_outer_ip_routes_step (hci ic) inv ?_⟩
        intro h₂ hi₂
        obtain ⟨ip'', hset'', hi₂'⟩ := stepIp before.lower.upper h₂ ic hi₂
        cases Library.ok_inj (hset.symm.trans hset'')
        exact hi₂'
  | arrive e neq => exact replay (.arrive .start e neq)
  | refused arrive backs refuse => exact replay (.refused .start arrive backs refuse)
  | release arrive release => exact replay (.release .start arrive release)
  | heldRefused arrive held backs refuse release =>
    exact replay (.heldRefused .start arrive held backs refuse release)
  | pull e => exact replay (.pull .start e)
  | pulledRefused pull backs refuse => exact replay (.pulledRefused .start pull backs refuse)
  | want e => exact replay (.want .start e)
  | prepare e => exact replay (.prepare .start e)
  | emit prepare len emit => exact replay (.emit .start prepare len emit)
  | unsent prepare unsent => exact replay (.unsent .start prepare unsent)
  | deferred prepare defer => exact replay (.deferred .start prepare defer)
  | wrap header len sized wrap => exact replay (.wrap .start header len sized wrap)

/-- Replay Link and IP route operations alongside native scheduler calls. -/
theorem chain_routes_schedule_reach
    {LC IC : Type}
    {chain : layer.Takes (layer.Chain (layer.Chain L₁ L₂ Rq₂ Rq₁ N) U Rq₃ Rq₂ N)
      Bl Ab'' Rf Ur₃ Rq₃ Rd N KChain}
    {baseApi : Api (layer.Chain (layer.Chain L₁ L₂ Rq₂ Rq₁ N) U Rq₃ Rq₂ N) Q₃ A₃}
    {lowerApi : Api (layer.Chain L₁ L₂ Rq₂ Rq₁ N) Q₂ A₂}
    {lowerBound chainBound : Nat}
    {back : Rf → Bl → Prop} {backMid : Ur₂ → Ab' → Prop} {backUp : Ur₃ → Ab'' → Prop}
    {sizedMid : Rq₂ → Nat → Prop} {sizedUp : Rq₃ → Nat → Prop} {sizedDown : Rd → Nat → Prop}
    {lowerInside : layer.Chain L₁ L₂ Rq₂ Rq₁ N → U64 → Prop}
    {chainInside : layer.Chain (layer.Chain L₁ L₂ Rq₂ Rq₁ N) U Rq₃ Rq₂ N → U64 → Prop}
    (lowerLaws : Lawful netTakes lowerApi lowerBound back backMid
      (Unlessoned ci ai (ChainInv lo up I₁ I₂)) sizedMid sizedDown (fun _ => True) lowerInside)
    {upperApi : Api U Q₃ A₃} {upperBound : Nat}
    {upperInside : U → U64 → Prop} {upperArrival : Ab' → Prop}
    (upperLaws : Lawful transTakes upperApi upperBound backMid backUp upperInv
      sizedUp sizedMid (fun _ => True) upperInside upperArrival)
    (res : JoinResolution netTakes transTakes
      (Unlessoned ci ai (ChainInv lo up I₁ I₂)) upperInv (fun _ => True))
    (chainLaws : Lawful chain baseApi chainBound back backUp
      (ChainInv netTakes transTakes (Unlessoned ci ai (ChainInv lo up I₁ I₂)) upperInv)
      sizedUp sizedDown (fun _ => True) chainInside)
    (answers : Answers chain backUp
      (ChainInv netTakes transTakes (Unlessoned ci ai (ChainInv lo up I₁ I₂)) upperInv))
    {applyLink : L₁ → LC → Result L₁} {applyIp : L₂ → IC → Result L₂}
    {callOf : IC → Option Q₂}
    (hci : ∀ ic q, callOf ic = some q → ci q = true)
    (stepLink : ∀ link h₁ lc, I₁ link h₁ → ∃ link', applyLink link lc = ok link' ∧ I₁ link' h₁)
    (stepIp : ∀ ip h₂ ic, I₂ ip h₂ →
      ∃ ip', applyIp ip ic = ok ip' ∧ I₂ ip' (appendOptCall h₂ (callOf ic)))
    {initial final : layer.Chain (layer.Chain L₁ L₂ Rq₂ Rq₁ N) U Rq₃ Rq₂ N}
    (run : Reach chain
      (chainRoutesApiOf applyLink applyIp
        (chainScheduleApi netTakes transTakes.LayerInst baseApi))
      backUp initial sizedUp final)
    {history : List (Ev Bl Ab'' Rq₃ Ur₃ Rd Rf Q₃ A₃ N)}
    (start : ChainInv netTakes transTakes (Unlessoned ci ai (ChainInv lo up I₁ I₂))
      upperInv initial history) :
    ∃ nextHistory, ChainInv netTakes transTakes (Unlessoned ci ai (ChainInv lo up I₁ I₂))
      upperInv final nextHistory :=
  chain_routes_reach_of
    (fun step _ start => chain_schedule_reach lowerLaws upperLaws res chainLaws answers step start)
    hci stepLink stepIp run start

end NestedHistory

/-! ## Four-layer stack refinement with Link/IP configuration calls -/

section FourLayer

variable {L L₂ A₀ B₀ Bl Ab Ab' Ab₁ Ab₂ Rq Rq₀ Rq₁ Rq₂ Rd Rf Rf' Ur Ur₁ Ur₂ : Type}
  {Q A Q₂ A₂ Q₃ X₃ Q₄ X₄ LC IC N KL KL₂ KA KB : Type}
  {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ : Type}

/-- Four-layer stack refinement matching `iface_reach_joined_recorded` while
admitting outer Link/IP configuration calls (`chainRoutesApiOf`). -/
theorem iface_reach_joined_recorded_with_routes
    {l₁ : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
    {l₂ : layer.Takes L₂ Ab Ab' Ur (layer.PairRefusal Ab' Rf') Rq₀ Rq N KL₂}
    {u₁ : layer.Takes A₀ Ab' Ab₁ Rf' Ur₁ Rq₁ Rq₀ N KA}
    {u₂ : layer.Takes B₀ Ab' Ab₂ Rf' Ur₂ Rq₂ Rq₀ N KB}
    {api₁ : Api L Q A} {api₂ : Api L₂ Q₂ A₂} {a₃ : Api A₀ Q₃ X₃} {a₄ : Api B₀ Q₄ X₄}
    {num : layer.Routed Ab'}
    {r₁ : Rfc E₁ B₁ U₁ W₁ D₁}
    {rd₁ : Reading B₁ U₁ W₁ D₁ (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)}
    {r₂ : Rfc E₂ B₂ U₂ W₂ D₂}
    {rd₂ : Reading B₂ U₂ W₂ D₂ (Took Ab N) (Told Ab' A₂ N)
      (Asked Rq₀ (layer.PairRefusal Ab' Rf') Q₂) (Item Rq Ur)}
    {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
    {rd₃ : Reading B₃ U₃ W₃ D₃ (Took Ab' N) (Told Ab₁ X₃ N) (Asked Rq₁ Ur₁ Q₃) (Item Rq₀ Rf')}
    {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
    {rd₄ : Reading B₄ U₄ W₄ D₄ (Took Ab' N) (Told Ab₂ X₄ N) (Asked Rq₂ Ur₂ Q₄) (Item Rq₀ Rf')}
    {b₁ b₂ b₃ b₄ : Nat} {back : Rf → Bl → Prop} {bk₁ : Ur → Ab → Prop} {bk₂ : Rf' → Ab' → Prop}
    {u₃ : Ur₁ → Ab₁ → Prop} {u₄ : Ur₂ → Ab₂ → Prop}
    {Rel₁ : L → List E₁ → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
    {Rel₂ : L₂ → List E₂ → List (Ev Ab Ab' Rq₀ (layer.PairRefusal Ab' Rf') Rq Ur Q₂ A₂ N) → Prop}
    {Rel₃ : A₀ → List E₃ → List (Ev Ab' Ab₁ Rq₁ Ur₁ Rq₀ Rf' Q₃ X₃ N) → Prop}
    {Rel₄ : B₀ → List E₄ → List (Ev Ab' Ab₂ Rq₂ Ur₂ Rq₀ Rf' Q₄ X₄ N) → Prop}
    {sz₃ : Rq₁ → Nat → Prop} {sz₄ : Rq₂ → Nat → Prop} {sz₂ : Rq₀ → Nat → Prop}
    {sz₁ : Rq → Nat → Prop} {sz₀ : Rd → Nat → Prop}
    {al₁ al₂ al₃ al₄ : Bool}
    (m₁ : MeetsRfc l₁ api₁ r₁ rd₁ b₁ back bk₁ Rel₁ sz₁ sz₀ al₁)
    (m₂ : MeetsRfc l₂ api₂ r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁ al₂)
    {ev₃ ev₄ : Option (Ab' → Prop)}
    (m₃ : MeetsRfc u₁ a₃ r₃ rd₃ b₃ bk₂ u₃ Rel₃ sz₃ sz₂ al₃ ev₃)
    (m₄ : MeetsRfc u₂ a₄ r₄ rd₄ b₄ bk₂ u₄ Rel₄ sz₄ sz₂ al₄ ev₄)
    (hand : HandsOff (ChainInv l₁ l₂ (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h))
      (fun x => evidenceOk ev₃ x ∧ evidenceOk ev₄ x))
    (p₂ : PadsNothing l₂ (fun t => ∃ l h, Rel₂ t l h))
    (p₃ : PadsNothing u₁ (fun t => ∃ l h, Rel₃ t l h))
    (p₄ : PadsNothing u₂ (fun t => ∃ l h, Rel₄ t l h))
    (nh₁ : ∀ t now b t', l₁.arrive t now b ≠ ok (.Held, t'))
    (total : ∀ x, ∃ n, num.protocol x = ok n) (hb : b₁ + b₂ + max b₃ b₄ ≤ Usize.max)
    (fwd₃ : ∀ t f, u₁.LayerInst.forward_refusal t f = ok f)
    (fwd₄ : ∀ t f, u₂.LayerInst.forward_refusal t f = ok f)
    {ci : Q₂ → Bool} {ai : A₂ → Bool}
    {Lessoni : Type} {ti : layer.Told _ Lessoni} {rix : layer.Learns _ Lessoni} {vi : Lessoni → Prop}
    (joini : JoinLessons l₁ l₂ ti rix
      (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h)
      bk₁ (pairBack bk₂) (fun _ => True) vi)
    {Lesson : Type} {t : layer.Told _ Lesson} {rx : layer.Learns _ Lesson} {v : Lesson → Prop}
    (join : JoinLessons (chainT l₂ l₁ ti rix) (pairT num u₂ u₁) t rx
      (Unlessoned ci ai (ChainInv l₁ l₂ (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h)))
      (PairInv num (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h))
      (pairBack bk₂) (pairBackUp u₃ u₄) (fun _ => True) v)
    (insideRetry : joini.Operations) (retries : join.Operations)
    (resi : JoinResolution l₁ l₂ (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h)
      (fun _ => True))
    (res : JoinResolution (chainT l₂ l₁ ti rix) (pairT num u₂ u₁)
      (ChainInv l₁ l₂ (fun s h => ∃ l, Rel₁ s l h) (fun s h => ∃ l, Rel₂ s l h))
      (PairInv num (fun s h => ∃ l, Rel₃ s l h) (fun s h => ∃ l, Rel₄ s l h)) (fun _ => True))
    {applyLink : L → LC → Result L} {applyIp : L₂ → IC → Result L₂}
    {callOf : IC → Option Q₂}
    (linkStep : LinkRoutesStep applyLink Rel₁)
    (ipStep : IpRoutesStep applyIp callOf Rel₂)
    (hRoutesLesson : ∀ ic q, callOf ic = some q → ci q = true)
    {s₀ s}
    (run : Reach (chainT (pairT num u₂ u₁) (chainT l₂ l₁ ti rix) t rx)
      (chainRoutesApiOf applyLink applyIp
        (chainScheduleApi (chainT l₂ l₁ ti rix) (pairT num u₂ u₁).LayerInst
          (chainApi (pairApi a₃ a₄))))
      (pairBackUp u₃ u₄) s₀ (pairSized sz₃ sz₄) s)
    (start₁ : Rel₁ s₀.lower.lower [] []) (start₂ : Rel₂ s₀.lower.upper [] [])
    (start₃ : Rel₃ s₀.upper.first [] []) (start₄ : Rel₄ s₀.upper.second [] []) :
    ∃ g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ H,
      Rel₁ s.lower.lower g₁ h₁ ∧ Rel₂ s.lower.upper g₂ h₂ ∧ Rel₃ s.upper.first g₃ h₃ ∧
      Rel₄ s.upper.second g₄ h₄ ∧
      Machines.Calls.Joined r₁ rd₁ r₂ rd₂ g₁ h₁ g₂ h₂ ∧
      JoinedPairRecorded ci ai r₂ rd₂ r₃ rd₃ r₄ rd₄ num
        s.upper.first_number s.upper.second_number g₂ h₂ g₃ h₃ g₄ h₄ H := by
  have hC := chain_lawful joini.toHeldLessons insideRetry resi m₁.lawful m₁.answers m₂.lawful
    p₂.ofRel (by omega) (fun _ _ _ _ _ => trivial)
  have haC := chain_answers joini resi m₁.lawful m₁.answers m₂.lawful m₂.answers
    (fun _ _ _ _ _ => trivial)
  have hP := pair_lawful (num := num) m₃.lawful m₄.lawful fwd₃ fwd₄ total
  have haP := pair_answers (num := num) m₃.lawful m₄.lawful m₃.answers m₄.answers total
  have hc := chain_lawful join.toHeldLessons retries (res.unlessoned ci ai) hC.unlessoned
    haC.unlessoned hP (pair_padsNothing p₃.ofRel p₄.ofRel) hb hand.unlessoned
  have ha := chain_answers join (res.unlessoned ci ai) hC.unlessoned haC.unlessoned hP haP
    hand.unlessoned
  have sLink : ∀ link h₁ lc, (∃ l, Rel₁ link l h₁) →
      ∃ link', applyLink link lc = ok link' ∧ ∃ l', Rel₁ link' l' h₁ := by
    rintro link h₁ lc ⟨g₁, rel₁⟩
    obtain ⟨link', es₁, hset, rel₁'⟩ := linkStep link g₁ h₁ lc rel₁
    exact ⟨link', hset, _, rel₁'⟩
  have sIp : ∀ ip h₂ ic, (∃ l, Rel₂ ip l h₂) →
      ∃ ip', applyIp ip ic = ok ip' ∧ ∃ l', Rel₂ ip' l' (appendOptCall h₂ (callOf ic)) := by
    rintro ip h₂ ic ⟨g₂, rel₂⟩
    obtain ⟨ip', es₂, hset, rel₂'⟩ := ipStep ip g₂ h₂ ic rel₂
    exact ⟨ip', hset, _, rel₂'⟩
  obtain ⟨_, -, H, ⟨hC', ⟨h₁, h₂, ⟨g₁, rel₁⟩, ⟨g₂, rel₂⟩, lk₁, -, -, -, eu, ea, eh₁, -, -⟩, rfl⟩,
      ⟨h₃, h₄, ⟨g₃, rel₃⟩, ⟨g₄, rel₄⟩, mg⟩, lk, -, -, -, -, -, -⟩ :=
    chain_routes_schedule_reach hC.unlessoned hP (res.unlessoned ci ai) hc ha
      hRoutesLesson sLink sIp run (history := [])
      ⟨[], [], ⟨[], ⟨[], [], ⟨[], start₁⟩, ⟨[], start₂⟩, Linked.nil, rfl, rfl,
        rfl, rfl, rfl, Or.inl rfl, KeepsDeferrals.nil⟩, rfl⟩,
        ⟨[], [], ⟨[], start₃⟩, ⟨[], start₄⟩, .nil⟩, Linked.nil, rfl, rfl, rfl, rfl,
        rfl, Or.inl rfl, KeepsDeferrals.nil⟩
  refine ⟨g₁, h₁, g₂, h₂, g₃, h₃, g₄, h₄, H, rel₁, rel₂, rel₃, rel₄,
    ⟨m₁.kept rel₁, m₂.kept rel₂, lk₁.records⟩,
    ⟨m₂.kept rel₂, m₃.kept rel₃, m₄.kept rel₄, ⟨?_, ?_⟩, mg⟩⟩
  have nl : losts hC' = [] := by
    rcases eh₁ with e | ⟨⟨t, n, b, t', e⟩, -⟩
    · exact e
    · exact absurd e (nh₁ t n b t')
  · rw [← lk.up, ups_unlesson, ups_unlesson, ← eu, outs_of_losts _ nl]
  · rw [← lk.down, aboves_unlesson, aboves_unlesson, ea]

end FourLayer

#print axioms chainRoutesApiOf.call_link
#print axioms chainRoutesApiOf.call_ip
#print axioms chainRoutesApi.call_link
#print axioms chainRoutesApi.call_ip
#print axioms Reach.withRoutesCallsOf
#print axioms Reach.withRoutesCalls
#print axioms link_routes_call_reaches
#print axioms ip_routes_call_reaches
#print axioms chain_inner_link_routes_step
#print axioms chain_inner_ip_routes_step
#print axioms unlessoned_link_routes_step
#print axioms unlessoned_ip_routes_step
#print axioms chain_outer_link_routes_step
#print axioms chain_outer_ip_routes_step
#print axioms chain_routes_reach_of
#print axioms chain_routes_schedule_reach
#print axioms iface_reach_joined_recorded_with_routes

end StackGlue.Poll
