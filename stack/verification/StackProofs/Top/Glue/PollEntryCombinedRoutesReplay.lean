import StackProofs.Top.Glue.PollEntryCombinedRoutesSpec

/-! # Combined Link + IP route replay through `chain_routes_schedule_reach` and addressed-config prefix (Lane 14b)

Embeds guarded direct-call `Reach` traces into `chainRoutesApi` / `openPollAddressedConfigApi`,
instantiates `PollEntryRoutesSpec.chain_routes_schedule_reach` with both `LinkConfigRel` and
`IpConfigRel`, replays native `Stack.configure` in exact call order, lifts the full 9-stage
run across the nested 4-layer `ChainInv`, and composes both evolving models, real pending
report paths, effective live lookups, and `PrefixLive` in `PollEntryAddressedConfig`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_link fictionet_layer_ip
open LinkLayerState LinkLayerTop LinkLayerNdCore LinkLayerNdBridge LinkDriven
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev LinkRelEx (c₀ : _root_.Link.Calls.Config) (l : StackDriven.LinkState) (h : LinkCrossed) : Prop :=
  ∃ g, LinkConfigRel c₀ l g h
private abbrev IpRelEx {R MB : Usize} (hosts : Whole.Hosts) (ctor : Whole.State → Prop)
    (ip : StackDriven.IpState R MB) (h : List IpControlEv) : Prop := ∃ g, IpConfigRel hosts ctor ip g h
private abbrev IpRelGuardedEx {R MB : Usize} (allowNonemptyR6 : Bool) (hosts : Whole.Hosts)
    (ctor : Whole.State → Prop) (ip : StackDriven.IpState R MB) (h : List IpControlEv) : Prop :=
  ∃ g, IpConfigRel hosts ctor ip g h ∧ IpCombinedGuard allowNonemptyR6 ip

/-- Post-configuration live IPv4 and IPv6 next-hop lookup equations at `now`. -/
abbrev CombinedLiveLookups {R MB : Usize} (ip : StackDriven.IpState R MB) (now : U64) : Prop :=
  (∀ src dst tos, ∃ staticGw : Option U32,
    LongestPrefixRoute4 ((liveRoutes4 ip).map fun r => ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩)
      dst.bv now.val (staticGw.map UScalar.bv) ∧
    Host.next_hop4_for_at (StackEffect.Tx.ipMem R MB) ip.host src dst tos now =
      ok (hop4WithStatic ip.host.config (liveAddrs4 ip) (redirOf ip.host) staticGw src dst tos)) ∧
  (∀ dst6, ∃ staticGw : Option U128,
    LongestPrefixRoute6 ((liveRoutes6 ip).map fun r => ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩)
      dst6.bv now.val (staticGw.map UScalar.bv) ∧
    Host.next_hop6_at (StackEffect.Tx.ipMem R MB) ip.host dst6 now =
      ok ((hop6Of (staticGw.getD (liveGateway6 ip)) (liveAddrs6 ip) dst6).map (fun gw => .V6 (core.num.U128.to_be_bytes gw))))

/-- Effective post-configuration IPv4/IPv6 routes and default routers after `Stack.configure`. -/
abbrev CombinedEffectiveRoutes {R MB : Usize} (beforeIp afterIp : StackDriven.IpState R MB) (routing : Routing) : Prop :=
  liveGateway4 afterIp = routing.gateway4 ∧
  liveRoutes4 afterIp = routing.routes4.val.take (min routing.routes4_len.val (min 8 beforeIp.host.route_limits.1.val)) ∧
  liveRoutes6 afterIp = routing.routes6.val.take (min routing.routes6_len.val (min 8 beforeIp.host.route_limits.2.val)) ∧
  liveAddrs6 afterIp = [] ∧ afterIp.host.six.gateway = routing.gateway6

/-- Real post-configuration report-path replay bundle on `(link, ip)` at `now`. -/
abbrev CombinedPostReports {R MB : Usize} (c₀ : _root_.Link.Calls.Config) (hosts : Whole.Hosts) (ctor : Whole.State → Prop)
    (link : StackDriven.LinkState) (ip : StackDriven.IpState R MB)
    (g₁ : List LinkConfigEv) (h₁ : LinkCrossed) (g₂ : List IpConfigEv) (h₂ : List IpControlEv) (now : U64) : Prop :=
  (∃ linkDrained esD reports, LinkPullDrain now link linkDrained reports ∧
    LinkConfigRel c₀ linkDrained (g₁ ++ esD) (h₁ ++ reports.map (fun x => .up (.record x))) ∧
    linkDrained.owed_up_len = 0#usize) ∧
  (let token := if ip.failed_v6 = 0#u64 then none else some ip.failed_v6
   Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.take_failed_v6
     (StackEffect.Tx.ipMem R MB) ip = ok (token, { ip with failed_v6 := 0#u64 }) ∧
   CombinedRoutesRel c₀ hosts ctor link { ip with failed_v6 := 0#u64 }
     g₁ h₁ g₂ (h₂ ++ token.toList.map fun t => .failedUp t.val)) ∧
  ((StackDriven.Prepare.ipTakes R MB).pull ip now = ok (.Nothing, ip) ∧
    ∃ liveOwed, Owes (StackEffect.Tx.ipMem R MB) ip.host.icmp liveOwed)

section DirectApiEmbedding

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr

/-- Explicit embedding lifting any `chainRoutesApiOf applyDirectLinkConfig
applyDirectIpV4Config baseApi` reach into `chainRoutesApi baseApi`. -/
theorem lift_direct_routes_api
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {Q A : Type} {baseApi : Api Layers Q A} {initial final : Layers}
    (run : PollReach tcp udp
      (chainRoutesApiOf applyDirectLinkConfig (applyDirectIpV4Config (R := R) (MB := MB)) baseApi)
      initial final) :
    PollReach tcp udp (chainRoutesApi baseApi) initial final := by
  refine run.oneCall (P := PollReach tcp udp (chainRoutesApi baseApi) initial) .start ?_
  intro before after tick kind reached step
  cases step with
  | arrive e n => exact .arrive reached e n
  | refused a b r => exact .refused reached a b r
  | release a r => exact .release reached a r
  | heldRefused a h b r rel => exact .heldRefused reached a h b r rel
  | @call _ request answer admitted returned =>
    cases request with
    | inl q =>
      change baseApi.admits before q at admitted
      change (do let (v, next) ← baseApi.call before tick q; ok (Sum.inl v, next)) = ok (answer, after) at returned
      obtain ⟨⟨v, next⟩, called, hok⟩ := Library.bind_ok_inv returned
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Library.ok_inj hok)
      exact .call (now := tick) (q := .inl q) (x := .inl v) reached admitted (by simp [chainRoutesApi, chainRoutesApiOf, called])
    | inr rcall =>
      cases rcall with
      | inl dc =>
        change (do
          let link' ← applyDirectLinkConfig before.lower.lower dc
          ok (Sum.inr (), { before with lower := { before.lower with lower := link' } })) = ok (answer, after) at returned
        obtain ⟨link', hrun, hok⟩ := Library.bind_ok_inv returned
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Library.ok_inj hok)
        exact link_routes_call_reaches (lc := dc.toLinkRoutesCall before.lower.lower.now) reached
          (by rw [applyLinkRoutesCall_of_direct]; exact hrun)
      | inr ic =>
        change (do
          let ip' ← applyDirectIpV4Config before.lower.upper ic
          ok (Sum.inr (), { before with lower := { before.lower with upper := ip' } })) = ok (answer, after) at returned
        obtain ⟨ip', hrun, hok⟩ := Library.bind_ok_inv returned
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Library.ok_inj hok)
        exact ip_routes_call_reaches (ic := ic.toIpRoutesCall) reached hrun
  | pull e => exact .pull reached e
  | pulledRefused p b r => exact .pulledRefused reached p b r
  | want e => exact .want reached e
  | prepare e => exact .prepare reached e
  | emit p l e => exact .emit reached p l e
  | unsent p u => exact .unsent reached p u
  | deferred p d => exact .deferred reached p d
  | wrap h l s w => exact .wrap reached h l s w

/-- Specialization lifting `chainRoutesApiOf applyDirectLinkConfig applyDirectIpV4Config`
directly into `openPollAddressedConfigApi` (`PollEntryAddressedConfig`). -/
theorem lift_direct_to_addressed_config_api
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {deviceMtu : U32} {initial final : Layers}
    (run : PollReach tcp udp
      (chainRoutesApiOf applyDirectLinkConfig (applyDirectIpV4Config (R := R) (MB := MB))
        (chainSocketSyncApi tcp udp (openPollAcquireApi tcp udp deviceMtu)))
      initial final) :
    PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu) initial final :=
  with_addressed_transport_api (lift_direct_routes_api run)

end DirectApiEmbedding

local notation "WireFrame" => fictionet_interface_frames.Wire (Slice U8)
local notation "DevFrame" => fictionet_interface_frames.Device
local notation "SendRef" => fictionet_interface_datagrams.SendRefusal
local notation "IpRef" => layer.PairRefusal StackDriven.IpUp StackDriven.Unreachable

section ScheduleReach

variable {R MB : Usize} {U Ab'' Rq₃ Ur₃ Q₃ A₃ KNet KU KChain : Type}
  {c₀ : _root_.Link.Calls.Config} {hosts : Whole.Hosts} {ctor : Whole.State → Prop}
  {netTakes : layer.Takes (Network R MB) WireFrame StackDriven.IpUp DevFrame IpRef StackDriven.IpReq DevFrame SendRef KNet}
  {transTakes : layer.Takes U StackDriven.IpUp Ab'' IpRef Ur₃ Rq₃ StackDriven.IpReq SendRef KU}
  {chain : layer.Takes (layer.Chain (Network R MB) U Rq₃ StackDriven.IpReq SendRef)
    WireFrame Ab'' DevFrame Ur₃ Rq₃ DevFrame SendRef KChain}
  {baseApi : Api (layer.Chain (Network R MB) U Rq₃ StackDriven.IpReq SendRef) Q₃ A₃}
  {lowerApi : Api (Network R MB) IpControlCall RfcFormIpReading.IpAnswer} {upperApi : Api U Q₃ A₃}
  {upperInv : U → List (Ev StackDriven.IpUp Ab'' Rq₃ Ur₃ StackDriven.IpReq IpRef Q₃ A₃ SendRef) → Prop}
  {ci : IpControlCall → Bool} {ai : RfcFormIpReading.IpAnswer → Bool}
  {lowerBound upperBound chainBound : Nat}
  {back : DevFrame → WireFrame → Prop} {backMid : IpRef → StackDriven.IpUp → Prop} {backUp : Ur₃ → Ab'' → Prop}
  {sizedMid : StackDriven.IpReq → Nat → Prop} {sizedUp : Rq₃ → Nat → Prop} {sizedDown : DevFrame → Nat → Prop}
  {lowerInside : Network R MB → U64 → Prop} {upperInside : U → U64 → Prop} {upperArrival : StackDriven.IpUp → Prop}
  {chainInside : layer.Chain (Network R MB) U Rq₃ StackDriven.IpReq SendRef → U64 → Prop}

local notation "NetInv" => Unlessoned ci ai
  (ChainInv StackDriven.Prepare.linkTakes (StackDriven.Prepare.ipTakes R MB) (LinkRelEx c₀) (IpRelEx (R := R) (MB := MB) hosts ctor))
local notation "OuterInv" => ChainInv netTakes transTakes NetInv upperInv

private theorem directLinkConfig_stepEx : ∀ link h₁ dc, LinkRelEx c₀ link h₁ →
    ∃ link', applyDirectLinkConfig link dc = ok link' ∧ LinkRelEx c₀ link' h₁ := by
  rintro link h₁ dc ⟨g₁, rel₁⟩
  obtain ⟨link', es₁, hrun, rel₁'⟩ := directLinkConfig_linkRoutesStep c₀ link g₁ h₁ dc rel₁
  exact ⟨link', hrun, g₁ ++ es₁, rel₁'⟩

/-- Instantiates `PollEntryRoutesSpec.chain_routes_schedule_reach` simultaneously with
both evolving models over unconditional `DirectLinkConfigCall` + `DirectIpV4ConfigCall`. -/
theorem chain_routes_schedule_reach_direct
    (lowerLaws : Lawful netTakes lowerApi lowerBound back backMid NetInv sizedMid sizedDown (fun _ => True) lowerInside)
    (upperLaws : Lawful transTakes upperApi upperBound backMid backUp upperInv sizedUp sizedMid (fun _ => True) upperInside upperArrival)
    (res : JoinResolution netTakes transTakes NetInv upperInv (fun _ => True))
    (chainLaws : Lawful chain baseApi chainBound back backUp OuterInv sizedUp sizedDown (fun _ => True) chainInside)
    (answers : Answers chain backUp OuterInv)
    {initial final : layer.Chain (Network R MB) U Rq₃ StackDriven.IpReq SendRef}
    (run : Reach chain (chainRoutesApiOf applyDirectLinkConfig (applyDirectIpV4Config (R := R) (MB := MB))
        (chainScheduleApi netTakes transTakes.LayerInst baseApi)) backUp initial sizedUp final)
    {history : List (Ev WireFrame Ab'' Rq₃ Ur₃ DevFrame DevFrame Q₃ A₃ SendRef)}
    (start : OuterInv initial history) :
    ∃ nextHistory hU g₁ h₁ g₂ h₂, OuterInv final nextHistory ∧
      CombinedRoutesRel c₀ hosts ctor final.lower.lower final.lower.upper g₁ h₁ g₂ h₂ ∧ upperInv final.upper hU := by
  have stepIp : ∀ (ip : StackDriven.IpState R MB) h₂ ic, IpRelEx hosts ctor ip h₂ →
      ∃ ip', applyDirectIpV4Config ip ic = ok ip' ∧ IpRelEx hosts ctor ip' (appendOptCall h₂ ((fun _ => none) ic)) := by
    rintro ip h₂ ic ⟨g₂, rel₂⟩
    obtain ⟨ip', es₂, hrun, rel₂'⟩ := applyDirectIpV4Config_ipRoutesStep hosts ctor ip g₂ h₂ ic rel₂
    exact ⟨ip', hrun, g₂ ++ es₂, rel₂'⟩
  obtain ⟨nextHistory, invFinal⟩ := chain_routes_schedule_reach lowerLaws upperLaws res chainLaws
    answers (fun _ _ h => by cases h) directLinkConfig_stepEx stepIp run start
  have ⟨_, hU, ⟨_, ⟨h₁, h₂, ⟨g₁, rel₁⟩, ⟨g₂, rel₂⟩, _⟩, _⟩, iU, _⟩ := invFinal
  exact ⟨nextHistory, hU, g₁, h₁, g₂, h₂, invFinal, ⟨rel₁, rel₂⟩, iU⟩

section GuardedSchedule
variable (allowNonemptyR6 : Bool)
local notation "NetInvG" => Unlessoned ci ai
  (ChainInv StackDriven.Prepare.linkTakes (StackDriven.Prepare.ipTakes R MB) (LinkRelEx c₀)
    (IpRelGuardedEx (R := R) (MB := MB) allowNonemptyR6 hosts ctor))
local notation "OuterInvG" => ChainInv netTakes transTakes NetInvG upperInv

/-- Instantiates `PollEntryRoutesSpec.chain_routes_schedule_reach` simultaneously with
both evolving models across all 6 IP stages via `CombinedIpCall allowNonemptyR6`. -/
theorem chain_routes_schedule_reach_combined
    (lowerLaws : Lawful netTakes lowerApi lowerBound back backMid NetInvG sizedMid sizedDown (fun _ => True) lowerInside)
    (upperLaws : Lawful transTakes upperApi upperBound backMid backUp upperInv sizedUp sizedMid (fun _ => True) upperInside upperArrival)
    (res : JoinResolution netTakes transTakes NetInvG upperInv (fun _ => True))
    (chainLaws : Lawful chain baseApi chainBound back backUp OuterInvG sizedUp sizedDown (fun _ => True) chainInside)
    (answers : Answers chain backUp OuterInvG)
    {initial final : layer.Chain (Network R MB) U Rq₃ StackDriven.IpReq SendRef}
    (run : Reach chain (chainRoutesApiOf applyDirectLinkConfig (applyCombinedIpCall (R := R) (MB := MB) allowNonemptyR6)
        (chainScheduleApi netTakes transTakes.LayerInst baseApi)) backUp initial sizedUp final)
    {history : List (Ev WireFrame Ab'' Rq₃ Ur₃ DevFrame DevFrame Q₃ A₃ SendRef)}
    (start : OuterInvG initial history) :
    ∃ nextHistory hU g₁ h₁ g₂ h₂, OuterInvG final nextHistory ∧
      CombinedRoutesRel c₀ hosts ctor final.lower.lower final.lower.upper g₁ h₁ g₂ h₂ ∧
      IpCombinedGuard allowNonemptyR6 final.lower.upper ∧ upperInv final.upper hU := by
  have stepIp : ∀ (ip : StackDriven.IpState R MB) h₂ ic, IpRelGuardedEx allowNonemptyR6 hosts ctor ip h₂ →
      ∃ ip', applyCombinedIpCall allowNonemptyR6 ip ic = ok ip' ∧
        IpRelGuardedEx allowNonemptyR6 hosts ctor ip' (appendOptCall h₂ ((fun _ => none) ic)) := by
    rintro ip h₂ ic ⟨g₂, rel₂, hg⟩
    obtain ⟨ip', es₂, hrun, rel₂', hg'⟩ := applyCombinedIpCall_ipRoutesStep allowNonemptyR6 hosts ctor ip g₂ h₂ ic ⟨rel₂, hg⟩
    exact ⟨ip', hrun, g₂ ++ es₂, rel₂', hg'⟩
  obtain ⟨nextHistory, invFinal⟩ := chain_routes_schedule_reach lowerLaws upperLaws res chainLaws
    answers (fun _ _ h => by cases h) directLinkConfig_stepEx stepIp run start
  have ⟨_, hU, ⟨_, ⟨h₁, h₂, ⟨g₁, rel₁⟩, ⟨g₂, rel₂, hg⟩, _⟩, _⟩, iU, _⟩ := invFinal
  exact ⟨nextHistory, hU, g₁, h₁, g₂, h₂, invFinal, ⟨rel₁, rel₂⟩, hg, iU⟩
end GuardedSchedule

/-- Lifts the full 9-stage native `Stack.configure self ... = ok (true, out)` run across
both evolving models in the nested 4-layer `ChainInv` under `CombinedRoutesGuard`. -/
theorem chain_outer_stack_configure_combined_step
    {state : layer.Chain (Network R MB) U Rq₃ StackDriven.IpReq SendRef}
    {self out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4Len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6Len : Usize} {routing : Routing}
    {H_outer : List (Ev WireFrame Ab'' Rq₃ Ur₃ DevFrame DevFrame Q₃ A₃ SendRef)}
    (hLinkEq : state.lower.lower = self.link) (hIpEq : state.lower.upper = self.ip)
    (hcfg : Stack.configure self addrs4 addrs4Len addrs6 addrs6Len routing = ok (true, out))
    (hGuard : CombinedRoutesGuard self addrs6Len routing) (inv : OuterInv state H_outer) :
    OuterInv { state with lower := { state.lower with lower := out.link, upper := out.ip } } H_outer ∧
      LinkConfigStable self.link out.link ∧ IpConfigStable self.ip out.ip := by
  obtain ⟨-, hLinkStable, hIpStable, -, -⟩ := stack_configure_factor hcfg
  have inv1 := chain_outer_stack_configure_link_step hLinkEq inv hcfg hGuard.1
  have inv2 := chain_outer_stack_configure_ip_step
    (state := { state with lower := { state.lower with lower := out.link } }) hIpEq hcfg hGuard.2 inv1
  exact ⟨inv2, hLinkStable, hIpStable⟩

end ScheduleReach

section NativeOrderDirectReplay

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr Q A IC : Type}
  {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
  {applyIp : StackDriven.IpState R MB → IC → Result (StackDriven.IpState R MB)}
  {api : Api (Joined R MB TM UM B G C O U P Rows Addr) Q A}
  {initial : Joined R MB TM UM B G C O U P Rows Addr}
  {netPend : layer.Pending (fictionet_interface_packets.Frame U32)}
  {upper : TransportPair TM UM B G C O U P Rows Addr}
  {outerPend : layer.Pending (fictionet_interface_datagrams.IpSend U32 Unit)}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "DirReach" =>
  PollReach tcp udp (chainRoutesApiOf applyDirectLinkConfig applyIp api) initial

private theorem direct_link_call_reaches {current : Layers}
    {link' : StackDriven.LinkState} {dc : DirectLinkConfigCall}
    (prior : DirReach current) (write : applyDirectLinkConfig current.lower.lower dc = ok link') :
    DirReach { current with lower := { current.lower with lower := link' } } :=
  Reach.call (now := 0#u64) (q := .inr (.inl dc)) (x := .inr ()) prior trivial
    (chainRoutesApiOf.call_link write)

private theorem direct_ip_call_reaches {current : Layers}
    {ip' : StackDriven.IpState R MB} {ic : IC}
    (prior : DirReach current) (write : applyIp current.lower.upper ic = ok ip') :
    DirReach { current with lower := { current.lower with upper := ip' } } :=
  Reach.call (now := 0#u64) (q := .inr (.inr ic)) (x := .inr ()) prior trivial
    (chainRoutesApiOf.call_ip write)

private theorem configure_loop0_reaches_direct
    {link : StackDriven.LinkState} {t : _} {ip : StackDriven.IpState R MB}
    (run : Stack.configure_loop0 link = ok t)
    (prior : DirReach ⟨⟨link, ip, netPend⟩, upper, outerPend⟩) :
    DirReach ⟨⟨unpackLoop0 t, ip, netPend⟩, upper, outerPend⟩ := by
  revert prior run
  refine Stack.configure_loop0.fixpoint_induct
    (motive := fun f => ∀ link t, f link = ok t →
      DirReach ⟨⟨link, ip, netPend⟩, upper, outerPend⟩ →
      DirReach ⟨⟨unpackLoop0 t, ip, netPend⟩, upper, outerPend⟩)
    (Loop.answers_admissible1 _) ?_ link t
  intro rec ih link t h hReach; dsimp only at h
  by_cases hpos : link.addresses_len > 0#usize
  · simp only [hpos, ↓reduceIte] at h
    obtain ⟨held, _, h⟩ := Library.bind_ok_inv h; obtain ⟨link1, ha4, h⟩ := Library.bind_ok_inv h
    exact ih link1 t h (direct_link_call_reaches (dc := .address4 (.Withdraw held)) hReach ha4)
  · simp only [hpos, ↓reduceIte, ok.injEq] at h; subst h; exact hReach

private theorem configure_loop1_reaches_direct
    (mkAdd4 : Cidr4 → IC) (hAdd4 : ∀ ip cidr, applyIp ip (mkAdd4 cidr) = applyIpRoutesCall ip (.add4 cidr))
    {addrs4 : Array Cidr4 8#usize} {len4 : Usize} {host host' : StackHost R MB}
    {link link' : StackDriven.LinkState} {bcasts bcasts' : Array U32 4#usize}
    {cnt cnt' i : Usize} {ip : StackDriven.IpState R MB}
    (run : Stack.configure_loop1 addrs4 len4 host link bcasts cnt i = ok (host', link', bcasts', cnt'))
    (hHost : ip.host = host) (prior : DirReach ⟨⟨link, ip, netPend⟩, upper, outerPend⟩) :
    DirReach ⟨⟨link', { ip with host := host' }, netPend⟩, upper, outerPend⟩ := by
  have hMain : ∀ (host : StackHost R MB) (link : StackDriven.LinkState) bcasts cnt i
      (r : StackHost R MB × StackDriven.LinkState × Array U32 4#usize × Usize),
      Stack.configure_loop1 addrs4 len4 host link bcasts cnt i = ok r →
      ∀ (ip : StackDriven.IpState R MB), ip.host = host →
      DirReach ⟨⟨link, ip, netPend⟩, upper, outerPend⟩ →
      DirReach ⟨⟨r.2.1, { ip with host := r.1 }, netPend⟩, upper, outerPend⟩ := by
    refine Stack.configure_loop1.fixpoint_induct addrs4 len4
      (motive := fun f => ∀ (host : StackHost R MB) (link : StackDriven.LinkState) bcasts cnt i
        (r : StackHost R MB × StackDriven.LinkState × Array U32 4#usize × Usize),
        f host link bcasts cnt i = ok r → ∀ (ip : StackDriven.IpState R MB), ip.host = host →
        DirReach ⟨⟨link, ip, netPend⟩, upper, outerPend⟩ →
        DirReach ⟨⟨r.2.1, { ip with host := r.1 }, netPend⟩, upper, outerPend⟩)
      (Loop.answers_admissible5 _) ?_
    intro rec ih host link bcasts cnt i r h ip hH hReach; dsimp only at h
    by_cases hlt : i < len4
    · simp only [hlt, ↓reduceIte] at h
      obtain ⟨cidr, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨⟨added, host1⟩, hadd, h⟩ := Library.bind_ok_inv h
      obtain ⟨⟨host2, bcasts1, cnt1, cidr1⟩, hbr, h⟩ := Library.bind_ok_inv h
      have hh2 : host2 = host1 := by
        cases added with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hbr
          exact (Prod.mk.inj (Result.ok_injective hbr)).1.symm
        | true =>
          simp only [↓reduceIte] at hbr; obtain ⟨⟨h0, _, _⟩, hsub, hbr⟩ := Library.bind_ok_inv hbr
          have hh0 : h0 = host1 := by
            split at hsub
            · obtain ⟨_, _, hsub⟩ := Library.bind_ok_inv hsub; obtain ⟨⟨_, _⟩, _, hsub⟩ := Library.bind_ok_inv hsub
              exact (Prod.mk.inj (Result.ok_injective hsub)).1.symm
            · exact (Prod.mk.inj (Result.ok_injective hsub)).1.symm
          exact (Prod.mk.inj (Result.ok_injective hbr)).1.symm.trans hh0
      obtain ⟨link1, ha4, h⟩ := Library.bind_ok_inv h; obtain ⟨i1, _, h⟩ := Library.bind_ok_inv h
      have hIpStep : applyIp ip (mkAdd4 cidr) = ok { ip with host := host1 } := by
        rw [hAdd4]; simp only [applyIpRoutesCall, hH, hadd, Std.bind_ok]; rfl
      exact ih host2 link1 bcasts1 cnt1 i1 r h { ip with host := host1 } hh2.symm
        (direct_link_call_reaches (dc := .address4 (.Install cidr1.address))
          (direct_ip_call_reaches (ic := mkAdd4 cidr) hReach hIpStep) ha4)
    · simp only [hlt, ↓reduceIte, ok.injEq] at h; subst h
      have hEq : { ip with host := host } = ip := by cases ip; simp only [← hH]
      simpa only [hEq] using hReach
  exact hMain host link bcasts cnt i (host', link', bcasts', cnt') run ip hHost prior

private theorem configure_loop2_reaches_direct
    {addrs6 : Array Cidr6 8#usize} {now : U64} {len6 j : Usize}
    {link link' : StackDriven.LinkState} {ip : StackDriven.IpState R MB}
    (run : Stack.configure_loop2 addrs6 now len6 link j = ok link')
    (hClock : len6.val ≤ j.val ∨ now = link.now)
    (prior : DirReach ⟨⟨link, ip, netPend⟩, upper, outerPend⟩) :
    DirReach ⟨⟨link', ip, netPend⟩, upper, outerPend⟩ := by
  revert prior hClock run
  refine Stack.configure_loop2.fixpoint_induct addrs6 now len6
    (motive := fun f => ∀ (link : StackDriven.LinkState) (j : Usize) (link' : StackDriven.LinkState),
      f link j = ok link' → (len6.val ≤ j.val ∨ now = link.now) →
      DirReach ⟨⟨link, ip, netPend⟩, upper, outerPend⟩ →
      DirReach ⟨⟨link', ip, netPend⟩, upper, outerPend⟩)
    (Loop.answers_admissible2 _) ?_ link j link'
  intro rec ih link j link' h hC hReach; dsimp only at h
  by_cases hlt : j < len6
  · simp only [hlt, ↓reduceIte] at h
    have hNow : now = link.now := hC.resolve_left (by intro hle; have : j.val < len6.val := hlt; omega)
    obtain ⟨cidr, _, h⟩ := Library.bind_ok_inv h; obtain ⟨link1, hreq, h⟩ := Library.bind_ok_inv h
    obtain ⟨j1, _, h⟩ := Library.bind_ok_inv h
    have hreqDir : applyDirectLinkConfig link (.request6 (.Install cidr.address false none none)) = ok link1 := by
      simpa only [applyDirectLinkConfig, hNow] using hreq
    exact ih link1 j1 link' h (Or.inr (hNow.trans (request6_keeps hreq).1.2.1.symm))
      (direct_link_call_reaches (dc := .request6 (.Install cidr.address false none none)) hReach hreqDir)
  · simp only [hlt, ↓reduceIte, ok.injEq] at h; subst h; exact hReach

private theorem configure_loop3_reaches_direct
    {addrs6 : Array Cidr6 8#usize} {now : U64} {len6 at_ : Usize}
    {link : StackDriven.LinkState} {t : _} {ip : StackDriven.IpState R MB}
    (run : Stack.configure_loop3 addrs6 now len6 link at_ = ok t)
    (prior : DirReach ⟨⟨link, ip, netPend⟩, upper, outerPend⟩) :
    DirReach ⟨⟨unpackLoop3 t, ip, netPend⟩, upper, outerPend⟩ := by
  revert prior run
  refine Stack.configure_loop3.fixpoint_induct addrs6 now len6
    (motive := fun f => ∀ link at_ t, f link at_ = ok t →
      DirReach ⟨⟨link, ip, netPend⟩, upper, outerPend⟩ →
      DirReach ⟨⟨unpackLoop3 t, ip, netPend⟩, upper, outerPend⟩)
    (Loop.answers_admissible2 _) ?_ link at_ t
  intro rec ih link at_ t h hReach; dsimp only at h
  by_cases hlt : at_ < link.nd.own_len
  · simp only [hlt, ↓reduceIte] at h
    obtain ⟨held, _, h⟩ := Library.bind_ok_inv h; obtain ⟨b, _, h⟩ := Library.bind_ok_inv h
    cases b with
    | true =>
      simp only [↓reduceIte] at h; obtain ⟨at1, _, h⟩ := Library.bind_ok_inv h; exact ih link at1 t h hReach
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨link1, hreq, h⟩ := Library.bind_ok_inv h
      rw [request6_withdraw_ignores_now link now link.now held.address] at hreq
      exact ih link1 at_ t h (direct_link_call_reaches (dc := .request6 (.Withdraw held.address)) hReach hreq)
  · simp only [hlt, ↓reduceIte, ok.injEq] at h; subst h; exact hReach

private theorem stack_configure_reaches_stages1_to_8_of
    (mkClear : IC) (hClear : ∀ ip, applyIp ip mkClear = applyIpRoutesCall ip .clearAddrs4)
    (mkAdd4 : Cidr4 → IC) (hAdd4 : ∀ ip c, applyIp ip (mkAdd4 c) = applyIpRoutesCall ip (.add4 c))
    (mkGw4 : U32 → IC) (hGw4 : ∀ ip g, applyIp ip (mkGw4 g) = applyIpRoutesCall ip (.setRouter4 g))
    {joined : Layers} {s : iface.InterfaceOf R MB} {next : Stack R MB} {ss : Socks} {control : Control}
    (mkInst : IC) (hInstEq : ∀ ip, applyIp ip mkInst = applyIpRoutesCall ip (.installRoutes s.cx.addressing.routing))
    (mkConf : IC) (hConf : ∀ ip, applyIp ip mkConf = applyIpRoutesCall ip .configured)
    (prior : DirReach joined) (related : Related s ss control joined)
    (hcfg : Stack.configure s.stack s.cx.addressing.v4 s.cx.addressing.n4
      s.cx.addressing.v6 s.cx.addressing.n6 s.cx.addressing.routing = ok (true, next))
    (hClock : CombinedLinkClockGuard s.stack s.cx.addressing.n6) :
    ∃ (ip1 : StackDriven.IpState R MB) (s6Slice : Slice Cidr6),
      DirReach ⟨⟨next.link, ip1, control.networkPending⟩, joined.upper, control.transportPending⟩ ∧
      Ip.configure6 (StackEffect.Tx.ipMem R MB) ip1 s.stack.last_now s6Slice
        s.cx.addressing.routing.gateway6 = ok next.ip ∧
      next.link.medium = s.stack.link.medium ∧ next.turn = s.stack.turn := by
  obtain ⟨⟨steps⟩, hLinkStable, -, hTurnEq, -⟩ := stack_configure_factor hcfg
  rcases steps with ⟨len4, len6, _, s6Slice, link0, host1, link1, bcasts1, cnt1, bcastSlice,
    link2, link3, link4, host2, ip1, ip2, _, _, hLen6, _, _, _, ⟨t0, hLoop0, hLink0Eq⟩, hLoop1, _,
    hBcast, hLoop2, ⟨t3, hLoop3, hLink4Eq⟩, hRoutes, hConfigured, hConfigure6, _, _, hLinkEq, hIpEq⟩
  have hJoinedEq : joined = joinedView s ss control := related; subst hJoinedEq
  have r0 := hLink0Eq ▸ configure_loop0_reaches_direct hLoop0 prior
  have rClear := direct_ip_call_reaches (ic := mkClear) r0 (by rw [hClear]; rfl)
  have r1 := configure_loop1_reaches_direct mkAdd4 hAdd4 hLoop1 rfl rClear
  have rBcast := direct_link_call_reaches (dc := .setIpv4Broadcasts bcastSlice) r1 hBcast
  have hLoop1' : Stack.configure_loop1 s.cx.addressing.v4 len4
      { s.stack.ip.host with v4_len := 0#usize } (unpackLoop0 t0) (Array.repeat 4#usize 0#u32)
      0#usize 0#usize = ok (host1, link1, bcasts1, cnt1) := by rw [← hLink0Eq]; exact hLoop1
  have hClock2 := combined_configure_establishes_loop2_clock hLen6 hLoop0 hLoop1' hBcast hClock
  have r2 := configure_loop2_reaches_direct hLoop2 hClock2 rBcast
  have r3 := hLink4Eq ▸ configure_loop3_reaches_direct hLoop3 r2
  let host1Gw : StackHost R MB :=
    { host1 with config := { host1.config with gateway4 := s.cx.addressing.routing.gateway4 } }
  have rGw4 : DirReach ⟨⟨link4, { s.stack.ip with host := host1Gw }, control.networkPending⟩,
      (joinedView s ss control).upper, control.transportPending⟩ :=
    direct_ip_call_reaches (ic := mkGw4 s.cx.addressing.routing.gateway4) r3 (by rw [hGw4]; rfl)
  have rRoutes : DirReach ⟨⟨link4, { s.stack.ip with host := host2 }, control.networkPending⟩,
      (joinedView s ss control).upper, control.transportPending⟩ :=
    direct_ip_call_reaches (ic := mkInst) rGw4
      (by rw [hInstEq]; simp only [applyIpRoutesCall, host1Gw, hRoutes, Std.bind_ok])
  have rConf := direct_ip_call_reaches (ic := mkConf) rRoutes (by rw [hConf]; exact hConfigured)
  exact ⟨ip1, s6Slice, by rw [hLinkEq]; exact rConf, by rw [hIpEq]; exact hConfigure6, hLinkStable.1, hTurnEq⟩

/-- Replays stages 1–8 of `Stack.configure` in native order into `DirectLinkConfigCall` +
`DirectIpV4ConfigCall` under ONLY `CombinedLinkClockGuard`, with explicit stage-9 residual. -/
theorem stack_configure_direct_reaches_stages1_to_8
    {joined : Layers} {s : iface.InterfaceOf R MB} {next : Stack R MB} {ss : Socks} {control : Control}
    (prior : PollReach tcp udp
      (chainRoutesApiOf applyDirectLinkConfig (applyDirectIpV4Config (R := R) (MB := MB)) api)
      initial joined)
    (related : Related s ss control joined)
    (hcfg : Stack.configure s.stack s.cx.addressing.v4 s.cx.addressing.n4
      s.cx.addressing.v6 s.cx.addressing.n6 s.cx.addressing.routing = ok (true, next))
    (hClock : CombinedLinkClockGuard s.stack s.cx.addressing.n6) :
    ∃ (ip1 : StackDriven.IpState R MB) (s6Slice : Slice Cidr6),
      PollReach tcp udp
        (chainRoutesApiOf applyDirectLinkConfig (applyDirectIpV4Config (R := R) (MB := MB)) api)
        initial ⟨⟨next.link, ip1, control.networkPending⟩, joined.upper, control.transportPending⟩ ∧
      Ip.configure6 (StackEffect.Tx.ipMem R MB) ip1 s.stack.last_now s6Slice
        s.cx.addressing.routing.gateway6 = ok next.ip ∧
      next.link.medium = s.stack.link.medium ∧ next.turn = s.stack.turn :=
  stack_configure_reaches_stages1_to_8_of DirectIpV4ConfigCall.clearAddrs4 (fun _ => rfl)
    DirectIpV4ConfigCall.add4 (fun _ _ => rfl) DirectIpV4ConfigCall.setRouter4 (fun _ _ => rfl)
    (DirectIpV4ConfigCall.installRoutes s.cx.addressing.routing) (fun _ => rfl)
    DirectIpV4ConfigCall.configured (fun _ => rfl) prior related hcfg hClock

/-- Replays all 9 native stages (including `.configure6`) of `Stack.configure` in exact
native order into `chainRoutesApiOf applyDirectLinkConfig (applyCombinedIpCall allowNonemptyR6) api`. -/
theorem stack_configure_combined_reaches_all_9_stages
    {allowNonemptyR6 : Bool} {joined : Layers}
    {s : iface.InterfaceOf R MB} {next : Stack R MB} {ss : Socks} {control : Control}
    (prior : PollReach tcp udp
      (chainRoutesApiOf applyDirectLinkConfig (applyCombinedIpCall (R := R) (MB := MB) allowNonemptyR6) api)
      initial joined)
    (related : Related s ss control joined)
    (hcfg : Stack.configure s.stack s.cx.addressing.v4 s.cx.addressing.n4
      s.cx.addressing.v6 s.cx.addressing.n6 s.cx.addressing.routing = ok (true, next))
    (hClock : CombinedLinkClockGuard s.stack s.cx.addressing.n6)
    (hr6 : allowNonemptyR6 = false → s.cx.addressing.routing.routes6_len = 0#usize) :
    PollReach tcp udp
      (chainRoutesApiOf applyDirectLinkConfig (applyCombinedIpCall (R := R) (MB := MB) allowNonemptyR6) api)
      initial (joinedView { s with changed := false, stack := next } ss control) ∧
      next.link.medium = s.stack.link.medium := by
  obtain ⟨ip1, s6Slice, r8, hConf6, hMed, hTurn⟩ :=
    stack_configure_reaches_stages1_to_8_of
      (CombinedIpCall.clearAddrs4 (allowNonemptyR6 := allowNonemptyR6)) (fun _ => rfl)
      (CombinedIpCall.add4 (allowNonemptyR6 := allowNonemptyR6)) (fun _ _ => rfl)
      (CombinedIpCall.setRouter4 (allowNonemptyR6 := allowNonemptyR6)) (fun _ _ => rfl)
      (CombinedIpCall.installRoutes s.cx.addressing.routing hr6) (fun _ => rfl)
      (CombinedIpCall.configured (allowNonemptyR6 := allowNonemptyR6)) (fun _ => rfl)
      prior related hcfg hClock
  have r9 := direct_ip_call_reaches
    (ic := CombinedIpCall.configure6 (allowNonemptyR6 := allowNonemptyR6)
      s.stack.last_now s6Slice s.cx.addressing.routing.gateway6) r8 hConf6
  have hViewEq :
      (⟨⟨next.link, next.ip, control.networkPending⟩, joined.upper, control.transportPending⟩ : Layers) =
      joinedView { s with changed := false, stack := next } ss control := by
    rw [related]; simp only [joinedView, hTurn]
  exact ⟨hViewEq ▸ r9, hMed⟩

end NativeOrderDirectReplay

section AddressedConfigJoint

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
  {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
  {c₀ : _root_.Link.Calls.Config} {hosts : Whole.Hosts} {ctor : Whole.State → Prop}
  {initial joined : Joined R MB TM UM B G C O U P Rows Addr} {deviceMtu : U32}
  {s : iface.InterfaceOf R MB} {next : Stack R MB}
  {ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {control : Control}
  {g₁ : List LinkConfigEv} {h₁ : LinkCrossed} {g₂ : List IpConfigEv} {h₂ : List IpControlEv}

local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "AddrApi" => openPollAddressedConfigApi tcp udp deviceMtu

/-- Joint addressed-config `Stack.configure ... = ok (true, next)` theorem under
`RelatedByRows`, carrying `PollReach`, `RelatedByRows`, unchanged `final.upper` and
medium, both evolving models, effective routes, and both real pending report queues. -/
theorem routes_applied_combined_in_addressed_config_by_rows
    (prior : PollReach tcp udp AddrApi initial joined)
    (related : RelatedByRows TcpRows s ss control joined)
    (hcfg : Stack.configure s.stack s.cx.addressing.v4 s.cx.addressing.n4
      s.cx.addressing.v6 s.cx.addressing.n6 s.cx.addressing.routing = ok (true, next))
    (hGuard : CombinedRoutesGuard s.stack s.cx.addressing.n6 s.cx.addressing.routing)
    (rel : CombinedRoutesRel c₀ hosts ctor joined.lower.lower joined.lower.upper g₁ h₁ g₂ h₂) :
    ∃ final es₁ es₂,
      PollReach tcp udp AddrApi initial final ∧
      RelatedByRows TcpRows { s with stack := next, changed := false } ss control final ∧
      final.upper = joined.upper ∧ next.link.medium = s.stack.link.medium ∧
      next.turn = s.stack.turn ∧ next.last_now = s.stack.last_now ∧
      CombinedRoutesRel c₀ hosts ctor final.lower.lower final.lower.upper (g₁ ++ es₁) h₁ (g₂ ++ es₂) h₂ ∧
      LinkConfigStable s.stack.link next.link ∧ IpConfigStable s.stack.ip next.ip ∧
      CombinedEffectiveRoutes s.stack.ip final.lower.upper s.cx.addressing.routing ∧
      final.lower.upper.failed_v6 = s.stack.ip.failed_v6 ∧
      (∃ cs', LinkConfigRelBody c₀ final.lower.lower (g₁ ++ es₁) h₁ cs' ∧
        cs'.state.nd.owedUp = (linkPendingReports final.lower.lower).map readOwedUp) ∧
      (∃ liveOwed', Owes (StackEffect.Tx.ipMem R MB) final.lower.upper.host.icmp liveOwed') := by
  obtain ⟨final, hReach, hRelRows, hUpper, hMed⟩ :=
    routes_applied_reaches_in_addressed_config_by_rows prior related hcfg
  have hLink0 : joined.lower.lower = s.stack.link := by rw [related.2]; rfl
  have hIp0 : joined.lower.upper = s.stack.ip := by rw [related.2]; rfl
  have hLinkF : final.lower.lower = next.link := by rw [hRelRows.2]; rfl
  have hIpF : final.lower.upper = next.ip := by rw [hRelRows.2]; rfl
  rw [hLink0, hIp0] at rel
  obtain ⟨es₁, es₂, hComb, hLSt, hISt, hTurn, hLastNow, hGw4, hR4, hR6, hV6, hGw6, hLinkRep, hIpRep⟩ :=
    stack_configure_preserves_combinedRoutesRel hcfg hGuard rel
  rw [← hLinkF, ← hIpF] at hComb; rw [← hLinkF] at hLinkRep; rw [← hIpF] at hGw4 hR4 hR6 hV6 hGw6 hIpRep
  exact ⟨final, es₁, es₂, hReach, hRelRows, hUpper, hMed, hTurn, hLastNow, hComb, hLSt, hISt,
    ⟨hGw4, hR4, hR6, hV6, hGw6⟩, hIpF.symm ▸ hISt.2.2.2.1, hLinkRep, hIpRep⟩

/-- Explicit `applied = false` addressed-config rejection receipt under `RelatedByRows`
with zero extra guard. -/
theorem routes_applied_false_combined_in_addressed_config_by_rows
    (prior : PollReach tcp udp AddrApi initial joined)
    (related : RelatedByRows TcpRows s ss control joined)
    (hcfg : Stack.configure s.stack s.cx.addressing.v4 s.cx.addressing.n4
      s.cx.addressing.v6 s.cx.addressing.n6 s.cx.addressing.routing = ok (false, next))
    (rel : CombinedRoutesRel c₀ hosts ctor joined.lower.lower joined.lower.upper g₁ h₁ g₂ h₂) :
    next = s.stack ∧ next.link.medium = s.stack.link.medium ∧
      PollReach tcp udp AddrApi initial joined ∧
      RelatedByRows TcpRows { s with stack := next, changed := false } ss control joined ∧
      CombinedRoutesRel c₀ hosts ctor joined.lower.lower joined.lower.upper g₁ h₁ g₂ h₂ ∧
      (∃ cs, LinkConfigRelBody c₀ joined.lower.lower g₁ h₁ cs ∧
        cs.state.nd.owedUp = (linkPendingReports joined.lower.lower).map readOwedUp) ∧
      (∃ liveOwed, Owes (StackEffect.Tx.ipMem R MB) joined.lower.upper.host.icmp liveOwed) := by
  obtain ⟨hSame, hReach, hRelRows, hComb⟩ := stack_configure_combined_false_witness prior related hcfg rel
  obtain ⟨hLinkRep, hIpRep⟩ := hComb.pending_reports_agree
  exact ⟨hSame, by rw [hSame], hReach, hRelRows, hComb, hLinkRep, hIpRep⟩

/-- Extends `routes_applied_combined_in_addressed_config_by_rows` with all real post-config
report paths (`linkTakes.pull`/`.refused`, `LinkPullDrain`, `take_failed_v6`, quiet
`ipTakes.pull` preserving `host.icmp` `Owes`) and live v4/v6 next-hop lookups. -/
theorem routes_applied_combined_with_report_replay_in_addressed_config
    (prior : PollReach tcp udp AddrApi initial joined)
    (related : RelatedByRows TcpRows s ss control joined)
    (hcfg : Stack.configure s.stack s.cx.addressing.v4 s.cx.addressing.n4
      s.cx.addressing.v6 s.cx.addressing.n6 s.cx.addressing.routing = ok (true, next))
    (hGuard : CombinedRoutesGuard s.stack s.cx.addressing.n6 s.cx.addressing.routing)
    (rel : CombinedRoutesRel c₀ hosts ctor joined.lower.lower joined.lower.upper g₁ h₁ g₂ h₂)
    (now : U64) :
    ∃ final es₁ es₂,
      PollReach tcp udp AddrApi initial final ∧
      RelatedByRows TcpRows { s with stack := next, changed := false } ss control final ∧
      final.upper = joined.upper ∧ next.link.medium = s.stack.link.medium ∧
      CombinedRoutesRel c₀ hosts ctor final.lower.lower final.lower.upper (g₁ ++ es₁) h₁ (g₂ ++ es₂) h₂ ∧
      (∃ p link' esP, StackDriven.Prepare.linkTakes.pull final.lower.lower now = ok (p, link') ∧
        (p = .Nothing ∨ ∃ x, p = .Up x) ∧
        CombinedRoutesRel c₀ hosts ctor link' final.lower.upper (g₁ ++ es₁ ++ esP)
          (h₁ ++ Machines.Calls.pulled p) (g₂ ++ es₂) h₂ ∧
        (∀ x, p = .Up x →
          pullsLeft now link' < pullsLeft now final.lower.lower ∧
          ∀ why, ∃ link'' esR, StackDriven.Prepare.linkTakes.refused link' now why = ok link'' ∧
            CombinedRoutesRel c₀ hosts ctor link'' final.lower.upper (g₁ ++ es₁ ++ esP ++ esR)
              (h₁ ++ [.up (.record x), .above (.refusal why)]) (g₂ ++ es₂) h₂)) ∧
      CombinedPostReports c₀ hosts ctor final.lower.lower final.lower.upper
        (g₁ ++ es₁) h₁ (g₂ ++ es₂) h₂ now ∧
      CombinedLiveLookups final.lower.upper now := by
  obtain ⟨final, es₁, es₂, hReach, hRelRows, hUpper, hMed, -, -, hComb, -, -, -, -, -, -⟩ :=
    routes_applied_combined_in_addressed_config_by_rows prior related hcfg hGuard rel
  obtain ⟨hLinkPull, hTakeV6, hIpPull⟩ := combinedRoutesRel_report_paths hComb now
  exact ⟨final, es₁, es₂, hReach, hRelRows, hUpper, hMed, hComb, hLinkPull,
    ⟨linkConfigRel_drain_pending_reports now hComb.linkRel, hTakeV6, hIpPull⟩,
    fun src dst tos => hComb.ipRel.next_hop4_lookup src dst tos now,
    fun dst6 => hComb.ipRel.next_hop6_lookup dst6 now⟩

/-- Preserves `PrefixLive` in `openPollAddressedConfigApi` jointly with `CombinedRoutesRel`,
unchanged medium, and unchanged transport projections on the same `Stack.configure` run. -/
theorem prefixLive_routes_applied_combined_in_addressed_config
    (prior : PollReach tcp udp AddrApi initial joined)
    (live : PrefixLive tcp udp (PollReach tcp udp AddrApi initial) s ss control joined)
    (hcfg : Stack.configure s.stack s.cx.addressing.v4 s.cx.addressing.n4
      s.cx.addressing.v6 s.cx.addressing.n6 s.cx.addressing.routing = ok (true, next))
    (hGuard : CombinedRoutesGuard s.stack s.cx.addressing.n6 s.cx.addressing.routing)
    (rel : CombinedRoutesRel c₀ hosts ctor joined.lower.lower joined.lower.upper g₁ h₁ g₂ h₂) :
    let j' := joinedView { s with changed := false, stack := next } ss control
    ∃ es₁ es₂,
      PollReach tcp udp AddrApi initial j' ∧
      PrefixLive tcp udp (PollReach tcp udp AddrApi initial)
        { s with changed := false, stack := next } ss control j' ∧
      j'.upper = joined.upper ∧ next.link.medium = s.stack.link.medium ∧
      CombinedRoutesRel c₀ hosts ctor j'.lower.lower j'.lower.upper (g₁ ++ es₁) h₁ (g₂ ++ es₂) h₂ ∧
      LinkConfigStable s.stack.link next.link ∧ IpConfigStable s.stack.ip next.ip := by
  intro j'
  obtain ⟨hReach', hMed⟩ :=
    (prefixOperations_of_addressed_config (initial := initial) (deviceMtu := deviceMtu)
      (live := PrefixLive tcp udp (PollReach tcp udp AddrApi initial))).routesApplied
      s next ss control joined prior live.related live hcfg
  have hLink0 : joined.lower.lower = s.stack.link := by rw [live.related]; rfl
  have hIp0 : joined.lower.upper = s.stack.ip := by rw [live.related]; rfl
  rw [hLink0, hIp0] at rel
  obtain ⟨es₁, es₂, hComb, hLSt, hISt, hTurn, hLastNow, -, -, -, -, -, -, -⟩ :=
    stack_configure_preserves_combinedRoutesRel hcfg hGuard rel
  have hUpper : j'.upper = joined.upper := by rw [live.related]; simp only [j', joinedView, hTurn]
  refine ⟨es₁, es₂, hReach', ⟨rfl, hReach', ?_, live.udpCount, live.udpNoNamed⟩,
    hUpper, hMed, hComb, hLSt, hISt⟩
  intro tick later; exact live.cache tick (by rwa [hLastNow] at later)

/-- Joint end-to-end witness tying together `openPollAddressedConfigApi` `PollReach`,
`RelatedByRows`, nested 4-layer `ChainInv` at unchanged `H_outer`, both evolving route
models, effective routes, real post-config report replay, and live v4/v6 lookups. -/
theorem combined_routes_config_end_to_end_witness
    {Ab'' Ur₃ Q₃ A₃ KNet KU : Type}
    {netTakes : layer.Takes (Network R MB) WireFrame StackDriven.IpUp DevFrame IpRef StackDriven.IpReq DevFrame SendRef KNet}
    {transTakes : layer.Takes (TransportPair TM UM B G C O U P Rows Addr) StackDriven.IpUp Ab'' IpRef Ur₃
      (layer.Either layer.NoUnit layer.NoUnit) StackDriven.IpReq SendRef KU}
    {upperInv : TransportPair TM UM B G C O U P Rows Addr →
      List (Ev StackDriven.IpUp Ab'' (layer.Either layer.NoUnit layer.NoUnit) Ur₃ StackDriven.IpReq IpRef Q₃ A₃ SendRef) → Prop}
    {ci : IpControlCall → Bool} {ai : RfcFormIpReading.IpAnswer → Bool}
    {H_outer : List (Ev WireFrame Ab'' (layer.Either layer.NoUnit layer.NoUnit) Ur₃ DevFrame DevFrame Q₃ A₃ SendRef)}
    (prior : PollReach tcp udp AddrApi initial joined) (related : RelatedByRows TcpRows s ss control joined)
    (rel : CombinedRoutesRel c₀ hosts ctor joined.lower.lower joined.lower.upper g₁ h₁ g₂ h₂)
    (inv : ChainInv netTakes transTakes (Unlessoned ci ai (ChainInv StackDriven.Prepare.linkTakes
      (StackDriven.Prepare.ipTakes R MB) (LinkRelEx c₀) (IpRelEx (R := R) (MB := MB) hosts ctor))) upperInv joined H_outer)
    (hcfg : Stack.configure s.stack s.cx.addressing.v4 s.cx.addressing.n4
      s.cx.addressing.v6 s.cx.addressing.n6 s.cx.addressing.routing = ok (true, next))
    (hGuard : CombinedRoutesGuard s.stack s.cx.addressing.n6 s.cx.addressing.routing) (now : U64) :
    ∃ final es₁ es₂,
      PollReach tcp udp AddrApi initial final ∧
      RelatedByRows TcpRows { s with stack := next, changed := false } ss control final ∧
      final.upper = joined.upper ∧ next.link.medium = s.stack.link.medium ∧ next.turn = s.stack.turn ∧
      ChainInv netTakes transTakes (Unlessoned ci ai (ChainInv StackDriven.Prepare.linkTakes
        (StackDriven.Prepare.ipTakes R MB) (LinkRelEx c₀) (IpRelEx (R := R) (MB := MB) hosts ctor))) upperInv final H_outer ∧
      CombinedRoutesRel c₀ hosts ctor final.lower.lower final.lower.upper (g₁ ++ es₁) h₁ (g₂ ++ es₂) h₂ ∧
      CombinedEffectiveRoutes s.stack.ip final.lower.upper s.cx.addressing.routing ∧
      CombinedPostReports c₀ hosts ctor final.lower.lower final.lower.upper (g₁ ++ es₁) h₁ (g₂ ++ es₂) h₂ now ∧
      CombinedLiveLookups final.lower.upper now := by
  obtain ⟨final, es₁, es₂, hReach, hRelRows, hUpper, hMed, hTurn, -, hComb, -, -, hEff, -, -, -⟩ :=
    routes_applied_combined_in_addressed_config_by_rows prior related hcfg hGuard rel
  have hLink0 : joined.lower.lower = s.stack.link := by rw [related.2]; rfl
  have hIp0 : joined.lower.upper = s.stack.ip := by rw [related.2]; rfl
  have hFinalEq : { joined with lower := { joined.lower with lower := next.link, upper := next.ip } } = final := by
    rw [hRelRows.2, hUpper, related.2]; simp only [joinedView, withTcpRows, hTurn]
  have hInvFinal := hFinalEq ▸ (chain_outer_stack_configure_combined_step hLink0 hIp0 hcfg hGuard inv).1
  obtain ⟨-, hTakeV6, hIpPull⟩ := combinedRoutesRel_report_paths hComb now
  exact ⟨final, es₁, es₂, hReach, hRelRows, hUpper, hMed, hTurn, hInvFinal, hComb, hEff,
    ⟨linkConfigRel_drain_pending_reports now hComb.linkRel, hTakeV6, hIpPull⟩,
    fun src dst tos => hComb.ipRel.next_hop4_lookup src dst tos now,
    fun dst6 => hComb.ipRel.next_hop6_lookup dst6 now⟩

end AddressedConfigJoint

#print axioms lift_direct_routes_api
#print axioms lift_direct_to_addressed_config_api
#print axioms chain_routes_schedule_reach_direct
#print axioms chain_routes_schedule_reach_combined
#print axioms stack_configure_direct_reaches_stages1_to_8
#print axioms stack_configure_combined_reaches_all_9_stages
#print axioms chain_outer_stack_configure_combined_step
#print axioms routes_applied_combined_in_addressed_config_by_rows
#print axioms routes_applied_false_combined_in_addressed_config_by_rows
#print axioms routes_applied_combined_with_report_replay_in_addressed_config
#print axioms prefixLive_routes_applied_combined_in_addressed_config
#print axioms combined_routes_config_end_to_end_witness

end StackGlue.Poll
