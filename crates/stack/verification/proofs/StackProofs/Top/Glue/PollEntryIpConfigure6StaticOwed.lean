import StackProofs.Top.Glue.PollEntryIpRevalidate6Static
import StackProofs.Top.Glue.PollEntryIpConfigReplay
import StackProofs.Top.Glue.PollEntryLinkConfigReplay

/-! The schedule of native calls that takes every IP configuration call, and a concrete
IPv6 recheck with an address held and two static routes: the first of equal routes wins,
an expired one gives way to the next, and the message keeps its octets. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_link fictionet_layer_ip
open LinkLayerState LinkLayerTop LinkLayerNdCore LinkLayerNdBridge LinkDriven
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls

set_option autoImplicit false

open LinkLayerForm

namespace StackGlue.Poll

local notation "WireFrame" => fictionet_interface_frames.Wire (Slice U8)
local notation "DevFrame" => fictionet_interface_frames.Device
local notation "SendRef" => fictionet_interface_datagrams.SendRefusal
local notation "IpRef" => layer.PairRefusal StackDriven.IpUp StackDriven.Unreachable

section CombinedFeed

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

local notation "NetInvAll" => Unlessoned ci ai
  (ChainInv StackDriven.Prepare.linkTakes (StackDriven.Prepare.ipTakes R MB)
    (fun l h => ∃ g, LinkConfigRel c₀ l g h) (fun ip h => ∃ g, IpConfigRel hosts ctor ip g h))
local notation "OuterInvAll" => ChainInv netTakes transTakes NetInvAll upperInv

/-- Feeds directly into `PollEntryRoutesSpec.chain_routes_schedule_reach` with
`applyDirectLinkConfig` and raw `applyIpRoutesCall` (all 6 IP calls, including `.configure6`)
over pure `LinkConfigRel c₀` and pure `IpConfigRel hosts ctor` — zero `IpCombinedGuard`! -/
theorem chain_routes_schedule_reach_all_ip_calls
    (lowerLaws : Lawful netTakes lowerApi lowerBound back backMid NetInvAll sizedMid sizedDown (fun _ => True) lowerInside)
    (upperLaws : Lawful transTakes upperApi upperBound backMid backUp upperInv sizedUp sizedMid (fun _ => True) upperInside upperArrival)
    (res : JoinResolution netTakes transTakes NetInvAll upperInv (fun _ => True))
    (chainLaws : Lawful chain baseApi chainBound back backUp OuterInvAll sizedUp sizedDown (fun _ => True) chainInside)
    (answers : Answers chain backUp OuterInvAll)
    {initial final : layer.Chain (Network R MB) U Rq₃ StackDriven.IpReq SendRef}
    (run : Reach chain (chainRoutesApiOf applyDirectLinkConfig (applyIpRoutesCall (R := R) (MB := MB))
        (chainScheduleApi netTakes transTakes.LayerInst baseApi)) backUp initial sizedUp final)
    {history : List (Ev WireFrame Ab'' Rq₃ Ur₃ DevFrame DevFrame Q₃ A₃ SendRef)}
    (start : OuterInvAll initial history) :
    ∃ nextHistory hU g₁ h₁ g₂ h₂, OuterInvAll final nextHistory ∧
      LinkConfigRel c₀ final.lower.lower g₁ h₁ ∧ IpConfigRel hosts ctor final.lower.upper g₂ h₂ ∧
      upperInv final.upper hU := by
  have stepLink : ∀ link h₁ dc, (∃ g, LinkConfigRel c₀ link g h₁) →
      ∃ link', applyDirectLinkConfig link dc = ok link' ∧ ∃ g', LinkConfigRel c₀ link' g' h₁ := by
    rintro link h₁ dc ⟨g₁, rel₁⟩
    obtain ⟨link', es₁, hrun, rel₁'⟩ := directLinkConfig_linkRoutesStep c₀ link g₁ h₁ dc rel₁
    exact ⟨link', hrun, g₁ ++ es₁, rel₁'⟩
  have stepIp : ∀ (ip : StackDriven.IpState R MB) h₂ ic, (∃ g, IpConfigRel hosts ctor ip g h₂) →
      ∃ ip', applyIpRoutesCall ip ic = ok ip' ∧
        ∃ g', IpConfigRel hosts ctor ip' g' (appendOptCall h₂ ((fun _ => none) ic)) := by
    rintro ip h₂ ic ⟨g₂, rel₂⟩
    obtain ⟨ip', es₂, hrun, rel₂'⟩ := applyIpRoutesCall_ipRoutesStep hosts ctor ip g₂ h₂ ic rel₂
    exact ⟨ip', hrun, g₂ ++ es₂, rel₂'⟩
  obtain ⟨nextHistory, invFinal⟩ := chain_routes_schedule_reach lowerLaws upperLaws res chainLaws
    answers (fun _ _ h => by cases h) stepLink stepIp run start
  have ⟨_, hU, ⟨_, ⟨h₁, h₂, ⟨g₁, rel₁⟩, ⟨g₂, rel₂⟩, _⟩, _⟩, iU, _⟩ := invFinal
  exact ⟨nextHistory, hU, g₁, h₁, g₂, h₂, invFinal, rel₁, rel₂, iU⟩

end CombinedFeed

section ConcreteWitnesses

variable {R MB : Usize}

/-- Concrete IPv4 owed frame (`nextHop.length = 4`), preserved verbatim by the IPv6 recheck. -/
def v4OwedFrame : StackBoundary.Frame :=
  ⟨natBytes 4 0x0a000001, [0x45, 0, 0, 28, 0, 0, 0, 0, 64, 1, 0, 0, 10, 0, 0, 2, 10, 0, 0, 1, 1, 2, 3, 4], 0⟩

def v6UnicastSrc : U128 := 0x20010db8000000000000000000000001#u128
def v6UnicastDst : U128 := 0x20010db8000100000000000000000009#u128

/-- Concrete unicast IPv6 owed frame (`2001:db8::1 -> 2001:db8:1::9`) with quote bytes `[0xca, 0xfe, 0xba, 0xbe]`. -/
def v6UnicastFrame : StackBoundary.Frame :=
  ⟨natBytes 16 0xfe800000000000000000000000000001,
    [0x60, 0, 0, 0, 0, 4, 58, 64] ++ natBytes 16 v6UnicastSrc.val ++
      natBytes 16 v6UnicastDst.val ++ [0xca, 0xfe, 0xba, 0xbe], 0⟩

def v6StaticRouteA : routes.Route6 :=
  ⟨0x20010db8000100000000000000000000#u128, 48#u8, 0xfe8000000000000000000000000000aa#u128, 100#u64⟩

def v6StaticRouteB : routes.Route6 :=
  ⟨0x20010db8000100000000000000000000#u128, 48#u8, 0xfe8000000000000000000000000000bb#u128, 200#u64⟩

/-- Concrete native `Host.revalidate_owed6` witness with one IPv6 address, configured and held (`v6_len = 1`),
and two overlapping `/48` static IPv6 routes (`routes6_len = 2`, `v6StaticRouteA` expiring at
100 before `v6StaticRouteB` expiring at 200): demonstrates (1) first-in-table tie-breaking at
`effectiveNow = 50` rewriting `v6UnicastFrame` to `v6StaticRouteA.gateway` with exact quote
bytes preserved, (2) expiration fallback to `v6StaticRouteB.gateway` at `effectiveNow = 150`,
(3) drop when both expire at `effectiveNow = 250` with `gateway6 = 0`, and (4) strict
divergence from `IpLayerDropTo.revalidate_frame6` (which ignores static routes and drops the
unicast frame). -/
theorem revalidate_owed6_assigned_v6_static_route_divergence_witness
    {host : StackHost R MB} (hLaws : MemLaws (StackEffect.Tx.ipMem R MB))
    (hGw0 : host.config.gateway6 = 0#u128)
    (hNow : host.now.val ≤ 50)
    (hV6 : host.v6.val.take host.v6_len.val = [⟨v6UnicastSrc, 64#u8⟩])
    (hV6Len : host.v6_len.val ≤ 4)
    (hSix : configuredCidrs host.six = [⟨v6UnicastSrc, 64#u8⟩])
    (hR6 : host.routes6.val.take host.routes6_len.val = [v6StaticRouteA, v6StaticRouteB])
    (howed : Owes (StackEffect.Tx.ipMem R MB) host.icmp [v4OwedFrame, v6UnicastFrame])
    (anyOff : host.config.any_ip = false)
    (hHalf : host.icmp.count.val + host.icmp.count.val ≤ Usize.max) :
    let addrs : Addresses6 := ⟨[⟨v6UnicastSrc, 64#u8⟩], [⟨v6UnicastSrc, 64#u8⟩]⟩
    let rs : List routes.Route6 := [v6StaticRouteA, v6StaticRouteB]
    let rewrittenA : StackBoundary.Frame := { v6UnicastFrame with nextHop := natBytes 16 v6StaticRouteA.gateway.val }
    let rewrittenB : StackBoundary.Frame := { v6UnicastFrame with nextHop := natBytes 16 v6StaticRouteB.gateway.val }
    revalidate_frame6_static 0#u128 addrs rs 50#u64 v6UnicastFrame = some rewrittenA ∧
    revalidate_frame6_static 0#u128 addrs rs 150#u64 v6UnicastFrame = some rewrittenB ∧
    revalidate_frame6_static 0#u128 addrs rs 250#u64 v6UnicastFrame = none ∧
    IpLayerDropTo.revalidate_frame6 0#u128 addrs v6UnicastFrame = none ∧
    rewrittenA.bytes = v6UnicastFrame.bytes ∧
    ∃ updated,
      Host.revalidate_owed (StackEffect.Tx.ipMem R MB) host 50#u64 .V6 = ok updated ∧
      updated = { host with icmp := updated.icmp } ∧
      Owes (StackEffect.Tx.ipMem R MB) updated.icmp [v4OwedFrame, rewrittenA] := by
  intro addrs rs rewrittenA rewrittenB
  have hlen4 : v6UnicastFrame.nextHop.length ≠ 4 := by decide
  have hv6 : 40 ≤ v6UnicastFrame.bytes.length ∧ v6Version v6UnicastFrame.bytes = 6 := by decide
  have hsrc : (⟨BitVec.ofNat 128 (v6Src v6UnicastFrame.bytes)⟩ : U128) = v6UnicastSrc := by decide
  have hdst : (⟨BitVec.ofNat 128 (v6Dst v6UnicastFrame.bytes)⟩ : U128) = v6UnicastDst := by decide
  have hheld : addrs.held.any (fun a => decide (a.address = v6UnicastSrc)) = true := by decide
  have hsel50 : selectRoute6 rs v6UnicastDst 50#u64 = some v6StaticRouteA.gateway :=
    selectRoute6_tie_first_wins v6StaticRouteA v6StaticRouteB v6UnicastDst 50#u64
      (by decide) (by decide) (by decide)
  have hsel150 : selectRoute6 rs v6UnicastDst 150#u64 = some v6StaticRouteB.gateway := by
    rw [show rs = v6StaticRouteA :: [v6StaticRouteB] from rfl,
      selectRoute6_expired_cons v6StaticRouteA [v6StaticRouteB] v6UnicastDst 150#u64 (by decide)]
    unfold selectRoute6 selectRoute6Step route6MatchesAt; decide
  have hsel250 : selectRoute6 rs v6UnicastDst 250#u64 = none := by
    rw [show rs = v6StaticRouteA :: [v6StaticRouteB] from rfl,
      selectRoute6_expired_cons v6StaticRouteA [v6StaticRouteB] v6UnicastDst 250#u64 (by decide),
      selectRoute6_expired_cons v6StaticRouteB [] v6UnicastDst 250#u64 (by decide), selectRoute6_nil]
  have hhopA : hop6Of v6StaticRouteA.gateway addrs v6UnicastDst = some v6StaticRouteA.gateway := by decide
  have hhopB : hop6Of v6StaticRouteB.gateway addrs v6UnicastDst = some v6StaticRouteB.gateway := by decide
  have hhop0 : hop6Of 0#u128 addrs v6UnicastDst = none := by decide
  have h50 : revalidate_frame6_static 0#u128 addrs rs 50#u64 v6UnicastFrame = some rewrittenA := by
    unfold revalidate_frame6_static
    simp only [hlen4, ↓reduceIte, hv6, hsrc, hdst, hheld, or_true, hsel50, Option.getD_some, hhopA, Option.map_some]
    rfl
  have h150 : revalidate_frame6_static 0#u128 addrs rs 150#u64 v6UnicastFrame = some rewrittenB := by
    unfold revalidate_frame6_static
    simp only [hlen4, ↓reduceIte, hv6, hsrc, hdst, hheld, or_true, hsel150, Option.getD_some, hhopB, Option.map_some]
    rfl
  have h250 : revalidate_frame6_static 0#u128 addrs rs 250#u64 v6UnicastFrame = none := by
    unfold revalidate_frame6_static
    simp only [hlen4, ↓reduceIte, hv6, hsrc, hdst, hheld, or_true, hsel250, Option.getD_none, hhop0, Option.map_none, and_self]
  have hOld : IpLayerDropTo.revalidate_frame6 0#u128 addrs v6UnicastFrame = none := by
    unfold IpLayerDropTo.revalidate_frame6
    simp only [hlen4, ↓reduceIte, hv6, hsrc, hdst, hheld, or_true, hhop0, Option.map_none, and_self]
  obtain ⟨updated, hRev⟩ := revalidate_owed6_static_spec (StackEffect.Tx.ipMem R MB) hLaws
    host 50#u64 host.v6.to_slice host.routes6.to_slice rfl (by simpa [Array.to_slice, Slice.length] using hV6Len)
    rfl anyOff [v4OwedFrame, v6UnicastFrame] howed hHalf
  have hMax50 : core.cmp.impls.OrdU64.max 50#u64 host.now = 50#u64 := by
    unfold core.cmp.impls.OrdU64.max; split_ifs with h
    · rfl
    · apply UScalar.eq_of_val_eq
      have h50v : (50#u64).val = 50 := rfl
      have : ¬ (host.now.val < (50#u64).val) := h; omega
  have order : triedOrder (·.prefix_len) host.default6 [v6StaticRouteA, v6StaticRouteB] = [v6StaticRouteA, v6StaticRouteB] :=
    triedOrder_no_default (by decide)
  have hOw' : Owes (StackEffect.Tx.ipMem R MB) updated.icmp
      ([v4OwedFrame, v6UnicastFrame].filterMap (revalidate_frame6_static 0#u128 addrs rs 50#u64)) := by
    simpa only [hGw0, Array.val_to_slice, hV6, hSix, hR6, order, hMax50] using hRev.owes
  have hv4Eq : revalidate_frame6_static 0#u128 addrs rs 50#u64 v4OwedFrame = some v4OwedFrame :=
    revalidate_frame6_static_ipv4 0#u128 addrs rs 50#u64 v4OwedFrame (by decide)
  rw [List.filterMap_cons, hv4Eq, List.filterMap_cons, h50, List.filterMap_nil] at hOw'
  exact ⟨h50, h150, h250, hOld, rfl, updated, hRev.revalidate_eq, hRev.icmp_only, hOw'⟩

end ConcreteWitnesses

#print axioms chain_routes_schedule_reach_all_ip_calls
#print axioms revalidate_owed6_assigned_v6_static_route_divergence_witness

end StackGlue.Poll
