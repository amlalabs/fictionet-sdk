import StackProofs.Top.Glue.PollEntryIpConfiguredRecover
import StackProofs.Top.Glue.PollIpHeader
import StackProofs.Top.Glue.PollLowerStepReplay
import IpLayer.Lemmas.Host.StaticRouteLifetime
import IpLayer.Lemmas.Age
import IpLayer.Effect.Ip.Deferred
import FictionetStack.Groups.facade_MAX_INSTANT_MS

/-! Evolved configured IP send invariant (`IpConfiguredSendInv`) with live static
route selection (`ConfiguredHop4`/`ConfiguredHop6` over `LongestPrefixRoute4`/`6`
and `hop4WithStatic`/`hop6Of`), route-cache refresh/lifetime tracking
(`last4`/`last6`/`last6_until`), public poll monotonic-clock discharge
(`LowerStackReady` + `facade.MAX_INSTANT_MS`), bare-IP offer fit without frozen
`IpInv`, and PMTU6/age lifts. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer)

set_option autoImplicit false

namespace StackGlue.Poll

section ConfiguredSendInv

variable {R MB : Usize}

/-- Convert live IPv4 route rows to the RFC static-route representation used by
`LongestPrefixRoute4`. -/
def staticRoutes4Of (r4 : List routes.Route4) : List StaticRoute4 :=
  r4.map fun r => ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩

/-- Convert live IPv6 route rows to the RFC static-route representation used by
`LongestPrefixRoute6`. -/
def staticRoutes6Of (r6 : List routes.Route6) : List StaticRoute6 :=
  r6.map fun r => ⟨r.«prefix».bv, r.prefix_len.val, r.gateway.bv, r.expires_at.val⟩

/-- Exact live IPv4 next-hop selection against installed static routes `r4` at
clock `now` (direct, matching Redirect, longest-prefix unexpired static route,
then configured default gateway, with broadcast-gateway rejection). -/
def ConfiguredHop4 (c : Config) (e4 : List Cidr4) (r4 : List routes.Route4)
    (redir : Option (U32 × U32 × U8 × U32)) (now : U64) (src dst : U32) (tos : U8)
    (hop : Option U32) : Prop :=
  ∃ staticGateway : Option U32,
    LongestPrefixRoute4 (staticRoutes4Of r4) dst.bv now.val (staticGateway.map UScalar.bv) ∧
    hop = hop4WithStatic c e4 redir staticGateway src dst tos

/-- Exact live IPv6 next-hop selection against installed static routes `r6` at
clock `now` (multicast, link-local, connected prefix, longest-prefix unexpired
static route, then configured default gateway). -/
def ConfiguredHop6 (c : Config) (e6 : List Cidr6) (r6 : List routes.Route6)
    (now : U64) (dst : U128) (hop : Option U128) : Prop :=
  ∃ staticGateway : Option U128,
    LongestPrefixRoute6 (staticRoutes6Of r6) dst.bv now.val (staticGateway.map UScalar.bv) ∧
    hop = hop6Of (staticGateway.getD c.gateway6) e6 dst

theorem configuredHop4_empty {c : Config} {e4 : List Cidr4}
    {redir : Option (U32 × U32 × U8 × U32)} {now : U64} {src dst : U32} {tos : U8}
    {hop : Option U32} :
    ConfiguredHop4 c e4 [] redir now src dst tos hop ↔ hop = hop4For c e4 redir src dst tos := by
  constructor
  · rintro ⟨sg, hlpm, rfl⟩
    cases sg with
    | none => rfl
    | some g => simp [staticRoutes4Of, LongestPrefixRoute4] at hlpm
  · intro heq
    exact ⟨none, by simp [staticRoutes4Of, LongestPrefixRoute4], heq⟩

theorem configuredHop6_empty {c : Config} {e6 : List Cidr6} {now : U64} {dst : U128}
    {hop : Option U128} :
    ConfiguredHop6 c e6 [] now dst hop ↔ hop = hop6Of c.gateway6 e6 dst := by
  constructor
  · rintro ⟨sg, hlpm, rfl⟩
    cases sg with
    | none => rfl
    | some g => simp [staticRoutes6Of, LongestPrefixRoute6] at hlpm
  · intro heq
    exact ⟨none, by simp [staticRoutes6Of, LongestPrefixRoute6], heq⟩

/-- Exact cache coherence for `last4`, `last6`, and `last6_until` with nonempty
static routes. `last4` is populated only when `r4 = []`; a cached `last6` entry
records the live `ConfiguredHop6` choice from its fill time `t₀ ≤ host.now` and
the exact `last6_until` expiry bound, so monotonic ticks (`Host.tick`, IPv4
`wrap`) preserve it unconditionally while `Host.set_now` (in `prepare` and IPv6
`wrap`) clears expired entries and certifies freshness `now < last6_until`. -/
structure IpSendRouteCache (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6)
    (s : StackDriven.IpState R MB) : Prop where
  last4Cache : ∀ d nh, s.host.last4 = (d, some nh) →
    r4 = [] ∧ s.host.redirect4_set = false ∧
    ∀ src tos, src.val / 2 ^ 24 ≠ 0 → e4.any (fun e => decide (e.address = src)) = true →
      hop4For c e4 none src d tos = some nh
  last6Cache : ∀ src dst nh, s.host.last6 = (src, dst, some nh) →
    e6.any (fun e => decide (e.address = src)) = true ∧
    (r6 = [] → hop6Of c.gateway6 e6 dst = some nh) ∧
    (r6 ≠ [] → ∃ t₀ : U64, t₀.val ≤ s.host.now.val ∧ t₀.val < s.host.last6_until.val ∧
      ConfiguredHop6 c e6 r6 t₀ dst (some nh) ∧
      ∀ row ∈ r6, t₀.val < row.expires_at.val → s.host.last6_until.val ≤ row.expires_at.val)

/-- Boundary freshness predicate for reading `s.host.last6` during IPv6 header
selection: vacuously true when `r6 = []` or `last6` is empty, and established
automatically by `Host.set_now` whenever `r6 ≠ []`. -/
def IpSendLast6Fresh (r6 : List routes.Route6) (s : StackDriven.IpState R MB) : Prop :=
  r6 ≠ [] → s.host.last6.2.2 = none ∨ s.host.now.val < s.host.last6_until.val

theorem IpSendRouteCache.last6_hop_at_now
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB}
    (hc : IpSendRouteCache c e4 e6 r4 r6 s)
    (hFresh : IpSendLast6Fresh r6 s)
    {src dst nh : U128} (hHit : s.host.last6 = (src, dst, some nh)) :
    e6.any (fun e => decide (e.address = src)) = true ∧
    ConfiguredHop6 c e6 r6 s.host.now dst (some nh) := by
  obtain ⟨hHeld, hEmpty, hNonEmpty⟩ := hc.last6Cache src dst nh hHit
  refine ⟨hHeld, ?_⟩
  by_cases hr6 : r6 = []
  · subst hr6; exact configuredHop6_empty.mpr (hEmpty rfl).symm
  · obtain ⟨t₀, hle, _, ⟨sg, hlpm, hhop⟩, hsafe⟩ := hNonEmpty hr6
    have hlt : s.host.now.val < s.host.last6_until.val := by
      rcases hFresh hr6 with hnone | hlt
      · rw [hHit] at hnone; cases hnone
      · exact hlt
    exact ⟨sg, longestPrefixRoute6_before_deadline r6 dst t₀ s.host.now s.host.last6_until
      hle hlt hsafe (sg.map (fun x : U128 => x.bv)) hlpm, hhop⟩

/-- Evolved send-ready configured IP invariant: all fields of `IpConfiguredInv`
with `last4`/`last6` upgraded to `IpSendRouteCache` so live static IPv4
and IPv6 route caches (`wrap6` + `last6_until`) are preserved across every send,
prepare, emit, unsent, deferred, and commit step. -/
structure IpConfiguredSendInv
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6)
    (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State) : Prop where
  memLaws : MemLaws (ipMem R MB)
  cfgEq : s.host.config = c
  cfgOk : ConfigOk c e4 e6 g4 g6
  pmax : PayloadMax c e4 e6 g4 g6 s q
  addr4 : ∃ s4, (ipMem R MB).coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref s.host.v4 = ok s4 ∧
    s.host.v4_len.val ≤ s4.length ∧ s4.val.take s.host.v4_len.val = e4
  addr6 : ∃ s6, (ipMem R MB).coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref s.host.v6 = ok s6 ∧
    s.host.v6_len.val ≤ s6.length ∧ s6.val.take s.host.v6_len.val = e6
  groups4Len : s.host.groups4_len.val ≤ 8
  groups4Take : s.host.groups4.val.take s.host.groups4_len.val = g4
  groups6Len : s.host.groups6_len.val ≤ 8
  groups6Take : s.host.groups6.val.take s.host.groups6_len.val = g6
  cache : IpSendRouteCache c e4 e6 r4 r6 s
  last4Redir : s.host.redirect4_set = true → s.host.last4 = (0#u32, none)
  redirGateway : s.host.redirect4_set = true →
    bcastHop4 e4 c.gateway4 = false ∧ bcastHop4 e4 s.host.redirect4_gw = false
  reasm : ∃ reasmCfg : HostConfig,
    (∀ k, FictionetSpec.Ip.Host.timeout reasmCfg k =
      FictionetSpec.Ip.Host.timeout (hostOf c e4 e6 g4 g6) k) ∧
    ReasmInv (ipMem R MB) reasmCfg s.reasm q.reasm
  owed : Owes (ipMem R MB) s.host.icmp q.owed
  icmpCountHalf : s.host.icmp.count.val + s.host.icmp.count.val ≤ Usize.max
  icmpSizeMtu : c.mtu.val ≤ s.host.icmp.size.val
  icmpSizeMax : s.host.icmp.size.val ≤ 65535
  owedWire : ∀ f ∈ q.owed, f.bytes.length ≤ c.mtu.val ∧ f.tos = 0
  owedOk6 : r6 = [] → ∀ f ∈ q.owed, f.nextHop.length ≠ 4 →
    OwedFrameOk c e4 e6 g4 g6 (redirOf s.host) f
  limit : LimitInv s.host.limit q.errors6
  limit4 : s.host.limit4.tokens.val ≤ 10
  limitLeNow : s.host.limit.last.val ≤ s.host.now.val
  nowBelowMax : s.host.now.val < U64.max
  paths : PathsInv c (redirOf s.host) q.paths
  ident4Valid : IpLayerId4.Valid s.host.ident4
  ident4Clock : IpLayerId4.TableAt s.host.ident4 s.host.now.val (hostOf c e4 e6 g4 g6).mdl
  ident4Deadline : s.host.ident4_wake.val ≤ s.host.now.val + (hostOf c e4 e6 g4 g6).mdl
  sent4Ids : Ipv4IdHistory (hostOf c e4 e6 g4 g6).mdl s.host.now.val
    (IpLayerId4.windows s.host.ident4) q.sent4
  heldNone : q.held = none
  anyIpOff : c.any_ip = false
  routes4Len : s.host.routes4_len.val ≤ 8
  routes4Take : liveRoutes4 s = r4
  routes6Len : s.host.routes6_len.val ≤ 8
  routes6Take : liveRoutes6 s = r6
  expiry6Min : 300000 ≤ c.path_mtu_expiry_ms.2.val
  expiry4Min : 600000 ≤ c.path_mtu_expiry_ms.1.val
  agedLe : q.aged ≤ s.host.now.val
  slotsFrozen : q.slots = s.reasm.count.val
  ringFrozen : q.ring = s.host.icmp.count.val
  dataRoom : FictionetSpec.Ip.Host.limit4 (hostOf c e4 e6 g4 g6) ≤ s.reasm.data_max.val + 20
  reassemblyData4 : q.reassembly_data4 = some s.reasm.data_max.val
  sound : ∀ k r, (k, r) ∈ q.reasm → IpLayerRuns.Sound r
  v4Live : ∀ src dst proto id r, (Key.v4 src dst proto id, r) ∈ q.reasm → r.abandoned = false
  pmtu : Pmtu6Related (ipMem R MB) s.host q.pmtu6Slots c.mtu.val q.aged q.paths.paths
  pmtu4 : Pmtu4Related (ipMem R MB) s.host q.aged q.pmtu4
  acquiring4 : q.acquiring4 = (match s.host.acquiring4 with | .No => false | .OnLink => true)
  sixLen : s.host.six.len.val ≤ 8
  six : SixRel s.host.six e6 c.gateway6 q.six
  sixValid : ∀ e ∈ s.host.six.addresses.val.take s.host.six.len.val,
    e.«prefix».val ≤ 128 ∧ e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1
  holdNone : s.reasm.holding = s.reasm.count

namespace IpConfiguredSendInv

variable {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
  {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
  {s : StackDriven.IpState R MB} {q : Whole.State}

/-- Embed any `IpConfiguredInv` whose static-route caches are clear (which holds
automatically for every `IpInv` and every post-`Stack.configure` state). -/
theorem of_configured (h : IpConfiguredInv c e4 e6 r4 r6 g4 g6 s q)
    (hL4 : r4 ≠ [] → s.host.last4.2 = none)
    (hL6 : r6 ≠ [] → s.host.last6.2.2 = none) :
    IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 s q where
  memLaws := h.memLaws; cfgEq := h.cfgEq; cfgOk := h.cfgOk; pmax := h.pmax
  addr4 := h.addr4; addr6 := h.addr6
  groups4Len := h.groups4Len; groups4Take := h.groups4Take
  groups6Len := h.groups6Len; groups6Take := h.groups6Take
  cache := {
    last4Cache := fun d nh heq => by
      have hr4 : r4 = [] := by
        by_contra hne
        have hnone := hL4 hne; rw [heq] at hnone; cases hnone
      exact ⟨hr4, h.last4 d nh heq⟩
    last6Cache := fun src dst nh heq =>
      ⟨(h.last6 src dst nh heq).1, fun _ => (h.last6 src dst nh heq).2, fun hne => by
        have hnone := hL6 hne; rw [heq] at hnone; cases hnone⟩ }
  last4Redir := h.last4Redir; redirGateway := h.redirGateway; reasm := h.reasm
  owed := h.owed; icmpCountHalf := h.icmpCountHalf
  icmpSizeMtu := h.icmpSizeMtu; icmpSizeMax := h.icmpSizeMax
  owedWire := h.owedWire; owedOk6 := fun _ => h.owedOk6
  limit := h.limit; limit4 := h.limit4; limitLeNow := h.limitLeNow; nowBelowMax := h.nowBelowMax
  paths := h.paths; ident4Valid := h.ident4Valid; ident4Clock := h.ident4Clock
  ident4Deadline := h.ident4Deadline; sent4Ids := h.sent4Ids; heldNone := h.heldNone
  anyIpOff := h.anyIpOff; routes4Len := h.routes4Len; routes4Take := h.routes4Take
  routes6Len := h.routes6Len; routes6Take := h.routes6Take
  expiry6Min := h.expiry6Min; expiry4Min := h.expiry4Min; agedLe := h.agedLe
  slotsFrozen := h.slotsFrozen; ringFrozen := h.ringFrozen; dataRoom := h.dataRoom
  reassemblyData4 := h.reassemblyData4; sound := h.sound; v4Live := h.v4Live
  pmtu := h.pmtu; pmtu4 := h.pmtu4; acquiring4 := h.acquiring4
  sixLen := h.sixLen; six := h.six; sixValid := h.sixValid; holdNone := h.holdNone

/-- Every frozen `IpInv` embeds unconditionally into `IpConfiguredSendInv`. -/
theorem of_ipInv (h : IpInv (ipMem R MB) c e4 e6 g4 g6 s q) :
    IpConfiguredSendInv c e4 e6 [] [] g4 g6 s q :=
  of_configured (IpConfiguredInv.of_ipInv h) (fun hne => absurd rfl hne) (fun hne => absurd rfl hne)

/-- Every post-`Stack.configure` state embeds unconditionally into
`IpConfiguredSendInv` (since `Stack.configure` clears both `last4` and `last6`). -/
theorem of_post_commit
    {before out : Stack R MB} {addrs6 : Array Cidr6 8#usize} {addrs6_len : Usize}
    {routing : Routing}
    (hPrev : IpConfiguredInv c e4 e6 r4 r6 g4 g6 before.ip q)
    (post : IpConfiguredPostCommit before addrs6 addrs6_len routing out)
    (hOwedOut : Owes (ipMem R MB) out.ip.host.icmp
      (q.owed.filterMap (IpLayerDropTo.revalidate_frame6 (liveGateway6 out.ip) []))) :
    let c' : Config :=
      { c with gateway4 := routing.gateway4, gateway6 := IpLayerSix.gatewayOf out.ip.host.six }
    let q' : Whole.State :=
      { q with
        paths := { q.paths with routes := [] }
        owed := q.owed.filterMap (IpLayerDropTo.revalidate_frame6 (liveGateway6 out.ip) [])
        pmtu4 := ⟨q.pmtu4.count, fun _ => none, fun _ => none, fun _ => false⟩
        six := ⟨configuredOf out.ip.host.six, [], routerOf out.ip.host.six.gateway,
          routerOf out.ip.host.six.router⟩ }
    IpConfiguredSendInv c' (liveAddrs4 out.ip) [] (liveRoutes4 out.ip) (liveRoutes6 out.ip)
      g4 g6 out.ip q' :=
  of_configured (ipConfiguredInv_of_post_commit hPrev post hOwedOut)
    (fun _ => by rw [post.last4Cleared]) (fun _ => by rw [post.last6Cleared.1])

/-- Project back to `IpConfiguredInv` whenever `r6 = []` (or both
`last6` is empty and surviving IPv6 owed frames satisfy `OwedFrameOk`). -/
theorem to_ipConfiguredInv (h : IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 s q)
    (hL6 : r6 = [] ∨ s.host.last6.2.2 = none)
    (hOwed6 : r6 = [] ∨ ∀ f ∈ q.owed, f.nextHop.length ≠ 4 →
      OwedFrameOk c e4 e6 g4 g6 (redirOf s.host) f) :
    IpConfiguredInv c e4 e6 r4 r6 g4 g6 s q where
  memLaws := h.memLaws; cfgEq := h.cfgEq; cfgOk := h.cfgOk; pmax := h.pmax
  addr4 := h.addr4; addr6 := h.addr6
  groups4Len := h.groups4Len; groups4Take := h.groups4Take
  groups6Len := h.groups6Len; groups6Take := h.groups6Take
  last4 := fun d nh heq => (h.cache.last4Cache d nh heq).2
  last4Redir := h.last4Redir; redirGateway := h.redirGateway
  last6 := fun src dst nh heq => by
    obtain ⟨hHeld, hEmpty, _⟩ := h.cache.last6Cache src dst nh heq
    rcases hL6 with hr6 | hnone
    · exact ⟨hHeld, hEmpty hr6⟩
    · rw [heq] at hnone; cases hnone
  reasm := h.reasm; owed := h.owed; icmpCountHalf := h.icmpCountHalf
  icmpSizeMtu := h.icmpSizeMtu; icmpSizeMax := h.icmpSizeMax
  owedWire := h.owedWire
  owedOk6 := fun f hf hne => by
    rcases hOwed6 with hr6 | hok
    · exact h.owedOk6 hr6 f hf hne
    · exact hok f hf hne
  limit := h.limit; limit4 := h.limit4; limitLeNow := h.limitLeNow; nowBelowMax := h.nowBelowMax
  paths := h.paths; ident4Valid := h.ident4Valid; ident4Clock := h.ident4Clock
  ident4Deadline := h.ident4Deadline; sent4Ids := h.sent4Ids; heldNone := h.heldNone
  anyIpOff := h.anyIpOff; routes4Len := h.routes4Len; routes4Take := h.routes4Take
  routes6Len := h.routes6Len; routes6Take := h.routes6Take
  expiry6Min := h.expiry6Min; expiry4Min := h.expiry4Min; agedLe := h.agedLe
  slotsFrozen := h.slotsFrozen; ringFrozen := h.ringFrozen; dataRoom := h.dataRoom
  reassemblyData4 := h.reassemblyData4; sound := h.sound; v4Live := h.v4Live
  pmtu := h.pmtu; pmtu4 := h.pmtu4; acquiring4 := h.acquiring4
  sixLen := h.sixLen; six := h.six; sixValid := h.sixValid; holdNone := h.holdNone

theorem bounds (h : IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 s q) : IpLiveBounds s := by
  have hv4 : s.host.v4_len.val ≤ 4 := by
    obtain ⟨s4, hs4, hle, _⟩ := h.addr4
    have : s4 = s.host.v4.to_slice := Result.ok_injective hs4.symm
    subst this; simpa [Array.to_slice, Slice.length] using hle
  have hv6 : s.host.v6_len.val ≤ 4 := by
    obtain ⟨s6, hs6, hle, _⟩ := h.addr6
    have : s6 = s.host.v6.to_slice := Result.ok_injective hs6.symm
    subst this; simpa [Array.to_slice, Slice.length] using hle
  have hMtuLo : 576 ≤ s.host.config.mtu.val := by
    rw [h.cfgEq]; have := h.cfgOk.mtu_ge; split at this <;> omega
  have hMtuHi : s.host.config.mtu.val ≤ 65535 := by rw [h.cfgEq]; exact h.cfgOk.mtu_le
  have hMtu6Lo : 576 ≤ IpLayerPmtu.hostMtu6 s.host := by
    rw [← h.pmax.mtu6_eq]; have := h.pmax.mtu6_floor; rw [h.cfgEq] at hMtuLo; omega
  have hMtu6Hi : IpLayerPmtu.hostMtu6 s.host ≤ 65535 := by
    rw [← h.pmax.mtu6_eq]; have := h.pmax.mtu6_le; rw [h.cfgEq] at hMtuHi; omega
  exact ⟨h.memLaws, hv4, hv6, h.routes4Len, h.routes6Len, h.sixLen,
    hMtuLo, hMtuHi, hMtu6Lo, hMtu6Hi, h.icmpCountHalf⟩

theorem routes4_empty_iff (h : IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 s q) :
    s.host.routes4_len = 0#usize ↔ r4 = [] := by
  have hle : s.host.routes4_len.val ≤ s.host.routes4.val.length := by
    have h8 : (8#usize : Usize).val = 8 := rfl
    have := h.routes4Len; have := s.host.routes4.property; omega
  constructor
  · intro hz; rw [← h.routes4Take]; simp [liveRoutes4, hz]
  · intro hnil
    have hl : (liveRoutes4 s).length = 0 := by rw [h.routes4Take, hnil]; rfl
    simp only [liveRoutes4, List.length_take, Nat.min_eq_left hle] at hl
    exact UScalar.eq_of_val_eq hl

theorem routes6_empty_iff (h : IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 s q) :
    s.host.routes6_len = 0#usize ↔ r6 = [] := by
  have hle : s.host.routes6_len.val ≤ s.host.routes6.val.length := by
    have h8 : (8#usize : Usize).val = 8 := rfl
    have := h.routes6Len; have := s.host.routes6.property; omega
  constructor
  · intro hz; rw [← h.routes6Take]; simp [liveRoutes6, hz]
  · intro hnil
    have hl : (liveRoutes6 s).length = 0 := by rw [h.routes6Take, hnil]; rfl
    simp only [liveRoutes6, List.length_take, Nat.min_eq_left hle] at hl
    exact UScalar.eq_of_val_eq hl

/-- Updating `deferred_at` and `retry` preserves `IpConfiguredSendInv` verbatim. -/
theorem with_retry (h : IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 s q)
    (d : U64) (retry : Option (addresses.Address × layer.Retry)) :
    IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 { s with deferred_at := d, retry := retry } q :=
  { h with
    pmax := ⟨h.pmax.payload4, h.pmax.payload6, h.pmax.mtu6_eq, h.pmax.mtu6_floor, h.pmax.mtu6_le⟩
    cache := { last4Cache := h.cache.last4Cache, last6Cache := h.cache.last6Cache } }

/-- Monotonically advancing `s.host.now` preserves `IpConfiguredSendInv`
unconditionally (including `last6Cache`, because `t₀ ≤ s.host.now ≤ eff`). -/
theorem with_now (h : IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 s q)
    (eff : U64) (hge : s.host.now.val ≤ eff.val) (hlt : eff.val < U64.max) :
    IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 { s with host := { s.host with now := eff } } q :=
  { h with
    pmax := ⟨h.pmax.payload4, h.pmax.payload6, h.pmax.mtu6_eq, h.pmax.mtu6_floor, h.pmax.mtu6_le⟩
    cache := {
      last4Cache := h.cache.last4Cache
      last6Cache := fun src dst nh heq => by
        obtain ⟨hHeld, hEmpty, hNonEmpty⟩ := h.cache.last6Cache src dst nh heq
        refine ⟨hHeld, hEmpty, fun hne => ?_⟩
        obtain ⟨t₀, ht0, hlt0, hhop, hsafe⟩ := hNonEmpty hne
        exact ⟨t₀, ht0.trans hge, hlt0, hhop, hsafe⟩ }
    limitLeNow := h.limitLeNow.trans hge
    nowBelowMax := hlt
    ident4Clock := h.ident4Clock.advance hge
    ident4Deadline := h.ident4Deadline.trans (Nat.add_le_add_right hge _)
    sent4Ids := h.sent4Ids.advance hge
    agedLe := h.agedLe.trans hge }

/-- Running `Host.set_now` with input `now1 = callNow now` under the monotonic
clock guard `s.host.now.val ≤ callTime now` preserves `IpConfiguredSendInv` and
establishes `IpSendLast6Fresh r6` at the resulting state. -/
theorem set_now_monotone (h : IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 s q)
    (now : U64) (hMono : s.host.now.val ≤ Machines.callTime now) :
    ∃ host',
      Host.set_now (ipMem R MB) s.host (callNow now) = ok host' ∧
      host'.now = callNow now ∧
      host'.now.val = Machines.callTime now ∧
      IpSendLast6Fresh r6 { s with host := host' } ∧
      IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 { s with host := host' } q := by
  have hnow1_val : (callNow now).val = Machines.callTime now := callNow_val now
  have hnow1_lt : (callNow now).val < U64.max := by
    rw [hnow1_val]; unfold Machines.callTime; have : 0 < U64.max := by simp [U64.max, U64.numBits]
    omega
  have hcall_id : callNow (callNow now) = callNow now := callNow_of_lt hnow1_lt
  have hge : s.host.now.val ≤ (callNow now).val := by rw [hnow1_val]; exact hMono
  let host' : Host (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
      (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
      (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
      (Array PathMtu4 61#usize) (Array Pmtu6 61#usize) :=
    { s.host with
      now := callNow now
      last4 := if s.host.last4_until ≤ callNow now then (0#u32, none) else s.host.last4
      last4_until := if s.host.last4_until ≤ callNow now then core.num.U64.MAX else s.host.last4_until
      last6 := if s.host.last6_until ≤ callNow now then (0#u128, 0#u128, none) else s.host.last6
      last6_until := if s.host.last6_until ≤ callNow now then core.num.U64.MAX else s.host.last6_until }
  have hrun : Host.set_now (ipMem R MB) s.host (callNow now) = ok host' := by
    simpa only [hcall_id] using set_now_route_cache_eq (ipMem R MB) s.host (callNow now)
  have hfresh : IpSendLast6Fresh r6 { s with host := host' } := by
    intro _
    by_cases hdue : s.host.last6_until ≤ callNow now
    · left; simp [host', hdue]
    · right
      have hlt : (callNow now).val < s.host.last6_until.val := by scalar_tac
      simpa [host', hdue] using hlt
  have hinv' : IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 { s with host := host' } q :=
    { h.with_now (callNow now) hge hnow1_lt with
      pmax := ⟨h.pmax.payload4, h.pmax.payload6, h.pmax.mtu6_eq, h.pmax.mtu6_floor, h.pmax.mtu6_le⟩
      cache := {
        last4Cache := fun d nh heq => by
          by_cases hdue : s.host.last4_until ≤ callNow now
          · simp [host', hdue] at heq
          · simp only [host', hdue, ↓reduceIte] at heq
            exact h.cache.last4Cache d nh heq
        last6Cache := fun src dst nh heq => by
          by_cases hdue : s.host.last6_until ≤ callNow now
          · simp [host', hdue] at heq
          · simp only [host', hdue, ↓reduceIte] at heq
            obtain ⟨hHeld, hEmpty, hNonEmpty⟩ := h.cache.last6Cache src dst nh heq
            refine ⟨hHeld, hEmpty, fun hne => ?_⟩
            obtain ⟨t₀, ht0, hlt0, hhop, hsafe⟩ := hNonEmpty hne
            exact ⟨t₀, ht0.trans hge, by simpa [host', hdue] using hlt0, hhop,
              fun row hrow hgt => by simpa [host', hdue] using hsafe row hrow hgt⟩ }
      last4Redir := fun hred => by
        by_cases hdue : s.host.last4_until ≤ callNow now
        · simp [host', hdue]
        · simpa [host', hdue] using h.last4Redir hred }
  exact ⟨host', hrun, rfl, hnow1_val, hfresh, hinv'⟩

/-- Exact live IPv4 next-hop readback on `IpConfiguredSendInv`. -/
theorem next_hop4_lookup (h : IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 s q)
    (src dst : U32) (tos : U8) (now : U64) :
    ∃ hop : Option U32,
      ConfiguredHop4 c e4 r4 (redirOf s.host) now src dst tos hop ∧
      Host.next_hop4_for_at (ipMem R MB) s.host src dst tos now = ok hop := by
  obtain ⟨sg, hlpm, hrun⟩ := ip_next_hop4_live_lookup h.bounds src dst tos now
  have he4 : liveAddrs4 s = e4 := by
    obtain ⟨s4, hs4, _, ht4⟩ := h.addr4
    have : s4 = s.host.v4.to_slice := Result.ok_injective hs4.symm
    subst this; simpa only [Array.val_to_slice, liveAddrs4] using ht4
  rw [h.routes4Take] at hlpm
  rw [h.cfgEq, he4] at hrun
  exact ⟨hop4WithStatic c e4 (redirOf s.host) sg src dst tos, ⟨sg, hlpm, rfl⟩, hrun⟩

/-- Exact live IPv6 next-hop readback on `IpConfiguredSendInv`. -/
theorem next_hop6_lookup (h : IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 s q)
    (dst : U128) (now : U64) :
    ∃ hop : Option U128,
      ConfiguredHop6 c e6 r6 now dst hop ∧
      Host.next_hop6_at (ipMem R MB) s.host dst now =
        ok (hop.map fun gateway => .V6 (core.num.U128.to_be_bytes gateway)) := by
  obtain ⟨sg, hlpm, hrun⟩ := ip_next_hop6_live_lookup h.bounds dst now
  have he6 : liveAddrs6 s = e6 := by
    obtain ⟨s6, hs6, _, ht6⟩ := h.addr6
    have : s6 = s.host.v6.to_slice := Result.ok_injective hs6.symm
    subst this; simpa only [Array.val_to_slice, liveAddrs6] using ht6
  rw [h.routes6Take] at hlpm
  rw [show liveGateway6 s = c.gateway6 from congrArg Config.gateway6 h.cfgEq, he6] at hrun
  exact ⟨hop6Of (sg.getD c.gateway6) e6 dst, ⟨sg, hlpm, rfl⟩, hrun⟩

end IpConfiguredSendInv

end ConfiguredSendInv

section PollClockAndBareIp

variable {R MB : Usize}

/-- At every public poll call (`LowerStackReady` + `last_now ≤ MAX_INSTANT_MS`),
the native IP host clock is bounded by `Machines.callTime s.last_now`,
discharging the conditional monotonic-clock guard with zero extra caller
assumptions. -/
theorem ip_clock_le_callTime_of_lowerStackReady {s : Stack R MB}
    (ready : LowerStackReady s) (publicTime : s.last_now ≤ facade.MAX_INSTANT_MS) :
    s.ip.host.now.val ≤ Machines.callTime s.last_now := by
  have hT : s.last_now.val ≤ facade.MAX_INSTANT_MS.val := publicTime
  have hM : facade.MAX_INSTANT_MS.val = 9223372036854775 := by
    unfold facade.MAX_INSTANT_MS; rfl
  have hU : U64.max = 18446744073709551615 := by simp [U64.max, U64.numBits]
  have hEq : Machines.callTime s.last_now = s.last_now.val := by
    unfold Machines.callTime; omega
  rw [hEq]; exact ready.ipClock

/-- On bare IP, any ready IP header under `IpConfiguredSendInv` fits the link
MTU without requiring frozen `IpInv` or empty static routes. -/
theorem bare_ip_offer_fits_link_configured
    {T B G C O X U P Rows Addr : Type}
    {s : StackDriven.State R MB T B G C O X U P Rows Addr}
    {c e4 e6 r4 r6 g4 g6 q} {request : IpSend U32 Unit} {header : layer.Header (Frame U32)}
    (own : StackDriven.Own s) (medium : s.stack.link.medium = .Ip)
    (ip : IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 s.stack.ip q)
    (ready : (ipLayer R MB).header s.stack.ip request = ok (.Now header, s.stack.ip)) :
    ¬ header.requested.bytes > LinkEffect.sendMtu s.stack.link header.requested.next_hop := by
  obtain ⟨mtu4, mtu6⟩ := own.ip_fits_link medium
  have mtu : (LinkEffect.sendMtu s.stack.link header.requested.next_hop).val = c.mtu.val := by
    rw [← ip.cfgEq]
    cases hop : header.requested.next_hop with
    | V4 _ => exact mtu4
    | V6 _ => exact mtu6
  apply not_lt.mpr
  refine Nat.le_trans (StackGlue.ip_ready_bytes_le s.stack request header ready) ?_
  rw [mtu]
  have configFloor := ip.cfgOk.mtu_ge
  have floor : 576 ≤ c.mtu.val := by split at configFloor <;> omega
  cases destination : request.destination with
  | V4 _ => simp only [ip.pmax.payload4]; omega
  | V6 _ =>
    simp only [ip.pmax.payload6]
    have low := ip.pmax.mtu6_floor
    have high := ip.pmax.mtu6_le
    omega

/-- Bare-IP offer fit directly on `IpConfiguredInv`. -/
theorem bare_ip_offer_fits_link_of_ipConfiguredInv
    {T B G C O X U P Rows Addr : Type}
    {s : StackDriven.State R MB T B G C O X U P Rows Addr}
    {c e4 e6 r4 r6 g4 g6 q} {request : IpSend U32 Unit} {header : layer.Header (Frame U32)}
    (own : StackDriven.Own s) (medium : s.stack.link.medium = .Ip)
    (ip : IpConfiguredInv c e4 e6 r4 r6 g4 g6 s.stack.ip q)
    (ready : (ipLayer R MB).header s.stack.ip request = ok (.Now header, s.stack.ip)) :
    ¬ header.requested.bytes > LinkEffect.sendMtu s.stack.link header.requested.next_hop := by
  obtain ⟨mtu4, mtu6⟩ := own.ip_fits_link medium
  have mtu : (LinkEffect.sendMtu s.stack.link header.requested.next_hop).val = c.mtu.val := by
    rw [← ip.cfgEq]
    cases hop : header.requested.next_hop with
    | V4 _ => exact mtu4
    | V6 _ => exact mtu6
  apply not_lt.mpr
  refine Nat.le_trans (StackGlue.ip_ready_bytes_le s.stack request header ready) ?_
  rw [mtu]
  have configFloor := ip.cfgOk.mtu_ge
  have floor : 576 ≤ c.mtu.val := by split at configFloor <;> omega
  cases destination : request.destination with
  | V4 _ => simp only [ip.pmax.payload4]; omega
  | V6 _ =>
    simp only [ip.pmax.payload6]
    have low := ip.pmax.mtu6_floor
    have high := ip.pmax.mtu6_le
    omega

end PollClockAndBareIp

section Pmtu6AndAge

variable {R MB : Usize}

/-- Read the exact IPv6 path payload limit from the native MTU, payload cap and cache. -/
theorem ip_payload_max6_of_readback
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (mtu : 68 ≤ c.mtu.val) (pmax : PayloadMax c e4 e6 g4 g6 s q)
    (pmtu : Pmtu6Related (ipMem R MB) s.host q.pmtu6Slots c.mtu.val q.aged q.paths.paths)
    (T : U64) (aged : s.host.has_pmtu6 = true → q.aged = T.val)
    (d : U128) (src : List UInt8) (tos : Nat) :
    ∃ r : U32, Host.payload_max6 (ipMem R MB) { s.host with now := T } d = ok r ∧
      r.val + 40 = min 65575 (min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
        (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) ⟨true, src, natBytes 16 d.val, tos⟩)) := by
  obtain ⟨entries, view, sameCount, records, bounds⟩ := pmtu
  let t := entries.val.take s.host.path_mtu_entries.2.val
  have size : t.length = q.pmtu6Slots := by
    simp [t, List.length_take, sameCount, Nat.min_eq_left view.fits]
  have width : q.pmtu6Slots ≤ 256 ^ 16 := by
    have hv := s.host.path_mtu_entries.2.hBounds
    rw [sameCount]
    cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits] <;> omega
  let t' := IpLayerPmtu.held6 T s.host.config.path_mtu_expiry_ms.2 t
  have size' : t'.length = q.pmtu6Slots := by simp [t', IpLayerPmtu.held6_length, size]
  have records' : q.paths.paths = IpLayerPmtu.pmtuPaths t' := by
    cases learned : s.host.has_pmtu6
    · have unlearned : ∀ e ∈ t, e.mtu.val = 0 := fun e he => by
        rw [view.empty learned e he]; rfl
      have h1 := IpLayerPmtu.pmtuPaths_held6_of_unlearned (t := t) (now := q.aged)
        (expiry := s.host.config.path_mtu_expiry_ms.2) unlearned
      have h2 := IpLayerPmtu.pmtuPaths_held6_of_unlearned (t := t) (now := T.val)
        (expiry := s.host.config.path_mtu_expiry_ms.2) unlearned
      rw [h2, ← h1]; simpa [t, sameCount] using records
    · simpa [t', t, sameCount, aged learned] using records
  obtain ⟨r, hr, hrv⟩ := IpLayerPmtu.payload_max6_native (ipMem R MB) { s.host with now := T } entries view d
  refine ⟨r, hr, ?_⟩
  rw [sendLimit6_entry q size' width records' rfl]
  dsimp only at hrv ⊢
  have hslot := IpLayerPmtu.slotOf_natBytes q.pmtu6Slots d.val (by have := d.hmax; simpa using this)
  rw [hslot, sameCount, IpLayerPmtu.slot_held6]
  have hm2 := pmax.payload6
  have floor := pmax.mtu6_floor
  change r.val = (if IpLayerPmtu.holds6Spec (IpLayerPmtu.slot t (d.val % s.host.path_mtu_entries.2.val))
      T s.host.config.path_mtu_expiry_ms.2
    then min ((IpLayerPmtu.slot t (d.val % s.host.path_mtu_entries.2.val)).mtu.val - 40)
      s.host.payload_max.2.val
    else s.host.payload_max.2.val) at hrv
  by_cases holds : IpLayerPmtu.holds6Spec (IpLayerPmtu.slot t (d.val % s.host.path_mtu_entries.2.val))
      T s.host.config.path_mtu_expiry_ms.2
  · have hin : d.val % s.host.path_mtu_entries.2.val < t.length := by
      by_contra hout
      have : IpLayerPmtu.slot t (d.val % s.host.path_mtu_entries.2.val) = IpLayerPmtu.none6 := by
        unfold IpLayerPmtu.slot; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
      rw [this] at holds; exact holds.1 rfl
    have bounds' : IpLayerPmtu.TableOk c.mtu.val t := by simpa [t, sameCount] using bounds
    have hbound := bounds' _ (IpLayerPmtu.slot_mem hin) holds.1
    simp only [holds, ↓reduceIte, holds.1] at hrv ⊢
    omega
  · simp only [holds, ↓reduceIte] at hrv ⊢
    simp only [show IpLayerPmtu.none6.mtu.val = 0 from rfl, ↓reduceIte]; omega

/-- `Host.payload_max6` read at clock `T` under `IpConfiguredSendInv` (zero
empty-route precondition). -/
theorem ipConfiguredSendInv_payload_max6_at
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 s q)
    (T : U64) (aged : s.host.has_pmtu6 = true → q.aged = T.val)
    (d : U128) (src : List UInt8) (tos : Nat) :
    ∃ r : U32, Host.payload_max6 (ipMem R MB) { s.host with now := T } d = ok r ∧
      r.val + 40 = min 65575 (min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
        (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) ⟨true, src, natBytes 16 d.val, tos⟩)) :=
  ip_payload_max6_of_readback
    (le_trans (by decide : 68 ≤ 576) (hostOf_mtu4_ge_576 hinv.cfgOk).1)
    hinv.pmax hinv.pmtu T aged d src tos

/-- Silent timed PMTU age step (`Whole.Ev.age`) lifted to `IpConfiguredSendInv`
(zero empty-route precondition). -/
theorem ipConfiguredSendInv_age
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 s q)
    (t : Nat) (after : q.aged ≤ t) (by_now : t ≤ s.host.now.val) :
    ∃ keep4 keep6 qa,
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.age t keep4 keep6) qa ∧
      qa = { q with pmtu4 := Whole.Pmtu4Cache.keep q.pmtu4 keep4,
                    paths := { q.paths with paths := q.paths.paths.filter keep6 },
                    aged := t } ∧
      IpConfiguredSendInv c e4 e6 r4 r6 g4 g6 s qa := by
  obtain ⟨entries4, view4, cache4, floor4, times4⟩ := hinv.pmtu4
  obtain ⟨entries6, view6, count6, paths6, table6⟩ := hinv.pmtu
  let keep4 := IpLayerPmtu.keep4At entries4 t s.host.config.path_mtu_expiry_ms.1
  let keep6 := IpLayerPmtu.keep6At t s.host.config.path_mtu_expiry_ms.2
  let qa : Whole.State :=
    { q with pmtu4 := Whole.Pmtu4Cache.keep q.pmtu4 keep4,
             paths := { q.paths with paths := q.paths.paths.filter keep6 },
             aged := t }
  have floor6 : 300000 ≤ s.host.config.path_mtu_expiry_ms.2.val := by
    have := hinv.expiry6Min; rw [← hinv.cfgEq] at this; exact this
  have hAged : Whole.Aged q t keep4 keep6 qa :=
    ⟨fun i hdrop hsome => IpLayerPmtu.keep4At_dropped cache4 times4 i hdrop hsome,
     fun e he hdrop => by rw [paths6] at he; exact IpLayerPmtu.keep6At_dropped floor6 _ 0 e he hdrop,
     rfl⟩
  refine ⟨keep4, keep6, qa, hAged, rfl, {
    hinv with
    pmax := ⟨hinv.pmax.payload4, hinv.pmax.payload6, hinv.pmax.mtu6_eq,
      hinv.pmax.mtu6_floor, hinv.pmax.mtu6_le⟩
    agedLe := by_now
    paths := by
      obtain ⟨failed, shape, routes, redirect⟩ := hinv.paths
      exact ⟨failed, fun e he => shape e (List.mem_of_mem_filter he), routes, redirect⟩
    pmtu := ⟨entries6, view6, count6, by
      change q.paths.paths.filter keep6 = _
      rw [paths6]; exact (IpLayerPmtu.pmtuPaths_held6_age after _).symm, table6⟩
    pmtu4 := ⟨entries4, view4, by
      change IpLayerPmtu.estimates4 (Whole.Pmtu4Cache.keep q.pmtu4 keep4) = _
      rw [IpLayerPmtu.estimates4_keep, cache4]
      exact (IpLayerPmtu.ipv4CacheAtN_age after _ _ _).symm,
      floor4, IpLayerPmtu.times4_later after times4⟩ }⟩

end Pmtu6AndAge

#print axioms configuredHop4_empty
#print axioms configuredHop6_empty
#print axioms IpSendRouteCache.last6_hop_at_now
#print axioms IpConfiguredSendInv.of_configured
#print axioms IpConfiguredSendInv.of_ipInv
#print axioms IpConfiguredSendInv.of_post_commit
#print axioms IpConfiguredSendInv.to_ipConfiguredInv
#print axioms IpConfiguredSendInv.bounds
#print axioms IpConfiguredSendInv.routes4_empty_iff
#print axioms IpConfiguredSendInv.routes6_empty_iff
#print axioms IpConfiguredSendInv.with_retry
#print axioms IpConfiguredSendInv.with_now
#print axioms IpConfiguredSendInv.set_now_monotone
#print axioms IpConfiguredSendInv.next_hop4_lookup
#print axioms IpConfiguredSendInv.next_hop6_lookup
#print axioms ip_clock_le_callTime_of_lowerStackReady
#print axioms bare_ip_offer_fits_link_configured
#print axioms bare_ip_offer_fits_link_of_ipConfiguredInv
#print axioms ipConfiguredSendInv_payload_max6_at
#print axioms ipConfiguredSendInv_age

end StackGlue.Poll
