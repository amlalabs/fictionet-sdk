import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedRuns
import IpLayer.Top.Rfc.IpRelDeferred
import IpLayer.Lemmas.Age

/-! Unified evolved post-commit IP state invariant (`IpEvolvedInv`) and live
route-cache invariant (`IpConfiguredRouteCache`) shared across ingress, egress,
ordinary calls, and repeated `Stack.configure` commits. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

section EvolvedInvariant

variable {R MB : Usize}

/-- Live route-cache invariant for configured IP states with arbitrary static routes:
- when `r4 ≠ []`, IPv4 single-entry cache `last4` is empty (`cache_hop4` never caches
  with nonempty IPv4 routes);
- whenever `last6 = (src, dst, some nh)`, `src` is a live IPv6 address and there is a
  fill clock `t₀ ≤ s.host.now` at which `nh` matches
  `hop6Of ((selectRoute6 r6 dst t₀).getD c.gateway6) e6 dst` and (when `r6 ≠ []`)
  `t₀ < last6_until` bounds every route unexpired at `t₀`. Using an existential fill
  clock lets clock-advancing calls (`Host.tick` in `path_too_big`, `emit`, IPv4 `wrap`)
  preserve `IpConfiguredRouteCache` unconditionally without clearing `last6`. -/
structure IpConfiguredRouteCache
    (c : Config) (e6 : List Cidr6) (r4 : List routes.Route4) (r6 : List routes.Route6)
    (s : StackDriven.IpState R MB) : Prop where
  last4_empty : r4 ≠ [] → s.host.last4.2 = none
  last6_valid : ∀ src dst nh, s.host.last6 = (src, dst, some nh) →
    e6.any (fun e => decide (e.address = src)) = true ∧
    ∃ t₀ : U64, t₀.val ≤ s.host.now.val ∧
      hop6Of ((selectRoute6 r6 dst t₀).getD c.gateway6) e6 dst = some nh ∧
      (r6 ≠ [] → t₀.val < s.host.last6_until.val ∧
        ∀ r ∈ r6, t₀.val < r.expires_at.val → s.host.last6_until.val ≤ r.expires_at.val)

/-- Freshness of `last6` at the current host clock when `r6 ≠ []` (established by
`Host.set_now`, `Ip.prepare`, IPv6 `Ip.wrap`, and `Stack.configure`). -/
def Last6Fresh (r6 : List routes.Route6) (s : StackDriven.IpState R MB) : Prop :=
  r6 ≠ [] → s.host.last6.2.2 ≠ none → s.host.now.val < s.host.last6_until.val

theorem IpConfiguredRouteCache.of_ipInv
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (h : IpInv (StackEffect.Tx.ipMem R MB) c e4 e6 g4 g6 s q) :
    IpConfiguredRouteCache c e6 [] [] s where
  last4_empty hne := absurd rfl hne
  last6_valid src dst nh h6 := by
    obtain ⟨hsrc, hhop⟩ := h.last6 src dst nh h6
    exact ⟨hsrc, s.host.now, le_refl _, by simpa [selectRoute6_nil] using hhop,
      fun hne => absurd rfl hne⟩

theorem IpConfiguredRouteCache.of_cleared
    {c : Config} {e6 : List Cidr6} {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB}
    (h4 : s.host.last4 = (0#u32, none)) (h6 : s.host.last6 = (0#u128, 0#u128, none)) :
    IpConfiguredRouteCache c e6 r4 r6 s where
  last4_empty _ := by rw [h4]
  last6_valid _ _ _ heq := by rw [h6] at heq; cases heq

theorem IpConfiguredRouteCache.advance_now
    {c : Config} {e6 : List Cidr6} {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB}
    (h : IpConfiguredRouteCache c e6 r4 r6 s) {now' : U64}
    (hle : s.host.now.val ≤ now'.val) :
    IpConfiguredRouteCache c e6 r4 r6 { s with host := { s.host with now := now' } } where
  last4_empty := h.last4_empty
  last6_valid src dst nh h6 := by
    obtain ⟨hsrc, t₀, ht₀, hhop, hlim⟩ := h.last6_valid src dst nh h6
    exact ⟨hsrc, t₀, le_trans ht₀ hle, hhop, hlim⟩

/-- Unified evolved post-commit IP state invariant. Retains all 40 compatible
fields of `IpConfiguredInv`, replaces static `last6` with `IpConfiguredRouteCache`,
and retains wire/MTU/TOS bounds (`owedWire`) for both legacy IPv4 and static-route
IPv6 owed ICMP frames. -/
structure IpEvolvedInv
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6)
    (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State) : Prop where
  memLaws : MemLaws (StackEffect.Tx.ipMem R MB)
  cfgEq : s.host.config = c
  cfgOk : ConfigOk c e4 e6 g4 g6
  pmax : PayloadMax c e4 e6 g4 g6 s q
  addr4 : ∃ s4, (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref s.host.v4 = ok s4 ∧
    s.host.v4_len.val ≤ s4.length ∧ s4.val.take s.host.v4_len.val = e4
  addr6 : ∃ s6, (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref s.host.v6 = ok s6 ∧
    s.host.v6_len.val ≤ s6.length ∧ s6.val.take s.host.v6_len.val = e6
  groups4Len : s.host.groups4_len.val ≤ 8
  groups4Take : s.host.groups4.val.take s.host.groups4_len.val = g4
  groups6Len : s.host.groups6_len.val ≤ 8
  groups6Take : s.host.groups6.val.take s.host.groups6_len.val = g6
  last4 : ∀ d nh, s.host.last4 = (d, some nh) →
    s.host.redirect4_set = false ∧
    ∀ src tos, src.val / 2 ^ 24 ≠ 0 → e4.any (fun e => decide (e.address = src)) = true →
      hop4For c e4 none src d tos = some nh
  last4Redir : s.host.redirect4_set = true → s.host.last4 = (0#u32, none)
  redirGateway : s.host.redirect4_set = true →
    bcastHop4 e4 c.gateway4 = false ∧ bcastHop4 e4 s.host.redirect4_gw = false
  routeCache : IpConfiguredRouteCache c e6 r4 r6 s
  reasm : ∃ reasmCfg : HostConfig,
    (∀ k, FictionetSpec.Ip.Host.timeout reasmCfg k =
      FictionetSpec.Ip.Host.timeout (hostOf c e4 e6 g4 g6) k) ∧
    ReasmInv (StackEffect.Tx.ipMem R MB) reasmCfg s.reasm q.reasm
  owed : Owes (StackEffect.Tx.ipMem R MB) s.host.icmp q.owed
  icmpCountHalf : s.host.icmp.count.val + s.host.icmp.count.val ≤ Usize.max
  icmpSizeMtu : c.mtu.val ≤ s.host.icmp.size.val
  icmpSizeMax : s.host.icmp.size.val ≤ 65535
  owedWire : ∀ f ∈ q.owed, f.bytes.length ≤ c.mtu.val ∧ f.tos = 0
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
  pmtu : Pmtu6Related (StackEffect.Tx.ipMem R MB) s.host q.pmtu6Slots c.mtu.val q.aged q.paths.paths
  pmtu4 : Pmtu4Related (StackEffect.Tx.ipMem R MB) s.host q.aged q.pmtu4
  acquiring4 : q.acquiring4 = (match s.host.acquiring4 with | .No => false | .OnLink => true)
  sixLen : s.host.six.len.val ≤ 8
  six : SixRel s.host.six e6 c.gateway6 q.six
  sixValid : ∀ e ∈ s.host.six.addresses.val.take s.host.six.len.val,
    e.«prefix».val ≤ 128 ∧ e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1
  holdNone : s.reasm.holding = s.reasm.count

theorem IpEvolvedInv.of_ipInv
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (h : IpInv (StackEffect.Tx.ipMem R MB) c e4 e6 g4 g6 s q) :
    IpEvolvedInv c e4 e6 [] [] g4 g6 s q where
  memLaws := h.memLaws; cfgEq := h.cfgEq; cfgOk := h.cfgOk; pmax := h.pmax
  addr4 := h.addr4; addr6 := h.addr6
  groups4Len := h.groups4Len; groups4Take := h.groups4Take
  groups6Len := h.groups6Len; groups6Take := h.groups6Take
  last4 := h.last4; last4Redir := h.last4Redir; redirGateway := h.redirGateway
  routeCache := IpConfiguredRouteCache.of_ipInv h
  reasm := ⟨hostOf c e4 e6 g4 g6, fun _ => rfl, h.reasm⟩
  owed := h.owed; icmpCountHalf := h.icmpCountHalf
  icmpSizeMtu := h.icmpSizeMtu; icmpSizeMax := h.icmpSizeMax
  owedWire := fun f hf => ⟨(h.owedOk f hf).1, (h.owedOk f hf).2.1⟩
  limit := h.limit; limit4 := h.limit4; limitLeNow := h.limitLeNow; nowBelowMax := h.nowBelowMax
  paths := h.paths; ident4Valid := h.ident4Valid; ident4Clock := h.ident4Clock
  ident4Deadline := h.ident4Deadline; sent4Ids := h.sent4Ids; heldNone := h.heldNone
  anyIpOff := h.anyIpOff
  routes4Len := by rw [h.routes4Empty]; decide
  routes4Take := by simp [liveRoutes4, h.routes4Empty]
  routes6Len := by rw [h.routes6Empty]; decide
  routes6Take := by simp [liveRoutes6, h.routes6Empty]
  expiry6Min := h.expiry6Min; expiry4Min := h.expiry4Min; agedLe := h.agedLe
  slotsFrozen := h.slotsFrozen; ringFrozen := h.ringFrozen; dataRoom := h.dataRoom
  reassemblyData4 := h.reassemblyData4; sound := h.sound; v4Live := h.v4Live
  pmtu := h.pmtu; pmtu4 := h.pmtu4; acquiring4 := h.acquiring4
  sixLen := h.sixLen; six := h.six; sixValid := h.sixFit.valid; holdNone := h.holdNone

theorem IpEvolvedInv.of_configuredInv
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (h : IpConfiguredInv c e4 e6 r4 r6 g4 g6 s q)
    (hrc : IpConfiguredRouteCache c e6 r4 r6 s) :
    IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q where
  memLaws := h.memLaws; cfgEq := h.cfgEq; cfgOk := h.cfgOk; pmax := h.pmax
  addr4 := h.addr4; addr6 := h.addr6
  groups4Len := h.groups4Len; groups4Take := h.groups4Take
  groups6Len := h.groups6Len; groups6Take := h.groups6Take
  last4 := h.last4; last4Redir := h.last4Redir; redirGateway := h.redirGateway
  routeCache := hrc; reasm := h.reasm; owed := h.owed
  icmpCountHalf := h.icmpCountHalf; icmpSizeMtu := h.icmpSizeMtu; icmpSizeMax := h.icmpSizeMax
  owedWire := h.owedWire; limit := h.limit; limit4 := h.limit4
  limitLeNow := h.limitLeNow; nowBelowMax := h.nowBelowMax
  paths := h.paths; ident4Valid := h.ident4Valid; ident4Clock := h.ident4Clock
  ident4Deadline := h.ident4Deadline; sent4Ids := h.sent4Ids; heldNone := h.heldNone
  anyIpOff := h.anyIpOff; routes4Len := h.routes4Len; routes4Take := h.routes4Take
  routes6Len := h.routes6Len; routes6Take := h.routes6Take
  expiry6Min := h.expiry6Min; expiry4Min := h.expiry4Min; agedLe := h.agedLe
  slotsFrozen := h.slotsFrozen; ringFrozen := h.ringFrozen; dataRoom := h.dataRoom
  reassemblyData4 := h.reassemblyData4; sound := h.sound; v4Live := h.v4Live
  pmtu := h.pmtu; pmtu4 := h.pmtu4; acquiring4 := h.acquiring4
  sixLen := h.sixLen; six := h.six; sixValid := h.sixValid; holdNone := h.holdNone

theorem IpEvolvedInv.bounds
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (h : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q) : IpLiveBounds s := by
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

theorem IpEvolvedInv.with_deferred
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (h : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q) (d : U64) :
    IpEvolvedInv c e4 e6 r4 r6 g4 g6 { s with deferred_at := d } q :=
  { h with pmax := h.pmax.frame rfl rfl rfl
           routeCache := ⟨h.routeCache.last4_empty, h.routeCache.last6_valid⟩ }

theorem IpEvolvedInv.with_retry
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (h : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (d : U64) (retry : Option (addresses.Address × layer.Retry)) :
    IpEvolvedInv c e4 e6 r4 r6 g4 g6 { s with deferred_at := d, retry := retry } q :=
  { h with pmax := h.pmax.frame rfl rfl rfl
           routeCache := ⟨h.routeCache.last4_empty, h.routeCache.last6_valid⟩ }

theorem IpEvolvedInv.with_failed_v6
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (h : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q) (tok : U64) :
    IpEvolvedInv c e4 e6 r4 r6 g4 g6 { s with failed_v6 := tok } q :=
  { h with pmax := h.pmax.frame rfl rfl rfl
           routeCache := ⟨h.routeCache.last4_empty, h.routeCache.last6_valid⟩ }

theorem IpEvolvedInv.with_now
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (h : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q) {now' : U64}
    (hle : s.host.now.val ≤ now'.val) (hlt : now'.val < U64.max) :
    IpEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := { s.host with now := now' } } q :=
  { h with
    pmax := h.pmax.frame rfl rfl rfl
    routeCache := h.routeCache.advance_now hle
    limitLeNow := le_trans h.limitLeNow hle
    nowBelowMax := hlt
    ident4Clock := h.ident4Clock.advance hle
    ident4Deadline := le_trans h.ident4Deadline (Nat.add_le_add_right hle _)
    sent4Ids := h.sent4Ids.advance hle
    agedLe := le_trans h.agedLe hle }

theorem IpEvolvedInv.lower_progress
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (h : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q) :
    ∃ s', Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress
        (StackEffect.Tx.ipMem R MB) s = ok s' ∧
      s'.host = s.host ∧ IpEvolvedInv c e4 e6 r4 r6 g4 g6 s' q := by
  rcases IpEffect.ip_lower_progress_effect (StackEffect.Tx.ipMem R MB) s with kept | cleared
  · exact ⟨s, kept, rfl, h⟩
  · exact ⟨_, cleared, rfl, h.with_retry _ _⟩

/-- Generalization of `IpLayerAge.ip_age` to `IpEvolvedInv` (zero empty-route assumption). -/
theorem IpEvolvedInv.age_step
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (h : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q) (t : Nat)
    (after : q.aged ≤ t) (by_now : t ≤ s.host.now.val) :
    ∃ keep4 keep6 qa,
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.age t keep4 keep6) qa ∧
      IpEvolvedInv c e4 e6 r4 r6 g4 g6 s qa ∧
      qa = { q with pmtu4 := qa.pmtu4, paths := { q.paths with paths := qa.paths.paths },
                    aged := t } := by
  obtain ⟨entries4, view4, cache4, floor4, times4⟩ := h.pmtu4
  obtain ⟨entries6, view6, count6, paths6, table6⟩ := h.pmtu
  let keep4 := IpLayerPmtu.keep4At entries4 t s.host.config.path_mtu_expiry_ms.1
  let keep6 := IpLayerPmtu.keep6At t s.host.config.path_mtu_expiry_ms.2
  let qa : Whole.State :=
    { q with pmtu4 := Whole.Pmtu4Cache.keep q.pmtu4 keep4
             paths := { q.paths with paths := q.paths.paths.filter keep6 }
             aged := t }
  have floor6 : 300000 ≤ s.host.config.path_mtu_expiry_ms.2.val := by
    have := h.expiry6Min; rw [← h.cfgEq] at this; exact this
  have hAged : Whole.Aged q t keep4 keep6 qa :=
    ⟨fun i hdrop hsome => IpLayerPmtu.keep4At_dropped cache4 times4 i hdrop hsome,
     fun e he hdrop => IpLayerPmtu.keep6At_dropped floor6 _ 0 e (paths6 ▸ he) hdrop, rfl⟩
  refine ⟨keep4, keep6, qa, hAged, { h with
    pmax := h.pmax.frame rfl rfl rfl
    paths := by
      obtain ⟨failed, shape, routes, redirect⟩ := h.paths
      exact ⟨failed, fun e he => shape e (List.mem_of_mem_filter he), routes, redirect⟩
    agedLe := by_now
    pmtu := ⟨entries6, view6, count6, by
      change q.paths.paths.filter keep6 = _
      rw [paths6]; exact (IpLayerPmtu.pmtuPaths_held6_age after _).symm, table6⟩
    pmtu4 := ⟨entries4, view4, by
      change IpLayerPmtu.estimates4 (Whole.Pmtu4Cache.keep q.pmtu4 keep4) = _
      rw [IpLayerPmtu.estimates4_keep, cache4]; exact (IpLayerPmtu.ipv4CacheAtN_age after _ _ _).symm,
      floor4, IpLayerPmtu.times4_later after times4⟩ }, rfl⟩

/-- Post-commit `IpEvolvedInv` builder from any prior `IpEvolvedInv` and
`IpConfiguredPostCommit` (repeated `Stack.configure` commits compose unconditionally). -/
theorem IpEvolvedInv.of_post_commit
    {before out : Stack R MB} {addrs6 : Array Cidr6 8#usize} {addrs6_len : Usize}
    {routing : Routing}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {q : Whole.State}
    (hPrev : IpEvolvedInv c e4 e6 r4 r6 g4 g6 before.ip q)
    (post : IpConfiguredPostCommit before addrs6 addrs6_len routing out)
    (hOwedOut : Owes (StackEffect.Tx.ipMem R MB) out.ip.host.icmp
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
    IpEvolvedInv c' (liveAddrs4 out.ip) [] (liveRoutes4 out.ip) (liveRoutes6 out.ip) g4 g6 out.ip q' := by
  intro c' q'
  have hAux := post.aux
  have hCfgEq : out.ip.host.config = c' := by rw [post.configEq, hPrev.cfgEq]
  have hCfg6Eq : (q'.cfg6 (hostOf c' (liveAddrs4 out.ip) [] g4 g6)).mtu6 =
      (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6 := by
    dsimp only [q', Whole.State.cfg6, HostConfig.withLinkMtu6]
    cases q.linkMtu6 <;> simp [hostOf, RfcFormIpReading.ipHostOf, c']
  have hP4View : IpLayerPmtu.Pmtu4View (StackEffect.Tx.ipMem R MB) out.ip.host out.ip.host.pmtu4.to_slice := by
    obtain ⟨entries0, view0, _, _, _⟩ := hPrev.pmtu4
    have hLenEq : out.ip.host.pmtu4.to_slice.length = entries0.length := by
      have : entries0 = before.ip.host.pmtu4.to_slice := Result.ok_injective view0.read.symm
      subst this; simp [Array.to_slice, Slice.length]
    refine ⟨rfl, by rw [hAux.pathMtuEntriesEq, hLenEq]; exact view0.fits,
      by simp [post.pmtu4Cleared.1], fun _ row hmem => by
        have hno := post.pmtu4Cleared.2 row
          (by simpa only [Array.val_to_slice] using List.mem_of_mem_take hmem)
        simp [hno, NO_PMTU4]⟩
  have hP4Count : q.pmtu4.count = out.ip.host.path_mtu_entries.1.val := by
    obtain ⟨_, _, hest, _, _⟩ := hPrev.pmtu4
    simpa [IpLayerPmtu.estimates4, IpLayerPmtu.ipv4CacheAtN, hAux.pathMtuEntriesEq] using
      congrArg Whole.Pmtu4Cache.count hest
  have hNowEq : out.ip.host.now = before.ip.host.now := hAux.stable.2.2.2.2.1
  have hMtu : c'.mtu = c.mtu := rfl
  have hPmtuExp : c'.path_mtu_expiry_ms = c.path_mtu_expiry_ms := rfl
  have hMtuLo : 576 ≤ c'.mtu.val := by rw [hMtu]; have := hPrev.cfgOk.mtu_ge; split at this <;> omega
  have hOwedWire' : ∀ f ∈ q'.owed, f.bytes.length ≤ c'.mtu.val ∧ f.tos = 0 := by
    intro f hf
    obtain ⟨a, ha, hSurv⟩ := List.mem_filterMap.mp hf
    have haW := hPrev.owedWire a ha
    by_cases hFam : a.nextHop.length = 4
    · simp only [IpLayerDropTo.revalidate_frame6, hFam, ↓reduceIte, Option.some.injEq] at hSurv
      subst hSurv; exact haW
    · by_cases hV6 : 40 ≤ a.bytes.length ∧ v6Version a.bytes = 6
      · simp only [IpLayerDropTo.revalidate_frame6, hFam, hV6, and_self, ↓reduceIte] at hSurv
        split at hSurv
        · cases hSel : hop6Of (liveGateway6 out.ip) [] ⟨BitVec.ofNat 128 (v6Dst a.bytes)⟩ with
          | none => simp [hSel] at hSurv
          | some hop =>
            simp only [hSel, Option.map_some, Option.some.injEq] at hSurv; subst hSurv; exact haW
        · cases hSurv
      · simp [IpLayerDropTo.revalidate_frame6, hFam, hV6] at hSurv
  have hSixAsNil : q'.six.assigned = [] := by
    have hAllF : ∀ e ∈ configuredOf out.ip.host.six, e.assigned = false := by
      intro e he
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
      have hmem := (List.of_mem_zip (List.of_mem_zip hp).2).1
      rw [post.sixAssignedFalse, List.mem_replicate] at hmem; exact hmem.2
    have hf1 : (configuredOf out.ip.host.six).filter (fun e => e.assigned && !e.deprecated) = [] :=
      List.filter_eq_nil_iff.mpr fun e he => by simp [hAllF e he]
    have hf2 : (configuredOf out.ip.host.six).filter (fun e => e.assigned && e.deprecated) = [] :=
      List.filter_eq_nil_iff.mpr fun e he => by simp [hAllF e he]
    simp [q', Whole.Six.assigned, hf1, hf2]
  exact {
    memLaws := hPrev.memLaws, cfgEq := hCfgEq
    cfgOk := {
      mtu_ge := by simpa using hMtuLo, mtu_le := hPrev.cfgOk.mtu_le
      hop_limit_pos := hPrev.cfgOk.hop_limit_pos
      reassembly_timeout_pos := hPrev.cfgOk.reassembly_timeout_pos
      any_ip_off := hPrev.cfgOk.any_ip_off, addrs4_ok := post.v4Ok
      addrs6_ok := fun _ hm => by cases hm
      groups4_ok := hPrev.cfgOk.groups4_ok, groups6_ok := hPrev.cfgOk.groups6_ok }
    pmax := {
      payload4 := by rw [post.payloadMax4, hPrev.cfgEq]
      payload6 := by rw [post.payloadMax6, hCfg6Eq, hPrev.pmax.mtu6_eq]
      mtu6_eq := by rw [hCfg6Eq, hAux.hostMtu6Eq]; exact hPrev.pmax.mtu6_eq
      mtu6_floor := by rw [hCfg6Eq]; exact hPrev.pmax.mtu6_floor
      mtu6_le := by rw [hCfg6Eq]; exact hPrev.pmax.mtu6_le }
    addr4 := ⟨out.ip.host.v4.to_slice, rfl, by simpa [Array.to_slice, Slice.length] using post.bounds.v4Len,
      by simp only [Array.val_to_slice, liveAddrs4]⟩
    addr6 := ⟨out.ip.host.v6.to_slice, rfl, by simpa [Array.to_slice, Slice.length] using post.bounds.v6Len,
      by simp only [Array.val_to_slice, post.v6Empty]; rfl⟩
    groups4Len := by rw [hAux.groups4LenEq]; exact hPrev.groups4Len
    groups4Take := by rw [hAux.groups4Eq, hAux.groups4LenEq]; exact hPrev.groups4Take
    groups6Len := by rw [hAux.groups6LenEq]; exact hPrev.groups6Len
    groups6Take := by rw [hAux.groups6Eq, hAux.groups6LenEq]; exact hPrev.groups6Take
    last4 := fun _ _ h => by rw [post.last4Cleared] at h; cases h
    last4Redir := fun h => by rw [post.redirect4Cleared.1] at h; cases h
    redirGateway := fun h => by rw [post.redirect4Cleared.1] at h; cases h
    routeCache := IpConfiguredRouteCache.of_cleared post.last4Cleared post.last6Cleared.1
    reasm := by
      obtain ⟨rCfg, hTo, hR⟩ := hPrev.reasm
      refine ⟨rCfg, fun k => ?_, ?_⟩
      · rw [hTo]; cases k <;> rfl
      · rw [hAux.stable.1]; exact hR
    owed := hOwedOut, icmpCountHalf := post.bounds.icmpCountHalf
    icmpSizeMtu := by rw [hAux.icmpSizeEq]; exact hPrev.icmpSizeMtu
    icmpSizeMax := by rw [hAux.icmpSizeEq]; exact hPrev.icmpSizeMax
    owedWire := hOwedWire'
    limit := by rw [hAux.limitEq]; exact hPrev.limit
    limit4 := by rw [hAux.limit4Eq]; exact hPrev.limit4
    limitLeNow := by rw [hAux.limitEq, hNowEq]; exact hPrev.limitLeNow
    nowBelowMax := by rw [hNowEq]; exact hPrev.nowBelowMax
    paths := ⟨hPrev.paths.1, hPrev.paths.2.1, (fun _ hm => by cases hm),
      (fun _ _ _ _ hr => by simp [redirOf, post.redirect4Cleared.1] at hr)⟩
    ident4Valid := by rw [hAux.ident4Eq]; exact hPrev.ident4Valid
    ident4Clock := by rw [hAux.ident4Eq, hNowEq]; exact hPrev.ident4Clock
    ident4Deadline := by rw [hAux.ident4WakeEq, hNowEq]; exact hPrev.ident4Deadline
    sent4Ids := by rw [hAux.ident4Eq, hNowEq]; exact hPrev.sent4Ids
    heldNone := hPrev.heldNone, anyIpOff := hPrev.anyIpOff
    routes4Len := post.bounds.routes4Len, routes4Take := rfl
    routes6Len := post.bounds.routes6Len, routes6Take := rfl
    expiry6Min := hPrev.expiry6Min, expiry4Min := hPrev.expiry4Min
    agedLe := by rw [hNowEq]; exact hPrev.agedLe
    slotsFrozen := by rw [hAux.stable.1]; exact hPrev.slotsFrozen
    ringFrozen := by rw [hAux.icmpCountEq]; exact hPrev.ringFrozen
    dataRoom := by rw [hAux.stable.1]; exact hPrev.dataRoom
    reassemblyData4 := by rw [hAux.stable.1]; exact hPrev.reassemblyData4
    sound := hPrev.sound, v4Live := hPrev.v4Live
    pmtu := by
      obtain ⟨e6s, v6, hcnt, hpth, hok⟩ := hPrev.pmtu
      exact ⟨e6s, ⟨by rw [hAux.pmtu6Eq]; exact v6.read,
          by rw [hAux.pathMtuEntriesEq]; exact v6.fits,
          by rw [hAux.hasPmtu6Eq, hAux.pathMtuEntriesEq]; exact v6.empty⟩,
        by rw [hAux.pathMtuEntriesEq]; exact hcnt,
        by rw [hCfgEq, hPmtuExp, ← hPrev.cfgEq]; exact hpth, hok⟩
    pmtu4 := by
      refine ⟨out.ip.host.pmtu4.to_slice, hP4View, ?_, fun row hmem => by
          have hno := post.pmtu4Cleared.2 row (by simpa only [Array.val_to_slice] using hmem)
          simp [hno, NO_PMTU4],
        IpLayerPmtu.times4_of_unlearned (fun row hmem => by
          have hno := post.pmtu4Cleared.2 row (by simpa only [Array.val_to_slice] using hmem)
          simp [hno, NO_PMTU4])⟩
      dsimp only [q', IpLayerPmtu.estimates4, IpLayerPmtu.ipv4CacheAtN]; rw [hP4Count]
      congr 1 <;> (funext idx; cases hg : (out.ip.host.pmtu4.to_slice.val.take out.ip.host.path_mtu_entries.1.val)[idx]? with
        | none => rfl
        | some row =>
          have hno := post.pmtu4Cleared.2 row
            (by simpa only [Array.val_to_slice] using List.mem_of_mem_take (List.mem_of_getElem? hg))
          simp [hno, NO_PMTU4])
    acquiring4 := by rw [hAux.stable.2.2.2.2.2]; exact hPrev.acquiring4
    sixLen := post.bounds.sixLen
    six := {
      configured := rfl, held := rfl, held_assigned := hSixAsNil.symm
      gateway := rfl, router := rfl, default := IpLayerReconfig.gatewayOf_eq out.ip.host.six }
    sixValid := post.sixValid
    holdNone := by rw [hAux.stable.1]; exact hPrev.holdNone }

end EvolvedInvariant

#print axioms IpConfiguredRouteCache.of_ipInv
#print axioms IpConfiguredRouteCache.of_cleared
#print axioms IpConfiguredRouteCache.advance_now
#print axioms IpEvolvedInv.of_ipInv
#print axioms IpEvolvedInv.of_configuredInv
#print axioms IpEvolvedInv.bounds
#print axioms IpEvolvedInv.with_now
#print axioms IpEvolvedInv.lower_progress
#print axioms IpEvolvedInv.age_step
#print axioms IpEvolvedInv.of_post_commit

end StackGlue.Poll
