import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedRuns
import StackProofs.Top.Glue.PollEntryIpTimes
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

/-- Unified evolved post-commit IP state invariant. Retains the fields of
`IpConfiguredInv`, replaces static `last6` with `IpConfiguredRouteCache`,
and retains wire/MTU/TOS bounds (`owedWire`) for both legacy IPv4 and static-route
IPv6 owed ICMP frames. -/
structure IpEvolvedInv
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6)
    (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State) (times : IpTimes := .steady c) : Prop where
  memLaws : MemLaws (StackEffect.Tx.ipMem R MB)
  stored : s.host.config = { c with reassembly_timeout_ms := times.stored }
  within : times.Within c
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
  redirGateway : s.host.redirect4_set = true → bcastHop4 e4 s.host.redirect4_gw = false
  routeCache : IpConfiguredRouteCache c e6 r4 r6 s
  slots : times.Slots (StackEffect.Tx.ipMem R MB) s.reasm q.reasm
  owed : Owes (StackEffect.Tx.ipMem R MB) s.host.icmp q.owed
  icmpCountHalf : s.host.icmp.count.val + s.host.icmp.count.val ≤ Usize.max
  icmpSizeMtu : c.mtu.val ≤ s.host.icmp.size.val
  icmpSizeMax : s.host.icmp.size.val ≤ 65535
  owedWire : ∀ f ∈ q.owed, f.bytes.length ≤ c.mtu.val ∧ f.tos = 0
  limit : LimitInv s.host.limit q.errors6
  limit4 : s.host.limit4.tokens.val ≤ 10
  limitLeNow : s.host.limit.last.val ≤ s.host.now.val
  nowBelowMax : s.host.now.val < U64.max
  paths : ConfiguredPaths c (redirOf s.host) q.paths
  ident4Valid : IpLayerId4.Valid s.host.ident4
  ident4Clock : IpLayerId4.TableAt s.host.ident4 s.host.now.val (hostOf c e4 e6 g4 g6).mdl times.longestHold
  ident4Deadline : s.host.ident4_wake.val ≤ s.host.now.val + times.longestHold
  sent4Ids : Ipv4IdHistory (hostOf c e4 e6 g4 g6).mdl s.host.now.val
    (IpLayerId4.windows s.host.ident4) q.sent4
  heldNone : q.held = none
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
  six : ConfiguredSix s.host.six e6 c.gateway6 (min 4 s.host.address_limits.2.val) q.six
  sixValid : ∀ e ∈ s.host.six.addresses.val.take s.host.six.len.val,
    e.«prefix».val ≤ 128 ∧ e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1
  holdNone : s.reasm.holding = s.reasm.count

/-- A table under the configured timeouts, for a host whose timeout was never set. -/
theorem IpTimes.Slots.ofConfigured {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32}
    {g6 : List U128} {s : StackDriven.IpState R MB} {qr : List (Key × Reassembly)}
    (h : ∃ reasmCfg : HostConfig, (∀ k, FictionetSpec.Ip.Host.timeout reasmCfg k =
      FictionetSpec.Ip.Host.timeout (hostOf c e4 e6 g4 g6) k) ∧ ReasmInv (StackEffect.Tx.ipMem R MB) reasmCfg s.reasm qr) :
    (IpTimes.steady c).Slots (StackEffect.Tx.ipMem R MB) s.reasm qr := by
  obtain ⟨cfg, same, inv⟩ := h
  exact .steady (fun k => (same k).trans (by cases k <;> rfl)) inv

/-- With no setter call the configuration stored is the one named. -/
theorem IpEvolvedInv.cfgEq {c e4 e6 r4 r6 g4 g6 s q}
    (h : IpEvolvedInv (R := R) (MB := MB) c e4 e6 r4 r6 g4 g6 s q) : s.host.config = c := h.stored

theorem IpEvolvedInv.mtuEq {times : IpTimes} {c e4 e6 r4 r6 g4 g6 s q}
    (h : IpEvolvedInv (times := times) (R := R) (MB := MB) c e4 e6 r4 r6 g4 g6 s q) :
    s.host.config.mtu = c.mtu := by rw [h.stored]

theorem IpEvolvedInv.expiryEq {times : IpTimes} {c e4 e6 r4 r6 g4 g6 s q}
    (h : IpEvolvedInv (times := times) (R := R) (MB := MB) c e4 e6 r4 r6 g4 g6 s q) :
    s.host.config.path_mtu_expiry_ms = c.path_mtu_expiry_ms := by rw [h.stored]

/-- With no setter call the slots are the table under the configured timeouts. -/
theorem IpEvolvedInv.reasm {c e4 e6 r4 r6 g4 g6 s q}
    (h : IpEvolvedInv (R := R) (MB := MB) c e4 e6 r4 r6 g4 g6 s q) :
    ∃ reasmCfg : HostConfig, (∀ k, FictionetSpec.Ip.Host.timeout reasmCfg k =
      FictionetSpec.Ip.Host.timeout (hostOf c e4 e6 g4 g6) k) ∧
      ReasmInv (StackEffect.Tx.ipMem R MB) reasmCfg s.reasm q.reasm := by
  obtain ⟨cfg, same, inv⟩ := IpTimes.slots_steady.mp h.slots
  exact ⟨cfg, fun k => (same k).trans (by cases k <;> rfl), inv⟩

private theorem ipInv_six_fits
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (h : IpInv (StackEffect.Tx.ipMem R MB) c e4 e6 g4 g6 s q) :
    e6.length ≤ min 4 s.host.address_limits.2.val := by
  have names := congrArg List.length (h.six.held.symm.trans (h.six.held_assigned.trans
    (IpLayerReconfig.assigned_configuredOf s.host.six q.six h.six.configured)))
  have few := IpLayerSix.assignedFrom_length_le s.host.six h.sixLen
  have places := h.sixFit.arena s.host.v6.to_slice rfl
  have room := h.sixFit.limit
  have four : s.host.v6.to_slice.length = 4 := by simp [Array.to_slice, Slice.length]
  simp only [List.length_map, IpLayerSix.assignedFrom, List.length_append] at names
  omega

theorem IpEvolvedInv.of_ipInv
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (h : IpInv (StackEffect.Tx.ipMem R MB) c e4 e6 g4 g6 s q) :
    IpEvolvedInv c e4 e6 [] [] g4 g6 s q where
  memLaws := h.memLaws; within := IpTimes.within_steady _; stored := h.cfgEq; cfgOk := h.cfgOk; pmax := h.pmax
  addr4 := h.addr4; addr6 := h.addr6
  groups4Len := h.groups4Len; groups4Take := h.groups4Take
  groups6Len := h.groups6Len; groups6Take := h.groups6Take
  last4 := h.last4; last4Redir := h.last4Redir; redirGateway := fun set => (h.redirGateway set).2
  routeCache := IpConfiguredRouteCache.of_ipInv h
  slots := .ofConfigured ⟨hostOf c e4 e6 g4 g6, fun _ => rfl, h.reasm⟩
  owed := h.owed; icmpCountHalf := h.icmpCountHalf
  icmpSizeMtu := h.icmpSizeMtu; icmpSizeMax := h.icmpSizeMax
  owedWire := fun f hf => ⟨(h.owedOk f hf).1, (h.owedOk f hf).2.1⟩
  limit := h.limit; limit4 := h.limit4; limitLeNow := h.limitLeNow; nowBelowMax := h.nowBelowMax
  paths := .of_pathsInv h.paths; ident4Valid := h.ident4Valid; ident4Clock := h.ident4Clock
  ident4Deadline := h.ident4Deadline; sent4Ids := h.sent4Ids; heldNone := h.heldNone
  routes4Len := by rw [h.routes4Empty]; decide
  routes4Take := by simp [liveRoutes4, h.routes4Empty]
  routes6Len := by rw [h.routes6Empty]; decide
  routes6Take := by simp [liveRoutes6, h.routes6Empty]
  expiry6Min := h.expiry6Min; expiry4Min := h.expiry4Min; agedLe := h.agedLe
  slotsFrozen := h.slotsFrozen; ringFrozen := h.ringFrozen; dataRoom := h.dataRoom
  reassemblyData4 := h.reassemblyData4; sound := h.sound; v4Live := h.v4Live
  pmtu := h.pmtu; pmtu4 := h.pmtu4; acquiring4 := h.acquiring4
  sixLen := h.sixLen; six := .of_sixRel_held h.six (ipInv_six_fits h); sixValid := h.sixFit.valid; holdNone := h.holdNone

theorem IpEvolvedInv.bounds {times : IpTimes}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (h : IpEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s q) : IpLiveBounds s := by
  have hv4 : s.host.v4_len.val ≤ 4 := by
    obtain ⟨s4, hs4, hle, _⟩ := h.addr4
    have : s4 = s.host.v4.to_slice := Result.ok_injective hs4.symm
    subst this; simpa [Array.to_slice, Slice.length] using hle
  have hv6 : s.host.v6_len.val ≤ 4 := by
    obtain ⟨s6, hs6, hle, _⟩ := h.addr6
    have : s6 = s.host.v6.to_slice := Result.ok_injective hs6.symm
    subst this; simpa [Array.to_slice, Slice.length] using hle
  have hMtuLo : 576 ≤ s.host.config.mtu.val := by
    rw [h.mtuEq]; have := h.cfgOk.mtu_ge; split at this <;> omega
  have hMtuHi : s.host.config.mtu.val ≤ 65535 := by rw [h.mtuEq]; exact h.cfgOk.mtu_le
  have hMtu6Lo : 576 ≤ IpLayerPmtu.hostMtu6 s.host := by
    rw [← h.pmax.mtu6_eq]; have := h.pmax.mtu6_floor; rw [h.mtuEq] at hMtuLo; omega
  have hMtu6Hi : IpLayerPmtu.hostMtu6 s.host ≤ 65535 := by
    rw [← h.pmax.mtu6_eq]; have := h.pmax.mtu6_le; rw [h.mtuEq] at hMtuHi; omega
  exact ⟨h.memLaws, hv4, hv6, h.routes4Len, h.routes6Len, h.sixLen,
    hMtuLo, hMtuHi, hMtu6Lo, hMtu6Hi, h.icmpCountHalf⟩

theorem IpEvolvedInv.with_deferred {times : IpTimes}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (h : IpEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s q) (d : U64) :
    IpEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 { s with deferred_at := d } q :=
  { h with pmax := h.pmax.frame rfl rfl rfl
           routeCache := ⟨h.routeCache.last4_empty, h.routeCache.last6_valid⟩ }

theorem IpEvolvedInv.with_retry {times : IpTimes}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (h : IpEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s q)
    (d : U64) (retry : Option (addresses.Address × layer.Retry)) :
    IpEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 { s with deferred_at := d, retry := retry } q :=
  { h with pmax := h.pmax.frame rfl rfl rfl
           routeCache := ⟨h.routeCache.last4_empty, h.routeCache.last6_valid⟩ }

theorem IpEvolvedInv.with_failed_v6 {times : IpTimes}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (h : IpEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s q) (tok : U64) :
    IpEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 { s with failed_v6 := tok } q :=
  { h with pmax := h.pmax.frame rfl rfl rfl
           routeCache := ⟨h.routeCache.last4_empty, h.routeCache.last6_valid⟩ }

theorem IpEvolvedInv.with_now {times : IpTimes}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (h : IpEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s q) {now' : U64}
    (hle : s.host.now.val ≤ now'.val) (hlt : now'.val < U64.max) :
    IpEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 { s with host := { s.host with now := now' } } q :=
  { h with
    pmax := h.pmax.frame rfl rfl rfl
    routeCache := h.routeCache.advance_now hle
    limitLeNow := le_trans h.limitLeNow hle
    nowBelowMax := hlt
    ident4Clock := h.ident4Clock.advance hle
    ident4Deadline := le_trans h.ident4Deadline (Nat.add_le_add_right hle _)
    sent4Ids := h.sent4Ids.advance hle
    agedLe := le_trans h.agedLe hle }

theorem IpEvolvedInv.lower_progress {times : IpTimes}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (h : IpEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s q) :
    ∃ s', Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.lower_progress
        (StackEffect.Tx.ipMem R MB) s = ok s' ∧
      s'.host = s.host ∧ IpEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s' q := by
  rcases IpEffect.ip_lower_progress_effect (StackEffect.Tx.ipMem R MB) s with kept | cleared
  · exact ⟨s, kept, rfl, h⟩
  · exact ⟨_, cleared, rfl, h.with_retry _ _⟩

/-- Generalization of `IpLayerAge.ip_age` to `IpEvolvedInv` (zero empty-route assumption). -/
theorem IpEvolvedInv.age_step {times : IpTimes}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (h : IpEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s q) (t : Nat)
    (after : q.aged ≤ t) (by_now : t ≤ s.host.now.val) :
    ∃ keep4 keep6 qa,
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.age t keep4 keep6) qa ∧
      IpEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s qa ∧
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
    have := h.expiry6Min; rw [← h.expiryEq] at this; exact this
  have hAged : Whole.Aged q t keep4 keep6 qa :=
    ⟨fun i hdrop hsome => IpLayerPmtu.keep4At_dropped cache4 times4 i hdrop hsome,
     fun e he hdrop => IpLayerPmtu.keep6At_dropped floor6 _ 0 e (paths6 ▸ he) hdrop, rfl⟩
  refine ⟨keep4, keep6, qa, hAged, { h with
    pmax := h.pmax.frame rfl rfl rfl
    paths := by
      obtain ⟨failed, shape, entries6, entries4, inForce⟩ := h.paths
      exact ⟨failed, fun e he => shape e (List.mem_of_mem_filter he), entries6, entries4, inForce⟩
    agedLe := by_now
    pmtu := ⟨entries6, view6, count6, by
      change q.paths.paths.filter keep6 = _
      rw [paths6]; exact (IpLayerPmtu.pmtuPaths_held6_age after _).symm, table6⟩
    pmtu4 := ⟨entries4, view4, by
      change IpLayerPmtu.estimates4 (Whole.Pmtu4Cache.keep q.pmtu4 keep4) = _
      rw [IpLayerPmtu.estimates4_keep, cache4]; exact (IpLayerPmtu.ipv4CacheAtN_age after _ _ _).symm,
      floor4, IpLayerPmtu.times4_later after times4⟩ }, rfl⟩

end EvolvedInvariant

#print axioms IpConfiguredRouteCache.of_ipInv
#print axioms IpConfiguredRouteCache.of_cleared
#print axioms IpConfiguredRouteCache.advance_now
#print axioms IpEvolvedInv.of_ipInv
#print axioms IpEvolvedInv.bounds
#print axioms IpEvolvedInv.with_now
#print axioms IpEvolvedInv.lower_progress
#print axioms IpEvolvedInv.age_step

end StackGlue.Poll
