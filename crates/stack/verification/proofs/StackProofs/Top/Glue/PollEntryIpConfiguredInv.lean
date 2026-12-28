import StackProofs.Top.Glue.PollEntryIpConfiguredOwedKept
import IpLayer.Lemmas.Reconfig.Inv

/-! The invariant after a configuration (`IpConfiguredInv`) and its control relation (`IpConfiguredControlAt`). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open IpLayerSix (addsSix reportedSix installedSix)

set_option autoImplicit false

namespace StackGlue.Poll

section EvolvedInvariant

variable {R MB : Usize}

/-- The three `SixFit` bounds not enforced by `Stack.configure` itself (which
clips `addrs6_len` to `IFACE_MAX_ADDR_COUNT = 8`, whereas `Host.v6` has 4 slots
and IPv6 activation requires `mtu ≥ 1280`). `SixFit.valid` holds unconditionally
from `Stack.configure`'s `Ip.addrs_valid` check. -/
structure SixFitBounds (ip : StackDriven.IpState R MB) : Prop where
  limit : ip.host.six.len.val ≤ ip.host.address_limits.2.val
  arena : ip.host.six.len.val ≤ 4
  mtu : ip.host.six.len.val ≠ 0 → 1280 ≤ ip.host.config.mtu.val

private theorem assigned_count_le (six : Configured6) (small : six.len.val ≤ 8) :
    (IpLayerSix.assignedFrom six 0).length ≤ six.len.val := by
  rw [IpLayerSix.assignedFrom, List.length_append]
  exact IpLayerSix.assignedFrom_length_le six small

/-- The table and the addresses held of `SixRel` are those of `ConfiguredSix` when there
is a place for every configured address. -/
theorem ConfiguredSix.of_sixRel {six : Configured6} {e6 : Addresses6} {gateway6 : U128} {room : Nat}
    {v : Whole.Six} (h : SixRel six e6 gateway6 v) (small : six.len.val ≤ 8) (fits : six.len.val ≤ room) :
    ConfiguredSix six e6 gateway6 room v where
  configured := h.configured; networks := h.networks; held := h.held; gateway := h.gateway; router := h.router
  default := h.default
  held_assigned := by
    rw [List.take_of_length_le, h.held_assigned]
    rw [IpLayerReconfig.assigned_configuredOf six v h.configured, List.length_map]
    exact (assigned_count_le six small).trans fits

theorem ConfiguredSix.to_sixRel {six : Configured6} {e6 : Addresses6} {gateway6 : U128} {room : Nat}
    {v : Whole.Six} (h : ConfiguredSix six e6 gateway6 room v) (small : six.len.val ≤ 8)
    (fits : six.len.val ≤ room) : SixRel six e6 gateway6 v where
  configured := h.configured; networks := h.networks; held := h.held; gateway := h.gateway; router := h.router
  default := h.default
  held_assigned := by
    rw [h.held_assigned, List.take_of_length_le]
    rw [IpLayerReconfig.assigned_configuredOf six v h.configured, List.length_map]
    exact (assigned_count_le six small).trans fits

/-- Smallest evolved state invariant for post-commit IP states. Keeps the
compatible fields of `IpInv` verbatim and relaxes only the field groups
incompatible with native `Stack.configure`:
1. `routes4Len`/`routes4Take` and `routes6Len`/`routes6Take` replace `routes4Empty`/`routes6Empty`;
2. `sixValid` holds unconditionally while `SixFitBounds` is factored out;
3. `owedWire` and `owedOk6` retain live IPv4 and IPv6 owed ICMP frames in `Owes`
   while certifying `OwedFrameOk` for all surviving IPv6 frames;
4. `reasm` retains live IPv4 and IPv6 reassembly storage, each slot with its own deadline,
   without requiring old IPv4 reassembly destinations to match replaced IPv4 addresses;
5. `paths` and `redirGateway` name the router in whose place a Redirect stands, which is that
   of a static route or the default one;
6. `six` says IP holds the addresses reported unique, as many as it has places for;
7. `owedOk6` asks for a first hop only while no static IPv6 route is installed. -/
structure IpConfiguredInv
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (r4 : List routes.Route4) (r6 : List routes.Route6)
    (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State) : Prop where
  memLaws : MemLaws (StackEffect.Tx.ipMem R MB)
  cfgEq : s.host.config = c
  /-- The RFC state's loopback setting is the configuration's. -/
  loopback : q.loopback = c.loopback
  /-- The RFC state's IPv4 default gateway is the configuration's. -/
  gateway4 : q.gateway4 = RfcFormIpReading.ipGateway4 c.gateway4
  /-- The RFC state's IPv4 reassembly timeout is the configuration's. -/
  timeout4 : q.timeout4 = c.reassembly_timeout_ms.val
  /-- The IPv4 reassembly timeout is at most half the clock range (`Ip::build` and
  `Ip::set_reassembly_timeout_ms` refuse more). -/
  timeoutHalf : c.reassembly_timeout_ms.val ≤ U64.max / 2
  cfgOk : ConfigOk c e4 e6 g4 g6
  pmax : PayloadMax c e4 e6 g4 g6 s q
  addr4 : ∃ s4, (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref s.host.v4 = ok s4 ∧
    s.host.v4_len.val ≤ s4.length ∧ s4.val.take s.host.v4_len.val = e4
  addr6 : ∃ s6, (StackEffect.Tx.ipMem R MB).coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref s.host.v6 = ok s6 ∧
    s.host.v6_len.val ≤ s6.length ∧ s6.val.take s.host.v6_len.val = e6.held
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
    RoutedRedirect c e4 r4 s.host.redirect4_src s.host.redirect4_dst s.host.redirect4_gw s.host.redirect4_router
  last6 : ∀ src dst nh, s.host.last6 = (src, dst, some nh) →
    e6.held.any (fun e => decide (e.address = src)) = true ∧ hop6Of c.gateway6 e6 dst = some nh
  /-- The native slots are the open reassemblies, each with its own deadline and timeout. The
  host they are read under may be an earlier one: an IPv4 reassembly stays open when its
  destination is no longer an address of the host. -/
  reasm : ∃ cfg : HostConfig, ReasmInv (StackEffect.Tx.ipMem R MB) cfg s.reasm q.reasm
  owed : Owes (StackEffect.Tx.ipMem R MB) s.host.icmp q.owed
  icmpCountHalf : s.host.icmp.count.val + s.host.icmp.count.val ≤ Usize.max
  icmpSizeMtu : c.mtu.val ≤ s.host.icmp.size.val
  icmpSizeMax : s.host.icmp.size.val ≤ 65535
  owedWire : ∀ f ∈ q.owed, f.bytes.length ≤ c.mtu.val ∧ f.tos = 0 ∧ (byteAt f.bytes 0 / 16 = 4 → IpLayerSend.OwedHeader4 f.bytes)
  owedOk6 : r6 = [] → ∀ f ∈ q.owed, f.nextHop.length ≠ 4 →
    OwedFrameOk c e4 e6 g4 g6 (redirOf s.host) f
  limit : LimitInv s.host.limit q.errors6
  limit4 : s.host.limit4.tokens.val ≤ 10
  limitLeNow : s.host.limit.last.val ≤ s.host.now.val
  nowBelowMax : s.host.now.val < U64.max
  paths : RoutedPaths c (redirOf s.host) s.host.redirect4_router q.paths
  ident4Key : s.host.ident4.key = EndpointsProofs.foldKey c.ipv4_id_key
  sent4Ids : Ipv4IdCountedHistory U64.max (EndpointsProofs.ipv4IdCounter s.host.ident4.key 64) s.host.now.val
    (IpLayerId4.counters s.host.ident4) q.sent4
  heldNone : q.held = none
  anyIpOff : c.any_ip = false
  routes4Len : s.host.routes4_len.val ≤ 8
  routes4Take : triedRoutes4 s = r4
  routes6Len : s.host.routes6_len.val ≤ 8
  routes6Take : triedRoutes6 s = r6
  expiry6Min : 300000 ≤ c.path_mtu_expiry_ms.2.val
  expiry4Min : 600000 ≤ c.path_mtu_expiry_ms.1.val
  agedLe : q.aged ≤ s.host.now.val
  slotsFrozen : q.slots = s.reasm.count.val
  ringFrozen : q.ring = s.host.icmp.count.val
  dataRoom : FictionetSpec.Ip.Host.limit4 (hostOf c e4 e6 g4 g6) ≤ s.reasm.data_max.val + 20 ∧
    (1280 ≤ c.mtu.val → 1460 ≤ s.reasm.data_max.val)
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

/-- Every frozen `IpInv` embeds directly into `IpConfiguredInv` with empty static routes. -/
theorem IpConfiguredInv.of_ipInv
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (h : IpInv (StackEffect.Tx.ipMem R MB) c e4 e6 g4 g6 s q)
    (off : c.any_ip = false) :
    IpConfiguredInv c e4 e6 [] [] g4 g6 s q :=
  have routed := RoutedInv.of_ipInv h
  { h with
    redirGateway := routed.redirGateway
    anyIpOff := off
    reasm := ⟨_, h.reasm⟩
    owedWire := fun f hf => ⟨(h.owedOk f hf).1, (h.owedOk f hf).2.1, (h.owedOk f hf).header4⟩
    owedOk6 := fun _ f hf _ => h.owedOk f hf
    paths := routed.paths
    routes4Len := by rw [h.routes4Empty]; decide
    routes4Take := by simp [triedRoutes4, liveRoutes4, h.routes4Empty, triedOrder_nil]
    routes6Len := by rw [h.routes6Empty]; decide
    routes6Take := by simp [triedRoutes6, liveRoutes6, h.routes6Empty, triedOrder_nil]
    sixValid := h.sixFit.valid
    six := .of_sixRel h.six h.sixLen (Nat.le_min.mpr
      ⟨by simpa [Array.to_slice, Slice.length] using h.sixFit.arena s.host.v6.to_slice rfl, h.sixFit.limit⟩) }

/-- Extract `IpLiveBounds` from `IpConfiguredInv`. -/
theorem IpConfiguredInv.bounds
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (h : IpConfiguredInv c e4 e6 r4 r6 g4 g6 s q) : IpLiveBounds s := by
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

/-- Effective post-commit IP control relation: retains exact `IpConfigRel` /
`Kept (ipConfigRfc ...)` reading history together with the evolved post-commit
invariant `IpConfiguredInv`, `ReasmV6Inv`, and aligned clock/aging. -/
structure IpConfiguredControlAt (hosts : Whole.Hosts) (ctor : Whole.State → Prop)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (r4 : List routes.Route4) (r6 : List routes.Route6)
    (g4 : List U32) (g6 : List U128)
    (ip : StackDriven.IpState R MB) (g₂ : List IpConfigEv) (h₂ : List IpControlEv)
    (q : Whole.State) : Prop where
  rel : IpConfigRel hosts ctor ip g₂ h₂
  inv : IpConfiguredInv c e4 e6 r4 r6 g4 g6 ip q
  entries : ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm
  clock : ip.host.now.val = (Whole.wholeAnyIds4 hosts ipChoices).latest (ipConfigHostLog g₂)
  aged : q.aged = ip.host.now.val

end EvolvedInvariant

variable {R MB : Usize}

#print axioms IpConfiguredInv.of_ipInv
#print axioms IpConfiguredInv.bounds
end StackGlue.Poll
