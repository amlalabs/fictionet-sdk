import StackProofs.Top.Glue.PollEntryIpNativeMinMtu
import StackProofs.Top.Glue.PollStaticRouteCacheIsolation
import IpLayer.Lemmas.Host.StaticRouteSelection
import StackProofs.Top.Glue.PollAnyIpSender4First
import IpLayer.Top.Routed.PathsHop

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerHost IpLayerWire IpLayerTop FictionetSpec.Ip FictionetSpec.Ip.Host
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- Under the native invariant, the exact IPv4 table-scan return satisfies
longest-prefix routing at the clock and destination passed to the scan.
The next-hop operation uses that same selection with Redirect precedence. -/
theorem ipNative_next_hop4_at_exact_static_lookup
    {s : StackDriven.IpState R MB} {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {q : Whole.State} {now : U64} {src dst : U32} {tos : U8} {selected hop : Option U32}
    (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (table : routes.lookup4 s.host.routes4.to_slice s.host.routes4_len s.host.default4 dst now = ok selected)
    (lookup : Host.next_hop4_for_at (ipMem R MB) s.host src dst tos now = ok hop) :
    LongestPrefixRoute4 (r4.map toSpecRoute4) dst.bv now.val (selected.map UScalar.bv) ∧
      hop = if (ipAdmissionView s.host).takes4 src && takenDirect4 e4 src dst then some dst
        else hop4WithStatic c e4 (redirOf s.host) selected src dst tos := by
  obtain ⟨addrs, read, bound, entries⟩ := inv.addr4
  obtain ⟨gateway, actualTable, longest, spec⟩ := next_hop4_for_at_static_taken_spec
    (ipMem R MB) s.host addrs s.host.routes4.to_slice read bound rfl src dst tos now
    (inv.sender_reads.1.takes4_run src)
  obtain rfl := Library.ok_inj (actualTable.symm.trans table)
  rw [Array.val_to_slice] at longest
  replace longest := longest4_tried (ip := s) longest
  rw [inv.routes4Take] at longest
  obtain ⟨result, ran, hopEq⟩ := ok_of_spec spec
  obtain rfl := Library.ok_inj (ran.symm.trans lookup)
  rw [inv.cfgEq, entries] at hopEq
  exact ⟨longest, hopEq⟩

private theorem redirect4_other_key {redir : Option (U32 × U32 × U8 × U32)} {src dst : U32} {tos : U8}
    (miss : ∀ rs rd rt rg, redir = some (rs, rd, rt, rg) → ¬ (rs = src ∧ rd = dst ∧ rt = tos)) :
    ∀ entry, activeRedirect redir = some entry →
      entry.key ≠ ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ := by
  intro entry redirect same
  cases state : redir with
  | none => simp [activeRedirect, state] at redirect
  | some fields =>
    obtain ⟨rs, rd, rt, rg⟩ := fields
    simp only [activeRedirect, state, Option.map_some, Option.some.injEq] at redirect
    rw [← redirect] at same
    exact miss rs rd rt rg state
      ⟨UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) (congrArg PathKey.source same)),
       UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) (congrArg PathKey.destination same)),
       UScalar.eq_of_val_eq (congrArg PathKey.tos same)⟩

private theorem static_route4_firstHop_of_choice
    {s : StackDriven.IpState R MB} {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {q : Whole.State} {src dst gateway hop : U32} {tos : U8}
    (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (hopEq : some hop = hop4WithStatic c e4 (redirOf s.host) (some gateway) src dst tos)
    (remote : direct4 (hostOf c e4 e6 g4 g6) (natBytes 4 src.val) (natBytes 4 dst.val) = false)
    (miss : ∀ rs rd rt rg, redirOf s.host = some (rs, rd, rt, rg) → ¬ (rs = src ∧ rd = dst ∧ rt = tos)) :
    let cfg := hostConfigWithStatic (hostOf c e4 e6 g4 g6) (some gateway) none
    let k : PathKey := ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩
    hop = gateway ∧ FirstHop cfg (staticRoutePathView q.paths (redirOf s.host) false) k
      (natBytes 4 hop.val) := by
  have remote4 : direct4 (hostOf c e4 ⟨[], []⟩ [] []) (natBytes 4 src.val) (natBytes 4 dst.val) = false :=
    (direct4_indep c e4 e6 g4 g6 _ _).symm.trans remote
  rw [hop4WithStatic_of_remote_of_redirect_miss remote4 miss, gatewayHop4] at hopEq
  have legalGateway : bcastHop4 e4 gateway = false := by
    cases bcast : bcastHop4 e4 gateway with
    | false => rfl
    | true => simp [bcast] at hopEq
  simp only [legalGateway, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hopEq
  let cfg := hostConfigWithStatic (hostOf c e4 e6 g4 g6) (some gateway) none
  let k : PathKey := ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩
  have noRedirect := redirect4_other_key miss
  have cfgRemote : direct cfg k.ipv6 k.source k.destination = false := remote
  have legal : LinkBroadcastLegal cfg k (natBytes 4 gateway.val) :=
    legal_of_not_bcastHop4 c e4 e6 g4 g6 k rfl gateway legalGateway
  have choice := (staticRoutePathView_firstHop_iff inv.paths (cfg := cfg) (k := k)
    (router := natBytes 4 gateway.val) (hop := natBytes 4 gateway.val)
    noRedirect cfgRemote rfl).mpr ⟨rfl, legal⟩
  exact ⟨hopEq, by simpa only [hopEq] using choice⟩

/-- The native next-hop choice supplies a first hop in the provisional path
view, preserving on-link and Redirect precedence for every table selection. -/
theorem ipNative_route4_firstHop_of_choice
    {s : StackDriven.IpState R MB} {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {q : Whole.State} {src dst hop : U32} {tos : U8} {selected : Option U32}
    (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (choice : some hop = hop4WithStatic c e4 (redirOf s.host) selected src dst tos) :
    let cfg := hostConfigWithStatic (hostOf c e4 e6 g4 g6) selected none
    let k : PathKey := ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩
    FirstHop cfg (staticRoutePathView q.paths (redirOf s.host) false) k (natBytes 4 hop.val) := by
  let k : PathKey := ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩
  let view := staticRoutePathView q.paths (redirOf s.host) false
  have valid := staticRoutePathView_pathsInv false inv.paths
  cases selected with
  | none =>
      change some hop = hop4For c e4 (redirOf s.host) src dst tos at choice
      have first := RoutedPaths.firstHop4_of c e4 e6 g4 g6 (redirOf s.host) view valid src dst tos
      rw [← choice] at first
      exact first.1
  | some gateway =>
      let cfg := hostConfigWithStatic (hostOf c e4 e6 g4 g6) (some gateway) none
      have directEq : direct cfg k.ipv6 k.source k.destination =
          direct4 (hostOf c e4 ⟨[], []⟩ [] []) (natBytes 4 src.val) (natBytes 4 dst.val) :=
        direct4_indep c e4 e6 g4 g6 _ _
      cases localDelivery : direct4 (hostOf c e4 ⟨[], []⟩ [] []) (natBytes 4 src.val) (natBytes 4 dst.val) with
      | true =>
          have hopEq : hop = dst := by simpa [hop4WithStatic, localDelivery] using choice
          exact hopEq.symm ▸ FirstHop.onLink (directEq.trans localDelivery)
      | false =>
          by_cases matching : ∃ redirect, redirOf s.host = some (src, dst, tos, redirect)
          · obtain ⟨redirect, found⟩ := matching
            have hopFromRedirect : some hop = gatewayHop4 e4 redirect := by
              simpa [hop4WithStatic, localDelivery, found] using choice
            have nonBroadcast : bcastHop4 e4 redirect = false := by
              cases address : bcastHop4 e4 redirect with
              | false => rfl
              | true => simp [gatewayHop4, address] at hopFromRedirect
            have hopEq : hop = redirect := by simpa [gatewayHop4, nonBroadcast] using hopFromRedirect
            subst hop
            have cached := (valid.inForce src dst tos redirect found)
            have usable : ¬ Replaceable cfg view false (natBytes 4 redirect.val) := by
              intro failed
              have member := failed.2.1
              rw [show view.failed = [] from valid.failed] at member
              exact List.not_mem_nil member
            exact .cached ⟨k, natBytes 4 redirect.val⟩ (directEq.trans localDelivery) cached
              usable (legal_of_not_bcastHop4 c e4 e6 g4 g6 k rfl redirect nonBroadcast)
          · have miss : ∀ rs rd rt rg, redirOf s.host = some (rs, rd, rt, rg) →
                ¬ (rs = src ∧ rd = dst ∧ rt = tos) := by
              intro rs rd rt rg found ⟨rfl, rfl, rfl⟩
              exact matching ⟨rg, found⟩
            have remote : direct4 (hostOf c e4 e6 g4 g6) (natBytes 4 src.val)
                (natBytes 4 dst.val) = false := directEq.trans localDelivery
            exact (static_route4_firstHop_of_choice inv choice remote miss).2

/-- The exact native IPv4 table and next-hop returns give the provisional
first hop, from any source: one only taken in counts as the host's own. On-link
delivery and a matching Redirect take precedence even when the table scan finds
a static gateway. -/
theorem ipNative_route4_firstHop
    {s : StackDriven.IpState R MB} {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {q : Whole.State} {now : U64} {src dst hop : U32} {tos : U8} {selected : Option U32}
    (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (table : routes.lookup4 s.host.routes4.to_slice s.host.routes4_len s.host.default4 dst now = ok selected)
    (lookup : Host.next_hop4_for_at (ipMem R MB) s.host src dst tos now = ok (some hop)) :
    let cfg := hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) selected none)
      ((ipAdmissionView s.host).takenFrom4 src dst)
    let k : PathKey := ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩
    LongestPrefixRoute4 (r4.map toSpecRoute4) dst.bv now.val (selected.map UScalar.bv) ∧
      FirstHop cfg (staticRoutePathView q.paths (redirOf s.host) false) k (natBytes 4 hop.val) := by
  obtain ⟨longest, _⟩ := ipNative_next_hop4_at_exact_static_lookup inv table lookup
  refine ⟨longest, ?_⟩
  obtain ⟨reads, config, addresses, rows⟩ := inv.sender_reads
  have chosen : selected = selectRoute4 r4 dst now := by
    have scan := lookup4_eq_selectRoute4 s.host.routes4.to_slice s.host.routes4_len s.host.default4 dst now
    rw [show triedOrder (·.prefix_len) s.host.default4.val (s.host.routes4.to_slice.val.take s.host.routes4_len.val) = r4 by
      simpa only [Array.val_to_slice, triedRoutes4, liveRoutes4] using inv.routes4Take] at scan
    exact Library.ok_inj (table.symm.trans scan)
  have noRow : r4 = [] → selected = none := by rintro rfl; rw [chosen]; rfl
  subst chosen
  have chain := nextHop4_firstHop (view := ipAdmissionView s.host) (e6 := e6) (g4 := g4) (g6 := g6)
    (source := src) (destination := dst) (tos := tos) (clock := now)
    (paths := staticRoutePathView q.paths (redirOf s.host) false) (hop := natBytes 4 hop.val)
    (by
      rw [config, addresses, rows, reads.redirect4]
      exact firstHop_hostConfigWithStatic_iff_hop4WithStatic_routed
        (staticRoutePathView_pathsInv false inv.paths) (redirUnicast_of_host inv.redirGateway)
        (Or.inr (noStaleRoute4_staticRoutePathView _ _)) _ noRow src dst tos _)
  rw [config, addresses, rows] at chain
  exact chain.mpr ⟨hop, Library.ok_inj ((reads.next_hop4_run src dst tos now).symm.trans lookup), rfl⟩

/-- On the off-link static branch, the native next hop is the selected
gateway and its octets supply the provisional IPv4 first hop. A missing
native Redirect for this key also gives a cache lookup miss in that view. -/
theorem ipNative_static_route4_firstHop
    {s : StackDriven.IpState R MB} {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {q : Whole.State} {now : U64} {src dst gateway hop : U32} {tos : U8}
    (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (table : routes.lookup4 s.host.routes4.to_slice s.host.routes4_len s.host.default4 dst now = ok (some gateway))
    (lookup : Host.next_hop4_for_at (ipMem R MB) s.host src dst tos now = ok (some hop))
    (remote : direct4 (hostConfigTaking (hostOf c e4 e6 g4 g6) ((ipAdmissionView s.host).takenFrom4 src dst))
      (natBytes 4 src.val) (natBytes 4 dst.val) = false)
    (miss : ∀ rs rd rt rg, redirOf s.host = some (rs, rd, rt, rg) → ¬ (rs = src ∧ rd = dst ∧ rt = tos)) :
    let cfg := hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) (some gateway) none)
      ((ipAdmissionView s.host).takenFrom4 src dst)
    let k : PathKey := ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩
    LongestPrefixRoute4 (r4.map toSpecRoute4) (addr4 k.destination) now.val (some gateway.bv) ∧
      hop = gateway ∧ FirstHop cfg (staticRoutePathView q.paths (redirOf s.host) false) k
        (natBytes 4 hop.val) := by
  obtain ⟨longest, first⟩ := ipNative_route4_firstHop inv table lookup
  have chosen := (staticRoutePathView_firstHop_iff inv.paths (router := natBytes 4 gateway.val)
    (cfg := hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) (some gateway) none)
      ((ipAdmissionView s.host).takenFrom4 src dst))
    (k := ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩) (hop := natBytes 4 hop.val)
    (redirect4_other_key miss) remote rfl).mp first
  exact ⟨by simpa only [addr4_natBytes, Option.map_some] using longest,
    UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) chosen.1), first⟩

/-- Header lookup at the native host clock uses the modeled state's aged
clock, supplying the route and time evidence for the candidate routed event. -/
theorem IpNativeEvolvedAt.static_route4_firstHop
    {s : StackDriven.IpState R MB} {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop} {events : List IpEvolvedEv} {history : List IpEv}
    {st : IpEvolvedState} {src dst gateway hop : U32} {tos : U8}
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s events history st)
    (table : routes.lookup4 s.host.routes4.to_slice s.host.routes4_len s.host.default4 dst s.host.now = ok (some gateway))
    (lookup : Host.next_hop4_for_at (ipMem R MB) s.host src dst tos s.host.now = ok (some hop))
    (remote : direct4 (hostConfigTaking (hostOf c e4 e6 st.groups4 st.groups6)
      ((ipAdmissionView s.host).takenFrom4 src dst)) (natBytes 4 src.val) (natBytes 4 dst.val) = false)
    (miss : ∀ rs rd rt rg, redirOf s.host = some (rs, rd, rt, rg) → ¬ (rs = src ∧ rd = dst ∧ rt = tos)) :
    let cfg := hostConfigTaking (hostConfigWithStatic (st.hostConfig c₀) (some gateway) none)
      ((ipAdmissionView s.host).takenFrom4 src dst)
    let k : PathKey := ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩
    LongestPrefixRoute4 (st.routes4.map toSpecRoute4) (addr4 k.destination) st.q.aged (some gateway.bv) ∧
      hop = gateway ∧ FirstHop cfg (staticRoutePathView st.q.paths (redirOf s.host) false) k
        (natBytes 4 hop.val) := by
  have cfgEq : st.hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
    unfold IpEvolvedState.hostConfig IpEvolvedState.hosts
    rw [atSt.addrs4Eq]
    exact hostsOfConfig_now atSt.cfgBase atSt.inv.six (atSt.inv.gateway4.trans (congrArg RfcFormIpReading.ipGateway4 (congrArg Config.gateway4 atSt.cfgBase))) atSt.inv.loopback atSt.inv.timeout4
  dsimp only
  rw [atSt.aged, cfgEq]
  exact (ipNative_static_route4_firstHop atSt.inv table lookup remote miss).imp_left fun best =>
    longest4_set (atSt.routes4Eq ▸ best)

#print axioms ipNative_next_hop4_at_exact_static_lookup
#print axioms ipNative_static_route4_firstHop
#print axioms ipNative_route4_firstHop
#print axioms ipNative_route4_firstHop_of_choice
#print axioms IpNativeEvolvedAt.static_route4_firstHop

end StackGlue.Poll
