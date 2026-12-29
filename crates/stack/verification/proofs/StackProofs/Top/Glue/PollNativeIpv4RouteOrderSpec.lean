import IpLayer.Top.Routes.Ordered4
import StackProofs.Top.Glue.PollEntryIpNativePrepareV4Send
import StackProofs.Top.Glue.PollEntryIpNativeHeaderRefusalsV6
import StackProofs.Top.Glue.PollAnyIpSender4Refused
import StackProofs.Top.Glue.PollAnyIpSendEvent
import StackProofs.Top.Glue.PollNativeStaticRoute4Replay
import IpLayer.Top.Form.EndOwes4

/-! Deterministic ordered IPv4 static-route lookup matching native `routes.lookup4`,
selected-row first-hop and expiry rules without universal broadcast-tie disjointness,
selected-row `.Never .NoRoute` refusal readback, and exact projections onto existing
empty-route and no-tie rules. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV4 IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open scoped Classical

set_option autoImplicit false

namespace StackGlue.Poll

section OrderedIpv4RouteLookup

variable {im : IpMemory}

/-- Under `IpNativeEvolvedInv`, native `Host.next_hop4_for_at` uses the exact
deterministic `OrderedRoute4Match` from `routes.lookup4` at clock `now`,
retaining on-link and Redirect precedence and broadcast refusal of the selected row. -/
theorem ipNative_next_hop4_at_ordered_lookup
    {s : StackDriven.IpState im} {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {q : Whole.State} (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (src dst : U32) (tos : U8) (now : U64)
    (own : OwnSource4 (ipMem im) s.host src) :
    ∃ selected : Option U32,
      routes.lookup4 s.host.routes4.to_slice s.host.routes4_len s.host.default4 dst now = ok selected ∧
      OrderedRoute4Match r4 dst.bv now.val selected ∧
      Host.next_hop4_for_at (ipMem im) s.host src dst tos now =
        ok (hop4Routed c e4 s.host.redirect4_router (redirOf s.host) selected src dst tos) := by
  obtain ⟨addrs, read, bound, entries⟩ := inv.addr4
  obtain ⟨selected, tableRun, _, hopSpec⟩ := next_hop4_for_at_static_lookup_spec
    (ipMem im) s.host addrs s.host.routes4.to_slice read bound rfl src dst tos now own
  obtain ⟨selected', tableRun', hord⟩ :=
    lookup4_ordered_spec s.host.routes4.to_slice s.host.routes4_len s.host.default4 dst now
  obtain rfl := Library.ok_inj (tableRun.symm.trans tableRun')
  have rows : triedOrder (·.prefix_len) s.host.default4.val (s.host.routes4.to_slice.val.take s.host.routes4_len.val) = r4 := by
    simpa only [Array.val_to_slice, triedRoutes4, liveRoutes4] using inv.routes4Take
  rw [rows] at hord
  obtain ⟨hop, hopRun, hopEq⟩ := ok_of_spec hopSpec
  rw [inv.cfgEq, entries] at hopEq
  exact ⟨selected, tableRun, hord, by rw [hopRun, hopEq]⟩

/-- An entry that stands by the routes in their order stands under a route of the longest prefix. -/
theorem _root_.IpLayerTop.OrderedStandsAt.standsAt {cfg : HostConfig} {r4 : List routes.Route4}
    {r6 : List routes.Route6} {now : Nat} {e : RouteEntry} (stands : OrderedStandsAt cfg r4 r6 now e) :
    StandsAt cfg r4 r6 now e := by
  obtain ⟨sg4, sg6, router, stands⟩ := stands
  refine ⟨sg4, sg6, ?_, stands⟩
  split <;> rename_i family <;> simp only [family, ↓reduceIte] at router
  · exact router
  · exact router.toLongestPrefixRoute4

/-- Where no IPv4 route matches, the order of the routes decides nothing. -/
theorem _root_.IpLayerTop.StandsAt.ordered {cfg : HostConfig} {r4 : List routes.Route4}
    {r6 : List routes.Route6} {now : Nat} {e : RouteEntry} (stands : StandsAt cfg r4 r6 now e)
    (none_ : e.key.ipv6 = false → OrderedRoute4Match r4 (addr4 e.key.destination) now none) :
    OrderedStandsAt cfg r4 r6 now e := by
  obtain ⟨sg4, sg6, router, stands⟩ := stands
  refine ⟨sg4, sg6, ?_, stands⟩
  split <;> rename_i family <;> simp only [family, ↓reduceIte] at router
  · exact router
  · cases sg4 with
    | none => exact none_ (by simpa using family)
    | some _ =>
      obtain ⟨_, member, live, _⟩ := router
      obtain ⟨row, held, rfl⟩ := List.mem_map.mp member
      exact absurd live (none_ (by simpa using family) row held)

/-- Forward soundness: every ordered first hop is a `FirstHopWithStatic`. -/
theorem _root_.IpLayerTop.OrderedFirstHopWithStatic.toFirstHopWithStatic {cfg : HostConfig}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {st : HostPaths}
    {now : Nat} {k : PathKey} {hop : List UInt8}
    (h : OrderedFirstHopWithStatic cfg r4 r6 st now k hop) :
    FirstHopWithStatic cfg r4 r6 st now k hop := by
  have key {e} (found : st.route k = some e) : e.key = k := by simpa using List.find?_some found
  cases h with
  | onLink here => exact .onLink here
  | cached e remote found stands usable legal => exact .cached e remote found stands.standsAt usable legal
  | static4 nh v4 remote noEntry matched legal =>
    have hbv : nh.bv.toNat = nh.val := rfl
    exact hbv ▸ .static4 nh.bv v4 remote (fun e found stands => noEntry e found
      ((orderedStandsAt_iff (by rw [key found, v4]) (by rw [key found]; exact matched)).mpr stands)) matched.toLongestPrefixRoute4 (hbv.symm ▸ legal)
  | static6 nh v6 remote noEntry matched legal =>
    exact .static6 nh v6 remote (fun e found stands => noEntry e found (stands.ordered (by simp [key found, v6])))
      matched legal
  | byDefault _ remote noEntry noStatic listed usable legal =>
    refine .byDefault hop remote (fun e found stands => noEntry e found (stands.ordered fun v4 => ?_)) ?_
      listed usable legal
    · rw [key found] at v4 ⊢
      simpa [v4] using noStatic
    cases hk : k.ipv6 with
    | true => simpa [hk] using noStatic
    | false =>
      simp only [hk, Bool.false_eq_true, ↓reduceIte] at noStatic ⊢
      exact noStatic.toLongestPrefixRoute4

/-- Forward soundness: every `OrderedExpire4ReplyOk` satisfies `Expire4ReplyOk`. -/
theorem _root_.IpLayerTop.OrderedExpire4ReplyOk.toExpire4ReplyOk {c₀ : Config} {cfg : HostConfig}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {paths : HostPaths}
    {now : Nat} {z : Zero} {owe : List StackBoundary.Frame}
    (h : OrderedExpire4ReplyOk c₀ cfg r4 r6 paths now z owe) :
    Expire4ReplyOk c₀ cfg r4 r6 paths now z owe := by
  obtain ⟨hne, owed, full, out, x, herr, hcut, hcar, hfw⟩ := h
  exact ⟨hne, owed, full, out, x, herr, hcut, hcar, fun f hf =>
    ⟨(hfw f hf).1, (hfw f hf).2.1, (hfw f hf).2.2.toFirstHopWithStatic⟩⟩

/-- Empty-route projection: when `r4 = []`, `OrderedFirstHopWithStatic` coincides
with `FirstHopWithStatic` (and `FirstHop` on IPv4 keys). -/
theorem orderedFirstHopWithStatic_v4_nil_iff (cfg : HostConfig) (r6 : List routes.Route6)
    (st : HostPaths) (now : Nat) (k : PathKey) (hk : k.ipv6 = false) (hop : List UInt8) :
    OrderedFirstHopWithStatic cfg [] r6 st now k hop ↔
      FirstHopWithStatic cfg [] r6 st now k hop := by
  constructor
  · exact OrderedFirstHopWithStatic.toFirstHopWithStatic
  · intro h
    cases h with
    | onLink here => exact .onLink here
    | cached e remote found stands usable legal =>
      exact .cached e remote found (stands.ordered fun _ _ held => nomatch held) usable legal
    | static4 _ _ _ _ matched =>
      simp only [List.map_nil, LongestPrefixRoute4] at matched
      obtain ⟨_, hm, _⟩ := matched; cases hm
    | static6 _ hv6 => rw [hk] at hv6; cases hv6
    | byDefault _ remote noEntry _ listed usable legal =>
      refine .byDefault hop remote (fun e found stands => noEntry e found stands.standsAt) ?_ listed usable legal
      rw [hk]; simp only [Bool.false_eq_true, ↓reduceIte]; intro r hr; cases hr

/-- Empty-route projection for IPv4 reassembly timeout replies. -/
theorem orderedExpire4ReplyOk_nil_iff (c₀ : Config) (cfg : HostConfig)
    (r6 : List routes.Route6) (paths : HostPaths) (now : Nat) (z : Zero)
    (owe : List StackBoundary.Frame) :
    OrderedExpire4ReplyOk c₀ cfg [] r6 paths now z owe ↔
      Expire4ReplyOk c₀ cfg [] r6 paths now z owe := by
  constructor
  · exact OrderedExpire4ReplyOk.toExpire4ReplyOk
  · rintro ⟨hne, owed, full, out, x, herr, hcut, hcar, hfw⟩
    refine ⟨hne, owed, full, out, x, herr, hcut, hcar, fun f hf =>
      ⟨(hfw f hf).1, (hfw f hf).2.1, ?_⟩⟩
    exact (orderedFirstHopWithStatic_v4_nil_iff cfg r6 paths now (Whole.key4 f.bytes) rfl f.nextHop).mpr
      (hfw f hf).2.2

end OrderedIpv4RouteLookup

#print axioms OrderedRoute4Winner.unique
#print axioms OrderedRoute4Match.unique
#print axioms OrderedRoute4Match.toLongestPrefixRoute4
#print axioms lookup4_ordered_spec
#print axioms lookup4_eq_of_orderedRoute4Match
#print axioms ipNative_next_hop4_at_ordered_lookup
#print axioms OrderedFirstHopWithStatic.toFirstHopWithStatic
#print axioms orderedFirstHopWithStatic_v4_nil_iff
#print axioms orderedExpire4ReplyOk_nil_iff

end StackGlue.Poll
