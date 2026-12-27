import IpLayer.Top.Routes.Ordered4
import StackProofs.Top.Glue.PollEntryIpNativePrepareV4Send
import StackProofs.Top.Glue.PollEntryIpNativeHeaderRefusals
import StackProofs.Top.Glue.PollNativeStaticRoute4Replay
import IpLayer.Top.Form.EndOwes4

/-! Deterministic ordered IPv4 static-route lookup matching native `routes.lookup4`,
selected-row first-hop and expiry rules without universal broadcast-tie disjointness,
selected-row `.Never .NoRoute` refusal readback, and exact projections onto existing
empty-route and no-tie rules. -/

open Aeneas Aeneas.Std Result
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

variable {R MB : Usize}

/-- Under `IpNativeEvolvedInv`, native `Host.next_hop4_for_at` uses the exact
deterministic `OrderedRoute4Match` from `routes.lookup4` at clock `now`,
retaining on-link and Redirect precedence and broadcast refusal of the selected row. -/
theorem ipNative_next_hop4_at_ordered_lookup
    {s : StackDriven.IpState R MB} {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {q : Whole.State} (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (src dst : U32) (tos : U8) (now : U64)
    (own : OwnSource4 (ipMem R MB) s.host src) :
    ∃ selected : Option U32,
      routes.lookup4 s.host.routes4.to_slice s.host.routes4_len s.host.default4 dst now = ok selected ∧
      OrderedRoute4Match r4 dst.bv now.val selected ∧
      Host.next_hop4_for_at (ipMem R MB) s.host src dst tos now =
        ok (hop4WithStatic c e4 (redirOf s.host) selected src dst tos) := by
  obtain ⟨addrs, read, bound, entries⟩ := inv.addr4
  obtain ⟨selected, tableRun, _, hopSpec⟩ := next_hop4_for_at_static_lookup_spec
    (ipMem R MB) s.host addrs s.host.routes4.to_slice read bound rfl src dst tos now own
  obtain ⟨selected', tableRun', hord⟩ :=
    lookup4_ordered_spec s.host.routes4.to_slice s.host.routes4_len s.host.default4 dst now
  obtain rfl := Library.ok_inj (tableRun.symm.trans tableRun')
  have rows : triedOrder (·.prefix_len) s.host.default4.val (s.host.routes4.to_slice.val.take s.host.routes4_len.val) = r4 := by
    simpa only [Array.val_to_slice, triedRoutes4, liveRoutes4] using inv.routes4Take
  rw [rows] at hord
  obtain ⟨hop, hopRun, hopEq⟩ := ok_of_spec hopSpec
  rw [inv.cfgEq, entries] at hopEq
  exact ⟨selected, tableRun, hord, by rw [hopRun, hopEq]⟩

/-- Forward soundness: every ordered first hop is a `FirstHopWithStatic`. -/
theorem _root_.IpLayerTop.OrderedFirstHopWithStatic.toFirstHopWithStatic {cfg : HostConfig}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {st : HostPaths}
    {now : Nat} {k : PathKey} {hop : List UInt8}
    (h : OrderedFirstHopWithStatic cfg r4 r6 st now k hop) :
    FirstHopWithStatic cfg r4 r6 st now k hop := by
  cases h with
  | onLink here => exact .onLink here
  | cached e remote found usable legal => exact .cached e remote found usable legal
  | static4 nh v4 remote noEntry matched legal =>
    have hbv : nh.bv.toNat = nh.val := rfl
    exact hbv ▸ .static4 nh.bv v4 remote noEntry matched.toLongestPrefixRoute4 (hbv.symm ▸ legal)
  | static6 nh v6 remote noEntry matched legal =>
    exact .static6 nh v6 remote noEntry matched legal
  | byDefault _ remote noEntry noStatic listed usable legal =>
    refine .byDefault hop remote noEntry ?_ listed usable legal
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
    | cached e remote found usable legal => exact .cached e remote found usable legal
    | static4 _ _ _ _ matched =>
      simp only [List.map_nil, LongestPrefixRoute4] at matched
      obtain ⟨_, hm, _⟩ := matched; cases hm
    | static6 _ hv6 => rw [hk] at hv6; cases hv6
    | byDefault _ remote noEntry _ listed usable legal =>
      refine .byDefault hop remote noEntry ?_ listed usable legal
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

#print axioms ipNative_next_hop4_at_ordered_lookup
#print axioms OrderedFirstHopWithStatic.toFirstHopWithStatic
#print axioms OrderedExpire4ReplyOk.toExpire4ReplyOk
#print axioms orderedFirstHopWithStatic_v4_nil_iff
#print axioms orderedExpire4ReplyOk_nil_iff

end StackGlue.Poll
