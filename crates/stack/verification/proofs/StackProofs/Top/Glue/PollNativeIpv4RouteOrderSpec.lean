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

/-- No-tie projection: under `Routes4NoBcastTie e4 r4`, existence of an ordered
IPv4 first hop is equivalent to existence of an unordered `FirstHopWithStatic`. -/
theorem exists_orderedFirstHopWithStatic_iff_of_noBcastTie
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {st : HostPaths} {now : Nat} {k : PathKey} (hk : k.ipv6 = false)
    (htie : Routes4NoBcastTie e4 r4) :
    (∃ hop, OrderedFirstHopWithStatic (hostOf c e4 e6 g4 g6) r4 r6 st now k hop) ↔
      (∃ hop, FirstHopWithStatic (hostOf c e4 e6 g4 g6) r4 r6 st now k hop) := by
  constructor
  · rintro ⟨hop, h⟩; exact ⟨hop, h.toFirstHopWithStatic⟩
  · rintro ⟨hop, h⟩
    cases h with
    | onLink here => exact ⟨k.destination, .onLink here⟩
    | cached e remote found usable legal => exact ⟨e.gateway, .cached e remote found usable legal⟩
    | static6 _ hv6 => rw [hk] at hv6; cases hv6
    | byDefault _ remote noEntry noStatic listed usable legal =>
      refine ⟨hop, .byDefault hop remote noEntry ?_ listed usable legal⟩
      simp only [hk, Bool.false_eq_true, ↓reduceIte] at noStatic ⊢
      intro r hr; exact noStatic (toSpecRoute4 r) (List.mem_map_of_mem hr)
    | static4 gw v4 remote noEntry matched legal =>
      have hexWin : ∃ idx row, OrderedRoute4Winner r4 (addr4 k.destination) now idx row := by
        have hP : ∃ idx, ∃ hlt : idx < r4.length,
            routeMatches4 now (addr4 k.destination) (toSpecRoute4 (r4[idx]'hlt)) ∧
            ∀ j (hj : j < r4.length),
              routeMatches4 now (addr4 k.destination) (toSpecRoute4 (r4[j]'hj)) →
              (r4[j]'hj).prefix_len.val ≤ (r4[idx]'hlt).prefix_len.val := by
          obtain ⟨r, hr, hm, _, hlong⟩ := matched
          obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hr
          obtain ⟨idx, hlt, rfl⟩ := List.getElem_of_mem hrow
          exact ⟨idx, hlt, hm, fun j hj hmj => hlong _ (List.mem_map_of_mem (List.getElem_mem hj)) hmj⟩
        let idx := Nat.find hP
        obtain ⟨hlt, hmat, hlong⟩ := Nat.find_spec hP
        refine ⟨idx, r4[idx]'hlt, hlt, rfl, hmat, hlong, ?_⟩
        intro j hj hmj
        have hle := hlong j (Nat.lt_trans hj hlt) hmj
        by_contra hnotlt
        have heq : (r4[j]'(Nat.lt_trans hj hlt)).prefix_len.val = (r4[idx]'hlt).prefix_len.val := by
          dsimp only [idx] at hnotlt ⊢; omega
        exact Nat.find_min hP hj ⟨Nat.lt_trans hj hlt, hmj, fun m hm hmm => by rw [heq]; exact hlong m hm hmm⟩
      obtain ⟨idx, row, w⟩ := hexWin
      have hord : OrderedRoute4Match r4 (addr4 k.destination) now (some row.gateway) := ⟨idx, row, w, rfl⟩
      have hlpm := hord.toLongestPrefixRoute4
      have htie_eq := htie (addr4 k.destination) now row.gateway.bv gw hlpm matched
      let gwU : U32 := UScalar.ofNat gw.toNat (by have := gw.isLt; change gw.toNat ≤ 4294967295; omega)
      have hnb_gw : bcastHop4 e4 gwU = false :=
        not_bcastHop4_of_legal c e4 e6 g4 g6 k v4 remote gwU (by simpa [gwU] using legal)
      have hrow_eq : UScalar.ofNat row.gateway.bv.toNat
          (by have := row.gateway.bv.isLt; change row.gateway.bv.toNat ≤ 4294967295; omega) = row.gateway :=
        UScalar.eq_of_val_eq (by simp)
      have hnb_row : bcastHop4 e4 row.gateway = false := by
        rw [← hrow_eq, htie_eq]; exact hnb_gw
      exact ⟨natBytes 4 row.gateway.val,
        .static4 row.gateway v4 remote noEntry hord
          (legal_of_not_bcastHop4 c e4 e6 g4 g6 k v4 row.gateway hnb_row)⟩

/-- No-tie projection for IPv4 reassembly timeout reply existence: under
`Routes4NoBcastTie e4 r4`, `OrderedExpire4ReplyOk` exists iff `Expire4ReplyOk` exists. -/
theorem exists_orderedExpire4ReplyOk_iff_of_noBcastTie
    {c₀ c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {paths : HostPaths} {now : Nat} {z : Zero}
    (htie : Routes4NoBcastTie e4 r4) :
    (∃ fs, OrderedExpire4ReplyOk c₀ (hostOf c e4 e6 g4 g6) r4 r6 paths now z fs) ↔
      (∃ fs, Expire4ReplyOk c₀ (hostOf c e4 e6 g4 g6) r4 r6 paths now z fs) := by
  constructor
  · rintro ⟨fs, h⟩; exact ⟨fs, h.toExpire4ReplyOk⟩
  · rintro ⟨fs, hne, owed, full, out, x, herr, hcut, hcar, hfw⟩
    have hrew : ∀ f ∈ fs, ∃ hop, OrderedFirstHopWithStatic (hostOf c e4 e6 g4 g6) r4 r6 paths now
        (Whole.key4 f.bytes) hop := fun f hf =>
      (exists_orderedFirstHopWithStatic_iff_of_noBcastTie (c := c) (e4 := e4) (e6 := e6)
        (g4 := g4) (g6 := g6) rfl htie).mpr ⟨f.nextHop, (hfw f hf).2.2⟩
    let fs' : List StackBoundary.Frame := fs.map fun f =>
      if hf : f ∈ fs then { f with nextHop := Classical.choose (hrew f hf) } else f
    have hcar' : Whole.Carries4Reply
        (min (hostOf c e4 e6 g4 g6).mtu4 (paths.sendLimit (hostOf c e4 e6 g4 g6) (Whole.key4Datagram full)))
        out fs' := by
      rcases hcar with ⟨f0, rfl, hc0, hsz0⟩ | ⟨lim, dgs, hfrag, hlen, hzip⟩
      · left
        have hf0 : f0 ∈ [f0] := List.mem_cons_self
        refine ⟨{ f0 with nextHop := Classical.choose (hrew f0 hf0) },
          by simp [fs', hf0], ⟨hc0.1, hc0.2⟩, hsz0⟩
      · right
        refine ⟨lim, dgs, hfrag, by simp [fs', hlen], ?_⟩
        intro p hp
        obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hp
        have hj_d : j < dgs.length := by rw [List.length_zip, List.length_map] at hj; omega
        have hj_f : j < fs.length := by rw [List.length_zip, List.length_map] at hj; omega
        have hmem_f : fs[j]'hj_f ∈ fs := List.getElem_mem hj_f
        have horig : (dgs[j]'hj_d, fs[j]'hj_f) ∈ dgs.zip fs := by
          have hz : j < (dgs.zip fs).length := by rw [List.length_zip]; omega
          rw [← List.getElem_zip (l := dgs) (l' := fs) (i := j) (h := hz)]
          exact List.getElem_mem hz
        have hzp := hzip _ horig
        have hp_eq : p = (dgs[j]'hj_d, { fs[j]'hj_f with nextHop := Classical.choose (hrew (fs[j]'hj_f) hmem_f) }) := by
          rw [← hget, List.getElem_zip]; simp [fs', hmem_f]
        rw [hp_eq]
        exact ⟨⟨hzp.1.1, hzp.1.2⟩, hzp.2⟩
    refine ⟨fs', by simp [fs', hne], owed, full, out, x, herr, hcut, hcar', ?_⟩
    intro f' hf'
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
    simp only [hf, ↓reduceDIte]
    exact ⟨(hfw f hf).1, (hfw f hf).2.1, Classical.choose_spec (hrew f hf)⟩

end OrderedIpv4RouteLookup

#print axioms OrderedRoute4Winner.unique
#print axioms OrderedRoute4Match.unique
#print axioms OrderedRoute4Match.toLongestPrefixRoute4
#print axioms lookup4_ordered_spec
#print axioms lookup4_eq_of_orderedRoute4Match
#print axioms ipNative_next_hop4_at_ordered_lookup
#print axioms OrderedFirstHopWithStatic.toFirstHopWithStatic
#print axioms OrderedExpire4ReplyOk.toExpire4ReplyOk
#print axioms orderedFirstHopWithStatic_v4_nil_iff
#print axioms orderedExpire4ReplyOk_nil_iff
#print axioms exists_orderedFirstHopWithStatic_iff_of_noBcastTie
#print axioms exists_orderedExpire4ReplyOk_iff_of_noBcastTie

end StackGlue.Poll
