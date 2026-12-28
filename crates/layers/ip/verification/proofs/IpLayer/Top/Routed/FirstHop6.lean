import IpLayer.Lemmas.V6.Send.Goes6
import IpLayer.Top.Form.FirstHop
import IpLayer.Top.Form.SelectedRoute6
import IpLayer.Top.Routed.Inv
import IpLayer.Top.Routed.Paths6

/-! # The IPv6 first hop of a host with static routes

IP picks the router of the longest static route to a destination, else its default router (`router6`).
`first_hop6` reads the next hop that gives in the rules: it is a first hop of the path, and where there is none,
the path has none. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The router to `dst` at `now`: the one of the longest static route, else the default one. -/
abbrev router6 (c : Config) (r6 : List routes.Route6) (dst : U128) (now : U64) : U128 :=
  (selectRoute6 r6 dst now).getD c.gateway6

/-- `selectRoute6` picks a longest live route. -/
theorem selectRoute6_longest (rows : List routes.Route6) (dst : U128) (now : U64) :
    LongestPrefixRoute6 (rows.map toSpecRoute6) dst.bv now.val ((selectRoute6 rows dst now).map UScalar.bv) :=
  selectRoute6_longest_of_mem (fun _ => Iff.rfl) dst now

/-- IPv6 has no broadcast: every next hop is one RFC 1122 3.3.6 allows. -/
private theorem legal6 (cfg : HostConfig) (src dst hop : List UInt8) (tos : Nat) :
    LinkBroadcastLegal cfg ⟨true, src, dst, tos⟩ hop := by
  simp [LinkBroadcastLegal, linkBroadcastLegal, linkBroadcastHop]

/-- A static route picked gives a next hop, so with none no route was picked. -/
theorem unselected6 {c : Config} {r6 : List routes.Route6} {e6 : Addresses6} {dst : U128} {now : U64}
    (none_ : hop6Of (router6 c r6 dst now) e6 dst = none) : selectRoute6 r6 dst now = none := by
  cases chosen : selectRoute6 r6 dst now with
  | none => rfl
  | some gw =>
    have := selectRoute6_nonzero r6 dst now chosen
    rw [router6, chosen, Option.getD_some] at none_
    unfold hop6Of at none_
    split_ifs at none_

/-- Without a next hop by `router6` the path has no first hop by the static routes, whatever entries the rules have. -/
theorem RoutedPaths.no_ordered_hop6 {c : Config} {redirect : Option (U32 × U32 × U8 × U32)} {own : U32}
    {paths : HostPaths} (kept : RoutedPaths c redirect own paths) {r6 : List routes.Route6} {e6 : Addresses6} {dst : U128} {now : U64}
    (longest : LongestPrefixRoute6 (r6.map toSpecRoute6) dst.bv now.val ((selectRoute6 r6 dst now).map UScalar.bv))
    (none_ : hop6Of (router6 c r6 dst now) e6 dst = none)
    (e4 : List Cidr4) (r4 : List routes.Route4) (g4 : List U32) (g6 : List U128) (src : List UInt8) (tos : Nat) :
    ¬ ∃ hop, OrderedFirstHopWithStatic (hostOf c e4 e6 g4 g6) r4 r6 paths now.val
      ⟨true, src, natBytes 16 dst.val, tos⟩ hop := by
  have unselected := unselected6 none_
  rw [router6, unselected, Option.getD_none] at none_
  rw [unselected] at longest
  have first := kept.firstHop6 e4 e6 g4 g6 src dst tos
  rw [none_] at first
  rintro ⟨hop, found⟩
  cases found with
  | onLink here => exact first ⟨_, .onLink here⟩
  | cached e remote found _ usable legal =>
    exact first ⟨_, .cached e remote found (by simp [(kept.entry6 rfl found).2, RouteEntry.Stands]) usable legal⟩
  | static4 _ v4 => cases v4
  | static6 _ _ _ _ matched =>
    obtain ⟨r, member, matches_, -⟩ := matched
    rw [show addr6 (natBytes 16 dst.val) = dst.bv from addr6_natBytes dst] at matches_
    exact longest r member matches_
  | byDefault _ remote noEntry _ listed usable legal =>
    cases found : paths.route ⟨true, src, natBytes 16 dst.val, tos⟩ with
    | none => exact first ⟨_, .byDefault _ remote (by simp [found]) listed usable legal⟩
    | some e =>
      obtain ⟨some_, rfl⟩ := kept.entry6 rfl found
      obtain rfl : _ = natBytes 16 c.gateway6.val := by
        simpa [defaultGateways, hostOf, RfcFormIpReading.ipHostOf, some_] using listed
      exact first ⟨_, .cached _ remote found (by simp [RouteEntry.Stands]) usable legal⟩

/-- The next hop by `router6` is a first hop of the path, and without one the path has none. With IPv6 routes the
rules have no IPv6 entry. -/
theorem RoutedPaths.first_hop6 {c : Config} {redirect : Option (U32 × U32 × U8 × U32)} {own : U32}
    {paths : HostPaths} (kept : RoutedPaths c redirect own paths) {r6 : List routes.Route6}
    (entries : r6 ≠ [] → ∀ e ∈ paths.routes, e.key.ipv6 = false) {dst : U128} {now : U64}
    (longest : LongestPrefixRoute6 (r6.map toSpecRoute6) dst.bv now.val ((selectRoute6 r6 dst now).map UScalar.bv))
    (e4 : List Cidr4) (e6 : Addresses6) (r4 : List routes.Route4) (g4 : List U32) (g6 : List U128)
    (src : List UInt8) (tos : Nat) :
    match hop6Of (router6 c r6 dst now) e6 dst with
    | some hop => OrderedFirstHopWithStatic (hostOf c e4 e6 g4 g6) r4 r6 paths now.val
        ⟨true, src, natBytes 16 dst.val, tos⟩ (natBytes 16 hop.val)
    | none => ¬ ∃ hop, OrderedFirstHopWithStatic (hostOf c e4 e6 g4 g6) r4 r6 paths now.val
        ⟨true, src, natBytes 16 dst.val, tos⟩ hop := by
  have reads := direct6_iff c e4 e6 g4 g6 dst
  have never : ∀ g, ¬ Replaceable (hostOf c e4 e6 g4 g6) paths true g := fun g h => Bool.noConfusion h.1
  have entry : ∀ e, paths.route ⟨true, src, natBytes 16 dst.val, tos⟩ = some e →
      r6 = [] ∧ e.gateway = natBytes 16 c.gateway6.val := by
    intro e found
    obtain ⟨_, rfl⟩ := kept.entry6 rfl found
    exact ⟨not_not.mp fun routes => (nomatch entries routes _ (List.mem_of_find?_eq_some found)), rfl⟩
  unfold hop6Of
  split_ifs with here zero
  · exact .onLink (by simpa [direct] using reads.mpr here)
  · exact kept.no_ordered_hop6 longest (by rw [hop6Of, ite_eq_right here, ite_eq_left zero]) e4 r4 g4 g6 src tos
  · have remote : direct (hostOf c e4 e6 g4 g6) true src (natBytes 16 dst.val) = false :=
      Bool.eq_false_iff.mpr fun on => here (reads.mp (by simpa [direct] using on))
    dsimp only
    cases chosen : selectRoute6 r6 dst now with
    | some gw =>
      rw [chosen] at longest
      have some_route : r6 ≠ [] := by rintro rfl; cases chosen
      rw [router6, chosen, Option.getD_some]
      exact .static6 gw.bv rfl remote (fun e found _ => absurd (entry e found).1 some_route)
        (by simpa only [addr6_natBytes, Option.map_some] using longest) (legal6 ..)
    | none =>
      rw [router6, chosen, Option.getD_none] at zero
      rw [chosen] at longest
      rw [router6, chosen, Option.getD_none]
      by_cases stood : ∃ e, paths.route ⟨true, src, natBytes 16 dst.val, tos⟩ = some e ∧
          OrderedStandsAt (hostOf c e4 e6 g4 g6) r4 r6 now.val e
      · obtain ⟨e, found, stands⟩ := stood
        rw [← (entry e found).2]
        exact .cached e remote found stands (never _) (legal6 ..)
      · exact .byDefault _ remote (fun e found stands => absurd ⟨e, found, stands⟩ stood)
          (by simpa only [↓reduceIte, addr6_natBytes, Option.map_none] using longest)
          (by simp [defaultGateways, hostOf, RfcFormIpReading.ipHostOf, zero]) (never _) (legal6 ..)

/-- A host with no IPv6 address holds none to send from. -/
theorem no_own_unicast6 (c : Config) (e4 : List Cidr4) {e6 : Addresses6} (none_ : e6.held = []) (g4 : List U32)
    (g6 : List U128) : ¬ ∃ a, (nodeAddresses (hostOf c e4 e6 g4 g6)).ownUnicast a := by
  rintro ⟨a, own⟩
  simp [nodeAddresses, hostOf, RfcFormIpReading.ipHostOf, none_] at own

variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c : Config} {e4 : List Cidr4}
    {e6 : Addresses6} {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}

/-- The next hop of a host with static routes. -/
theorem RoutedInv.next_hop6 (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) (dst : U128) :
    Host.next_hop6 mem s.host dst =
      ok ((hop6Of (router6 c r6 dst s.host.now) e6 dst).map fun y => .V6 (core.num.U128.to_be_bytes y)) := by
  obtain ⟨addresses, read, bound, same⟩ := inv.addr6
  obtain ⟨table, readTable, _, rows⟩ := inv.routes6Take
  rw [Host.next_hop6, next_hop6_at_static_exact mem s.host addresses table read bound readTable, same,
      ← inv.six.networks,
    rows, inv.cfgEq]

/-- A frame that goes by `router6` goes to a first hop of its own path. -/
theorem _root_.IpLayerV6.Goes6.first_hop {redirect : Option (U32 × U32 × U8 × U32)} {own : U32}
    {paths : HostPaths} {dst : U128} {now : U64} {f : StackBoundary.Frame} (goes : Goes6 e6 (router6 c r6 dst now) dst f)
    (kept : RoutedPaths c redirect own paths) (entries : r6 ≠ [] → ∀ e ∈ paths.routes, e.key.ipv6 = false)
    (longest : LongestPrefixRoute6 (r6.map toSpecRoute6) dst.bv now.val
      ((selectRoute6 r6 dst now).map UScalar.bv))
    (e4 : List Cidr4) (r4 : List routes.Route4) (g4 : List U32) (g6 : List U128) :
    OrderedFirstHopWithStatic (hostOf c e4 e6 g4 g6) r4 r6 paths now.val
      (if byteAt f.bytes 0 / 16 = 6 then key6 f.bytes else key4 f.bytes) f.nextHop := by
  obtain ⟨hop, found, next⟩ := goes.next_hop
  have first := kept.first_hop6 entries longest e4 e6 r4 g4 g6 (natBytes 16 (v6Src f.bytes)) 0
  rw [found] at first
  rw [ite_eq_left goes.version, goes.key, next]
  exact first

end IpLayerTop
