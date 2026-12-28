import IpLayer.Top.Form.FirstHop

/-! # The order of the IPv6 routes does not matter to the first hop

The longest live routes are the same in every order. IPv6 may take any of them, so the rule reads its routes in any
order alike. A path of IPv6 does not read the IPv4 routes. -/

open FictionetSpec.Ip FictionetSpec.Ip.Host fictionet_layer_ip
open Aeneas.Std (U32 U128)

set_option autoImplicit false

namespace IpLayerTop

theorem longest4_same_rows {rows rows' : List routes.Route4} (same : ∀ row, row ∈ rows ↔ row ∈ rows') {to_ : BitVec 32}
    {now : Nat} {gateway : Option (BitVec 32)} (best : LongestPrefixRoute4 (rows.map toSpecRoute4) to_ now gateway) :
    LongestPrefixRoute4 (rows'.map toSpecRoute4) to_ now gateway := by
  cases gateway <;> simp only [LongestPrefixRoute4, List.mem_map, same] at best ⊢ <;> exact best

theorem longest6_same_rows {rows rows' : List routes.Route6} (same : ∀ row, row ∈ rows ↔ row ∈ rows') {to_ : BitVec 128}
    {now : Nat} {gateway : Option (BitVec 128)} (best : LongestPrefixRoute6 (rows.map toSpecRoute6) to_ now gateway) :
    LongestPrefixRoute6 (rows'.map toSpecRoute6) to_ now gateway := by
  cases gateway <;> simp only [LongestPrefixRoute6, List.mem_map, same] at best ⊢ <;> exact best

/-- A route chosen from those in the order tried is one of those as they were set. -/
theorem longest4_set {rows : List routes.Route4} {first : Nat} {to_ : BitVec 32} {now : Nat} {gateway : Option (BitVec 32)}
    (best : LongestPrefixRoute4 ((triedOrder (·.prefix_len) first rows).map toSpecRoute4) to_ now gateway) :
    LongestPrefixRoute4 (rows.map toSpecRoute4) to_ now gateway := longest4_same_rows (fun _ => mem_triedOrder) best
theorem longest6_set {rows : List routes.Route6} {first : Nat} {to_ : BitVec 128} {now : Nat} {gateway : Option (BitVec 128)}
    (best : LongestPrefixRoute6 ((triedOrder (·.prefix_len) first rows).map toSpecRoute6) to_ now gateway) :
    LongestPrefixRoute6 (rows.map toSpecRoute6) to_ now gateway := longest6_same_rows (fun _ => mem_triedOrder) best

/-- An entry that stands under a router stands under every rule that allows that router. -/
theorem StandsUnder.of_routers {cfg : HostConfig} {router4 router4' : Option U32 → Prop} {router6 router6' : Option U128 → Prop}
    {e : RouteEntry} (four : e.key.ipv6 = false → ∀ {sg}, router4 sg → router4' sg) (six : ∀ {sg}, router6 sg → router6' sg)
    (stands : StandsUnder cfg router4 router6 e) : StandsUnder cfg router4' router6' e := by
  obtain ⟨sg4, sg6, chosen, stands⟩ := stands
  refine ⟨sg4, sg6, ?_, stands⟩
  cases family : e.key.ipv6 with
  | true => simpa only [family, ↓reduceIte] using six (by simpa only [family, ↓reduceIte] using chosen)
  | false => simpa only [family, Bool.false_eq_true, ↓reduceIte] using four family (by simpa only [family, Bool.false_eq_true, ↓reduceIte] using chosen)

theorem StandsAt.same_rows {cfg : HostConfig} {r4 r4' : List routes.Route4} {r6 r6' : List routes.Route6} {now : Nat}
    {e : RouteEntry} (four : ∀ row, row ∈ r4 ↔ row ∈ r4') (six : ∀ row, row ∈ r6 ↔ row ∈ r6') :
    StandsAt cfg r4 r6 now e → StandsAt cfg r4' r6' now e :=
  .of_routers (fun _ => longest4_same_rows four) (longest6_same_rows six)

/-- The entry found for a path of IPv6 is of that path, and does not read the IPv4 routes. -/
private theorem OrderedStandsAt.same_rows {cfg : HostConfig} {r4 r4' : List routes.Route4} {r6 r6' : List routes.Route6}
    {paths : HostPaths} {now : Nat} {k : PathKey} {e : RouteEntry} (found : paths.route k = some e)
    (four : k.ipv6 = false → r4 = r4') (six : ∀ row, row ∈ r6 ↔ row ∈ r6') :
    OrderedStandsAt cfg r4 r6 now e → OrderedStandsAt cfg r4' r6' now e := by
  cases of_decide_eq_true (List.find?_some (p := fun e : RouteEntry => decide (e.key = k)) found)
  exact .of_routers (fun v4 _ matched => four v4 ▸ matched) (longest6_same_rows six)

theorem OrderedFirstHopWithStatic.same_rows {cfg : HostConfig} {r4 r4' : List routes.Route4} {r6 r6' : List routes.Route6}
    {paths : HostPaths} {now : Nat} {k : PathKey} {hop : List UInt8} (four : k.ipv6 = false → r4 = r4')
    (six : ∀ row, row ∈ r6 ↔ row ∈ r6') (first : OrderedFirstHopWithStatic cfg r4 r6 paths now k hop) :
    OrderedFirstHopWithStatic cfg r4' r6' paths now k hop := by
  have before {e} (found : paths.route k = some e) :=
    OrderedStandsAt.same_rows (cfg := cfg) (now := now) found (fun v4 => (four v4).symm) fun row => (six row).symm
  cases first with
  | onLink here => exact .onLink here
  | cached e remote found stands usable legal =>
    exact .cached e remote found (stands.same_rows found four six) usable legal
  | static4 nh v4 remote noEntry matched legal =>
    exact .static4 nh v4 remote (fun e found stands => noEntry e found (before found stands)) (four v4 ▸ matched) legal
  | static6 nh v6 remote noEntry matched legal =>
    exact .static6 nh v6 remote (fun e found stands => noEntry e found (before found stands)) (longest6_same_rows six matched) legal
  | byDefault _ remote noEntry noStatic listed usable legal =>
    refine .byDefault hop remote (fun e found stands => noEntry e found (before found stands)) ?_ listed usable legal
    cases family : k.ipv6 with
    | true => simpa only [family, ↓reduceIte] using longest6_same_rows six (by simpa only [family, ↓reduceIte] using noStatic)
    | false => simpa only [family, Bool.false_eq_true, ↓reduceIte, four family] using noStatic

theorem FirstHopWithStatic.same_rows {cfg : HostConfig} {r4 r4' : List routes.Route4} {r6 r6' : List routes.Route6}
    {paths : HostPaths} {now : Nat} {k : PathKey} {hop : List UInt8} (four : ∀ row, row ∈ r4 ↔ row ∈ r4')
    (six : ∀ row, row ∈ r6 ↔ row ∈ r6') (first : FirstHopWithStatic cfg r4 r6 paths now k hop) :
    FirstHopWithStatic cfg r4' r6' paths now k hop := by
  have before {e} := StandsAt.same_rows (cfg := cfg) (now := now) (e := e) (fun row => (four row).symm) fun row => (six row).symm
  cases first with
  | onLink here => exact .onLink here
  | cached e remote found stands usable legal => exact .cached e remote found (stands.same_rows four six) usable legal
  | static4 gw v4 remote noEntry matched legal => exact .static4 gw v4 remote noEntry (longest4_same_rows four matched) legal
  | static6 gw v6 remote noEntry matched legal =>
    exact .static6 gw v6 remote (fun e found stands => noEntry e found (before stands)) (longest6_same_rows six matched) legal
  | byDefault _ remote noEntry noStatic listed usable legal =>
    refine .byDefault hop remote (fun e found stands => noEntry e found (before stands)) ?_ listed usable legal
    split at noStatic
    · rename_i v6
      simpa only [v6, ↓reduceIte] using longest6_same_rows six noStatic
    · rename_i v4
      simpa only [v4, Bool.false_eq_true, ↓reduceIte] using longest4_same_rows four noStatic

/-- A first hop that may go to any of the longest routes is the same in every order. -/
theorem firstHop_tried {cfg : HostConfig} {r4 : List routes.Route4} {r6 : List routes.Route6} {first4 first6 : Nat}
    {paths : HostPaths} {now : Nat} {k : PathKey} {hop : List UInt8} :
    FirstHopWithStatic cfg (triedOrder (·.prefix_len) first4 r4) (triedOrder (·.prefix_len) first6 r6) paths now k hop ↔
      FirstHopWithStatic cfg r4 r6 paths now k hop :=
  ⟨.same_rows (fun _ => mem_triedOrder) fun _ => mem_triedOrder,
    .same_rows (fun _ => mem_triedOrder.symm) fun _ => mem_triedOrder.symm⟩

/-- So the first hops with the IPv6 routes in the order tried are those with the routes as they were set. -/
theorem orderedFirstHop_tried6 {cfg : HostConfig} {r4 : List routes.Route4} {r6 : List routes.Route6} {first : Nat}
    {paths : HostPaths} {now : Nat} {k : PathKey} {hop : List UInt8} :
    OrderedFirstHopWithStatic cfg r4 (triedOrder (·.prefix_len) first r6) paths now k hop ↔
      OrderedFirstHopWithStatic cfg r4 r6 paths now k hop :=
  ⟨.same_rows (fun _ => rfl) fun _ => mem_triedOrder, .same_rows (fun _ => rfl) fun _ => mem_triedOrder.symm⟩

end IpLayerTop
