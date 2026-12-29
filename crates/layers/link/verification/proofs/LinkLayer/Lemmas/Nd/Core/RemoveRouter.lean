import LinkLayer.Inv.State.FrameTactic
import LinkLayer.Lemmas.Nd.Core.NextDue
import LinkLayer.Lemmas.Nd.Core.Query
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.Places
import LinkLayer.Effect.Constants

/-! # Taking a router off the list: `remove_router` against the RFC state

`remove_router_stateInv`: a router taken off the native list (`apply6` with
`Routers::Remove`, RFC 4861 section 7.2.5) is the RFC state's router and
destinations taken off, then told of the default router the link selects
(`toldOf`). `apply6_remove_eq`: `apply6` removing a router is
`remove_router`, then `apply6` keeping the list. `defaultRouter_congr`: the
default router reads only the listed routers' cache entries. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerNdCore

variable {lm : _root_.Link.Calls.LinkMemory}

/-- The RFC state with the router `a` and the destinations through it taken off. -/
def routerRemoved (n : _root_.Link.Calls.NdState) (a : _root_.Link.Nd.Ip6) : _root_.Link.Calls.NdState :=
  { n with
    routers := fun x => if x = a then none else n.routers x
    routerPlaces := _root_.Link.Calls.unlistRouter n.routerPlaces a
    dest := n.dest.dropRouter a }

/-- A router removed from the native list is removed from the RFC state, and
IP is told of the default router left. -/
theorem remove_router_stateInv {c : _root_.Link.Calls.Config} {s s1 : lm.State}
    {q : _root_.Link.Calls.State} {addr : U128} (inv : StateInv c s q) (haddr : addr ≠ 0#u128)
    (post : RemoveRouterSpecPost s addr s1) :
    ∃ d, (routerRemoved q.nd (ip6Of addr)).DefaultRouter d ∧
      StateInv c s1 { q with nd := toldOf c.maxOwedUp (routerRemoved q.nd (ip6Of addr)) d } := by
  obtain ⟨count, changed⟩ := post.changed haddr
  let sR : lm.State := { s with nd := { s.nd with routers := s1.nd.routers, dests := s1.nd.dests } }
  have hr_gets : ∀ j < 2, s1.nd.routers.val[j]? =
      (s.nd.routers.val[j]?).map (fun r => if r.address = addr then nd.NO_ROUTER6 else r) := fun j hj => by
    simpa [haddr] using post.routers j hj
  have hd_gets : ∀ j < 8, s1.nd.dests.val[j]? =
      (s.nd.dests.val[j]?).map (fun d => if d.hop = addr then nd.NO_DEST6 else d) := fun j hj => by
    simpa [haddr] using post.dests j hj
  have hd_map : s1.nd.dests.val = s.nd.dests.val.map (fun d => if d.hop = addr then nd.NO_DEST6 else d) := by
    apply List.ext_getElem?; intro j
    by_cases hj : j < 8
    · rw [hd_gets j hj, List.getElem?_map]
    · rw [List.getElem?_eq_none (by rw [dests_len_8]; omega), List.getElem?_eq_none (by simp; omega)]
  have hr_map : s1.nd.routers.val = s.nd.routers.val.map (fun r => if r.address = addr then nd.NO_ROUTER6 else r) := by
    apply List.ext_getElem?; intro j
    by_cases hj : j < 2
    · rw [hr_gets j hj, List.getElem?_map]
    · rw [List.getElem?_eq_none (by rw [routers_len_2]; omega), List.getElem?_eq_none (by simp; omega)]
  have hsR_nd : sR.nd = { s.nd with routers := s1.nd.routers, dests := s1.nd.dests } := rfl
  have invR : StateInv c sR { q with nd := routerRemoved q.nd (ip6Of addr) } :=
    LinkStateFrame.inv_frame inv [.ndRouters, .ndDests] [.ndRouters, .ndRouterPlaces, .ndDest]
      (by frame_same [hsR_nd])
      (by frame_same)
      (by
        state_frame_rest
        case routersNodup =>
          intro i j hi hj hij r1 r2 hr1 hr2 h1nz h2nz
          change s1.nd.routers.val[i]? = some r1 at hr1
          change s1.nd.routers.val[j]? = some r2 at hr2
          rw [hr_gets i hi] at hr1; rw [hr_gets j hj] at hr2
          cases h1 : s.nd.routers.val[i]? with
          | none => rw [h1] at hr1; simp at hr1
          | some x1 =>
            rw [h1] at hr1; simp only [Option.map_some, Option.some.injEq] at hr1
            cases h2 : s.nd.routers.val[j]? with
            | none => rw [h2] at hr2; simp at hr2
            | some x2 =>
              rw [h2] at hr2; simp only [Option.map_some, Option.some.injEq] at hr2
              split_ifs at hr1 with hx1
              · subst hr1; simp [LinkEffect.no_router6_eq] at h1nz
              · split_ifs at hr2 with hx2
                · subst hr2; simp [LinkEffect.no_router6_eq] at h2nz
                · subst hr1; subst hr2; exact inv.routers_nodup i j hi hj hij x1 x2 h1 h2 h1nz h2nz
        case routersEq =>
          intro a
          change (if a = ip6Of addr then none else q.nd.routers a) = _
          rw [routers_find?_remove s.nd.routers.val addr s1.nd.routers.val (routers_len_2 s.nd)
            (routers_len_2 s1.nd) hr_gets a, inv.routers_eq a]
        case routerPlaces =>
          change _root_.Link.Calls.unlistRouter q.nd.routerPlaces (ip6Of addr) =
            s1.nd.routers.val.map (fun r => routerOf r.address)
          rw [inv.router_places, hr_map, unlist_places _ addr haddr]
        case routersFields =>
          intro r hr hnz
          change r ∈ s1.nd.routers.val at hr
          rw [hr_map] at hr
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
          split_ifs at hnz ⊢ with hxa
          · simp [LinkEffect.no_router6_eq] at hnz
          · exact inv.routers_fields x hx hnz
        case destsNodup =>
          intro i j hi hj hij d1 d2 hd1 hd2 h1nz h2nz
          change s1.nd.dests.val[i]? = some d1 at hd1
          change s1.nd.dests.val[j]? = some d2 at hd2
          rw [hd_gets i hi] at hd1; rw [hd_gets j hj] at hd2
          cases h1 : s.nd.dests.val[i]? with
          | none => rw [h1] at hd1; simp at hd1
          | some x1 =>
            rw [h1] at hd1; simp only [Option.map_some, Option.some.injEq] at hd1
            cases h2 : s.nd.dests.val[j]? with
            | none => rw [h2] at hd2; simp at hd2
            | some x2 =>
              rw [h2] at hd2; simp only [Option.map_some, Option.some.injEq] at hd2
              split_ifs at hd1 with hx1
              · subst hd1; simp [LinkEffect.no_dest6_eq] at h1nz
              · split_ifs at hd2 with hx2
                · subst hd2; simp [LinkEffect.no_dest6_eq] at h2nz
                · subst hd1; subst hd2; exact inv.dests_nodup i j hi hj hij x1 x2 h1 h2 h1nz h2nz
        case destsNonmcast =>
          intro d hd hnz
          change d ∈ s1.nd.dests.val at hd
          rw [hd_map] at hd
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
          split_ifs at hnz ⊢ with hxa
          · simp [LinkEffect.no_dest6_eq] at hnz
          · exact inv.dests_nonmcast x hx hnz
        case destsEq =>
          intro a
          change _root_.Link.Nd.Host.DestinationCache.dropRouter q.nd.dest (ip6Of addr) a = _
          change _ = (s1.nd.dests.val.find? _).map _
          rw [hd_map, dests_find?_drop_router s.nd.dests.val addr
            (fun i j hi hj hij x y hx hy h1 h2 => inv.dests_nodup i j (by rw [dests_len_8] at hi; exact hi)
              (by rw [dests_len_8] at hj; exact hj) hij x y hx hy h1 h2) a]
          unfold _root_.Link.Nd.Host.DestinationCache.dropRouter; rw [inv.dests_eq a]
        case dueBoundFld =>
          obtain ⟨d1, d2, d3, d4⟩ := inv.due_bound
          refine ⟨d1, d2, d3, ?_⟩
          intro r hr hnz
          change r ∈ s1.nd.routers.val at hr
          rw [hr_map] at hr
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
          split_ifs at hnz ⊢ with hxa
          · simp [LinkEffect.no_router6_eq] at hnz
          · exact d4 x hx hnz)
  have hpost : RoutersChangedPost sR count s1 := changed
  exact ⟨_, selectedRouter_default invR, hpost.stateInv invR⟩

/-- `apply6` removing a router is `remove_router`, then `apply6` keeping the
list: nothing after reads `actions.routers`. -/
theorem apply6_remove_eq (s : lm.State) (now : U64) (addr : U128) (after : Option nd.Entry)
    (actions : nd.Actions) (confirmed : discovery.Confirmed) (h : actions.routers = .Remove) :
    discovery.Link.apply6 lm.mem s now addr after actions confirmed =
      (do
        let s1 ← discovery.Link.remove_router lm.mem s addr
        discovery.Link.apply6 lm.mem s1 now addr after { actions with routers := .Keep } confirmed) := by
  unfold discovery.Link.apply6
  simp only [h, Std.bind_ok, ↓reduceIte, Bool.false_eq_true]


/-- The default router reads only the routers listed, their cache entries,
the places of the list and where selection in turn starts. -/
theorem defaultRouter_congr {n n' : _root_.Link.Calls.NdState} {d : Option _root_.Link.Nd.Ip6}
    (h : n.DefaultRouter d) (hr : n'.routers = n.routers)
    (hc : ∀ x, (n.routers x).isSome = true → n'.cache x = n.cache x)
    (hp : n'.routerPlaces = n.routerPlaces) (hnext : n'.routerNext = n.routerNext) :
    n'.DefaultRouter d := by
  have reach : (∃ x en, (n'.routers x).isSome ∧ n'.cache x = some en ∧ en.reach ≠ .incomplete) ↔
      (∃ x en, (n.routers x).isSome ∧ n.cache x = some en ∧ en.reach ≠ .incomplete) := by
    rw [hr]
    constructor
    · rintro ⟨x, en, hx, hcx, hre⟩
      exact ⟨x, en, hx, by rw [← hc x hx]; exact hcx, hre⟩
    · rintro ⟨x, en, hx, hcx, hre⟩
      exact ⟨x, en, hx, by rw [hc x hx]; exact hcx, hre⟩
  cases d with
  | none => intro a; rw [hr]; exact h a
  | some r =>
    refine ⟨by rw [hr]; exact h.1, fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨en', hen', hreach'⟩ := h.2.1 (reach.mp hx)
      exact ⟨en', by rw [hc r h.1]; exact hen', hreach'⟩
    · rw [hp, hnext]
      exact h.2.2 (fun e => hx (reach.mpr e))

end LinkLayerNdCore
