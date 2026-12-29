import LinkLayer.Effect.Discovery.PassRouter
import LinkLayer.Lemmas.Nd.Core.Router

/-! # `pass_router`: a router whose address resolution failed is passed over

RFC 4861 section 6.3.6: when no router is known reachable, routers are
selected in turn. `pass_router` sets `router_next` to the place after the
router's, wrapping, and hands the default router up again when it changed
(`routers_changed`); a router not on the list changes nothing.

`pass_router_spec` reads a run natively (`PassRouterPost`);
`pass_router_inv` relates it to the RFC state: selection in turn starts
after the router (`passedQ`, `Host.passOver`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkLayerNdCore

variable {lm : _root_.Link.Calls.LinkMemory}

/-- What `pass_router` does with `router`: nothing when it is zero or not on
the Default Router List; otherwise `router_next` becomes the place after its
first place, wrapping, and `routers_changed` runs. -/
structure PassRouterPost (s : lm.State) (router : U128) (s' : lm.State) : Prop where
  run : discovery.Link.pass_router lm.mem s router = ok s'
  result : ((router = 0#u128 ∨ ∀ r ∈ s.nd.routers.val, r.address ≠ router) ∧ s' = s) ∨
    ∃ place : Nat, place < 2 ∧ (∃ r, s.nd.routers.val[place]? = some r ∧ r.address = router) ∧
      (∀ j < place, ∀ r, s.nd.routers.val[j]? = some r → r.address ≠ router) ∧ router ≠ 0#u128 ∧
      ∃ next : Usize, next.val = (place + 1) % 2 ∧
        RoutersChangedPost { s with nd := { s.nd with router_next := next } } 1#u64 s'

theorem pass_router_spec (s : lm.State) (router : U128)
    (head : s.owed_up_start.val < s.owed_up.val.length) (length : s.owed_up_len.val ≤ s.owed_up.val.length)
    (limit : s.upward_notices.val ≤ s.owed_up.val.length) :
    ∃ s', PassRouterPost s router s' := by
  obtain ⟨place, placed⟩ := router_place_spec s router
  by_cases skip : ((router = 0#u128) || (place >= 2#usize)) = true
  · refine ⟨s, ⟨?_, Or.inl ⟨?_, rfl⟩⟩⟩
    · exact (LinkEffect.pass_router_effect lm.mem _ _ _).mpr
        (.absent (routers_len_eq _) placed.run (by simpa using skip))
    · simp only [Bool.or_eq_true, decide_eq_true_eq] at skip
      rcases skip with zero | far
      · exact Or.inl zero
      · refine Or.inr fun r mem addr => ?_
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
        have jLt : j < 2 := by rw [routers_len_2] at hj; exact hj
        have farVal : 2 ≤ place.val := by scalar_tac
        exact placed.before j (by omega) _ (List.getElem?_eq_getElem hj) addr
  · have skip' := skip
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at skip'
    obtain ⟨nz, near⟩ := skip'
    have lt : place.val < 2 := by scalar_tac
    have two : (2#usize).val = 2 := rfl
    obtain ⟨next, nextVal⟩ : ∃ next : Usize, next.val = (place.val + 1) % 2 :=
      ⟨Usize.ofNat ((place.val + 1) % 2) (by scalar_tac), by simp⟩
    obtain ⟨s', post⟩ := routers_changed_spec { s with nd := { s.nd with router_next := next } } 1#u64
      head length limit (by change next.val < 2; rw [nextVal]; omega)
    refine ⟨s', ⟨?_, Or.inr ⟨place.val, lt, placed.found lt, placed.before, nz, next, nextVal, post⟩⟩⟩
    exact (LinkEffect.pass_router_effect lm.mem _ _ _).mpr
      (.passed (routers_len_eq _) placed.run nz lt (by rw [nextVal, two]; split <;> omega)
        ((LinkEffect.routers_changed_effect lm.mem _ _ _).mp post.run))

/-- `pass_router` changes only the router generation, where selection in
turn starts, the router IP was told of and the notices up. -/
theorem PassRouterPost.frame {s s' : lm.State} {router : U128} (post : PassRouterPost s router s') :
    s' = { s with
      nd := { s.nd with
        generation := s'.nd.generation, router_told := s'.nd.router_told,
        router_next := s'.nd.router_next }
      owed_up := s'.owed_up, owed_up_len := s'.owed_up_len } := by
  rcases post.result with ⟨-, same⟩ | ⟨_place, _lt, _found, _before, _nz, _next, _nextVal, changed⟩
  · rw [same]
  · rw [changed.frame]

/-- `pass_router` keeps every notice owed up. -/
theorem PassRouterPost.len_ge {s s' : lm.State} {router : U128} (post : PassRouterPost s router s') :
    s.owed_up_len.val ≤ s'.owed_up_len.val := by
  rcases post.result with ⟨-, same⟩ | ⟨_place, _lt, _found, _before, _nz, _next, _nextVal, changed⟩
  · subst same; exact Nat.le_refl _
  · exact changed.len_ge

/-- `pass_router` changes no number of places. -/
theorem PassRouterPost.places {s s' : lm.State} {router : U128} (post : PassRouterPost s router s') :
    tablePlaces s' = tablePlaces s := by
  rcases post.result with ⟨-, same⟩ | ⟨_place, _lt, _found, _before, _nz, _next, _nextVal, changed⟩
  · rw [same]
  · exact changed.places

/-- `pass_router` keeps the upward queue within its places. -/
theorem PassRouterPost.len_le {s s' : lm.State} {router : U128} (post : PassRouterPost s router s')
    (length : s.owed_up_len.val ≤ s.owed_up.val.length) : s'.owed_up_len.val ≤ s'.owed_up.val.length := by
  rcases post.result with ⟨-, same⟩ | ⟨_place, _lt, _found, _before, _nz, _next, _nextVal, changed⟩
  · subst same; exact length
  · exact changed.len_le

/-- `pass_router` keeps where selection in turn starts on the list. -/
theorem PassRouterPost.next_lt {s s' : lm.State} {router : U128} (post : PassRouterPost s router s')
    (next : s.nd.router_next.val < 2) : s'.nd.router_next.val < 2 := by
  rcases post.result with ⟨-, same⟩ | ⟨_place, _lt, _found, _before, _nz, after, afterVal, changed⟩
  · subst same; exact next
  · have kept : s'.nd.router_next = after := by rw [changed.frame]
    rw [kept, afterVal]
    exact Nat.mod_lt _ (by decide)

/-- `pass_router` queues a notice only within the ordinary notices' limit. -/
theorem PassRouterPost.len_le_max {s s' : lm.State} {router : U128} (post : PassRouterPost s router s') :
    s'.owed_up_len.val ≤ max s.owed_up_len.val s.upward_notices.val := by
  rcases post.result with ⟨-, same⟩ | ⟨_place, _lt, _found, _before, _nz, _next, _nextVal, changed⟩
  · subst same; exact Nat.le_max_left _ _
  · exact changed.len_le_max

/-- `pass_router` keeps room for each resolution under way to report its
failure: it changes no neighbour row, and a notice it queues stays within
the ordinary notices' limit (no more than the ring has places). -/
theorem ResolutionCapacity.pass_router {s s' : lm.State} {router : U128} (cap : ResolutionCapacity s)
    (post : PassRouterPost s router s') (room : EnoughPlaces s) : ResolutionCapacity s' := by
  have bound := post.len_le_max
  by_cases grew : s'.owed_up_len.val ≤ s.owed_up_len.val
  · have arp : s'.neighbours = s.neighbours := by rw [post.frame]
    have cache : s'.nd.cache = s.nd.cache := by rw [post.frame]
    unfold ResolutionCapacity pendingArpCount pendingNdCount at *
    rw [arp, cache, (tablePlaces_eq.mp post.places).2.2]
    omega
  · have same : s'.upward_notices = s.upward_notices := by rw [post.frame]
    exact resolution_capacity_of_ordinary_length s' (room.same post.places same) (by rw [same]; omega)

/-- The RFC state after router `a` is passed over (RFC 4861 section 6.3.6):
when `a` is listed, selection in turn starts after its place
(`Host.passOver`). -/
def passedQ (q : _root_.Link.Calls.State) (a : _root_.Link.Nd.Ip6) : _root_.Link.Calls.State :=
  if (q.nd.routers a).isSome then
    { q with nd := { q.nd with
      routerNext := _root_.Link.Nd.Host.passOver q.nd.routerPlaces q.nd.routerNext a } }
  else q

/-- The first place of `router` among the native places, read as the RFC
state's places. -/
theorem findIdx_places (l : List nd.Router6) (router : U128) (nz : router ≠ 0#u128) (place : Nat)
    (lt : place < l.length) (found : ∃ r, l[place]? = some r ∧ r.address = router)
    (before : ∀ j < place, ∀ r, l[j]? = some r → r.address ≠ router) :
    (l.map (fun r => routerOf r.address)).findIdx? (· = some (ip6Of router)) = some place := by
  have reads : ∀ r : nd.Router6, (routerOf r.address = some (ip6Of router)) ↔ r.address = router := by
    intro r
    unfold routerOf
    constructor
    · intro h
      by_cases z : r.address = 0#u128
      · rw [ite_eq_left z] at h; cases h
      · rw [ite_eq_right z, Option.some.injEq] at h; exact ip6Of_inj h
    · intro h
      rw [h, ite_eq_right nz]
  rw [List.findIdx?_eq_some_iff_getElem]
  refine ⟨by simpa using lt, ?_, ?_⟩
  · obtain ⟨r, at', addr⟩ := found
    have get : l[place] = r := by
      rw [List.getElem?_eq_getElem lt] at at'; exact Option.some.inj at'
    simp only [List.getElem_map, get, decide_eq_true_eq]
    exact (reads r).mpr addr
  · intro j hj
    have jLt : j < l.length := Nat.lt_trans hj lt
    simp only [List.getElem_map, decide_eq_true_eq]
    intro same
    exact before j hj l[j] (List.getElem?_eq_getElem jLt) ((reads _).mp same)

/-- `pass_router`, related to the RFC state: a router not listed changes
nothing; a listed router is passed over (`passedQ`), in a state `mid` that
changed only `router_next`, and `routers_changed` follows from `mid`. -/
theorem pass_router_inv {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (router : U128) (nz : router ≠ 0#u128) :
    ∃ s', discovery.Link.pass_router lm.mem s router = ok s' ∧
      (((q.nd.routers (ip6Of router)).isSome = false ∧ s' = s) ∨
       ((q.nd.routers (ip6Of router)).isSome = true ∧
        ∃ mid : lm.State, StateInv c mid (passedQ q (ip6Of router)) ∧
          mid = { s with nd := { s.nd with router_next := mid.nd.router_next } } ∧
          RoutersChangedPost mid 1#u64 s')) := by
  obtain ⟨s', post⟩ := pass_router_spec s router inv.owed_up_start_lt inv.owed_up_len_le
    inv.notice_places.room.notices
  refine ⟨s', post.run, ?_⟩
  rcases post.result with ⟨absent, same⟩ | ⟨place, lt, found, before, -, next, nextVal, changed⟩
  · refine Or.inl ⟨?_, same⟩
    cases listed : (q.nd.routers (ip6Of router)).isSome with
    | false => rfl
    | true =>
      obtain ⟨r, mem, rnz, addr⟩ := (listed_iff inv _).mp listed
      have eq : r.address = router := ip6Of_inj addr
      rcases absent with zero | none
      · exact absurd (eq.trans zero) rnz
      · exact absurd eq (none r mem)
  · have listed : (q.nd.routers (ip6Of router)).isSome = true := by
      obtain ⟨r, at', addr⟩ := found
      exact (listed_iff inv _).mpr ⟨r, List.mem_of_getElem? at', by rw [addr]; exact nz, by rw [addr]⟩
    refine Or.inr ⟨listed, _, ?_, rfl, changed⟩
    have lenTwo : s.nd.routers.val.length = 2 := routers_len_2 s.nd
    have passed : _root_.Link.Nd.Host.passOver q.nd.routerPlaces q.nd.routerNext (ip6Of router) =
        next.val := by
      unfold _root_.Link.Nd.Host.passOver
      rw [inv.router_places, findIdx_places s.nd.routers.val router nz place (by omega) found before]
      simp only [List.length_map, lenTwo]
      exact nextVal.symm
    unfold passedQ
    rw [ite_eq_left listed]
    exact LinkStateFrame.inv_frame inv [.ndRouterNext] [.ndRouterNext]
      (by frame_same [])
      (fun p hp => by cases p <;> first | rfl | (exfalso; revert hp; decide))
      (by
        state_frame_rest
        case routerNext =>
          refine ⟨?_, ?_⟩
          · exact passed
          · change next.val < 2
            rw [nextVal]
            omega)

end LinkLayerNdCore
