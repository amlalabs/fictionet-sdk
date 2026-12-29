import LinkLayer.Inv.State.FrameTactic
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.Places
import LinkLayer.Lemmas.Nd.Core.NextDue
import LinkLayer.Lemmas.Nd.Core.Query
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Lemmas.StationSend
import LinkLayer.Record.Clause.Calls
import Library
import LinkLayer.Lemmas.U64
import LinkLayer.Effect.Constants

/-! # Neighbor Discovery core proofs for a host's link

This file: `router_place_spec`, `router_victim_spec`, `router_lifetime_spec`, `same_reach_spec`, `note_ns_evicted_spec`, `readActions`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkLayerNdCore

variable {lm : _root_.Link.Calls.LinkMemory}

attribute [local instance] LinkLayerNdCore.instDecidableEqOwnState_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqReach_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqSolicit_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqIsRouter_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqRouters_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqQueued_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqEnabled_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqConfirmed_linkLayer

/-- What `router_place_spec` gives about `idx`. -/
structure RouterPlaceSpecPost (s : lm.State) (router : U128) (idx : Aeneas.Std.Usize) : Prop where
  run : discovery.Link.router_place lm.mem s router = ok idx
  le : idx.val ≤ 2
  found : (idx.val < 2 → ∃ r, s.nd.routers.val[idx.val]? = some r ∧ r.address = router)
  before : (∀ j < idx.val, ∀ r, s.nd.routers.val[j]? = some r → r.address ≠ router)

theorem router_place_spec (s : lm.State) (router : U128) :
    ∃ idx, RouterPlaceSpecPost s router idx := by
  obtain ⟨idx, hpost⟩ :=
    router_place_loop_spec s.nd.routers.to_slice router (by simp [Array.val_to_slice]) 2 0#usize (by decide) (by decide)
  have hlt := hpost.found
  have hne := hpost.skipped
  refine ⟨idx, { run := ?_, le := hpost.le, found := fun h => by simpa [Array.val_to_slice] using hlt h,
                 before := fun j hj r hr => hne j (Nat.zero_le _) hj r (by simpa [Array.val_to_slice] using hr) }⟩
  unfold discovery.Link.router_place
  simp only [link_places, Std.bind_ok]
  exact hpost.run

/-- `router_victim_loop` returns the first index `≥ r` whose router has elapsed
by `now`, or `routers.len` when every remaining router is still live. -/
theorem router_victim_loop_spec (now : U64) (routers : Slice nd.Router6)
    (n : Nat) (r : Usize) (hn : routers.val.length - r.val = n) (hr : r.val ≤ routers.val.length) :
    ∃ idx, discovery.Link.router_victim_loop now routers r = ok idx ∧
      r.val ≤ idx.val ∧ idx.val ≤ routers.val.length ∧
      (idx.val < routers.val.length → ∃ rt, routers.val[idx.val]? = some rt ∧
        rt.since.val + rt.lifetime_ms.val ≤ now.val) ∧
      (∀ j, r.val ≤ j → j < idx.val → ∀ rt, routers.val[j]? = some rt →
        now.val < rt.since.val + rt.lifetime_ms.val) := by
  induction n generalizing r with
  | zero =>
    have hlen : (Slice.len routers).val = routers.val.length := by simp [Slice.len]
    have hge : ¬ (r < Slice.len routers) := by
      intro hlt
      have h1 : r.val < (Slice.len routers).val := hlt
      omega
    refine ⟨Slice.len routers, ?_, ?_, ?_, ?_, ?_⟩
    · rw [discovery.Link.router_victim_loop.eq_1, ite_eq_right_of_eq_false _ _ (eq_false hge)]
    · rw [hlen]; exact hr
    · rw [hlen]
    · intro hlt; rw [hlen] at hlt; omega
    · intro j hj1 hj2; rw [hlen] at hj2; omega
  | succ m ih =>
    have hlen : (Slice.len routers).val = routers.val.length := by simp [Slice.len]
    have hlt_nat : r.val < routers.val.length := by omega
    have hlt : r < Slice.len routers := by scalar_tac
    obtain ⟨rt, hrt, hrtv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec routers r (by simp [Slice.length]; exact hlt_nat))
    have hget : routers.val[r.val]? = some rt := by
      rw [List.getElem?_eq_getElem hlt_nat, hrtv]
    by_cases hel : rt.since.val + rt.lifetime_ms.val ≤ now.val
    · refine ⟨r, ?_, le_refl _, le_of_lt hlt_nat, fun _ => ⟨rt, hget, hel⟩, fun j hj1 hj2 => by omega⟩
      rw [discovery.Link.router_victim_loop.eq_1, ite_eq_left_of_eq_true _ _ (eq_true hlt),
        hrt, Std.bind_ok, elapsed_spec, Std.bind_ok, decide_eq_true hel]
      rfl
    · have hlive_r : now.val < rt.since.val + rt.lifetime_ms.val := by omega
      have hr_bound : r.val + 1 ≤ Usize.max := by
        have hslice := routers.property
        have hmax := UScalar.max_USize_eq
        omega
      obtain ⟨r1, hr1, hr1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := r) (y := 1#usize) (by scalar_tac))
      have hr1_eq : r1.val = r.val + 1 := by scalar_tac
      obtain ⟨idx, hidx, hge_r1, hle_len, hfound, hbefore⟩ :=
        ih r1 (by omega) (by omega)
      refine ⟨idx, ?_, by omega, hle_len, hfound, ?_⟩
      · rw [discovery.Link.router_victim_loop.eq_1, ite_eq_left_of_eq_true _ _ (eq_true hlt),
          hrt, Std.bind_ok, elapsed_spec, Std.bind_ok, decide_eq_false hel,
          ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true), hr1, Std.bind_ok]
        exact hidx
      · intro j hj1 hj2 rt' hrt'
        by_cases hjr : j = r.val
        · subst hjr; rw [hget] at hrt'; cases hrt'; exact hlive_r
        · exact hbefore j (by omega) hj2 rt' hrt'

theorem router_victim_spec (s : lm.State) (now : U64) :
    ∃ idx, discovery.Link.router_victim lm.mem s now = ok idx ∧
      idx.val ≤ 2 ∧
      (idx.val < 2 →
        (∃ r, s.nd.routers.val[idx.val]? = some r ∧ r.address = 0#u128) ∨
        (∃ r, s.nd.routers.val[idx.val]? = some r ∧ r.address ≠ 0#u128 ∧
          r.since.val + r.lifetime_ms.val ≤ now.val)) ∧
      (idx.val = 2 →
        ∀ j < 2, ∀ r, s.nd.routers.val[j]? = some r →
          r.address ≠ 0#u128 ∧ now.val < r.since.val + r.lifetime_ms.val) ∧
      (∀ r, s.nd.routers.val[idx.val]? = some r → r.address = 0#u128 →
        ∀ j < idx.val, ∀ r', s.nd.routers.val[j]? = some r' → r'.address ≠ 0#u128) := by
  unfold discovery.Link.router_victim
  obtain ⟨emp, router_place_post⟩ := router_place_spec s 0#u128
  have hemp := router_place_post.run
  have hemp_le := router_place_post.le
  have hemp_lt := router_place_post.found
  have hemp_ne := router_place_post.before
  rw [hemp, Std.bind_ok, routers_len_eq, Std.bind_ok]
  by_cases hlt : emp < 2#usize
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    have hlt2 : emp.val < 2 := by scalar_tac
    exact ⟨emp, rfl, le_of_lt hlt2, fun _ => Or.inl (hemp_lt hlt2), fun h2 => by omega,
      fun _ _ _ j hj r' hr' => hemp_ne j hj r' hr'⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)]
    have hemp2 : emp.val = 2 := by
      have : ¬ (emp.val < 2) := fun h => hlt (by scalar_tac)
      omega
    simp only [link_places, Std.bind_ok]
    have hlen2 : s.nd.routers.to_slice.val.length = 2 := by
      simp [Array.val_to_slice]
    obtain ⟨idx, hidx, -, hidx_le, hfound, hbefore⟩ :=
      router_victim_loop_spec now s.nd.routers.to_slice 2 0#usize (by rw [hlen2]; rfl) (by rw [hlen2]; decide)
    rw [hlen2] at hidx_le hfound
    refine ⟨idx, hidx, hidx_le, fun hlt2 => ?_, fun heq2 j hj r hr => ?_, fun r hr hz => ?_⟩
    · obtain ⟨rt, hrt, hel⟩ := hfound hlt2
      have hrt' : s.nd.routers.val[idx.val]? = some rt := by simpa [Array.val_to_slice] using hrt
      exact Or.inr ⟨rt, hrt', hemp_ne idx.val (by omega) rt hrt', hel⟩
    · refine ⟨hemp_ne j (by omega) r hr, ?_⟩
      exact hbefore j (Nat.zero_le _) (by omega) r (by simpa [Array.val_to_slice] using hr)
    · have idxLt : idx.val < 2 := by
        have := List.getElem?_eq_some_iff.mp hr
        obtain ⟨lt, -⟩ := this
        rw [routers_len_2] at lt
        exact lt
      exact absurd hz (hemp_ne idx.val (by omega) r hr)

/-- The RFC state's Default Router List after `router` advertises Router
Lifetime `seconds` at `now` (RFC 4861 section 6.3.4): zero takes it off the
list with the destinations through it; otherwise it is listed until
`now + 1000 * seconds`. -/
def lifetimeListed (n : _root_.Link.Calls.NdState) (router : U128) (seconds : U16) (now : Nat) :
    _root_.Link.Calls.NdState :=
  if seconds = 0#u16 then
    { n with
      routers := fun x => if x = ip6Of router then none else n.routers x
      routerPlaces := _root_.Link.Calls.unlistRouter n.routerPlaces (ip6Of router)
      dest := if (n.routers (ip6Of router)).isSome then n.dest.dropRouter (ip6Of router) else n.dest }
  else
    { n with
      routers := fun x => if x = ip6Of router then some (now + 1000 * seconds.val) else n.routers x
      routerPlaces := if (n.routers (ip6Of router)).isNone then
          _root_.Link.Calls.listRouter n.routerPlaces (ip6Of router)
        else n.routerPlaces }

/-- The RFC state after the list changes as `lifetimeListed` says: when
`router` joined or left the list, IP is told of the default router `sel`
the link selects (`toldOf`). -/
def lifetimeTold (cap : Option Nat) (n : _root_.Link.Calls.NdState) (router : U128) (seconds : U16)
    (now : Nat) (sel : U128) : _root_.Link.Calls.NdState :=
  if (n.routers (ip6Of router)).isSome = ((lifetimeListed n router seconds now).routers (ip6Of router)).isSome then
    lifetimeListed n router seconds now
  else toldOf cap (lifetimeListed n router seconds now) (routerOf sel)

private theorem selectedRouter_preserved_by_change {s after : lm.State} {count : U64}
    (post : RoutersChangedPost s count after) :
    selectedRouter after.nd = selectedRouter s.nd := by
  rw [post.frame]
  rfl

/-- The exact lifetime update includes any parameter notice owed to IP. -/
abbrev RouterLifetimePost (c : _root_.Link.Calls.Config) (s : lm.State)
    (q : _root_.Link.Calls.State) (router : U128) (seconds : U16)
    (s' : lm.State) (fullOmit : Bool) : Prop :=
  discovery.Link.router_lifetime lm.mem s s.now router seconds = ok s' ∧
  s' = { s with
    nd := { s.nd with
      routers := s'.nd.routers
      dests := s'.nd.dests
      generation := s'.nd.generation
      router_told := s'.nd.router_told }
    due := s'.due
    owed_up := s'.owed_up
    owed_up_len := s'.owed_up_len } ∧
  (fullOmit = true ↔
    q.nd.routers (ip6Of router) = none ∧ 0 < seconds.val ∧
    _root_.Link.Calls.routersFull c q.nd s.now.val) ∧
  StateInv c s'
    (if fullOmit then q
     else { q with nd := lifetimeTold c.maxOwedUp q.nd router seconds s.now.val (selectedRouter s'.nd) })

/-- Pure spec for `discovery.Link.router_lifetime` when all prior routers are
live: returns `fullOmit = true` iff an unlisted positive-lifetime router finds
every place occupied by a live router, otherwise updates the list in place. -/
theorem router_lifetime_spec {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (router : U128) (seconds : U16)
    (hrouter_nz : router ≠ 0#u128)
    (hlive : ∀ r ∈ s.nd.routers.val, r.address ≠ 0#u128 → s.now.val < r.since.val + r.lifetime_ms.val) :
    ∃ s' fullOmit, RouterLifetimePost c s q router seconds s' fullOmit := by
  unfold RouterLifetimePost discovery.Link.router_lifetime
  obtain ⟨at0, router_place_post⟩ := router_place_spec s router
  have hat0 := router_place_post.run
  have hat0_le := router_place_post.le
  have hat0_lt := router_place_post.found
  have hat0_ne := router_place_post.before
  rw [hat0, Std.bind_ok]
  have hrlen2 : s.nd.routers.val.length = 2 := routers_len_2 s.nd
  by_cases hsec : seconds = 0#u16
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hsec), routers_len_eq, Std.bind_ok]
    have hnot_full : ¬ (q.nd.routers (ip6Of router) = none ∧ 0 < seconds.val ∧
        _root_.Link.Calls.routersFull c q.nd s.now.val) := by
      rintro ⟨-, hpos, -⟩; rw [hsec] at hpos; exact Nat.lt_irrefl 0 hpos
    by_cases hfound : at0 < 2#usize
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hfound)]
      have hat0_2 : at0.val < 2 := by scalar_tac
      obtain ⟨r0, hr0, hr0_eq⟩ := hat0_lt hat0_2
      simp only [link_places, Std.bind_ok]
      obtain ⟨sl1, hsl1, hsl1v⟩ := LinkStationSend.ok_of_spec
        (Slice.update_spec s.nd.routers.to_slice at0 nd.NO_ROUTER6 (by simp [Slice.length, Array.val_to_slice, hrlen2]; omega))
      let r_arr : Std.Array nd.Router6 2#usize := arrayMutBack s.nd.routers sl1
      have hr_arr_val : r_arr.val = s.nd.routers.val.set at0.val nd.NO_ROUTER6 := by
        have hb : sl1.val = s.nd.routers.val.set at0.val nd.NO_ROUTER6 := by rw [hsl1v, slice_set_val, Array.val_to_slice]
        rw [arrayMutBack_val s.nd.routers sl1 (by rw [hb, List.length_set, hrlen2]; rfl), hb]
      obtain ⟨n1, drop_router_post⟩ := drop_router_spec { s.nd with routers := r_arr } router
      have hdrop := drop_router_post.run
      have hn1_eq := drop_router_post.frame
      have hdrop_map := drop_router_post.dests_map
      let s' : lm.State := { s with nd := n1 }
      obtain ⟨notified, notice⟩ := routers_changed_spec s' 1#u64
        inv.owed_up_start_lt inv.owed_up_len_le inv.notice_places.room.notices
        (by change n1.router_next.val < 2; rw [hn1_eq]; exact inv.router_next.2)
      have hrl_exec : (let (s1, as_mut_back) := (s.nd.routers.to_slice, arrayMutBack s.nd.routers)
          do
          let s2 ← Slice.update s1 at0 nd.NO_ROUTER6
          let n ← nd.Nd.drop_router lm.mem { s.nd with routers := as_mut_back s2 } router
          discovery.Link.routers_changed lm.mem { s with nd := n } 1#u64) = ok notified := by
        simp only [hsl1, Std.bind_ok]
        change (do
          let n ← nd.Nd.drop_router lm.mem { s.nd with routers := r_arr } router
          discovery.Link.routers_changed lm.mem { s with nd := n } 1#u64) = ok notified
        rw [hdrop, Std.bind_ok]
        exact notice.run
      have hwas_some : (q.nd.routers (ip6Of router)).isSome = true := by
        have h := is_router_iff inv router
        rw [is_router_spec, ok.injEq] at h
        rw [← h, decide_eq_true_eq]
        exact ⟨hrouter_nz, r0, List.mem_of_getElem? hr0, hr0_eq⟩
      have hnd_eq : s'.nd = { s.nd with routers := r_arr, dests := n1.dests, generation := s'.nd.generation } := by
        cases n1; simp only [nd.Nd.mk.injEq] at hn1_eq
        rcases hn1_eq with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, -, rfl, rfl, rfl, rfl, rfl, rfl⟩
        rfl
      have hn1_dmap : n1.dests.val = s.nd.dests.val.map (fun d => if d.hop = router then nd.NO_DEST6 else d) :=
        hdrop_map hrouter_nz
      have hnodup_r' : ∀ i j, i < 2 → j < 2 → i ≠ j →
          ∀ r1 r2, s'.nd.routers.val[i]? = some r1 → s'.nd.routers.val[j]? = some r2 →
            r1.address ≠ 0#u128 → r2.address ≠ 0#u128 → r1.address ≠ r2.address := by
        intro i j hi hj hij r1 r2 hr1 hr2 h1nz h2nz
        have hrs : s'.nd.routers = r_arr := by rw [hnd_eq]
        rw [hrs, hr_arr_val] at hr1 hr2
        by_cases hi0 : i = at0.val
        · subst hi0; rw [List.getElem?_set_self (by omega)] at hr1; cases hr1; simp [LinkEffect.no_router6_eq] at h1nz
        · rw [List.getElem?_set_ne (Ne.symm hi0)] at hr1
          by_cases hj0 : j = at0.val
          · subst hj0; rw [List.getElem?_set_self (by omega)] at hr2; cases hr2; simp [LinkEffect.no_router6_eq] at h2nz
          · rw [List.getElem?_set_ne (Ne.symm hj0)] at hr2
            exact inv.routers_nodup i j hi hj hij r1 r2 hr1 hr2 h1nz h2nz
      have hrouters_eq' : ∀ a, (if a = ip6Of router then none else q.nd.routers a) =
          (s'.nd.routers.val.find? (fun r => r.address != 0#u128 && decide (ip6Of r.address = a))).map
            (fun r => r.since.val + r.lifetime_ms.val) := by
        intro a
        have hrs : s'.nd.routers = r_arr := by rw [hnd_eq]
        rw [hrs, hr_arr_val]
        rw [find?_set_key nd.Router6.address s.nd.routers.val at0.val nd.NO_ROUTER6 (by omega)
          (fun i j hi hj hij x y hx hy h1 h2 => inv.routers_nodup i j (by omega) (by omega) hij x y hx hy h1 h2)
          (fun h => by simp [LinkEffect.no_router6_eq] at h) a]
        have hr0_el : s.nd.routers.val[at0.val]'(by omega) = r0 := by
          have h := List.getElem?_eq_getElem (by omega : at0.val < s.nd.routers.val.length)
          rw [hr0] at h; exact Option.some.inj h.symm
        rw [hr0_el, hr0_eq]
        by_cases ha : a = ip6Of router
        · subst ha; simp [LinkEffect.no_router6_eq, hrouter_nz]
        · have hne : ip6Of router ≠ a := fun e => ha e.symm
          simp [LinkEffect.no_router6_eq, ha, hne, inv.routers_eq]
      have hrouters_f' : ∀ r ∈ s'.nd.routers.val, r.address ≠ 0#u128 →
          r.since.val ≤ s.now.val ∧ r.until.val = activeAt (r.since.val + r.lifetime_ms.val) := by
        intro r hr hnz
        have hrs : s'.nd.routers = r_arr := by rw [hnd_eq]
        rw [hrs, hr_arr_val] at hr
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
        have hj2 : j < s.nd.routers.val.length := by simpa using hj
        by_cases hja : j = at0.val
        · subst hja; rw [List.getElem_set_self] at hnz; simp [LinkEffect.no_router6_eq] at hnz
        · rw [List.getElem_set_ne (Ne.symm hja)] at hnz ⊢
          exact inv.routers_fields _ (List.getElem_mem hj2) hnz
      have hdests_nodup' : ∀ i j, i < 8 → j < 8 → i ≠ j →
          ∀ d1 d2, s'.nd.dests.val[i]? = some d1 → s'.nd.dests.val[j]? = some d2 →
            d1.destination ≠ 0#u128 → d2.destination ≠ 0#u128 → d1.destination ≠ d2.destination := by
        intro i j hi hj hij d1 d2 hd1 hd2 h1nz h2nz
        have hds : s'.nd.dests = n1.dests := by rw [hnd_eq]
        rw [hds, hn1_dmap, List.getElem?_map] at hd1 hd2
        cases h1 : s.nd.dests.val[i]? with
        | none => rw [h1] at hd1; simp at hd1
        | some x1 =>
          rw [h1] at hd1; simp only [Option.map_some, Option.some.injEq] at hd1
          cases h2 : s.nd.dests.val[j]? with
          | none => rw [h2] at hd2; simp at hd2
          | some x2 =>
            rw [h2] at hd2; simp only [Option.map_some, Option.some.injEq] at hd2
            split_ifs at hd1 with hh1
            · subst hd1; simp [LinkEffect.no_dest6_eq] at h1nz
            · split_ifs at hd2 with hh2
              · subst hd2; simp [LinkEffect.no_dest6_eq] at h2nz
              · subst hd1; subst hd2; exact inv.dests_nodup i j hi hj hij x1 x2 h1 h2 h1nz h2nz
      have hdests_nm' : ∀ d ∈ s'.nd.dests.val, d.destination ≠ 0#u128 →
          d.destination.val / 2 ^ 120 ≠ 0xff ∧ d.hop ≠ 0#u128 ∧ d.hop.val / 2 ^ 120 ≠ 0xff := by
        intro d hd hnz
        have hds : s'.nd.dests = n1.dests := by rw [hnd_eq]
        rw [hds, hn1_dmap] at hd
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
        split_ifs at hnz ⊢ with hh
        · simp [LinkEffect.no_dest6_eq] at hnz
        · exact inv.dests_nonmcast x hx hnz
      have hdests_eq' : ∀ a,
          (if (q.nd.routers (ip6Of router)).isSome then q.nd.dest.dropRouter (ip6Of router) else q.nd.dest) a =
          (s'.nd.dests.val.find? (fun d => d.destination != 0#u128 && decide (ip6Of d.destination = a))).map
            (fun d => ip6Of d.hop) := by
        intro a
        have hds : s'.nd.dests = n1.dests := by rw [hnd_eq]
        rw [hwas_some, hds, hn1_dmap, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
        rw [dests_find?_drop_router s.nd.dests.val router
          (fun i j hi hj hij x y hx hy h1 h2 => inv.dests_nodup i j (by rw [dests_len_8] at hi; exact hi) (by rw [dests_len_8] at hj; exact hj) hij x y hx hy h1 h2) a]
        unfold _root_.Link.Nd.Host.DestinationCache.dropRouter
        rw [inv.dests_eq a]
      let removed : _root_.Link.Calls.State := { q with nd := { q.nd with
        routers := fun x => if x = ip6Of router then none else q.nd.routers x
        routerPlaces := _root_.Link.Calls.unlistRouter q.nd.routerPlaces (ip6Of router)
        dest := if (q.nd.routers (ip6Of router)).isSome then q.nd.dest.dropRouter (ip6Of router) else q.nd.dest } }
      have hr0_get : s.nd.routers.val[at0.val]'(by omega) = r0 := by
        have h := List.getElem?_eq_getElem (by omega : at0.val < s.nd.routers.val.length)
        rw [hr0] at h; exact Option.some.inj h.symm
      have hat0_ne' : ∀ j (hj : j < s.nd.routers.val.length), j ≠ at0.val →
          (s.nd.routers.val[j]).address ≠ router := by
        intro j hj hji e
        have hj2 : j < 2 := by rw [hrlen2] at hj; exact hj
        exact inv.routers_nodup j at0.val hj2 hat0_2 hji _ r0 (List.getElem?_eq_getElem hj) hr0
          (by rw [e]; exact hrouter_nz) (by rw [hr0_eq]; exact hrouter_nz) (e.trans hr0_eq.symm)
      have hplaces' : _root_.Link.Calls.unlistRouter q.nd.routerPlaces (ip6Of router) =
          s'.nd.routers.val.map (fun r => routerOf r.address) := by
        have hrs : s'.nd.routers = r_arr := by rw [hnd_eq]
        rw [hrs, hr_arr_val, inv.router_places, unlist_places _ router hrouter_nz,
          set_eq_map_remove _ at0.val router (by omega) (by rw [hr0_get]; exact hr0_eq)
            (fun j hj hji e => hat0_ne' j hj hji e)]
      have removedInv : StateInv c s' removed :=
        (LinkStateFrame.inv_frame inv [.ndRouters, .ndGeneration, .ndDests] [.ndRouters, .ndRouterPlaces, .ndDest]
          (by frame_same [hnd_eq])
          (by frame_same)
          (by
            state_frame_rest
            case routerPlaces => exact hplaces'
            case routersNodup => exact hnodup_r'
            case routersEq => exact hrouters_eq'
            case routersFields => exact hrouters_f'
            case destsNodup => exact hdests_nodup'
            case destsNonmcast => exact hdests_nm'
            case destsEq => exact hdests_eq'
            case dueBoundFld =>
              obtain ⟨h1, h2, h3, h4⟩ := inv.due_bound
              refine ⟨by rw [hnd_eq]; exact h1, by rw [hnd_eq]; exact h2, by rw [hnd_eq]; exact h3, ?_⟩
              intro r hr hnz
              have hrs : s'.nd.routers = r_arr := by rw [hnd_eq]
              rw [hrs, hr_arr_val] at hr
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
              have hj2 : j < s.nd.routers.val.length := by simpa using hj
              by_cases hja : j = at0.val
              · subst hja; rw [List.getElem_set_self] at hnz; simp [LinkEffect.no_router6_eq] at hnz
              · rw [List.getElem_set_ne (Ne.symm hja)] at hnz ⊢
                exact h4 _ (List.getElem_mem hj2) hnz))
      refine ⟨notified, false, hrl_exec, ?_, ⟨by simp, fun h => (hnot_full h).elim⟩, ?_⟩
      · rw [notice.frame]
        simp only [s']
        congr 1
        rw [hn1_eq]
      · have related := notice.stateInv removedInv
        rw [selectedRouter_preserved_by_change notice]
        have listedEq : lifetimeListed q.nd router seconds s.now.val = removed.nd := by
          rw [lifetimeListed, ite_eq_left hsec]
        have htold : lifetimeTold c.maxOwedUp q.nd router seconds s.now.val (selectedRouter s'.nd) =
            toldOf c.maxOwedUp removed.nd (routerOf (selectedRouter s'.nd)) := by
          rw [lifetimeTold, listedEq, ite_eq_right (by simp [removed, hwas_some])]
        rw [ite_eq_right Bool.false_ne_true, htold]
        exact related
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hfound)]
      have hat0_2 : at0.val = 2 := by
        have : ¬ (at0.val < 2) := fun h => hfound (by scalar_tac)
        omega
      have hnone : q.nd.routers (ip6Of router) = none := by
        rw [inv.routers_eq, Option.map_eq_none_iff, List.find?_eq_none]
        intro r hr
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
        have hne := hat0_ne j (by omega) _ (List.getElem?_eq_getElem hj)
        simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, not_and]
        intro _ heq; exact hne (ip6Of_inj heq)
      have habsent : some (ip6Of router) ∉ q.nd.routerPlaces := fun mem => by
        have listed := (placesAgree_of_inv inv (ip6Of router)).mpr mem
        rw [hnone] at listed
        cases listed
      have hplacesSame := unlist_absent q.nd.routerPlaces (ip6Of router) habsent
      have hq_id : { q with nd := { q.nd with
          routers := fun x => if x = ip6Of router then none else q.nd.routers x
          routerPlaces := _root_.Link.Calls.unlistRouter q.nd.routerPlaces (ip6Of router) } } = q := by
        rw [hplacesSame]
        cases q with
        | mk arp a4 d nd =>
          dsimp only; congr 1
          cases nd; dsimp only; congr 1
          funext a; split_ifs with ha
          · subst ha; exact hnone.symm
          · rfl
      refine ⟨s, false, rfl, rfl, ⟨by simp, fun h => (hnot_full h).elim⟩, ?_⟩
      have listedEq : lifetimeListed q.nd router seconds s.now.val = q.nd := by
        rw [lifetimeListed, ite_eq_left hsec, hnone]
        exact congrArg _root_.Link.Calls.State.nd hq_id
      simp only [Bool.false_eq_true, ↓reduceIte, lifetimeTold, listedEq]
      exact inv
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hsec)]
    have hsec_pos : 0 < seconds.val := by
      by_contra h0; apply hsec; apply UScalar.eq_of_val_eq
      have h0v : (0#u16).val = 0 := rfl; omega
    simp only [lift, Std.bind_ok]
    have hcast_val : (UScalar.cast .U64 seconds).val = seconds.val := by
      have hb := seconds.hBounds; simp [UScalarTy.numBits] at hb
      simp only [UScalar.cast_val_eq, UScalarTy.numBits]
      exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨life, hlm, hlmv⟩ := LinkStationSend.ok_of_spec
      (U64.mul_spec (x := 1000#u64) (y := UScalar.cast .U64 seconds) (by
        have hsb := seconds.hBounds; have hm64 := u64_max_nat; simp [UScalarTy.numBits] at hsb
        have h1000 : (1000#u64).val = 1000 := rfl
        rw [h1000, hcast_val]; omega))
    have hlm_val : life.val = 1000 * seconds.val := by
      have : (1000#u64).val = 1000 := rfl
      rw [hlmv, this, hcast_val]
    rw [hlm, Std.bind_ok]
    obtain ⟨unt, hunt, huntv, _⟩ := active_at_val (core.num.U64.saturating_add s.now life)
    have hunt_val : unt.val = activeAt (s.now.val + life.val) := by
      rw [huntv, Library.u64_saturating_add_val]; unfold activeAt; omega
    rw [hunt, Std.bind_ok, routers_len_eq, Std.bind_ok]
    -- Helper: write `{ address := router, since := s.now, lifetime_ms := life, until := unt }` into `at1 < 2`
    -- (either an empty slot when unlisted or the existing slot `at0` when listed) and schedule `unt`.
    have hwrite : ∀ (at1 : Usize) (added : Bool),
        at1.val < 2 →
        (∀ j < 2, j ≠ at1.val → ∀ r, s.nd.routers.val[j]? = some r → r.address ≠ router) →
        (∀ r, s.nd.routers.val[at1.val]? = some r → r.address = 0#u128 ∨ r.address = router) →
        (added = true → (∀ r, s.nd.routers.val[at1.val]? = some r → r.address = 0#u128) ∧
          ∀ j < at1.val, ∀ r, s.nd.routers.val[j]? = some r → r.address ≠ 0#u128) →
        (added = false → ∀ r, s.nd.routers.val[at1.val]? = some r → r.address = router) →
        ∃ s',
          (do
            let (s1_, as_mut_back) ← lm.mem.coreconvertAsMutSelf_Routers6SliceRouter6Inst.as_mut s.nd.routers
            let (_, indexBack) ← Slice.index_mut_usize s1_ at1
            let slot := indexBack { address := router, since := s.now, lifetime_ms := life, «until» := unt }
            let t := { s with nd := { s.nd with routers := as_mut_back slot } }
            let ready ← if added then discovery.Link.routers_changed lm.mem t 1#u64 else ok t
            Link.schedule lm.mem ready unt) = ok s' ∧
          s' = { s with
            nd := { s.nd with
              routers := s'.nd.routers
              dests := s'.nd.dests
              generation := s'.nd.generation
              router_told := s'.nd.router_told }
            due := s'.due
            owed_up := s'.owed_up
            owed_up_len := s'.owed_up_len } ∧
          StateInv c s'
            (let installed : _root_.Link.Calls.NdState := { q.nd with
                routers := fun x => if x = ip6Of router then some (s.now.val + 1000 * seconds.val) else q.nd.routers x
                routerPlaces := if added then _root_.Link.Calls.listRouter q.nd.routerPlaces (ip6Of router)
                  else q.nd.routerPlaces }
             { q with nd := if added then toldOf c.maxOwedUp installed (routerOf (selectedRouter s'.nd)) else installed }) := by
      intro at1 added hat1_lt hother hslot hfirst hsame
      obtain ⟨⟨_, restore⟩, index, _, writes⟩ := LinkStationSend.ok_of_spec
        (Slice.index_mut_usize_spec s.nd.routers.to_slice at1
          (by simp [Slice.length, Array.val_to_slice, hrlen2]; omega))
      let row : nd.Router6 := ⟨router, s.now, life, unt⟩
      let r_arr := arrayMutBack s.nd.routers (restore row)
      have hr_arr_val : r_arr.val = s.nd.routers.val.set at1.val row := by
        have bytes : (restore row).val = s.nd.routers.val.set at1.val row := by
          rw [congrFun writes row, slice_set_val, Array.val_to_slice]
        exact (arrayMutBack_val _ _ (by rw [bytes, List.length_set, hrlen2]; rfl)).trans bytes
      let s1 : lm.State := { s with nd := { s.nd with routers := r_arr } }
      have hs' := schedule_spec s1 unt
      let s' : lm.State := { s1 with due := if unt < s1.due then unt else s1.due }
      have hs'_due_val : s'.due.val = min s.due.val unt.val := by
        change (if unt < s.due then unt else s.due).val = min s.due.val unt.val
        by_cases h : unt < s.due
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]; have : unt.val < s.due.val := h; omega
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]; have : s.due.val ≤ unt.val := Nat.not_lt.mp h; omega
      have hs'_nd : s'.nd = { s.nd with routers := r_arr } := rfl
      have hnodup_r' : ∀ i j, i < 2 → j < 2 → i ≠ j →
          ∀ r1 r2, s'.nd.routers.val[i]? = some r1 → s'.nd.routers.val[j]? = some r2 →
            r1.address ≠ 0#u128 → r2.address ≠ 0#u128 → r1.address ≠ r2.address := by
        intro i j hi hj hij r1 r2 hr1 hr2 h1nz h2nz
        have hrs : s'.nd.routers = r_arr := by rw [hs'_nd]
        rw [hrs, hr_arr_val] at hr1 hr2
        by_cases hi1 : i = at1.val
        · subst hi1; rw [List.getElem?_set_self (by omega)] at hr1; cases hr1
          rw [List.getElem?_set_ne hij] at hr2
          exact Ne.symm (hother j hj (Ne.symm hij) r2 hr2)
        · rw [List.getElem?_set_ne (Ne.symm hi1)] at hr1
          by_cases hj1 : j = at1.val
          · subst hj1; rw [List.getElem?_set_self (by omega)] at hr2; cases hr2
            exact hother i hi hi1 r1 hr1
          · rw [List.getElem?_set_ne (Ne.symm hj1)] at hr2
            exact inv.routers_nodup i j hi hj hij r1 r2 hr1 hr2 h1nz h2nz
      have hrouters_eq' : ∀ a,
          (if a = ip6Of router then some (s.now.val + 1000 * seconds.val) else q.nd.routers a) =
          (s'.nd.routers.val.find? (fun r => r.address != 0#u128 && decide (ip6Of r.address = a))).map
            (fun r => r.since.val + r.lifetime_ms.val) := by
        intro a
        have hrs : s'.nd.routers = r_arr := by rw [hs'_nd]
        rw [hrs, hr_arr_val]
        rw [find?_set_key nd.Router6.address s.nd.routers.val at1.val
          { address := router, since := s.now, lifetime_ms := life, «until» := unt } (by omega)
          (fun i j hi hj hij x y hx hy h1 h2 => inv.routers_nodup i j (by omega) (by omega) hij x y hx hy h1 h2)
          (fun _ j hj hjne x hx => hother j (by omega) hjne x hx) a]
        have hcur := hslot (s.nd.routers.val[at1.val]'(by omega)) (List.getElem?_eq_getElem (by omega))
        rcases hcur with hz | heq
        · rw [hz]
          by_cases ha : a = ip6Of router
          · subst ha; simp [hrouter_nz, hlm_val]
          · have hne : ip6Of router ≠ a := fun e => ha e.symm
            simp [ha, hne, inv.routers_eq]
        · rw [heq]
          by_cases ha : a = ip6Of router
          · subst ha; simp [hrouter_nz, hlm_val]
          · have hne : ip6Of router ≠ a := fun e => ha e.symm
            simp [ha, hne, inv.routers_eq]
      have hrouters_f' : ∀ r ∈ s'.nd.routers.val, r.address ≠ 0#u128 →
          r.since.val ≤ s.now.val ∧ r.until.val = activeAt (r.since.val + r.lifetime_ms.val) := by
        intro r hr hnz
        have hrs : s'.nd.routers = r_arr := by rw [hs'_nd]
        rw [hrs, hr_arr_val] at hr
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
        have hj2 : j < s.nd.routers.val.length := by simpa using hj
        by_cases hja : j = at1.val
        · subst hja; rw [List.getElem_set_self]; exact ⟨le_refl _, hunt_val⟩
        · rw [List.getElem_set_ne (Ne.symm hja)] at hnz ⊢
          exact inv.routers_fields _ (List.getElem_mem hj2) hnz
      have hdue' : dueBound s' := by
        obtain ⟨h1, h2, h3, h4⟩ := inv.due_bound
        have hs'_due_le : s'.due.val ≤ s.due.val ∧ s'.due.val ≤ unt.val := by omega
        refine ⟨by rw [hs'_nd]; dsimp only; omega,
                fun i hi o ho ht => by rw [hs'_nd] at hi ho; exact Nat.le_trans hs'_due_le.1 (h2 i hi o ho ht),
                fun n hn hnz => by
                  rw [hs'_nd] at hn ⊢
                  obtain ⟨ha, hb⟩ := h3 n hn hnz
                  exact ⟨Nat.le_trans hs'_due_le.1 ha, fun hwn => Nat.le_trans hs'_due_le.1 (hb hwn)⟩,
                fun r hr hnz => ?_⟩
        have hrs : s'.nd.routers = r_arr := by rw [hs'_nd]
        rw [hrs, hr_arr_val] at hr
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
        have hj2 : j < s.nd.routers.val.length := by simpa using hj
        by_cases hja : j = at1.val
        · subst hja; rw [List.getElem_set_self]; exact hs'_due_le.2
        · rw [List.getElem_set_ne (Ne.symm hja)] at hnz ⊢
          exact Nat.le_trans hs'_due_le.1 (h4 _ (List.getElem_mem hj2) hnz)
      let installed : _root_.Link.Calls.State := { q with nd := { q.nd with
        routers := fun x => if x = ip6Of router then some (s.now.val + 1000 * seconds.val) else q.nd.routers x
        routerPlaces := if added then _root_.Link.Calls.listRouter q.nd.routerPlaces (ip6Of router)
          else q.nd.routerPlaces } }
      have hat1_len : at1.val < s.nd.routers.val.length := by rw [hrlen2]; exact hat1_lt
      have hplaces' : installed.nd.routerPlaces = s'.nd.routers.val.map (fun r => routerOf r.address) := by
        have hrs : s'.nd.routers = r_arr := by rw [hs'_nd]
        rw [hrs, hr_arr_val]
        cases added with
        | true =>
          obtain ⟨empty, first⟩ := hfirst rfl
          change _root_.Link.Calls.listRouter q.nd.routerPlaces (ip6Of row.address) = _
          rw [inv.router_places]
          exact list_places _ at1.val row hat1_len hrouter_nz
            (empty _ (List.getElem?_eq_getElem hat1_len))
            (fun j hj => first j hj _ (List.getElem?_eq_getElem _))
        | false =>
          change q.nd.routerPlaces = _
          rw [inv.router_places]
          exact (refresh_places _ at1.val row hat1_len (hsame rfl _ (List.getElem?_eq_getElem hat1_len))).symm
      have scheduledInv : StateInv c s' installed := by
        have hsf : LinkRecord.Keeps [.due, .ndRouters] s s' := by frame_same [hs'_nd]
        exact
          (LinkStateFrame.inv_frame inv [.due, .ndRouters] [.ndRouters, .ndRouterPlaces]
            (by frame_same using hsf)
            (by frame_same)
            (by
              state_frame_rest
              case routerPlaces => exact hplaces'
              case routersNodup => exact hnodup_r'
              case routersEq => exact hrouters_eq'
              case routersFields => rw [hsf.now]; exact hrouters_f'
              case dueBoundFld => exact hdue'))
      cases added with
      | false =>
        refine ⟨s', ?_, rfl, ?_⟩
        · simp only [link_places, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
          change (do
            let (_, back) ← s.nd.routers.to_slice.index_mut_usize at1
            Link.schedule lm.mem { s with nd := { s.nd with routers := arrayMutBack s.nd.routers (back row) } } unt) = ok s'
          rw [index, Std.bind_ok]
          exact hs'
        · exact scheduledInv
      | true =>
        obtain ⟨notified, notice⟩ := routers_changed_spec s1 1#u64
          inv.owed_up_start_lt inv.owed_up_len_le inv.notice_places.room.notices
          inv.router_next.2
        let result : lm.State := { notified with due := s'.due }
        have dueSame : notified.due = s1.due := by rw [notice.frame]
        have ret : Link.schedule lm.mem notified unt = ok result := by
          rw [schedule_spec, dueSame]
        have sameRouter : selectedRouter result.nd = selectedRouter s1.nd := by
          change selectedRouter notified.nd = selectedRouter s1.nd
          exact selectedRouter_preserved_by_change notice
        refine ⟨result, ?_, ?_, ?_⟩
        · simp only [link_places, Std.bind_ok, ↓reduceIte]
          change (do
            let (_, back) ← s.nd.routers.to_slice.index_mut_usize at1
            let ready ← discovery.Link.routers_changed lm.mem
              { s with nd := { s.nd with routers := arrayMutBack s.nd.routers (back row) } } 1#u64
            Link.schedule lm.mem ready unt) = ok result
          rw [index, Std.bind_ok]
          change (do
            let ready ← discovery.Link.routers_changed lm.mem s1 1#u64
            Link.schedule lm.mem ready unt) = ok result
          rw [notice.run, Std.bind_ok]
          exact ret
        · unfold result
          rw [notice.frame]
        · have changedFrame : LinkRecord.Keeps [.ndGeneration, .ndRouterTold, .owedUp, .owedUpLen] s' result := by
            unfold result s'
            rw [notice.frame]
            frame_same
          rw [sameRouter]
          exact stateInv_told scheduledInv (by frame_same using changedFrame) notice.len_le
            notice.router_told notice.ring notice.places
    by_cases hnotfound : at0 = 2#usize
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hnotfound)]
      have hat0_2 : at0.val = 2 := by rw [hnotfound]; rfl
      have hnone : q.nd.routers (ip6Of router) = none := by
        rw [inv.routers_eq, Option.map_eq_none_iff, List.find?_eq_none]
        intro r hr
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
        have hne := hat0_ne j (by omega) _ (List.getElem?_eq_getElem hj)
        simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, not_and]
        intro _ heq; exact hne (ip6Of_inj heq)
      obtain ⟨at2, hat2, hat2_le, hvic_lt, hvic_eq, hvic_first⟩ := router_victim_spec s s.now
      rw [hat2, Std.bind_ok]
      by_cases hfull_at : at2 = 2#usize
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hfull_at)]
        have hall := hvic_eq (by rw [hfull_at]; rfl)
        let r0 := s.nd.routers.val[0]'(by omega)
        let r1 := s.nd.routers.val[1]'(by omega)
        have hr0_get : s.nd.routers.val[0]? = some r0 := List.getElem?_eq_getElem (by omega)
        have hr1_get : s.nd.routers.val[1]? = some r1 := List.getElem?_eq_getElem (by omega)
        obtain ⟨hr0_nz, hr0_live⟩ := hall 0 (by omega) r0 hr0_get
        obtain ⟨hr1_nz, hr1_live⟩ := hall 1 (by omega) r1 hr1_get
        have hr01_ne : r0.address ≠ r1.address :=
          inv.routers_nodup 0 1 (by omega) (by omega) (by omega) r0 r1 hr0_get hr1_get hr0_nz hr1_nz
        have hq_r : ∀ (k : Nat) (hk : k < 2),
            let rk := s.nd.routers.val[k]'(by omega)
            rk.address ≠ 0#u128 →
            q.nd.routers (ip6Of rk.address) = some (rk.since.val + rk.lifetime_ms.val) := by
          intro k hk rk hrk_nz
          rw [inv.routers_eq]
          have hf : s.nd.routers.val.find? (fun r => r.address != 0#u128 && decide (ip6Of r.address = ip6Of rk.address)) = some rk := by
            rw [List.find?_eq_some_iff_getElem]
            refine ⟨by simp [hrk_nz], k, by omega, rfl, fun j hj => ?_⟩
            rw [Bool.not_eq_true', Bool.eq_false_iff]
            intro ht; simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at ht
            exact inv.routers_nodup j k (by omega) hk (by omega) _ _
              (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem (by omega))
              ht.1 hrk_nz (ip6Of_inj ht.2)
          rw [hf]; rfl
        have hrf : _root_.Link.Calls.routersFull c q.nd s.now.val := by
          refine ⟨2, inv.maxRouters_eq, Nat.le_refl _, [ip6Of r0.address, ip6Of r1.address], ?_, rfl, ?_⟩
          · rw [List.nodup_cons]
            exact ⟨by simp [show ip6Of r0.address ≠ ip6Of r1.address from fun e => hr01_ne (ip6Of_inj e)],
              List.nodup_singleton _⟩
          · intro r hr
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl
            · rw [hq_r 0 (by omega) hr0_nz]; simp; exact hr0_live
            · rw [hq_r 1 (by omega) hr1_nz]; simp; exact hr1_live
        refine ⟨s, true, rfl, rfl, ⟨fun _ => ⟨hnone, hsec_pos, hrf⟩, fun _ => rfl⟩, ?_⟩
        simp only [↓reduceIte]; exact inv
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hfull_at)]
        have hat2_lt : at2.val < 2 := by
          have : at2.val ≠ 2 := fun e => hfull_at (UScalar.eq_of_val_eq e)
          omega
        simp only [link_places, Std.bind_ok]
        obtain ⟨rv, hrv, hrvv⟩ := LinkStationSend.ok_of_spec
          (Slice.index_usize_spec s.nd.routers.to_slice at2 (by simp [Slice.length, Array.val_to_slice, hrlen2]; omega))
        rw [hrv, Std.bind_ok]
        have hget_v : s.nd.routers.val[at2.val]? = some rv := by
          rw [List.getElem?_eq_getElem (by omega)]; simp only [Array.val_to_slice] at hrvv; rw [hrvv]
        have hrv_z : rv.address = 0#u128 := by
          rcases hvic_lt hat2_lt with ⟨r', hr', hz⟩ | ⟨r', hr', hnz, hel⟩
          · rw [hget_v] at hr'; cases hr'; exact hz
          · have hl := hlive r' (List.mem_of_getElem? hr') hnz; omega
        have hrv_nzb : ¬ ((rv.address != 0#u128) = true) := by simp [hrv_z]
        rw [ite_eq_right_of_eq_false _ _ (eq_false hrv_nzb), Std.bind_ok]
        have hnot_rf : ¬ _root_.Link.Calls.routersFull c q.nd s.now.val := by
          rintro ⟨lim, hlim, -, rs, hnd, hlen, hrlive⟩
          rw [inv.maxRouters_eq] at hlim; cases hlim
          match rs, hnd, hlen with
          | [a, b], hnd, _ =>
            have honly : ∀ x ∈ [a, b], x = ip6Of (s.nd.routers.val[1 - at2.val]'(by omega)).address := by
              intro x hx
              have hlx := hrlive x hx
              rw [inv.routers_eq] at hlx
              cases hfind : s.nd.routers.val.find? (fun r => r.address != 0#u128 && decide (ip6Of r.address = x)) with
              | none => rw [hfind] at hlx; simp at hlx
              | some rf =>
                have hmem := List.mem_of_find?_eq_some hfind
                have hpred := List.find?_some hfind
                simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hpred
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmem
                have hjne : j ≠ at2.val := by
                  intro hjeq; subst hjeq
                  have hge := List.getElem?_eq_getElem hj
                  rw [hget_v] at hge; cases hge; exact hpred.1 hrv_z
                have hjeq : j = 1 - at2.val := by omega
                subst hjeq; exact hpred.2.symm
            have ha := honly a (by simp)
            have hb := honly b (by simp)
            rw [ha, hb] at hnd; simp at hnd
        have hnot_full : ¬ (q.nd.routers (ip6Of router) = none ∧ 0 < seconds.val ∧
            _root_.Link.Calls.routersFull c q.nd s.now.val) := fun ⟨_, _, h⟩ => hnot_rf h
        obtain ⟨s', hrun', hs'_eq, hinv'⟩ :=
          hwrite at2 true hat2_lt
            (fun j hj _ r hr => hat0_ne j (by omega) r hr)
            (fun r hr => by rw [hget_v] at hr; cases hr; exact Or.inl hrv_z)
            (fun _ => ⟨fun r hr => by rw [hget_v] at hr; cases hr; exact hrv_z,
              fun j hj r hr => hvic_first rv hget_v hrv_z j hj r hr⟩)
            (fun h => by cases h)
        refine ⟨s', false, ?_, hs'_eq, ⟨by simp, fun h => (hnot_full h).elim⟩, ?_⟩
        · simpa only [hnotfound, ↓reduceIte, array_as_mut_eq, uncurry_apply_pair, Std.bind_ok] using hrun'
        · simpa only [Bool.false_eq_true, ↓reduceIte, lifetimeTold, hnone, Option.isSome_none,
            Option.isNone_none, lifetimeListed, hsec, Option.isSome_some] using hinv'
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hnotfound)]
      have hat0_lt2 : at0.val < 2 := by
        have : at0.val ≠ 2 := fun e => hnotfound (UScalar.eq_of_val_eq e)
        omega
      obtain ⟨r0, hr0, hr0_eq⟩ := hat0_lt hat0_lt2
      have hwas_some : (q.nd.routers (ip6Of router)).isSome = true := by
        have h := is_router_iff inv router
        rw [is_router_spec, ok.injEq] at h
        rw [← h, decide_eq_true_eq]
        exact ⟨hrouter_nz, r0, List.mem_of_getElem? hr0, hr0_eq⟩
      have hnot_full : ¬ (q.nd.routers (ip6Of router) = none ∧ 0 < seconds.val ∧
          _root_.Link.Calls.routersFull c q.nd s.now.val) := by
        rintro ⟨hnone, -⟩; rw [hnone] at hwas_some; cases hwas_some
      have hother : ∀ j < 2, j ≠ at0.val → ∀ r, s.nd.routers.val[j]? = some r → r.address ≠ router := by
        intro j hj hjne r hr heq
        exact inv.routers_nodup j at0.val hj hat0_lt2 hjne r r0 hr hr0
          (heq ▸ hrouter_nz) (hr0_eq ▸ hrouter_nz) (heq.trans hr0_eq.symm)
      obtain ⟨s', hrun', hs'_eq, hinv'⟩ :=
        hwrite at0 false hat0_lt2 hother
          (fun r hr => by rw [hr0] at hr; cases hr; exact Or.inr hr0_eq)
          (fun h => by cases h)
          (fun _ r hr => by rw [hr0] at hr; cases hr; exact hr0_eq)
      refine ⟨s', false, ?_, hs'_eq, ⟨by simp, fun h => (hnot_full h).elim⟩, ?_⟩
      · simpa only [hnotfound, Bool.false_eq_true, ↓reduceIte, Std.bind_ok] using hrun'
      · have listed : (q.nd.routers (ip6Of router)).isNone = false := by
          cases h : q.nd.routers (ip6Of router) with
          | none => rw [h] at hwas_some; cases hwas_some
          | some _ => rfl
        simpa only [Bool.false_eq_true, ↓reduceIte, lifetimeTold, hwas_some, listed,
          lifetimeListed, hsec, Option.isSome_some] using hinv'

/-! ### Core ND helpers: `same_reach`, `note_ns_evicted`, `report`, `parameters`, `missedAt` -/

theorem same_reach_spec (a b : nd.Reach) :
    discovery.same_reach a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> rfl

/-- Read `nd.Actions` to the RFC action list, matching `LinkNdHostRfc`'s `actions⟦·⟧`. -/
def readActions (a : nd.Actions) : List _root_.Link.Nd.Host.Action :=
  (match a.routers with | .Remove => [.removeRouter] | .Keep => []) ++
  (match a.solicit with | .Multicast => [.multicastNs] | .Unicast => [.unicastNs] | .Nothing => []) ++
  (match a.queued with | .Send => [.sendQueued] | .Unreachable => [.addressUnreachable] | .Keep => [])

theorem readReach_inj {a b : nd.Reach} (h : readReach a = readReach b) : a = b := by
  cases a <;> cases b <;> simp [readReach] at h ⊢

/-- If `missedAt c q.nd s.now.val m` holds and the `dropped` expired-anycast list of
`inv.owed_nd_rel` is nonempty, then `m = true` (because any entry in `dropped` already makes
`q.nd.missedDeadline = true ∨ Late c q.nd s.now.val`). -/
theorem missedAt_of_dropped_mem {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) {m : Bool} (hm : _root_.Link.Calls.missedAt c q.nd s.now.val m)
    {dropped live : List _root_.Link.Calls.Solicited}
    (hperm : q.nd.owedNa.Perm (dropped ++ live))
    (hdrop : ∀ x ∈ dropped, (q.nd.assigned x.target = true ∧
        (q.nd.own.any fun o => o.address == x.target && o.anycast) = true) ∧
      (q.nd.missedDeadline = true ∨
        (_root_.Link.Nd.isUnspecified x.ip.src = true ∨
          (q.nd.cache x.ip.src).any (·.reach != .incomplete) = true) ∧
        x.received + 1000 < s.now.val ∧
          ∀ t, s.now.val ≤ t + 1 → q.nd.deferrals t = none))
    {x : _root_.Link.Calls.Solicited} (hx : x ∈ dropped) :
    m = true := by
  unfold _root_.Link.Calls.missedAt at hm
  rw [hm]
  rcases hdrop x hx with ⟨⟨-, hanyc⟩, hmd | ⟨hres, hexp⟩⟩
  · exact Or.inl hmd
  · right
    refine ⟨inv.ipv6_enabled, Or.inr (Or.inr (Or.inr (Or.inl ⟨x, ?_, hanyc, hres, hexp.1,
      fun ⟨_, hs, _⟩ => by rw [hexp.2 _ (by omega)] at hs; cases hs⟩)))⟩
    exact hperm.symm.subset (List.mem_append_left live hx)

theorem report_spec {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (address : U128) :
    ∃ rep, discovery.Link.report lm.mem s address = ok rep ∧
      rep.map readAddressReport = q.reportOf (bytes16 address) := by
  unfold discovery.Link.report _root_.Link.Calls.State.reportOf
  obtain ⟨at', own_place_post⟩ := own_place_spec s.nd address inv.own_len_le
  have hat' := own_place_post.run
  have hat'_le := own_place_post.le
  have hat'_lt := own_place_post.before
  have hat'_ne := own_place_post.found
  rw [hat', Std.bind_ok]
  have hown_len : (s.nd.own.val.take s.nd.own_len.val).length = s.nd.own_len.val := by
    rw [List.length_take, own_len_4]; have := inv.own_len_le; omega
  have htake_get : ∀ j < s.nd.own_len.val, (s.nd.own.val.take s.nd.own_len.val)[j]? = s.nd.own.val[j]? := by
    intro j hj; rw [List.getElem?_take_of_lt hj]
  have hp1_eq : ∀ p : _root_.Link.Nd.Ip6 × Bool, p.1.toList = bytes16 address → p.1 = ip6Of address := by
    intro p htl
    apply Vector.ext; intro i hi
    have h1 := congrArg (fun l => l[i]?) (htl.trans (ip6Of_toList address).symm)
    have hlen1 : p.1.toList.length = 16 := by simp
    have hlen2 : (ip6Of address).toList.length = 16 := by simp
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h1
    exact Option.some.inj h1
  have hany_from : ∀ o ∈ s.nd.own.val.take s.nd.own_len.val, o.state = .Assigned → o.address = address →
      ∃ x ∈ q.nd.own, x.address.toList = bytes16 address ∧ ∃ dep, x.status = .assigned dep := by
    intro o ho hst ha
    rw [inv.own_eq]
    refine ⟨⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩, ?_, ?_, false, rfl⟩
    · exact List.mem_filterMap.mpr ⟨o, ho, by simp [hst]⟩
    · rw [ha]; exact ip6Of_toList address
  have hany_to : ∀ x ∈ q.nd.own, x.address.toList = bytes16 address →
      (∃ dep, x.status = .assigned dep) →
      ∃ o ∈ s.nd.own.val.take s.nd.own_len.val, o.state = .Assigned ∧ o.address = address := by
    intro x hx ha ⟨dep, hdep⟩
    rw [inv.own_eq] at hx
    obtain ⟨o, ho, hfm⟩ := List.mem_filterMap.mp hx
    cases hst : o.state <;> simp [hst] at hfm
    · subst hfm; simp at hdep
    · subst hfm; simp only [ip6Of_toList] at ha
      exact ⟨o, ho, hst, bytes16_inj ha⟩
  by_cases heq : at' = s.nd.own_len
  · rw [ite_eq_left_of_eq_true _ _ (eq_true heq)]
    have hno : ∀ o ∈ s.nd.own.val.take s.nd.own_len.val, o.address ≠ address := by
      intro o ho
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ho
      have hj' : j < s.nd.own_len.val := by omega
      have hget : s.nd.own.val[j]? = some ((s.nd.own.val.take s.nd.own_len.val)[j]'hj) := by
        rw [← htake_get j hj', List.getElem?_eq_getElem hj]
      exact fun h => hat'_lt j (by rw [heq]; exact hj') (by rw [hget, Option.map_some, h])
    refine ⟨none, rfl, ?_⟩
    simp only [Option.map_none]
    split_ifs with h
    · exfalso
      obtain ⟨x, hx, hp⟩ := List.any_eq_true.mp h
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      cases hsx : x.status with
      | tentative _ => simp [hsx] at hp
      | assigned dep =>
        obtain ⟨o, ho, _, ha⟩ := hany_to x hx hp.1 ⟨dep, hsx⟩
        exact hno o ho ha
    · cases hf : q.dups.find? (fun d => d.1.toList == bytes16 address) with
      | none => rfl
      | some p =>
        exfalso
        have hp := List.find?_some hf; simp only [beq_iff_eq] at hp
        have hmem := List.mem_of_find?_eq_some hf
        have hp1 := hp1_eq p hp
        obtain ⟨o, ho, _, hip⟩ := (inv.dups_mem (ip6Of address)).mp ⟨p.2, by cases p; dsimp only at hp1; subst hp1; exact hmem⟩
        exact hno o ho (ip6Of_inj hip)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false heq), mem_own_ref, Std.bind_ok]
    have hat'_lt' : at'.val < s.nd.own_len.val := by
      have hne : at'.val ≠ s.nd.own_len.val := fun e => heq (UScalar.eq_of_val_eq e)
      omega
    obtain ⟨o, ho_get, ho_addr⟩ := hat'_ne hat'_lt'
    obtain ⟨o0, ho0, ho0v⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.nd.own.to_slice at' (by simp [Slice.length, Array.val_to_slice]; have := inv.own_len_le; omega))
    have ho0_eq : o0 = o := by
      have h := List.getElem?_eq_getElem (by rw [own_len_4]; have := inv.own_len_le; omega : at'.val < s.nd.own.val.length)
      rw [ho_get] at h; simp only [Array.val_to_slice] at ho0v; rw [ho0v]; exact Option.some.inj h.symm
    rw [ho0_eq] at ho0
    rw [ho0, Std.bind_ok]
    have ho_mem : o ∈ s.nd.own.val.take s.nd.own_len.val := by
      rw [← htake_get at'.val hat'_lt'] at ho_get
      exact List.mem_of_getElem? ho_get
    have huniq : ∀ o' ∈ s.nd.own.val.take s.nd.own_len.val, o'.address = address → o' = o := by
      intro o' ho' ha'
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ho'
      have hj' : j < s.nd.own_len.val := by omega
      have hget_at : (s.nd.own.val.take s.nd.own_len.val)[at'.val]'(by omega) = o := by
        have h := List.getElem?_eq_getElem (by omega : at'.val < (s.nd.own.val.take s.nd.own_len.val).length)
        rw [htake_get at'.val hat'_lt', ho_get] at h; exact Option.some.inj h.symm
      have hmap_nd := inv.own_nodup
      have hjeq : j = at'.val := by
        by_contra hne
        have hinj := List.nodup_iff_injective_getElem.mp hmap_nd
        have heq_fin : (⟨j, by rw [List.length_map, hown_len]; omega⟩ : Fin ((s.nd.own.val.take s.nd.own_len.val).map nd.Own.address).length) =
            ⟨at'.val, by rw [List.length_map, hown_len]; omega⟩ := hinj (by
          simp only [List.getElem_map]; rw [hget_at, ho_addr]; exact ha')
        exact hne (congrArg Fin.val heq_fin)
      subst hjeq; exact hget_at
    cases hst : o.state with
    | Assigned =>
      refine ⟨some (.Assigned address), rfl, ?_⟩
      split_ifs with h
      · rfl
      · exfalso; apply h
        rw [List.any_eq_true]
        obtain ⟨x, hx, ha, dep, hdep⟩ := hany_from o ho_mem hst ho_addr
        exact ⟨x, hx, by simp [ha, hdep]⟩
    | Tentative =>
      refine ⟨none, rfl, ?_⟩
      simp only [Option.map_none]
      split_ifs with h
      · exfalso
        obtain ⟨x, hx, hp⟩ := List.any_eq_true.mp h
        simp only [Bool.and_eq_true, beq_iff_eq] at hp
        cases hsx : x.status with
        | tentative _ => simp [hsx] at hp
        | assigned dep =>
          obtain ⟨o', ho', hs', ha'⟩ := hany_to x hx hp.1 ⟨dep, hsx⟩
          have := huniq o' ho' ha'; subst this; simp [hst] at hs'
      · cases hf : q.dups.find? (fun d => d.1.toList == bytes16 address) with
        | none => rfl
        | some p =>
          exfalso
          have hp := List.find?_some hf; simp only [beq_iff_eq] at hp
          have hmem := List.mem_of_find?_eq_some hf
          have hp1 := hp1_eq p hp
          obtain ⟨o', ho', hs', hip⟩ := (inv.dups_mem (ip6Of address)).mp ⟨p.2, by cases p; dsimp only at hp1; subst hp1; exact hmem⟩
          have := huniq o' ho' (ip6Of_inj hip); subst this; simp [hst] at hs'
    | Duplicate =>
      refine ⟨some (.Duplicate address false), rfl, ?_⟩
      split_ifs with h
      · exfalso
        obtain ⟨x, hx, hp⟩ := List.any_eq_true.mp h
        simp only [Bool.and_eq_true, beq_iff_eq] at hp
        cases hsx : x.status with
        | tentative _ => simp [hsx] at hp
        | assigned dep =>
          obtain ⟨o', ho', hs', ha'⟩ := hany_to x hx hp.1 ⟨dep, hsx⟩
          have := huniq o' ho' ha'; subst this; simp [hst] at hs'
      · cases hf : q.dups.find? (fun d => d.1.toList == bytes16 address) with
        | none =>
          exfalso
          obtain ⟨d, hd⟩ := (inv.dups_mem (ip6Of address)).mpr ⟨o, ho_mem, hst, ho_addr ▸ rfl⟩
          have hnone := List.find?_eq_none.mp hf (ip6Of address, d) hd
          simp [ip6Of_toList] at hnone
        | some p =>
          have hd_f : p.2 = false := inv.dups_false p (List.mem_of_find?_eq_some hf)
          cases p with
          | mk p1 p2 => dsimp only at hd_f ⊢; subst hd_f; rfl

end LinkLayerNdCore
