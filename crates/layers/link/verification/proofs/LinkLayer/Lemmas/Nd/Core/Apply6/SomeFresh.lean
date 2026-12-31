import LinkLayer.Lemmas.Nd.Core.Apply6.WithoutEntry
import LinkLayer.Effect.Constants

/-! # Neighbor Discovery `apply6` fresh-entry insertion branch -/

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

structure Apply6Pre (c : _root_.Link.Calls.Config) (s : lm.State)
    (q : _root_.Link.Calls.State) (address : U128) (en : nd.Entry)
    (actions : nd.Actions) (confirmed : discovery.Confirmed) (m observed : Bool)
    (h12 : Apply6Step12 c s q address (some en) actions confirmed m) where
  at1 : Usize
  s3 : lm.State
  place : nd.Neighbour6
  es_col : List _root_.Link.Calls.Ev
  q_col : _root_.Link.Calls.State
  hpre_run : ∀ s', discovery.Link.finish_apply6 lm.mem s3 s.now at1 place = ok s' →
    discovery.Link.apply6 lm.mem s s.now address (some en) actions confirmed = ok s'
  hat1_lt8 : at1.val < s.nd.cache.val.length
  hs3_eq : s3 = { h12.s2 with owed_up := s3.owed_up, owed_up_len := s3.owed_up_len, nd := { h12.s2.nd with ns_unheld := s3.nd.ns_unheld } }
  hs3_ulen : s3.owed_up_len.val ≤ s3.owed_up.val.length
  hs3_up_le : h12.s2.owed_up_len.val ≤ s3.owed_up_len.val
  hs3_up_step :
    (s3.owed_up = h12.s2.owed_up ∧ s3.owed_up_len = h12.s2.owed_up_len) ∨
    (s3.owed_up_len.val = h12.s2.owed_up_len.val + 1 ∧
      ∃ nb ∈ s.nd.cache.val, isPendingNd nb = true ∧ s.nd.cache.val[at1.val]? = some nb ∧
        nb.address ≠ address)
  hs3_upeq : q_col.nd.owedUp = (ringElems s3.owed_up.val s3.owed_up_start.val s3.owed_up_len.val s3.owed_up.val.length).map readOwedUp
  hpl_addr : place.address = address
  hpl_entry : place.entry = en
  hruns_col : Machines.Rfc.Runs (fun x => x = apply6QBase s q address (some en) actions confirmed m observed) (_root_.Link.Calls.Step c) es_col q_col
  hsil_col : ∀ e ∈ es_col, MakesRoom s address actions.solicit e
  hes_col_le : es_col.length ≤ 1
  hqcol_f :
    let q_base := apply6QBase s q address (some en) actions confirmed m observed
    Apply6ProtocolFields q q_base q_col (m = true)
  hother_ne : ∀ j < s.nd.cache.val.length, j ≠ at1.val → ∀ nb, s.nd.cache.val[j]? = some nb → nb.address ≠ address
  hcache_eq' : ∀ a, q_col.nd.cache a =
    ((s.nd.cache.val.set at1.val place).find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = a))).bind (fun n => if n.failed then none else some (readEntry n.entry))
  hfields' : ∀ n ∈ s.nd.cache.val.set at1.val place, n.address ≠ 0#u128 →
    CacheFields s.now.val (cacheDeadline s.nd n) (q_col.nd.since (ip6Of n.address)) (q_col.nd.sent (ip6Of n.address)) n
  hunsendable' : ∀ n ∈ s.nd.cache.val.set at1.val place, n.address ≠ 0#u128 → n.failed = false →
    CacheUnsendable (q_col.nd.entered (ip6Of n.address)) (q_col.nd.nsTimes (ip6Of n.address)).getLast? n
  hns_perm' : q_col.nd.owedNs.Perm ((s.nd.cache.val.set at1.val place).filterMap fun n =>
    if n.address == 0#u128 then none else (readSolicit n.want_ns).map (ip6Of n.address, ·))
  hns_t : ∀ a t, t ∈ q.nd.nsTimes a →
    (∃ n ∈ s.nd.cache.val.set at1.val place, n.address ≠ 0#u128 ∧ ip6Of n.address = a ∧ ∃ l : U64, n.ns_spaced_from = .At l ∧ t ≤ l.val) ∨
    ((∀ n ∈ s.nd.cache.val.set at1.val place, n.address ≠ 0#u128 → ip6Of n.address ≠ a) ∧
      ∃ u : U64, lastAsked s3.nd.ns_unheld a = .At u ∧ t ≤ u.val)
  hnu_b : NotAfter s3.nd.ns_unheld s.now.val
  hns_sourced : NsSourced s3.nd.ns_unheld (s.nd.cache.val.set at1.val place) q_col.nd.cache q_col.nd.nsTimes q_col.nd.lost
  hpl_spaced : ∀ l : U64, place.ns_spaced_from = .At l → l.val ≤ place.since.val
  hpl_since : (∃ nb ∈ s.nd.cache.val, nb.address = address ∧ nb.entry.reach = en.reach ∧
      place.since = nb.since ∧ place.sent = nb.sent ∧ place.want_ns = nb.want_ns) ∨
    place.since = s.now
  hpl_want : actions.solicit ≠ .Nothing → place.want_ns = actions.solicit
  hpl_live : place.failed = false
  hcooldown_col : NdCooldownInv (s.nd.cache.val.set at1.val place) s.now.val q_col.nd

theorem apply6_dl_comp (s : lm.State) (en : nd.Entry) :
    ∃ dl_new : U64,
      LinkEffect.Apply6Deadline s.now s.nd.reachable_ms en.reach dl_new ∧
      dl_new.val = match en.reach with
        | .Reachable => activeAt (s.now.val + s.nd.reachable_ms.val)
        | .Delay => activeAt (s.now.val + 5000)
        | _ => U64.max := by
  cases hrc : en.reach with
  | Incomplete => exact ⟨core.num.U64.MAX, .incomplete rfl, u64_max_val⟩
  | Stale => exact ⟨core.num.U64.MAX, .stale rfl, u64_max_val⟩
  | Probe => exact ⟨core.num.U64.MAX, .probe rfl, u64_max_val⟩
  | Reachable =>
    obtain ⟨dl, hdl, hdlv, _⟩ := active_at_val (core.num.U64.saturating_add s.now s.nd.reachable_ms)
    refine ⟨dl, .reachable rfl hdl, ?_⟩
    rw [hdlv, Library.u64_saturating_add_val]; unfold activeAt; simp only [u64_max_nat]; omega
  | Delay =>
    obtain ⟨dl, hdl, hdlv, _⟩ := active_at_val (core.num.U64.saturating_add s.now nd.DELAY_FIRST_PROBE_TIME_MS)
    refine ⟨dl, .delay rfl hdl, ?_⟩
    rw [hdlv, Library.u64_saturating_add_val]; unfold activeAt
    have h5000 : nd.DELAY_FIRST_PROBE_TIME_MS.val = 5000 := by simp [LinkEffect.delay_first_probe_time_ms_eq]
    simp only [u64_max_nat]; omega

theorem apply6_some_fresh_pre {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (address : U128) (en : nd.Entry)
    (actions : nd.Actions) (confirmed : discovery.Confirmed) (m observed : Bool)
    (haddr_nz : address ≠ 0#u128)
    (haddr_active : ∀ en', some en = some en' →
      (en'.reach = .Incomplete ∨ en'.reach = .Delay ∨ en'.reach = .Probe) → address ≠ 1#u128)
    (hsol_reach : (actions.solicit = .Multicast → ∃ en', some en = some en' ∧ en'.reach = .Incomplete) ∧
      (actions.solicit = .Unicast → ∃ en', some en = some en' ∧ en'.reach = .Probe))
    (hinc_sol : ∀ en', some en = some en' → (en'.reach = .Incomplete ∨ en'.reach = .Probe) →
      (∀ nb ∈ s.nd.cache.val, nb.address = address → nb.failed = true ∨ nb.entry.reach ≠ en'.reach) →
      actions.solicit ≠ .Nothing)
    (h12 : Apply6Step12 c s q address (some en) actions confirmed m)
    (hfresh : h12.at0 = s.nd.cache.to_slice.len)
    (hvictim8 : ∀ v, nd.Nd.victim lm.mem h12.s2.nd (apply6ClaimVal h12.s2 address actions.solicit) = ok v → v.val < s.nd.cache.val.length)
    (hgiveup_room : ∀ v, nd.Nd.victim lm.mem h12.s2.nd (apply6ClaimVal h12.s2 address actions.solicit) = ok v →
      ∀ nb, h12.s2.nd.cache.val[v.val]? = some nb → nb.address ≠ 0#u128 →
      nb.entry.reach = .Incomplete → nb.failed = false → h12.s2.owed_up_len.val < h12.s2.owed_up.val.length) :
    Nonempty (Apply6Pre c s q address en actions confirmed m observed h12) := by
        let q_base := apply6QBase s q address (some en) actions confirmed m observed
        let s2 := h12.s2
        let at0 := h12.at0
        have hs2_keep := h12.hs2_keep
        have hat0_ne : ∀ j < at0.val, ∀ nb, s.nd.cache.val[j]? = some nb → nb.address ≠ address := h12.hat0_ne
        have hqb_keep := h12.hqb_keep
        obtain ⟨dl_new, hdl_new_eq, hdl_new_val⟩ := apply6_dl_comp s en
        have hat0_8 : at0.val = s.nd.cache.val.length := by rw [show at0 = h12.at0 from rfl, hfresh, cache_slice_len]
        have hnot_in : ∀ j < s.nd.cache.val.length, ∀ nb, s.nd.cache.val[j]? = some nb → nb.address ≠ address :=
          fun j hj nb hnb => hat0_ne j (by omega) nb hnb
        have hnot_mem : ∀ nb ∈ s.nd.cache.val, nb.address ≠ address := by
          intro nb hnb; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
          exact hnot_in j (hj) _ (List.getElem?_eq_getElem hj)
        have hq_none : q.nd.cache (ip6Of address) = none := cache_none_of_absent inv address hnot_mem
        let claim := apply6ClaimVal s2 address actions.solicit
        have hclaim_run : discovery.Link.claim_of lm.mem s2 address actions.solicit = ok claim :=
          claim_of_spec s2 address actions.solicit
        obtain ⟨at1, victim_post⟩ := victim_spec s2.nd claim
        have hat1 := victim_post.run
        have hat1_lt_spec := victim_post.found
        have hat1_lt8 : at1.val < s.nd.cache.val.length := hvictim8 at1 hat1
        have hat1_ne8 : at1 ≠ s.nd.cache.to_slice.len := fun e => by
          have : at1.val = s.nd.cache.val.length := by rw [e, cache_slice_len]
          omega
        obtain ⟨before, hbef_get2, hbef_kind⟩ := hat1_lt_spec (by rw [hs2_keep.nd_cache]; exact hat1_lt8)
        have hbef_get : s.nd.cache.val[at1.val]? = some before := by
          rw [← hs2_keep.nd_cache]; exact hbef_get2
        have hbef_el : s.nd.cache.val[at1.val]'hat1_lt8 = before := by
          have h := List.getElem?_eq_getElem hat1_lt8
          rw [hbef_get] at h; exact Option.some.inj h.symm
        obtain ⟨before0, hbef0, _⟩ := LinkStationSend.ok_of_spec
          (Slice.index_usize_spec s2.nd.cache.to_slice at1 (by
            rw [cache_slice_length, show s2.nd.cache = s.nd.cache from hs2_keep.nd_cache]; exact hat1_lt8))
        obtain rfl : before = before0 :=
          Option.some.inj (hbef_get2.symm.trans (cache_index_bounds s2.nd.cache at1 before0 hbef0).2)
        -- Sub-branch on `before.address ≠ 0` (a step that takes the place + `give_up_place` + `note_ns_evicted`)
        have hcol : ∃ (s3 : lm.State) (es_col : List _root_.Link.Calls.Ev) (q_col : _root_.Link.Calls.State),
            LinkEffect.Apply6Evict lm.mem s2 true before s3 ∧
            s3 = { s2 with owed_up := s3.owed_up, owed_up_len := s3.owed_up_len, nd := { s2.nd with ns_unheld := s3.nd.ns_unheld } } ∧
            s3.owed_up_len.val ≤ s3.owed_up.val.length ∧
            s2.owed_up_len.val ≤ s3.owed_up_len.val ∧
            ((s3.owed_up = s2.owed_up ∧ s3.owed_up_len = s2.owed_up_len) ∨
              (s3.owed_up_len.val = s2.owed_up_len.val + 1 ∧
                ∃ nb ∈ s.nd.cache.val, isPendingNd nb = true ∧ s.nd.cache.val[at1.val]? = some nb ∧
                  nb.address ≠ address)) ∧
            q_col.nd.owedUp = (ringElems s3.owed_up.val s3.owed_up_start.val s3.owed_up_len.val s3.owed_up.val.length).map readOwedUp ∧
            Machines.Rfc.Runs (fun x => x = q_base) (_root_.Link.Calls.Step c) es_col q_col ∧
            (∀ e ∈ es_col, MakesRoom s address actions.solicit e) ∧
            es_col.length ≤ 1 ∧
            Apply6ProtocolFields q q_base q_col (m = true) ∧
            (∀ a, q_col.nd.cache a =
              if before.address ≠ 0#u128 ∧ a = ip6Of before.address then none else q_base.nd.cache a) ∧
            (∀ a, a ≠ ip6Of before.address ∨ before.address = 0#u128 →
              q_col.nd.since a = q_base.nd.since a ∧ q_col.nd.sent a = q_base.nd.sent a ∧
              q_col.nd.entered a = q_base.nd.entered a) ∧
            q_col.nd.owedNs = (if before.address ≠ 0#u128 then
              q_base.nd.owedNs.filter (fun p => if p.1 = ip6Of before.address then false else true)
              else q_base.nd.owedNs) ∧
            (∀ a, q_col.nd.failedUntil (ip6Of a) =
              if before.address ≠ 0#u128 ∧ before.failed = true ∧ s.now.val < before.deadline.val ∧ a = before.address
              then none else q_base.nd.failedUntil (ip6Of a)) ∧
            (∀ a t, t ∈ q.nd.nsTimes a →
              (∃ n ∈ s.nd.cache.val.set at1.val nd.NO_NEIGHBOUR6, n.address ≠ 0#u128 ∧ ip6Of n.address = a ∧
                ∃ l : U64, n.ns_spaced_from = .At l ∧ t ≤ l.val) ∨
              ((∀ n ∈ s.nd.cache.val.set at1.val nd.NO_NEIGHBOUR6, n.address ≠ 0#u128 → ip6Of n.address ≠ a) ∧
                ∃ u : U64, lastAsked s3.nd.ns_unheld a = .At u ∧ t ≤ u.val)) ∧
            NotAfter s3.nd.ns_unheld s.now.val ∧
            NsSourced s3.nd.ns_unheld (s.nd.cache.val.set at1.val nd.NO_NEIGHBOUR6)
              q_col.nd.cache q_col.nd.nsTimes q_col.nd.lost := by
          have based : NsSourced s.nd.ns_unheld s.nd.cache.val q_base.nd.cache q_base.nd.nsTimes q_base.nd.lost :=
            inv.ns_sourced.entry s.now.val _ _ false
          by_cases hbnz : before.address ≠ 0#u128
          · have hbef_ne_addr : before.address ≠ address := hnot_in at1.val hat1_lt8 before hbef_get
            have hbef_ne_ip : ip6Of before.address ≠ ip6Of address := fun e => hbef_ne_addr (ip6Of_inj e)
            obtain ⟨unlisted, takes⟩ : (nd.Nd.is_router lm.mem s2.nd before.address = ok false ∨ before.failed = true) ∧
                LinkEffect.mayTake claim (LinkEffect.placeRankValue before) = true := by
              rcases hbef_kind with h0 | hok
              · exact absurd h0 hbnz
              · exact hok
            have listed (target : U128) :
                (q_base.nd.routers (ip6Of target)).isSome =
                  decide (target ≠ 0#u128 ∧ ∃ r ∈ s2.nd.routers.val, r.address = target) := by
              apply Bool.eq_iff_iff.mpr
              rw [h12.hqb_routers, Option.isSome_map]
              simp only [List.find?_isSome, Bool.and_eq_true, bne_iff_ne,
                decide_eq_true_eq, ne_eq]
              constructor
              · rintro ⟨r, member, nonzero, same⟩
                have addr := ip6Of_inj same
                exact ⟨addr ▸ nonzero, r, member, addr⟩
              · rintro ⟨nonzero, r, member, rfl⟩
                exact ⟨r, member, nonzero, rfl⟩
            have hnot_router (live : before.failed = false) : (q_base.nd.routers (ip6Of before.address)).isNone = true := by
              rw [is_router_spec, ok.injEq] at unlisted
              exact Option.isSome_eq_false_iff.mp ((listed before.address).trans (unlisted.resolve_right (by simp [live])))
            have claimAllowed :
                (readEvictClaim (ip6Of address) claim).Allowed q_base.nd (ip6Of before.address) := by
              dsimp only [claim, apply6ClaimVal]
              by_cases router : address ≠ 0#u128 ∧ ∃ r ∈ s2.nd.routers.val, r.address = address
              · rw [ite_eq_left (decide_eq_true router)]
                exact ⟨hbef_ne_ip.symm, (listed address).trans (decide_eq_true router)⟩
              · rw [ite_eq_right (fun listed => Bool.false_ne_true ((decide_eq_false router).symm.trans listed))]
                have absent : (q_base.nd.routers (ip6Of address)).isNone = true := by
                  exact Option.isSome_eq_false_iff.mp ((listed address).trans (decide_eq_false router))
                cases hs : actions.solicit with
                | Nothing =>
                  exact ⟨hbef_ne_ip.symm, absent⟩
                | Multicast =>
                  exact ⟨hbef_ne_ip.symm, absent, Or.inl (by
                    simp [q_base, _root_.Link.Calls.NdState.act, readActions_filter_solicit, hs, readSolicit])⟩
                | Unicast =>
                  exact ⟨hbef_ne_ip.symm, absent, Or.inr (by
                    simp [q_base, _root_.Link.Calls.NdState.act, readActions_filter_solicit, hs, readSolicit])⟩
            have hbef_mem : before ∈ s.nd.cache.val := List.mem_of_getElem? hbef_get
            have hbef_find : s.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = ip6Of before.address)) = some before := by
              obtain ⟨p, place_post⟩ := place_spec s.nd before.address
              have hiff := cache_find_iff_place s.nd before.address p place_post.idx_le place_post.zero_full place_post.found place_post.no_dup
              have hp_eq : p.val = at1.val := by
                by_contra hne
                by_cases hlt : p.val < s.nd.cache.val.length
                · obtain ⟨_, nb, hnb_get, hnb_addr⟩ := place_post.found hlt
                  exact inv.cache_nodup p.val at1.val hlt hat1_lt8 hne nb before hnb_get hbef_get (hnb_addr ▸ hbnz) hbnz hnb_addr
                · exact place_post.no_dup hbnz at1.val (by omega) before hbef_get rfl
              rw [hiff, ite_eq_left_of_eq_true _ _ (eq_true (by omega)), hp_eq, hbef_get]
            have hcol_at : q_base.at s.now.val = q_base := state_at_self q_base s.now.val inv.clock_eq
            have hns_bound_note : ∀ (s3 : lm.State),
                s3.nd.ns_unheld = noted s2.nd.ns_unheld before →
                (∀ a t, t ∈ q.nd.nsTimes a →
                  (∃ n ∈ s.nd.cache.val.set at1.val nd.NO_NEIGHBOUR6, n.address ≠ 0#u128 ∧ ip6Of n.address = a ∧
                    ∃ l : U64, n.ns_spaced_from = .At l ∧ t ≤ l.val) ∨
                  ((∀ n ∈ s.nd.cache.val.set at1.val nd.NO_NEIGHBOUR6, n.address ≠ 0#u128 → ip6Of n.address ≠ a) ∧
                    ∃ u : U64, lastAsked s3.nd.ns_unheld a = .At u ∧ t ≤ u.val)) ∧
                NotAfter s3.nd.ns_unheld s.now.val ∧
                NsSourced s3.nd.ns_unheld (s.nd.cache.val.set at1.val nd.NO_NEIGHBOUR6)
                  (q_base.nd.setEntry s.now.val (ip6Of before.address) none false).cache q_base.nd.nsTimes
                  (q_base.nd.setEntry s.now.val (ip6Of before.address) none false).lost := by
              intro s3 hnu_s3
              have hnu : s3.nd.ns_unheld = noted s.nd.ns_unheld before := by
                rw [hnu_s3, hs2_keep.nd_ns_unheld]
              refine ⟨fun a t ht => ?_, ?_, hnu ▸ (based.entry ..).lose _ hbef_mem hbnz (by simp [_root_.Link.Calls.NdState.setEntry])⟩
              · rcases inv.nsTimes_bound a t ht with ⟨nb, hnb, hnbz, hnba, l, hnl, htl⟩ | ⟨hnc, u, hu, htu⟩
                · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                  by_cases hja : j = at1.val
                  · subst hja; rw [hbef_el] at hnl hnba
                    subst hnba
                    obtain ⟨u', hu', hle'⟩ := lastAsked_noted_own s.nd.ns_unheld hnl
                    refine Or.inr ⟨?_, u', hnu ▸ hu', by omega⟩
                    exact uncached_of_replaced hbef_get hbnz inv.cache_nodup
                      (fun h => by simp [LinkEffect.no_neighbour6_eq] at h)
                  · left
                    refine ⟨s.nd.cache.val[j]'hj, ?_, hnbz, hnba, l, hnl, htl⟩
                    have hms : (s.nd.cache.val.set at1.val nd.NO_NEIGHBOUR6)[j]'(by rw [List.length_set]; exact hj) = s.nd.cache.val[j]'hj :=
                      List.getElem_set_ne (Ne.symm hja) _
                    exact hms ▸ List.getElem_mem (by rw [List.length_set]; exact hj)
                · obtain ⟨u', hu', hle'⟩ := lastAsked_noted_other (hnc before hbef_mem hbnz).symm hu
                  exact Or.inr ⟨uncached_set hnc (fun h => by simp [LinkEffect.no_neighbour6_eq] at h), u', hnu ▸ hu', by omega⟩
              · exact hnu ▸ inv.ns_unheld_le.noted (inv.cache_fields before hbef_mem hbnz).spaced_le
            have hqb_ns_no_before : before.want_ns = .Nothing →
                ∀ act, (ip6Of before.address, act) ∉ q_base.nd.owedNs := by
              intro hwn act hp
              dsimp only [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry] at hp
              rcases List.mem_append.mp hp with hp1 | hp2
              · have hmem := inv.owedNs_perm.subset (List.mem_of_mem_filter hp1)
                obtain ⟨nb, hnb, hfp⟩ := List.mem_filterMap.mp hmem
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                have hj8 : j < s.nd.cache.val.length := hj
                by_cases hz : ((s.nd.cache.val[j]'hj).address == 0#u128) = true
                · simp [hz] at hfp
                · simp only [hz] at hfp
                  have hnbz : (s.nd.cache.val[j]'hj).address ≠ 0#u128 := by simpa using hz
                  by_cases hja : j = at1.val
                  · subst hja; rw [hbef_el] at hfp; simp [hwn, readSolicit] at hfp
                  · have hne_b := inv.cache_nodup j at1.val hj8 hat1_lt8 hja _ _ (List.getElem?_eq_getElem hj) hbef_get hnbz hbnz
                    cases hwn' : (s.nd.cache.val[j]'hj).want_ns <;> simp [readSolicit, hwn'] at hfp
                    all_goals exact hne_b (ip6Of_inj hfp.1)
              · obtain ⟨_, _, hpair⟩ := List.mem_map.mp hp2
                exact hbef_ne_ip (congrArg Prod.fst hpair).symm
            cases hbf : before.failed with
            | true =>
              -- Failed row: any claim takes it; `give_up_place` is idle.
              have hgive : discovery.Link.give_up_place lm.mem s2 before = ok (true, s2) :=
                (LinkEffect.give_up_place_effect lm.mem s2 before true s2).mpr (.idle (by simp [hbf]))
              let s3 : lm.State := { s2 with nd := { s2.nd with ns_unheld := noted s2.nd.ns_unheld before } }
              have hnote : discovery.Link.note_ns_evicted lm.mem s2 before = ok s3 :=
                note_ns_evicted_spec s2 before
              have hbef_q_none : q_base.nd.cache (ip6Of before.address) = none := by
                dsimp only [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
                rw [ite_eq_right_of_eq_false _ _ (eq_false hbef_ne_ip), inv.cache_eq, hbef_find]
                simp [hbf]
              have hbef_wn : before.want_ns = .Nothing := (inv.cache_failed before hbef_mem hbnz hbf).2.1
              have hfilt_id : q_base.nd.owedNs.filter (fun p => if p.1 = ip6Of before.address then false else true) = q_base.nd.owedNs := by
                rw [List.filter_eq_self]; intro p hp
                by_cases he : p.1 = ip6Of before.address
                · exfalso; exact hqb_ns_no_before hbef_wn p.2 (by rw [← he]; exact hp)
                · simp [he]
              have hns_b := hns_bound_note s3 rfl
              have hset_cache : (q_base.nd.setEntry s.now.val (ip6Of before.address) none false).cache = q_base.nd.cache := by
                funext x; dsimp [_root_.Link.Calls.NdState.setEntry]
                by_cases hx : x = ip6Of before.address
                · rw [ite_eq_left hx, hx, hbef_q_none]
                · rw [ite_eq_right hx]
              have hset_lost : (q_base.nd.setEntry s.now.val (ip6Of before.address) none false).lost = q_base.nd.lost := by
                funext x; simp [_root_.Link.Calls.NdState.setEntry, hbef_q_none]
              rw [hset_cache, hset_lost] at hns_b
              by_cases hlive_cd : s.now.val < before.deadline.val
              · -- Live cooldown: emit `.evict` (cooldown branch)
                have hcd_some : q_base.nd.failedUntil (ip6Of before.address) = some before.deadline.val := by
                  rw [apply6QBase_failedUntil]
                  simp only [hbef_ne_addr, and_false, ↓reduceIte]
                  exact (inv.nd_cooldown before.address hbnz before.deadline.val hlive_cd).mpr
                    ⟨before, hbef_mem, rfl, hbf, rfl⟩
                obtain ⟨m_ev, hm_ev⟩ := _root_.Link.Calls.exists_missedAt c q_base.nd s.now.val
                have hm_mono : m = true → m_ev = true := fun h => hm_ev.mpr (Or.inl h)
                let q_col : _root_.Link.Calls.State :=
                  { q_base.at s.now.val with nd := { q_base.nd with
                      failedUntil := fun x => if x = ip6Of before.address then none else q_base.nd.failedUntil x
                      missedDeadline := m_ev } }
                have hstep_ev : _root_.Link.Calls.Step c q_base (.evict s.now.val (readEvictClaim (ip6Of address) claim) (ip6Of before.address)) q_col := by
                  refine LinkStep.evict_iff.mpr ⟨m_ev, {
                    clock_le := by rw [hqb_keep.arp, inv.clock_eq]
                    enabled := inv.allowClaimEviction_eq
                    vacant := .inr hbef_q_none
                    claim_allowed := claimAllowed
                    missed := hm_ev
                    body := ?_ }⟩
                  have freed : q_base.nd.cache (ip6Of before.address) = none ∧
                      (q_base.nd.failedUntil (ip6Of before.address)).isSome = true ∧ q_col = q_col :=
                    ⟨hbef_q_none, by rw [hcd_some]; rfl, rfl⟩
                  cases hcl : claim with
                  | Peer | Send => exact Or.inr freed
                  | Router => exact Or.inr (Or.inr freed)
                refine ⟨s3, [.evict s.now.val (readEvictClaim (ip6Of address) claim) (ip6Of before.address)], q_col,
                  .note rfl hbnz hgive hnote, rfl, h12.hs2_ulen, le_refl _, Or.inl ⟨rfl, rfl⟩,
                  h12.hs2_upeq, runs_single_step hstep_ev,
                  fun e he => by simp at he; subst he; exact ⟨hnot_mem, _, hbef_ne_ip, Or.inl ⟨_, claim_names s2 address, rfl⟩⟩,
                  by simp,
                  ⟨by dsimp only [q_col]; rw [hcol_at], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                    rfl, rfl, rfl, rfl, inv.ipv6_enabled, rfl, rfl, hm_mono, rfl, rfl, rfl⟩,
                  fun a => by
                    dsimp only [q_col]
                    by_cases ha : a = ip6Of before.address
                    · subst ha; simp [hbnz, hbef_q_none]
                    · simp [ha],
                  fun _ _ => ⟨rfl, rfl, rfl⟩,
                  by dsimp only [q_col]; rw [ite_eq_left hbnz, hfilt_id],
                  fun a => by
                    dsimp only [q_col]
                    by_cases ha : a = before.address
                    · subst ha; simp [hbnz, hlive_cd]
                    · have hip : ip6Of a ≠ ip6Of before.address := fun e => ha (ip6Of_inj e)
                      simp [ha, hip],
                  hns_b⟩
              · -- Elapsed cooldown: no model step needed
                refine ⟨s3, [], q_base, .note rfl hbnz hgive hnote, rfl, h12.hs2_ulen, le_refl _, Or.inl ⟨rfl, rfl⟩,
                  h12.hs2_upeq, .nil rfl, by simp, by simp,
                  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, inv.ipv6_enabled, rfl, rfl, id, rfl, rfl, rfl⟩,
                  fun a => by
                    by_cases ha : a = ip6Of before.address
                    · subst ha; simp [hbnz, hbef_q_none]
                    · simp [ha],
                  fun _ _ => ⟨rfl, rfl, rfl⟩,
                  by rw [ite_eq_left hbnz, hfilt_id],
                  fun a => by simp [hlive_cd],
                  hns_b⟩
            | false =>
              -- Live row (`before.failed = false`): `q_base.nd.cache (ip6Of before.address) = some (readEntry before.entry)`
              have hbef_q : q_base.nd.cache (ip6Of before.address) = some (readEntry before.entry) := by
                dsimp only [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
                rw [ite_eq_right_of_eq_false _ _ (eq_false hbef_ne_ip), inv.cache_eq, hbef_find]
                simp [hbf]
              obtain ⟨m_ev, hm_ev⟩ := _root_.Link.Calls.exists_missedAt c q_base.nd s.now.val
              have hm_mono : m = true → m_ev = true := fun h => hm_ev.mpr (Or.inl h)
              cases hbr : before.entry.reach with
              | Incomplete =>
                -- Resolving row: only a router's claim takes it; `give_up_place` queues `GivenUp`
                have hcl : claim = .Router := by
                  cases hcl : claim <;>
                    simp [hcl, hbf, hbr, LinkEffect.placeRankValue, LinkEffect.mayTake] at takes ⊢
                have hroom : s2.owed_up_len.val < s2.owed_up.val.length := hgiveup_room at1 hat1 before hbef_get2 hbnz hbr hbf
                obtain ⟨s2', qpost⟩ := queue_up_spec s2 (.GivenUp before.address) s2.owed_up.to_slice.len
                  h12.hs2_ust (by simp) (by simpa using hroom)
                have hgive : discovery.Link.give_up_place lm.mem s2 before = ok (true, s2') :=
                  (LinkEffect.give_up_place_effect lm.mem s2 before true s2').mpr
                    (.resolving hbr hbf (up_capacity_spec s2) qpost.run)
                let s3 : lm.State := { s2' with nd := { s2'.nd with ns_unheld := noted s2'.nd.ns_unheld before } }
                have hnote : discovery.Link.note_ns_evicted lm.mem s2' before = ok s3 :=
                  note_ns_evicted_spec s2' before
                have hs3_eq_s2 : s3 = { s2 with owed_up := s3.owed_up, owed_up_len := s3.owed_up_len, nd := { s2.nd with ns_unheld := s3.nd.ns_unheld } } := by
                  dsimp only [s3]; rw [qpost.frame]
                have up2 : s2.owed_up.val.length = s.owed_up.val.length := (tablePlaces_eq.mp h12.hs2_places).2.2
                have up2' : s2'.owed_up.val.length = s2.owed_up.val.length := (tablePlaces_eq.mp (queue_up_places qpost.run)).2.2
                have hroom_q : !(c.resolutionOwedUp.any (· ≤ q_base.nd.owedUp.length)) = true := by
                  rw [inv.notice_places.most, h12.hs2_upeq]
                  simp only [List.length_map, ringElems, List.length_range, Option.any_some]
                  rw [← up2]
                  change !(decide (s2.owed_up.val.length ≤ s2.owed_up_len.val)) = true
                  rw [decide_eq_false (Nat.not_le.mpr hroom)]; rfl
                let n1 := q_base.nd.setEntry s.now.val (ip6Of before.address) none false
                let q_col : _root_.Link.Calls.State :=
                  { q_base.at s.now.val with nd := { n1 with
                      owedUp := n1.owedUp ++ [_root_.Link.Calls.Up.unreachable (ip6Of before.address).toList false]
                      missedDeadline := m_ev } }
                have hstep_ev : _root_.Link.Calls.Step c q_base (.evict s.now.val (readEvictClaim (ip6Of address) claim) (ip6Of before.address)) q_col := by
                  refine LinkStep.evict_iff.mpr ⟨m_ev, {
                    clock_le := by rw [hqb_keep.arp, inv.clock_eq]
                    enabled := inv.allowClaimEviction_eq
                    vacant := .inl (hnot_router hbf)
                    claim_allowed := claimAllowed
                    missed := hm_ev
                    body := ?_ }⟩
                  rw [hcl]
                  exact Or.inl ⟨readEntry before.entry, hbef_q, by simp [readEntry, readReach, hbr], hroom_q, rfl⟩
                have hs3_upeq : q_col.nd.owedUp = (ringElems s3.owed_up.val s3.owed_up_start.val s3.owed_up_len.val s3.owed_up.val.length).map readOwedUp := by
                  change q_base.nd.owedUp ++ [_root_.Link.Calls.Up.unreachable (ip6Of before.address).toList false] = _
                  rw [h12.hs2_upeq]
                  have hs3_ring : (ringElems s3.owed_up.val s3.owed_up_start.val s3.owed_up_len.val s3.owed_up.val.length).map readOwedUp =
                      (ringElems s2'.owed_up.val s2'.owed_up_start.val s2'.owed_up_len.val s2'.owed_up.val.length).map readOwedUp := rfl
                  rw [hs3_ring, qpost.ring, List.map_append, List.map_singleton]; rfl
                have hpend_bef : isPendingNd before = true := by
                  simp [isPendingNd, hbnz, hbf, hbr]
                have hns_b := hns_bound_note s3 (by dsimp only [s3]; rw [qpost.frame])
                refine ⟨s3, [.evict s.now.val (readEvictClaim (ip6Of address) claim) (ip6Of before.address)], q_col,
                  .note rfl hbnz hgive hnote, hs3_eq_s2, by change s2'.owed_up_len.val ≤ s2'.owed_up.val.length; have := qpost.len_eq; omega,
                  by change s2.owed_up_len.val ≤ s2'.owed_up_len.val; have := qpost.len_eq; omega,
                  Or.inr ⟨by change s2'.owed_up_len.val = s2.owed_up_len.val + 1; exact qpost.len_eq,
                    before, hbef_mem, hpend_bef, hbef_get, hbef_ne_addr⟩,
                  hs3_upeq, runs_single_step hstep_ev,
                  fun e he => by simp at he; subst he; exact ⟨hnot_mem, _, hbef_ne_ip, Or.inl ⟨_, claim_names s2 address, rfl⟩⟩,
                  by simp,
                  ⟨by dsimp only [q_col]; rw [hcol_at], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                    rfl, rfl, rfl, rfl, inv.ipv6_enabled, rfl, rfl, hm_mono, rfl, rfl, rfl⟩,
                  fun a => by dsimp only [q_col, n1, _root_.Link.Calls.NdState.setEntry]; simp [hbnz],
                  fun a ha => by
                    have hne : a ≠ ip6Of before.address := ha.resolve_right hbnz
                    simp [q_col, n1, _root_.Link.Calls.NdState.setEntry, hne],
                  by simp [q_col, n1, _root_.Link.Calls.NdState.setEntry, hbnz],
                  fun a => by simp [q_col, n1, _root_.Link.Calls.NdState.setEntry],
                  hns_b⟩
              | Stale | Reachable | Delay | Probe =>
                -- Live row that is not resolving: `give_up_place` is idle; a send collects it, any other claim evicts it
                have hgive : discovery.Link.give_up_place lm.mem s2 before = ok (true, s2) :=
                  (LinkEffect.give_up_place_effect lm.mem s2 before true s2).mpr (.idle (by simp [hbr]))
                let s3 : lm.State := { s2 with nd := { s2.nd with ns_unheld := noted s2.nd.ns_unheld before } }
                have hnote : discovery.Link.note_ns_evicted lm.mem s2 before = ok s3 :=
                  note_ns_evicted_spec s2 before
                let q_col : _root_.Link.Calls.State :=
                  { q_base.at s.now.val with nd := { q_base.nd.setEntry s.now.val (ip6Of before.address) none false with
                      missedDeadline := m_ev } }
                have hstep_ev : ∃ e, MakesRoom s address actions.solicit e ∧ _root_.Link.Calls.Step c q_base e q_col := by
                  by_cases hsend : claim = .Send
                  · have solicits : actions.solicit ≠ .Nothing := fun hnone => by
                      dsimp only [claim, apply6ClaimVal] at hsend
                      rw [hnone] at hsend
                      split at hsend <;> cases hsend
                    exact ⟨.collect s.now.val (ip6Of before.address), ⟨hnot_mem, _, hbef_ne_ip, Or.inr ⟨solicits, rfl⟩⟩,
                      LinkStep.collect_iff.mpr ⟨readEntry before.entry, m_ev, {
                        clock_le := by rw [hqb_keep.arp, inv.clock_eq]
                        not_router := hnot_router hbf
                        cache_eq := hbef_q
                        collectable := by simp [readEntry, readReach, hbr]
                        missed := hm_ev
                        next := rfl }⟩⟩
                  refine ⟨.evict s.now.val (readEvictClaim (ip6Of address) claim) (ip6Of before.address),
                    ⟨hnot_mem, _, hbef_ne_ip, Or.inl ⟨_, claim_names s2 address, rfl⟩⟩, LinkStep.evict_iff.mpr ⟨m_ev, {
                    clock_le := by rw [hqb_keep.arp, inv.clock_eq]
                    enabled := inv.allowClaimEviction_eq
                    vacant := .inl (hnot_router hbf)
                    claim_allowed := claimAllowed
                    missed := hm_ev
                    body := ?_ }⟩⟩
                  have hmk_stale : claim = .Peer →
                      ∃ en0, q_base.nd.cache (ip6Of before.address) = some en0 ∧ en0.reach = .stale ∧
                        (ip6Of before.address, .multicastNs) ∉ q_base.nd.owedNs ∧
                        (ip6Of before.address, .unicastNs) ∉ q_base.nd.owedNs ∧
                        q_col = { q_base.at s.now.val with nd := { q_base.nd.setEntry s.now.val (ip6Of before.address) none false with missedDeadline := m_ev } } := by
                    intro hcl
                    have hst : before.entry.reach = .Stale := by
                      first
                      | exact hbr
                      | simp [hcl, hbf, hbr, LinkEffect.placeRankValue, LinkEffect.mayTake] at takes
                    have hwn : before.want_ns = .Nothing := by
                      by_contra hw
                      rcases (inv.cache_fields before hbef_mem hbnz).want_ns_sent hw with ⟨_, h | h⟩ <;>
                        rw [hst] at h <;> cases h
                    exact ⟨readEntry before.entry, hbef_q, by simp [readEntry, readReach, hst],
                      hqb_ns_no_before hwn .multicastNs, hqb_ns_no_before hwn .unicastNs, rfl⟩
                  cases hcl : claim with
                  | Router =>
                    exact Or.inr (Or.inl ⟨readEntry before.entry, hbef_q, by simp [readEntry, readReach, hbr], rfl⟩)
                  | Peer =>
                    exact Or.inl (hmk_stale hcl)
                  | Send => exact absurd hcl hsend
                obtain ⟨ev, room, hstep_ev⟩ := hstep_ev
                have hns_b := hns_bound_note s3 rfl
                refine ⟨s3, [ev], q_col,
                  .note rfl hbnz hgive hnote, rfl, h12.hs2_ulen, le_refl _, Or.inl ⟨rfl, rfl⟩,
                  h12.hs2_upeq, runs_single_step hstep_ev,
                  fun e he => List.mem_singleton.mp he ▸ room,
                  by simp,
                  ⟨by dsimp only [q_col]; rw [hcol_at], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                    rfl, rfl, rfl, rfl, inv.ipv6_enabled, rfl, rfl, hm_mono, rfl, rfl, rfl⟩,
                  fun a => by dsimp only [q_col, _root_.Link.Calls.NdState.setEntry]; simp [hbnz],
                  fun a ha => by
                    have hne : a ≠ ip6Of before.address := ha.resolve_right hbnz
                    simp [q_col, _root_.Link.Calls.NdState.setEntry, hne],
                  by simp [q_col, _root_.Link.Calls.NdState.setEntry, hbnz],
                  fun a => by simp [q_col, _root_.Link.Calls.NdState.setEntry],
                  hns_b⟩
          · have hbz : before.address = 0#u128 := by by_contra h; exact hbnz h
            refine ⟨s2, [], q_base, .keep (by simp [hbz]), rfl, h12.hs2_ulen, le_refl _, Or.inl ⟨rfl, rfl⟩,
              h12.hs2_upeq, .nil rfl, by simp, by simp,
              ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, inv.ipv6_enabled, rfl, rfl, id, rfl, rfl, rfl⟩,
              fun a => by simp [hbz], fun _ _ => ⟨rfl, rfl, rfl⟩, by simp [hbz], fun a => by simp [hbz], ?_, ?_,
              hs2_keep.nd_ns_unheld ▸ based.clear _⟩
            · intro a t ht
              rcases inv.nsTimes_bound a t ht with ⟨nb, hnb, hnbz, hnba, l, hnl, htl⟩ | ⟨hnc, u, hu, htu⟩
              · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                by_cases hja : j = at1.val
                · subst hja; rw [hbef_el, hbz] at hnbz; exact absurd rfl hnbz
                · left
                  refine ⟨s.nd.cache.val[j]'hj, ?_, hnbz, hnba, l, hnl, htl⟩
                  have hms : (s.nd.cache.val.set at1.val nd.NO_NEIGHBOUR6)[j]'(by rw [List.length_set]; exact hj) = s.nd.cache.val[j]'hj :=
                    List.getElem_set_ne (Ne.symm hja) _
                  exact hms ▸ List.getElem_mem (by rw [List.length_set]; exact hj)
              · exact Or.inr ⟨uncached_set hnc (fun h => by simp [LinkEffect.no_neighbour6_eq] at h), u,
                  by rw [hs2_keep.nd_ns_unheld]; exact hu, htu⟩
            · exact hs2_keep.nd_ns_unheld ▸ inv.ns_unheld_le
        obtain ⟨s3, es_col, q_col, hevict_eff, hs3_eq, hs3_ulen, hs3_up_le, hs3_up_step, hs3_upeq,
          hruns_col, hsil_col, hes_col_le, hqcol_f, hqcol_cache, hqcol_ss, hqcol_ns, hqcol_cd, hns_t0, hnu_b, sourced⟩ := hcol
        -- A new entry's solicitations are spaced from what `ns_unheld` has for it after any eviction.
        let place : nd.Neighbour6 :=
          { address, entry := en, since := s.now, deadline := dl_new, sent := 0#u8, failed := false,
            want_ns := actions.solicit, ns_spaced_from := lastAsked s3.nd.ns_unheld (ip6Of address)
            confirmed := LinkEffect.apply6Confirmed s.now en.reach true before true }
        have hns_t : ∀ a t, t ∈ q.nd.nsTimes a →
            (∃ n ∈ s.nd.cache.val.set at1.val place, n.address ≠ 0#u128 ∧ ip6Of n.address = a ∧
              ∃ l : U64, n.ns_spaced_from = .At l ∧ t ≤ l.val) ∨
            ((∀ n ∈ s.nd.cache.val.set at1.val place, n.address ≠ 0#u128 → ip6Of n.address ≠ a) ∧
              ∃ u : U64, lastAsked s3.nd.ns_unheld a = .At u ∧ t ≤ u.val) := by
          intro a t ht
          rcases hns_t0 a t ht with ⟨n, hn, hnz, hna, hl⟩ | ⟨hnc, u, hu, htu⟩
          · left
            rcases mem_set_swap (y := place) hn with rfl | hn'
            · simp [LinkEffect.no_neighbour6_eq] at hnz
            · exact ⟨n, hn', hnz, hna, hl⟩
          · by_cases ha : a = ip6Of address
            · subst ha; left
              have hmem := List.getElem_mem (l := s.nd.cache.val.set at1.val place) (n := at1.val)
                (by rw [List.length_set]; exact hat1_lt8)
              rw [List.getElem_set_self] at hmem
              exact ⟨place, hmem, haddr_nz, rfl, u, hu, htu⟩
            · refine Or.inr ⟨fun n hn hnz => ?_, u, hu, htu⟩
              rcases mem_set_swap (y := nd.NO_NEIGHBOUR6) hn with rfl | hn'
              · exact fun e => ha e.symm
              · exact hnc n hn' hnz
        have hs3_reach : s3.nd.reachable_ms = s.nd.reachable_ms := by
          rw [hs3_eq]; exact hs2_keep.nd_reachable_ms
        have hcache_eq' : ∀ a, q_col.nd.cache a =
            ((s.nd.cache.val.set at1.val place).find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = a))).bind (fun n => if n.failed then none else some (readEntry n.entry)) := by
          intro a
          rw [hqcol_cache a, cache_find?_set_other s.nd.cache.val at1.val place hat1_lt8
            (fun i j hi hj hij x y hx hy h1 h2 => inv.cache_nodup i j (hi) (hj) hij x y hx hy h1 h2)
            (fun _ j hj _ nb hnb => hnot_in j (hj) nb hnb) a, hbef_el]
          dsimp only [place]
          dsimp only [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
          by_cases ha : a = ip6Of address
          · subst ha
            have hne_b : ¬ (before.address ≠ 0#u128 ∧ ip6Of address = ip6Of before.address) := by
              rintro ⟨_, heq⟩; exact hnot_in at1.val hat1_lt8 before hbef_get (ip6Of_inj heq.symm)
            simp only [Option.map_some, haddr_nz, hne_b, ne_eq, not_false_eq_true, and_self, Bool.false_eq_true, ↓reduceIte]
          · simp only [ha, and_false, ↓reduceIte]
            split_ifs with hb
            · rfl
            · rw [inv.cache_eq a]
        have hfields' : ∀ n ∈ s.nd.cache.val.set at1.val place, n.address ≠ 0#u128 →
            CacheFields s.now.val (cacheDeadline s.nd n) (q_col.nd.since (ip6Of n.address)) (q_col.nd.sent (ip6Of n.address)) n := by
          intro n hn hnz
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
          have hj8 : j < s.nd.cache.val.length := by rw [List.length_set] at hj; exact hj
          by_cases hja : j = at1.val
          · subst hja; rw [List.getElem_set_self]
            have hne_b : ip6Of address ≠ ip6Of before.address ∨ before.address = 0#u128 :=
              Or.inl fun e => hnot_in at1.val hat1_lt8 before hbef_get (ip6Of_inj e.symm)
            have hss := hqcol_ss (ip6Of address) hne_b
            have hmoved : decide ((q.nd.cache (ip6Of address)).map (·.reach) ≠ (Option.map readEntry (some en)).map (·.reach)) = true := by
              rw [hq_none]; simp
            have hsince_p : q_col.nd.since (ip6Of address) = s.now.val := by
              rw [hss.1]; simp only [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hmoved, Bool.true_or, and_self, ↓reduceIte, ite_self]
            have hsent_p : q_col.nd.sent (ip6Of address) = 0 := by
              rw [hss.2.1]; simp only [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hmoved, and_self, ↓reduceIte]
            refine { since_eq := fun _ _ => by simp [place, hsince_p]
                     since_owed := fun _ => by simp [place, hsince_p]
                     since_le := by simp [place]
                     sent_eq := fun _ => by simp [place, hsent_p]
                     sent_le := by simp [place]
                     unicast_resolved := fun hw => by obtain ⟨en', heq, hrc⟩ := hsol_reach.2 hw; cases heq; simp [place, hrc]
                     multicast_incomplete := fun hw => by obtain ⟨en', heq, hrc⟩ := hsol_reach.1 hw; cases heq; simp [place, hrc]
                     want_ns_sent := fun hw => ⟨by simp [place], by
                cases hws : actions.solicit with
                | Nothing => exact absurd hws hw
                | Multicast => obtain ⟨en', heq, hrc⟩ := hsol_reach.1 hws; cases heq; exact Or.inl hrc
                | Unicast => obtain ⟨en', heq, hrc⟩ := hsol_reach.2 hws; cases heq; exact Or.inr hrc⟩
                     not_loopback := fun hact => haddr_active en rfl hact
                     deadline_eq := fun _ => ?_
                     spaced_le := fun _ asked => hnu_b.lastAsked asked }
            dsimp only [place, cacheDeadline]
            rw [hdl_new_val]
            cases hrc : en.reach with
            | Reachable | Delay | Stale => rfl
            | Incomplete | Probe =>
              have hne_sol := hinc_sol en rfl (by simp [hrc]) (fun nb hnb hna => absurd hna (hnot_mem nb hnb))
              cases hws : actions.solicit with
              | Nothing => exact absurd hws hne_sol
              | Multicast | Unicast => rfl
          · rw [List.getElem_set_ne (Ne.symm hja)] at hnz ⊢
            have hget_j : s.nd.cache.val[j]? = some (s.nd.cache.val[j]'hj8) :=
              List.getElem?_eq_getElem hj8
            have hne_a : (s.nd.cache.val[j]'hj8).address ≠ address :=
              hnot_in j hj8 _ hget_j
            have hne_ip : ip6Of (s.nd.cache.val[j]'hj8).address ≠ ip6Of address :=
              fun e => hne_a (ip6Of_inj e)
            have hne_b : ip6Of (s.nd.cache.val[j]'hj8).address ≠ ip6Of before.address ∨ before.address = 0#u128 := by
              by_cases hbnz : before.address = 0#u128
              · exact Or.inr hbnz
              · left; intro e
                exact inv.cache_nodup j at1.val hj8 hat1_lt8 hja _ _ hget_j hbef_get hnz hbnz (ip6Of_inj e)
            have hss := hqcol_ss _ hne_b
            have hsince_j : q_col.nd.since (ip6Of (s.nd.cache.val[j]'hj8).address) =
                q.nd.since (ip6Of (s.nd.cache.val[j]'hj8).address) := by
              rw [hss.1]; simp [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hne_ip]
            have hsent_j : q_col.nd.sent (ip6Of (s.nd.cache.val[j]'hj8).address) =
                q.nd.sent (ip6Of (s.nd.cache.val[j]'hj8).address) := by
              rw [hss.2.1]; simp [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hne_ip]
            rw [hsince_j, hsent_j]
            exact inv.cache_fields _ (List.getElem_mem hj8) hnz
        have hns_perm' : q_col.nd.owedNs.Perm ((s.nd.cache.val.set at1.val place).filterMap fun n =>
            if n.address == 0#u128 then none else (readSolicit n.want_ns).map (ip6Of n.address, ·)) := by
          let f : nd.Neighbour6 → Option (_root_.Link.Nd.Ip6 × _root_.Link.Nd.Host.Action) :=
            fun n => if n.address == 0#u128 then none else (readSolicit n.want_ns).map (ip6Of n.address, ·)
          have hfm := filterMap_set_perm f s.nd.cache.val at1.val place hat1_lt8
          have hfpl : (f place).toList = ((readActions actions).filter fun x => x == .multicastNs || x == .unicastNs).map (ip6Of address, ·) := by
            rw [readActions_filter_solicit]; dsimp only [f, place]; simp [haddr_nz]
            cases actions.solicit <;> rfl
          have hfilt_id : q.nd.owedNs.filter (fun p => if p.1 = ip6Of address then
              (p.2 == .multicastNs && (Option.map readEntry (some en)).any (·.reach == .incomplete)) ||
              (p.2 == .unicastNs && (Option.map readEntry (some en)).any (·.reach == .probe)) else true) = q.nd.owedNs := by
            rw [List.filter_eq_self]; intro p hp
            have hmem := inv.owedNs_perm.subset hp
            obtain ⟨nb, hnb, hfp⟩ := List.mem_filterMap.mp hmem
            have hne := hnot_mem nb hnb
            by_cases hz : (nb.address == 0#u128) = true
            · simp [hz] at hfp
            · simp only [hz] at hfp
              cases hwn : nb.want_ns <;> simp [readSolicit, hwn] at hfp
              all_goals (subst hfp; have hne_ip : ip6Of nb.address ≠ ip6Of address := fun e => hne (ip6Of_inj e); simp [hne_ip])
          have hqb_ns_eq : q_base.nd.owedNs = q.nd.owedNs ++ (f place).toList := by
            dsimp only [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
            rw [hfilt_id, ← hfpl]
          rw [hqcol_ns, hqb_ns_eq, hfm.1]
          by_cases hbnz : before.address ≠ 0#u128
          · rw [ite_eq_left hbnz]
            let p_bef : _root_.Link.Nd.Ip6 × _root_.Link.Nd.Host.Action → Bool :=
              fun p => if p.1 = ip6Of before.address then false else true
            have hbef_ne_ip : ip6Of address ≠ ip6Of before.address :=
              fun e => hnot_in at1.val hat1_lt8 before hbef_get (ip6Of_inj e.symm)
            have hkeep_pl : ((f place).toList).filter p_bef = (f place).toList := by
              rw [List.filter_eq_self]; intro p hp
              dsimp only [f, place] at hp
              simp only [haddr_nz, beq_iff_eq, ↓reduceIte] at hp
              cases hws : actions.solicit <;> simp [hws, readSolicit] at hp
              all_goals (subst hp; simp [p_bef, hbef_ne_ip])
            have hkeep_other : ∀ l : List nd.Neighbour6, (∀ nb ∈ l, nb.address ≠ before.address) →
                (l.filterMap f).filter p_bef = l.filterMap f := by
              intro l hl
              rw [List.filter_eq_self]; intro p hp
              obtain ⟨nb, hnb, hfp⟩ := List.mem_filterMap.mp hp
              have hne_a := hl nb hnb
              dsimp only [f] at hfp
              by_cases hz : (nb.address == 0#u128) = true
              · simp [hz] at hfp
              · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hfp
                cases hwn : nb.want_ns <;> simp [readSolicit, hwn] at hfp
                all_goals (subst hfp; have hne_ip : ip6Of nb.address ≠ ip6Of before.address := fun e => hne_a (ip6Of_inj e); simp [p_bef, hne_ip])
            have hkeep_take : ((s.nd.cache.val.take at1.val).filterMap f).filter p_bef = (s.nd.cache.val.take at1.val).filterMap f := by
              refine hkeep_other _ fun nb hnb => ?_
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
              have hj_lt : j < at1.val := by rw [List.length_take] at hj; omega
              have hget : s.nd.cache.val[j]? = some ((s.nd.cache.val.take at1.val)[j]'hj) := by
                rw [← List.getElem?_take_of_lt hj_lt, List.getElem?_eq_getElem hj]
              by_cases hz : ((s.nd.cache.val.take at1.val)[j]'hj).address = 0#u128
              · rw [hz]; exact Ne.symm hbnz
              · exact inv.cache_nodup j at1.val (by omega) hat1_lt8 (by omega) _ _ hget hbef_get hz hbnz
            have hkeep_drop : ((s.nd.cache.val.drop (at1.val + 1)).filterMap f).filter p_bef = (s.nd.cache.val.drop (at1.val + 1)).filterMap f := by
              refine hkeep_other _ fun nb hnb => ?_
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
              have hj8 : at1.val + 1 + j < s.nd.cache.val.length := by rw [List.length_drop] at hj; omega
              have hget : s.nd.cache.val[at1.val + 1 + j]? = some ((s.nd.cache.val.drop (at1.val + 1))[j]'hj) := by
                rw [← List.getElem?_drop, List.getElem?_eq_getElem hj]
              by_cases hz : ((s.nd.cache.val.drop (at1.val + 1))[j]'hj).address = 0#u128
              · rw [hz]; exact Ne.symm hbnz
              · exact inv.cache_nodup (at1.val + 1 + j) at1.val hj8 hat1_lt8 (by omega) _ _ hget hbef_get hz hbnz
            have hmid_nil : ((f (s.nd.cache.val[at1.val]'hat1_lt8)).toList).filter p_bef = [] := by
              rw [hbef_el]; dsimp only [f]; simp only [hbnz, beq_iff_eq, ↓reduceIte]
              cases hwn : before.want_ns <;> simp [readSolicit, p_bef]
            rw [List.filter_append, hkeep_pl]
            have h1 := (List.Perm.filter p_bef inv.owedNs_perm).append_right (f place).toList
            rw [hfm.2, List.filter_append, List.filter_append, hkeep_take, hmid_nil, hkeep_drop, List.append_nil] at h1
            refine h1.trans ?_
            simp only [List.append_assoc]
            exact List.Perm.append_left _ List.perm_append_comm
          · have hbz : before.address = 0#u128 := by by_contra h; exact hbnz h
            rw [ite_eq_right hbnz]
            have hfbef : f (s.nd.cache.val[at1.val]'hat1_lt8) = none := by
              rw [hbef_el]; simp [f, hbz]
            have h1 := inv.owedNs_perm.append_right (f place).toList
            rw [hfm.2, hfbef, Option.toList_none, List.append_nil] at h1
            refine h1.trans ?_
            simp only [List.append_assoc]
            exact List.Perm.append_left _ List.perm_append_comm
        have hcooldown_col : NdCooldownInv (s.nd.cache.val.set at1.val place) s.now.val q_col.nd := by
          intro a hanz dl hdl
          rw [hqcol_cd a]
          have hqb_a : q_base.nd.failedUntil (ip6Of a) =
              if observed = true ∧ a = address then none else q.nd.failedUntil (ip6Of a) :=
            (apply6QBase_failedUntil s q address (some en) actions confirmed m observed a).trans
              (by simp only [Option.isSome_some, Bool.and_true])
          by_cases hab : a = before.address
          · subst hab
            have hne_addr : before.address ≠ address := hnot_in at1.val hat1_lt8 before hbef_get
            by_cases hbf : before.failed = true
            · by_cases hlive : s.now.val < before.deadline.val
              · simp only [hbf, hlive, and_true]
                rw [ite_eq_left hanz]
                constructor
                · intro h; cases h
                · rintro ⟨row, hrow, haddr, hrf, _⟩
                  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hrow
                  have hj8 : j < s.nd.cache.val.length := by rw [List.length_set] at hj; exact hj
                  by_cases hja : j = at1.val
                  · subst hja; rw [List.getElem_set_self] at hrf; simp [place] at hrf
                  · rw [List.getElem_set_ne (Ne.symm hja)] at haddr
                    exact absurd haddr (inv.cache_nodup j at1.val hj8 hat1_lt8 hja _ _
                      (List.getElem?_eq_getElem hj8) hbef_get (haddr ▸ hanz) hanz)
              · simp only [hbf, hlive, and_false, false_and, ↓reduceIte]
                rw [hqb_a]; simp only [hne_addr, and_false, ↓reduceIte]
                rw [inv.nd_cooldown before.address hanz dl hdl]
                constructor
                · rintro ⟨row, hrow, haddr, hrf, hrdl⟩
                  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hrow
                  have hj8 : j < s.nd.cache.val.length := hj
                  by_cases hja : j = at1.val
                  · subst hja; rw [hbef_el] at hrdl; omega
                  · exact absurd haddr (inv.cache_nodup j at1.val hj8 hat1_lt8 hja _ _
                      (List.getElem?_eq_getElem hj) hbef_get (haddr ▸ hanz) hanz)
                · rintro ⟨row, hrow, haddr, hrf, _⟩
                  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hrow
                  have hj8 : j < s.nd.cache.val.length := by rw [List.length_set] at hj; exact hj
                  by_cases hja : j = at1.val
                  · subst hja; rw [List.getElem_set_self] at hrf; simp [place] at hrf
                  · rw [List.getElem_set_ne (Ne.symm hja)] at haddr
                    exact absurd haddr (inv.cache_nodup j at1.val hj8 hat1_lt8 hja _ _
                      (List.getElem?_eq_getElem hj8) hbef_get (haddr ▸ hanz) hanz)
            · have hbf' : before.failed = false := Bool.eq_false_iff.mpr hbf
              simp only [hbf', Bool.false_eq_true, false_and, and_false, ↓reduceIte]
              rw [hqb_a]; simp only [hne_addr, and_false, ↓reduceIte]
              rw [inv.nd_cooldown before.address hanz dl hdl]
              constructor
              · rintro ⟨row, hrow, haddr, hrf, _⟩
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hrow
                have hj8 : j < s.nd.cache.val.length := hj
                by_cases hja : j = at1.val
                · subst hja; rw [hbef_el] at hrf; exact absurd hrf hbf
                · exact absurd haddr (inv.cache_nodup j at1.val hj8 hat1_lt8 hja _ _
                    (List.getElem?_eq_getElem hj) hbef_get (haddr ▸ hanz) hanz)
              · rintro ⟨row, hrow, haddr, hrf, _⟩
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hrow
                have hj8 : j < s.nd.cache.val.length := by rw [List.length_set] at hj; exact hj
                by_cases hja : j = at1.val
                · subst hja; rw [List.getElem_set_self] at hrf; simp [place] at hrf
                · rw [List.getElem_set_ne (Ne.symm hja)] at haddr
                  exact absurd haddr (inv.cache_nodup j at1.val hj8 hat1_lt8 hja _ _
                    (List.getElem?_eq_getElem hj8) hbef_get (haddr ▸ hanz) hanz)
          · simp only [hab, and_false, ↓reduceIte]
            rw [hqb_a]
            by_cases haa : a = address
            · subst haa
              cases hobs : observed
              · simp only [Bool.false_eq_true, false_and, ↓reduceIte]
                rw [inv.nd_cooldown a hanz dl hdl]
                constructor
                · rintro ⟨row, hrow, haddr, _, _⟩; exact absurd haddr (hnot_mem row hrow)
                · rintro ⟨row, hrow, haddr, hrf, _⟩
                  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hrow
                  by_cases hja : j = at1.val
                  · subst hja; rw [List.getElem_set_self] at hrf; simp [place] at hrf
                  · rw [List.getElem_set_ne (Ne.symm hja)] at haddr
                    exact absurd haddr (hnot_mem _ (List.getElem_mem (by simpa using hj)))
              · simp only [and_self, ↓reduceIte]
                constructor
                · intro h; cases h
                · rintro ⟨row, hrow, haddr, hrf, _⟩
                  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hrow
                  by_cases hja : j = at1.val
                  · subst hja; rw [List.getElem_set_self] at hrf; simp [place] at hrf
                  · rw [List.getElem_set_ne (Ne.symm hja)] at haddr
                    exact absurd haddr (hnot_mem _ (List.getElem_mem (by simpa using hj)))
            · simp only [haa, and_false, ↓reduceIte]
              rw [inv.nd_cooldown a hanz dl hdl]
              constructor
              · rintro ⟨row, hrow, haddr, hrf, hrdl⟩
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hrow
                by_cases hja : j = at1.val
                · subst hja; rw [hbef_el] at haddr; exact absurd haddr.symm hab
                · refine ⟨s.nd.cache.val[j]'hj, ?_, haddr, hrf, hrdl⟩
                  have hms : (s.nd.cache.val.set at1.val place)[j]'(by rw [List.length_set]; exact hj) = s.nd.cache.val[j]'hj :=
                    List.getElem_set_ne (Ne.symm hja) _
                  exact hms ▸ List.getElem_mem (by rw [List.length_set]; exact hj)
              · rintro ⟨row, hrow, haddr, hrf, hrdl⟩
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hrow
                by_cases hja : j = at1.val
                · subst hja; rw [List.getElem_set_self] at hrf; simp [place] at hrf
                · rw [List.getElem_set_ne (Ne.symm hja)] at haddr hrf hrdl
                  exact ⟨_, List.getElem_mem (by simpa using hj), haddr, hrf, hrdl⟩
        have hpre_run : ∀ s', discovery.Link.finish_apply6 lm.mem s3 s.now at1 place = ok s' →
            discovery.Link.apply6 lm.mem s s.now address (some en) actions confirmed = ok s' := by
          intro s' hfin
          exact LinkEffect.apply6_of_run lm.mem s s.now address (some en) actions confirmed s'
            (.kept h12.hsettle (.fresh hfresh hclaim_run hat1 hat1_ne8
              { slice := mem_cache_ref s2.nd.cache
                row := hbef0
                evict := hevict_eff
                sameReach := same_reach_spec before.entry.reach en.reach
                spacing := unheld_asked_eq _ _
                stamp := .stamp rfl (by rw [hs3_reach]; exact hdl_new_eq)
                finish := by
                  have hw : LinkEffect.apply6WantNs actions.solicit true before.want_ns = actions.solicit := by
                    cases actions.solicit <;> rfl
                  simpa [place, LinkEffect.apply6Moved, LinkEffect.apply6Restamp, hw]
                    using hfin }))
        have hunsendable' : ∀ n ∈ s.nd.cache.val.set at1.val place, n.address ≠ 0#u128 → n.failed = false →
            CacheUnsendable (q_col.nd.entered (ip6Of n.address)) (q_col.nd.nsTimes (ip6Of n.address)).getLast? n := by
          intro n hn hnz hnl
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
          have hj8 : j < s.nd.cache.val.length := by rw [List.length_set] at hj; exact hj
          by_cases hja : j = at1.val
          · subst hja; rw [List.getElem_set_self]
            have hent_col : q_col.nd.entered (ip6Of address) = s.now.val := by
              have hss := (hqcol_ss (ip6Of address) (by
                by_cases h0 : before.address = 0#u128
                · exact .inr h0
                · exact .inl fun e => hnot_in at1.val hat1_lt8 before hbef_get (ip6Of_inj e.symm))).2.2
              have hq_none : q.nd.cache (ip6Of address) = none := by
                rw [inv.cache_eq]
                have hf : s.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = ip6Of address)) = none := by
                  rw [List.find?_eq_none]; intro nb hnb; simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, not_and]
                  intro _ he; exact hnot_mem nb hnb (ip6Of_inj he)
                rw [hf]; rfl
              rw [hss]; dsimp only [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
              simp [hq_none]
            refine ⟨fun h => by simp [place] at h, fun _ _ => by simp [place, hent_col], fun hr hwn => ?_⟩
            exact absurd hwn (hinc_sol en rfl hr (fun nb hnb he => absurd he (hnot_mem nb hnb)))
          · rw [List.getElem_set_ne (Ne.symm hja)] at hnz hnl ⊢
            have hne_a : (s.nd.cache.val[j]'hj8).address ≠ address :=
              hnot_in j hj8 _ (List.getElem?_eq_getElem hj8)
            have hne_ip : ip6Of (s.nd.cache.val[j]'hj8).address ≠ ip6Of address :=
              fun e => hne_a (ip6Of_inj e)
            have hne_b : ip6Of (s.nd.cache.val[j]'hj8).address ≠ ip6Of before.address ∨ before.address = 0#u128 := by
              by_cases h0 : before.address = 0#u128
              · exact .inr h0
              · exact .inl fun e => inv.cache_nodup j at1.val hj8 hat1_lt8 hja _ _
                  (List.getElem?_eq_getElem hj8) hbef_get hnz h0 (ip6Of_inj e)
            have hent : q_col.nd.entered (ip6Of (s.nd.cache.val[j]'hj8).address) =
                q.nd.entered (ip6Of (s.nd.cache.val[j]'hj8).address) := by
              rw [(hqcol_ss _ hne_b).2.2]
              simp [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hne_ip]
            have hnst : q_col.nd.nsTimes = q.nd.nsTimes := hqcol_f.ns_times
            rw [hent, hnst]
            exact inv.cache_unsendable _ (List.getElem_mem hj8) hnz hnl
        exact ⟨⟨at1, s3, place, es_col, q_col, hpre_run, hat1_lt8, hs3_eq, hs3_ulen, hs3_up_le,
          hs3_up_step, hs3_upeq, rfl, rfl, hruns_col, hsil_col, hes_col_le, hqcol_f,
          fun j hj _ nb hnb => hnot_in j hj nb hnb, hcache_eq', hfields', hunsendable', hns_perm',
          hns_t, hnu_b,
          List.set_set (a := nd.NO_NEIGHBOUR6) (b := place) .. ▸ sourced.write _ fun _ _ asked => sourced.lastAsked asked,
          (fun _ asked => hnu_b.lastAsked asked), Or.inr rfl, fun _ => rfl, rfl, hcooldown_col⟩⟩


end LinkLayerNdCore
