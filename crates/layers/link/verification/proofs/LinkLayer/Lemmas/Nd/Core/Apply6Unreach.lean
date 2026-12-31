import LinkLayer.Lemmas.Nd.Core.DropOwed
import LinkLayer.Effect.Constants
import LinkWire.Constants

/-! # `apply6` when address resolution fails (RFC 4861 section 7.3.3)

This file: `apply6_unreach_spec`. -/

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

/-- `apply6` for an exhausted INCOMPLETE entry (RFC 4861 section 7.3.3: address
resolution failed). With room in the upward queue the link queues the
unreachable notice, drops the advertisements waiting on the neighbour and
keeps the row hidden until the next millisecond; the model deletes the entry,
which the hidden row stands for. With the queue full nothing changes. -/
theorem apply6_unreach_spec {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (place : Usize) (hpl : place.val < s.nd.cache.val.length) (n : nd.Neighbour6)
    (hn : s.nd.cache.val[place.val]? = some n) (hnz : n.address ≠ 0#u128)
    (hlive : n.failed = false) (hrc : n.entry.reach = .Incomplete) (hwn : n.want_ns = .Nothing)
    (m : Bool) (hm : _root_.Link.Calls.missedAt c q.nd s.now.val m) :
    let acts : nd.Actions := { routers := .Keep, solicit := .Nothing, queued := .Unreachable }
    ∃ s', discovery.Link.apply6 lm.mem s s.now n.address none acts discovery.Confirmed.No =
        (if s.owed_up_len.val < s.owed_up.val.length then discovery.Link.pass_router lm.mem s' n.address else ok s') ∧
      s' = { s with
        nd := { s.nd with
          cache := s'.nd.cache, routers := s'.nd.routers, dests := s'.nd.dests,
          generation := s'.nd.generation, ns_unheld := s'.nd.ns_unheld }
        owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len
        owed_up := s'.owed_up, owed_up_len := s'.owed_up_len
        due := s'.due } ∧
      s'.due.val ≤ s.due.val ∧
      ((s.owed_up_len.val < s.owed_up.val.length ∧
          StateInv c s' (apply6FailureQBase s q n.address m)) ∨
        (¬ s.owed_up_len.val < s.owed_up.val.length ∧ s' = s)) := by
  intro acts
  have hn_mem : n ∈ s.nd.cache.val := List.mem_of_getElem? hn
  have hn_cf := inv.cache_fields n hn_mem hnz
  have hn_nm := inv.cache_nonmcast n hn_mem hnz
  have hfirst : ∀ j < place.val, ∀ nb, s.nd.cache.val[j]? = some nb → nb.address ≠ n.address := by
    intro j hj nb hnb heq
    exact inv.cache_nodup j place.val (by omega) hpl (by omega) _ _ hnb hn (heq ▸ hnz) hnz heq
  have hother : ∀ j < s.nd.cache.val.length, j ≠ place.val → ∀ nb, s.nd.cache.val[j]? = some nb → nb.address ≠ n.address := by
    intro j hj hne nb hnb heq
    exact inv.cache_nodup j place.val hj hpl hne _ _ hnb hn (heq ▸ hnz) hnz heq
  have hexec_of : ∀ r, discovery.Link.fail_resolution6 lm.mem s s.now n.address = r →
      discovery.Link.apply6 lm.mem s s.now n.address none acts discovery.Confirmed.No = r := by
    intro r h
    unfold discovery.Link.apply6
    simp only [acts, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
    exact h
  by_cases hroom : s.owed_up_len.val < s.owed_up.val.length
  swap
  · exact ⟨s, by rw [ite_eq_right hroom]; exact hexec_of _ (fail_resolution6_full s s.now n.address hroom),
      rfl, le_refl _, Or.inr ⟨hroom, rfl⟩⟩
  obtain ⟨s', dl, fail_resolution6_room_post⟩ :=
    fail_resolution6_room s s.now n.address inv.owed_up_start_lt hroom inv.owed_start_lt inv.owed_len_le
      place hpl n hn rfl hnz hfirst
  have hfr := fail_resolution6_room_post.run
  have hdl := fail_resolution6_room_post.deadline_val
  have hdl_lt := fail_resolution6_room_post.deadline_lt
  have hs'_eq := fail_resolution6_room_post.frame
  have hcache' := fail_resolution6_room_post.cache_val
  have hdue' := fail_resolution6_room_post.due
  have hulen' := fail_resolution6_room_post.len_eq
  have upPlaces := fail_resolution6_room_post.up_places
  have hupring' := fail_resolution6_room_post.up_ring
  have hos' := fail_resolution6_room_post.owed_start_lt
  have hol' := fail_resolution6_room_post.owed_len_le
  have hring' := fail_resolution6_room_post.owed_ring
  have hdue_le : s'.due.val ≤ s.due.val := by
    rw [hdue']; split_ifs with h
    · have : dl.val < s.due.val := h; omega
    · exact le_refl _
  refine ⟨s', by rw [ite_eq_left hroom]; exact hexec_of _ hfr, by rw [hs'_eq], hdue_le, Or.inl ⟨hroom, ?_⟩⟩
  -- The model after the failure.
  let q_base := apply6FailureQBase s q n.address m
  let x : nd.Neighbour6 := { n with deadline := dl, failed := true }
  have hq_n : q.nd.cache (ip6Of n.address) = some (readEntry n.entry) := by
    rw [cache_of_mem inv hn_mem hnz, hlive]; rfl
  have hu_t : (readActions { routers := .Keep, solicit := .Nothing, queued := .Unreachable }).contains
      .addressUnreachable = true := by rw [readActions_contains_unreach]; rfl
  have hsol_nil : ((readActions { routers := .Keep, solicit := .Nothing, queued := .Unreachable }).filter
      fun x => x == .multicastNs || x == .unicastNs) = [] := by rw [readActions_filter_solicit]; rfl
  have haddr_ne_all : n.address ≠ nd.ALL_NODES := by
    intro heq; apply hn_nm; rw [heq]; simp [LinkEffect.all_nodes_eq, LinkWire.all_nodes_eq]
  have hqb_cache : ∀ a, q_base.nd.cache a = if a = ip6Of n.address then none else q.nd.cache a := by
    intro a; simp [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
  have hqb_since : ∀ a, a ≠ ip6Of n.address → q_base.nd.since a = q.nd.since a := by
    intro a ha; simp [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, ha]
  have hqb_sent : ∀ a, a ≠ ip6Of n.address → q_base.nd.sent a = q.nd.sent a := by
    intro a ha; simp [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, ha]
  have huniq : ∀ nb ∈ s.nd.cache.val, nb.address = n.address → nb = n := by
    intro nb hnb ha
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
    have hj8 : j < s.nd.cache.val.length := hj
    by_cases hjp : j = place.val
    · subst hjp
      have h := List.getElem?_eq_getElem hj; rw [hn] at h; exact Option.some.inj h.symm
    · exact absurd ha (hother j hj8 hjp _ (List.getElem?_eq_getElem hj))
  have hq_not_ns : ∀ p ∈ q.nd.owedNs, p.1 ≠ ip6Of n.address := by
    intro p hp heq
    obtain ⟨nb, hnb, hfp⟩ := List.mem_filterMap.mp (inv.owedNs_perm.mem_iff.mp hp)
    by_cases hz : (nb.address == 0#u128) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hz)] at hfp; cases hfp
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hz)] at hfp
      cases hwn' : nb.want_ns <;> simp only [readSolicit, hwn', Option.map_none, Option.map_some] at hfp
      · cases hfp
      all_goals
        cases hfp
        have ha : nb.address = n.address := ip6Of_inj heq
        rw [huniq nb hnb ha, hwn] at hwn'; cases hwn'
  have hqb_ns : q_base.nd.owedNs = q.nd.owedNs := by
    simp only [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
      hsol_nil, List.map_nil, List.append_nil]
    rw [List.filter_eq_self]
    intro p hp; simp [hq_not_ns p hp]
  -- The owed rings.
  obtain ⟨dropped0, live0, hperm0, hdrop0, hlive0⟩ := inv.owed_nd_rel
  have hdrop0_m : ∀ x ∈ dropped0, (q.nd.assigned x.target = true ∧
        (q.nd.own.any fun o => o.address == x.target && o.anycast) = true) ∧ m = true :=
    fun x hx => ⟨(hdrop0 x hx).1, missedAt_of_dropped_mem inv hm hperm0 hdrop0 hx⟩
  have harps' : owedArps (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8) =
      owedArps (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) := by
    rw [hring', owedArps_filter_nd_only]
  have hnds' : owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8) =
      (owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)).filter
        (fun out => !(decide (out.destination = n.address) && decide (out.destination ≠ nd.ALL_NODES))) := by
    rw [hring', owedNds_filter_nd_only]
    congr 1; funext out
    by_cases h1 : out.destination = n.address
    · rw [h1]; simp [haddr_ne_all]
    · simp [h1]
  let p_sol : _root_.Link.Calls.Solicited → Bool :=
    fun sol => !(sol.ip.src == ip6Of n.address && !_root_.Link.Nd.isUnspecified sol.ip.src)
  have hlive' : List.Forall₂ (NdNaRel c q s.address)
      (owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8)) (live0.filter p_sol) := by
    rw [hnds']
    refine list_forall2_filter hlive0 fun out sol hrel => ?_
    dsimp only [p_sol]
    by_cases hdst : out.destination = n.address
    · have hne : out.destination ≠ nd.ALL_NODES := hdst ▸ haddr_ne_all
      obtain ⟨hnu, hsrc⟩ := ndNaRel_non_allNodes_src hrel hne
      rw [hdst] at hsrc
      simp only [hdst, decide_true, haddr_ne_all, ne_eq, not_false_eq_true, Bool.and_self,
        Bool.not_true, ← hsrc, beq_self_eq_true]
      rw [hsrc, hnu]; rfl
    · simp only [hdst, decide_false, Bool.false_and, Bool.not_false]
      symm; rw [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      by_cases hu : _root_.Link.Nd.isUnspecified sol.ip.src = true
      · exact Or.inr (by simp [hu])
      · left; intro heq
        have h3 := hrel.destination_eq
        dsimp only [ndNaReplyOf, _root_.Link.Nd.Host.naReply] at h3
        have hnu : ¬ sol.ip.src = _root_.Link.Nd.unspecified := by
          intro h; apply hu; rw [h]; decide
        simp only [hnu, ↓reduceIte] at h3
        exact hdst (ip6Of_inj (h3.trans heq))
  have hperm' : q_base.nd.owedNa.Perm (dropped0.filter p_sol ++ live0.filter p_sol) := by
    have hna : q_base.nd.owedNa = q.nd.owedNa.filter p_sol := by
      simp only [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
        hu_t, ↓reduceIte, p_sol]
    rw [hna, ← List.filter_append]
    exact List.Perm.filter p_sol hperm0
  have hup_eq : q_base.nd.owedUp =
      (ringElems s'.owed_up.val s'.owed_up_start.val s'.owed_up_len.val s'.owed_up.val.length).map readOwedUp := by
    have hst' : s'.owed_up_start = s.owed_up_start := by rw [hs'_eq]
    rw [hupring', List.map_append, ← inv.owed_up_eq]
    have hlen : q.nd.owedUp.length = s.owed_up_len.val := by
      rw [inv.owed_up_eq]; simp [ringElems]
    simp only [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
      hu_t, ↓reduceIte, _root_.Link.Calls.pushOwedUp, readOwedUp, ip6Of_toList, List.map_cons, List.map_nil]
    simp [hlen]; omega
  -- The new cache.
  have hx_addr : x.address = n.address := rfl
  have hcache_nodup' : ∀ i j, i < s.nd.cache.val.length → j < s.nd.cache.val.length → i ≠ j → ∀ n1 n2,
      s'.nd.cache.val[i]? = some n1 → s'.nd.cache.val[j]? = some n2 →
      n1.address ≠ 0#u128 → n2.address ≠ 0#u128 → n1.address ≠ n2.address := by
    intro i j hi hj hij n1 n2 hn1 hn2 h1nz h2nz
    rw [hcache'] at hn1 hn2
    by_cases hi0 : i = place.val
    · subst hi0; rw [List.getElem?_set_self hpl] at hn1; cases hn1
      rw [List.getElem?_set_ne hij] at hn2
      exact Ne.symm (hother j hj (Ne.symm hij) n2 hn2)
    · rw [List.getElem?_set_ne (Ne.symm hi0)] at hn1
      by_cases hj0 : j = place.val
      · subst hj0; rw [List.getElem?_set_self hpl] at hn2; cases hn2
        exact hother i hi hi0 n1 hn1
      · rw [List.getElem?_set_ne (Ne.symm hj0)] at hn2
        exact inv.cache_nodup i j hi hj hij n1 n2 hn1 hn2 h1nz h2nz
  have hn_el : s.nd.cache.val[place.val]'hpl = n := by
    have h := List.getElem?_eq_getElem (by exact hpl : place.val < s.nd.cache.val.length)
    rw [hn] at h; exact Option.some.inj h.symm
  have hcache_eq' : ∀ a, q_base.nd.cache a =
      (s'.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = a))).bind
        (fun n => if n.failed then none else some (readEntry n.entry)) := by
    intro a
    rw [hcache', cache_find?_set_other s.nd.cache.val place.val x hpl
      (fun i j hi hj hij x y hx hy h1 h2 => inv.cache_nodup i j (hi)
        (hj) hij x y hx hy h1 h2)
      (fun _ j hj hne nb hnb => hother j (hj) hne nb hnb) a, hn_el, hqb_cache]
    by_cases ha : a = ip6Of n.address
    · simp [ha, x, hnz]
    · have ha' : ¬ (a = ip6Of x.address) := ha
      simp only [ha, ↓reduceIte, ha', and_false]
      exact inv.cache_eq a
  have hmem_set : ∀ nb ∈ s'.nd.cache.val, nb = x ∨ (nb ∈ s.nd.cache.val ∧ nb.address ≠ n.address ∨ nb.address = 0#u128) := by
    intro nb hnb
    rw [hcache'] at hnb
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
    have hj8 : j < s.nd.cache.val.length := by rw [List.length_set] at hj; exact hj
    by_cases hjp : j = place.val
    · subst hjp; left; exact List.getElem_set_self _
    · right
      rw [List.getElem_set_ne (Ne.symm hjp)]
      by_cases hz : (s.nd.cache.val[j]'hj8).address = 0#u128
      · exact Or.inr hz
      · exact Or.inl ⟨List.getElem_mem _, hother j hj8 hjp _ (List.getElem?_eq_getElem _)⟩
  have hinv_m := inv.with_missedDeadline m (fun h => hm.mpr (Or.inl h))
  rw [hs'_eq]
  exact
    (LinkStateFrame.inv_frame hinv_m [.owed, .owedStart, .owedLen, .owedUp, .owedUpLen, .due, .ndCache] [.ndCache, .ndLost, .ndFailedUntil, .ndSince, .ndEntered, .ndSent, .ndOwedNa, .ndOwedNs, .ndOwedUp]
      (by frame_same [hs'_eq, hfm.1, hfx])
      (by
        intro part kept
        cases part <;> first
          | (exfalso; revert kept; decide)
          | rfl)
      (by
        state_frame_rest
        case noticePlaces =>
          exact inv.notice_places.same (tablePlaces_eq.mpr ⟨rfl, by rw [hcache', List.length_set], upPlaces⟩)
        case owedUpStartLt => exact inv.owed_up_start_lt.trans_eq upPlaces.symm
        case owedStartLt =>
          exact hos'
        case owedLenLe =>
          exact Nat.le_trans hol' inv.owed_len_le
        case owedArpRel =>
          dsimp only; rw [harps']; exact inv.owed_arp_rel
        case deferredNowFresh =>
          exact deferredNowFresh_of_sublist inv.deferred_now_fresh rfl rfl rfl (fun o ho => by
            have ho' : o ∈ owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8) := ho
            rw [hnds'] at ho'; exact List.mem_of_mem_filter ho')
        case owedNdRel =>
          refine ⟨dropped0.filter p_sol, live0.filter p_sol, hperm',
            fun x hx => (hdrop0_m x (List.mem_of_mem_filter hx)).imp_right .inl, ?_⟩
          have hcongr : ∀ out sol, NdNaRel c q s.address out sol →
              NdNaRel c (apply6FailureQBase s q n.address m) s.address out sol :=
            fun out sol hrel => ndNaRel_congr hrel rfl rfl (fun a => by
              have h := hqb_cache a
              split_ifs at h
              · exact Or.inl h
              · exact Or.inr h)
          exact hlive'.imp (fun a b hab => hcongr a b hab)
        case nbTold => exact inv.nb_told.of_failures4 (failures4_act ..)
        case owedUpLenLe =>
          show s'.owed_up_len.val ≤ s'.owed_up.val.length; omega
        case owedUpEq =>
          have hst : s'.owed_up_start = s.owed_up_start := by rw [hs'_eq]
          show q_base.nd.owedUp = (ringElems s'.owed_up.val s.owed_up_start.val s'.owed_up_len.val s'.owed_up.val.length).map readOwedUp
          rw [← hst]; exact hup_eq
        case cacheNodup =>
          have rows : s'.nd.cache.val.length = s.nd.cache.val.length := by rw [hcache', List.length_set]
          exact fun i j hi hj => hcache_nodup' i j (hi.trans_eq rows) (hj.trans_eq rows)
        case cacheNonmcast =>
          intro nb hnb hnbz
          rcases hmem_set nb hnb with rfl | ⟨hm', -⟩ | hz
          · exact hn_nm
          · exact inv.cache_nonmcast nb hm' hnbz
          · exact absurd hz hnbz
        case cacheEq =>
          exact hcache_eq'
        case cacheFields =>
          intro nb hnb hnbz
          rcases hmem_set nb hnb with rfl | ⟨hm', hne⟩ | hz
          · exact { hn_cf with
              since_eq := fun h => by simp [x] at h
              since_owed := fun h => by simp [x] at h
              sent_eq := fun h => by simp [x] at h
              deadline_eq := fun h => by simp [x] at h }
          · have hne_ip : ip6Of nb.address ≠ ip6Of n.address := fun e => hne (ip6Of_inj e)
            rw [hqb_since _ hne_ip, hqb_sent _ hne_ip]; exact inv.cache_fields nb hm' hnbz
          · exact absurd hz hnbz
        case cacheFailed =>
          intro nb hnb
          have hnb' : nb ∈ s.nd.cache.val.set place.val x := by rw [← hcache']; exact hnb
          exact cacheFailed_set _ _ x inv.cache_failed (fun _ _ => ⟨hrc, hwn, hdl_lt⟩) nb hnb'
        case ndCooldown =>
          change NdCooldownInv s'.nd.cache.val s.now.val q_base.nd
          rw [hcache']
          refine NdCooldownInv.update (key := n.address)
            (expiry := some (min (2 ^ 64 - 2) (s.now.val + 1))) inv.nd_cooldown hn ?_ ?_ ?_ ?_ ?_
          · intro i row hrow same
            obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp hrow
            by_contra different
            exact hother i (by simpa using hi) different row hrow same
          · intro _ different
            exact (different rfl).elim
          · intro _ different
            exact (different rfl).elim
          · exact apply6FailureQBase_failedUntil s q n.address m
          · intro d _
            have hdl' : dl.val = min (2 ^ 64 - 2) (s.now.val + 1) := by
              rw [hdl, u64_max_nat]
              omega
            simp [hdl']
        case owedNsPerm =>
          show q_base.nd.owedNs.Perm (s'.nd.cache.val.filterMap _)
          rw [hqb_ns, hcache']
          let f : nd.Neighbour6 → Option (_root_.Link.Nd.Ip6 × _root_.Link.Nd.Host.Action) :=
            fun n => if n.address == 0#u128 then none else (readSolicit n.want_ns).map (ip6Of n.address, ·)
          have hfm := filterMap_set_perm f s.nd.cache.val place.val x hpl
          have hfx : f x = f n := rfl
          rw [hn_el] at hfm
          change q.nd.owedNs.Perm ((s.nd.cache.val.set place.val x).filterMap f)
          rw [hfm.1, hfx, ← hfm.2]
          exact inv.owedNs_perm
        case nsTimesBound =>
          dsimp only
          intro a t ht
          rcases inv.nsTimes_bound a t ht with ⟨nb, hnb, hnbz, hnba, l, hnl, htl⟩ | ⟨hnc, u, hu, htu⟩
          · by_cases hna : nb.address = n.address
            · have := huniq nb hnb hna; subst this
              refine Or.inl ⟨x, ?_, hnbz, hnba, l, hnl, htl⟩
              rw [hcache']; exact List.mem_of_getElem? (List.getElem?_set_self hpl)
            · refine Or.inl ⟨nb, ?_, hnbz, hnba, l, hnl, htl⟩
              rw [hcache']
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
              have hj8 : j < s.nd.cache.val.length := hj
              have hjp : j ≠ place.val := fun e => by subst e; rw [hn_el] at hna; exact hna rfl
              have hms : (s.nd.cache.val.set place.val x)[j]'(by rw [List.length_set]; exact hj) =
                  s.nd.cache.val[j]'hj := List.getElem_set_ne (Ne.symm hjp) _
              exact hms ▸ List.getElem_mem _
          · refine Or.inr ⟨fun nb hnb hnbz => ?_, u, hu, htu⟩
            rw [hcache'] at hnb
            exact uncached_set (n' := x) hnc (fun h => hnc n hn_mem h) nb hnb hnbz
        case nsSourced =>
          dsimp only
          rw [hcache']
          have based := inv.ns_sourced.entry s.now.val (ip6Of n.address) none false
          exact based.write _ (based.rows n hn_mem)
        case cacheSpacedLeSince =>
          intro nb hnb hnbz l hl
          rcases hmem_set nb hnb with rfl | ⟨hm', -⟩ | hz
          · exact inv.cache_spaced_le_since n hn_mem hnz l hl
          · exact inv.cache_spaced_le_since nb hm' hnbz l hl
          · exact absurd hz hnbz
        case cacheUnsendable =>
          intro nb hnb hnbz hnbl
          rcases hmem_set nb hnb with rfl | ⟨hm', hne⟩ | hz
          · simp [x] at hnbl
          · have hne_ip : ip6Of nb.address ≠ ip6Of n.address := fun e => hne (ip6Of_inj e)
            have hent : q_base.nd.entered (ip6Of nb.address) = q.nd.entered (ip6Of nb.address) := by
              simp [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hne_ip]
            rw [hent]
            exact inv.cache_unsendable nb hm' hnbz hnbl
          · exact absurd hz hnbz
        case dueBoundFld =>
          dsimp only [dueBound]
          obtain ⟨d1, d2, d3, d4⟩ := inv.due_bound
          refine ⟨Nat.le_trans hdue_le d1,
            fun i hi o ho ht => Nat.le_trans hdue_le (d2 i hi o ho ht), ?_,
            fun r hr hnz' => Nat.le_trans hdue_le (d4 r hr hnz')⟩
          intro nb hnb hnbz
          rcases hmem_set nb hnb with rfl | ⟨hm', -⟩ | hz
          · refine ⟨?_, fun h => absurd hwn h⟩
            rw [hdue']; split_ifs with h
            · exact le_refl _
            · exact Nat.le_of_not_lt h
          · obtain ⟨da, db⟩ := d3 nb hm' hnbz
            exact ⟨Nat.le_trans hdue_le da, fun h => Nat.le_trans hdue_le (db h)⟩
          · exact absurd hz hnbz))

end LinkLayerNdCore
