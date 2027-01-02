import RouterProofs.Effect.Interface.PlacesAsks
import RouterProofs.Contained.Link.PlacesNoSourceGuardTimers

/-! # Preservation of `NoDueUnsendable6` across router link operations

Proves `NoDueUnsendable6` preservation across `dad_timer`, `found_duplicate`,
`forget6`, `fail_resolution6`, `apply6`, `timers`, `prepare`, `emit`, `want`,
and `wrap` on concrete router `Places` links. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link RouterAccept
open RouterProofs.Effect.Places (PLink placesMem)
open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Contained.Link

/-! ## 1. Field transport and `own`-table monotonicity helpers -/

theorem noDueUnsendable6_of_fields {ms : Nat} {s s' : PLink}
    (h : NoDueUnsendable6 ms s)
    (e1 : s'.nd.own = s.nd.own) (e2 : s'.nd.own_len = s.nd.own_len)
    (e3 : s'.nd.cache = s.nd.cache) (e4 : s'.nd.retrans_ms = s.nd.retrans_ms) :
    NoDueUnsendable6 ms s' := fun hnz hasrc htent n hn ha0 hnf hinc => by
  rw [e3] at hn
  rw [assigned_source_eq_of_own e1 e2] at hasrc
  rw [has_tentative_eq_of_own e1 e2] at htent
  rw [e4]
  exact h (fun j hj o hg => hnz j (e2.symm ▸ hj) o (e1.symm ▸ hg)) hasrc htent n hn ha0 hnf hinc

private theorem assigned_source_zero_of_no_assigned_unicast {n : Effect.Places.PNd}
    (hlen : n.own_len.val ≤ 8)
    (hno : ∀ j < n.own_len.val, ∀ o, n.own.val[j]? = some o → ¬ (o.state = .Assigned ∧ o.anycast = false)) :
    nd.Nd.assigned_source placesMem n = ok 0#u128 := by
  obtain ⟨sl, hsl⟩ : ∃ sl, nd.Nd.owned placesMem n = ok sl := by
    unfold nd.Nd.owned
    change ∃ sl, (do
      let sr ← Array.Insts.CoreConvertAsRefSlice.as_ref n.own
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice nd.Own) sr
        { «end» := n.own_len }) = ok sl
    rw [LinkLayerState.array_as_ref_eq, Std.bind_ok]
    simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index]
    have hb : n.own_len.val ≤ n.own.to_slice.length := by
      simp [Slice.length, Array.val_to_slice, n.own.property]; omega
    rw [ite_eq_left hb]; exact ⟨_, rfl⟩
  obtain ⟨hsl_len, hsl_get⟩ := Top.places_nd_owned_spec hlen hsl
  unfold nd.Nd.assigned_source; rw [hsl, Std.bind_ok]
  have hloop : ∀ (k : Nat) (at_ : Usize), n.own_len.val - at_.val = k → at_.val ≤ n.own_len.val →
      nd.Nd.assigned_source_loop sl at_ = ok 0#u128 := by
    intro k; induction k with
    | zero =>
      intro at_ _ _
      rw [nd.Nd.assigned_source_loop.eq_1, ite_eq_right (by scalar_tac)]
    | succ k ih =>
      intro at_ _ _
      obtain ⟨o, ho, hov⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec sl at_ (by omega))
      obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
      have hat1v' : at1.val = at_.val + 1 := by rw [hat1v]; rfl
      have hoget : n.own.val[at_.val]? = some o := by
        have h1 : sl.val[at_.val]? = some o := by
          rw [List.getElem?_eq_getElem (by rw [← Slice.length]; omega)]; exact congrArg some hov.symm
        rw [hsl_get at_.val (by omega)] at h1; exact h1
      rw [nd.Nd.assigned_source_loop.eq_1, ite_eq_left (by scalar_tac), ho, Std.bind_ok]
      cases hs : o.state with
      | Assigned =>
        cases ha : o.anycast with
        | false => exact False.elim (hno at_.val (by omega) o hoget ⟨hs, ha⟩)
        | true =>
          simp only [Std.bind_ok, not_true_eq_false, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hat1]
          exact ih at1 (by omega) (by omega)
      | Tentative | Duplicate =>
        simp only [Std.bind_ok, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hat1]
        exact ih at1 (by omega) (by omega)
  exact hloop n.own_len.val 0#usize (by scalar_tac) (by scalar_tac)

private theorem exists_tentative_of_has_tentative_true {n : Effect.Places.PNd}
    (hlen : n.own_len.val ≤ 8) (h : nd.Nd.has_tentative placesMem n = ok true) :
    ∃ j < n.own_len.val, ∃ o, n.own.val[j]? = some o ∧ o.state = .Tentative := by
  unfold nd.Nd.has_tentative at h
  obtain ⟨sl, hsl, hloop⟩ := Library.bind_ok_inv h
  obtain ⟨hsl_len, hsl_get⟩ := Top.places_nd_owned_spec hlen hsl
  have haux : ∀ (k : Nat) (at_ : Usize), n.own_len.val - at_.val = k → at_.val ≤ n.own_len.val →
      nd.Nd.has_tentative_loop sl at_ = ok true →
      ∃ j < n.own_len.val, ∃ o, n.own.val[j]? = some o ∧ o.state = .Tentative := by
    intro k; induction k with
    | zero =>
      intro at_ _ _ hr
      rw [nd.Nd.has_tentative_loop.eq_1, ite_eq_right (by scalar_tac)] at hr
      cases Library.ok_inj hr
    | succ k ih =>
      intro at_ _ _ hr
      rw [nd.Nd.has_tentative_loop.eq_1, ite_eq_left (by scalar_tac)] at hr
      obtain ⟨o, ho, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨o', ho', hov⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec sl at_ (by omega))
      obtain rfl := Library.ok_inj (ho.symm.trans ho')
      have hoget : n.own.val[at_.val]? = some o := by
        have h1 : sl.val[at_.val]? = some o := by
          rw [List.getElem?_eq_getElem (by rw [← Slice.length]; omega)]; exact congrArg some hov.symm
        rw [hsl_get at_.val (by omega)] at h1; exact h1
      cases hs : o.state with
      | Tentative => exact ⟨at_.val, by omega, o, hoget, hs⟩
      | Assigned | Duplicate =>
        rw [hs] at hr; simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at hr
        obtain ⟨at1, hat1, hr⟩ := Library.bind_ok_inv hr
        have hat1v : at1.val = at_.val + 1 := by rw [Library.add_val hat1]; rfl
        exact ih at1 (by omega) (by omega) hr
  exact haux n.own_len.val 0#usize (by scalar_tac) (by scalar_tac) hloop

theorem noDueUnsendable6_of_own_step {ms : Nat} {s s' : PLink}
    (hinv : PlacesLinkInv s) (h : NoDueUnsendable6 ms s)
    (hlen : s'.nd.own_len = s.nd.own_len)
    (hcache : s'.nd.cache = s.nd.cache) (hret : s'.nd.retrans_ms = s.nd.retrans_ms)
    (hown : ∀ j < s.nd.own_len.val, ∀ o o',
      s.nd.own.val[j]? = some o → s'.nd.own.val[j]? = some o' →
      o'.address = o.address ∧
      (o.state = .Assigned ∧ o.anycast = false → o'.state = .Assigned ∧ o'.anycast = false) ∧
      (o'.state = .Tentative → o.state = .Tentative)) :
    NoDueUnsendable6 ms s' := by
  intro hnz' hasrc' htent' n hn ha0 hnf hinc
  have hget_pair : ∀ j < s.nd.own_len.val, ∀ o, s.nd.own.val[j]? = some o →
      ∃ o', s'.nd.own.val[j]? = some o' := fun j hj _ _ => by
    have : j < s'.nd.own.val.length := by rw [s'.nd.own.property]; have := hinv.own_len_le; scalar_tac
    exact ⟨_, List.getElem?_eq_getElem this⟩
  have hget_pair' : ∀ j < s.nd.own_len.val, ∀ o', s'.nd.own.val[j]? = some o' →
      ∃ o, s.nd.own.val[j]? = some o := fun j hj _ _ => by
    have : j < s.nd.own.val.length := by rw [s.nd.own.property]; have := hinv.own_len_le; scalar_tac
    exact ⟨_, List.getElem?_eq_getElem this⟩
  have hnz : ∀ j < s.nd.own_len.val, ∀ o, s.nd.own.val[j]? = some o → o.address ≠ 0#u128 := by
    intro j hj o hg
    obtain ⟨o', hg'⟩ := hget_pair j hj o hg
    rw [← (hown j hj o o' hg hg').1]
    exact hnz' j (hlen.symm ▸ hj) o' hg'
  have hinv_f : PlacesLinkInv { s with nd := { s.nd with own := s'.nd.own } } :=
    Top.placesLinkInv_copy hinv rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hasrc : nd.Nd.assigned_source placesMem s.nd = ok 0#u128 := by
    refine assigned_source_zero_of_no_assigned_unicast hinv.own_len_le fun j hj o hg ⟨hass, hna⟩ => ?_
    obtain ⟨o', hg'⟩ := hget_pair j hj o hg
    obtain ⟨hass', hna'⟩ := (hown j hj o o' hg hg').2.1 ⟨hass, hna⟩
    have hasrc_f : nd.Nd.assigned_source placesMem { s.nd with own := s'.nd.own } = ok 0#u128 := by
      rw [assigned_source_eq_of_own (n1 := { s.nd with own := s'.nd.own }) (n2 := s'.nd) rfl hlen.symm]; exact hasrc'
    exact places_assigned_source_zero_inv hinv_f (fun j hj => hnz' j (hlen.symm ▸ hj)) hasrc_f j hj o' hg' hass' hna'
  have htent : nd.Nd.has_tentative placesMem s.nd = ok true := by
    obtain ⟨j, hj', o', hg', hst'⟩ := exists_tentative_of_has_tentative_true (by rw [hlen]; exact hinv.own_len_le) htent'
    have hj : j < s.nd.own_len.val := hlen ▸ hj'
    obtain ⟨o, hg⟩ := hget_pair' j hj o' hg'
    exact Top.places_has_tentative_of_mem hinv.own_len_le hj hg ((hown j hj o o' hg hg').2.2 hst')
  rw [hcache] at hn; rw [hret]
  exact h hnz hasrc htent n hn ha0 hnf hinc

/-! ## 2. `forget6`, `fail_resolution6`, `apply6`, `dad_timer`, and `timers` -/

theorem places_noDueUnsendable6_forget6 {ms : Nat} {s s' : PLink} {place : Usize}
    (h : NoDueUnsendable6 ms s) (hp : place.val < 8)
    (hrun : discovery.Link.forget6 placesMem s place = ok s') :
    NoDueUnsendable6 ms s' := by
  obtain ⟨hfr, hcache⟩ := places_forget6_cache_frame hp hrun
  intro hnz hasrc htent n hn ha0 hnf hinc
  rw [hcache] at hn
  rcases List.mem_or_eq_of_mem_set hn with hm | rfl
  · rw [show s'.nd.retrans_ms = s.nd.retrans_ms by rw [hfr]]
    rw [assigned_source_eq_of_own (by rw [hfr]) (by rw [hfr])] at hasrc
    rw [has_tentative_eq_of_own (by rw [hfr]) (by rw [hfr])] at htent
    exact h (fun j hj o hg => hnz j (by rw [hfr]; exact hj) o (by rw [hfr]; exact hg)) hasrc htent n hm ha0 hnf hinc
  · exact absurd (by simp [LinkEffect.no_neighbour6_eq]) ha0

theorem places_noDueUnsendable6_fail_resolution6 {ms : Nat} {s s' : PLink} {now : U64} {address : U128}
    (hinv : PlacesLinkInv s) (h : NoDueUnsendable6 ms s)
    (hrun : discovery.Link.fail_resolution6 placesMem s now address = ok s') :
    NoDueUnsendable6 ms s' := by
  unfold discovery.Link.fail_resolution6 at hrun
  obtain ⟨at_, _, hrun⟩ := Library.bind_ok_inv hrun
  obtain ⟨cap, hcap, hrun⟩ := Library.bind_ok_inv hrun
  have hcap32 : cap = 32#usize := Library.ok_inj (hcap.symm.trans (Effect.Interface.places_up_capacity_eq s))
  subst hcap32
  obtain ⟨⟨b, s1⟩, hqu, hrun⟩ := Library.bind_ok_inv hrun; simp only [Std.uncurry_apply_pair] at hrun
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hrun; obtain rfl := Library.ok_inj hrun
    cases (LinkEffect.queue_up_effect placesMem s _ 32#usize false s1).mp hqu with | full => exact h
  | true =>
    simp only [↓reduceIte] at hrun
    obtain ⟨s2, hdrop, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨clen, hclen, hrun⟩ := Library.bind_ok_inv hrun
    rw [Effect.Interface.places_cache_len_eq] at hclen; obtain rfl := Library.ok_inj hclen
    obtain ⟨s3, hs3, hpass⟩ := Library.bind_ok_inv hrun
    have hkq := LinkEffect.queue_up_keeps_parts placesMem hqu
    have hinv1 := Effect.Interface.places_queue_up_inv hinv (by decide) hqu
    have hkdrop := LinkEffect.drop_owed_na_to_keeps_parts placesMem hdrop
    have hinv2 : PlacesLinkInv s2 := (Top.places_drop_owed_na_to_inv hinv1 hdrop).1
    have hs2 : NoDueUnsendable6 ms s2 :=
      noDueUnsendable6_of_fields h (hkdrop.nd_own.trans (hkq .ndOwn (by decide)))
        (hkdrop.nd_own_len.trans (hkq .ndOwnLen (by decide)))
        (hkdrop.nd_cache.trans (hkq .ndCache (by decide)))
        (hkdrop.nd_retrans_ms.trans (hkq .ndRetransMs (by decide)))
    have hs3_ok : NoDueUnsendable6 ms s3 ∧ PlacesLinkInv s3 := by
      by_cases hlt : at_ < 8#usize
      · rw [ite_eq_left hlt] at hs3
        obtain ⟨_, _, hs3⟩ := Library.bind_ok_inv hs3; obtain ⟨dl, _, hs3⟩ := Library.bind_ok_inv hs3
        obtain ⟨⟨_, _⟩, hmut, hs3⟩ := Library.bind_ok_inv hs3
        change Array.Insts.CoreConvertAsMutSlice.as_mut s2.nd.cache = ok (_, _) at hmut
        rw [LinkLayerState.array_as_mut_eq] at hmut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut
        simp only [Std.uncurry_apply_pair] at hs3
        obtain ⟨⟨row, put⟩, himut, hs3⟩ := Library.bind_ok_inv hs3; simp only [Std.uncurry_apply_pair] at hs3
        obtain ⟨_, _, hback⟩ := places_slice_index_mut_set s2.nd.cache himut { row with deadline := dl, failed := true }
        have hks := LinkEffect.schedule_keeps_parts placesMem hs3
        have hinv3 : PlacesLinkInv s3 := Top.placesLinkInv_copy (s' := s3) hinv2
          hks.device_mtu hks.unreachable_ms hks.addresses_len hks.broadcasts_capacity hks.broadcasts_len
          hks.neighbours_used hks.owed_start hks.owed_len hks.owed_up_start hks.owed_up_len
          hks.upward_notices hks.nd_own_len hks.nd_router_next hks.nd_dest_next
          hks.nd_retrans_ms hks.nd_routers hks.nd_router_told hks.nd_random hks.nd_nonces
        refine ⟨fun hnz hasrc htent n hn ha0 hnf hinc => ?_, hinv3⟩
        rw [hks.nd_cache, hback] at hn
        rcases List.mem_or_eq_of_mem_set hn with hm | rfl
        · rw [assigned_source_eq_of_own hks.nd_own hks.nd_own_len] at hasrc
          rw [has_tentative_eq_of_own hks.nd_own hks.nd_own_len] at htent
          rw [hks.nd_retrans_ms]
          exact hs2 (fun j hj o hg => hnz j (hks.nd_own_len.symm ▸ hj) o (hks.nd_own.symm ▸ hg)) hasrc htent n hm ha0 hnf hinc
        · cases hnf
      · rw [ite_eq_right hlt] at hs3; obtain rfl := Library.ok_inj hs3; exact ⟨hs2, hinv2⟩
    obtain rfl := Library.ok_inj (hpass.symm.trans (Top.places_pass_router_eq_self s3 address hs3_ok.2))
    exact hs3_ok.1

theorem places_noDueUnsendable6_apply6 {ms : Nat} {s s' : PLink} {now : U64} {address : U128}
    {after : Option nd.Entry} {actions : nd.Actions} {confirmed : discovery.Confirmed}
    (hinv : PlacesLinkInv s) (hextra : Top.ExtraSettleInv s) (h : NoDueUnsendable6 ms s)
    (hinc_hyp : ∀ en, after = some en → en.reach = .Incomplete →
      (actions.solicit = .Nothing ∧
        ∃ n ∈ s.nd.cache.val, n.address = address ∧ n.failed = false ∧ n.entry.reach = .Incomplete) ∨
      (actions.solicit ≠ .Nothing ∧ min ms (U64.max - 1) ≤ now.val ∧ ms ≤ U64.max ∧
        ∀ n ∈ s.nd.cache.val, n.address = address → n.failed = true))
    (hrun : discovery.Link.apply6 placesMem s now address after actions confirmed = ok s') :
    NoDueUnsendable6 ms s' := by
  have hrouters : ∀ {r1 : PLink}, LinkEffect.Apply6Routers placesMem s address actions.routers r1 →
      PlacesLinkInv r1 ∧ NoDueUnsendable6 ms r1 ∧ r1.nd.cache = s.nd.cache := by
    intro r1 hr
    cases hr with
    | keep => exact ⟨hinv, h, rfl⟩
    | remove _ hrem =>
      obtain ⟨hi1, hfr⟩ := places_remove_router_frame hinv hrem
      exact ⟨hi1, noDueUnsendable6_of_fields h (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]), by rw [hfr]⟩
  cases (LinkEffect.apply6_effect placesMem s now address after actions confirmed s').mp hrun with
  | unreachable hrt _ hfail =>
    obtain ⟨hi1, h1, _⟩ := hrouters hrt
    exact places_noDueUnsendable6_fail_resolution6 hi1 h1 hfail
  | @kept s1 pl len hsettle hrest =>
    obtain ⟨hi1, h1, hc1⟩ := hrouters hsettle.routers
    have hlen8 : len = 8#usize := Library.ok_inj (hsettle.size.symm.trans (Effect.Interface.places_cache_len_eq s1.nd))
    subst hlen8
    have hplace : ∀ {fresh : Bool} {slot : Usize} {sl : Slice nd.Neighbour6} {en : nd.Entry}
        {before : nd.Neighbour6} {s2 : PLink} {same : Bool} {since deadline : U64} {sent : U8} {spacedFrom : When},
        after = some en →
        (fresh = true → pl = 8#usize) → (fresh = false → slot = pl ∧ pl ≠ 8#usize) →
        LinkEffect.Apply6Place placesMem s1 now address en actions confirmed fresh slot sl before s2 same since deadline sent spacedFrom s' →
        NoDueUnsendable6 ms s' := by
      intro fresh slot sl en before s2 same since deadline sent spacedFrom haeq hfr_t hfr_f hpl
      have h2_fields : s2.nd.own = s1.nd.own ∧ s2.nd.own_len = s1.nd.own_len ∧
          s2.nd.cache = s1.nd.cache ∧ s2.nd.retrans_ms = s1.nd.retrans_ms := by
        cases hpl.evict with
        | keep _ => exact ⟨rfl, rfl, rfl, rfl⟩
        | note _ _ hgive hnote =>
          unfold discovery.Link.note_ns_evicted at hnote
          obtain ⟨_, _, hnote⟩ := Library.bind_ok_inv hnote; obtain rfl := Library.ok_inj hnote
          cases (LinkEffect.give_up_place_effect placesMem s1 _ true _).mp hgive with
          | idle _ => exact ⟨rfl, rfl, rfl, rfl⟩
          | resolving _ _ _ hqu =>
            have hkq := LinkEffect.queue_up_keeps_parts placesMem hqu
            exact ⟨hkq .ndOwn (by decide), hkq .ndOwnLen (by decide),
              hkq .ndCache (by decide), hkq .ndRetransMs (by decide)⟩
      have h2 : NoDueUnsendable6 ms s2 :=
        noDueUnsendable6_of_fields h1 h2_fields.1 h2_fields.2.1 h2_fields.2.2.1 h2_fields.2.2.2
      have hsr := hpl.slice
      change Array.Insts.CoreConvertAsRefSlice.as_ref s1.nd.cache = ok sl at hsr
      rw [LinkLayerState.array_as_ref_eq] at hsr; obtain rfl := Library.ok_inj hsr
      obtain ⟨hslt', hget_bef⟩ := places_slice_get_eq s1.nd.cache hpl.row
      have hslt : slot.val < 8 := by rw [s1.nd.cache.property] at hslt'; exact hslt'
      obtain ⟨_, _, _, hmut, hupd, hkfin, _⟩ := LinkEffect.finish_apply6_writes placesMem hpl.finish
      change Array.Insts.CoreConvertAsMutSlice.as_mut s2.nd.cache = ok (_, _) at hmut
      rw [LinkLayerState.array_as_mut_eq] at hmut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut
      obtain ⟨wr', hwr', hwr'v⟩ := LinkStationSend.ok_of_spec
        (Slice.update_spec s2.nd.cache.to_slice slot _ (by simp [Slice.length, Array.val_to_slice, s2.nd.cache.property]; exact hslt))
      obtain rfl := Library.ok_inj (hupd.symm.trans hwr')
      intro hnz hasrc htent n hn ha0 hnf hinc
      rw [hkfin.nd_cache] at hn; dsimp only at hn
      rw [LinkLayerState.arrayMutBack_val _ _ (by rw [hwr'v, Slice.set_val_eq, List.length_set]; simp [Array.val_to_slice, s2.nd.cache.property]),
        hwr'v, Slice.set_val_eq, Array.val_to_slice] at hn
      rw [assigned_source_eq_of_own hkfin.nd_own hkfin.nd_own_len] at hasrc
      rw [has_tentative_eq_of_own hkfin.nd_own hkfin.nd_own_len] at htent
      have hnz2 : ∀ j < s2.nd.own_len.val, ∀ o, s2.nd.own.val[j]? = some o → o.address ≠ 0#u128 :=
        fun j hj o hg => hnz j (hkfin.nd_own_len.symm ▸ hj) o (hkfin.nd_own.symm ▸ hg)
      rw [hkfin.nd_retrans_ms]
      rcases List.mem_or_eq_of_mem_set hn with hm | rfl
      · exact h2 hnz2 hasrc htent n hm ha0 hnf hinc
      · dsimp only at ha0 hinc
        rcases hinc_hyp en haeq hinc with ⟨hsol0, n0, hn0, hn0a, hn0f, hn0inc⟩ | ⟨hsolne, hnow_ms, hms_max, hallf⟩
        · have hfr_false : fresh = false := by
            cases fresh with
            | false => rfl
            | true =>
              have hpl8 := hfr_t rfl
              obtain ⟨_, _, hskip⟩ := Top.places_nd_place_spec hsettle.place
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn0
              have hj8 : j < 8 := by rw [s.nd.cache.property] at hj; exact hj
              exact absurd hn0a (hskip ha0 j (by rw [hpl8]; exact hj8) _ (by rw [hc1]; exact List.getElem?_eq_getElem hj))
          subst hfr_false
          obtain ⟨hslot_pl, _⟩ := hfr_f rfl
          subst hslot_pl
          obtain ⟨_, hfound, _⟩ := Top.places_nd_place_spec hsettle.place
          obtain ⟨_, hmap⟩ := hfound hslt
          rw [hget_bef] at hmap
          have hbef_a : before.address = address := Option.some.inj hmap
          have hbef_eq : before = n0 := by
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn0
            have hj8 : j < 8 := by rw [s.nd.cache.property] at hj; exact hj
            by_cases hjs : j = slot.val
            · subst hjs; exact Option.some.inj ((hc1 ▸ hget_bef).symm.trans (List.getElem?_eq_getElem hj))
            · exact False.elim (hextra.cache_nodup j slot.val hj8 hslt hjs _ before
                (List.getElem?_eq_getElem hj) (hc1 ▸ hget_bef) (hn0a.symm ▸ ha0) (hn0a.trans hbef_a.symm))
          subst hbef_eq
          have hsame_t : same = true := by
            have hsr := hpl.sameReach
            rw [hn0inc, hinc] at hsr; unfold discovery.same_reach at hsr
            exact (Library.ok_inj hsr).symm
          have hmv_f : LinkEffect.apply6Moved false before true = false := by
            simp [LinkEffect.apply6Moved, hn0f]
          have hsol_f : LinkEffect.apply6Solicits actions.solicit = false := by
            rw [hsol0]; rfl
          have hrest_f : LinkEffect.apply6Restamp (LinkEffect.apply6Moved false before same) confirmed en.reach actions.solicit = false := by
            rw [hsame_t, hmv_f]; unfold LinkEffect.apply6Restamp; rw [hsol_f]
            cases confirmed <;> simp [hinc, LinkEffect.apply6IsReachable]
          have hstamp_k : since = before.since ∧ deadline = before.deadline ∧ sent = before.sent := by
            cases hpl.stamp with
            | stamp hr _ => rw [hrest_f] at hr; cases hr
            | keep _ => exact ⟨rfl, rfl, rfl⟩
          have hsp_k : spacedFrom = before.ns_spaced_from := by
            have hsp := hpl.spacing; rw [ite_eq_right Bool.false_ne_true] at hsp
            exact (Library.ok_inj hsp).symm
          have hwn_k : LinkEffect.apply6WantNs actions.solicit
              (LinkEffect.apply6Moved false before same) before.want_ns = before.want_ns := by
            rw [hsame_t, hmv_f]; unfold LinkEffect.apply6WantNs; rw [hsol_f]
            simp only [Bool.false_eq_true, ↓reduceIte]
          have hb_ok := h2 hnz2 hasrc htent before (h2_fields.2.2.1.symm ▸ List.mem_of_getElem? hget_bef)
            (hbef_a.symm ▸ ha0) hn0f hn0inc
          dsimp only [LinkLayerState.unsendableBaseVal] at hb_ok ⊢
          rw [hstamp_k.1, hstamp_k.2.1, hstamp_k.2.2, hsp_k, hwn_k]
          exact hb_ok
        · have hmv_t : LinkEffect.apply6Moved fresh before same = true := by
            cases fresh with
            | true => rfl
            | false =>
              obtain ⟨hslot_pl, _⟩ := hfr_f rfl
              subst hslot_pl
              obtain ⟨_, hfound, _⟩ := Top.places_nd_place_spec hsettle.place
              obtain ⟨_, hmap⟩ := hfound hslt; rw [hget_bef] at hmap
              have hbf : before.failed = true :=
                hallf before (hc1 ▸ List.mem_of_getElem? hget_bef) (Option.some.inj hmap)
              simp [LinkEffect.apply6Moved, hbf]
          have hsol_t : LinkEffect.apply6Solicits actions.solicit = true := by
            cases hs : actions.solicit with
            | Nothing => exact absurd hs hsolne
            | Multicast | Unicast => rfl
          have hwn_eq : LinkEffect.apply6WantNs actions.solicit
              (LinkEffect.apply6Moved fresh before same) before.want_ns = actions.solicit := by
            unfold LinkEffect.apply6WantNs; rw [hsol_t]; rfl
          have hst_mv : since = now ∧ sent = 0#u8 := by
            cases hpl.stamp with
            | stamp _ _ => rw [hmv_t, ite_eq_left rfl]; exact ⟨rfl, rfl⟩
            | keep hr => unfold LinkEffect.apply6Restamp at hr; rw [hmv_t] at hr; cases hr
          refine ⟨fun hw => absurd (hwn_eq.symm.trans hw) hsolne, fun _ => Or.inl ?_⟩
          dsimp only [LinkLayerState.unsendableBaseVal, LinkLayerState.unsendableWaitVal]
          rw [hst_mv.2, ite_eq_right (by decide), hst_mv.1, h2_fields.2.2.2]
          have hret_pos : 0 < s1.nd.retrans_ms.val := hi1.retrans_pos
          have hu : 3 ≤ U64.max := by scalar_tac
          omega
    cases hrest with
    | absent _ | full _ _ _ => exact h1
    | evictRefused _ _ _ _ _ _ _ _ hgive =>
      cases (LinkEffect.give_up_place_effect placesMem s1 _ false s').mp hgive with
      | resolving _ _ _ hqu =>
        have hkq := LinkEffect.queue_up_keeps_parts placesMem hqu
        exact noDueUnsendable6_of_fields h1 (hkq .ndOwn (by decide)) (hkq .ndOwnLen (by decide))
          (hkq .ndCache (by decide)) (hkq .ndRetransMs (by decide))
    | forget hfound hforg => exact places_noDueUnsendable6_forget6 h1 hfound.1 hforg
    | fresh hpl8 _ _ _ hpl => exact hplace rfl (fun _ => hpl8) (fun hf => by cases hf) hpl
    | update hfound hpl => exact hplace rfl (fun ht => by cases ht) (fun _ => ⟨rfl, hfound⟩) hpl

theorem places_noDueUnsendable6_dad_timer {ms : Nat} {s s' : PLink} {now : U64} {at_ : Usize}
    (hinv : PlacesLinkInv s) (h : NoDueUnsendable6 ms s)
    (hlt : at_.val < s.nd.own_len.val)
    (hrun : discovery.Link.dad_timer placesMem s now at_ = ok s') :
    NoDueUnsendable6 ms s' := by
  have hinv' := (Top.places_dad_timer_inv hinv hrun).1
  obtain ⟨o0, hat8, hg0, ⟨rfl, _⟩ | ⟨_, mid, _, hmid, hown_mid, howe⟩⟩ := places_dad_timer_run hrun
  · exact h
  · have hkq := LinkEffect.queue_up_keeps_parts placesMem ((LinkEffect.owe_up_run placesMem).mp howe)
    have hown_val : s'.nd.own.val = s.nd.own.val.set at_.val { o0 with state := .Assigned, deadline := core.num.U64.MAX } := by
      rw [hkq.nd_own, hown_mid]
    refine noDueUnsendable6_of_own_step hinv h (hkq.nd_own_len.trans (by rw [hmid]))
      (hkq.nd_cache.trans (by rw [hmid])) (hkq.nd_retrans_ms.trans (by rw [hmid])) fun j hj o o' hg hg' => ?_
    rw [hown_val] at hg'
    by_cases hja : j = at_.val
    · subst hja; rw [List.getElem?_set_self (by rw [s.nd.own.property]; exact hat8)] at hg'
      obtain rfl := Option.some.inj hg'
      obtain rfl : o = o0 := Option.some.inj (hg.symm.trans hg0)
      exact ⟨rfl, fun ⟨_, hna⟩ => ⟨rfl, hna⟩, fun hc => by cases hc⟩
    · rw [List.getElem?_set_ne (Ne.symm hja)] at hg'
      obtain rfl : o' = o := Option.some.inj (hg'.symm.trans hg)
      exact ⟨rfl, id, id⟩

theorem places_noDueUnsendable6_timers {ms : Nat} {s s' : PLink} {now : U64}
    (hinv : PlacesLinkInv s) (hextra : Top.ExtraSettleInv s)
    (h : NoDueUnsendable6 ms s) (hnow : now.val ≤ ms)
    (hrun : discovery.Link.timers placesMem s now = ok s') :
    NoDueUnsendable6 ms s' := by
  obtain ⟨own, cache, routers, due, hl0, hl1, hl2, _, rfl⟩ := LinkEffect.timers_steps placesMem hrun
  obtain ⟨hi0, hx0, h0⟩ :=
    places_timers_loop0_keeps (P := fun _ st => PlacesLinkInv st ∧ Top.ExtraSettleInv st ∧ NoDueUnsendable6 ms st)
      ⟨hinv, hextra, h⟩
      (fun st at_ _ hlt _ ⟨hi, hx, hu⟩ => ⟨fun _ => ⟨hi, hx, hu⟩, fun s1 _ _ hs1 =>
        let hi1 := Top.places_dad_timer_inv hi hs1
        ⟨hi1.2.2, hi1.1, (Top.places_dad_timer_extra_inv hx hs1).1, places_noDueUnsendable6_dad_timer hi hu hlt hs1⟩⟩) hl0
  obtain ⟨hi1, _, h1⟩ :=
    places_timers_loop1_keeps (P := fun _ st => PlacesLinkInv st ∧ Top.ExtraSettleInv st ∧ NoDueUnsendable6 ms st)
      ⟨hi0, hx0, h0⟩
      (fun st place row hlt8 hget ⟨hi, hx, hu⟩ =>
        ⟨fun _ => ⟨hi, hx, hu⟩, fun s2 s1 hne0 hstep huns => by
          have h2 : PlacesLinkInv s2 ∧ Top.ExtraSettleInv s2 ∧ NoDueUnsendable6 ms s2 := by
            rcases hstep with ⟨hwn, hdl_le, hs2⟩ | ⟨_, rfl⟩
            · have hmed : st.medium ≠ .Ip := fun hm => hne0 (hx.ip_cache_empty hm place.val hlt8 row hget)
              have h2i := (Top.places_neighbour_timer_inv hi hs2).1
              have hwant : ∀ at_ n, nd.Nd.place placesMem st.nd row.address = ok at_ →
                  st.nd.cache.val[at_.val]? = some n → n.want_ns = .Nothing ∧ n.entry.reach = row.entry.reach := fun at_ n hpl hgn => by
                obtain rfl := Top.places_nd_place_eq_of_nodup hx hlt8 hget hne0 hpl
                rw [hget] at hgn; obtain rfl := Option.some.inj hgn; exact ⟨hwn, rfl⟩
              obtain ⟨h2x, _, hown_eq, hownl_eq, _⟩ := Top.places_neighbour_timer_extra_inv hx hmed hwant hs2
              refine ⟨h2i, h2x, fun hnz2 hasrc2 htent2 => ?_⟩
              have hnz0 : ∀ j < st.nd.own_len.val, ∀ o, st.nd.own.val[j]? = some o → o.address ≠ 0#u128 :=
                fun j hj o hg => hnz2 j (hownl_eq.symm ▸ hj) o (hown_eq.symm ▸ hg)
              have hasrc0 : nd.Nd.assigned_source placesMem st.nd = ok 0#u128 := by
                rw [← assigned_source_eq_of_own hown_eq hownl_eq]; exact hasrc2
              have htent0 : nd.Nd.has_tentative placesMem st.nd = ok true := by
                rw [← has_tentative_eq_of_own hown_eq hownl_eq]; exact htent2
              cases places_neighbour_timer_run hx hlt8 hget hne0 hs2 with
              | noop _ => exact hu hnz2 hasrc2 htent2
              | forget _ hfg => exact places_noDueUnsendable6_forget6 hu hlt8 hfg hnz2 hasrc2 htent2
              | reachable _ _ _ happ | delay _ _ _ happ =>
                exact places_noDueUnsendable6_apply6 hi hx hu (fun _ hae hinc => by obtain rfl := Option.some.inj hae; cases hinc) happ hnz2 hasrc2 htent2
              | probeResend _ hrc _ _ happ =>
                exact places_noDueUnsendable6_apply6 hi hx hu (fun _ hae hinc => by obtain rfl := Option.some.inj hae; rw [hrc] at hinc; cases hinc) happ hnz2 hasrc2 htent2
              | probeDrop _ _ _ _ happ =>
                exact places_noDueUnsendable6_apply6 hi hx hu (fun _ hae _ => by cases hae) happ hnz2 hasrc2 htent2
              | incompleteResend hff hrc _ _ _ | incompleteFail hff hrc _ _ _ =>
                have hlt_dl := (hu hnz0 hasrc0 htent0 row (List.mem_of_getElem? hget) hne0 hff hrc).1 hwn; omega
            · exact ⟨hi, hx, hu⟩
          have h3i := (Top.places_unsendable6_inv h2.1 huns).1
          have h3x := (Top.places_unsendable6_extra_inv h2.2.1 huns).1
          refine ⟨h3i, h3x, ?_⟩
          obtain ⟨row2, _, hrun_u⟩ := Top.places_unsendable6_run huns
          cases hrun_u with
          | stays _ | full _ _ => exact h2.2.2
          | @ends sG _ _ hns hforg =>
            have hG : NoDueUnsendable6 ms sG := by
              cases (LinkEffect.no_source_place_effect placesMem s2 row2 true sG).mp hns with
              | idle _ => exact h2.2.2
              | resolving _ _ _ hqu =>
                have hkq := LinkEffect.queue_up_keeps_parts placesMem hqu
                exact noDueUnsendable6_of_fields h2.2.2 hkq.nd_own hkq.nd_own_len hkq.nd_cache hkq.nd_retrans_ms
            exact places_noDueUnsendable6_forget6 hG hlt8 hforg⟩) hl1
  rw [places_timers_loop2_eq_self hi1 hl2]; exact noDueUnsendable6_of_fields h1 rfl rfl rfl rfl

/-! ## 3. `prepare`, `emit`, `want`, and `found_duplicate` -/

theorem places_noDueUnsendable6_prepare {ms : Nat} {s s' : PLink} {now : U64} {o}
    (hinv : PlacesLinkInv s) (hextra : Top.ExtraSettleInv s)
    (h : NoDueUnsendable6 ms s) (hnow_le : s.now.val ≤ ms) (hms : now.val = ms)
    (hprep : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare placesMem s now = ok (o, s')) :
    NoDueUnsendable6 ms s' :=
  places_prepare_pres hinv hextra h
    (fun h0 _ _ _ _ _ _ _ e8 => noDueUnsendable6_of_fields h0 (congrArg nd.Nd.own e8)
      (congrArg nd.Nd.own_len e8) (congrArg nd.Nd.cache e8) (congrArg nd.Nd.retrans_ms e8))
    (fun hi hx h0 ht htim => places_noDueUnsendable6_timers hi hx h0
      (by rw [ht, LinkEffect.advancedNow_val]; omega) htim)
    (fun hi h0 hfail =>
      let ⟨hnd, _⟩ := places_fail_due_arp_frame hi hfail
      noDueUnsendable6_of_fields h0 (congrArg nd.Nd.own hnd) (congrArg nd.Nd.own_len hnd)
        (congrArg nd.Nd.cache hnd) (congrArg nd.Nd.retrans_ms hnd))
    hprep

theorem places_noDueUnsendable6_emit {ms : Nat} {s s' : PLink} {now : U64} {out out' : Slice U8}
    (hinv : PlacesLinkInv s) (h : NoDueUnsendable6 ms s)
    (hemit : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit placesMem s now out = ok (s', out')) :
    NoDueUnsendable6 ms s' :=
  have hi1 := Effect.Interface.places_advance_inv hinv (LinkEffect.advance_eq placesMem s now)
  places_emit_pres h
    (fun h0 _ _ _ _ _ _ _ _ e8 e9 e10 e11 => noDueUnsendable6_of_fields h0 e8 e9 e10 e11)
    (fun {dad _ _} _ hed => by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, e9, e10, e11, hd_lt, tested, _, _, hg_t, hback⟩ := places_emit_dad_frame hed
      refine noDueUnsendable6_of_own_step hi1 h e9 e10 e11 fun j _ o o' hg hg' => ?_
      rw [hback] at hg'
      by_cases hja : j = dad.val
      · subst hja; rw [List.getElem?_set_self (by rw [(LinkEffect.advancedLink s now).nd.own.property]; exact hd_lt)] at hg'; obtain rfl := Option.some.inj hg'
        obtain rfl : o = tested := Option.some.inj (hg.symm.trans hg_t); exact ⟨rfl, id, id⟩
      · rw [List.getElem?_set_ne (Ne.symm hja)] at hg'
        obtain rfl : o' = o := Option.some.inj (hg'.symm.trans hg); exact ⟨rfl, id, id⟩)
    (fun hns hns_lt hens => by
      obtain ⟨⟨src, hsrc, hsrc_ne0⟩, _⟩ := Effect.Interface.places_ready_ns_row hns hns_lt
      obtain ⟨_, _, _, _, _, _, _, _, _, _, e9, e10, _, _⟩ := places_emit_ns_frame hens
      intro _ hasrc'; rw [assigned_source_eq_of_own e9 e10] at hasrc'
      exact absurd (Library.ok_inj (hsrc.symm.trans hasrc')) hsrc_ne0)
    (fun h2 _ hwr => by
      obtain ⟨at', count, _, _, hsame, hoth⟩ := LinkEffect.write_request_effect placesMem hwr
      by_cases heq : at' = count
      · rw [hsame heq]; exact h2
      · have hw := hoth heq
        exact noDueUnsendable6_of_fields h2 (congrArg nd.Nd.own hw.keeps.nd) (congrArg nd.Nd.own_len hw.keeps.nd)
          (congrArg nd.Nd.cache hw.keeps.nd) (congrArg nd.Nd.retrans_ms hw.keeps.nd))
    hemit

theorem places_noDueUnsendable6_want {ms : Nat} {s s' : PLink} {now : U64}
    {req : fictionet_interface_packets.Frame U32}
    (hinv : PlacesLinkInv s) (hextra : Top.ExtraSettleInv s)
    (h : NoDueUnsendable6 ms s) (hnow_le : s.now.val ≤ ms) (hms : now.val = ms)
    (hwant : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want placesMem s now req = ok s') :
    NoDueUnsendable6 ms s' :=
  places_want_pres hinv hextra h
    (fun h0 _ _ _ e4 => noDueUnsendable6_of_fields h0 (congrArg nd.Nd.own e4) (congrArg nd.Nd.own_len e4)
      (congrArg nd.Nd.cache e4) (congrArg nd.Nd.retrans_ms e4))
    (fun _ h0 hfail =>
      let hff := LinkEffect.fail_due_arp_frame placesMem hfail
      noDueUnsendable6_of_fields h0 (by rw [hff]) (by rw [hff]) (by rw [hff]) (by rw [hff]))
    (fun hi hx h0 ht htim => places_noDueUnsendable6_timers hi hx h0
      (by rw [ht, LinkEffect.advancedNow_val]; have := hextra.now_lt_max; omega) htim)
    (fun {a _ _ len _ _} hi hx h0 hnow ht hwanted happ => by
      subst ht
      refine places_noDueUnsendable6_apply6 hi hx h0
        (fun _ _ _ => Or.inr ⟨fun hc => by simp [LinkEffect.lookupActions] at hc,
          by rw [hnow, LinkEffect.advancedNow_val]; have := hextra.now_lt_max; omega,
          by have hnm : now.val ≤ U64.max := by scalar_tac
             omega,
          fun n hn hna => ?_⟩) happ
      obtain ⟨at_, hpl, hnotlt⟩ := hwanted.absent
      have hlen8 : len = 8#usize := Library.ok_inj (hwanted.size.symm.trans (Effect.Interface.places_cache_len_eq a.nd))
      subst hlen8
      obtain ⟨hpl_le, _, hpl_ne⟩ := Top.places_nd_place_spec hpl
      have hat8 : at_.val = 8 := by have : ¬ at_.val < 8 := fun hlt => hnotlt (by scalar_tac); omega
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
      have hj8 : j < at_.val := by rw [a.nd.cache.property] at hj; change j < 8 at hj; omega
      exact absurd hna (hpl_ne hwanted.specified j hj8 _ (List.getElem?_eq_getElem hj)))
    hwant

theorem places_noDueUnsendable6_found_duplicate {ms : Nat} {s s' : PLink} {at_ : Usize}
    (hinv : PlacesLinkInv s) (h : NoDueUnsendable6 ms s)
    (hlt : at_.val < s.nd.own_len.val)
    (hnot_ass : ∀ o, s.nd.own.val[at_.val]? = some o → o.state ≠ .Assigned)
    (hrun : discovery.Link.found_duplicate placesMem s at_ = ok s') :
    NoDueUnsendable6 ms s' := by
  unfold discovery.Link.found_duplicate at hrun
  obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun; obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
  obtain ⟨⟨_, back1⟩, ham1, hrun⟩ := Library.bind_ok_inv hrun; simp only [Std.uncurry_apply_pair] at hrun
  change Array.Insts.CoreConvertAsMutSlice.as_mut s.nd.own = ok (_, back1) at ham1
  rw [LinkLayerState.array_as_mut_eq] at ham1; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ham1
  obtain ⟨⟨o0, put1⟩, him1, hrun⟩ := Library.bind_ok_inv hrun; simp only [Std.uncurry_apply_pair] at hrun
  obtain ⟨_, hg0, hback1⟩ := places_slice_index_mut_set s.nd.own him1 { o0 with state := .Duplicate }
  let t_own := LinkLayerState.arrayMutBack s.nd.own (put1 { o0 with state := .Duplicate })
  obtain ⟨⟨_, back2⟩, ham2, hrun⟩ := Library.bind_ok_inv hrun; simp only [Std.uncurry_apply_pair] at hrun
  change Array.Insts.CoreConvertAsMutSlice.as_mut t_own = ok (_, back2) at ham2
  rw [LinkLayerState.array_as_mut_eq] at ham2; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ham2
  obtain ⟨⟨o1, put2⟩, him2, hrun⟩ := Library.bind_ok_inv hrun; simp only [Std.uncurry_apply_pair] at hrun
  obtain ⟨_, hg1, hback2⟩ := places_slice_index_mut_set t_own him2 { o1 with deadline := core.num.U64.MAX }
  simp only [lift, Std.bind_ok] at hrun
  have hat8 : at_.val < 8 := by have := hinv.own_len_le; omega
  have ho1_eq : o1 = { o0 with state := .Duplicate } := by
    rw [hback1, List.getElem?_set_self (by rw [s.nd.own.property]; exact hat8)] at hg1
    exact (Option.some.inj hg1).symm
  obtain ⟨⟨_, s1⟩, howe, hrun⟩ := Library.bind_ok_inv hrun; simp only [Std.uncurry_apply_pair] at hrun
  obtain ⟨due', _, hrun⟩ := Library.bind_ok_inv hrun; obtain rfl := Library.ok_inj hrun
  have hkq := LinkEffect.queue_up_keeps_parts placesMem ((LinkEffect.owe_up_run placesMem).mp howe)
  have hown_val : s1.nd.own.val = s.nd.own.val.set at_.val { o0 with state := .Duplicate, deadline := core.num.U64.MAX } := by
    rw [hkq .ndOwn (by decide), hback2, hback1, ho1_eq, List.set_set]
  refine noDueUnsendable6_of_own_step hinv h (hkq .ndOwnLen (by decide))
    (hkq .ndCache (by decide)) (hkq .ndRetransMs (by decide)) fun j hj o o' hg hg' => ?_
  dsimp only at hg'; rw [hown_val] at hg'
  by_cases hja : j = at_.val
  · subst hja
    rw [List.getElem?_set_self (by rw [s.nd.own.property]; exact hat8)] at hg'
    obtain rfl := Option.some.inj hg'
    have hoeq : o = o0 := Option.some.inj (hg.symm.trans hg0)
    subst hoeq
    exact ⟨rfl, fun ⟨hass, _⟩ => absurd hass (hnot_ass o hg0), fun hc => by cases hc⟩
  · rw [List.getElem?_set_ne (Ne.symm hja)] at hg'
    have hoeq : o' = o := Option.some.inj (hg'.symm.trans hg)
    subst hoeq; exact ⟨rfl, id, id⟩

end RouterProofs.Contained.Link
