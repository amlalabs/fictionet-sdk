import RouterProofs.Top.GlueSettleNdStep

/-! # `discovery::Link::timers` preservation and quiescence on `RouterLink`

Proves `places_timers_extra_inv`: `discovery::Link::timers` preserves
`ExtraSettleInv` (including `due_le_dad` and `due_le_ns` via `next_due`),
never decreases `owed_up_len`, and establishes `NdTimersQuiet now.val s'`
whenever `now.val < U64.max - 1` and `s'.owed_up_len = 0`. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link
open RouterProofs.Effect.Interface (PlacesLinkInv)

open RouterProofs.Effect.Places (PLink)

set_option autoImplicit false

namespace RouterProofs.Top

private theorem places_timers_loop0_extra (now : U64) :
    ∀ (k : Nat) (s : PLink) (at_ : Usize) (res),
      s.nd.own_len.val - at_.val = k → at_.val ≤ s.nd.own_len.val →
      PlacesLinkInv s → ExtraSettleInv s →
      discovery.Link.timers_loop0 Effect.Places.placesMem s now at_ = ok res →
      let out := LinkEffect.linkOfRow49 res
      PlacesLinkInv out ∧ ExtraSettleInv out ∧ s.owed_up_len.val ≤ out.owed_up_len.val ∧
      out.nd.own_len = s.nd.own_len ∧ out.nd.cache = s.nd.cache ∧
      out.nd.retrans_ms = s.nd.retrans_ms ∧ out.nd.reachable_ms = s.nd.reachable_ms ∧
      out.nd.dad_transmits = s.nd.dad_transmits ∧ out.medium = s.medium ∧
      (∀ j, j < at_.val → out.nd.own.val[j]? = s.nd.own.val[j]?) ∧
      (∀ j, at_.val ≤ j → j < out.nd.own_len.val → ∀ o, out.nd.own.val[j]? = some o →
        o.state = .Tentative →
        now.val < o.deadline.val ∨ o.dad.sent.val ≠ out.nd.dad_transmits.val ∨
          now.val < o.last.val + out.nd.retrans_ms.val) := by
  intro k
  induction k with
  | zero =>
    intro s at_ res hk hle hinv hextra hrun
    have hnot : ¬ at_ < s.nd.own_len := by scalar_tac
    rw [discovery.Link.timers_loop0.eq_1, ite_eq_right hnot] at hrun
    obtain rfl := Library.ok_inj hrun
    exact ⟨placesLinkInv_copy hinv, extraSettleInv_copy hextra (h14 := hextra.now_lt_max), Nat.le_refl _,
      rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl,
      fun j hj1 hj2 => by dsimp only [LinkEffect.linkOfRow49] at hj2; omega⟩
  | succ k ih =>
    intro s at_ res hk hle hinv hextra hrun
    have hlt : at_ < s.nd.own_len := by scalar_tac
    rw [discovery.Link.timers_loop0.eq_1, ite_eq_left hlt] at hrun
    obtain ⟨sl, hsl, hrun⟩ := Library.bind_ok_inv hrun
    change Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.own = ok sl at hsl
    rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
    obtain ⟨own, hown, hrun⟩ := Library.bind_ok_inv hrun
    have hlen8 : at_.val < s.nd.own.to_slice.length := by
      have := hinv.own_len_le
      simp [Slice.length, Array.val_to_slice, s.nd.own.property]; omega
    obtain ⟨own', hown', hown'v⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec s.nd.own.to_slice at_ hlen8)
    obtain rfl := Library.ok_inj (hown.symm.trans hown')
    have hown_get : s.nd.own.val[at_.val]? = some own := by
      have hl : at_.val < s.nd.own.val.length := by rw [s.nd.own.property]; have := hinv.own_len_le; scalar_tac
      rw [List.getElem?_eq_getElem hl]; simpa [Array.val_to_slice] using congrArg some hown'v.symm
    obtain ⟨b, hb, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨s1, hs1, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨at1, hat1, hrun⟩ := Library.bind_ok_inv hrun
    have hat1v := Library.add_val hat1; have hone : (1#usize).val = 1 := rfl
    have h1 : PlacesLinkInv s1 ∧ ExtraSettleInv s1 ∧ s.owed_up_len.val ≤ s1.owed_up_len.val ∧
        s1.nd.own_len = s.nd.own_len ∧ s1.nd.cache = s.nd.cache ∧
        s1.nd.retrans_ms = s.nd.retrans_ms ∧ s1.nd.reachable_ms = s.nd.reachable_ms ∧
        s1.nd.dad_transmits = s.nd.dad_transmits ∧ s1.medium = s.medium ∧
        (∀ j, j ≠ at_.val → s1.nd.own.val[j]? = s.nd.own.val[j]?) ∧
        (∀ o, s1.nd.own.val[at_.val]? = some o → o.state = .Tentative →
          now.val < o.deadline.val ∨ o.dad.sent.val ≠ s.nd.dad_transmits.val ∨
            now.val < o.last.val + s.nd.retrans_ms.val) := by
      by_cases hcond : (b && decide (own.deadline ≤ now)) = true
      · rw [ite_eq_left hcond] at hs1
        obtain ⟨hinv1, _, _⟩ := places_dad_timer_inv hinv hs1
        obtain ⟨hex1, hge1, hol1, hc1, hret1, hrch1, hdt1, hmed1, hoth1, hcur1⟩ :=
          places_dad_timer_extra_inv hextra hs1
        exact ⟨hinv1, hex1, hge1, hol1, hc1, hret1, hrch1, hdt1, hmed1, hoth1,
          fun o hget hst => Or.inr (hcur1 o hget hst)⟩
      · rw [ite_eq_right hcond] at hs1
        obtain rfl := Library.ok_inj hs1
        refine ⟨hinv, hextra, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun o hget hst => ?_⟩
        rw [hown_get] at hget; obtain rfl := Option.some.inj hget
        rw [hst] at hb; obtain rfl := Library.ok_inj hb
        simp only [Bool.true_and, decide_eq_true_eq] at hcond
        have hgt : now.val < own.deadline.val := by scalar_tac
        exact Or.inl hgt
    obtain ⟨hinv2, hex2, hge2, hol2, hc2, hret2, hrch2, hdt2, hmed2, hprev2, hrest2⟩ :=
      ih s1 at1 res (by rw [h1.2.2.2.1]; omega) (by rw [h1.2.2.2.1]; omega) h1.1 h1.2.1 hrun
    refine ⟨hinv2, hex2, Nat.le_trans h1.2.2.1 hge2, hol2.trans h1.2.2.2.1, hc2.trans h1.2.2.2.2.1,
      hret2.trans h1.2.2.2.2.2.1, hrch2.trans h1.2.2.2.2.2.2.1, hdt2.trans h1.2.2.2.2.2.2.2.1,
      hmed2.trans h1.2.2.2.2.2.2.2.2.1,
      fun j hj => (hprev2 j (by omega)).trans (h1.2.2.2.2.2.2.2.2.2.1 j (by omega)), fun j hj1 hj2 o hget hst => ?_⟩
    by_cases hja : j = at_.val
    · subst hja
      rw [hprev2 at_.val (by omega)] at hget
      rw [hdt2, h1.2.2.2.2.2.2.2.1, hret2, h1.2.2.2.2.2.1]
      exact h1.2.2.2.2.2.2.2.2.2.2 o hget hst
    · exact hrest2 j (by omega) hj2 o hget hst

private theorem places_neighbour_timer_slot_post {s s' : PLink} {now : U64} {place : Usize}
    {row : nd.Neighbour6}
    (hextra : ExtraSettleInv s) (hlt : now.val < U64.max - 1) (hp : place.val < 8)
    (hget : s.nd.cache.val[place.val]? = some row) (hne : row.address ≠ 0#u128)
    (hw : row.want_ns = .Nothing) (hdue : row.deadline ≤ now)
    (h : discovery.Link.neighbour_timer Effect.Places.placesMem s now row = ok s')
    (hup0 : s'.owed_up_len.val = 0) :
    (∀ j, j ≠ place.val → s'.nd.cache.val[j]? = s.nd.cache.val[j]?) ∧
    (∀ n, s'.nd.cache.val[place.val]? = some n → n.address ≠ 0#u128 → now.val < n.deadline.val) := by
  have happly_at_place : ∀ {after : Option nd.Entry} {actions : nd.Actions},
      row.failed = false →
      actions.queued ≠ .Unreachable →
      (∀ en, after = some en →
        (en.reach = .Stale ∨ en.reach = .Probe ∨ en.reach = .Incomplete) ∧
        (en.reach ≠ row.entry.reach ∨ actions.solicit ≠ .Nothing)) →
      discovery.Link.apply6 Effect.Places.placesMem s now row.address after actions .No = ok s' →
      (∀ j, j ≠ place.val → s'.nd.cache.val[j]? = s.nd.cache.val[j]?) ∧
      (∀ n, s'.nd.cache.val[place.val]? = some n → n.address ≠ 0#u128 → now.val < n.deadline.val) := by
    intro after actions hff hnq hact happ
    cases (LinkEffect.apply6_effect Effect.Places.placesMem s now row.address after actions .No s').mp happ with
    | unreachable _ hunr _ => exact absurd hunr hnq
    | @kept s1 pl len hsettle hrest =>
      have hlen8 : len = 8#usize := by
        have hs := hsettle.size; rw [Effect.Interface.places_cache_len_eq] at hs
        exact (Library.ok_inj hs).symm
      subst hlen8
      have hc1 : s1.nd.cache = s.nd.cache := by
        cases hsettle.routers with
        | keep _ => rfl
        | remove _ hrem => exact (places_remove_router_extra_inv hextra hrem).2.1
      have hpl_eq : pl = place := by
        have hpl0 : nd.Nd.place Effect.Places.placesMem s.nd row.address = ok pl := by
          unfold nd.Nd.place; rw [← hc1]; exact hsettle.place
        exact places_nd_place_eq_of_nodup hextra hp hget hne hpl0
      subst pl
      cases hrest with
      | absent hnot =>
        obtain ⟨rows, r, hasRef, hidx, hrfail⟩ := hnot (show place < 8#usize by scalar_tac)
        change Array.Insts.CoreConvertAsRefSlice.as_ref s'.nd.cache = ok rows at hasRef
        rw [LinkLayerState.array_as_ref_eq] at hasRef; obtain rfl := Library.ok_inj hasRef
        have hlen : place.val < s'.nd.cache.to_slice.length := by
          simp [Slice.length, Array.val_to_slice, s'.nd.cache.property]; scalar_tac
        obtain ⟨r', hr', hr'v⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec s'.nd.cache.to_slice place hlen)
        obtain rfl := Library.ok_inj (hidx.symm.trans hr')
        have hg1 : s'.nd.cache.val[place.val]? = some r := by
          rw [List.getElem?_eq_getElem (by rw [s'.nd.cache.property]; scalar_tac)]
          simpa [Array.val_to_slice] using congrArg some hr'v.symm
        rw [hc1, hget] at hg1
        obtain rfl := Option.some.inj hg1
        rw [hff] at hrfail; cases hrfail
      | full hmiss _ _ =>
        have : place.val = (8#usize).val := congrArg UScalar.val hmiss
        scalar_tac
      | evictRefused hmiss _ _ _ _ _ _ _ _ =>
        have : place.val = (8#usize).val := congrArg UScalar.val hmiss
        scalar_tac
      | fresh hmiss _ _ _ _ =>
        have : place.val = (8#usize).val := congrArg UScalar.val hmiss
        scalar_tac
      | forget _ hforg =>
        obtain ⟨_, _, _, _, _, _, _, _, hcf⟩ := places_forget6_extra_inv
          (by cases hsettle.routers with | keep _ => exact hextra | remove _ hrem => exact (places_remove_router_extra_inv hextra hrem).1) hforg
        have hno0 : nd.NO_NEIGHBOUR6.address = 0#u128 := by simp [LinkEffect.no_neighbour6_eq]
        refine ⟨fun j hne' => by rw [hcf, List.getElem?_set_ne (Ne.symm hne'), hc1], fun n hng hn0 => ?_⟩
        rw [hcf, List.getElem?_set_self (by rw [s1.nd.cache.property]; scalar_tac)] at hng
        obtain rfl := Option.some.inj hng; exact absurd hno0 hn0
      | @update en sl before s2 same since deadline sent spacedFrom _ _ hpl =>
        have hs2eq : s2 = s1 := hpl.evict.eq_of_held
        subst s2
        have hsl_eq : sl = s1.nd.cache.to_slice := by
          have hs := hpl.slice
          change Array.Insts.CoreConvertAsRefSlice.as_ref s1.nd.cache = ok sl at hs
          rw [LinkLayerState.array_as_ref_eq] at hs; exact (Library.ok_inj hs).symm
        have hbef_eq : before = row := by
          have hlen : place.val < s1.nd.cache.to_slice.length := by
            simp [Slice.length, Array.val_to_slice, s1.nd.cache.property]; scalar_tac
          obtain ⟨b', hb', hb'v⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec s1.nd.cache.to_slice place hlen)
          have hr := hpl.row; rw [hsl_eq] at hr
          obtain rfl := Library.ok_inj (hr.symm.trans hb')
          have hl : place.val < s1.nd.cache.val.length := by rw [s1.nd.cache.property]; scalar_tac
          have hg1 : s1.nd.cache.val[place.val]? = some before := by
            rw [List.getElem?_eq_getElem hl]; simpa [Array.val_to_slice] using congrArg some hb'v.symm
          rw [hc1, hget] at hg1; exact Option.some.inj hg1.symm
        subst before
        obtain ⟨hreach_in, hchange⟩ := hact en rfl
        have hrestamp : LinkEffect.apply6Restamp (LinkEffect.apply6Moved false row same) .No en.reach actions.solicit = true := by
          unfold LinkEffect.apply6Restamp
          rcases hchange with hrne | hsolne
          · have hsf : same = false := Bool.eq_false_iff.mpr fun ht =>
              hrne ((places_same_reach_true_iff hpl.sameReach).mp ht).symm
            unfold LinkEffect.apply6Moved
            simp [hsf]
          · have hst : LinkEffect.apply6Solicits actions.solicit = true := by
              cases hs : actions.solicit with
              | Nothing => exact absurd hs hsolne
              | Multicast | Unicast => rfl
            cases LinkEffect.apply6Moved false row same with
            | true => simp
            | false => simp [hst]
        have hdl_max : deadline = core.num.U64.MAX := by
          cases hpl.stamp with
          | keep hk => rw [hrestamp] at hk; cases hk
          | stamp _ htimer =>
            cases htimer with
            | incomplete _ | stale _ | probe _ => rfl
            | reachable hrc _ => rcases hreach_in with hc | hc | hc <;> rw [hrc] at hc <;> cases hc
            | delay hrc _ => rcases hreach_in with hc | hc | hc <;> rw [hrc] at hc <;> cases hc
        let newRow : nd.Neighbour6 :=
          { address := row.address, entry := en, since, deadline, sent, failed := false,
            want_ns := LinkEffect.apply6WantNs actions.solicit
              (LinkEffect.apply6Moved false row same) row.want_ns,
            ns_spaced_from := spacedFrom,
            confirmed := LinkEffect.apply6Confirmed now en.reach false row
              (LinkEffect.apply6Restamp (LinkEffect.apply6Moved false row same)
                .No en.reach actions.solicit) }
        obtain ⟨rows, back, wr, hmut, hupd, hkfin, _⟩ :=
          LinkEffect.finish_apply6_writes Effect.Places.placesMem hpl.finish
        change Array.Insts.CoreConvertAsMutSlice.as_mut s1.nd.cache = ok (rows, back) at hmut
        rw [LinkLayerState.array_as_mut_eq] at hmut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut
        have hlen : place.val < s1.nd.cache.to_slice.length := by
          simp [Slice.length, Array.val_to_slice, s1.nd.cache.property]; scalar_tac
        obtain ⟨wr', hwr', hwr'v⟩ :=
          LinkStationSend.ok_of_spec (Slice.update_spec s1.nd.cache.to_slice place newRow hlen)
        obtain rfl := Library.ok_inj (hupd.symm.trans hwr')
        have hwrval : wr.val = s1.nd.cache.val.set place.val newRow := by
          rw [hwr'v, Slice.set_val_eq, Array.val_to_slice]
        have hcfin : s'.nd.cache.val = s.nd.cache.val.set place.val newRow := by
          rw [hkfin.nd_cache]; dsimp only
          rw [LinkLayerState.arrayMutBack_val _ _ (by rw [hwrval, List.length_set]; exact s1.nd.cache.property),
            hwrval, hc1]
        refine ⟨fun j hne' => by rw [hcfin, List.getElem?_set_ne (Ne.symm hne')], fun n hng _ => ?_⟩
        rw [hcfin, List.getElem?_set_self (by rw [s.nd.cache.property]; scalar_tac)] at hng
        obtain rfl := Option.some.inj hng
        dsimp only [newRow]; rw [hdl_max, LinkLayerState.u64_max_val]; omega
  unfold discovery.Link.neighbour_timer at h
  by_cases hf : row.failed = true
  · rw [ite_eq_left hf] at h
    obtain ⟨at_, hpl, h⟩ := Library.bind_ok_inv h
    obtain ⟨len, hlen, h⟩ := Library.bind_ok_inv h
    rw [Effect.Interface.places_cache_len_eq] at hlen; obtain rfl := Library.ok_inj hlen
    have hat_eq : at_ = place := places_nd_place_eq_of_nodup hextra hp hget hne hpl
    subst at_
    rw [ite_eq_left (show place < 8#usize by scalar_tac)] at h
    obtain ⟨_, _, _, _, _, _, _, _, hcf⟩ := places_forget6_extra_inv hextra h
    have hno0 : nd.NO_NEIGHBOUR6.address = 0#u128 := by simp [LinkEffect.no_neighbour6_eq]
    refine ⟨fun j hne' => by rw [hcf, List.getElem?_set_ne (Ne.symm hne')], fun n hng hn0 => ?_⟩
    rw [hcf, List.getElem?_set_self (by rw [s.nd.cache.property]; scalar_tac)] at hng
    obtain rfl := Option.some.inj hng; exact absurd hno0 hn0
  · rw [ite_eq_right hf] at h
    have hff : row.failed = false := Bool.eq_false_iff.mpr hf
    have hcd := (hextra.cache_deadline_inv place.val hp row hget hne).2.2 hff
    have hdue_val : row.deadline.val ≤ now.val := hdue
    cases hr : row.entry.reach with
    | Stale =>
      rw [hr] at hcd
      rw [hcd, LinkLayerState.u64_max_val] at hdue_val
      omega
    | Reachable =>
      rw [hr] at h hcd; dsimp only at h hcd
      rw [LinkLayerState.elapsed_spec] at h
      have hel : decide (row.since.val + s.nd.reachable_ms.val ≤ now.val) = true :=
        decide_eq_true (by omega)
      rw [hel, Std.bind_ok, ite_eq_left rfl, LinkEffect.nud_step_reachable_timeout hr, Std.bind_ok] at h
      simp only [Std.uncurry_apply_pair] at h
      exact happly_at_place hff (by simp [LinkEffect.no_actions_eq])
        (fun en hen => by obtain rfl := Option.some.inj hen; exact ⟨Or.inl rfl, Or.inl (by rw [hr]; simp)⟩) h
    | Delay =>
      rw [hr] at h hcd; dsimp only at h hcd
      rw [LinkLayerState.elapsed_spec] at h
      have hel : decide (row.since.val + nd.DELAY_FIRST_PROBE_TIME_MS.val ≤ now.val) = true :=
        decide_eq_true (by omega)
      rw [hel, Std.bind_ok, ite_eq_left rfl, LinkEffect.nud_step_delay_timeout hr, Std.bind_ok] at h
      simp only [Std.uncurry_apply_pair] at h
      exact happly_at_place hff (by simp [LinkEffect.no_actions_eq])
        (fun en hen => by obtain rfl := Option.some.inj hen; exact ⟨Or.inr (Or.inl rfl), Or.inl (by rw [hr]; simp)⟩) h
    | Incomplete =>
      rw [hr] at h hcd; dsimp only at h hcd
      have hdl_eq : row.deadline.val = min (row.since.val + s.nd.retrans_ms.val) (U64.max - 1) := by
        rcases hcd with hmax | ⟨_, heq⟩
        · rw [hmax, LinkLayerState.u64_max_val] at hdue_val; omega
        · exact heq
      rw [LinkLayerState.elapsed_spec] at h
      have hel : decide (row.since.val + s.nd.retrans_ms.val ≤ now.val) = true :=
        decide_eq_true (by omega)
      rw [hel, Std.bind_ok, ite_eq_left rfl] at h
      obtain ⟨⟨after, actions⟩, hnud, h⟩ := Library.bind_ok_inv h
      simp only [Std.uncurry_apply_pair] at h
      cases (LinkEffect.nud_step_effect _ _ _).mp hnud with
      | retrans hrt =>
        cases (LinkEffect.retrans_timeout_effect _ _ _).mp hrt with
        | incompleteResend _ _ hsol =>
          rw [LinkEffect.soliciting_eq] at hsol; obtain rfl := Library.ok_inj hsol
          exact happly_at_place hff (by simp [LinkEffect.no_actions_eq])
            (fun en hen => by obtain rfl := Option.some.inj hen; exact ⟨Or.inr (Or.inr hr), Or.inr (by simp)⟩) h
        | incompleteUnreachable _ _ =>
          cases (LinkEffect.apply6_effect Effect.Places.placesMem s now row.address none _ .No s').mp h with
          | unreachable hrout _ hfail =>
            have hup_ne : s'.owed_up_len.val ≠ 0 := by
              cases hrout with
              | keep _ =>
                exact (places_fail_resolution6_extra_inv hextra
                  (fun at_ n hpl hgn => by
                    obtain rfl := places_nd_place_eq_of_nodup hextra hp hget hne hpl
                    rw [hget] at hgn; obtain rfl := Option.some.inj hgn
                    exact ⟨hw, by rw [hr]; intro hc; cases hc⟩) hfail).2.2.1
              | remove hrem _ => simp [LinkEffect.no_actions_eq] at hrem
            exact absurd hup0 hup_ne
          | kept hsettle _ => exact absurd rfl hsettle.kept
        | idle hid => rcases hid with hc | hc | hc <;> rw [hr] at hc <;> cases hc
        | probeResend hc _ _ | probeUnreachable hc _ => rw [hr] at hc; cases hc
    | Probe =>
      rw [hr] at h hcd; dsimp only at h hcd
      have hdl_eq : row.deadline.val = min (row.since.val + s.nd.retrans_ms.val) (U64.max - 1) := by
        rcases hcd with hmax | ⟨_, heq⟩
        · rw [hmax, LinkLayerState.u64_max_val] at hdue_val; omega
        · exact heq
      rw [LinkLayerState.elapsed_spec] at h
      have hel : decide (row.since.val + s.nd.retrans_ms.val ≤ now.val) = true :=
        decide_eq_true (by omega)
      rw [hel, Std.bind_ok, ite_eq_left rfl] at h
      obtain ⟨⟨after, actions⟩, hnud, h⟩ := Library.bind_ok_inv h
      simp only [Std.uncurry_apply_pair] at h
      cases (LinkEffect.nud_step_effect _ _ _).mp hnud with
      | retrans hrt =>
        cases (LinkEffect.retrans_timeout_effect _ _ _).mp hrt with
        | probeResend _ _ hsol =>
          rw [LinkEffect.soliciting_eq] at hsol; obtain rfl := Library.ok_inj hsol
          exact happly_at_place hff (by simp [LinkEffect.no_actions_eq])
            (fun en hen => by obtain rfl := Option.some.inj hen; exact ⟨Or.inr (Or.inl hr), Or.inr (by simp)⟩) h
        | probeUnreachable _ _ =>
          exact happly_at_place hff (by simp [LinkEffect.no_actions_eq]) (fun _ hc => by cases hc) h
        | idle hid => rcases hid with hc | hc | hc <;> rw [hr] at hc <;> cases hc
        | incompleteResend hc _ _ | incompleteUnreachable hc _ => rw [hr] at hc; cases hc

private theorem places_timers_loop1_extra (now : U64) :
    ∀ (k : Nat) (s : PLink) (place : Usize) (res),
      8 - place.val = k → place.val ≤ 8 →
      PlacesLinkInv s → ExtraSettleInv s →
      discovery.Link.timers_loop1 Effect.Places.placesMem s now place = ok res →
      let out := LinkEffect.linkOfRow res
      PlacesLinkInv out ∧ ExtraSettleInv out ∧ s.owed_up_len.val ≤ out.owed_up_len.val ∧
      out.nd.own = s.nd.own ∧ out.nd.own_len = s.nd.own_len ∧
      out.nd.retrans_ms = s.nd.retrans_ms ∧ out.nd.reachable_ms = s.nd.reachable_ms ∧
      out.nd.dad_transmits = s.nd.dad_transmits ∧ out.medium = s.medium ∧
      (now.val < U64.max - 1 → out.owed_up_len.val = 0 →
        (∀ j, j < place.val → out.nd.cache.val[j]? = s.nd.cache.val[j]?) ∧
        (∀ j, place.val ≤ j → j < 8 → ∀ n, out.nd.cache.val[j]? = some n →
          n.address ≠ 0#u128 →
          now.val < n.deadline.val ∧
          (n.want_ns ≠ .Nothing →
            nd.Nd.assigned_source Effect.Places.placesMem out.nd = ok 0#u128 →
            (nd.Nd.has_tentative Effect.Places.placesMem out.nd = ok false →
              discovery.Link.ns_ready Effect.Places.placesMem out n.ns_spaced_from now = ok false) ∧
            (nd.Nd.has_tentative Effect.Places.placesMem out.nd = ok true →
              discovery.Link.ns_ready Effect.Places.placesMem out n.ns_spaced_from now = ok false ∨
                now.val < LinkLayerState.unsendableBaseVal n + LinkLayerState.unsendableWaitVal out.nd.retrans_ms.val)))) := by
  intro k
  induction k with
  | zero =>
    intro s place res hk hle hinv hextra hrun
    have hnot : ¬ place < 8#usize := by scalar_tac
    rw [discovery.Link.timers_loop1.eq_1, Effect.Interface.places_cache_len_eq, Std.bind_ok,
      ite_eq_right hnot] at hrun
    obtain rfl := Library.ok_inj hrun
    exact ⟨placesLinkInv_copy hinv, extraSettleInv_copy hextra (h14 := hextra.now_lt_max), Nat.le_refl _,
      rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => ⟨fun _ _ => rfl, fun j hj1 hj2 => by omega⟩⟩
  | succ k ih =>
    intro s place res hk hle hinv hextra hrun
    have hlt8 : place < 8#usize := by scalar_tac
    rw [discovery.Link.timers_loop1.eq_1, Effect.Interface.places_cache_len_eq, Std.bind_ok,
      ite_eq_left hlt8] at hrun
    obtain ⟨sl, hsl, hrun⟩ := Library.bind_ok_inv hrun
    change Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.cache = ok sl at hsl
    rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
    obtain ⟨row, hrow, hrun⟩ := Library.bind_ok_inv hrun
    have hlen8 : place.val < s.nd.cache.to_slice.length := by
      simp [Slice.length, Array.val_to_slice, s.nd.cache.property]; omega
    obtain ⟨row', hrow', hrow'v⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec s.nd.cache.to_slice place hlen8)
    obtain rfl := Library.ok_inj (hrow.symm.trans hrow')
    have hrow_get : s.nd.cache.val[place.val]? = some row := by
      have hl : place.val < s.nd.cache.val.length := by rw [s.nd.cache.property]; omega
      rw [List.getElem?_eq_getElem hl]; simpa [Array.val_to_slice] using congrArg some hrow'v.symm
    obtain ⟨s1, hs1, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨pl1, hpl1, hrun⟩ := Library.bind_ok_inv hrun
    have hpl1v := Library.add_val hpl1; have hone : (1#usize).val = 1 := rfl
    have h1 : PlacesLinkInv s1 ∧ ExtraSettleInv s1 ∧ s.owed_up_len.val ≤ s1.owed_up_len.val ∧
        s1.nd.own = s.nd.own ∧ s1.nd.own_len = s.nd.own_len ∧
        s1.nd.retrans_ms = s.nd.retrans_ms ∧ s1.nd.reachable_ms = s.nd.reachable_ms ∧
        s1.nd.dad_transmits = s.nd.dad_transmits ∧ s1.medium = s.medium ∧
        (now.val < U64.max - 1 → s1.owed_up_len.val = 0 →
          (∀ j, j ≠ place.val → s1.nd.cache.val[j]? = s.nd.cache.val[j]?) ∧
          (∀ n, s1.nd.cache.val[place.val]? = some n → n.address ≠ 0#u128 →
            now.val < n.deadline.val ∧
            (n.want_ns ≠ .Nothing →
              nd.Nd.assigned_source Effect.Places.placesMem s1.nd = ok 0#u128 →
              (nd.Nd.has_tentative Effect.Places.placesMem s1.nd = ok false →
                discovery.Link.ns_ready Effect.Places.placesMem s1 n.ns_spaced_from now = ok false) ∧
              (nd.Nd.has_tentative Effect.Places.placesMem s1.nd = ok true →
                discovery.Link.ns_ready Effect.Places.placesMem s1 n.ns_spaced_from now = ok false ∨
                  now.val < LinkLayerState.unsendableBaseVal n + LinkLayerState.unsendableWaitVal s1.nd.retrans_ms.val)))) := by
      by_cases hne0 : row.address ≠ 0#u128
      · have hmed : s.medium ≠ .Ip := fun hm =>
          hne0 (hextra.ip_cache_empty hm place.val (by omega) row hrow_get)
        rw [ite_eq_left (bne_iff_ne.mpr hne0)] at hs1
        obtain ⟨⟨s1w, b⟩, hsb, hs1⟩ := Library.bind_ok_inv hs1; simp only [Std.uncurry_apply_pair] at hs1
        have hsb_eq : s1w = row.want_ns ∧ (b = true ↔ row.want_ns = .Nothing) := by
          cases hw : row.want_ns <;> rw [hw] at hsb <;> obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hsb <;> simp
        obtain ⟨s2, hs2, huns⟩ := Library.bind_ok_inv hs1
        have h2 : PlacesLinkInv s2 ∧ ExtraSettleInv s2 ∧ s.owed_up_len.val ≤ s2.owed_up_len.val ∧
            s2.nd.own = s.nd.own ∧ s2.nd.own_len = s.nd.own_len ∧
            s2.nd.retrans_ms = s.nd.retrans_ms ∧ s2.nd.reachable_ms = s.nd.reachable_ms ∧
            s2.nd.dad_transmits = s.nd.dad_transmits ∧ s2.medium = s.medium ∧
            (now.val < U64.max - 1 → s2.owed_up_len.val = 0 →
              (∀ j, j ≠ place.val → s2.nd.cache.val[j]? = s.nd.cache.val[j]?) ∧
              (∀ n, s2.nd.cache.val[place.val]? = some n → n.address ≠ 0#u128 → now.val < n.deadline.val)) := by
          by_cases hcond : (b && decide (row.deadline ≤ now)) = true
          · rw [ite_eq_left hcond] at hs2
            have hrow_same : { row with want_ns := s1w } = row := by rw [hsb_eq.1]
            rw [hrow_same] at hs2
            have hbt : b = true := (Bool.and_eq_true _ _ |>.mp hcond).1
            have hwn : row.want_ns = .Nothing := hsb_eq.2.mp hbt
            have hdue : row.deadline ≤ now := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hcond).2
            obtain ⟨hinv2, _⟩ := places_neighbour_timer_inv hinv hs2
            obtain ⟨hex2, hge2, ho2, hol2, hret2, hrch2, hdt2, hmed2⟩ :=
              places_neighbour_timer_extra_inv hextra hmed
                (fun at_ n hpl hgn => by
                  obtain rfl := places_nd_place_eq_of_nodup hextra (by omega) hrow_get hne0 hpl
                  rw [hrow_get] at hgn; obtain rfl := Option.some.inj hgn; exact ⟨hwn, rfl⟩) hs2
            exact ⟨hinv2, hex2, hge2, ho2, hol2, hret2, hrch2, hdt2, hmed2,
              fun hlt' hup0 => places_neighbour_timer_slot_post hextra hlt' (by omega) hrow_get hne0 hwn hdue hs2 hup0⟩
          · rw [ite_eq_right hcond] at hs2
            obtain rfl := Library.ok_inj hs2
            refine ⟨hinv, hextra, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl, fun hlt' _ => ⟨fun _ _ => rfl, fun n hng _ => ?_⟩⟩
            rw [hrow_get] at hng; obtain rfl := Option.some.inj hng
            cases hbval : b with
            | true =>
              simp only [hbval, Bool.true_and, decide_eq_true_eq] at hcond
              scalar_tac
            | false =>
              have hwn : row.want_ns ≠ .Nothing := fun h0 => by rw [hsb_eq.2.mpr h0] at hbval; cases hbval
              obtain ⟨hfail_w, hreach_w, hcd⟩ := hextra.cache_deadline_inv place.val (by omega) row hrow_get hne0
              have hff : row.failed = false := Bool.eq_false_iff.mpr fun ht => hwn (hfail_w ht).1
              have hcd' := hcd hff
              rcases hreach_w hwn with hr | hr <;> rw [hr] at hcd'
              · rcases hcd' with hmax | ⟨h0, _⟩
                · rw [hmax, LinkLayerState.u64_max_val]; omega
                · exact absurd h0 hwn
              · rcases hcd' with hmax | ⟨h0, _⟩
                · rw [hmax, LinkLayerState.u64_max_val]; omega
                · exact absurd h0 hwn
        obtain ⟨hinv1, _⟩ := places_unsendable6_inv h2.1 huns
        obtain ⟨hex1, hge1, ho1, hol1, hret1, hrch1, hdt1, hmed1, hoth1, hzero1⟩ :=
          places_unsendable6_extra_inv h2.2.1 huns
        refine ⟨hinv1, hex1, Nat.le_trans h2.2.2.1 hge1, ho1.trans h2.2.2.2.1,
          hol1.trans h2.2.2.2.2.1, hret1.trans h2.2.2.2.2.2.1, hrch1.trans h2.2.2.2.2.2.2.1,
          hdt1.trans h2.2.2.2.2.2.2.2.1, hmed1.trans h2.2.2.2.2.2.2.2.2.1, fun hlt' hup0 => ?_⟩
        have hup2 : s2.owed_up_len.val = 0 := by omega
        obtain ⟨hoth2, hdl2⟩ := h2.2.2.2.2.2.2.2.2.2 hlt' hup2
        obtain ⟨hnsq1, hsame1⟩ := hzero1 hup0
        exact ⟨fun j hne => (hoth1 j hne).trans (hoth2 j hne),
          fun n hng hn0 => ⟨hdl2 n (hsame1 n hng hn0) hn0, hnsq1 n hng hn0⟩⟩
      · have h0 : row.address = 0#u128 := Classical.not_not.mp hne0
        simp only [h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hs1
        obtain rfl := Library.ok_inj hs1
        refine ⟨hinv, hextra, Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => ⟨fun _ _ => rfl, fun n hng hn0 => ?_⟩⟩
        rw [hrow_get] at hng; obtain rfl := Option.some.inj hng; exact absurd h0 hn0
    obtain ⟨hinv2, hex2, hge2, ho2, hol2, hret2, hrch2, hdt2, hmed2, hpost2⟩ :=
      ih s1 pl1 res (by omega) (by omega) h1.1 h1.2.1 hrun
    refine ⟨hinv2, hex2, Nat.le_trans h1.2.2.1 hge2, ho2.trans h1.2.2.2.1,
      hol2.trans h1.2.2.2.2.1, hret2.trans h1.2.2.2.2.2.1, hrch2.trans h1.2.2.2.2.2.2.1,
      hdt2.trans h1.2.2.2.2.2.2.2.1, hmed2.trans h1.2.2.2.2.2.2.2.2.1, fun hlt' hup0 => ?_⟩
    have hup1 : s1.owed_up_len.val = 0 := by omega
    obtain ⟨hoth1, hcur1⟩ := h1.2.2.2.2.2.2.2.2.2 hlt' hup1
    obtain ⟨hprev2, hrest2⟩ := hpost2 hlt' hup0
    refine ⟨fun j hj => (hprev2 j (by omega)).trans (hoth1 j (by omega)), fun j hj1 hj2 n hng hn0 => ?_⟩
    by_cases hjp : j = place.val
    · subst hjp
      rw [hprev2 place.val (by omega)] at hng
      obtain ⟨hdl, hnsq⟩ := hcur1 n hng hn0
      refine ⟨hdl, fun hw hasrc => ?_⟩
      have hsrc1 : nd.Nd.assigned_source Effect.Places.placesMem s1.nd = ok 0#u128 := by
        unfold nd.Nd.assigned_source nd.Nd.owned at hasrc ⊢; rw [← ho2, ← hol2]; exact hasrc
      obtain ⟨hnsq0, hnsq1⟩ := hnsq hw hsrc1
      refine ⟨fun hht => ?_, fun hht => ?_⟩
      · have hht1 : nd.Nd.has_tentative Effect.Places.placesMem s1.nd = ok false := by
          unfold nd.Nd.has_tentative nd.Nd.owned at hht ⊢; rw [← ho2, ← hol2]; exact hht
        unfold discovery.Link.ns_ready; rw [hret2]
        exact hnsq0 hht1
      · have hht1 : nd.Nd.has_tentative Effect.Places.placesMem s1.nd = ok true := by
          unfold nd.Nd.has_tentative nd.Nd.owned at hht ⊢; rw [← ho2, ← hol2]; exact hht
        rcases hnsq1 hht1 with hnr | hlt
        · left; unfold discovery.Link.ns_ready; rw [hret2]; exact hnr
        · right; rw [hret2]; exact hlt
    · exact hrest2 j (by omega) hj2 n hng hn0

private theorem places_timers_loop2_id (now : U64) :
    ∀ (k : Nat) (s : PLink) (r : Usize) (res),
      2 - r.val = k → r.val ≤ 2 → PlacesLinkInv s →
      discovery.Link.timers_loop2 Effect.Places.placesMem s now r = ok res →
      LinkEffect.linkOfRow res = s := by
  intro k; induction k with
  | zero =>
    intro s r res _ _ _ hrun
    rw [discovery.Link.timers_loop2.eq_1, Effect.Interface.places_routers_len_eq, Std.bind_ok,
      ite_eq_right (by scalar_tac)] at hrun
    obtain rfl := Library.ok_inj hrun; rfl
  | succ k ih =>
    intro s r res _ _ hinv hrun
    rw [discovery.Link.timers_loop2.eq_1, Effect.Interface.places_routers_len_eq, Std.bind_ok,
      ite_eq_left (by scalar_tac)] at hrun
    obtain ⟨sl, hsl, hrun⟩ := Library.bind_ok_inv hrun
    change Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.routers = ok sl at hsl
    rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
    obtain ⟨rt, hrt, hrun⟩ := Library.bind_ok_inv hrun
    have hlen2 : r.val < s.nd.routers.to_slice.length := by
      simp [Slice.length, Array.val_to_slice, s.nd.routers.property]; omega
    obtain ⟨rt', hrt', hrt'v⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec s.nd.routers.to_slice r hlen2)
    obtain rfl := Library.ok_inj (hrt.symm.trans hrt')
    have hrt0 : rt.address = 0#u128 := by
      have hget := hinv.routers_empty r.val (by omega)
      have hidx : s.nd.routers.val[r.val]? = some rt := by
        have hl : r.val < s.nd.routers.val.length := by rw [s.nd.routers.property]; scalar_tac
        rw [List.getElem?_eq_getElem hl]; simpa [Array.val_to_slice] using congrArg some hrt'v.symm
      rw [hidx] at hget; exact Option.some.inj hget
    obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨s1, hs1, hrun⟩ := Library.bind_ok_inv hrun
    simp only [hrt0, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hs1
    obtain rfl := Library.ok_inj hs1
    obtain ⟨r1, hr1, hrun⟩ := Library.bind_ok_inv hrun
    have hr1v := Library.add_val hr1; have hone : (1#usize).val = 1 := rfl
    exact ih s r1 res (by omega) (by omega) hinv hrun

/-- `discovery::Link::timers` preserves `ExtraSettleInv`, never decreases `owed_up_len`,
and establishes `NdTimersQuiet now.val s'` whenever `now.val < U64.max - 1` and `s'.owed_up_len = 0`. -/
theorem places_timers_extra_inv {s s' : PLink} {now : U64}
    (hinv : PlacesLinkInv s) (hextra : ExtraSettleInv s)
    (h : discovery.Link.timers Effect.Places.placesMem s now = ok s') :
    ExtraSettleInv s' ∧ s.owed_up_len.val ≤ s'.owed_up_len.val ∧ s'.medium = s.medium ∧
      (now.val < U64.max - 1 → s'.owed_up_len.val = 0 → NdTimersQuiet now.val s') := by
  obtain ⟨own, cache, routers, due, hl0, hl1, hl2, hnext, rfl⟩ :=
    LinkEffect.timers_steps Effect.Places.placesMem h
  obtain ⟨hinv0, hex0, hge0, _, _, _, _, _, hmed0, _, hdad0⟩ :=
    places_timers_loop0_extra now s.nd.own_len.val s 0#usize own
      (by scalar_tac) (Nat.zero_le _) hinv hextra hl0
  obtain ⟨hinv1, hex1, hge1, ho1, hol1, hret1, _, hdt1, hmed1, hpost1⟩ :=
    places_timers_loop1_extra now 8 (LinkEffect.linkOfRow49 own) 0#usize cache
      rfl (by decide) hinv0 hex0 hl1
  have hid2 := places_timers_loop2_id now 2 (LinkEffect.linkOfRow cache) 0#usize routers
    rfl (by decide) hinv1 hl2
  rw [hid2] at hnext ⊢
  obtain ⟨hdue_dad, hdue_cache, hdue_ns, hdue_ns_t⟩ := places_next_due_le_dad_and_ns hinv1.own_len_le hnext
  refine ⟨{ hex1 with
      due_le_dad := hdue_dad
      due_le_cache := hdue_cache
      due_le_ns := hdue_ns
      due_le_ns_tentative := hdue_ns_t },
    Nat.le_trans hge0 hge1, hmed1.trans hmed0, fun hlt hup0 => ?_⟩
  obtain ⟨_, hcache1⟩ := hpost1 hlt hup0
  refine {
    dad_quiet := by
      intro j hj o hget hst
      dsimp only at hj hget ⊢
      rw [ho1] at hget; rw [hol1] at hj; rw [hdt1, hret1]
      exact hdad0 j (Nat.zero_le _) hj o hget hst
    cache_deadline_gt := by
      intro j hj n hget hne
      exact (hcache1 j (Nat.zero_le _) hj n hget hne).1
    cache_unsendable_quiet := by
      intro t ht j hj n hget hne hw hasrc hht
      have hteq : t = now := UScalar.eq_of_val_eq ht
      subst hteq
      exact ((hcache1 j (Nat.zero_le _) hj n hget hne).2 hw hasrc).1 hht
    cache_unsendable_tentative_quiet := by
      intro t ht j hj n hget hne hw hasrc hht
      have hteq : t = now := UScalar.eq_of_val_eq ht
      subst hteq
      exact ((hcache1 j (Nat.zero_le _) hj n hget hne).2 hw hasrc).2 hht
  }

end RouterProofs.Top
