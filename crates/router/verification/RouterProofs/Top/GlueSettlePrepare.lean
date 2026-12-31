import RouterProofs.Top.GlueSettleTimers
import RouterProofs.Top.GlueSettleNdQuiet
import RouterProofs.Top.GlueSettleArp

/-! # `prune_owed`, `resolve6`, `sending6`, and unconditional `Link::prepare = none` settling

Proves `ExtraSettleInv` preservation across `prune_owed`, `resolve6_now`,
`resolve6`, and `sending6`, and establishes unconditional `PlacesLinkSettled`
for `Link::prepare = ok (none, s')` under `PlacesLinkInv ∧ ExtraSettleInv`. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link
open RouterProofs.Effect.Interface (PlacesLinkInv PlacesLinkSettled)

open RouterProofs.Effect.Places (PLink)

set_option autoImplicit false

namespace RouterProofs.Top

/-- `discovery::Link::prune_owed` preserves `ExtraSettleInv` and never decreases `owed_up_len`. -/
theorem places_prune_owed_extra_inv {s s' : PLink} {now : U64}
    (hinv : PlacesLinkInv s) (hextra : ExtraSettleInv s)
    (h : discovery.Link.prune_owed Effect.Places.placesMem s now = ok s') :
    ExtraSettleInv s' ∧ s.owed_up_len.val ≤ s'.owed_up_len.val ∧ s'.medium = s.medium := by
  rw [LinkEffect.prune_owed_eq] at h
  obtain ⟨settled, hset, hexp⟩ := Library.bind_ok_inv h
  have hs : ExtraSettleInv settled ∧ s.owed_up_len.val ≤ settled.owed_up_len.val ∧ settled.medium = s.medium := by
    split at hset
    · obtain ⟨hx, hge, hmed, _⟩ := places_timers_extra_inv hinv hextra hset
      exact ⟨hx, hge, hmed⟩
    · obtain rfl := Library.ok_inj hset; exact ⟨hextra, Nat.le_refl _, rfl⟩
  obtain ⟨hx', _, _, hup', hmed'⟩ := places_expire_anycast_owed_extra_inv hs.1 hexp
  exact ⟨hx', by rw [hup']; exact hs.2.1, hmed'.trans hs.2.2⟩

/-- `discovery::Link::resolve6_now` preserves `ExtraSettleInv` on Ethernet links. -/
theorem places_resolve6_now_extra_inv {s s' : PLink} {now : U64} {address : U128}
    (hextra : ExtraSettleInv s) (hmed : s.medium ≠ .Ip)
    (h : discovery.Link.resolve6_now Effect.Places.placesMem s now address = ok s') :
    ExtraSettleInv s' := by
  unfold discovery.Link.resolve6_now at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  split at h
  · obtain rfl := Library.ok_inj h; exact hextra
  · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    split at h
    · obtain rfl := Library.ok_inj h; exact hextra
    · simp only [lift, Std.bind_ok] at h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      split at h
      · obtain rfl := Library.ok_inj h; exact hextra
      · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        split at h
        · obtain rfl := Library.ok_inj h; exact hextra
        · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
          split at h
          · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
            obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
            split at h
            · obtain rfl := Library.ok_inj h; exact hextra
            · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
              obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
              obtain ⟨⟨after, actions⟩, hnud, h⟩ := Library.bind_ok_inv h
              simp only [Std.uncurry_apply_pair] at h
              refine (places_apply6_extra_inv hextra hmed ?_ ?_ h).1
              · intro hc
                cases (LinkEffect.nud_step_effect _ _ _).mp hnud with
                | create hsol => rw [LinkEffect.soliciting_eq] at hsol; obtain rfl := Library.ok_inj hsol; simp [LinkEffect.no_actions_eq] at hc
                | absent _ => simp [LinkEffect.no_actions_eq] at hc
              · intro hsol en hen
                cases (LinkEffect.nud_step_effect _ _ _).mp hnud with
                | create _ => obtain rfl := Option.some.inj hen; exact Or.inl rfl
                | absent _ => simp [LinkEffect.no_actions_eq] at hsol
          · obtain rfl := Library.ok_inj h; exact hextra

/-- `discovery::Link::resolve6` preserves `ExtraSettleInv` on Ethernet links. -/
theorem places_resolve6_extra_inv {s s' : PLink} {now : U64} {address : U128}
    (hinv : PlacesLinkInv s) (hextra : ExtraSettleInv s) (hmed : s.medium ≠ .Ip)
    (h : discovery.Link.resolve6 Effect.Places.placesMem s now address = ok s') :
    ExtraSettleInv s' := by
  unfold discovery.Link.resolve6 at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  split at h
  · obtain rfl := Library.ok_inj h; exact hextra
  · obtain ⟨s1, hs1, h⟩ := Library.bind_ok_inv h
    have h1 : ExtraSettleInv s1 ∧ s1.medium = s.medium := by
      split at hs1
      · obtain ⟨hx1, _, hmed1, _⟩ := places_timers_extra_inv hinv hextra hs1
        exact ⟨hx1, hmed1⟩
      · obtain rfl := Library.ok_inj hs1; exact ⟨hextra, rfl⟩
    exact places_resolve6_now_extra_inv h1.1 (h1.2 ▸ hmed) h

/-- `discovery::Link::sending6` preserves `ExtraSettleInv` on Ethernet links. -/
theorem places_sending6_extra_inv {s s' : PLink} {now : U64} {address destination : U128}
    (hextra : ExtraSettleInv s) (hmed : s.medium ≠ .Ip)
    (h : discovery.Link.sending6 Effect.Places.placesMem s now address destination = ok s') :
    ExtraSettleInv s' := by
  unfold discovery.Link.sending6 at h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  split at h
  · obtain rfl := Library.ok_inj h; exact hextra
  · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨s1, hs1, h⟩ := Library.bind_ok_inv h
    have h1 : ExtraSettleInv s1 ∧ s1.medium = s.medium := by
      split at hs1
      · obtain ⟨n1, hsd, hs1⟩ := Library.bind_ok_inv hs1
        obtain rfl := Library.ok_inj hs1
        unfold nd.Nd.set_dest at hsd
        obtain ⟨_, _, hsd⟩ := Library.bind_ok_inv hsd
        split at hsd
        · obtain rfl := Library.ok_inj hsd; exact ⟨extraSettleInv_copy hextra (h14 := hextra.now_lt_max), rfl⟩
        · dsimp only at hsd
          split at hsd
          · obtain rfl := Library.ok_inj hsd; exact ⟨extraSettleInv_copy hextra (h14 := hextra.now_lt_max), rfl⟩
          · obtain ⟨_, _, hsd⟩ := Library.bind_ok_inv hsd
            obtain ⟨_, _, hsd⟩ := Library.bind_ok_inv hsd
            obtain ⟨⟨_, _⟩, _, hsd⟩ := Library.bind_ok_inv hsd; simp only [Std.uncurry_apply_pair] at hsd
            obtain ⟨⟨_, _⟩, _, hsd⟩ := Library.bind_ok_inv hsd; simp only [Std.uncurry_apply_pair] at hsd
            obtain ⟨_, _, hsd⟩ := Library.bind_ok_inv hsd
            obtain rfl := Library.ok_inj hsd
            exact ⟨extraSettleInv_copy hextra (h14 := hextra.now_lt_max), rfl⟩
      · obtain rfl := Library.ok_inj hs1; exact ⟨hextra, rfl⟩
    obtain ⟨at_, hplace, h⟩ := Library.bind_ok_inv h
    obtain ⟨clen, hclen, h⟩ := Library.bind_ok_inv h
    rw [Effect.Interface.places_cache_len_eq] at hclen; obtain rfl := Library.ok_inj hclen
    by_cases hat8 : at_ = 8#usize
    · rw [ite_eq_left hat8] at h; obtain rfl := Library.ok_inj h; exact h1.1
    · rw [ite_eq_right hat8] at h
      obtain ⟨sl, hsl, h⟩ := Library.bind_ok_inv h
      change Array.Insts.CoreConvertAsRefSlice.as_ref s1.nd.cache = ok sl at hsl
      rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
      obtain ⟨n, hn, h⟩ := Library.bind_ok_inv h
      obtain ⟨⟨r, b3⟩, hrb, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
      obtain ⟨⟨sw, b4⟩, hsb, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
      obtain ⟨s2, hs2, h⟩ := Library.bind_ok_inv h
      have hmed1 : s1.medium ≠ .Ip := h1.2 ▸ hmed
      have h2 : ExtraSettleInv s2 ∧ s2.medium ≠ .Ip := by
        by_cases hcond : (b3 && b4) = true
        · rw [ite_eq_left hcond] at hs2
          have hbt3 : b3 = true := (Bool.and_eq_true _ _ |>.mp hcond).1
          have hbt4 : b4 = true := (Bool.and_eq_true _ _ |>.mp hcond).2
          have hreq : r = .Reachable ∧ n.entry.reach = .Reachable := by
            cases hr : n.entry.reach <;> rw [hr] at hrb <;> obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hrb <;> simp at hbt3 ⊢
          have hweq : sw = .Nothing ∧ n.want_ns = .Nothing := by
            cases hw : n.want_ns <;> rw [hw] at hsb <;> obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hsb <;> simp at hbt4 ⊢
          have hsame : { n with entry := { n.entry with reach := r }, want_ns := sw } = n := by
            cases n with | mk a e s d se f w ns => cases e; dsimp only at hreq hweq; rw [hreq.1, ← hreq.2, hweq.1, ← hweq.2]
          rw [hsame] at hs2
          have hplt : at_.val < 8 := by
            obtain ⟨hle, _, _⟩ := places_nd_place_spec hplace
            have : at_.val ≠ 8 := fun h8 => hat8 (UScalar.eq_of_val_eq h8)
            omega
          have hlen8 : at_.val < s1.nd.cache.to_slice.length := by
            simp [Slice.length, Array.val_to_slice, s1.nd.cache.property]; exact hplt
          obtain ⟨n', hn', hn'v⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec s1.nd.cache.to_slice at_ hlen8)
          obtain rfl := Library.ok_inj (hn.symm.trans hn')
          have hnget : s1.nd.cache.val[at_.val]? = some n := by
            rw [List.getElem?_eq_getElem (by rw [s1.nd.cache.property]; exact hplt)]
            simpa [Array.val_to_slice] using congrArg some hn'v.symm
          obtain ⟨_, hfound, _⟩ := places_nd_place_spec hplace
          obtain ⟨ha0, hmap⟩ := hfound hplt
          rw [hnget] at hmap
          have hna_eq : n.address = address := Option.some.inj hmap
          obtain ⟨hx2, _, _, _, _, _, _, hmed2⟩ := places_neighbour_timer_extra_inv h1.1 hmed1 (fun at1 m hpl1 hgm => by
            obtain rfl := places_nd_place_eq_of_nodup h1.1 hplt hnget (hna_eq.symm ▸ ha0) hpl1
            rw [hnget] at hgm; obtain rfl := Option.some.inj hgm; exact ⟨hweq.2, rfl⟩) hs2
          exact ⟨hx2, hmed2.symm ▸ hmed1⟩
        · rw [ite_eq_right hcond] at hs2; obtain rfl := Library.ok_inj hs2; exact ⟨h1.1, hmed1⟩
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨⟨_, b5⟩, _, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
      split at h
      · obtain ⟨⟨after, actions⟩, hnud, h⟩ := Library.bind_ok_inv h
        simp only [Std.uncurry_apply_pair] at h
        refine (places_apply6_extra_inv h2.1 h2.2 ?_ ?_ h).1
        · intro hc
          cases (LinkEffect.nud_step_effect _ _ _).mp hnud with
          | sendDelay _ _ => simp [LinkEffect.no_actions_eq] at hc
          | sendSame _ hsame => rw [LinkEffect.same_eq] at hsame; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hsame; simp [LinkEffect.no_actions_eq] at hc
        · intro hsol _ _
          cases (LinkEffect.nud_step_effect _ _ _).mp hnud with
          | sendDelay _ _ => simp [LinkEffect.no_actions_eq] at hsol
          | sendSame _ hsame => rw [LinkEffect.same_eq] at hsame; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hsame; simp [LinkEffect.no_actions_eq] at hsol
      · obtain rfl := Library.ok_inj h; exact h2.1

/-- Whenever `Link::prepare` returns `none` with `owed_up_len = 0` and clock
`ms < U64.max - 1` on a link satisfying `PlacesLinkInv ∧ ExtraSettleInv`,
the resulting link satisfies `PlacesLinkSettled ms s'`. -/
theorem places_prepare_none_settled_extra {s s' : PLink} {now : U64} {ms : Nat}
    (hinv : PlacesLinkInv s) (hextra : ExtraSettleInv s)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
      Effect.Places.placesMem s now = ok (none, s'))
    (hnow : s'.now.val = ms) (hlt : ms < U64.max - 1) (hup : s'.owed_up_len.val = 0) :
    Effect.Interface.PlacesLinkSettled ms s' := by
  have hadv_ex : ∀ {a b : PLink}, ExtraSettleInv a → Link.advance Effect.Places.placesMem a now = ok b →
      ExtraSettleInv b := by
    intro a b hxa ha
    rw [LinkEffect.advance_eq] at ha; obtain rfl := Library.ok_inj ha
    exact extraSettleInv_advancedLink hxa
  have hsettle_info : ∀ {s1 s2 s3 : PLink},
      LinkEffect.PrepareSettle Effect.Places.placesMem s now s1 s2 s3 →
      PlacesLinkInv s2 ∧ ExtraSettleInv s2 ∧ PlacesLinkInv s3 ∧ ExtraSettleInv s3 ∧
      s1.now = s2.now ∧ s2.now = s3.now := by
    intro s1 s2 s3 hs
    have hinv1 := Effect.Interface.places_advance_inv hinv hs.advance
    have hex1 := hadv_ex hextra hs.advance
    have h2 : PlacesLinkInv s2 ∧ ExtraSettleInv s2 ∧ s1.now = s2.now := by
      cases hs.timers with
      | early _ => exact ⟨hinv1, hex1, rfl⟩
      | due _ ht =>
        obtain ⟨hi2, hn2⟩ := places_timers_inv hinv1 ht
        obtain ⟨hx2, _, _, _⟩ := places_timers_extra_inv hinv1 hex1 ht
        exact ⟨hi2, hx2, hn2.symm⟩
    have h3 : PlacesLinkInv s3 ∧ ExtraSettleInv s3 ∧ s2.now = s3.now := by
      cases hs.prune with
      | empty _ => exact ⟨h2.1, h2.2.1, rfl⟩
      | owed _ hp =>
        obtain ⟨hi3, hn3⟩ := places_prune_owed_inv h2.1 hp
        obtain ⟨hx3, _, _⟩ := places_prune_owed_extra_inv h2.1 h2.2.1 hp
        exact ⟨hi3, hx3, hn3.symm⟩
    exact ⟨h2.1, h2.2.1, h3.1, h3.2.1, h2.2.2, h3.2.2⟩
  have harp_info : ∀ {t : PLink} {u : PLink},
      PlacesLinkInv t → ExtraSettleInv t →
      LinkEffect.PrepareArp Effect.Places.placesMem t.now t none u →
      u.now = t.now ∧ u.due = t.due ∧ u.owed_len = t.owed_len ∧
      t.owed_up_len.val ≤ u.owed_up_len.val ∧
      (t.now.val = ms → u.owed_up_len.val = 0 → ms < u.arp_due.val) := by
    intro t u hit hxt harp
    cases harp with
    | quiet hlt_a =>
      refine ⟨rfl, rfl, rfl, Nat.le_refl _, fun htnow _ => ?_⟩
      have : t.now.val < t.arp_due.val := hlt_a; omega
    | request _ hreq =>
      have hfr_req : u.now = t.now ∧ u.due = t.due ∧ u.owed_len = t.owed_len ∧
          t.owed_up_len.val ≤ u.owed_up_len.val := by
        cases (LinkEffect.request_header_effect Effect.Places.placesMem t none u).mp hreq with
        | early _ => exact ⟨rfl, rfl, rfl, Nat.le_refl _⟩
        | scanned _ hfail hscan =>
          have hfs := hscan.frame
          have hff := LinkEffect.fail_due_arp_frame Effect.Places.placesMem hfail
          obtain ⟨_, hge⟩ := places_fail_due_arp_extra_inv hit hxt hfail
          refine ⟨by rw [hfs]; dsimp only; rw [hff], by rw [hfs]; dsimp only; rw [hff],
            by rw [hfs]; dsimp only; rw [hff], by rw [hfs]; dsimp only; exact hge⟩
      exact ⟨hfr_req.1, hfr_req.2.1, hfr_req.2.2.1, hfr_req.2.2.2,
        fun htnow hu0 => places_request_header_none_arp_due_gt hit hxt htnow hlt hreq hu0⟩
  refine ⟨hnow, hlt, hup, ?_⟩
  cases LinkEffect.prepare_to_run Effect.Places.placesMem s now none s' h with
  | held _ hdef hheld =>
    left
    cases hheld <;> exact hdef
  | @idle s1 s2 s3 _ _ hs _ howed hndue harp =>
    right
    obtain ⟨_, _, hi3, hx3, h12, h23⟩ := hsettle_info hs
    have h13 : s1.now = s3.now := h12.trans h23
    rw [h13] at harp hndue
    obtain ⟨hn_eq, hd_eq, ho_eq, _, harp_gt⟩ := harp_info hi3 hx3 harp
    have hs3now : s3.now.val = ms := by rw [← hn_eq]; exact hnow
    have hdue_gt : ms < s3.due.val := by
      have : ¬ s3.due.val ≤ s3.now.val := hndue; omega
    exact ⟨by rw [ho_eq, howed]; scalar_tac, harp_gt hs3now hup, by rw [hd_eq]; exact hdue_gt⟩
  | @due s1 s2 s3 _ len due _ hs _ howed hge hnd hlen hnext harp =>
    right
    obtain ⟨hi2, hx2, hi3, hx3, h12, h23⟩ := hsettle_info hs
    have h13 : s1.now = s3.now := h12.trans h23
    have hi3d : PlacesLinkInv { s3 with due := due } := placesLinkInv_copy hi3
    obtain ⟨hdue_dad, hdue_cache, hdue_ns, hdue_ns_t⟩ := places_next_due_le_dad_and_ns hi3.own_len_le hnext
    have hx3d : ExtraSettleInv { s3 with due := due } :=
      { hx3 with due_le_dad := hdue_dad, due_le_cache := hdue_cache, due_le_ns := hdue_ns, due_le_ns_tentative := hdue_ns_t }
    rw [h13] at harp hge hnd
    obtain ⟨hn_eq, hd_eq, ho_eq, hup_le, harp_gt⟩ := harp_info hi3d hx3d harp
    dsimp only at hn_eq hd_eq ho_eq hup_le harp_gt
    have hs3now : s3.now.val = ms := by rw [← hn_eq]; exact hnow
    have hup3 : s3.owed_up_len.val = 0 := by omega
    have hquiet : NdTimersQuiet ms s3 := by
      cases hs.prune with
      | empty _ =>
        cases hs.timers with
        | early hnot => exact absurd hge hnot
        | due _ ht =>
          have hinv1 := Effect.Interface.places_advance_inv hinv hs.advance
          have hex1 := hadv_ex hextra hs.advance
          obtain ⟨_, _, _, hq⟩ := places_timers_extra_inv hinv1 hex1 ht
          have hs1now : s1.now.val = ms := by rw [h13]; exact hs3now
          rw [← hs1now]; exact hq (by omega) hup3
      | owed _ hp =>
        rw [LinkEffect.prune_owed_eq] at hp
        obtain ⟨settled, hset, hexp⟩ := Library.bind_ok_inv hp
        obtain ⟨_, hnd_eq, hdue_eq, hup_eq, _⟩ := places_expire_anycast_owed_extra_inv
          (by split at hset
              · exact (places_timers_extra_inv hi2 hx2 hset).1
              · obtain rfl := Library.ok_inj hset; exact hx2) hexp
        by_cases hge2 : s1.now ≥ s2.due
        · rw [ite_eq_left hge2] at hset
          obtain ⟨_, _, _, hq⟩ := places_timers_extra_inv hi2 hx2 hset
          have hs1now : s1.now.val = ms := by rw [h13]; exact hs3now
          have hupset : settled.owed_up_len.val = 0 := by rw [← hup_eq]; exact hup3
          exact ndTimersQuiet_of_nd_eq (hs1now ▸ hq (by omega) hupset) hnd_eq
        · rw [ite_eq_right hge2] at hset
          obtain rfl := Library.ok_inj hset
          rw [hdue_eq, ← h13] at hge
          exact absurd hge hge2
    have hdue_gt : ms < due.val :=
      places_next_due_gt_of_nd_ready_zero hi3 hx3 hquiet hs3now hlt hnd hlen hnext
    exact ⟨by rw [ho_eq, howed]; scalar_tac, harp_gt hs3now hup, by rw [hd_eq]; exact hdue_gt⟩

end RouterProofs.Top
