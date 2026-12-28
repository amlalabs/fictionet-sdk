import RouterProofs.Top.GluePlacesNdCore

/-! # Router `Places` `apply6`, `neighbour_timer`, `sending6`, and `header`/`wrap` proofs

Proves totality, `PlacesLinkInv`, and clock preservation for
`discovery::Link::{fail_resolution6,resolve_owed_na,finish_apply6,apply6,
neighbour_timer,sending6}` and discharges `PollPlacesContract.header_wrap_ok`
on router `Places`. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link

open RouterProofs.Effect.Places (PLink)

open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Top

private theorem u64_max_val_wrap : core.num.U64.MAX.val = 18446744073709551615 := by
  simp [core.num.U64.MAX, U64.rMax]

private theorem callNow_le (ms : U64) : (Machines.callNow ms).val ≤ ms.val := by
  unfold Machines.callNow
  by_cases hlt : ms.val < U64.max
  · rw [ite_eq_left hlt]
  · have hmax : U64.max = 18446744073709551615 := LinkLayerState.u64_max_val.symm.trans u64_max_val_wrap
    rw [ite_eq_right hlt]; scalar_tac

private theorem places_active_at_ok_wrap (t : U64) : ∃ r, discovery.active_at t = ok r := by
  unfold discovery.active_at
  by_cases h : t = core.num.U64.MAX
  · obtain ⟨r, hr, _⟩ := LinkStationSend.ok_of_spec
      (U64.sub_spec (x := core.num.U64.MAX) (y := 1#u64) (by have := u64_max_val_wrap; scalar_tac))
    exact ⟨r, by rw [ite_eq_left h, hr]⟩
  · exact ⟨t, by rw [ite_eq_right h]⟩

private theorem places_schedule_ok_inv (s : PLink) (t : U64) (hinv : PlacesLinkInv s) :
    ∃ s', Link.schedule Effect.Places.placesMem s t = ok s' ∧ PlacesLinkInv s' := by
  unfold Link.schedule
  by_cases hdu : t < s.due
  · exact ⟨{ s with due := t }, by rw [ite_eq_left hdu], placesLinkInv_copy hinv⟩
  · exact ⟨s, by rw [ite_eq_right hdu], hinv⟩

private theorem places_deferred_before_ok (s : PLink) (now : U64) :
    ∃ b, Link.deferred_before Effect.Places.placesMem s now = ok b := by
  unfold Link.deferred_before
  by_cases h0 : now = 0#u64
  · exact ⟨false, by rw [ite_eq_left h0]⟩
  · rw [ite_eq_right h0]
    have hpos : 0 < now.val := by
      have hne : now.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq h); omega
    obtain ⟨bef, hbef, _⟩ := LinkStationSend.ok_of_spec
      (U64.sub_spec (x := now) (y := 1#u64) (by scalar_tac))
    rw [hbef, Std.bind_ok]
    cases s.last_deferral <;> cases s.prior_deferral <;> (simp only [Std.bind_ok]; exact ⟨_, rfl⟩)

theorem places_fail_resolution6_ok (s : PLink) (now : U64) (addr : U128) (hinv : PlacesLinkInv s) :
    ∃ s', discovery.Link.fail_resolution6 Effect.Places.placesMem s now addr = ok s' := by
  obtain ⟨at_, hat, _⟩ := places_nd_place_ok s.nd addr
  obtain ⟨b, s1, hq⟩ : ∃ b s1, Link.queue_up Effect.Places.placesMem s (OwedUp.Unreachable addr) 32#usize = ok (b, s1) := by
    by_cases hroom : s.owed_up_len.val < 32
    · have hfits : s.owed_up_start.val + s.owed_up_len.val ≤ Usize.max := by
        have := hinv.owed_up_start_lt; have := hinv.owed_up_len_le; scalar_tac
      let pval := if 32 ≤ s.owed_up_start.val + s.owed_up_len.val
        then s.owed_up_start.val + s.owed_up_len.val - 32
        else s.owed_up_start.val + s.owed_up_len.val
      have hp32 : pval < 32 := by dsimp only [pval]; have := hinv.owed_up_start_lt; split <;> omega
      let place : Usize := UScalar.ofNatCore pval (by scalar_tac)
      have h32 : s.owed_up.to_slice.length = 32 := by
        simp [Slice.length, Array.val_to_slice, s.owed_up.property]
      obtain ⟨ring', hwrite, _⟩ := LinkStationSend.ok_of_spec
        (Slice.update_spec s.owed_up.to_slice place (OwedUp.Unreachable addr) (by rw [h32]; exact hp32))
      let len : Usize := UScalar.ofNatCore (s.owed_up_len.val + 1) (by scalar_tac)
      exact ⟨true, { s with owed_up := LinkLayerState.arrayMutBack s.owed_up ring', owed_up_len := len },
        (LinkEffect.queue_up_effect Effect.Places.placesMem s _ 32#usize true _).mpr
          (.queued hroom (Effect.Interface.places_up_capacity_eq s) hfits rfl
            (LinkLayerState.array_as_mut_eq s.owed_up) hwrite rfl)⟩
    · exact ⟨false, s, (LinkEffect.queue_up_effect Effect.Places.placesMem s _ 32#usize false s).mpr
        (.full (Nat.le_of_not_lt hroom))⟩
  have h1inv : PlacesLinkInv s1 := Effect.Interface.places_queue_up_inv hinv (by decide) hq
  unfold discovery.Link.fail_resolution6
  rw [hat, Std.bind_ok, Effect.Interface.places_up_capacity_eq, Std.bind_ok, hq, Std.bind_ok]
  simp only [Std.uncurry_apply_pair]
  cases b with
  | false => exact ⟨s1, rfl⟩
  | true =>
    simp only [↓reduceIte]
    obtain ⟨s2, hdrop⟩ := places_drop_owed_na_to_ok s1 addr h1inv
    have h2inv := (places_drop_owed_na_to_inv h1inv hdrop).1
    rw [hdrop, Std.bind_ok, Effect.Interface.places_cache_len_eq, Std.bind_ok]
    by_cases hlt : at_ < 8#usize
    · rw [ite_eq_left hlt]
      obtain ⟨dl, hdl⟩ := places_active_at_ok_wrap (core.num.U64.saturating_add now s2.unreachable_ms)
      have h8 : s2.nd.cache.to_slice.length = 8 := by
        simp [Slice.length, Array.val_to_slice, s2.nd.cache.property]
      obtain ⟨⟨failed, put⟩, hmut, _, _⟩ := LinkStationSend.ok_of_spec
        (Slice.index_mut_usize_spec s2.nd.cache.to_slice at_ (by scalar_tac))
      obtain ⟨s3, hs3, hs3inv⟩ := places_schedule_ok_inv
        { s2 with nd := { s2.nd with
          cache := LinkLayerState.arrayMutBack s2.nd.cache (put { failed with deadline := dl, failed := true }) } }
        dl (placesLinkInv_copy h2inv)
      change ∃ s', (do
        let self3 ← (do
          let i2 ← lift (core.num.U64.saturating_add now s2.unreachable_ms)
          let deadline ← discovery.active_at i2
          let (sl, back) ← Array.Insts.CoreConvertAsMutSlice.as_mut s2.nd.cache
          let (failed, put) ← Slice.index_mut_usize sl at_
          let sl1 := put { failed with deadline, failed := true }
          Link.schedule Effect.Places.placesMem { s2 with nd := { s2.nd with cache := back sl1 } } deadline)
        discovery.Link.pass_router Effect.Places.placesMem self3 addr) = ok s'
      exact ⟨s3, by simp only [lift, hdl, LinkLayerState.array_as_mut_eq, hmut, hs3,
        Std.bind_ok, Std.uncurry_apply_pair, places_pass_router_eq_self s3 addr hs3inv]⟩
    · rw [ite_eq_right hlt, Std.bind_ok]
      exact ⟨s2, places_pass_router_eq_self s2 addr h2inv⟩

theorem places_resolve_owed_na_ok (s : PLink) (now : U64) (dst : U128) (en : nd.Entry)
    (hinv : PlacesLinkInv s) :
    ∃ s', discovery.Link.resolve_owed_na Effect.Places.placesMem s now dst en = ok s' := by
  by_cases hskip : LinkEffect.ResolveSkips s dst en
  · exact ⟨s, LinkEffect.resolve_owed_na_skip Effect.Places.placesMem now hskip⟩
  · have h8len : s.owed.to_slice.len = 8#usize :=
      UScalar.eq_of_val_eq (by rw [Slice.len_val, Slice.length, Array.val_to_slice, s.owed.property])
    have hany : ∀ (cur : PLink) (msg : ndwire.NdOut),
        ∃ exp, LinkEffect.anycastOver Effect.Places.placesMem now cur (.Nd msg) = ok exp := by
      intro cur msg
      unfold LinkEffect.anycastOver; dsimp only
      cases msg.anycast_at with
      | Never => exact ⟨false, rfl⟩
      | At t =>
        dsimp only
        obtain ⟨wait, hwait, _⟩ := LinkStationSend.ok_of_spec
          (U64.add_spec (x := nd.MAX_RTR_SOLICITATION_DELAY_MS) (y := 1#u64)
            (by unfold nd.MAX_RTR_SOLICITATION_DELAY_MS; scalar_tac))
        rw [hwait, Std.bind_ok, LinkLayerState.elapsed_spec, Std.bind_ok]
        by_cases hov : decide (t.val + wait.val ≤ now.val) = true
        · rw [ite_eq_left hov]
          obtain ⟨held, hheld⟩ := places_deferred_before_ok cur now
          rw [hheld, Std.bind_ok]; exact ⟨_, rfl⟩
        · exact ⟨false, by rw [ite_eq_right hov]⟩
    have hpass : ∀ (n : Nat) (cur : PLink) (k : Usize),
        cur.owed_start.val < 8 → cur.owed_len.val ≤ 8 → k.val ≤ cur.owed_len.val →
        cur.owed_len.val + (8 - k.val) ≤ n →
        ∃ s', LinkEffect.ResolveOwed Effect.Places.placesMem now dst en.link 8#usize cur k s' := by
      intro n; induction n with
      | zero =>
        intro cur k hs hlen hk hn
        exact ⟨cur, .past (by scalar_tac)⟩
      | succ n ih =>
        intro cur k hs hlen hk hn
        by_cases hlt : k < cur.owed_len
        · have h8c : cur.owed.to_slice.length = 8 := by
            simp [Slice.length, Array.val_to_slice, cur.owed.property]
          obtain ⟨pl, hpl, hplv⟩ := LinkLayerArp.ring_at_spec cur.owed_start k 8#usize hs (by scalar_tac) (by decide)
          have hp8 : pl.val < cur.owed.to_slice.length := by rw [h8c, hplv]; exact Nat.mod_lt _ (by decide)
          obtain ⟨item, hitem, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec cur.owed.to_slice pl hp8)
          have hat : LinkEffect.OwedAt Effect.Places.placesMem 8#usize cur k item :=
            ⟨hlt, pl, cur.owed.to_slice, hpl, LinkLayerState.array_as_ref_eq cur.owed, hitem⟩
          cases item with
          | Arp _ =>
            obtain ⟨k1, hk1, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
            obtain ⟨s', hrest⟩ := ih cur k1 hs hlen (by scalar_tac) (by scalar_tac)
            exact ⟨s', .other hat (fun _ h => nomatch h) hk1 hrest⟩
          | Nd msg =>
            by_cases hdst : msg.destination = dst
            · obtain ⟨exp, hexp⟩ := hany cur msg
              cases exp with
              | true =>
                have hltv : k.val < cur.owed_len.val := hlt
                obtain ⟨_, popped, hpop, hps, hplen, _⟩ := places_pop_owed_ok cur k hs hlen hlt
                obtain ⟨s', hrest⟩ := ih popped k hps (by omega) (by omega) (by omega)
                exact ⟨s', .drop hat hdst hexp hpop hrest⟩
              | false =>
                obtain ⟨s2, hs2, _⟩ := LinkStationSend.ok_of_spec
                  (Slice.update_spec cur.owed.to_slice pl (Owed.Nd { msg with «to» := en.link }) hp8)
                obtain ⟨k1, hk1, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
                obtain ⟨s', hrest⟩ := ih { cur with owed := LinkLayerState.arrayMutBack cur.owed s2 } k1
                  hs hlen (by scalar_tac) (by scalar_tac)
                exact ⟨s', .write hat hdst hexp hpl (LinkLayerState.array_as_mut_eq cur.owed) hs2 hk1 hrest⟩
            · obtain ⟨k1, hk1, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
              obtain ⟨s', hrest⟩ := ih cur k1 hs hlen (by scalar_tac) (by scalar_tac)
              exact ⟨s', .other hat (fun _ h => by cases h; exact hdst) hk1 hrest⟩
        · exact ⟨cur, .past hlt⟩
    obtain ⟨s', hrun⟩ := hpass 16 s 0#usize hinv.owed_start_lt hinv.owed_len_le (by scalar_tac)
      (by have := hinv.owed_len_le; omega)
    exact ⟨s', (LinkEffect.resolve_owed_na_effect Effect.Places.placesMem s now dst en s').mpr
      (Or.inr ⟨hskip, s.owed.to_slice, LinkLayerState.array_as_ref_eq s.owed, by rw [h8len]; exact hrun⟩)⟩

theorem places_finish_apply6_ok (s : PLink) (now : U64) (at_ : Usize) (place : nd.Neighbour6)
    (hlt : at_.val < 8) (hinv : PlacesLinkInv s) :
    ∃ s', discovery.Link.finish_apply6 Effect.Places.placesMem s now at_ place = ok s' := by
  have h8 : s.nd.cache.to_slice.length = 8 := by simp [Slice.length, Array.val_to_slice, s.nd.cache.property]
  obtain ⟨s1, hs1, _⟩ := LinkStationSend.ok_of_spec (Slice.update_spec s.nd.cache.to_slice at_ place (by omega))
  obtain ⟨l1, hl1, hl1inv⟩ := places_schedule_ok_inv
    { s with nd := { s.nd with cache := LinkLayerState.arrayMutBack s.nd.cache s1 } }
    place.deadline (placesLinkInv_copy hinv)
  have hns_due : ∀ (p : nd.Neighbour6), ∃ r, discovery.Link.ns_due Effect.Places.placesMem l1 p = ok r := by
    intro p
    unfold discovery.Link.ns_due discovery.Link.ns_ready_at when_ready_at
    obtain ⟨src, hsrc⟩ := places_nd_assigned_source_ok l1.nd hl1inv.own_len_le
    obtain ⟨tent, htent⟩ := places_nd_has_tentative_ok l1.nd hl1inv.own_len_le
    simp only [hsrc, htent, Std.bind_ok]
    by_cases h0 : (src = 0#u128) && tent
    · exact ⟨core.num.U64.MAX, by rw [ite_eq_left h0]⟩
    · rw [ite_eq_right h0]
      cases p.ns_spaced_from <;> (simp only [Std.bind_ok]; exact places_active_at_ok_wrap _)
  unfold discovery.Link.finish_apply6
  change ∃ s', (do
    let (sl, back) ← Array.Insts.CoreConvertAsMutSlice.as_mut s.nd.cache
    let s1 ← Slice.update sl at_ place
    let self1 ← Link.schedule Effect.Places.placesMem { s with nd := { s.nd with cache := back s1 } } place.deadline
    let (s2, b) ← match place.want_ns with
      | .Nothing => ok (nd.Solicit.Nothing, true)
      | .Multicast => ok (nd.Solicit.Multicast, false)
      | .Unicast => ok (nd.Solicit.Unicast, false)
    let self2 ← if b then ok self1
      else do
        let i ← discovery.Link.ns_due Effect.Places.placesMem self1 { place with want_ns := s2 }
        Link.schedule Effect.Places.placesMem self1 i
    discovery.Link.resolve_owed_na Effect.Places.placesMem self2 now place.address place.entry) = ok s'
  simp only [LinkLayerState.array_as_mut_eq, hs1, Std.bind_ok, Std.uncurry_apply_pair, hl1]
  cases place.want_ns with
  | Nothing =>
    simp only [Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte]
    exact places_resolve_owed_na_ok l1 now place.address place.entry hl1inv
  | Multicast =>
    simp only [Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨r, hr⟩ := hns_due { place with want_ns := .Multicast }
    obtain ⟨l2, hl2, hl2inv⟩ := places_schedule_ok_inv l1 r hl1inv
    rw [hr, Std.bind_ok, hl2, Std.bind_ok]
    exact places_resolve_owed_na_ok l2 now place.address place.entry hl2inv
  | Unicast =>
    simp only [Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨r, hr⟩ := hns_due { place with want_ns := .Unicast }
    obtain ⟨l2, hl2, hl2inv⟩ := places_schedule_ok_inv l1 r hl1inv
    rw [hr, Std.bind_ok, hl2, Std.bind_ok]
    exact places_resolve_owed_na_ok l2 now place.address place.entry hl2inv

/-- `discovery::Link::apply6` is total and preserves `PlacesLinkInv` and `now` on router `Places`. -/
theorem places_apply6_ok_inv_now (s : PLink) (now : U64) (addr : U128)
    (after1 : Option nd.Entry) (actions : nd.Actions) (confirmed : discovery.Confirmed)
    (hinv : PlacesLinkInv s) :
    ∃ s', discovery.Link.apply6 Effect.Places.placesMem s now addr after1 actions confirmed = ok s' ∧
      PlacesLinkInv s' ∧ s'.now = s.now := by
  have hok : ∃ s', discovery.Link.apply6 Effect.Places.placesMem s now addr after1 actions confirmed = ok s' := by
    obtain ⟨s0, hrt, h0inv⟩ : ∃ s0,
        LinkEffect.Apply6Routers Effect.Places.placesMem s addr actions.routers s0 ∧
        PlacesLinkInv s0 := by
      cases h : actions.routers with
      | Keep => exact ⟨s, .keep rfl, hinv⟩
      | Remove =>
        obtain ⟨s0, hrem, h0i, _⟩ := places_remove_router_ok s addr hinv
        exact ⟨s0, .remove rfl hrem, h0i⟩
    cases hq : actions.queued with
    | Unreachable =>
      obtain ⟨s', hs'⟩ := places_fail_resolution6_ok s0 now addr h0inv
      exact ⟨s', LinkEffect.apply6_of_run Effect.Places.placesMem _ _ _ _ _ _ _ (.unreachable hrt hq hs')⟩
    | Keep | Send =>
      have hqne : actions.queued ≠ .Unreachable := by intro h; rw [hq] at h; cases h
      obtain ⟨at_, hat, _⟩ := places_nd_place_ok s0.nd addr
      have hsettle : LinkEffect.Apply6Settle Effect.Places.placesMem s addr actions s0 at_ 8#usize :=
        ⟨hrt, hqne, hat, Effect.Interface.places_cache_len_eq s0.nd⟩
      cases after1 with
      | none =>
        by_cases hlt : at_ < 8#usize
        · have h8c : s0.nd.cache.to_slice.length = 8 := by
            simp [Slice.length, Array.val_to_slice, s0.nd.cache.property]
          obtain ⟨row, hrow, _⟩ := LinkStationSend.ok_of_spec
            (Slice.index_usize_spec s0.nd.cache.to_slice at_ (by scalar_tac))
          cases hrf : row.failed with
          | true =>
            exact ⟨s0, LinkEffect.apply6_of_run Effect.Places.placesMem _ _ _ _ _ _ _
              (.kept hsettle (.absent fun _ => ⟨_, row, LinkLayerState.array_as_ref_eq s0.nd.cache, hrow, hrf⟩))⟩
          | false =>
            obtain ⟨s', hs'⟩ := places_forget6_ok s0 at_ (by scalar_tac)
            exact ⟨s', LinkEffect.apply6_of_run Effect.Places.placesMem _ _ _ _ _ _ _
              (.kept hsettle (.forget ⟨hlt, _, row, LinkLayerState.array_as_ref_eq s0.nd.cache, hrow, hrf⟩ hs'))⟩
        · exact ⟨s0, LinkEffect.apply6_of_run Effect.Places.placesMem _ _ _ _ _ _ _
            (.kept hsettle (.absent fun hbad => absurd hbad hlt))⟩
      | some en =>
        have hplace_ok : ∀ (fresh : Bool) (slot : Usize) (hslt : slot.val < 8)
            (before : nd.Neighbour6) (hbef : Slice.index_usize s0.nd.cache.to_slice slot = ok before)
            (sbase : PLink) (hbinv : PlacesLinkInv sbase)
            (hev : LinkEffect.Apply6Evict Effect.Places.placesMem s0 fresh before sbase),
            ∃ s' same since deadline sent spacedFrom,
              LinkEffect.Apply6Place Effect.Places.placesMem s0 now addr en actions confirmed
                fresh slot s0.nd.cache.to_slice before sbase same since deadline sent spacedFrom s' := by
          intro fresh slot hslt before hbef sbase hbinv hev
          have hsame : ∃ b, discovery.same_reach before.entry.reach en.reach = ok b := by
            unfold discovery.same_reach; cases before.entry.reach <;> cases en.reach <;> exact ⟨_, rfl⟩
          obtain ⟨same, hsr⟩ := hsame
          obtain ⟨spacedFrom, hasked⟩ : ∃ asked,
              (if fresh = true then unheld.Unheld.asked sbase.nd.ns_unheld addr
               else ok before.ns_spaced_from) = ok asked := by
            cases fresh with
            | true => simp only [↓reduceIte, LinkLayerState.unheld_asked_eq]; exact ⟨_, rfl⟩
            | false => exact ⟨before.ns_spaced_from, rfl⟩
          obtain ⟨dl, hdl⟩ : ∃ dl, LinkEffect.Apply6Deadline now sbase.nd.reachable_ms en.reach dl := by
            cases hr : en.reach with
            | Incomplete => exact ⟨_, .incomplete rfl⟩
            | Stale => exact ⟨_, .stale rfl⟩
            | Probe => exact ⟨_, .probe rfl⟩
            | Reachable =>
              obtain ⟨d, hd⟩ := places_active_at_ok_wrap (core.num.U64.saturating_add now sbase.nd.reachable_ms)
              exact ⟨d, .reachable rfl hd⟩
            | Delay =>
              obtain ⟨d, hd⟩ := places_active_at_ok_wrap (core.num.U64.saturating_add now nd.DELAY_FIRST_PROBE_TIME_MS)
              exact ⟨d, .delay rfl hd⟩
          let moved := LinkEffect.apply6Moved fresh before same
          let restamp := LinkEffect.apply6Restamp moved confirmed en.reach actions.solicit
          obtain ⟨since, deadline, sent, hstamp⟩ : ∃ since deadline sent,
              LinkEffect.Apply6Stamp now sbase.nd.reachable_ms en.reach before moved restamp
                since deadline sent := by
            cases hrst : restamp with
            | true => exact ⟨now, dl, _, .stamp rfl hdl⟩
            | false => exact ⟨before.since, before.deadline, before.sent, .keep rfl⟩
          obtain ⟨s', hfin⟩ := places_finish_apply6_ok sbase now slot _ hslt hbinv
          exact ⟨s', same, since, deadline, sent, spacedFrom,
            ⟨LinkLayerState.array_as_ref_eq s0.nd.cache, hbef, hev, hsr, hasked, hstamp, hfin⟩⟩
        have h8 : s0.nd.cache.to_slice.length = 8 := by
          simp [Slice.length, Array.val_to_slice, s0.nd.cache.property]
        by_cases hm : at_ = 8#usize
        · obtain ⟨cl, hcl⟩ := places_claim_of_ok s0 addr actions.solicit h0inv
          obtain ⟨v, hv, hvle⟩ := places_nd_victim_ok s0 cl h0inv
          by_cases hfull : v = 8#usize
          · exact ⟨s0, LinkEffect.apply6_of_run Effect.Places.placesMem _ _ _ _ _ _ _
              (.kept hsettle (.full hm hcl (hfull ▸ hv)))⟩
          · have hvlt : v.val < 8 := by
              have hne : v.val ≠ 8 := fun h => hfull (UScalar.eq_of_val_eq h); omega
            obtain ⟨before, hbef, _⟩ := LinkStationSend.ok_of_spec
              (Slice.index_usize_spec s0.nd.cache.to_slice v (by omega))
            by_cases hnz : before.address ≠ 0#u128
            · obtain ⟨b3, s2, hgive⟩ := places_give_up_place_ok s0 before h0inv
              have h2inv := (places_give_up_place_inv h0inv hgive).1
              cases b3 with
              | false =>
                have hsame : ∃ same, discovery.same_reach before.entry.reach en.reach = ok same := by
                  unfold discovery.same_reach; cases before.entry.reach <;> cases en.reach <;> exact ⟨_, rfl⟩
                obtain ⟨same, hsr⟩ := hsame
                exact ⟨s2, LinkEffect.apply6_of_run Effect.Places.placesMem _ _ _ _ _ _ _
                  (.kept hsettle (.evictRefused hm hcl hv hfull (LinkLayerState.array_as_ref_eq s0.nd.cache)
                    hbef hsr hnz hgive))⟩
              | true =>
                obtain ⟨un, hun⟩ := places_unheld_note_ok s2.nd.ns_unheld before.address before.ns_spaced_from
                have hnote : discovery.Link.note_ns_evicted Effect.Places.placesMem s2 before =
                    ok { s2 with nd := { s2.nd with ns_unheld := un } } := by
                  unfold discovery.Link.note_ns_evicted; rw [hun, Std.bind_ok]
                have h3inv := (places_note_ns_evicted_inv h2inv hnote).1
                obtain ⟨s', _, _, _, _, _, hpl'⟩ := hplace_ok true v hvlt before hbef _ h3inv
                  (.note rfl hnz hgive hnote)
                exact ⟨s', LinkEffect.apply6_of_run Effect.Places.placesMem _ _ _ _ _ _ _
                  (.kept hsettle (.fresh hm hcl hv hfull hpl'))⟩
            · have hz : before.address = 0#u128 := Classical.not_not.mp hnz
              obtain ⟨s', _, _, _, _, _, hpl'⟩ := hplace_ok true v hvlt before hbef s0 h0inv
                (.keep (fun ⟨_, h⟩ => h hz))
              exact ⟨s', LinkEffect.apply6_of_run Effect.Places.placesMem _ _ _ _ _ _ _
                (.kept hsettle (.fresh hm hcl hv hfull hpl'))⟩
        · have hatlt : at_.val < 8 := by
            have hne : at_.val ≠ 8 := fun h => hm (UScalar.eq_of_val_eq h); omega
          obtain ⟨before, hbef, _⟩ := LinkStationSend.ok_of_spec
            (Slice.index_usize_spec s0.nd.cache.to_slice at_ (by omega))
          obtain ⟨s', _, _, _, _, _, hpl'⟩ := hplace_ok false at_ hatlt before hbef s0 h0inv
            (.keep (fun ⟨h, _⟩ => Bool.false_ne_true h))
          exact ⟨s', LinkEffect.apply6_of_run Effect.Places.placesMem _ _ _ _ _ _ _
            (.kept hsettle (.update hm hpl'))⟩
  obtain ⟨s', hs'⟩ := hok
  obtain ⟨hinv', hnow'⟩ := places_apply6_inv hinv hs'
  exact ⟨s', hs', hinv', hnow'⟩

/-! ## 4. `neighbour_timer`, `sending6`, `wrapping6`, and `header_wrap_ok` -/

/-- `discovery::Link::neighbour_timer` is total and preserves `PlacesLinkInv` and `now`. -/
theorem places_neighbour_timer_ok_inv_now (s : PLink) (now : U64) (row : nd.Neighbour6)
    (hinv : PlacesLinkInv s) :
    ∃ s', discovery.Link.neighbour_timer Effect.Places.placesMem s now row = ok s' ∧
      PlacesLinkInv s' ∧ s'.now = s.now := by
  have hok : ∃ s', discovery.Link.neighbour_timer Effect.Places.placesMem s now row = ok s' := by
    unfold discovery.Link.neighbour_timer
    cases hf : row.failed with
    | true =>
      simp only [↓reduceIte]
      obtain ⟨at_, hat, _⟩ := places_nd_place_ok s.nd row.address
      rw [hat, Std.bind_ok, Effect.Interface.places_cache_len_eq, Std.bind_ok]
      by_cases hlt : at_ < 8#usize
      · obtain ⟨s', hs'⟩ := places_forget6_ok s at_ (by scalar_tac)
        exact ⟨s', by rw [ite_eq_left hlt]; exact hs'⟩
      · exact ⟨s, by rw [ite_eq_right hlt]⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hr : row.entry.reach with
      | Stale =>
        exact ⟨s, rfl⟩
      | Reachable =>
        dsimp only
        rw [LinkLayerState.elapsed_spec, Std.bind_ok]
        by_cases hb : decide (row.since.val + s.nd.reachable_ms.val ≤ now.val) = true
        · rw [ite_eq_left hb]
          obtain ⟨⟨after1, actions⟩, hnud⟩ := LinkEffect.nud_step_total (some row.entry) .ReachableTimeout
          obtain ⟨s', hs', _, _⟩ := places_apply6_ok_inv_now s now row.address after1 actions .No hinv
          exact ⟨s', by simp [hnud, hs', Std.bind_ok, Std.uncurry_apply_pair]⟩
        · exact ⟨s, by rw [ite_eq_right hb]⟩
      | Delay =>
        dsimp only
        rw [LinkLayerState.elapsed_spec, Std.bind_ok]
        by_cases hb : decide (row.since.val + nd.DELAY_FIRST_PROBE_TIME_MS.val ≤ now.val) = true
        · rw [ite_eq_left hb]
          obtain ⟨⟨after1, actions⟩, hnud⟩ := LinkEffect.nud_step_total (some row.entry) .DelayTimeout
          obtain ⟨s', hs', _, _⟩ := places_apply6_ok_inv_now s now row.address after1 actions .No hinv
          exact ⟨s', by simp [hnud, hs', Std.bind_ok, Std.uncurry_apply_pair]⟩
        · exact ⟨s, by rw [ite_eq_right hb]⟩
      | Incomplete | Probe =>
        dsimp only
        rw [LinkLayerState.elapsed_spec, Std.bind_ok]
        by_cases hb : decide (row.since.val + s.nd.retrans_ms.val ≤ now.val) = true
        · rw [ite_eq_left hb]
          obtain ⟨⟨after1, actions⟩, hnud⟩ := LinkEffect.nud_step_total (some row.entry) (.RetransTimeout row.sent)
          obtain ⟨s', hs', _, _⟩ := places_apply6_ok_inv_now s now row.address after1 actions .No hinv
          exact ⟨s', by simp [hnud, hs', Std.bind_ok, Std.uncurry_apply_pair]⟩
        · exact ⟨s, by rw [ite_eq_right hb]⟩
  obtain ⟨s', hs'⟩ := hok
  obtain ⟨hinv', hnow'⟩ := places_neighbour_timer_inv hinv hs'
  exact ⟨s', hs', hinv', hnow'⟩

/-- `discovery::Link::sending6` is total and preserves `PlacesLinkInv` and `now`. -/
theorem places_sending6_ok_inv_now (s : PLink) (now : U64) (addr dst : U128)
    (hinv : PlacesLinkInv s) :
    ∃ s', discovery.Link.sending6 Effect.Places.placesMem s now addr dst = ok s' ∧
      PlacesLinkInv s' ∧ s'.now = s.now := by
  have hok : ∃ s', discovery.Link.sending6 Effect.Places.placesMem s now addr dst = ok s' := by
    have hmcast : ∀ a : U128, ∃ b, nd.is_multicast a = ok b := by
      intro a; unfold nd.is_multicast
      have hsp : (a >>> 120#i32) ⦃ fun _ => True ⦄ := by step
      obtain ⟨i, hi, _⟩ := LinkStationSend.ok_of_spec hsp
      rw [hi, Std.bind_ok]; exact ⟨_, rfl⟩
    unfold discovery.Link.sending6
    have hdis : ∃ b, Link.ipv6_disabled Effect.Places.placesMem s = ok b := by
      unfold Link.ipv6_disabled; exact ⟨_, rfl⟩
    obtain ⟨dis, hdis⟩ := hdis
    rw [hdis, Std.bind_ok]
    cases dis with
    | true => exact ⟨s, rfl⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨b1, hb1⟩ := hmcast addr
      obtain ⟨b2, hb2⟩ := hmcast dst
      rw [hb1, Std.bind_ok, hb2, Std.bind_ok]
      obtain ⟨s1, hs1, hs1inv⟩ : ∃ s1,
          (if ((¬ b1) && (¬ b2)) && (dst != 0#u128) then do
            let n ← nd.Nd.set_dest Effect.Places.placesMem s.nd dst addr
            ok { s with nd := n } else ok s) = ok s1 ∧ PlacesLinkInv s1 := by
        by_cases hset : ((¬ b1) && (¬ b2)) && (dst != 0#u128)
        · rw [ite_eq_left hset]
          obtain ⟨n', hn'⟩ := places_set_dest_ok s.nd dst addr hinv.dest_next_lt
          have hn'inv : PlacesLinkInv { s with nd := n' } := by
            unfold nd.Nd.set_dest at hn'
            obtain ⟨sl, hsl, hn'⟩ := Library.bind_ok_inv hn'
            change Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.dests = ok sl at hsl
            rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
            dsimp only at hn'
            split at hn'
            · obtain rfl := Library.ok_inj hn'; exact hinv
            · split at hn'
              · obtain rfl := Library.ok_inj hn'; exact hinv
              · obtain ⟨_, _, hn'⟩ := Library.bind_ok_inv hn'
                obtain ⟨_, _, hn'⟩ := Library.bind_ok_inv hn'
                obtain ⟨⟨i, _⟩, hi, hn'⟩ := Library.bind_ok_inv hn'; simp only [Std.uncurry_apply_pair] at hn'
                obtain ⟨⟨_, _⟩, _, hn'⟩ := Library.bind_ok_inv hn'; simp only [Std.uncurry_apply_pair] at hn'
                obtain ⟨_, _, hn'⟩ := Library.bind_ok_inv hn'
                obtain rfl := Library.ok_inj hn'
                have hlt : i.val < 8 := by
                  split at hi
                  · obtain ⟨i1, _, hi⟩ := Library.bind_ok_inv hi
                    obtain ⟨i2, hrem, hi⟩ := Library.bind_ok_inv hi
                    obtain ⟨rfl, _⟩ := Library.ok_pair_inj hi
                    have h8len : Slice.len s.nd.dests.to_slice = 8#usize :=
                      UScalar.eq_of_val_eq (by rw [Slice.len_val, Slice.length, Array.val_to_slice, s.nd.dests.property])
                    rw [h8len] at hrem
                    obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec (Usize.rem_spec (x := i1) (y := 8#usize) (by decide))
                    obtain rfl := Library.ok_inj (hrem.symm.trans hr)
                    rw [hrv]; exact Nat.mod_lt _ (by decide)
                  · obtain ⟨rfl, _⟩ := Library.ok_pair_inj hi; exact hinv.dest_next_lt
                exact { hinv with dest_next_lt := hlt }
          exact ⟨{ s with nd := n' }, by rw [hn', Std.bind_ok], hn'inv⟩
        · exact ⟨s, by rw [ite_eq_right hset], hinv⟩
      rw [hs1, Std.bind_ok]
      obtain ⟨at_, hat, hatle0⟩ := places_nd_place_ok s1.nd addr
      have hatle : at_.val ≤ 8 := by
        simpa [Slice.length, Array.val_to_slice, s1.nd.cache.property] using hatle0
      rw [hat, Std.bind_ok, Effect.Interface.places_cache_len_eq, Std.bind_ok]
      by_cases heq : at_ = 8#usize
      · exact ⟨s1, by rw [ite_eq_left heq]⟩
      · have hatlt : at_.val < 8 := by
          have hne : at_.val ≠ 8 := fun h => heq (UScalar.eq_of_val_eq h); omega
        have h8 : s1.nd.cache.to_slice.length = 8 := by
          simp [Slice.length, Array.val_to_slice, s1.nd.cache.property]
        obtain ⟨n, hn, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec s1.nd.cache.to_slice at_ (by omega))
        rw [ite_eq_right heq]
        change ∃ s', (do
          let sl ← Array.Insts.CoreConvertAsRefSlice.as_ref s1.nd.cache
          let n ← Slice.index_usize sl at_
          let (r, b3) ← match n.entry.reach with
            | nd.Reach.Incomplete => ok (nd.Reach.Incomplete, false)
            | nd.Reach.Reachable => ok (nd.Reach.Reachable, true)
            | nd.Reach.Stale => ok (nd.Reach.Stale, false)
            | nd.Reach.Delay => ok (nd.Reach.Delay, false)
            | nd.Reach.Probe => ok (nd.Reach.Probe, false)
          let (w1, b4) ← match n.want_ns with
            | nd.Solicit.Nothing => ok (nd.Solicit.Nothing, true)
            | nd.Solicit.Multicast => ok (nd.Solicit.Multicast, false)
            | nd.Solicit.Unicast => ok (nd.Solicit.Unicast, false)
          let s2 ← if b3 && b4 then
              discovery.Link.neighbour_timer Effect.Places.placesMem s1 now
                ({ n with entry := { n.entry with reach := r }, want_ns := w1 })
            else ok s1
          let sl2 ← Array.Insts.CoreConvertAsRefSlice.as_ref s2.nd.cache
          let n1 ← Slice.index_usize sl2 at_
          let (r1, b5) ← match n1.entry.reach with
            | nd.Reach.Incomplete => ok (nd.Reach.Incomplete, false)
            | nd.Reach.Reachable => ok (nd.Reach.Reachable, false)
            | nd.Reach.Stale => ok (nd.Reach.Stale, true)
            | nd.Reach.Delay => ok (nd.Reach.Delay, false)
            | nd.Reach.Probe => ok (nd.Reach.Probe, false)
          if b5 then do
            let (after1, actions) ← nd.nud_step (some { n1.entry with reach := r1 }) (.Send n1.entry.router)
            discovery.Link.apply6 Effect.Places.placesMem s2 now addr after1 actions .No
          else ok s2) = ok s'
        simp only [LinkLayerState.array_as_ref_eq, hn, Std.bind_ok]
        have htail : ∀ (s2 : PLink), PlacesLinkInv s2 →
            ∃ s', (do
              let n1 ← Slice.index_usize s2.nd.cache.to_slice at_
              let (r1, b5) ← match n1.entry.reach with
                | nd.Reach.Incomplete => ok (nd.Reach.Incomplete, false)
                | nd.Reach.Reachable => ok (nd.Reach.Reachable, false)
                | nd.Reach.Stale => ok (nd.Reach.Stale, true)
                | nd.Reach.Delay => ok (nd.Reach.Delay, false)
                | nd.Reach.Probe => ok (nd.Reach.Probe, false)
              if b5 then do
                let (after1, actions) ← nd.nud_step (some { n1.entry with reach := r1 }) (.Send n1.entry.router)
                discovery.Link.apply6 Effect.Places.placesMem s2 now addr after1 actions .No
              else ok s2) = ok s' := by
          intro s2 hs2inv
          have h82 : s2.nd.cache.to_slice.length = 8 := by
            simp [Slice.length, Array.val_to_slice, s2.nd.cache.property]
          obtain ⟨n1, hn1, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec s2.nd.cache.to_slice at_ (by omega))
          rw [hn1, Std.bind_ok]
          cases n1.entry.reach with
          | Stale =>
            simp only [Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte]
            obtain ⟨⟨after1, actions⟩, hnud⟩ := LinkEffect.nud_step_total (some { n1.entry with reach := .Stale }) (.Send n1.entry.router)
            obtain ⟨s3, hs3, _, _⟩ := places_apply6_ok_inv_now s2 now addr after1 actions .No hs2inv
            exact ⟨s3, by simp [hnud, hs3, Std.bind_ok, Std.uncurry_apply_pair]⟩
          | Incomplete | Reachable | Delay | Probe =>
            exact ⟨s2, by simp [Std.bind_ok, Std.uncurry_apply_pair]⟩
        cases n.entry.reach with
        | Reachable =>
          cases n.want_ns with
          | Nothing =>
            simp only [Std.bind_ok, Std.uncurry_apply_pair, Bool.and_true, ↓reduceIte]
            obtain ⟨s2, hs2, hs2inv, _⟩ := places_neighbour_timer_ok_inv_now s1 now
              { n with entry := { n.entry with reach := .Reachable }, want_ns := .Nothing } hs1inv
            rw [hs2, Std.bind_ok]
            exact htail s2 hs2inv
          | Multicast | Unicast =>
            simp only [Std.bind_ok, Std.uncurry_apply_pair, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            exact htail s1 hs1inv
        | Incomplete | Stale | Delay | Probe =>
          cases n.want_ns <;>
            (simp only [Std.bind_ok, Std.uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, ↓reduceIte];
             exact htail s1 hs1inv)
  obtain ⟨s', hs'⟩ := hok
  obtain ⟨hinv', _, hnow'⟩ := places_sending6_inv_owed_up hinv hs'
  exact ⟨s', hs', hinv', hnow'⟩

/-- Complete `header_wrap_ok` field of `PollPlacesContract` on router `Places`. -/
theorem places_header_wrap_ok (l : PLink) (f : fictionet_interface_packets.Frame U32)
    (hinv : PlacesLinkInv l) :
    ∃ s1 l',
      Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
        Effect.Places.placesMem l f = ok (s1, l') ∧
      PlacesLinkInv l' ∧ l'.now = l.now ∧
      ∀ link, s1 = .Now link →
        link.len.val ≤ 14 ∧ link.least.val ≤ 64 ∧
        ∀ (ms : U64) (out : Slice U8),
          link.len.val + f.bytes.val ≤ out.length →
          link.least.val ≤ out.length →
          ∃ l2 out',
            Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
              Effect.Places.placesMem l' ms f out = ok (l2, out') ∧
            PlacesLinkInv l2 ∧ out'.length = out.length ∧
            l2.now.val ≤ max l'.now.val ms.val := by
  obtain ⟨s1, l', hhdr, hl'inv, hl'now, hl'med, hbounds⟩ := places_header_ok l f hinv
  refine ⟨s1, l', hhdr, hl'inv, hl'now, fun link hlink => ?_⟩
  obtain ⟨hlen14, hleast64, hethB⟩ := hbounds link hlink
  refine ⟨hlen14, hleast64, fun ms out hroom hleast => ?_⟩
  cases hmed : l'.medium with
  | Ip =>
    exact ⟨l', out, LinkEffect.wrap_bare Effect.Places.placesMem hmed ms f out,
      hl'inv, rfl, Nat.le_max_left _ _⟩
  | Ethernet =>
    have h14 : 14 ≤ out.length := by
      have ⟨h14eq, _⟩ := hethB (hl'med.symm.trans hmed); omega
    obtain ⟨o, next, hdfs, hfr⟩ := places_destination_for_send_ok l' f.next_hop hl'inv
    have hnextinv : PlacesLinkInv next := by rw [hfr]; exact placesLinkInv_copy hl'inv
    have hnextmed : next.medium = .Ethernet := by rw [hfr]; exact hmed
    have hnextnow : next.now = l'.now := by rw [hfr]
    cases o with
    | none =>
      have hwrap : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
          Effect.Places.placesMem l' ms f out = ok (next, out) := by
        unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
        simp only [hmed, Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte,
          LinkEffect.medium_same hmed, hdfs]
      exact ⟨next, out, hwrap, hnextinv, rfl, by rw [hnextnow]; exact Nat.le_max_left _ _⟩
    | some mac =>
      cases hhop : f.next_hop with
      | V4 a =>
        obtain ⟨out', hw, _, hwlen⟩ := LinkLayerNdWire.write_header_spec out mac next.address IPV4 h14
        have hwr : Link.wrap_resolved Effect.Places.placesMem next ms f mac out = ok (next, out') :=
          LinkEffect.wrap_resolved_of_run Effect.Places.placesMem
            (.v4 hnextmed hhop (by simp [ether_type, hhop]) hw)
        have hwrap : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
            Effect.Places.placesMem l' ms f out = ok (next, out') := by
          rw [LinkEffect.wrap_to_destination Effect.Places.placesMem hmed hdfs, hwr]
        exact ⟨next, out', hwrap, hnextinv, hwlen, by rw [hnextnow]; exact Nat.le_max_left _ _⟩
      | V6 a =>
        obtain ⟨dst, hdst, _⟩ := LinkLayerNdCore.wrapping6_dst_spec out
        let adv := LinkEffect.advancedLink next (Machines.callNow ms)
        have hadv_inv : PlacesLinkInv adv := placesLinkInv_copy hnextinv
        obtain ⟨l2, hs6, hl2inv, hl2now⟩ :=
          places_sending6_ok_inv_now adv adv.now (core.num.U128.from_be_bytes a) dst hadv_inv
        have hwrap6 : Link.wrapping6 Effect.Places.placesMem next (Machines.callNow ms)
            (core.num.U128.from_be_bytes a) out = ok l2 := by
          unfold Link.wrapping6
          rw [LinkEffect.advance_eq, Std.bind_ok, hdst, Std.bind_ok]; exact hs6
        obtain ⟨out', hw, _, hwlen⟩ := LinkLayerNdWire.write_header_spec out mac l2.address IPV6 h14
        have hwr : Link.wrap_resolved Effect.Places.placesMem next ms f mac out = ok (l2, out') :=
          LinkEffect.wrap_resolved_of_run Effect.Places.placesMem
            (.v6 hnextmed hhop hwrap6 (by simp [ether_type, hhop]) hw)
        have hwrap : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
            Effect.Places.placesMem l' ms f out = ok (l2, out') := by
          rw [LinkEffect.wrap_to_destination Effect.Places.placesMem hmed hdfs, hwr]
        have hnow_le : l2.now.val ≤ max l'.now.val ms.val := by
          rw [hl2now]
          dsimp only [adv, LinkEffect.advancedLink]
          rw [hnextnow]
          exact Nat.le_trans (places_advancedNow_le l'.now (Machines.callNow ms))
            (max_le_max_left _ (callNow_le ms))
        exact ⟨l2, out', hwrap, hl2inv, hwlen, hnow_le⟩

end RouterProofs.Top
