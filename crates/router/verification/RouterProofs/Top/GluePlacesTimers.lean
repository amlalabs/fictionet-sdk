import RouterProofs.Top.GluePlacesWrap
import LinkLayer.Effect.Spaced
import LinkLayer.Effect.SpacedFrom
import LinkLayer.Effect.ReadyAt
import LinkLayer.Effect.AskAt
import LinkLayer.Effect.Emptied
import LinkLayer.Effect.Discovery.Timers

/-! # Router `Places` timers, `pull`, `resolve4`, `resolve6`, and `want` proofs

Proves totality, `PlacesLinkInv`, and clock preservation for:
- `discovery::Link::{dad_timer,unsendable6,timers,expire_anycast_owed,prune_owed}`,
- `Link::{fail_due_arp,pull}`,
- `Link::resolve4`, `discovery::Link::{resolve6_now,resolve6}`, and `Link::want`. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link

open RouterProofs.Effect.Places (PLink)

open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Top

/-! ## 1. `dad_timer`, `unsendable6`, `timers`, `expire_anycast_owed`, `prune_owed` -/

theorem places_dad_timer_ok_inv_now (s : PLink) (now : U64) (at_ : Usize)
    (hlt : at_.val < 8) (hinv : PlacesLinkInv s) :
    ∃ s', discovery.Link.dad_timer Effect.Places.placesMem s now at_ = ok s' ∧
      PlacesLinkInv s' ∧ s'.now = s.now ∧ s'.nd.own_len = s.nd.own_len := by
  have h8 : s.nd.own.to_slice.length = 8 := by simp [Slice.length, Array.val_to_slice, s.nd.own.property]
  have hok : ∃ s', discovery.Link.dad_timer Effect.Places.placesMem s now at_ = ok s' := by
    unfold discovery.Link.dad_timer
    obtain ⟨own, hown, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec s.nd.own.to_slice at_ (by omega))
    obtain ⟨v, hvd⟩ : ∃ v, nd.dad_done (core.convert.num.FromU32U8.from s.nd.dad_transmits)
        s.nd.retrans_ms own.last now own.dad = ok v := by
      unfold nd.dad_done
      by_cases h1 : own.dad.sent != core.convert.num.FromU32U8.from s.nd.dad_transmits
      · exact ⟨.Pending, by rw [ite_eq_left h1]⟩
      · rw [ite_eq_right h1]
        by_cases h2 : now < own.last
        · exact ⟨.Pending, by rw [ite_eq_left h2]⟩
        · rw [ite_eq_right h2]
          obtain ⟨d, hd, _⟩ := LinkStationSend.ok_of_spec (U64.sub_spec (x := now) (y := own.last) (by scalar_tac))
          rw [hd, Std.bind_ok]
          by_cases h3 : d ≥ s.nd.retrans_ms
          · exact ⟨.Unique, by rw [ite_eq_left h3]⟩
          · exact ⟨.Pending, by rw [ite_eq_right h3]⟩
    change ∃ s', (do
      let sl ← Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.own
      let own ← Slice.index_usize sl at_
      let transmits ← lift (core.convert.num.FromU32U8.from s.nd.dad_transmits)
      let verdict ← nd.dad_done transmits s.nd.retrans_ms own.last now own.dad
      let b ← match verdict with
        | nd.Verdict.Pending => ok false
        | nd.Verdict.Duplicate => ok false
        | nd.Verdict.Unique => ok true
      if b then do
        let (s1, back) ← Array.Insts.CoreConvertAsMutSlice.as_mut s.nd.own
        let (o, put) ← Slice.index_mut_usize s1 at_
        let t := back (put { o with state := nd.OwnState.Assigned })
        let (s3, back1) ← Array.Insts.CoreConvertAsMutSlice.as_mut t
        let (o1, put1) ← Slice.index_mut_usize s3 at_
        let i ← lift (core.num.U64.wrapping_add s.nd.generation 1#u64)
        let t1 := back1 (put1 { o1 with deadline := core.num.U64.MAX })
        let (_, self1) ← Link.owe_up Effect.Places.placesMem
          { s with nd := { s.nd with own := t1, generation := i }, due := 0#u64 }
          (OwedUp.Address (fictionet_interface_packets.AddressReport.Assigned own.address))
        ok self1
      else ok s) = ok s'
    simp only [LinkLayerState.array_as_ref_eq, hown, lift, hvd, Std.bind_ok]
    cases v with
    | Pending | Duplicate =>
      exact ⟨s, by simp [Std.bind_ok]⟩
    | Unique =>
      simp only [Std.bind_ok, ↓reduceIte]
      obtain ⟨⟨o, put⟩, hmut1, _, _⟩ := LinkStationSend.ok_of_spec
        (Slice.index_mut_usize_spec s.nd.own.to_slice at_ (by omega))
      let t := LinkLayerState.arrayMutBack s.nd.own (put { o with state := nd.OwnState.Assigned })
      have h8t : t.to_slice.length = 8 := by simp [Slice.length, Array.val_to_slice, t.property]
      obtain ⟨⟨o1, put1⟩, hmut2, _, _⟩ := LinkStationSend.ok_of_spec
        (Slice.index_mut_usize_spec t.to_slice at_ (by omega))
      have hmid : PlacesLinkInv
          { s with
            nd := { s.nd with
              own := LinkLayerState.arrayMutBack t (put1 { o1 with deadline := core.num.U64.MAX }),
              generation := core.num.U64.wrapping_add s.nd.generation 1#u64 },
            due := 0#u64 } :=
        placesLinkInv_copy hinv
      obtain ⟨_, s1, howe, _, _⟩ := places_owe_up_ok_inv _
        (OwedUp.Address (fictionet_interface_packets.AddressReport.Assigned own.address)) hmid
      dsimp only [t] at hmut2 howe
      exact ⟨s1, by simp only [LinkLayerState.array_as_mut_eq, hmut1, hmut2, howe,
        Std.bind_ok, Std.uncurry_apply_pair]⟩
  obtain ⟨s', hs'⟩ := hok
  obtain ⟨hinv', hnow', hown'⟩ := places_dad_timer_inv hinv hs'
  exact ⟨s', hs', hinv', hnow', hown'⟩

theorem places_unsendable6_ok_inv_now (s : PLink) (now : U64) (place : Usize)
    (hlt : place.val < 8) (hinv : PlacesLinkInv s) :
    ∃ s', discovery.Link.unsendable6 Effect.Places.placesMem s now place = ok s' ∧
      PlacesLinkInv s' ∧ s'.now = s.now := by
  have h8 : s.nd.cache.to_slice.length = 8 := by simp [Slice.length, Array.val_to_slice, s.nd.cache.property]
  have hok : ∃ s', discovery.Link.unsendable6 Effect.Places.placesMem s now place = ok s' := by
    unfold discovery.Link.unsendable6
    obtain ⟨n, hn, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec s.nd.cache.to_slice place (by omega))
    obtain ⟨src, hsrc⟩ := places_nd_assigned_source_ok s.nd hinv.own_len_le
    obtain ⟨tent, htent⟩ := places_nd_has_tentative_ok s.nd hinv.own_len_le
    have hnsr : ∃ b, discovery.Link.ns_ready Effect.Places.placesMem s n.ns_spaced_from now = ok b := by
      unfold discovery.Link.ns_ready
      rw [LinkLayerState.when_elapsed_spec]
      exact ⟨_, rfl⟩
    obtain ⟨b2, hb2⟩ := hnsr
    change ∃ s', (do
      let sl ← Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.cache
      let n ← Slice.index_usize sl place
      let (s1, b) ← match n.want_ns with
        | nd.Solicit.Nothing => ok (nd.Solicit.Nothing, true)
        | nd.Solicit.Multicast => ok (nd.Solicit.Multicast, false)
        | nd.Solicit.Unicast => ok (nd.Solicit.Unicast, false)
      let i ← nd.Nd.assigned_source Effect.Places.placesMem s.nd
      let b1 ← nd.Nd.has_tentative Effect.Places.placesMem s.nd
      let b2 ← discovery.Link.ns_ready Effect.Places.placesMem s n.ns_spaced_from now
      if (((¬ b) && (i = 0#u128)) && (¬ b1)) && b2 then do
        let (b3, self1) ← discovery.Link.give_up_place Effect.Places.placesMem s { n with want_ns := s1 }
        if b3 then discovery.Link.forget6 Effect.Places.placesMem self1 place else ok self1
      else ok s) = ok s'
    simp only [LinkLayerState.array_as_ref_eq, hn, hsrc, htent, hb2, Std.bind_ok]
    cases n.want_ns with
    | Nothing =>
      exact ⟨s, by simp [Std.bind_ok, Std.uncurry_apply_pair]⟩
    | Multicast =>
      simp only [Std.bind_ok, Std.uncurry_apply_pair]
      by_cases hc : (((¬ false) && (src = 0#u128)) && (¬ tent)) && b2
      · rw [ite_eq_left hc]
        obtain ⟨b3, s1, hgive⟩ := places_give_up_place_ok s { n with want_ns := nd.Solicit.Multicast } hinv
        simp only [hgive, Std.bind_ok, Std.uncurry_apply_pair]
        cases b3 with
        | false => exact ⟨s1, rfl⟩
        | true => exact places_forget6_ok s1 place hlt
      · exact ⟨s, by rw [ite_eq_right hc]⟩
    | Unicast =>
      simp only [Std.bind_ok, Std.uncurry_apply_pair]
      by_cases hc : (((¬ false) && (src = 0#u128)) && (¬ tent)) && b2
      · rw [ite_eq_left hc]
        obtain ⟨b3, s1, hgive⟩ := places_give_up_place_ok s { n with want_ns := nd.Solicit.Unicast } hinv
        simp only [hgive, Std.bind_ok, Std.uncurry_apply_pair]
        cases b3 with
        | false => exact ⟨s1, rfl⟩
        | true => exact places_forget6_ok s1 place hlt
      · exact ⟨s, by rw [ite_eq_right hc]⟩
  obtain ⟨s', hs'⟩ := hok
  obtain ⟨hinv', hnow'⟩ := places_unsendable6_inv hinv hs'
  exact ⟨s', hs', hinv', hnow'⟩

/-- `discovery::Link::timers` is total and preserves `PlacesLinkInv` and `now`. -/
theorem places_timers_ok_inv_now (s : PLink) (now : U64) (hinv : PlacesLinkInv s) :
    ∃ s', discovery.Link.timers Effect.Places.placesMem s now = ok s' ∧
      PlacesLinkInv s' ∧ s'.now = s.now := by
  have hloop0 : ∀ (k : Nat) (cur : PLink) (at_ : Usize),
      PlacesLinkInv cur → cur.nd.own_len.val - at_.val = k → at_.val ≤ cur.nd.own_len.val →
      ∃ out, discovery.Link.timers_loop0 Effect.Places.placesMem cur now at_ = ok (LinkEffect.row49Of out) ∧
        PlacesLinkInv out := by
    intro k; induction k with
    | zero =>
      intro cur at_ hcur hk hle
      have hnot : ¬ at_ < cur.nd.own_len := by scalar_tac
      exact ⟨cur, by rw [discovery.Link.timers_loop0.eq_1, ite_eq_right hnot]; rfl, hcur⟩
    | succ k ih =>
      intro cur at_ hcur hk hle
      have hlt : at_ < cur.nd.own_len := by scalar_tac
      have hlt8 : at_.val < 8 := by have := hcur.own_len_le; omega
      have h8 : cur.nd.own.to_slice.length = 8 := by simp [Slice.length, Array.val_to_slice, cur.nd.own.property]
      obtain ⟨own, hown, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec cur.nd.own.to_slice at_ (by omega))
      obtain ⟨at1, hat1, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
      have hasref :
          Effect.Places.placesMem.coreconvertAsRefSelf_OwnSliceOwnInst.as_ref cur.nd.own =
            ok cur.nd.own.to_slice :=
        LinkLayerState.array_as_ref_eq cur.nd.own
      rw [discovery.Link.timers_loop0.eq_1, ite_eq_left hlt, hasref, Std.bind_ok, hown, Std.bind_ok]
      cases own.state with
      | Assigned | Duplicate =>
        simp only [Std.bind_ok, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hat1]
        exact ih cur at1 hcur (by scalar_tac) (by scalar_tac)
      | Tentative =>
        simp only [Std.bind_ok, Bool.true_and]
        by_cases hdl : decide (own.deadline ≤ now) = true
        · rw [ite_eq_left hdl]
          obtain ⟨c1, hc1, hc1i, _, hc1o⟩ := places_dad_timer_ok_inv_now cur now at_ hlt8 hcur
          rw [hc1, Std.bind_ok, hat1, Std.bind_ok]
          exact ih c1 at1 hc1i (by rw [hc1o]; scalar_tac) (by rw [hc1o]; scalar_tac)
        · rw [ite_eq_right hdl, Std.bind_ok, hat1, Std.bind_ok]
          exact ih cur at1 hcur (by scalar_tac) (by scalar_tac)
  have hloop1 : ∀ (k : Nat) (cur : PLink) (place : Usize),
      PlacesLinkInv cur → 8 - place.val = k → place.val ≤ 8 →
      ∃ out, discovery.Link.timers_loop1 Effect.Places.placesMem cur now place = ok (LinkMarkFree.rowOf out) ∧
        PlacesLinkInv out := by
    intro k; induction k with
    | zero =>
      intro cur place hcur hk hle
      exact ⟨cur, by rw [discovery.Link.timers_loop1.eq_1, Effect.Interface.places_cache_len_eq, Std.bind_ok,
        ite_eq_right (by scalar_tac)]; rfl, hcur⟩
    | succ k ih =>
      intro cur place hcur hk hle
      have hlt : place < 8#usize := by scalar_tac
      have h8 : cur.nd.cache.to_slice.length = 8 := by simp [Slice.length, Array.val_to_slice, cur.nd.cache.property]
      obtain ⟨n, hn, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec cur.nd.cache.to_slice place (by omega))
      obtain ⟨p1, hp1, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := place) (y := 1#usize) (by scalar_tac))
      rw [discovery.Link.timers_loop1.eq_1, Effect.Interface.places_cache_len_eq, Std.bind_ok, ite_eq_left hlt]
      change ∃ out, (do
        let sl ← Array.Insts.CoreConvertAsRefSlice.as_ref cur.nd.cache
        let n ← Slice.index_usize sl place
        let self1 ← if n.address != 0#u128 then do
          let (w, b) ← match n.want_ns with
            | nd.Solicit.Nothing => ok (nd.Solicit.Nothing, true)
            | nd.Solicit.Multicast => ok (nd.Solicit.Multicast, false)
            | nd.Solicit.Unicast => ok (nd.Solicit.Unicast, false)
          let self2 ← if b && (n.deadline <= now) then
            discovery.Link.neighbour_timer Effect.Places.placesMem cur now { n with want_ns := w } else ok cur
          discovery.Link.unsendable6 Effect.Places.placesMem self2 now place
        else ok cur
        let p1 ← place + 1#usize
        discovery.Link.timers_loop1 Effect.Places.placesMem self1 now p1) = ok (LinkMarkFree.rowOf out) ∧ _
      simp only [LinkLayerState.array_as_ref_eq, hn, Std.bind_ok]
      obtain ⟨cur1, hcur1, hcur1inv⟩ : ∃ cur1,
          (if n.address != 0#u128 then do
            let (w, b) ← match n.want_ns with
              | nd.Solicit.Nothing => ok (nd.Solicit.Nothing, true)
              | nd.Solicit.Multicast => ok (nd.Solicit.Multicast, false)
              | nd.Solicit.Unicast => ok (nd.Solicit.Unicast, false)
            let self2 ← if b && (n.deadline <= now) then
              discovery.Link.neighbour_timer Effect.Places.placesMem cur now { n with want_ns := w } else ok cur
            discovery.Link.unsendable6 Effect.Places.placesMem self2 now place
          else ok cur) = ok cur1 ∧ PlacesLinkInv cur1 := by
        by_cases hnz : n.address != 0#u128
        · rw [ite_eq_left hnz]
          cases n.want_ns with
          | Nothing =>
            simp only [Std.bind_ok, Std.uncurry_apply_pair, Bool.true_and]
            by_cases hdl : decide (n.deadline ≤ now) = true
            · rw [ite_eq_left hdl]
              obtain ⟨c2, hc2, hc2inv, _⟩ := places_neighbour_timer_ok_inv_now cur now
                { n with want_ns := nd.Solicit.Nothing } hcur
              obtain ⟨c3, hc3, hc3inv, _⟩ := places_unsendable6_ok_inv_now c2 now place (by omega) hc2inv
              exact ⟨c3, by rw [hc2, Std.bind_ok, hc3], hc3inv⟩
            · rw [ite_eq_right hdl, Std.bind_ok]
              obtain ⟨c3, hc3, hc3inv, _⟩ := places_unsendable6_ok_inv_now cur now place (by omega) hcur
              exact ⟨c3, hc3, hc3inv⟩
          | Multicast | Unicast =>
            simp only [Std.bind_ok, Std.uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨c3, hc3, hc3inv, _⟩ := places_unsendable6_ok_inv_now cur now place (by omega) hcur
            exact ⟨c3, hc3, hc3inv⟩
        · exact ⟨cur, by rw [ite_eq_right hnz], hcur⟩
      rw [hcur1, Std.bind_ok, hp1, Std.bind_ok]
      exact ih cur1 p1 hcur1inv (by scalar_tac) (by scalar_tac)
  have hloop2 : ∀ (k : Nat) (cur : PLink) (r : Usize),
      PlacesLinkInv cur → 2 - r.val = k → r.val ≤ 2 →
      discovery.Link.timers_loop2 Effect.Places.placesMem cur now r = ok (LinkMarkFree.rowOf cur) := by
    intro k; induction k with
    | zero =>
      intro cur r _ hk hle
      rw [discovery.Link.timers_loop2.eq_1, Effect.Interface.places_routers_len_eq, Std.bind_ok,
        ite_eq_right (by scalar_tac)]; rfl
    | succ k ih =>
      intro cur r hcur hk hle
      have hlt : r < 2#usize := by scalar_tac
      have h2 : cur.nd.routers.to_slice.length = 2 := by simp [Slice.length, Array.val_to_slice, cur.nd.routers.property]
      obtain ⟨rtr, hrtr, hrtrv⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec cur.nd.routers.to_slice r (by omega))
      have hr0 : rtr.address = 0#u128 := by
        have hget := hcur.routers_empty r.val (by omega)
        have hidx : cur.nd.routers.val[r.val]? = some rtr := by
          rw [List.getElem?_eq_getElem (by rw [cur.nd.routers.property]; scalar_tac)]
          simpa [Array.val_to_slice] using congrArg some hrtrv.symm
        rw [hidx] at hget; exact Option.some.inj hget
      obtain ⟨r1, hr1, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := r) (y := 1#usize) (by scalar_tac))
      have hasref :
          Effect.Places.placesMem.coreconvertAsRefSelf_Routers6SliceRouter6Inst.as_ref cur.nd.routers =
            ok cur.nd.routers.to_slice :=
        LinkLayerState.array_as_ref_eq cur.nd.routers
      rw [discovery.Link.timers_loop2.eq_1, Effect.Interface.places_routers_len_eq, Std.bind_ok,
        ite_eq_left hlt, hasref, Std.bind_ok, hrtr, Std.bind_ok, LinkLayerState.elapsed_spec, Std.bind_ok]
      simp only [hr0, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, hr1]
      exact ih cur r1 hcur (by scalar_tac) (by scalar_tac)
  have hok : ∃ s', discovery.Link.timers Effect.Places.placesMem s now = ok s' := by
    obtain ⟨s1, ho0, h0inv⟩ := hloop0 s.nd.own_len.val s 0#usize hinv (by scalar_tac) (by scalar_tac)
    obtain ⟨s2, ho1, h1inv⟩ := hloop1 8 s1 0#usize h0inv rfl (by decide)
    have ho2 := hloop2 2 s2 0#usize h1inv rfl (by decide)
    obtain ⟨due, hdue⟩ := places_next_due_ok s2 h1inv.own_len_le
    exact ⟨{ s2 with due }, LinkEffect.timers_of_steps Effect.Places.placesMem ho0 ho1 ho2 hdue⟩
  obtain ⟨s', hs'⟩ := hok
  obtain ⟨hinv', hnow'⟩ := places_timers_inv hinv hs'
  exact ⟨s', hs', hinv', hnow'⟩

theorem places_expire_anycast_owed_ok_inv_now (s : PLink) (now : U64) (hinv : PlacesLinkInv s) :
    ∃ s', discovery.Link.expire_anycast_owed Effect.Places.placesMem s now = ok s' ∧
      PlacesLinkInv s' ∧ s'.now = s.now := by
  have hdef : ∀ (cur : PLink), ∃ b, Link.deferred_before Effect.Places.placesMem cur now = ok b := by
    intro cur; unfold Link.deferred_before
    by_cases h0 : now = 0#u64
    · exact ⟨false, by rw [ite_eq_left h0]⟩
    · rw [ite_eq_right h0]
      have hpos : 0 < now.val := by
        have hne : now.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq h); omega
      obtain ⟨bef, hbef, _⟩ := LinkStationSend.ok_of_spec (U64.sub_spec (x := now) (y := 1#u64) (by scalar_tac))
      rw [hbef, Std.bind_ok]
      cases cur.last_deferral <;> cases cur.prior_deferral <;> (simp only [Std.bind_ok]; exact ⟨_, rfl⟩)
  have hgone : ∀ (cur : PLink) (item : Owed),
      ∃ b, LinkEffect.anycastOver Effect.Places.placesMem now cur item = ok b := by
    intro cur item; unfold LinkEffect.anycastOver
    cases item with
    | Arp _ => exact ⟨false, rfl⟩
    | Nd msg =>
      dsimp only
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
          obtain ⟨held, hheld⟩ := hdef cur
          rw [hheld, Std.bind_ok]; exact ⟨_, rfl⟩
        · exact ⟨false, by rw [ite_eq_right hov]⟩
  obtain ⟨s', hsweep, _, _⟩ := places_sweep_owed_ok hgone 16 s 0#usize hinv.owed_start_lt hinv.owed_len_le
    (by scalar_tac) (by have := hinv.owed_len_le; omega)
  have h8len : s.owed.to_slice.len = 8#usize :=
    UScalar.eq_of_val_eq (by rw [Slice.len_val, Slice.length, Array.val_to_slice, s.owed.property])
  have hrun : discovery.Link.expire_anycast_owed Effect.Places.placesMem s now = ok s' :=
    (LinkEffect.expire_anycast_owed_effect Effect.Places.placesMem s now s').mpr
      ⟨s.owed.to_slice, LinkLayerState.array_as_ref_eq s.owed, by rw [h8len]; exact hsweep⟩
  obtain ⟨hinv', _, hnow'⟩ := places_expire_anycast_owed_inv hinv hrun
  exact ⟨s', hrun, hinv', hnow'⟩

theorem places_prune_owed_ok_inv_now (s : PLink) (now : U64) (hinv : PlacesLinkInv s) :
    ∃ s', discovery.Link.prune_owed Effect.Places.placesMem s now = ok s' ∧
      PlacesLinkInv s' ∧ s'.now = s.now := by
  unfold discovery.Link.prune_owed
  by_cases hdue : now >= s.due
  · obtain ⟨s1, ht, h1inv, h1now⟩ := places_timers_ok_inv_now s now hinv
    obtain ⟨s2, he, h2inv, h2now⟩ := places_expire_anycast_owed_ok_inv_now s1 now h1inv
    exact ⟨s2, by rw [ite_eq_left hdue, ht, Std.bind_ok, he], h2inv, h2now.trans h1now⟩
  · obtain ⟨s2, he, h2inv, h2now⟩ := places_expire_anycast_owed_ok_inv_now s now hinv
    exact ⟨s2, by rw [ite_eq_right hdue, Std.bind_ok, he], h2inv, h2now⟩

/-! ## 2. `Link::fail_due_arp` and `Link::pull` totality, invariant, and clock -/

theorem places_fail_due_arp_ok_inv_now (s : PLink) (now : U64) (hinv : PlacesLinkInv s) :
    ∃ s', Link.fail_due_arp Effect.Places.placesMem s now = ok s' ∧
      PlacesLinkInv s' ∧ s'.now = s.now := by
  have hloop : ∀ (k : Nat) (cur : PLink) (at_ : Usize),
      PlacesLinkInv cur → 8 - at_.val = k → at_.val ≤ 8 →
      ∃ s', Link.fail_due_arp_loop Effect.Places.placesMem cur now at_ = ok s' ∧ s'.now = cur.now := by
    intro k; induction k with
    | zero =>
      intro cur at_ _ hk hle
      exact ⟨cur, by rw [Link.fail_due_arp_loop.eq_1, Effect.Interface.places_neighbours_len_eq, Std.bind_ok,
        ite_eq_right (by scalar_tac)], rfl⟩
    | succ k ih =>
      intro cur at_ hcur hk hle
      have hlt : at_ < 8#usize := by scalar_tac
      have h8 : cur.neighbours.to_slice.length = 8 := by simp [Slice.length, Array.val_to_slice, cur.neighbours.property]
      obtain ⟨n, hn, _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec cur.neighbours.to_slice at_ (by omega))
      obtain ⟨bp, hbp⟩ : ∃ bp, pending n.kept = ok bp := by unfold pending; cases n.kept <;> exact ⟨_, rfl⟩
      obtain ⟨at1, hat1, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
      rw [Link.fail_due_arp_loop.eq_1, Effect.Interface.places_neighbours_len_eq, Std.bind_ok, ite_eq_left hlt]
      change ∃ s', (do
        let sl ← Array.Insts.CoreConvertAsRefSlice.as_ref cur.neighbours
        let n ← Slice.index_usize sl at_
        let b ← pending n.kept
        let self1 ← if b then
          if n.sent = ARP_ATTEMPTS then do
            let b1 ← spaced n.asked now
            if b1 then
              if now >= n.failed.until then do
                let i1 ← Link.up_capacity Effect.Places.placesMem cur
                let (b2, self2) ← Link.queue_up Effect.Places.placesMem cur (OwedUp.Unreachable4 n.address) i1
                if b2 then do
                  let (s1, back) ← Array.Insts.CoreConvertAsMutSlice.as_mut self2.neighbours
                  let (n1, put) ← Slice.index_mut_usize s1 at_
                  let i2 ← lift (core.num.U64.saturating_add now self2.unreachable_ms)
                  let n2 ← emptied { n1 with failed := { address := n1.address, «until» := i2 } }
                  ok { self2 with neighbours := back (put n2) }
                else ok self2
              else ok cur
            else ok cur
          else ok cur
        else ok cur
        let at1 ← at_ + 1#usize
        Link.fail_due_arp_loop Effect.Places.placesMem self1 now at1) = ok s' ∧ s'.now = cur.now
      simp only [LinkLayerState.array_as_ref_eq, hn, hbp, Std.bind_ok]
      obtain ⟨cur1, hcur1, hcur1inv, hcur1now⟩ : ∃ cur1,
          (if bp then
            if n.sent = ARP_ATTEMPTS then do
              let b1 ← spaced n.asked now
              if b1 then
                if now >= n.failed.until then do
                  let i1 ← Link.up_capacity Effect.Places.placesMem cur
                  let (b2, self2) ← Link.queue_up Effect.Places.placesMem cur (OwedUp.Unreachable4 n.address) i1
                  if b2 then do
                    let (s1, back) ← Array.Insts.CoreConvertAsMutSlice.as_mut self2.neighbours
                    let (n1, put) ← Slice.index_mut_usize s1 at_
                    let i2 ← lift (core.num.U64.saturating_add now self2.unreachable_ms)
                    let n2 ← emptied { n1 with failed := { address := n1.address, «until» := i2 } }
                    ok { self2 with neighbours := back (put n2) }
                  else ok self2
                else ok cur
              else ok cur
            else ok cur
          else ok cur) = ok cur1 ∧ PlacesLinkInv cur1 ∧ cur1.now = cur.now := by
        cases bp with
        | false => exact ⟨cur, rfl, hcur, rfl⟩
        | true =>
          simp only [↓reduceIte]
          by_cases hsent : n.sent = ARP_ATTEMPTS
          · rw [ite_eq_left hsent, LinkEffect.spaced_eq, Std.bind_ok]
            cases LinkEffect.spacedNow n.asked now with
            | false => exact ⟨cur, rfl, hcur, rfl⟩
            | true =>
              simp only [↓reduceIte]
              by_cases hfail : now >= n.failed.until
              · rw [ite_eq_left hfail, Effect.Interface.places_up_capacity_eq, Std.bind_ok]
                obtain ⟨b2, s2, hq, hs2inv, hs2now⟩ : ∃ b2 s2,
                    Link.queue_up Effect.Places.placesMem cur (OwedUp.Unreachable4 n.address) 32#usize = ok (b2, s2) ∧
                    PlacesLinkInv s2 ∧ s2.now = cur.now := by
                  by_cases hroom : cur.owed_up_len.val < 32
                  · have hfits : cur.owed_up_start.val + cur.owed_up_len.val ≤ Usize.max := by
                      have := hcur.owed_up_start_lt; have := hcur.owed_up_len_le; scalar_tac
                    let pval := if 32 ≤ cur.owed_up_start.val + cur.owed_up_len.val
                      then cur.owed_up_start.val + cur.owed_up_len.val - 32
                      else cur.owed_up_start.val + cur.owed_up_len.val
                    have hp32 : pval < 32 := by dsimp only [pval]; have := hcur.owed_up_start_lt; split <;> omega
                    let place : Usize := UScalar.ofNatCore pval (by scalar_tac)
                    have h32 : cur.owed_up.to_slice.length = 32 := by
                      simp [Slice.length, Array.val_to_slice, cur.owed_up.property]
                    obtain ⟨ring', hwrite, _⟩ := LinkStationSend.ok_of_spec
                      (Slice.update_spec cur.owed_up.to_slice place (OwedUp.Unreachable4 n.address) (by rw [h32]; exact hp32))
                    let len : Usize := UScalar.ofNatCore (cur.owed_up_len.val + 1) (by scalar_tac)
                    exact ⟨true, { cur with owed_up := LinkLayerState.arrayMutBack cur.owed_up ring', owed_up_len := len },
                      (LinkEffect.queue_up_effect Effect.Places.placesMem cur _ 32#usize true _).mpr
                        (.queued hroom (Effect.Interface.places_up_capacity_eq cur) hfits rfl
                          (LinkLayerState.array_as_mut_eq cur.owed_up) hwrite rfl),
                      { hcur with owed_up_len_le := by change cur.owed_up_len.val + 1 ≤ 32; omega }, rfl⟩
                  · exact ⟨false, cur, (LinkEffect.queue_up_effect Effect.Places.placesMem cur _ 32#usize false cur).mpr
                      (.full (Nat.le_of_not_lt hroom)), hcur, rfl⟩
                rw [hq, Std.bind_ok]; simp only [Std.uncurry_apply_pair]
                cases b2 with
                | false => exact ⟨s2, rfl, hs2inv, hs2now⟩
                | true =>
                  have h82 : s2.neighbours.to_slice.length = 8 := by simp [Slice.length, Array.val_to_slice, s2.neighbours.property]
                  obtain ⟨⟨n1, put⟩, hmut, _, _⟩ := LinkStationSend.ok_of_spec
                    (Slice.index_mut_usize_spec s2.neighbours.to_slice at_ (by omega))
                  simp only [↓reduceIte, LinkLayerState.array_as_mut_eq, hmut, lift,
                    LinkEffect.emptied_eq, Std.bind_ok, Std.uncurry_apply_pair]
                  exact ⟨_, rfl, placesLinkInv_copy hs2inv, hs2now⟩
              · exact ⟨cur, by rw [ite_eq_right hfail], hcur, rfl⟩
          · exact ⟨cur, by rw [ite_eq_right hsent], hcur, rfl⟩
      rw [hcur1, Std.bind_ok, hat1, Std.bind_ok]
      obtain ⟨s', hs', hs'now⟩ := ih cur1 at1 hcur1inv (by scalar_tac) (by scalar_tac)
      exact ⟨s', hs', hs'now.trans hcur1now⟩
  obtain ⟨s', hs', hnow'⟩ := hloop 8 s 0#usize hinv rfl (by decide)
  exact ⟨s', hs', Effect.Interface.places_fail_due_arp_inv hinv hs', hnow'⟩

/-- `Link::pull` is total, preserves `PlacesLinkInv`, and satisfies `s'.now ≤ max s.now now`. -/
theorem places_pull_ok_inv_now (s : PLink) (now : U64) (hinv : PlacesLinkInv s) :
    ∃ p s',
      Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
        Effect.Places.placesMem s now = ok (p, s') ∧
      PlacesLinkInv s' ∧ s'.now.val ≤ max s.now.val now.val := by
  by_cases hq : LinkEffect.Quiet s now
  · exact ⟨.Nothing, s, Effect.Interface.places_pull_quiet s now hq, hinv, Nat.le_max_left _ _⟩
  · let adv := LinkEffect.advancedLink s now
    have hadv_inv : PlacesLinkInv adv := placesLinkInv_copy hinv
    have hadv_now : adv.now.val ≤ max s.now.val now.val := places_advancedNow_le s.now now
    obtain ⟨timed, htimed, htinv, htnow⟩ : ∃ timed,
        (if adv.now >= adv.due then discovery.Link.timers Effect.Places.placesMem adv adv.now else ok adv) = ok timed ∧
        PlacesLinkInv timed ∧ timed.now = adv.now := by
      by_cases hdue : adv.now >= adv.due
      · rw [ite_eq_left hdue]; exact places_timers_ok_inv_now adv adv.now hadv_inv
      · exact ⟨adv, by rw [ite_eq_right hdue], hadv_inv, rfl⟩
    obtain ⟨swept, hswept, hswinv, hswnow⟩ : ∃ swept,
        (if adv.now >= timed.arp_due then Link.fail_due_arp Effect.Places.placesMem timed adv.now else ok timed) = ok swept ∧
        PlacesLinkInv swept ∧ swept.now = timed.now := by
      by_cases harp : adv.now >= timed.arp_due
      · rw [ite_eq_left harp]; exact places_fail_due_arp_ok_inv_now timed adv.now htinv
      · exact ⟨timed, by rw [ite_eq_right harp], htinv, rfl⟩
    have hpasses : LinkEffect.Swept Effect.Places.placesMem s now timed swept := ⟨htimed, hswept⟩
    by_cases h0 : swept.owed_up_len = 0#usize
    · have hrun : Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
          Effect.Places.placesMem s now = ok (.Nothing, swept) := by
        rw [LinkEffect.pull_busy Effect.Places.placesMem hq]
        exact (LinkEffect.pull_owed_effect Effect.Places.placesMem s now .Nothing swept).mpr (.nothing hpasses h0)
      exact ⟨.Nothing, swept, hrun, hswinv, by rw [hswnow, htnow]; exact hadv_now⟩
    · have hpos : 0 < swept.owed_up_len.val := by
        have hne : swept.owed_up_len.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq h); omega
      have h32 : swept.owed_up.to_slice.length = 32 := by
        simp [Slice.length, Array.val_to_slice, swept.owed_up.property]
      obtain ⟨item, hitem, _⟩ := LinkStationSend.ok_of_spec
        (Slice.index_usize_spec swept.owed_up.to_slice swept.owed_up_start (by have := hswinv.owed_up_start_lt; omega))
      obtain ⟨start1, hstart1, hstart1lt⟩ := LinkLayerState.after_spec swept.owed_up_start 32#usize
        hswinv.owed_up_start_lt (by scalar_tac)
      obtain ⟨len1, _, hlen1v⟩ := Library.sub_ok swept.owed_up_len 1#usize (by scalar_tac)
      let out : PLink := { swept with owed_up_start := start1, owed_up_len := len1 }
      have hout_inv : PlacesLinkInv out :=
        { hswinv with
          owed_up_start_lt := by rw [hstart1lt]; exact Nat.mod_lt _ (by decide)
          owed_up_len_le := by have := hswinv.owed_up_len_le; change len1.val ≤ 32; scalar_tac }
      have hret : LinkEffect.retryAfterPop Effect.Places.placesMem swept out = ok out := by
        cases hmed : swept.medium with
        | Ip => exact LinkEffect.retryAfterPop_bare Effect.Places.placesMem hmed rfl
        | Ethernet =>
          rw [LinkEffect.retryAfterPop_ethernet Effect.Places.placesMem (before := swept) (popped := out) hmed rfl]
          by_cases hlim : swept.owed_up_len = swept.upward_notices
          · rw [ite_eq_left hlim, places_default_router_zero swept hswinv, Std.bind_ok, hswinv.router_told_zero]
            simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          · rw [ite_eq_right hlim]
      have hrun : Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
          Effect.Places.placesMem s now = ok (.Up (LinkLayerState.queuedNotice item), out) := by
        rw [LinkEffect.pull_busy Effect.Places.placesMem hq]
        exact (LinkEffect.pull_owed_effect Effect.Places.placesMem s now _ out).mpr
          (.up hpasses (LinkLayerState.array_as_ref_eq swept.owed_up) hitem
            (Effect.Interface.places_up_capacity_eq swept) hstart1 (by scalar_tac) hret)
      exact ⟨.Up (LinkLayerState.queuedNotice item), out, hrun, hout_inv,
        by change swept.now.val ≤ _; rw [hswnow, htnow]; exact hadv_now⟩

end RouterProofs.Top
