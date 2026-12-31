import RouterProofs.Top.GlueSettleInv
import LinkLayer.Effect.ForgetNeighbourHint
import LinkLayer.Effect.Resolve4
import LinkLayer.Effect.AskAt

/-! # ARP settling for `RouterLink` links

Proves `Link::fail_due_arp` preservation of `ExtraSettleInv` and shows that
`Link::request_header = ok (none, s')` with `owed_up_len = 0` settles `arp_due`
strictly past `ms`. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link
open RouterProofs.Effect.Interface (PlacesLinkInv)

open RouterProofs.Effect.Places (PLink)

set_option autoImplicit false

namespace RouterProofs.Top

/-- No pending ARP row is due to fail at millisecond `ms`. -/
def ArpFailQuiet (ms : Nat) (s : PLink) : Prop :=
  ∀ (now : U64), now.val = ms →
    ∀ j < 8, ∀ n, s.neighbours.val[j]? = some n →
      LinkEffect.isPending n.kept → n.sent = ARP_ATTEMPTS →
      LinkEffect.spacedNow n.asked now = true → ms < n.failed.until.val

/-- `Link::fail_due_arp_loop` never decreases `owed_up_len`, preserves `arp_sent_le`
and pending rows, and if `owed_up_len = 0` after the loop, no scanned row had
`pending ∧ sent = 3 ∧ spaced ∧ failed.until ≤ now`. -/
theorem places_fail_due_arp_loop_spec (now : U64) :
    ∀ (k : Nat) (s s' : PLink) (at_ : Usize),
      8 - at_.val = k → at_.val ≤ 8 →
      PlacesLinkInv s →
      (∀ j < 8, ∀ n, s.neighbours.val[j]? = some n → n.sent.val ≤ 3) →
      Link.fail_due_arp_loop Effect.Places.placesMem s now at_ = ok s' →
      s.owed_up_len.val ≤ s'.owed_up_len.val ∧
      (∀ j < 8, ∀ n, s'.neighbours.val[j]? = some n → n.sent.val ≤ 3) ∧
      (∀ j < 8, ∀ n, s'.neighbours.val[j]? = some n → LinkEffect.isPending n.kept →
        s.neighbours.val[j]? = some n) ∧
      (s'.owed_up_len.val = 0 →
        s' = s ∧
        ∀ j, at_.val ≤ j → j < 8 → ∀ n, s.neighbours.val[j]? = some n →
          LinkEffect.isPending n.kept → n.sent = ARP_ATTEMPTS →
          LinkEffect.spacedNow n.asked now = true → now.val < n.failed.until.val) := by
  intro k
  induction k with
  | zero =>
    intro s s' at_ hk hle _ hsent hrun
    have hnot : ¬ at_ < 8#usize := by scalar_tac
    rw [Link.fail_due_arp_loop.eq_1, Effect.Interface.places_neighbours_len_eq, Std.bind_ok,
      ite_eq_right hnot] at hrun
    obtain rfl := Library.ok_inj hrun
    exact ⟨Nat.le_refl _, hsent, fun _ _ _ h _ => h, fun _ => ⟨rfl, fun j hj1 hj2 => by omega⟩⟩
  | succ k ih =>
    intro s s' at_ hk hle hinv hsent hrun
    have hlt : at_ < 8#usize := by scalar_tac
    rw [Link.fail_due_arp_loop.eq_1, Effect.Interface.places_neighbours_len_eq, Std.bind_ok,
      ite_eq_left hlt] at hrun
    obtain ⟨rows, hrows, hrun⟩ := Library.bind_ok_inv hrun
    change Array.Insts.CoreConvertAsRefSlice.as_ref s.neighbours = ok rows at hrows
    rw [LinkLayerState.array_as_ref_eq] at hrows; obtain rfl := Library.ok_inj hrows
    obtain ⟨n, hn, hrun⟩ := Library.bind_ok_inv hrun
    have hlen8 : at_.val < s.neighbours.to_slice.length := by
      simp [Slice.length, Array.val_to_slice, s.neighbours.property]; omega
    obtain ⟨n', hn', hn'v⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec s.neighbours.to_slice at_ hlen8)
    obtain rfl := Library.ok_inj (hn.symm.trans hn')
    have hnget : s.neighbours.val[at_.val]? = some n := by
      have hl : at_.val < s.neighbours.val.length := by rw [s.neighbours.property]; omega
      rw [List.getElem?_eq_getElem hl]; simpa [Array.val_to_slice] using congrArg some hn'v.symm
    obtain ⟨waits, hwaits, hrun⟩ := Library.bind_ok_inv hrun
    rw [LinkEffect.pending_eq] at hwaits
    obtain rfl := Library.ok_inj hwaits
    obtain ⟨next, hstep, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨at1, hat1, hrun⟩ := Library.bind_ok_inv hrun
    have hat1v := Library.add_val hat1; have hone : (1#usize).val = 1 := rfl
    have hnext : PlacesLinkInv next ∧ s.owed_up_len.val ≤ next.owed_up_len.val ∧
        (∀ j < 8, ∀ r, next.neighbours.val[j]? = some r → r.sent.val ≤ 3) ∧
        (∀ j < 8, ∀ r, next.neighbours.val[j]? = some r → LinkEffect.isPending r.kept →
          s.neighbours.val[j]? = some r) ∧
        (next.owed_up_len.val = 0 →
          next = s ∧
          (LinkEffect.isPending n.kept → n.sent = ARP_ATTEMPTS →
            LinkEffect.spacedNow n.asked now = true → now.val < n.failed.until.val)) := by
      by_cases hpend : LinkEffect.isPending n.kept
      · rw [ite_eq_left hpend] at hstep
        by_cases h3 : n.sent = ARP_ATTEMPTS
        · rw [ite_eq_left h3] at hstep
          obtain ⟨due, hdue, hstep⟩ := Library.bind_ok_inv hstep
          rw [LinkEffect.spaced_eq] at hdue; obtain rfl := Library.ok_inj hdue
          by_cases hsp : LinkEffect.spacedNow n.asked now = true
          · rw [ite_eq_left hsp] at hstep
            by_cases hover : now ≥ n.failed.until
            · rw [ite_eq_left hover] at hstep
              obtain ⟨cap, hcap, hstep⟩ := Library.bind_ok_inv hstep
              rw [Effect.Interface.places_up_capacity_eq] at hcap
              obtain rfl := Library.ok_inj hcap
              obtain ⟨⟨went, queued⟩, hqu, hstep⟩ := Library.bind_ok_inv hstep
              simp only [Std.uncurry_apply_pair] at hstep
              have hqinv := Effect.Interface.places_queue_up_inv hinv (by decide) hqu
              have hqeff := (LinkEffect.queue_up_effect Effect.Places.placesMem s _ 32#usize went queued).mp hqu
              cases hqeff with
              | full hfull =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hstep
                obtain rfl := Library.ok_inj hstep
                have h32 : 32 ≤ s.owed_up_len.val := hfull
                exact ⟨hinv, Nat.le_refl _, hsent, fun _ _ _ h _ => h, fun h0 => by omega⟩
              | @queued _ _ _ _ _ _ hroom _ _ _ _ hcnt =>
                simp only [↓reduceIte] at hstep
                obtain ⟨⟨s1, back⟩, hmut, hstep⟩ := Library.bind_ok_inv hstep
                change Array.Insts.CoreConvertAsMutSlice.as_mut s.neighbours = ok (s1, back) at hmut
                rw [LinkLayerState.array_as_mut_eq] at hmut
                obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut
                simp only [Std.uncurry_apply_pair] at hstep
                obtain ⟨⟨row, put⟩, himut, hstep⟩ := Library.bind_ok_inv hstep
                simp only [Std.uncurry_apply_pair] at hstep
                obtain ⟨hold, _, hstep⟩ := Library.bind_ok_inv hstep
                obtain ⟨emp, hemp, hstep⟩ := Library.bind_ok_inv hstep
                rw [LinkEffect.emptied_eq] at hemp; obtain rfl := Library.ok_inj hemp
                obtain rfl := Library.ok_inj hstep
                obtain ⟨⟨_, put'⟩, himut', _, hputv⟩ :=
                  LinkStationSend.ok_of_spec (Slice.index_mut_usize_spec s.neighbours.to_slice at_ hlen8)
                have hpeq : put = put' := (Library.ok_pair_inj (himut.symm.trans himut')).2
                have hputval : (put (LinkEffect.emptiedRow { row with failed := { address := row.address, «until» := hold } })).val =
                    s.neighbours.val.set at_.val (LinkEffect.emptiedRow { row with failed := { address := row.address, «until» := hold } }) := by
                  rw [hpeq, hputv]; simp [Slice.set, Slice.setAtNat, Array.val_to_slice]
                have hbackval : (LinkLayerState.arrayMutBack s.neighbours
                    (put (LinkEffect.emptiedRow { row with failed := { address := row.address, «until» := hold } }))).val =
                    s.neighbours.val.set at_.val (LinkEffect.emptiedRow { row with failed := { address := row.address, «until» := hold } }) := by
                  rw [LinkLayerState.arrayMutBack_val _ _ (by rw [hputval, List.length_set]; exact s.neighbours.property), hputval]
                have hsent' : ∀ j < 8, ∀ r,
                    (LinkLayerState.arrayMutBack s.neighbours
                      (put (LinkEffect.emptiedRow { row with failed := { address := row.address, «until» := hold } }))).val[j]? = some r →
                    r.sent.val ≤ 3 := by
                  intro j hj r hget
                  rw [hbackval] at hget
                  by_cases hja : j = at_.val
                  · subst hja
                    rw [List.getElem?_set_self (by rw [s.neighbours.property]; omega)] at hget
                    obtain rfl := Option.some.inj hget
                    simp [LinkEffect.emptiedRow]
                  · rw [List.getElem?_set_ne (Ne.symm hja)] at hget
                    exact hsent j hj r hget
                have hpend' : ∀ j < 8, ∀ r,
                    (LinkLayerState.arrayMutBack s.neighbours
                      (put (LinkEffect.emptiedRow { row with failed := { address := row.address, «until» := hold } }))).val[j]? = some r →
                    LinkEffect.isPending r.kept → s.neighbours.val[j]? = some r := by
                  intro j hj r hget hp
                  rw [hbackval] at hget
                  by_cases hja : j = at_.val
                  · subst hja
                    rw [List.getElem?_set_self (by rw [s.neighbours.property]; omega)] at hget
                    obtain rfl := Option.some.inj hget
                    simp [LinkEffect.emptiedRow, LinkEffect.isPending] at hp
                  · rw [List.getElem?_set_ne (Ne.symm hja)] at hget; exact hget
                refine ⟨{ hqinv with device_mtu_min := hqinv.device_mtu_min }, by dsimp only; omega, hsent', hpend', fun h0 => by dsimp only at h0; omega⟩
            · rw [ite_eq_right hover] at hstep
              obtain rfl := Library.ok_inj hstep
              have hltf : now.val < n.failed.until.val := by scalar_tac
              exact ⟨hinv, Nat.le_refl _, hsent, fun _ _ _ h _ => h, fun _ => ⟨rfl, fun _ _ _ => hltf⟩⟩
          · rw [ite_eq_right hsp] at hstep
            obtain rfl := Library.ok_inj hstep
            exact ⟨hinv, Nat.le_refl _, hsent, fun _ _ _ h _ => h, fun _ => ⟨rfl, fun _ _ hc => absurd hc hsp⟩⟩
        · rw [ite_eq_right h3] at hstep
          obtain rfl := Library.ok_inj hstep
          exact ⟨hinv, Nat.le_refl _, hsent, fun _ _ _ h _ => h, fun _ => ⟨rfl, fun _ hc _ => absurd hc h3⟩⟩
      · rw [ite_eq_right hpend] at hstep
        obtain rfl := Library.ok_inj hstep
        exact ⟨hinv, Nat.le_refl _, hsent, fun _ _ _ h _ => h, fun _ => ⟨rfl, fun hc _ _ => absurd hc hpend⟩⟩
    obtain ⟨hge, hsent', hpend', hzero⟩ :=
      ih next s' at1 (by omega) (by omega) hnext.1 hnext.2.2.1 hrun
    refine ⟨Nat.le_trans hnext.2.1 hge, hsent', fun j hj r hget hp =>
      hnext.2.2.2.1 j hj r (hpend' j hj r hget hp) hp, fun h0 => ?_⟩
    have hn0 : next.owed_up_len.val = 0 := by omega
    obtain ⟨rfl, hcur⟩ := hnext.2.2.2.2 hn0
    obtain ⟨rfl, hrest⟩ := hzero h0
    refine ⟨rfl, fun j hj1 hj2 r hget => ?_⟩
    by_cases hja : j = at_.val
    · subst hja; rw [hnget] at hget; obtain rfl := Option.some.inj hget; exact hcur
    · exact hrest j (by omega) hj2 r hget

/-- `Link::fail_due_arp` never decreases `owed_up_len` and preserves `ExtraSettleInv`. -/
theorem places_fail_due_arp_extra_inv {s s' : PLink} {now : U64}
    (hinv : PlacesLinkInv s) (hextra : ExtraSettleInv s)
    (h : Link.fail_due_arp Effect.Places.placesMem s now = ok s') :
    ExtraSettleInv s' ∧ s.owed_up_len.val ≤ s'.owed_up_len.val := by
  have hfr := LinkEffect.fail_due_arp_frame Effect.Places.placesMem h
  obtain ⟨hge, hsent', hpend', _⟩ :=
    places_fail_due_arp_loop_spec now 8 s s' 0#usize rfl (by decide) hinv hextra.arp_sent_le h
  refine ⟨{
    enabled_yes := by rw [hfr]; exact hextra.enabled_yes
    solicit_at_max := by rw [hfr]; exact hextra.solicit_at_max
    dad_transmits_eq := by rw [hfr]; exact hextra.dad_transmits_eq
    arp_sent_le := hsent'
    hint_at_lt := by rw [hfr]; exact hextra.hint_at_lt
    cache_nodup := by rw [hfr]; exact hextra.cache_nodup
    own_dad_inv := by rw [hfr]; exact hextra.own_dad_inv
    cache_deadline_inv := by rw [hfr]; exact hextra.cache_deadline_inv
    ip_cache_empty := by rw [hfr]; exact hextra.ip_cache_empty
    own_dad_zero_deadline := by rw [hfr]; exact hextra.own_dad_zero_deadline
    due_le_dad := by rw [hfr]; exact hextra.due_le_dad
    due_le_cache := by rw [hfr]; exact hextra.due_le_cache
    due_le_ns := by rw [hfr]; exact hextra.due_le_ns
    due_le_ns_tentative := by rw [hfr]; exact hextra.due_le_ns_tentative
    arp_sent_want := fun j hj r hget hp => hextra.arp_sent_want j hj r (hpend' j hj r hget hp) hp
    arp_due_le_pending := fun haddr j hj r hget hp hw => by
      rw [hfr] at haddr ⊢
      exact hextra.arp_due_le_pending haddr j hj r (hpend' j hj r hget hp) hp hw
    now_lt_max := by rw [hfr]; exact hextra.now_lt_max
    reachable_pos := by rw [hfr]; exact hextra.reachable_pos
  }, hge⟩

/-- Under `ArpFailQuiet ms s`, `Link::fail_due_arp` at `now.val = ms` leaves `s` unchanged. -/
theorem places_fail_due_arp_noop_of_quiet {s s' : PLink} {now : U64} {ms : Nat}
    (hnow : now.val = ms) (hq : ArpFailQuiet ms s)
    (h : Link.fail_due_arp Effect.Places.placesMem s now = ok s') :
    s' = s := by
  have hloop : ∀ (k : Nat) (at_ : Usize), 8 - at_.val = k → at_.val ≤ 8 →
      Link.fail_due_arp_loop Effect.Places.placesMem s now at_ = ok s' → s' = s := by
    intro k; induction k with
    | zero =>
      intro at_ _ _ hrun
      rw [Link.fail_due_arp_loop.eq_1, Effect.Interface.places_neighbours_len_eq, Std.bind_ok,
        ite_eq_right (by scalar_tac)] at hrun
      exact (Library.ok_inj hrun).symm
    | succ k ih =>
      intro at_ _ _ hrun
      rw [Link.fail_due_arp_loop.eq_1, Effect.Interface.places_neighbours_len_eq, Std.bind_ok,
        ite_eq_left (by scalar_tac)] at hrun
      obtain ⟨rows, hrows, hrun⟩ := Library.bind_ok_inv hrun
      change Array.Insts.CoreConvertAsRefSlice.as_ref s.neighbours = ok rows at hrows
      rw [LinkLayerState.array_as_ref_eq] at hrows; obtain rfl := Library.ok_inj hrows
      obtain ⟨n, hn, hrun⟩ := Library.bind_ok_inv hrun
      have hlen8 : at_.val < s.neighbours.to_slice.length := by
        simp [Slice.length, Array.val_to_slice, s.neighbours.property]; omega
      obtain ⟨n', hn', hn'v⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec s.neighbours.to_slice at_ hlen8)
      obtain rfl := Library.ok_inj (hn.symm.trans hn')
      have hnget : s.neighbours.val[at_.val]? = some n := by
        rw [List.getElem?_eq_getElem (by rw [s.neighbours.property]; scalar_tac)]
        simpa [Array.val_to_slice] using congrArg some hn'v.symm
      obtain ⟨waits, hwaits, hrun⟩ := Library.bind_ok_inv hrun
      rw [LinkEffect.pending_eq] at hwaits; obtain rfl := Library.ok_inj hwaits
      obtain ⟨next, hstep, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨at1, hat1, hrun⟩ := Library.bind_ok_inv hrun
      have hat1v := Library.add_val hat1; have hone : (1#usize).val = 1 := rfl
      have hsame : next = s := by
        by_cases hpend : LinkEffect.isPending n.kept
        · rw [ite_eq_left hpend] at hstep
          by_cases h3 : n.sent = ARP_ATTEMPTS
          · rw [ite_eq_left h3] at hstep
            obtain ⟨due, hdue, hstep⟩ := Library.bind_ok_inv hstep
            rw [LinkEffect.spaced_eq] at hdue; obtain rfl := Library.ok_inj hdue
            by_cases hsp : LinkEffect.spacedNow n.asked now = true
            · rw [ite_eq_left hsp] at hstep
              have hltf := hq now hnow at_.val (by omega) n hnget hpend h3 hsp
              rw [ite_eq_right (by scalar_tac)] at hstep
              exact (Library.ok_inj hstep).symm
            · rw [ite_eq_right hsp] at hstep; exact (Library.ok_inj hstep).symm
          · rw [ite_eq_right h3] at hstep; exact (Library.ok_inj hstep).symm
        · rw [ite_eq_right hpend] at hstep; exact (Library.ok_inj hstep).symm
      rw [hsame] at hrun
      exact ih at1 (by omega) (by omega) hrun
  exact hloop 8 0#usize rfl (by decide) h

/-- `Link::next_arp` bounds `arp_due` against every pending `want = .Yes` neighbour when `addresses_len ≠ 0`. -/
theorem places_next_arp_le_pending {s : PLink} {d : U64}
    (haddr : s.addresses_len ≠ 0#usize)
    (h : Link.next_arp Effect.Places.placesMem s = ok d) :
    ∀ j < 8, ∀ n, s.neighbours.val[j]? = some n →
      LinkEffect.isPending n.kept → n.want = .Yes →
      d.val ≤ max (LinkEffect.readyTime n).val
        (if n.sent = ARP_ATTEMPTS then min n.failed.until.val (U64.max - 1) else 0) := by
  have hloop : ∀ (k : Nat) (due res : U64) (at_ : Usize),
      8 - at_.val = k → at_.val ≤ 8 →
      Link.next_arp_loop Effect.Places.placesMem s.medium s.receive_limit s.device_mtu
        s.address s.addresses s.addresses_len s.ipv4_broadcasts s.broadcasts_capacity
        s.broadcasts_len s.neighbours s.neighbours_used s.neighbour_hint s.keep_ms
        s.unreachable_ms s.nd s.owed s.owed_start s.owed_len s.owed_up s.owed_up_start
        s.owed_up_len s.upward_notices s.now s.due s.arp_due s.deferred s.last_deferral
        s.prior_deferral 8#usize due at_ = ok res →
      res.val ≤ due.val ∧
      ∀ j, at_.val ≤ j → j < 8 → ∀ n, s.neighbours.val[j]? = some n →
        LinkEffect.isPending n.kept → n.want = .Yes →
        res.val ≤ max (LinkEffect.readyTime n).val
          (if n.sent = ARP_ATTEMPTS then min n.failed.until.val (U64.max - 1) else 0) := by
    intro k; induction k with
    | zero =>
      intro due res at_ _ _ hrun
      rw [Link.next_arp_loop.eq_1, ite_eq_right (by scalar_tac)] at hrun
      obtain rfl := Library.ok_inj hrun
      exact ⟨Nat.le_refl _, fun j hj1 hj2 => by omega⟩
    | succ k ih =>
      intro due res at_ _ _ hrun
      rw [Link.next_arp_loop.eq_1, ite_eq_left (by scalar_tac)] at hrun
      obtain ⟨rows, hrows, hrun⟩ := Library.bind_ok_inv hrun
      change Array.Insts.CoreConvertAsRefSlice.as_ref s.neighbours = ok rows at hrows
      rw [LinkLayerState.array_as_ref_eq] at hrows; obtain rfl := Library.ok_inj hrows
      obtain ⟨n, hn, hrun⟩ := Library.bind_ok_inv hrun
      have hlen8 : at_.val < s.neighbours.to_slice.length := by
        simp [Slice.length, Array.val_to_slice, s.neighbours.property]; omega
      obtain ⟨n', hn', hn'v⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec s.neighbours.to_slice at_ hlen8)
      obtain rfl := Library.ok_inj (hn.symm.trans hn')
      have hnget : s.neighbours.val[at_.val]? = some n := by
        rw [List.getElem?_eq_getElem (by rw [s.neighbours.property]; scalar_tac)]
        simpa [Array.val_to_slice] using congrArg some hn'v.symm
      obtain ⟨b, hb, hrun⟩ := Library.bind_ok_inv hrun
      rw [LinkEffect.pending_eq] at hb; obtain rfl := Library.ok_inj hb
      obtain ⟨b1, hb1, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨due1, hdue1, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨at1, hat1, hrun⟩ := Library.bind_ok_inv hrun
      have hat1v := Library.add_val hat1; have hone : (1#usize).val = 1 := rfl
      have hd1 : due1.val ≤ due.val ∧
          (LinkEffect.isPending n.kept → n.want = .Yes →
            due1.val ≤ max (LinkEffect.readyTime n).val
              (if n.sent = ARP_ATTEMPTS then min n.failed.until.val (U64.max - 1) else 0)) := by
        by_cases hboth : (LinkEffect.isPending n.kept && b1) = true
        · rw [ite_eq_left hboth] at hdue1
          obtain ⟨ready, hready, hdue1⟩ := Library.bind_ok_inv hdue1
          have hreadyEq : ready = LinkEffect.readyTime n := by
            cases (LinkEffect.ready_at_effect Effect.Places.placesMem s at_ ready).mp hready with
            | ready hasRef hidx =>
              change Array.Insts.CoreConvertAsRefSlice.as_ref s.neighbours = ok _ at hasRef
              rw [LinkLayerState.array_as_ref_eq] at hasRef; obtain rfl := Library.ok_inj hasRef
              obtain rfl := Library.ok_inj (hn'.symm.trans hidx); rfl
          obtain ⟨ready1, hready1, hdue1⟩ := Library.bind_ok_inv hdue1
          obtain ⟨ready2, hready2, hdue1⟩ := Library.bind_ok_inv hdue1
          have hr2_le : ready2.val ≤ max (LinkEffect.readyTime n).val
              (if n.sent = ARP_ATTEMPTS then min n.failed.until.val (U64.max - 1) else 0) := by
            have hr2_min : ready2.val ≤ min ready1.val (U64.max - 1) := by
              have hmax : core.num.U64.MAX.val = U64.max := LinkLayerState.u64_max_val
              by_cases htop : ready1 = core.num.U64.MAX
              · rw [ite_eq_left htop, LinkEffect.max_sub_one] at hready2
                obtain rfl := Library.ok_inj hready2
                rw [LinkEffect.beforeNever_val, htop, hmax]; omega
              · rw [ite_eq_right htop] at hready2; obtain rfl := Library.ok_inj hready2
                have hne : ready1.val ≠ U64.max := fun h => htop (UScalar.eq_of_val_eq (by omega))
                have hle : ready1.val ≤ U64.max := by scalar_tac
                omega
            by_cases hc : ((n.sent = ARP_ATTEMPTS) && (n.failed.until > ready)) = true
            · rw [ite_eq_left hc] at hready1; obtain rfl := Library.ok_inj hready1
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
              rw [ite_eq_left hc.1]; omega
            · rw [ite_eq_right hc] at hready1; obtain rfl := Library.ok_inj hready1
              rw [hreadyEq] at hr2_min; omega
          by_cases hlt : ready2 < due
          · rw [ite_eq_left hlt] at hdue1; obtain rfl := Library.ok_inj hdue1
            exact ⟨by scalar_tac, fun _ _ => hr2_le⟩
          · rw [ite_eq_right hlt] at hdue1; obtain rfl := Library.ok_inj hdue1
            exact ⟨Nat.le_refl _, fun _ _ => by scalar_tac⟩
        · rw [ite_eq_right hboth] at hdue1; obtain rfl := Library.ok_inj hdue1
          refine ⟨Nat.le_refl _, fun hp hw => ?_⟩
          rw [hw] at hb1; obtain rfl := Library.ok_inj hb1
          exact absurd (by simp [hp]) hboth
      obtain ⟨hres_le, hrest⟩ := ih due1 res at1 (by omega) (by omega) hrun
      refine ⟨Nat.le_trans hres_le hd1.1, fun j hj1 hj2 r hget hp hw => ?_⟩
      by_cases hja : j = at_.val
      · subst hja; rw [hnget] at hget; obtain rfl := Option.some.inj hget
        exact Nat.le_trans hres_le (hd1.2 hp hw)
      · exact hrest j (by omega) hj2 r hget hp hw
  unfold Link.next_arp at h
  rw [ite_eq_right haddr, Effect.Interface.places_neighbours_len_eq, Std.bind_ok] at h
  intro j hj n hget hp hw
  exact (hloop 8 core.num.U64.MAX d 0#usize rfl (by decide) h).2 j (Nat.zero_le _) hj n hget hp hw

/-- `Link::rearm_arp` changes only `arp_due` and bounds it against every pending
`want = .Yes` neighbour when `addresses_len ≠ 0`. -/
theorem places_rearm_arp_le_pending {s s' : PLink}
    (h : Link.rearm_arp Effect.Places.placesMem s = ok s') :
    ∃ d, s' = { s with arp_due := d } ∧
      (s.addresses_len ≠ 0#usize →
        ∀ j < 8, ∀ n, s.neighbours.val[j]? = some n →
          LinkEffect.isPending n.kept → n.want = .Yes →
          d.val ≤ max (LinkEffect.readyTime n).val
            (if n.sent = ARP_ATTEMPTS then min n.failed.until.val (U64.max - 1) else 0)) := by
  unfold Link.rearm_arp at h
  obtain ⟨i, hnext, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  split at h
  · unfold Link.ask_at at h
    obtain ⟨at1, _, h⟩ := Library.bind_ok_inv h
    dsimp only at h
    split at h
    · rename_i hlt
      obtain rfl := Library.ok_inj h
      refine ⟨at1, rfl, fun haddr j hj n hget hp hw => Nat.le_trans ?_
        (places_next_arp_le_pending haddr hnext j hj n hget hp hw)⟩
      have hlt' : at1.val < i.val := hlt
      omega
    · obtain rfl := Library.ok_inj h
      exact ⟨i, rfl, fun haddr => places_next_arp_le_pending haddr hnext⟩
  · obtain rfl := Library.ok_inj h
    exact ⟨i, rfl, fun haddr => places_next_arp_le_pending haddr hnext⟩

/-- Under `ExtraSettleInv`, `ms < s.arp_due` with `addresses_len ≠ 0` and `s.now ≤ ms`
implies `ArpFailQuiet ms s`. -/
theorem arpFailQuiet_of_lt_arp_due {ms : Nat} {s : PLink}
    (hextra : ExtraSettleInv s) (hnow : s.now.val ≤ ms) (haddr : s.addresses_len ≠ 0#usize)
    (hlt : ms < s.arp_due.val) :
    ArpFailQuiet ms s := by
  intro now hnow_eq j hj n hget hpend h3 hsp
  have hwant : n.want = .Yes := hextra.arp_sent_want j hj n hget hpend
    (by rw [h3]; simp [LinkEffect.arp_attempts_eq])
  have hle := hextra.arp_due_le_pending haddr j hj n hget hpend hwant
  rw [ite_eq_left h3] at hle
  have hrt_le : (LinkEffect.readyTime n).val ≤ ms := by
    have hwe : when_elapsed n.asked now RETRY_MS = ok true := by
      have hs := LinkEffect.spaced_eq n.asked now
      unfold spaced at hs; rw [hsp] at hs; exact hs
    rw [LinkLayerState.when_elapsed_spec] at hwe
    obtain ⟨r', hr', hr'v⟩ := LinkLayerState.when_ready_at_spec n.asked RETRY_MS
    have hrEq : r' = LinkEffect.readyTime n :=
      Library.ok_inj (hr'.symm.trans (LinkLayerState.when_ready_at_eq n.asked RETRY_MS))
    rw [← hrEq]
    cases ha : n.asked with
    | Never => rw [ha] at hr'v; dsimp only at hr'v; omega
    | At f =>
      rw [ha] at hwe hr'v; dsimp only at hr'v
      have hel : f.val + RETRY_MS.val ≤ now.val := of_decide_eq_true (Library.ok_inj hwe)
      omega
  omega

/-- `Link::ask_at` sets `arp_due` to `min s.arp_due at_`. -/
theorem places_ask_at_due_le {s s' : PLink} {at_ : U64}
    (h : Link.ask_at Effect.Places.placesMem s at_ = ok s') :
    s'.arp_due.val ≤ s.arp_due.val ∧ s'.arp_due.val ≤ at_.val := by
  unfold Link.ask_at at h
  obtain ⟨r, hr, h⟩ := Library.bind_ok_inv h
  have hrv : r.val ≤ at_.val := by
    by_cases htop : at_ = core.num.U64.MAX
    · rw [ite_eq_left htop, LinkEffect.max_sub_one] at hr; obtain rfl := Library.ok_inj hr
      rw [LinkEffect.beforeNever_val, htop, LinkLayerState.u64_max_val]; omega
    · rw [ite_eq_right htop] at hr; obtain rfl := Library.ok_inj hr; exact Nat.le_refl _
  by_cases hlt : r < s.arp_due
  · rw [ite_eq_left hlt] at h; obtain rfl := Library.ok_inj h
    exact ⟨by scalar_tac, hrv⟩
  · rw [ite_eq_right hlt] at h; obtain rfl := Library.ok_inj h
    have hge : s.arp_due.val ≤ r.val := by scalar_tac
    exact ⟨Nat.le_refl _, Nat.le_trans hge hrv⟩

/-- `Link::request_header` preserves `ExtraSettleInv` on `RouterLink`. -/
theorem places_request_header_extra_inv {s s' : PLink}
    {hd : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (hinv : PlacesLinkInv s) (hextra : ExtraSettleInv s)
    (h : Link.request_header Effect.Places.placesMem s = ok (hd, s')) :
    ExtraSettleInv s' := by
  cases (LinkEffect.request_header_effect Effect.Places.placesMem s hd s').mp h with
  | early _ => exact hextra
  | @scanned s1 _ _ _ hfail hscan =>
    have hx1 := (places_fail_due_arp_extra_inv hinv hextra hfail).1
    cases hscan with
    | ready _ _ _ => exact hx1
    | @idle _ count next place _ _ _ hnext _ =>
      have harpdue : s1.addresses_len ≠ 0#usize →
          ∀ j < 8, ∀ n, s1.neighbours.val[j]? = some n →
          LinkEffect.isPending n.kept → n.want = .Yes →
          (LinkEffect.idleDue next s.now place count).val ≤ max s1.now.val (max (LinkEffect.readyTime n).val
            (if n.sent = ARP_ATTEMPTS then min n.failed.until.val (U64.max - 1) else 0)) := by
        intro haddr j hj n hget hp hw
        have hnp := places_next_arp_le_pending haddr hnext j hj n hget hp hw
        unfold LinkEffect.idleDue
        split
        · rename_i hcond
          have htop : next = core.num.U64.MAX := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond; exact hcond.1.1
          rw [LinkEffect.beforeNever_val]; rw [htop, LinkLayerState.u64_max_val] at hnp; omega
        · omega
      exact { hx1 with arp_due_le_pending := harpdue }

/-- `Link::forget_neighbour_hint` preserves `ExtraSettleInv`. -/
theorem places_forget_neighbour_hint_extra_inv {s s' : PLink} {at_ : Usize}
    (hextra : ExtraSettleInv s)
    (h : Link.forget_neighbour_hint Effect.Places.placesMem s at_ = ok s') :
    ExtraSettleInv s' := by
  rw [LinkEffect.forget_neighbour_hint_eq] at h
  obtain rfl := Library.ok_inj h
  unfold LinkEffect.forgottenHintLink LinkEffect.forgottenHint
  by_cases heq : s.neighbour_hint.at = at_
  · rw [ite_eq_left heq]; exact { hextra with hint_at_lt := hextra.hint_at_lt }
  · rw [ite_eq_right heq]; exact { hextra with enabled_yes := hextra.enabled_yes }

/-- After `fail_due_arp`, if room remained in `owed_up` (`s'.owed_up_len.val < 32`),
no pending ARP slot in `s'` is due to fail at `now`. -/
theorem places_fail_due_arp_no_expired {s s' : PLink} {now : U64}
    (hinv : PlacesLinkInv s)
    (h : Link.fail_due_arp Effect.Places.placesMem s now = ok s')
    (hroom : s'.owed_up_len.val < 32) :
    ∀ n ∈ s'.neighbours.val, LinkEffect.isPending n.kept → n.sent = ARP_ATTEMPTS →
      LinkEffect.spacedNow n.asked now = true → now.val < n.failed.until.val := by
  have hloop : ∀ (k : Nat) (a b : PLink) (at_ : Usize), 8 - at_.val = k → at_.val ≤ 8 →
      PlacesLinkInv a → Link.fail_due_arp_loop Effect.Places.placesMem a now at_ = ok b →
      a.owed_up_len.val ≤ b.owed_up_len.val ∧
      (∀ j < at_.val, b.neighbours.val[j]? = a.neighbours.val[j]?) ∧
      (b.owed_up_len.val < 32 →
        ∀ j, at_.val ≤ j → j < 8 → ∀ n, b.neighbours.val[j]? = some n →
          LinkEffect.isPending n.kept → n.sent = ARP_ATTEMPTS →
          LinkEffect.spacedNow n.asked now = true → now.val < n.failed.until.val) := by
    intro k; induction k with
    | zero =>
      intro a b at_ _ _ _ hr
      rw [Link.fail_due_arp_loop.eq_1, Effect.Interface.places_neighbours_len_eq, Std.bind_ok,
        ite_eq_right (by scalar_tac)] at hr
      obtain rfl := Library.ok_inj hr
      exact ⟨le_refl _, fun _ _ => rfl, fun _ j hj1 hj2 => by omega⟩
    | succ k ih =>
      intro a b at_ hk hle ha hr
      rw [Link.fail_due_arp_loop.eq_1, Effect.Interface.places_neighbours_len_eq, Std.bind_ok,
        ite_eq_left (by scalar_tac)] at hr
      obtain ⟨rows, hrows, hr⟩ := Library.bind_ok_inv hr
      change Array.Insts.CoreConvertAsRefSlice.as_ref a.neighbours = ok rows at hrows
      rw [LinkLayerState.array_as_ref_eq] at hrows; obtain rfl := Library.ok_inj hrows
      obtain ⟨n, hn, hr⟩ := Library.bind_ok_inv hr
      have hlen8 : at_.val < a.neighbours.to_slice.length := by
        simp [Slice.length, Array.val_to_slice, a.neighbours.property]; scalar_tac
      obtain ⟨n', hn', hn'v⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec a.neighbours.to_slice at_ hlen8)
      obtain rfl := Library.ok_inj (hn.symm.trans hn')
      have hnget : a.neighbours.val[at_.val]? = some n := by
        have hl : at_.val < a.neighbours.val.length := by rw [a.neighbours.property]; scalar_tac
        rw [List.getElem?_eq_getElem hl]; simpa [Array.val_to_slice] using congrArg some hn'v.symm
      obtain ⟨waits, hwaits, hr⟩ := Library.bind_ok_inv hr
      rw [LinkEffect.pending_eq] at hwaits; obtain rfl := Library.ok_inj hwaits
      obtain ⟨nxt, hstep, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨at1, hat1, hr⟩ := Library.bind_ok_inv hr
      have hat1v := Library.add_val hat1; have h1v : (1#usize).val = 1 := rfl
      have hnxt : PlacesLinkInv nxt ∧ a.owed_up_len.val ≤ nxt.owed_up_len.val ∧
          (∀ j < at_.val, nxt.neighbours.val[j]? = a.neighbours.val[j]?) ∧
          (nxt.owed_up_len.val < 32 → ∀ r, nxt.neighbours.val[at_.val]? = some r →
            LinkEffect.isPending r.kept → r.sent = ARP_ATTEMPTS →
            LinkEffect.spacedNow r.asked now = true → now.val < r.failed.until.val) := by
        by_cases hpend : LinkEffect.isPending n.kept
        · rw [ite_eq_left hpend] at hstep
          by_cases h3 : n.sent = ARP_ATTEMPTS
          · rw [ite_eq_left h3] at hstep
            obtain ⟨due, hdue, hstep⟩ := Library.bind_ok_inv hstep
            rw [LinkEffect.spaced_eq] at hdue; obtain rfl := Library.ok_inj hdue
            by_cases hsp : LinkEffect.spacedNow n.asked now = true
            · rw [ite_eq_left hsp] at hstep
              by_cases hover : now ≥ n.failed.until
              · rw [ite_eq_left hover] at hstep
                obtain ⟨cap, hcap, hstep⟩ := Library.bind_ok_inv hstep
                rw [Effect.Interface.places_up_capacity_eq] at hcap; obtain rfl := Library.ok_inj hcap
                obtain ⟨⟨went, queued⟩, hqu, hstep⟩ := Library.bind_ok_inv hstep
                simp only [Std.uncurry_apply_pair] at hstep
                have hqi := Effect.Interface.places_queue_up_inv ha (by decide) hqu
                cases (LinkEffect.queue_up_effect Effect.Places.placesMem a _ 32#usize went queued).mp hqu with
                | full hfull =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at hstep; obtain rfl := Library.ok_inj hstep
                  have h32 : 32 ≤ a.owed_up_len.val := hfull
                  exact ⟨ha, le_refl _, fun _ _ => rfl, fun hlt => by omega⟩
                | queued _ _ _ _ _ hcnt =>
                  simp only [↓reduceIte] at hstep
                  obtain ⟨⟨s1, back⟩, hmut, hstep⟩ := Library.bind_ok_inv hstep
                  change Array.Insts.CoreConvertAsMutSlice.as_mut a.neighbours = ok (s1, back) at hmut
                  rw [LinkLayerState.array_as_mut_eq] at hmut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut
                  simp only [Std.uncurry_apply_pair] at hstep
                  obtain ⟨⟨row, put⟩, himut, hstep⟩ := Library.bind_ok_inv hstep
                  simp only [Std.uncurry_apply_pair] at hstep
                  obtain ⟨hold, _, hstep⟩ := Library.bind_ok_inv hstep
                  obtain ⟨emp, hemp, hstep⟩ := Library.bind_ok_inv hstep
                  rw [LinkEffect.emptied_eq] at hemp; obtain rfl := Library.ok_inj hemp
                  obtain rfl := Library.ok_inj hstep
                  obtain ⟨⟨_, put'⟩, himut', _, hputv⟩ :=
                    LinkStationSend.ok_of_spec (Slice.index_mut_usize_spec a.neighbours.to_slice at_ hlen8)
                  have hpeq : put = put' := (Library.ok_pair_inj (himut.symm.trans himut')).2
                  have hputval : (put (LinkEffect.emptiedRow { row with failed := { address := row.address, «until» := hold } })).val =
                      a.neighbours.val.set at_.val (LinkEffect.emptiedRow { row with failed := { address := row.address, «until» := hold } }) := by
                    rw [hpeq, hputv]; simp [Slice.set, Slice.setAtNat, Array.val_to_slice]
                  have hbackval : (LinkLayerState.arrayMutBack a.neighbours
                      (put (LinkEffect.emptiedRow { row with failed := { address := row.address, «until» := hold } }))).val =
                      a.neighbours.val.set at_.val (LinkEffect.emptiedRow { row with failed := { address := row.address, «until» := hold } }) := by
                    rw [LinkLayerState.arrayMutBack_val _ _ (by rw [hputval, List.length_set]; exact a.neighbours.property), hputval]
                  refine ⟨{ hqi with device_mtu_min := hqi.device_mtu_min }, by dsimp only; omega,
                    fun j hj => by dsimp only; rw [hbackval, List.getElem?_set_ne (by omega)],
                    fun _ r hget hp => by
                      dsimp only at hget; rw [hbackval, List.getElem?_set_self (by rw [a.neighbours.property]; scalar_tac)] at hget
                      obtain rfl := Option.some.inj hget; simp [LinkEffect.emptiedRow, LinkEffect.isPending] at hp⟩
              · rw [ite_eq_right hover] at hstep; obtain rfl := Library.ok_inj hstep
                have hltf : now.val < n.failed.until.val := by scalar_tac
                exact ⟨ha, le_refl _, fun _ _ => rfl, fun _ r hget _ _ _ => by rw [hnget] at hget; obtain rfl := Option.some.inj hget; exact hltf⟩
            · rw [ite_eq_right hsp] at hstep; obtain rfl := Library.ok_inj hstep
              exact ⟨ha, le_refl _, fun _ _ => rfl, fun _ r hget _ _ hc => by rw [hnget] at hget; obtain rfl := Option.some.inj hget; exact absurd hc hsp⟩
          · rw [ite_eq_right h3] at hstep; obtain rfl := Library.ok_inj hstep
            exact ⟨ha, le_refl _, fun _ _ => rfl, fun _ r hget _ hc _ => by rw [hnget] at hget; obtain rfl := Option.some.inj hget; exact absurd hc h3⟩
        · rw [ite_eq_right hpend] at hstep; obtain rfl := Library.ok_inj hstep
          exact ⟨ha, le_refl _, fun _ _ => rfl, fun _ r hget hc _ _ => by rw [hnget] at hget; obtain rfl := Option.some.inj hget; exact absurd hc hpend⟩
      obtain ⟨hge, hpref, hrest⟩ := ih nxt b at1 (by scalar_tac) (by scalar_tac) hnxt.1 hr
      refine ⟨hnxt.2.1.trans hge, fun j hj => (hpref j (by omega)).trans (hnxt.2.2.1 j hj), fun hb j hj1 hj2 r hget => ?_⟩
      by_cases hja : j = at_.val
      · subst hja
        rw [hpref at_.val (by omega)] at hget
        exact hnxt.2.2.2 (by omega) r hget
      · exact hrest hb j (by omega) hj2 r hget
  obtain ⟨_, _, hall⟩ := hloop 8 s s' 0#usize rfl (by decide) hinv h
  intro n hn
  obtain ⟨j, hj, hgj⟩ := List.mem_iff_getElem.mp hn
  exact hall hroom j (Nat.zero_le _) (by rw [s'.neighbours.property] at hj; exact hj) n
    (by rw [List.getElem?_eq_getElem hj, hgj])

/-- `Link::resolve4` preserves `ExtraSettleInv`. -/
theorem places_resolve4_extra_inv {s s' : PLink} {now : U64} {address : U32}
    (hinv : PlacesLinkInv s) (hextra : ExtraSettleInv s)
    (h : Link.resolve4 Effect.Places.placesMem s now address = ok s') :
    ExtraSettleInv s' := by
  have hdue : ∀ {s0 : PLink}, LinkEffect.Resolve4Due Effect.Places.placesMem s now s0 → ExtraSettleInv s0 := fun due => by
    cases due with
    | skip _ => exact hextra
    | fail _ r => exact (places_fail_due_arp_extra_inv hinv hextra r).1
  cases (LinkEffect.resolve4_effect Effect.Places.placesMem s now address s').mp h with
  | group _ => exact hextra
  | failed _ _ due | unaddressed _ _ _ due | held _ _ _ _ _ _ _ due => exact hdue due
  | @full s0 _ _ _ _ next _ _ _ _ _ _ _ _ hnext hask due =>
    have hx0 := hdue due
    have hk := LinkEffect.ask_at_keeps_parts Effect.Places.placesMem hask
    have had := places_ask_at_due_le hask
    have hmid : ExtraSettleInv { s0 with arp_due := next } :=
      { hx0 with
        arp_due_le_pending := fun haddr j hj n hget hp hw =>
          Nat.le_trans (places_next_arp_le_pending (s := s0) haddr hnext j hj n hget hp hw) (Nat.le_max_right _ _) }
    exact extraSettleInv_copy hmid
      hk.nd_enabled hk.nd_solicit_at hk.nd_dad_transmits hk.neighbours hk.neighbour_hint
      hk.nd_cache hk.nd_own hk.nd_own_len hk.nd_retrans_ms hk.nd_reachable_ms hk.medium
      (by rw [hk.now]) (by rw [hk.due]) (by rw [hk.now]; exact hx0.now_lt_max) hk.addresses_len had.1
  | @taken s0 _ count at_ p _ _ _ _ _ _ htail due =>
    have hx0_due := hdue due
    cases htail with
    | noCredit _ _ _ _ => exact hx0_due
    | @write rows rowsMut before n back put used1 ready s1 _ hasRef hread _ _ hforg hasMut hwrite hready hask =>
      have hx0 : ExtraSettleInv { s0 with neighbours_used := LinkEffect.grownUsed s0.neighbours_used used1 } :=
        { hx0_due with enabled_yes := hx0_due.enabled_yes }
      have hx1 : ExtraSettleInv s1 :=
        places_forget_neighbour_hint_extra_inv hx0 hforg
      change Array.Insts.CoreConvertAsMutSlice.as_mut s1.neighbours = ok (rowsMut, back) at hasMut
      rw [LinkLayerState.array_as_mut_eq] at hasMut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hasMut
      have hplt : p.val < s1.neighbours.to_slice.length := by
        by_contra hge
        have hnone : s1.neighbours.val[p.val]? = none :=
          List.getElem?_eq_none (by simpa [Slice.length, Array.val_to_slice] using hge)
        simp only [Slice.index_mut_usize, Slice.index_usize] at hwrite
        simp [hnone] at hwrite
      obtain ⟨⟨n', put'⟩, hwr', hn'v, hput'v⟩ :=
        LinkStationSend.ok_of_spec (Slice.index_mut_usize_spec s1.neighbours.to_slice p hplt)
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hwrite.symm.trans hwr')
      have hn_sent : n.sent.val ≤ 3 := by
        have hlen : p.val < s1.neighbours.val.length := by simpa [Slice.length, Array.val_to_slice] using hplt
        have hget : s1.neighbours.val[p.val]? = some n := by
          rw [List.getElem?_eq_getElem hlen]; simpa [Array.val_to_slice] using congrArg some hn'v.symm
        exact hx1.arp_sent_le p.val (by rw [s1.neighbours.property] at hlen; scalar_tac) n hget
      let newRow := LinkEffect.lookupRow at_ count (LinkEffect.pendingAt at_ count before) address n
      have hnew_sent : newRow.sent.val ≤ 3 := by
        dsimp only [newRow]; unfold LinkEffect.lookupRow LinkEffect.roundRow LinkEffect.startRow
        split
        · split
          · simp [LinkEffect.emptiedRow]
          · exact hn_sent
        · scalar_tac
      have hputval : (put newRow).val = s1.neighbours.val.set p.val newRow := by
        rw [hput'v]; simp [Slice.set, Slice.setAtNat, Array.val_to_slice]
      have hback : (LinkLayerState.arrayMutBack s1.neighbours (put newRow)).val =
          s1.neighbours.val.set p.val newRow := by
        rw [LinkLayerState.arrayMutBack_val _ _ (by rw [hputval, List.length_set]; exact s1.neighbours.property), hputval]
      have hready_eq : ready = LinkEffect.readyTime newRow := by
        cases (LinkEffect.ready_at_effect Effect.Places.placesMem _ p ready).mp hready with
        | ready hasRef' hidx' =>
          change Array.Insts.CoreConvertAsRefSlice.as_ref (LinkLayerState.arrayMutBack s1.neighbours (put newRow)) = ok _ at hasRef'
          rw [LinkLayerState.array_as_ref_eq] at hasRef'; obtain rfl := Library.ok_inj hasRef'
          have hlen' : p.val < (LinkLayerState.arrayMutBack s1.neighbours (put newRow)).to_slice.length := by
            simp [Slice.length, Array.val_to_slice, hback]; simpa [Slice.length, Array.val_to_slice] using hplt
          obtain ⟨r', hr', hr'v⟩ := LinkStationSend.ok_of_spec
            (Slice.index_usize_spec (LinkLayerState.arrayMutBack s1.neighbours (put newRow)).to_slice p hlen')
          obtain rfl := Library.ok_inj (hr'.symm.trans hidx')
          have hr'eq : r' = newRow := by
            have hg : (LinkLayerState.arrayMutBack s1.neighbours (put newRow)).val[p.val]? = some r' := by
              rw [List.getElem?_eq_getElem (by simpa [Slice.length, Array.val_to_slice] using hlen')]
              simpa [Array.val_to_slice] using congrArg some hr'v.symm
            rw [hback, List.getElem?_set_self (by simpa [Slice.length, Array.val_to_slice] using hplt)] at hg
            exact (Option.some.inj hg).symm
          rw [hr'eq]
      have had := places_ask_at_due_le hask
      have hk := LinkEffect.ask_at_keeps_parts Effect.Places.placesMem hask
      exact {
        enabled_yes := by rw [hk.nd_enabled]; exact hx1.enabled_yes
        solicit_at_max := by rw [hk.nd_solicit_at]; exact hx1.solicit_at_max
        dad_transmits_eq := by rw [hk.nd_dad_transmits]; exact hx1.dad_transmits_eq
        arp_sent_le := by
          intro j hj r hget; rw [hk.neighbours, hback] at hget
          by_cases hjp : j = p.val
          · subst hjp; rw [List.getElem?_set_self (by simpa [Slice.length, Array.val_to_slice] using hplt)] at hget
            obtain rfl := Option.some.inj hget; exact hnew_sent
          · rw [List.getElem?_set_ne (Ne.symm hjp)] at hget; exact hx1.arp_sent_le j hj r hget
        hint_at_lt := by rw [hk.neighbour_hint]; exact hx1.hint_at_lt
        cache_nodup := by rw [hk.nd_cache]; exact hx1.cache_nodup
        own_dad_inv := by rw [hk.nd_own, hk.nd_own_len, hk.nd_dad_transmits, hk.nd_retrans_ms]; exact hx1.own_dad_inv
        cache_deadline_inv := by rw [hk.nd_cache, hk.nd_retrans_ms, hk.nd_reachable_ms]; exact hx1.cache_deadline_inv
        ip_cache_empty := by rw [hk.medium, hk.nd_cache]; exact hx1.ip_cache_empty
        own_dad_zero_deadline := by rw [hk.nd_own, hk.nd_own_len, hk.now]; exact hx1.own_dad_zero_deadline
        due_le_dad := by rw [hk.nd_own, hk.nd_own_len, hk.due]; exact hx1.due_le_dad
        due_le_cache := by rw [hk.nd_cache, hk.due]; exact hx1.due_le_cache
        due_le_ns := by
          intro hsrc
          rw [places_assigned_source_congr (n1 := s'.nd) (n2 := s1.nd) hk.nd_own hk.nd_own_len,
            places_has_tentative_congr (n1 := s'.nd) (n2 := s1.nd) hk.nd_own hk.nd_own_len] at hsrc
          rw [hk.nd_cache, hk.due, hk.nd_retrans_ms]; exact hx1.due_le_ns hsrc
        due_le_ns_tentative := by
          intro hasrc htent
          rw [places_assigned_source_congr (n1 := s'.nd) (n2 := s1.nd) hk.nd_own hk.nd_own_len] at hasrc
          rw [places_has_tentative_congr (n1 := s'.nd) (n2 := s1.nd) hk.nd_own hk.nd_own_len] at htent
          rw [hk.nd_cache, hk.due, hk.nd_retrans_ms]; exact hx1.due_le_ns_tentative hasrc htent
        arp_sent_want := by
          intro j hj r hget hp hpos; rw [hk.neighbours, hback] at hget
          by_cases hjp : j = p.val
          · subst hjp; rw [List.getElem?_set_self (by simpa [Slice.length, Array.val_to_slice] using hplt)] at hget
            obtain rfl := Option.some.inj hget; rfl
          · rw [List.getElem?_set_ne (Ne.symm hjp)] at hget; exact hx1.arp_sent_want j hj r hget hp hpos
        arp_due_le_pending := by
          intro haddr j hj r hget hp hw; rw [hk.neighbours, hback] at hget
          by_cases hjp : j = p.val
          · subst hjp; rw [List.getElem?_set_self (by simpa [Slice.length, Array.val_to_slice] using hplt)] at hget
            obtain rfl := Option.some.inj hget; rw [← hready_eq]
            exact Nat.le_trans had.2 (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
          · rw [List.getElem?_set_ne (Ne.symm hjp)] at hget
            rw [hk.addresses_len] at haddr; rw [hk.now]
            exact Nat.le_trans had.1 (hx1.arp_due_le_pending haddr j hj r hget hp hw)
        now_lt_max := by rw [hk.now]; exact hx1.now_lt_max
        reachable_pos := by rw [hk.nd_reachable_ms]; exact hx1.reachable_pos }

private theorem places_next_arp_loop_gt_aux (s : PLink) (ms : Nat)
    (hlt : ms < U64.max - 1)
    (hrow : ∀ j < 8, ∀ n, s.neighbours.val[j]? = some n →
      LinkEffect.isPending n.kept → n.want = .Yes →
      ms < min (LinkEffect.readyTime n).val (U64.max - 1) ∨
        (n.sent = ARP_ATTEMPTS ∧ ms < min n.failed.until.val (U64.max - 1))) :
    ∀ (k : Nat) (due res : U64) (at_ : Usize),
      8 - at_.val = k → at_.val ≤ 8 → ms < due.val →
      Link.next_arp_loop Effect.Places.placesMem s.medium s.receive_limit s.device_mtu
        s.address s.addresses s.addresses_len s.ipv4_broadcasts s.broadcasts_capacity
        s.broadcasts_len s.neighbours s.neighbours_used s.neighbour_hint s.keep_ms
        s.unreachable_ms s.nd s.owed s.owed_start s.owed_len s.owed_up s.owed_up_start
        s.owed_up_len s.upward_notices s.now s.due s.arp_due s.deferred s.last_deferral
        s.prior_deferral 8#usize due at_ = ok res →
      ms < res.val := by
  intro k
  induction k with
  | zero =>
    intro due res at_ hk hle hdue hrun
    have hnot : ¬ at_ < 8#usize := by scalar_tac
    rw [Link.next_arp_loop.eq_1, ite_eq_right hnot] at hrun
    obtain rfl := Library.ok_inj hrun
    exact hdue
  | succ k ih =>
    intro due res at_ hk hle hdue hrun
    have hlt8 : at_ < 8#usize := by scalar_tac
    rw [Link.next_arp_loop.eq_1, ite_eq_left hlt8] at hrun
    obtain ⟨rows, hrows, hrun⟩ := Library.bind_ok_inv hrun
    change Array.Insts.CoreConvertAsRefSlice.as_ref s.neighbours = ok rows at hrows
    rw [LinkLayerState.array_as_ref_eq] at hrows; obtain rfl := Library.ok_inj hrows
    obtain ⟨n, hn, hrun⟩ := Library.bind_ok_inv hrun
    have hlen8 : at_.val < s.neighbours.to_slice.length := by
      simp [Slice.length, Array.val_to_slice, s.neighbours.property]; omega
    obtain ⟨n', hn', hn'v⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec s.neighbours.to_slice at_ hlen8)
    obtain rfl := Library.ok_inj (hn.symm.trans hn')
    have hnget : s.neighbours.val[at_.val]? = some n := by
      have hl : at_.val < s.neighbours.val.length := by rw [s.neighbours.property]; omega
      rw [List.getElem?_eq_getElem hl]; simpa [Array.val_to_slice] using congrArg some hn'v.symm
    obtain ⟨b, hb, hrun⟩ := Library.bind_ok_inv hrun
    rw [LinkEffect.pending_eq] at hb; obtain rfl := Library.ok_inj hb
    obtain ⟨b1, hb1, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨due1, hdue1, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨at1, hat1, hrun⟩ := Library.bind_ok_inv hrun
    have hat1v := Library.add_val hat1; have hone : (1#usize).val = 1 := rfl
    have hdue1_gt : ms < due1.val := by
      by_cases hboth : (LinkEffect.isPending n.kept && b1) = true
      · rw [ite_eq_left hboth] at hdue1
        simp only [Bool.and_eq_true] at hboth
        have hwant : n.want = .Yes := by
          cases hw : n.want with
          | No => rw [hw] at hb1; obtain rfl := Library.ok_inj hb1; cases hboth.2
          | Yes => rfl
        obtain ⟨ready, hready, hdue1⟩ := Library.bind_ok_inv hdue1
        have hrr := (LinkEffect.ready_at_effect Effect.Places.placesMem s at_ ready).mp hready
        have hreadyEq : ready = LinkEffect.readyTime n := by
          cases hrr with
          | ready hasRef hidx =>
            change Array.Insts.CoreConvertAsRefSlice.as_ref s.neighbours = ok _ at hasRef
            rw [LinkLayerState.array_as_ref_eq] at hasRef
            obtain rfl := Library.ok_inj hasRef
            obtain rfl := Library.ok_inj (hn'.symm.trans hidx)
            rfl
        obtain ⟨ready1, hready1, hdue1⟩ := Library.bind_ok_inv hdue1
        obtain ⟨ready2, hready2, hdue1⟩ := Library.bind_ok_inv hdue1
        have hr1_gt : ms < min ready1.val (U64.max - 1) := by
          rcases hrow at_.val (by omega) n hnget hboth.1 hwant with hrt | ⟨h3, hfgt⟩
          · rw [← hreadyEq] at hrt
            split at hready1
            · rename_i hcond
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
              obtain rfl := Library.ok_inj hready1
              have : ready.val < n.failed.until.val := hcond.2
              omega
            · obtain rfl := Library.ok_inj hready1
              exact hrt
          · by_cases hgt : n.failed.until > ready
            · have hcond : ((n.sent = ARP_ATTEMPTS) && (n.failed.until > ready)) = true := by
                simp [h3, hgt]
              rw [ite_eq_left hcond] at hready1
              obtain rfl := Library.ok_inj hready1
              exact hfgt
            · have hcond : ¬ ((n.sent = ARP_ATTEMPTS) && (n.failed.until > ready)) = true := by
                simp [h3, hgt]
              rw [ite_eq_right hcond] at hready1
              obtain rfl := Library.ok_inj hready1
              have hle' : n.failed.until.val ≤ ready.val := by scalar_tac
              omega
        have hr2_gt : ms < ready2.val := by
          have hmax : core.num.U64.MAX.val = U64.max := LinkLayerState.u64_max_val
          by_cases htop : ready1 = core.num.U64.MAX
          · rw [ite_eq_left htop, LinkEffect.max_sub_one] at hready2
            obtain rfl := Library.ok_inj hready2
            rw [LinkEffect.beforeNever_val]; exact hlt
          · rw [ite_eq_right htop] at hready2
            obtain rfl := Library.ok_inj hready2
            omega
        split at hdue1 <;> obtain rfl := Library.ok_inj hdue1
        · exact hr2_gt
        · exact hdue
      · rw [ite_eq_right hboth] at hdue1
        obtain rfl := Library.ok_inj hdue1
        exact hdue
    exact ih due1 res at1 (by omega) (by omega) hdue1_gt hrun

/-- If `Link::request_header` returns `none` with `owed_up_len = 0` at `ms < U64.max - 1`,
then `ms < s'.arp_due.val`. -/
theorem places_request_header_none_arp_due_gt {s s' : PLink} {ms : Nat}
    (hinv : PlacesLinkInv s) (hextra : ExtraSettleInv s)
    (hnow : s.now.val = ms) (hlt : ms < U64.max - 1)
    (h : Link.request_header Effect.Places.placesMem s = ok (none, s'))
    (hup : s'.owed_up_len.val = 0) :
    ms < s'.arp_due.val := by
  cases (LinkEffect.request_header_effect Effect.Places.placesMem s none s').mp h with
  | early hbefore =>
    have : s.now.val < s.arp_due.val := hbefore
    omega
  | @scanned s1 _ _ _ hfail hscan =>
    have hfr_scan := hscan.frame
    have hup1 : s1.owed_up_len.val = 0 := by
      rw [hfr_scan] at hup; exact hup
    obtain ⟨_, _, _, hzero⟩ :=
      places_fail_due_arp_loop_spec s.now 8 s s1 0#usize rfl (by decide) hinv hextra.arp_sent_le hfail
    obtain ⟨hs1_eq, hno_fail⟩ := hzero hup1
    obtain rfl := hs1_eq.symm
    cases hscan with
    | @idle index count next place hwanted hlen hmiss hnext _ =>
      rw [Effect.Interface.places_neighbours_len_eq] at hlen
      obtain rfl := Library.ok_inj hlen
      subst hmiss
      have hidle_gt : ms < (LinkEffect.idleDue next s.now place 8#usize).val := by
        unfold LinkEffect.idleDue
        have hnotge : ¬ (s.now ≥ LinkEffect.beforeNever) := by
          intro hge
          have : LinkEffect.beforeNever.val ≤ s.now.val := hge
          rw [LinkEffect.beforeNever_val] at this
          omega
        have hnot_cond : ¬ ((((next = core.num.U64.MAX) && (s.now ≥ LinkEffect.beforeNever)) && (place = 8#usize)) = true) := by
          rw [decide_eq_false hnotge, Bool.and_false, Bool.false_and]; decide
        rw [ite_eq_right hnot_cond]
        unfold Link.next_arp at hnext
        by_cases haddr0 : s.addresses_len = 0#usize
        · rw [ite_eq_left haddr0] at hnext
          obtain rfl := Library.ok_inj hnext
          rw [LinkLayerState.u64_max_val]; omega
        · rw [ite_eq_right haddr0, Effect.Interface.places_neighbours_len_eq, Std.bind_ok] at hnext
          have hwrun := (LinkEffect.wanted_effect Effect.Places.placesMem s s.now 8#usize).mp hwanted
          have hall_skip : ∀ j : Usize, j.val < 8 →
              LinkEffect.WantedSkip Effect.Places.placesMem s s.now j := by
            cases hwrun with
            | unaddressed _ h0 => exact absurd h0 haddr0
            | scan hlen' _ hfirst =>
              rw [Effect.Interface.places_neighbours_len_eq] at hlen'
              obtain rfl := Library.ok_inj hlen'
              cases hfirst with
              | hit _ hbel _ hat =>
                cases hat
                exact absurd hbel (Nat.lt_irrefl _)
              | none hall =>
                intro j hj; exact hall j (Nat.zero_le _) (by scalar_tac)
          refine places_next_arp_loop_gt_aux s ms hlt ?_ 8 core.num.U64.MAX next 0#usize rfl (by decide)
            (by rw [LinkLayerState.u64_max_val]; omega) hnext
          intro j hj n hnget hpend hwant
          have hskip := hall_skip (UScalar.ofNatCore j (by scalar_tac)) hj
          cases hskip with
          | @skip _ n0 hasRef hidx hasks =>
            change Array.Insts.CoreConvertAsRefSlice.as_ref s.neighbours = ok _ at hasRef
            rw [LinkLayerState.array_as_ref_eq] at hasRef; obtain rfl := Library.ok_inj hasRef
            have hidx_eq : n = n0 := by
              have hlen8 : j < s.neighbours.to_slice.length := by
                simp [Slice.length, Array.val_to_slice, s.neighbours.property]; scalar_tac
              obtain ⟨m, hm, hmv⟩ := LinkStationSend.ok_of_spec
                (Slice.index_usize_spec s.neighbours.to_slice (UScalar.ofNatCore j (by scalar_tac)) hlen8)
              obtain rfl := Library.ok_inj (hidx.symm.trans hm)
              have : s.neighbours.val[j]? = some n0 := by
                have hlj : j < s.neighbours.val.length := by rw [s.neighbours.property]; scalar_tac
                rw [List.getElem?_eq_getElem hlj]; simpa [Array.val_to_slice] using congrArg some hmv.symm
              rw [hnget] at this; exact Option.some.inj this
            subst hidx_eq
            have hnot_asks : ¬ (LinkEffect.isPending n.kept ∧ n.want = .Yes ∧ n.sent.val < 3 ∧
                LinkEffect.spacedNow n.asked s.now = true) := by
              rw [← LinkEffect.asksNow_eq_true, hasks]; decide
            have hle3 := hextra.arp_sent_le j hj n hnget
            by_cases hsp : LinkEffect.spacedNow n.asked s.now = true
            · have hsent3 : n.sent = ARP_ATTEMPTS := by
                apply UScalar.eq_of_val_eq
                have h3v : ARP_ATTEMPTS.val = 3 := by simp [LinkEffect.arp_attempts_eq]
                have hge3 : ¬ n.sent.val < 3 := fun hlt3 => hnot_asks ⟨hpend, hwant, hlt3, hsp⟩
                omega
              have hltf := hno_fail j (Nat.zero_le _) hj n hnget hpend hsent3 hsp
              exact Or.inr ⟨hsent3, by omega⟩
            · left
              have hsp_f : LinkEffect.spacedNow n.asked s.now = false :=
                Bool.eq_false_iff.mpr hsp
              have hwe : when_elapsed n.asked s.now RETRY_MS = ok false := by
                have hs := LinkEffect.spaced_eq n.asked s.now
                unfold spaced at hs
                rw [hsp_f] at hs; exact hs
              have hwr : when_ready_at n.asked RETRY_MS = ok (LinkEffect.readyTime n) :=
                LinkLayerState.when_ready_at_eq n.asked RETRY_MS
              have := when_ready_at_gt_of_not_elapsed (by omega : s.now.val < U64.max - 1) hwe hwr
              omega
      exact hidle_gt

end RouterProofs.Top
