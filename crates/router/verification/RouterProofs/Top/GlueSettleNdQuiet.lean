import RouterProofs.Top.GlueSettleInv

/-! # ND6 settling when `nd_ready_len = 0` and ND6 timers are quiet

Proves `places_next_due_gt_of_nd_ready_zero`: when `nd_ready_len = 0` and
`NdTimersQuiet ms s` holds at `ms < U64.max - 1`, `discovery::Link::next_due`
is strictly past `ms`. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link
open RouterProofs.Effect.Interface (PlacesLinkInv)

open RouterProofs.Effect.Places (PLink)

set_option autoImplicit false

namespace RouterProofs.Top

private theorem places_ready_dad_loop_none (now : U64) (transmits : U32) (retrans : U64)
    (owned : Slice nd.Own) :
    ∀ (k : Nat) (at_ : Usize),
      owned.length - at_.val = k → at_.val ≤ owned.length →
      discovery.Link.ready_dad_loop now transmits retrans owned at_ = ok (Slice.len owned) →
      ∀ j, at_.val ≤ j → j < owned.length → ∀ o, owned.val[j]? = some o →
        o.state = .Tentative → o.refused = .Never →
        o.dad.sent.val < transmits.val →
        0 < o.dad.sent.val ∧ now.val < o.last.val + retrans.val := by
  intro k
  induction k with
  | zero =>
    intro at_ hk hle _ j hj1 hj2; omega
  | succ k ih =>
    intro at_ hk hle hrun j hj1 hj2 o hget hst href hlt_tr
    have hlt : at_ < Slice.len owned := by scalar_tac
    rw [discovery.Link.ready_dad_loop.eq_1, ite_eq_left hlt] at hrun
    obtain ⟨own, hown, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨own', hown', hown'v⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec owned at_ (by omega))
    obtain rfl := Library.ok_inj (hown.symm.trans hown')
    have hown_get : owned.val[at_.val]? = some own := by
      have hlj : at_.val < owned.val.length := by rw [← Slice.length]; omega
      rw [List.getElem?_eq_getElem hlj]; exact congrArg some hown'v.symm
    obtain ⟨b, hb, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨b1, hb1, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨b2, hb2, hrun⟩ := Library.bind_ok_inv hrun
    by_cases hcond : ((b2 && decide (own.dad.sent < transmits)) &&
        ((decide (own.dad.sent = 0#u32) || b) && b1)) = true
    · rw [ite_eq_left hcond] at hrun
      have heq : at_ = Slice.len owned := Library.ok_inj hrun
      have : at_.val = owned.length := by rw [← Slice.len_val, ← heq]
      omega
    · rw [ite_eq_right hcond] at hrun
      obtain ⟨at1, hat1, hrun⟩ := Library.bind_ok_inv hrun
      have hat1v := Library.add_val hat1; have hone : (1#usize).val = 1 := rfl
      by_cases hja : j = at_.val
      · subst hja
        rw [hown_get] at hget; obtain rfl := Option.some.inj hget
        rw [hst] at hb2; obtain rfl := Library.ok_inj hb2
        rw [href, LinkLayerState.when_elapsed_spec] at hb1; obtain rfl := Library.ok_inj hb1
        rw [LinkLayerState.elapsed_spec] at hb; obtain rfl := Library.ok_inj hb
        have htr : decide (own.dad.sent < transmits) = true := decide_eq_true hlt_tr
        simp only [htr, Bool.true_and, Bool.and_true, Bool.or_eq_true, decide_eq_true_eq, not_or] at hcond
        have hne0 : own.dad.sent.val ≠ 0 := fun hz => hcond.1 (UScalar.eq_of_val_eq hz)
        exact ⟨by omega, by omega⟩
      · exact ih at1 (by omega) (by omega) hrun j (by omega) hj2 o hget hst href hlt_tr

private theorem places_ready_ns_loop_none (s : PLink) (now : U64) :
    ∀ (k : Nat) (place : Usize),
      8 - place.val = k → place.val ≤ 8 →
      discovery.Link.ready_ns_loop Effect.Places.placesMem s.medium s.receive_limit s.device_mtu
        s.address s.addresses s.addresses_len s.ipv4_broadcasts s.broadcasts_capacity
        s.broadcasts_len s.neighbours s.neighbours_used s.neighbour_hint s.keep_ms
        s.unreachable_ms s.nd.own s.nd.own_len s.nd.cache s.nd.routers s.nd.base_reachable_ms
        s.nd.reachable_ms s.nd.retrans_ms s.nd.cur_hop_limit s.nd.link_mtu s.nd.dad_transmits
        s.nd.solicitations s.nd.solicit_at s.nd.random s.nd.nonces s.nd.generation
        s.nd.router_told s.nd.router_next s.nd.dests s.nd.enabled s.nd.enabled_at s.nd.rs_delay
        s.nd.last_rs s.nd.ns_unheld s.nd.dest_next s.owed s.owed_start s.owed_len s.owed_up
        s.owed_up_start s.owed_up_len s.upward_notices s.now s.due s.arp_due s.deferred
        s.last_deferral s.prior_deferral now 8#usize s.nd.cache.to_slice place = ok 8#usize →
      ∀ j, place.val ≤ j → j < 8 → ∀ n, s.nd.cache.val[j]? = some n →
        n.address ≠ 0#u128 → n.want_ns ≠ .Nothing →
        discovery.Link.ns_ready Effect.Places.placesMem s n.ns_spaced_from now = ok false := by
  intro k
  induction k with
  | zero =>
    intro place hk hle _ j hj1 hj2; omega
  | succ k ih =>
    intro place hk hle hrun j hj1 hj2 n hget hne hw
    have hlt : place < 8#usize := by scalar_tac
    rw [discovery.Link.ready_ns_loop.eq_1, ite_eq_left hlt] at hrun
    obtain ⟨row, hrow, hrun⟩ := Library.bind_ok_inv hrun
    have hlen8 : place.val < s.nd.cache.to_slice.length := by
      simp [Slice.length, Array.val_to_slice, s.nd.cache.property]; omega
    obtain ⟨row', hrow', hrow'v⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec s.nd.cache.to_slice place hlen8)
    obtain rfl := Library.ok_inj (hrow.symm.trans hrow')
    have hrow_get : s.nd.cache.val[place.val]? = some row := by
      have hl : place.val < s.nd.cache.val.length := by rw [s.nd.cache.property]; scalar_tac
      rw [List.getElem?_eq_getElem hl]; simpa [Array.val_to_slice] using congrArg some hrow'v.symm
    obtain ⟨b, hb, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨b1, hb1, hrun⟩ := Library.bind_ok_inv hrun
    by_cases hcond : (((row.address != 0#u128) && decide (¬ b = true)) && b1) = true
    · rw [ite_eq_left hcond] at hrun
      have heq : place = 8#usize := Library.ok_inj hrun
      have : place.val = (8#usize).val := congrArg UScalar.val heq
      scalar_tac
    · rw [ite_eq_right hcond] at hrun
      obtain ⟨pl1, hpl1, hrun⟩ := Library.bind_ok_inv hrun
      have hpl1v := Library.add_val hpl1; have hone : (1#usize).val = 1 := rfl
      by_cases hjp : j = place.val
      · subst hjp
        rw [hrow_get] at hget; obtain rfl := Option.some.inj hget
        have hbf : b = false := by
          cases hwn : row.want_ns <;> rw [hwn] at hb
          · exact absurd hwn hw
          · exact (Library.ok_inj hb).symm
          · exact (Library.ok_inj hb).symm
        subst hbf
        have hbne : (row.address != 0#u128) = true := bne_iff_ne.mpr hne
        have hb1f : b1 = false := by
          cases b1 with
          | false => rfl
          | true => simp [hbne] at hcond
        subst hb1f
        exact hb1
      · exact ih pl1 (by omega) (by omega) hrun j (by omega) hj2 n hget hne hw

private theorem places_next_due_loop0_gt (ms : Nat) (owned : Slice nd.Own)
    (hrow : ∀ j < owned.length, ∀ o, owned.val[j]? = some o → o.state = .Tentative → ms < o.deadline.val) :
    ∀ (k : Nat) (due res : U64) (at_ : Usize),
      owned.length - at_.val = k → at_.val ≤ owned.length → ms < due.val →
      discovery.Link.next_due_loop0 due owned at_ = ok res → ms < res.val := by
  intro k
  induction k with
  | zero =>
    intro due res at_ hk hle hdue hrun
    have hnot : ¬ at_ < Slice.len owned := by scalar_tac
    rw [discovery.Link.next_due_loop0.eq_1, ite_eq_right hnot] at hrun
    obtain rfl := Library.ok_inj hrun; exact hdue
  | succ k ih =>
    intro due res at_ hk hle hdue hrun
    have hlt : at_ < Slice.len owned := by scalar_tac
    rw [discovery.Link.next_due_loop0.eq_1, ite_eq_left hlt] at hrun
    obtain ⟨own, hown, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨own', hown', hown'v⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec owned at_ (by omega))
    obtain rfl := Library.ok_inj (hown.symm.trans hown')
    have hown_get : owned.val[at_.val]? = some own := by
      have hl : at_.val < owned.val.length := by rw [← Slice.length]; omega
      rw [List.getElem?_eq_getElem hl]; exact congrArg some hown'v.symm
    obtain ⟨b, hb, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨due1, hdue1, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨at1, hat1, hrun⟩ := Library.bind_ok_inv hrun
    have hat1v := Library.add_val hat1; have hone : (1#usize).val = 1 := rfl
    have hdue1_gt : ms < due1.val := by
      split at hdue1
      · rename_i hcond
        obtain rfl := Library.ok_inj hdue1
        have hbt : b = true := (Bool.and_eq_true _ _ |>.mp hcond).1
        have hst : own.state = .Tentative := by
          cases hs : own.state <;> rw [hs] at hb <;> obtain rfl := Library.ok_inj hb <;> simp at hbt ⊢
        exact hrow at_.val (by omega) own hown_get hst
      · obtain rfl := Library.ok_inj hdue1; exact hdue
    exact ih due1 res at1 (by omega) (by omega) hdue1_gt hrun

private theorem places_next_due_loop1_gt (s : PLink) (ms : Nat)
    (hdead : ∀ j < 8, ∀ n, s.nd.cache.val[j]? = some n → n.address ≠ 0#u128 → ms < n.deadline.val)
    (hns : ∀ j < 8, ∀ n, s.nd.cache.val[j]? = some n → n.address ≠ 0#u128 → n.want_ns ≠ .Nothing →
      ∀ r, discovery.Link.ns_due Effect.Places.placesMem s n = ok r → ms < r.val) :
    ∀ (k : Nat) (due res : U64) (place : Usize),
      8 - place.val = k → place.val ≤ 8 → ms < due.val →
      discovery.Link.next_due_loop1 Effect.Places.placesMem s.medium s.receive_limit s.device_mtu
        s.address s.addresses s.addresses_len s.ipv4_broadcasts s.broadcasts_capacity
        s.broadcasts_len s.neighbours s.neighbours_used s.neighbour_hint s.keep_ms
        s.unreachable_ms s.nd.own s.nd.own_len s.nd.cache s.nd.routers s.nd.base_reachable_ms
        s.nd.reachable_ms s.nd.retrans_ms s.nd.cur_hop_limit s.nd.link_mtu s.nd.dad_transmits
        s.nd.solicitations s.nd.solicit_at s.nd.random s.nd.nonces s.nd.generation
        s.nd.router_told s.nd.router_next s.nd.dests s.nd.enabled s.nd.enabled_at s.nd.rs_delay
        s.nd.last_rs s.nd.ns_unheld s.nd.dest_next s.owed s.owed_start s.owed_len s.owed_up
        s.owed_up_start s.owed_up_len s.upward_notices s.now s.due s.arp_due s.deferred
        s.last_deferral s.prior_deferral due s.nd.cache.to_slice place = ok res →
      ms < res.val := by
  have hclen : (Slice.len s.nd.cache.to_slice).val = 8 := by
    rw [Slice.len_val]; simp [Slice.length, Array.val_to_slice, s.nd.cache.property]
  intro k
  induction k with
  | zero =>
    intro due res place hk hle hdue hrun
    have hnot : ¬ place < Slice.len s.nd.cache.to_slice := by scalar_tac
    rw [discovery.Link.next_due_loop1.eq_1, ite_eq_right hnot] at hrun
    obtain rfl := Library.ok_inj hrun; exact hdue
  | succ k ih =>
    intro due res place hk hle hdue hrun
    have hlt : place < Slice.len s.nd.cache.to_slice := by scalar_tac
    rw [discovery.Link.next_due_loop1.eq_1, ite_eq_left hlt] at hrun
    obtain ⟨n, hn, hrun⟩ := Library.bind_ok_inv hrun
    have hlen8 : place.val < s.nd.cache.to_slice.length := by
      simp [Slice.length, Array.val_to_slice, s.nd.cache.property]; omega
    obtain ⟨n', hn', hn'v⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec s.nd.cache.to_slice place hlen8)
    obtain rfl := Library.ok_inj (hn.symm.trans hn')
    have hnget : s.nd.cache.val[place.val]? = some n := by
      have hl : place.val < s.nd.cache.val.length := by rw [s.nd.cache.property]; scalar_tac
      rw [List.getElem?_eq_getElem hl]; simpa [Array.val_to_slice] using congrArg some hn'v.symm
    obtain ⟨due1, hdue1, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨pl1, hpl1, hrun⟩ := Library.bind_ok_inv hrun
    have hpl1v := Library.add_val hpl1; have hone : (1#usize).val = 1 := rfl
    have hdue1_gt : ms < due1.val := by
      by_cases hne : n.address ≠ 0#u128
      · rw [ite_eq_left (bne_iff_ne.mpr hne)] at hdue1
        obtain ⟨due2, hdue2, hdue1⟩ := Library.bind_ok_inv hdue1
        have hdue2_gt : ms < due2.val := by
          split at hdue2 <;> obtain rfl := Library.ok_inj hdue2
          · exact hdead place.val (by omega) n hnget hne
          · exact hdue
        obtain ⟨⟨s2, b⟩, hsb, hdue1⟩ := Library.bind_ok_inv hdue1
        simp only [Std.uncurry_apply_pair] at hdue1
        cases hw : n.want_ns with
        | Nothing =>
          rw [hw] at hsb; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hsb
          simp only [↓reduceIte] at hdue1
          obtain rfl := Library.ok_inj hdue1; exact hdue2_gt
        | Multicast | Unicast =>
          rw [hw] at hsb; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hsb
          simp only [Bool.false_eq_true, ↓reduceIte] at hdue1
          obtain ⟨ready, hready, hdue1⟩ := Library.bind_ok_inv hdue1
          have hns_gt : ms < ready.val := by
            have hsame : { n with want_ns := n.want_ns } = n := rfl
            rw [← hw, hsame] at hready
            exact hns place.val (by omega) n hnget hne (by rw [hw]; simp) ready hready
          split at hdue1 <;> obtain rfl := Library.ok_inj hdue1
          · exact hns_gt
          · exact hdue2_gt
      · have h0 : n.address = 0#u128 := Classical.not_not.mp hne
        simp only [h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hdue1
        obtain rfl := Library.ok_inj hdue1; exact hdue
    exact ih due1 res pl1 (by omega) (by omega) hdue1_gt hrun

private theorem places_next_due_loop2_eq (s : PLink)
    (hinv : PlacesLinkInv s) :
    ∀ (k : Nat) (due : U64) (r : Usize),
      2 - r.val = k → r.val ≤ 2 →
      discovery.Link.next_due_loop2 due s.nd.routers.to_slice r = ok due := by
  have hrlen : (Slice.len s.nd.routers.to_slice).val = 2 := by
    rw [Slice.len_val]; simp [Slice.length, Array.val_to_slice, s.nd.routers.property]
  intro k
  induction k with
  | zero =>
    intro due r hk hle
    have hnot : ¬ r < Slice.len s.nd.routers.to_slice := by scalar_tac
    rw [discovery.Link.next_due_loop2.eq_1, ite_eq_right hnot]
  | succ k ih =>
    intro due r hk hle
    have hlt : r < Slice.len s.nd.routers.to_slice := by scalar_tac
    have hlen2 : r.val < s.nd.routers.to_slice.length := by
      simp [Slice.length, Array.val_to_slice, s.nd.routers.property]; omega
    obtain ⟨rt, hrt, hrtv⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec s.nd.routers.to_slice r hlen2)
    have hrt0 : rt.address = 0#u128 := by
      have hget := hinv.routers_empty r.val (by omega)
      have hidx : s.nd.routers.val[r.val]? = some rt := by
        have hl : r.val < s.nd.routers.val.length := by rw [s.nd.routers.property]; scalar_tac
        rw [List.getElem?_eq_getElem hl]; simpa [Array.val_to_slice] using congrArg some hrtv.symm
      rw [hidx] at hget; exact Option.some.inj hget
    obtain ⟨r1, hr1, hr1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := r) (y := 1#usize) (by scalar_tac))
    rw [discovery.Link.next_due_loop2.eq_1, ite_eq_left hlt, hrt, Std.bind_ok, hrt0]
    simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, hr1]
    exact ih due r1 (by scalar_tac) (by scalar_tac)

/-- If `nd_ready_len` is `0` at `now` (`now.val = ms < U64.max - 1`) and ND6 timers are quiet,
then `discovery::Link::next_due` is strictly past `ms`. -/
theorem places_next_due_gt_of_nd_ready_zero {s : PLink} {now due : U64} {len : Usize} {ms : Nat}
    (hinv : PlacesLinkInv s) (hextra : ExtraSettleInv s) (hquiet : NdTimersQuiet ms s)
    (hnow : now.val = ms) (hlt : ms < U64.max - 1)
    (hnd : discovery.Link.nd_ready_len Effect.Places.placesMem s now = ok len)
    (hlen : ¬ (len > 0#usize))
    (hnext : discovery.Link.next_due Effect.Places.placesMem s = ok due) :
    ms < due.val := by
  have hlen0 : len = 0#usize := UScalar.eq_of_val_eq (by scalar_tac)
  subst hlen0
  unfold discovery.Link.nd_ready_len at hnd
  obtain ⟨dad, hdad, hnd⟩ := Library.bind_ok_inv hnd
  have hdad_ge : ¬ dad < s.nd.own_len := by
    intro hlt_dad
    rw [ite_eq_left hlt_dad] at hnd
    obtain ⟨_, _, hnd⟩ := Library.bind_ok_inv hnd
    obtain ⟨_, _, hnd⟩ := Library.bind_ok_inv hnd
    obtain ⟨_, _, hnd⟩ := Library.bind_ok_inv hnd
    obtain ⟨i, _, hnd⟩ := Library.bind_ok_inv hnd
    have hadd := Library.add_val hnd
    have hhdr : HEADER.val = 14 := by simp [LinkEffect.header_eq]
    scalar_tac
  rw [ite_eq_right hdad_ge] at hnd
  obtain ⟨ns, hns, hnd⟩ := Library.bind_ok_inv hnd
  obtain ⟨clen, hclen, hnd⟩ := Library.bind_ok_inv hnd
  rw [Effect.Interface.places_cache_len_eq] at hclen
  obtain rfl := Library.ok_inj hclen
  have hns_ge : ¬ ns < 8#usize := by
    intro hlt_ns
    rw [ite_eq_left hlt_ns] at hnd
    obtain ⟨i2, hi2, hnd⟩ := Library.bind_ok_inv hnd
    obtain ⟨i3, hi3, hnd⟩ := Library.bind_ok_inv hnd
    have h2 := Library.add_val hi2
    have h3 := Library.add_val hi3
    have h4 := Library.add_val hnd
    have hhdr : HEADER.val = 14 := by simp [LinkEffect.header_eq]
    scalar_tac
  unfold discovery.Link.ready_dad at hdad
  simp only [lift, Std.bind_ok] at hdad
  obtain ⟨owned, howned, hdad_loop⟩ := Library.bind_ok_inv hdad
  obtain ⟨hown_len, hown_get⟩ := places_nd_owned_spec hinv.own_len_le howned
  have hdad_eq : dad = Slice.len owned := by
    have hle : dad.val ≤ owned.length := by
      have hbd : ∀ (k : Nat) (at_ res : Usize), owned.length - at_.val = k → at_.val ≤ owned.length →
          discovery.Link.ready_dad_loop now (core.convert.num.FromU32U8.from s.nd.dad_transmits)
            s.nd.retrans_ms owned at_ = ok res → res.val ≤ owned.length := by
        intro k; induction k with
        | zero =>
          intro at_ res _ hle' hr
          rw [discovery.Link.ready_dad_loop.eq_1, ite_eq_right (by scalar_tac)] at hr
          obtain rfl := Library.ok_inj hr; exact by scalar_tac
        | succ k ih =>
          intro at_ res _ hle' hr
          rw [discovery.Link.ready_dad_loop.eq_1, ite_eq_left (by scalar_tac)] at hr
          obtain ⟨_, _, hr⟩ := Library.bind_ok_inv hr
          obtain ⟨_, _, hr⟩ := Library.bind_ok_inv hr
          obtain ⟨_, _, hr⟩ := Library.bind_ok_inv hr
          obtain ⟨_, _, hr⟩ := Library.bind_ok_inv hr
          split at hr
          · obtain rfl := Library.ok_inj hr; omega
          · obtain ⟨at1, hat1, hr⟩ := Library.bind_ok_inv hr
            have hat1v := Library.add_val hat1; have hone : (1#usize).val = 1 := rfl
            exact ih at1 res (by omega) (by omega) hr
      exact hbd owned.length 0#usize dad (by scalar_tac) (by scalar_tac) hdad_loop
    apply UScalar.eq_of_val_eq
    have : ¬ dad.val < s.nd.own_len.val := hdad_ge
    rw [Slice.len_val]; omega
  rw [hdad_eq] at hdad_loop
  unfold discovery.Link.next_due at hnext
  rw [howned, Std.bind_ok] at hnext
  obtain ⟨due0, hdue0, hnext⟩ := Library.bind_ok_inv hnext
  obtain ⟨cache, hcache, hnext⟩ := Library.bind_ok_inv hnext
  change Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.cache = ok cache at hcache
  rw [LinkLayerState.array_as_ref_eq] at hcache; obtain rfl := Library.ok_inj hcache
  obtain ⟨due1, hdue1, hnext⟩ := Library.bind_ok_inv hnext
  obtain ⟨routers, hrouters, hnext⟩ := Library.bind_ok_inv hnext
  change Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.routers = ok routers at hrouters
  rw [LinkLayerState.array_as_ref_eq] at hrouters; obtain rfl := Library.ok_inj hrouters
  rw [places_next_due_loop2_eq s hinv 2 due1 0#usize rfl (by decide)] at hnext
  obtain rfl := Library.ok_inj hnext
  have htr_eq : core.convert.num.FromU32U8.from s.nd.dad_transmits = 1#u32 := by
    rw [hextra.dad_transmits_eq]; unfold nd.DUP_ADDR_DETECT_TRANSMITS; decide
  have htr_val : s.nd.dad_transmits.val = 1 := by
    rw [hextra.dad_transmits_eq]; unfold nd.DUP_ADDR_DETECT_TRANSMITS; decide
  have hdue0_gt : ms < due0.val := by
    refine places_next_due_loop0_gt ms owned ?_ owned.length s.nd.solicit_at due0 0#usize
      (by scalar_tac) (by scalar_tac) (by rw [hextra.solicit_at_max, LinkLayerState.u64_max_val]; omega) hdue0
    intro j hj o hget hst
    have hget' : s.nd.own.val[j]? = some o := by rw [← hown_get j (by omega)]; exact hget
    obtain ⟨href, hsent_le, hdl_eq⟩ := hextra.own_dad_inv j (by omega) o hget' hst
    by_cases hlt1 : o.dad.sent.val < 1
    · have hlt_tr : o.dad.sent.val < (core.convert.num.FromU32U8.from s.nd.dad_transmits).val := by
        rw [htr_eq]; exact hlt1
      have ⟨hpos, hlt_last⟩ :=
        places_ready_dad_loop_none now _ s.nd.retrans_ms owned owned.length 0#usize
          (by scalar_tac) (by scalar_tac) hdad_loop j (by scalar_tac) hj o hget hst href hlt_tr
      have := hdl_eq hpos
      omega
    · have hsent_eq : o.dad.sent.val = s.nd.dad_transmits.val := by omega
      have hpos : 0 < o.dad.sent.val := by omega
      have hdl := hdl_eq hpos
      rcases hquiet.dad_quiet j (by omega) o hget' hst with hgt | hne | hlt_last
      · exact hgt
      · exact absurd hsent_eq hne
      · omega
  refine places_next_due_loop1_gt s ms hquiet.cache_deadline_gt ?_ 8 due0 due1 0#usize
    rfl (by decide) hdue0_gt hdue1
  intro j hj n hnget hne hw r hns_due
  unfold discovery.Link.ns_due at hns_due
  obtain ⟨asrc, hasrc, hns_due1⟩ := Library.bind_ok_inv hns_due
  obtain ⟨htent, hhtent, hns_due2⟩ := Library.bind_ok_inv hns_due1
  by_cases hwait : (decide (asrc = 0#u128) && htent) = true
  · rw [ite_eq_left hwait] at hns_due2
    obtain ⟨ha0, rfl⟩ : asrc = 0#u128 ∧ htent = true := by simpa using hwait
    subst ha0
    obtain ⟨r0, hr0, hact⟩ := Library.bind_ok_inv hns_due2
    obtain ⟨r0', hr0', hr0'v⟩ := places_unsendable_tentative_at_spec s n
    obtain rfl := Library.ok_inj (hr0.symm.trans hr0')
    have hact_v := places_active_at_val hact
    rcases hquiet.cache_unsendable_tentative_quiet now hnow j hj n hnget hne hw hasrc hhtent with hns_f | hlt_b
    · unfold discovery.Link.ns_ready at hns_f
      obtain ⟨r1, hr1, hr1v⟩ := LinkLayerState.when_ready_at_spec n.ns_spaced_from s.nd.retrans_ms
      have hgt1 := when_ready_at_gt_of_not_elapsed (by omega) hns_f hr1
      unfold LinkLayerState.unsendableTentativeAt at hr0'v
      cases hsp : n.ns_spaced_from with
      | Never => rw [hsp, LinkLayerState.when_elapsed_spec] at hns_f; cases Library.ok_inj hns_f
      | At t0 => rw [hsp] at hr1v; simp only [hsp, LinkLayerState.whenReady] at hr0'v hr1v; omega
    · unfold LinkLayerState.unsendableTentativeAt at hr0'v; omega
  · rw [ite_eq_right hwait] at hns_due2
    obtain ⟨r0, hr0, hact⟩ := Library.bind_ok_inv hns_due2
    have hns_false : discovery.Link.ns_ready Effect.Places.placesMem s n.ns_spaced_from now = ok false := by
      by_cases ha0 : asrc = 0#u128
      · subst ha0
        have htf : htent = false := by
          cases htent with
          | false => rfl
          | true => simp at hwait
        subst htf
        exact hquiet.cache_unsendable_quiet now hnow j hj n hnget hne hw hasrc hhtent
      · unfold discovery.Link.ready_ns at hns
        rw [Effect.Interface.places_cache_len_eq, Std.bind_ok, hasrc, Std.bind_ok,
          ite_eq_right ha0] at hns
        obtain ⟨c, hc, hns⟩ := Library.bind_ok_inv hns
        change Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.cache = ok c at hc
        rw [LinkLayerState.array_as_ref_eq] at hc; obtain rfl := Library.ok_inj hc
        have hns8 : ns = 8#usize := by
          have hle : ns.val ≤ 8 := by
            have hbd : ∀ (k : Nat) (pl res : Usize), 8 - pl.val = k → pl.val ≤ 8 →
                discovery.Link.ready_ns_loop Effect.Places.placesMem s.medium s.receive_limit
                  s.device_mtu s.address s.addresses s.addresses_len s.ipv4_broadcasts
                  s.broadcasts_capacity s.broadcasts_len s.neighbours s.neighbours_used
                  s.neighbour_hint s.keep_ms s.unreachable_ms s.nd.own s.nd.own_len s.nd.cache
                  s.nd.routers s.nd.base_reachable_ms s.nd.reachable_ms s.nd.retrans_ms
                  s.nd.cur_hop_limit s.nd.link_mtu s.nd.dad_transmits s.nd.solicitations
                  s.nd.solicit_at s.nd.random s.nd.nonces s.nd.generation s.nd.router_told
                  s.nd.router_next s.nd.dests s.nd.enabled s.nd.enabled_at s.nd.rs_delay
                  s.nd.last_rs s.nd.ns_unheld s.nd.dest_next s.owed s.owed_start s.owed_len
                  s.owed_up s.owed_up_start s.owed_up_len s.upward_notices s.now s.due s.arp_due
                  s.deferred s.last_deferral s.prior_deferral now 8#usize s.nd.cache.to_slice pl =
                  ok res → res.val ≤ 8 := by
              intro k; induction k with
              | zero =>
                intro pl res _ _ hr
                rw [discovery.Link.ready_ns_loop.eq_1, ite_eq_right (by scalar_tac)] at hr
                obtain rfl := Library.ok_inj hr; decide
              | succ k ih =>
                intro pl res _ _ hr
                rw [discovery.Link.ready_ns_loop.eq_1, ite_eq_left (by scalar_tac)] at hr
                obtain ⟨_, _, hr⟩ := Library.bind_ok_inv hr
                obtain ⟨_, _, hr⟩ := Library.bind_ok_inv hr
                obtain ⟨_, _, hr⟩ := Library.bind_ok_inv hr
                split at hr
                · obtain rfl := Library.ok_inj hr; omega
                · obtain ⟨pl1, hpl1, hr⟩ := Library.bind_ok_inv hr
                  have hpl1v := Library.add_val hpl1; have hone : (1#usize).val = 1 := rfl
                  exact ih pl1 res (by omega) (by omega) hr
            exact hbd 8 0#usize ns rfl (by decide) hns
          apply UScalar.eq_of_val_eq
          have : ¬ ns.val < 8 := hns_ge
          scalar_tac
        rw [hns8] at hns
        exact places_ready_ns_loop_none s now 8 0#usize rfl (by decide) hns j (Nat.zero_le _) hj n hnget hne hw
    unfold discovery.Link.ns_ready at hns_false
    unfold discovery.Link.ns_ready_at at hr0
    have hgt := when_ready_at_gt_of_not_elapsed (by omega : now.val < U64.max - 1) hns_false hr0
    rw [places_active_at_val hact]
    omega

end RouterProofs.Top
