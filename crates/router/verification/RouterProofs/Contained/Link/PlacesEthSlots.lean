import RouterProofs.Contained.Link.PlacesCredit
import RouterProofs.Top.GluePlacesWant
import RouterProofs.Top.GlueSettleArp
import RouterProofs.Top.GlueSettlePrepare
import RouterProofs.Top.GlueSettlePresOps
import LinkLayer.Effect.PlaceFor
import LinkLayer.Lemmas.Nd.Core.WithDest.Dest

/-! # Slot lookup, eviction, and address-classification helpers for Ethernet `Link::want`

Provides clock, lookup-list, ARP slot lookup/eviction, group/multicast
classification, and `Link::resolving` helper lemmas imported by `PlacesEthWant`. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link RouterAccept
open RouterProofs.Effect.Places (PLink)
open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Contained.Link

/-! ## 1. Clock, lookup-list monotonicity, and ARP/ND slot helpers -/

theorem view_ms_lt_u64_max_sub_one {R : Type} (v : View R) : v.ms < U64.max - 1 := by
  unfold View.ms msOf
  have hlt : v.now.micros.val < 2 ^ 63 := v.now.micros.hBounds.2
  have hu : U64.max = 2 ^ 64 - 1 := LinkLayerState.u64_max_nat
  omega

theorem advancedNow_eq_of_le_ms {R : Type} {v : View R} {cur now : U64}
    (hle : cur.val ≤ v.ms) (hnow : now.val = v.ms) :
    (LinkEffect.advancedNow cur now).val = v.ms := by
  rw [LinkEffect.advancedNow_val]
  have hlt := view_ms_lt_u64_max_sub_one v
  omega

theorem placesLinkStateRel_lookups_filter_append {R : Type} {p : Nat} {set : PortSet}
    {v : View R} {l : PLink} {dropHop : Octets} (lk : Lookup)
    (h : PlacesLinkStateRel p set v l) (heth : l.medium = .Ethernet)
    (hno4 : ∀ n ∈ l.neighbours.val, (n.kept = .Wanted ∨ n.kept = .Unresolved) →
      (core.num.U32.to_be_bytes n.address).val ≠ dropHop)
    (hno6 : ∀ n ∈ l.nd.cache.val, n.address ≠ 0#u128 → n.failed = false →
      n.entry.reach = .Incomplete → (core.num.U128.to_be_bytes n.address).val ≠ dropHop) :
    PlacesLinkStateRel p set
      { v with lookups := v.lookups.filter (fun x => decide (x.hop ≠ (p, dropHop))) ++ [lk] } l :=
  { at_port := h.at_port
    inv := h.inv
    extra := h.extra
    bare_quiet := fun hip => by rw [heth] at hip; cases hip
    bare_no_lookups := fun hip => by rw [heth] at hip; cases hip
    coh := fun hm =>
      let hc := h.coh hm
      ⟨hc.hint_coherent, hc.neighbours_reaches, hc.broadcasts_valid, hc.nd_failed_not_stale⟩
    medium_eq := h.medium_eq
    mtu_eq := h.mtu_eq
    nd_mtu_eq := h.nd_mtu_eq
    v6_resolved_reaches := h.v6_resolved_reaches
    dest_reaches := h.dest_reaches
    own_inv := fun heth => placesOwnInv_of_ports_eq (h.own_inv heth) rfl
    untested_inv := fun heth => placesUntestedInv_of_view_eq (h.untested_inv heth) rfl rfl rfl rfl rfl
    owed_inv := h.owed_inv
    wanted_inv := fun hm =>
      let hw := h.wanted_inv hm
      ⟨hw.delay_wanted, hw.probe_wanted, hw.unicast_ns_probe, hw.cache_valid⟩
    asked_inv := fun hm =>
      let ha := h.asked_inv hm
      ⟨ha.spacing, ha.v4_backed, ha.v6_backed, ha.v4_asked_le_now, ha.v6_asked_le_now, ha.now_le_ms⟩
    lookup_inv := fun hm =>
      let hl := h.lookup_inv hm
      { v4_used_tail := hl.v4_used_tail
        v4_nb_nodup := hl.v4_nb_nodup
        v4_empty_asked := hl.v4_empty_asked
        v4_failed_le := hl.v4_failed_le
        v4_lookups := fun n hn hp =>
          let ⟨hw, hs, ha, hbh, hmc, lk0, hlk0, hhop, rest⟩ := hl.v4_lookups n hn hp
          ⟨hw, hs, ha, hbh, hmc, lk0,
            List.mem_append_left _ (List.mem_filter.mpr ⟨hlk0, decide_eq_true fun heq =>
              hno4 n hn hp (congrArg Prod.snd (hhop.symm.trans heq))⟩), hhop, rest⟩
        v6_lookups := fun n hn ha hf hr =>
          let ⟨hs, hn1, hn2, hmc, lk0, hlk0, hhop, rest⟩ := hl.v6_lookups n hn ha hf hr
          ⟨hs, hn1, hn2, hmc, lk0,
            List.mem_append_left _ (List.mem_filter.mpr ⟨hlk0, decide_eq_true fun heq =>
              hno6 n hn ha hf hr (congrArg Prod.snd (hhop.symm.trans heq))⟩), hhop, rest⟩ } }

private theorem neighbour_matches_eq (n : Neighbour) (addr : U32) :
    neighbour_matches n addr = ok (match n.kept with | .Empty => false | _ => decide (n.address = addr)) := by
  unfold neighbour_matches
  cases n.kept <;> simp

theorem places_place_of_spec {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {s : PLink} {addr : U32} {at_ : Usize}
    (h : PlacesLinkStateRel p set v s) (heth : s.medium = .Ethernet)
    (hpl : Link.place_of Effect.Places.placesMem s addr = ok at_) :
    at_.val ≤ 8 ∧
    (at_.val < 8 → ∃ n, s.neighbours.val[at_.val]? = some n ∧ n.kept ≠ .Empty ∧ n.address = addr) ∧
    (at_.val = 8 → ∀ j < 8, ∀ n, s.neighbours.val[j]? = some n → n.kept ≠ .Empty → n.address ≠ addr) := by
  have h8 : s.neighbours.to_slice.len = 8#usize :=
    UScalar.eq_of_val_eq (by simp [Slice.len, Array.val_to_slice, s.neighbours.property])
  have hloop0 : ∀ (k : Nat) (i : Usize), s.neighbours_used.val - i.val = k → i.val ≤ s.neighbours_used.val →
      Link.place_of_loop0 s.neighbours_used addr s.neighbours.to_slice i = ok at_ →
      at_.val ≤ 8 ∧
      (at_.val < 8 → ∃ n, s.neighbours.val[at_.val]? = some n ∧ n.kept ≠ .Empty ∧ n.address = addr) ∧
      (at_.val = 8 → ∀ j, i.val ≤ j → j < s.neighbours_used.val → ∀ n,
        s.neighbours.val[j]? = some n → n.kept ≠ .Empty → n.address ≠ addr) := by
    intro k; induction k with
    | zero =>
      intro i hk hle hr
      rw [Link.place_of_loop0.eq_1, ite_eq_right (by scalar_tac), h8] at hr
      obtain rfl := Library.ok_inj hr
      have : (8#usize).val = 8 := rfl
      exact ⟨by decide, fun hc => by omega, fun _ j h1 h2 => by omega⟩
    | succ k ih =>
      intro i hk hle hr
      have hlt : i < s.neighbours_used := by scalar_tac
      rw [Link.place_of_loop0.eq_1, ite_eq_left hlt] at hr
      obtain ⟨n, hn, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨_, hget⟩ := places_slice_get_eq s.neighbours hn
      obtain ⟨b, hb, hr⟩ := Library.bind_ok_inv hr
      rw [neighbour_matches_eq] at hb; obtain rfl := Library.ok_inj hb
      have hi8 : i.val < 8 := by have := h.inv.neighbours_used_le; omega
      have hbm : (match n.kept with | .Empty => false | _ => decide (n.address = addr)) = true ↔
          n.kept ≠ .Empty ∧ n.address = addr := by cases n.kept <;> simp
      by_cases hm : (match n.kept with | .Empty => false | _ => decide (n.address = addr)) = true
      · rw [ite_eq_left hm] at hr; obtain rfl := Library.ok_inj hr
        exact ⟨by omega, fun _ => ⟨n, hget, hbm.mp hm⟩, fun h8' => by omega⟩
      · rw [ite_eq_right hm] at hr
        obtain ⟨i1, hi1, hr⟩ := Library.bind_ok_inv hr
        have hi1v : i1.val = i.val + 1 := by rw [Library.add_val hi1]; rfl
        obtain ⟨hle', hlt', heq8⟩ := ih i1 (by omega) (by omega) hr
        refine ⟨hle', hlt', fun h8' j hj1 hj2 r hgr hrne hreq => ?_⟩
        by_cases hji : j = i.val
        · subst hji; rw [hget] at hgr; obtain rfl := Option.some.inj hgr; exact hm (hbm.mpr ⟨hrne, hreq⟩)
        · exact heq8 h8' j (by omega) hj2 r hgr hrne hreq
  have hloop1 : ∀ (k : Nat) (i : Usize), s.neighbours_used.val - i.val = k → i.val ≤ s.neighbours_used.val →
      Link.place_of_loop1 s.neighbours_used addr s.neighbours.to_slice i = ok at_ →
      at_.val ≤ 8 ∧
      (at_.val < 8 → ∃ n, s.neighbours.val[at_.val]? = some n ∧ n.kept ≠ .Empty ∧ n.address = addr) ∧
      (at_.val = 8 → ∀ j, i.val ≤ j → j < s.neighbours_used.val → ∀ n,
        s.neighbours.val[j]? = some n → n.kept ≠ .Empty → n.address ≠ addr) := by
    intro k; induction k with
    | zero =>
      intro i hk hle hr
      rw [Link.place_of_loop1.eq_1, ite_eq_right (by scalar_tac), h8] at hr
      obtain rfl := Library.ok_inj hr
      have : (8#usize).val = 8 := rfl
      exact ⟨by decide, fun hc => by omega, fun _ j h1 h2 => by omega⟩
    | succ k ih =>
      intro i hk hle hr
      have hlt : i < s.neighbours_used := by scalar_tac
      rw [Link.place_of_loop1.eq_1, ite_eq_left hlt] at hr
      obtain ⟨n, hn, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨_, hget⟩ := places_slice_get_eq s.neighbours hn
      obtain ⟨b, hb, hr⟩ := Library.bind_ok_inv hr
      rw [neighbour_matches_eq] at hb; obtain rfl := Library.ok_inj hb
      have hi8 : i.val < 8 := by have := h.inv.neighbours_used_le; omega
      have hbm : (match n.kept with | .Empty => false | _ => decide (n.address = addr)) = true ↔
          n.kept ≠ .Empty ∧ n.address = addr := by cases n.kept <;> simp
      by_cases hm : (match n.kept with | .Empty => false | _ => decide (n.address = addr)) = true
      · rw [ite_eq_left hm] at hr; obtain rfl := Library.ok_inj hr
        exact ⟨by omega, fun _ => ⟨n, hget, hbm.mp hm⟩, fun h8' => by omega⟩
      · rw [ite_eq_right hm] at hr
        obtain ⟨i1, hi1, hr⟩ := Library.bind_ok_inv hr
        have hi1v : i1.val = i.val + 1 := by rw [Library.add_val hi1]; rfl
        obtain ⟨hle', hlt', heq8⟩ := ih i1 (by omega) (by omega) hr
        refine ⟨hle', hlt', fun h8' j hj1 hj2 r hgr hrne hreq => ?_⟩
        by_cases hji : j = i.val
        · subst hji; rw [hget] at hgr; obtain rfl := Option.some.inj hgr; exact hm (hbm.mpr ⟨hrne, hreq⟩)
        · exact heq8 h8' j (by omega) hj2 r hgr hrne hreq
  have htail := (h.lookup_inv heth).v4_used_tail
  have hlift : (at_.val ≤ 8 ∧
      (at_.val < 8 → ∃ n, s.neighbours.val[at_.val]? = some n ∧ n.kept ≠ .Empty ∧ n.address = addr) ∧
      (at_.val = 8 → ∀ j, 0 ≤ j → j < s.neighbours_used.val → ∀ n,
        s.neighbours.val[j]? = some n → n.kept ≠ .Empty → n.address ≠ addr)) →
      at_.val ≤ 8 ∧
      (at_.val < 8 → ∃ n, s.neighbours.val[at_.val]? = some n ∧ n.kept ≠ .Empty ∧ n.address = addr) ∧
      (at_.val = 8 → ∀ j < 8, ∀ n, s.neighbours.val[j]? = some n → n.kept ≠ .Empty → n.address ≠ addr) := by
    rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun h8' j hj n hgn hne => ?_⟩
    by_cases hju : j < s.neighbours_used.val
    · exact h3 h8' j (Nat.zero_le _) hju n hgn hne
    · exact absurd (htail j (by omega) hj n hgn) hne
  unfold Link.place_of at hpl
  obtain ⟨sl, hsl, hpl⟩ := Library.bind_ok_inv hpl
  change Array.Insts.CoreConvertAsRefSlice.as_ref s.neighbours = ok sl at hsl
  rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
  by_cases hnz : s.neighbour_hint.until ≠ 0#u64
  · rw [ite_eq_left (bne_iff_ne.mpr hnz)] at hpl
    by_cases haddr : s.neighbour_hint.address = addr
    · rw [ite_eq_left haddr] at hpl; obtain rfl := Library.ok_inj hpl
      obtain ⟨n, hgn, hres, hna, _, _⟩ := (h.coh heth).hint_coherent hnz
      have hat8 : s.neighbour_hint.at.val < 8 := h.extra.hint_at_lt
      exact ⟨by omega, fun _ => ⟨n, hgn, by rw [hres]; simp, hna.trans haddr⟩, fun h8' => by omega⟩
    · rw [ite_eq_right haddr] at hpl
      exact hlift (hloop0 s.neighbours_used.val 0#usize (by simp) (Nat.zero_le _) hpl)
  · have h0 : s.neighbour_hint.until = 0#u64 := Classical.not_not.mp hnz
    simp only [h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hpl
    exact hlift (hloop1 s.neighbours_used.val 0#usize (by simp) (Nat.zero_le _) hpl)

theorem places_place_for_evict_spec {s : PLink} {now : U64} {origin : Origin} {slot : Usize} {n : Neighbour}
    (hpf : Link.place_for Effect.Places.placesMem s now origin = ok slot)
    (hslot : slot ≠ 8#usize) (hget : s.neighbours.val[slot.val]? = some n) :
    n.kept = .Empty ∨ (n.kept = .Resolved ∧ LinkEffect.spacedNow n.asked now = true) := by
  have h8 : s.neighbours.to_slice.len = 8#usize :=
    UScalar.eq_of_val_eq (by simp [Slice.len, Array.val_to_slice, s.neighbours.property])
  have hfree_spec : ∀ {k : Usize}, Link.free Effect.Places.placesMem s k now = ok true →
      ∀ r, s.neighbours.val[k.val]? = some r →
      r.kept = .Empty ∨ (r.kept = .Resolved ∧ LinkEffect.spacedNow r.asked now = true) := by
    intro k hf r hgr
    unfold Link.free at hf
    obtain ⟨bh, _, hf⟩ := Library.bind_ok_inv hf
    cases bh with
    | true => simp only [↓reduceIte] at hf; cases Library.ok_inj hf
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hf
      obtain ⟨sl, hsl, hf⟩ := Library.bind_ok_inv hf
      change Array.Insts.CoreConvertAsRefSlice.as_ref s.neighbours = ok sl at hsl
      rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
      obtain ⟨r', hr', hf⟩ := Library.bind_ok_inv hf
      obtain ⟨_, hgr'⟩ := places_slice_get_eq s.neighbours hr'
      rw [hgr] at hgr'; obtain rfl := Option.some.inj hgr'
      cases hk : r.kept with
      | Empty => exact Or.inl rfl
      | Wanted | Unresolved => rw [hk] at hf; cases Library.ok_inj hf
      | Resolved =>
        rw [hk] at hf; rw [LinkEffect.spaced_eq] at hf
        exact Or.inr ⟨rfl, Library.ok_inj hf⟩
  have hfe_spec : ∀ (k : Nat) (at_ res : Usize), 8 - at_.val = k → at_.val ≤ 8 →
      Link.first_empty_loop s.neighbours.to_slice at_ = ok res →
      res.val < 8 → ∀ r, s.neighbours.val[res.val]? = some r → r.kept = .Empty := by
    intro k; induction k with
    | zero =>
      intro at_ res _ _ hr hlt
      rw [Link.first_empty_loop.eq_1, h8, ite_eq_right (by scalar_tac)] at hr
      obtain rfl := Library.ok_inj hr; have : (8#usize).val = 8 := rfl; omega
    | succ k ih =>
      intro at_ res hk hle hr hlt r hgr
      rw [Link.first_empty_loop.eq_1, h8, ite_eq_left (by scalar_tac)] at hr
      obtain ⟨m, hm, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨_, hgm⟩ := places_slice_get_eq s.neighbours hm
      obtain ⟨b, hb, hr⟩ := Library.bind_ok_inv hr
      have hbeq : b = true ↔ m.kept = .Empty := by
        cases hmk : m.kept <;> rw [hmk] at hb <;> obtain rfl := Library.ok_inj hb <;> simp
      cases hbval : b with
      | true =>
        rw [hbval, ite_eq_left rfl] at hr; obtain rfl := Library.ok_inj hr
        rw [hgm] at hgr; obtain rfl := Option.some.inj hgr; exact hbeq.mp hbval
      | false =>
        rw [hbval, ite_eq_right Bool.false_ne_true] at hr
        obtain ⟨at1, hat1, hr⟩ := Library.bind_ok_inv hr
        have hat1v : at1.val = at_.val + 1 := by rw [Library.add_val hat1]; rfl
        exact ih at1 res (by omega) (by omega) hr hlt r hgr
  have hff_spec : ∀ (k : Nat) (at_ res : Usize), 8 - at_.val = k → at_.val ≤ 8 →
      Link.first_free_loop Effect.Places.placesMem s now 8#usize at_ = ok res →
      res.val < 8 → Link.free Effect.Places.placesMem s res now = ok true := by
    intro k; induction k with
    | zero =>
      intro at_ res _ _ hr hlt
      rw [Link.first_free_loop.eq_1, ite_eq_right (by scalar_tac)] at hr
      obtain rfl := Library.ok_inj hr; have : (8#usize).val = 8 := rfl; omega
    | succ k ih =>
      intro at_ res hk hle hr hlt
      rw [Link.first_free_loop.eq_1, ite_eq_left (by scalar_tac)] at hr
      obtain ⟨b, hb, hr⟩ := Library.bind_ok_inv hr
      cases b with
      | true => rw [ite_eq_left rfl] at hr; obtain rfl := Library.ok_inj hr; exact hb
      | false =>
        rw [ite_eq_right Bool.false_ne_true] at hr
        obtain ⟨at1, hat1, hr⟩ := Library.bind_ok_inv hr
        have hat1v : at1.val = at_.val + 1 := by rw [Library.add_val hat1]; rfl
        exact ih at1 res (by omega) (by omega) hr hlt
  have hold_spec : ∀ {o : Origin} {res : Usize},
      Link.oldest_of Effect.Places.placesMem s now o = ok res → res ≠ 8#usize →
      ∀ r, s.neighbours.val[res.val]? = some r →
      r.kept = .Resolved ∧ LinkEffect.spacedNow r.asked now = true := by
    intro o res ho hne r hgr
    cases (LinkEffect.oldest_of_effect Effect.Places.placesMem s now o res).mp ho with
    | @scan rows last hasRef hfold =>
      change Array.Insts.CoreConvertAsRefSlice.as_ref s.neighbours = ok rows at hasRef
      rw [LinkLayerState.array_as_ref_eq] at hasRef; obtain rfl := Library.ok_inj hasRef
      rw [h8] at hfold
      have hinv : ∀ {i : Usize} {acc fin : Usize × U64},
          Loop.LoopFold 8#usize (LinkEffect.OldestStep s.neighbours.to_slice now o 8#usize) i acc fin →
          (acc.1 = 8#usize ∨ ∃ m, s.neighbours.val[acc.1.val]? = some m ∧ m.kept = .Resolved ∧ LinkEffect.spacedNow m.asked now = true) →
          (fin.1 = 8#usize ∨ ∃ m, s.neighbours.val[fin.1.val]? = some m ∧ m.kept = .Resolved ∧ LinkEffect.spacedNow m.asked now = true) := by
        intro i acc fin hf
        induction hf with
        | done _ => exact id
        | step _ hst _ _ ih =>
          intro hacc; apply ih
          cases hst with
          | keep _ _ => exact hacc
          | take hread hrep =>
            obtain ⟨_, hgm⟩ := places_slice_get_eq s.neighbours hread
            have hgw := LinkEffect.givesWay_true (Bool.and_eq_true _ _ |>.mp hrep).1
            exact Or.inr ⟨_, hgm, hgw.resolved, hgw.spaced⟩
      rcases hinv hfold (Or.inl rfl) with h8' | ⟨m, hgm, hres, hsp⟩
      · exact absurd h8' hne
      · rw [hgr] at hgm; obtain rfl := Option.some.inj hgm; exact ⟨hres, hsp⟩
  cases (LinkEffect.place_for_effect Effect.Places.placesMem s now origin slot).mp hpf with
  | free hlen hfr hin =>
    rw [Effect.Interface.places_neighbours_len_eq] at hlen; obtain rfl := Library.ok_inj hlen
    unfold Link.free_place at hfr
    obtain ⟨emp, hemp, hfr⟩ := Library.bind_ok_inv hfr
    obtain ⟨_, hlen', hfr⟩ := Library.bind_ok_inv hfr
    rw [Effect.Interface.places_neighbours_len_eq] at hlen'; obtain rfl := Library.ok_inj hlen'
    by_cases he : emp < 8#usize
    · rw [ite_eq_left he] at hfr; obtain rfl := Library.ok_inj hfr
      unfold Link.first_empty at hemp
      obtain ⟨sl, hsl, hemp⟩ := Library.bind_ok_inv hemp
      change Array.Insts.CoreConvertAsRefSlice.as_ref s.neighbours = ok sl at hsl
      rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
      exact Or.inl (hfe_spec 8 0#usize emp rfl (by decide) hemp he n hget)
    · rw [ite_eq_right he] at hfr
      unfold Link.first_free at hfr
      obtain ⟨_, hlen'', hfr⟩ := Library.bind_ok_inv hfr
      rw [Effect.Interface.places_neighbours_len_eq] at hlen''; obtain rfl := Library.ok_inj hlen''
      exact hfree_spec (hff_spec 8 0#usize slot rfl (by decide) hfr hin) n hget
  | peer hlen _ _ hold _ =>
    rw [Effect.Interface.places_neighbours_len_eq] at hlen; obtain rfl := Library.ok_inj hlen
    exact Or.inr (hold_spec hold hslot n hget)
  | ours hlen _ _ _ _ _ hown =>
    rw [Effect.Interface.places_neighbours_len_eq] at hlen; obtain rfl := Library.ok_inj hlen
    exact Or.inr (hold_spec hown hslot n hget)

theorem places_arp_group4_false {s : PLink} {addr : U32}
    (hg : Link.arp_group4 Effect.Places.placesMem s addr = ok false)
    (hll : addr ≠ LINK_LOCAL_BROADCAST) :
    Link.broadcast_hop4 Effect.Places.placesMem s addr = ok false ∧
    ((core.num.U32.to_be_bytes addr).val.getD 0 0#u8).val / 16 ≠ 14 := by
  unfold Link.arp_group4 at hg
  obtain ⟨sh, hsh, hg⟩ := Library.bind_ok_inv hg
  by_cases h14 : sh = 14#u32
  · rw [ite_eq_left h14] at hg; cases Library.ok_inj hg
  · rw [ite_eq_right h14] at hg
    refine ⟨by unfold Link.broadcast_hop4; rw [ite_eq_right hll]; exact hg, ?_⟩
    have hshv : sh.val = addr.val / 2 ^ 28 := by
      have hspec := U32.ShiftRight_IScalar_spec (x := addr) (y := 28#i32) (by decide) (by decide)
      obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec hspec
      obtain rfl := Library.ok_inj (hsh.symm.trans hr)
      rw [hrv.1]; simp [Nat.shiftRight_eq_div_pow]
    have hbe : Wire.beNat (core.num.U32.to_be_bytes addr).val = addr.val := by
      have h := CodecMeaning.u32_from_be_bytes (core.num.U32.to_be_bytes addr)
      rw [AddressOctets.u32_from_to] at h; exact h.symm
    match hb : (core.num.U32.to_be_bytes addr).val, (core.num.U32.to_be_bytes addr).property with
    | [b0, b1, b2, b3], _ =>
      rw [hb] at hbe
      simp only [Wire.beNat, List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add] at hbe
      have h0 : b0.val < 256 := b0.hBounds; have h1 : b1.val < 256 := b1.hBounds
      have h2 : b2.val < 256 := b2.hBounds; have h3 : b3.val < 256 := b3.hBounds
      have hne14 : sh.val ≠ 14 := fun h => h14 (UScalar.eq_of_val_eq h)
      simp only [List.getD_cons_zero]
      omega

theorem places_u128_is_multicast_false {addr : U128}
    (hm : nd.is_multicast addr = ok false) :
    (core.num.U128.to_be_bytes addr).val.getD 0 0#u8 ≠ 255#u8 := by
  obtain ⟨hrun, _⟩ := LinkLayerNdCore.is_multicast_spec addr
  have hne : addr.val / 2 ^ 120 ≠ 255 :=
    of_decide_eq_false (Library.ok_inj (hrun.symm.trans hm))
  have hbe : (core.num.U128.to_be_bytes addr).val = Wire.beBytes 16 addr.val :=
    CodecMeaning.u128_to_be_bytes addr
  intro h255
  rw [hbe] at h255
  have hbyte0 : ((Wire.beBytes 16 addr.val).getD 0 0#u8).val = (addr.val / 2 ^ 120) % 256 := by
    simp [Wire.beBytes, Wire.byte]; exact BitVec.toNat_ofNat _ 8
  have hlt : addr.val < 2 ^ 128 := addr.hBounds
  have h255v : ((Wire.beBytes 16 addr.val).getD 0 0#u8).val = 255 := congrArg UScalar.val h255
  omega

theorem places_held_false_imp {s : PLink} {at_ : Usize} {now : U64} {n : Neighbour}
    (hget : s.neighbours.val[at_.val]? = some n)
    (hh : Link.held Effect.Places.placesMem s at_ now = ok false) :
    n.kept = .Resolved → n.until.val ≤ now.val := by
  intro hres
  have hatlt : at_.val < 8 := by
    by_contra hge
    have hnone : s.neighbours.val[at_.val]? = none :=
      List.getElem?_eq_none (by rw [s.neighbours.property]; scalar_tac)
    rw [hnone] at hget; cases hget
  unfold Link.held at hh
  obtain ⟨sl, hsl, hh⟩ := Library.bind_ok_inv hh
  change Array.Insts.CoreConvertAsRefSlice.as_ref s.neighbours = ok sl at hsl
  rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
  dsimp only at hh
  have h8 : s.neighbours.to_slice.len = 8#usize :=
    UScalar.eq_of_val_eq (by simp [Slice.len, Array.val_to_slice, s.neighbours.property])
  rw [h8, ite_eq_right (by scalar_tac)] at hh
  obtain ⟨r, hr, hh⟩ := Library.bind_ok_inv hh
  obtain ⟨_, hgr⟩ := places_slice_get_eq s.neighbours hr
  rw [hget] at hgr; obtain rfl := Option.some.inj hgr
  rw [hres, Std.bind_ok] at hh
  have hnot : ¬ (now < n.until) := of_decide_eq_false (by simpa using Library.ok_inj hh)
  scalar_tac

theorem places_resolving_v4_true {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {s : PLink} {a : Std.Array U8 4#usize}
    (h : PlacesLinkStateRel p set v s) (heth : s.medium = .Ethernet)
    (hres : Link.resolving Effect.Places.placesMem s (.V4 a) = ok true) :
    ∃ n ∈ s.neighbours.val, n.address = core.num.U32.from_be_bytes a ∧
      (n.kept = .Wanted ∨ n.kept = .Unresolved) ∧ n.want = .Yes := by
  unfold Link.resolving at hres
  simp only [lift, Std.bind_ok] at hres
  obtain ⟨at_, hpl, hres⟩ := Library.bind_ok_inv hres
  obtain ⟨len, hlen, hres⟩ := Library.bind_ok_inv hres
  rw [Effect.Interface.places_neighbours_len_eq] at hlen; obtain rfl := Library.ok_inj hlen
  by_cases hge : at_ ≥ 8#usize
  · rw [ite_eq_left hge] at hres; cases Library.ok_inj hres
  · rw [ite_eq_right hge] at hres
    obtain ⟨sl, hsl, hres⟩ := Library.bind_ok_inv hres
    change Array.Insts.CoreConvertAsRefSlice.as_ref s.neighbours = ok sl at hsl
    rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
    obtain ⟨n, hn, hres⟩ := Library.bind_ok_inv hres
    obtain ⟨_, hget⟩ := places_slice_get_eq s.neighbours hn
    obtain ⟨bp, hbp, hres⟩ := Library.bind_ok_inv hres
    rw [LinkEffect.pending_eq] at hbp; obtain rfl := Library.ok_inj hbp
    obtain ⟨bw, hbw, hres⟩ := Library.bind_ok_inv hres
    have hboth := Bool.and_eq_true _ _ |>.mp (Library.ok_inj hres)
    have hlt8 : at_.val < 8 := by scalar_tac
    obtain ⟨_, hfound, _⟩ := places_place_of_spec h heth hpl
    obtain ⟨n', hgn', _, hna'⟩ := hfound hlt8
    rw [hget] at hgn'; obtain rfl := Option.some.inj hgn'
    have hp : n.kept = .Wanted ∨ n.kept = .Unresolved := by
      cases hk : n.kept <;> rw [hk] at hboth <;> simp [LinkEffect.isPending] at hboth <;> simp
    have hw : n.want = .Yes := by
      cases hwn : n.want with
      | Yes => rfl
      | No => rw [hwn] at hbw; obtain rfl := Library.ok_inj hbw; cases hboth.2
    exact ⟨n, List.mem_of_getElem? hget, hna', hp, hw⟩

theorem places_resolving_v6_true {s : PLink} {a : Std.Array U8 16#usize}
    (hres : Link.resolving Effect.Places.placesMem s (.V6 a) = ok true) :
    ∃ at_ row, nd.Nd.place Effect.Places.placesMem s.nd (core.num.U128.from_be_bytes a) = ok at_ ∧
      at_.val < 8 ∧ s.nd.cache.val[at_.val]? = some row ∧
      row.address = core.num.U128.from_be_bytes a ∧ row.failed = false ∧ row.entry.reach = .Incomplete := by
  unfold Link.resolving at hres; simp only [lift, Std.bind_ok] at hres
  obtain ⟨o, ho, hres⟩ := Library.bind_ok_inv hres
  cases o with
  | none => cases Library.ok_inj hres
  | some en =>
    dsimp only at hres
    have hinc : en.reach = .Incomplete := by
      cases hrc : en.reach with
      | Incomplete => rfl
      | Reachable | Stale | Delay | Probe => rw [hrc] at hres; cases Library.ok_inj hres
    unfold nd.Nd.entry at ho
    obtain ⟨at_, hpl, ho⟩ := Library.bind_ok_inv ho
    obtain ⟨sl, hsl, ho⟩ := Library.bind_ok_inv ho
    change Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.cache = ok sl at hsl
    rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
    dsimp only at ho
    rw [show Slice.len s.nd.cache.to_slice = 8#usize from
      UScalar.eq_of_val_eq (by rw [Slice.len_val, Slice.length, Array.val_to_slice, s.nd.cache.property])] at ho
    by_cases h8 : at_ = 8#usize
    · rw [ite_eq_left h8] at ho; cases Library.ok_inj ho
    · rw [ite_eq_right h8] at ho
      obtain ⟨hle, hfound, _⟩ := Top.places_nd_place_spec hpl
      have hlt8 : at_.val < 8 := by have : at_.val ≠ 8 := fun h => h8 (UScalar.eq_of_val_eq h); omega
      obtain ⟨_, hmap⟩ := hfound hlt8
      obtain ⟨row, hrow, ho⟩ := Library.bind_ok_inv ho
      obtain ⟨_, hget⟩ := places_slice_get_eq s.nd.cache hrow
      rw [hget] at hmap; have haddr : row.address = core.num.U128.from_be_bytes a := Option.some.inj hmap
      cases hf : row.failed with
      | true => rw [hf, ite_eq_left rfl] at ho; cases Library.ok_inj ho
      | false =>
        rw [hf, ite_eq_right Bool.false_ne_true] at ho; obtain rfl := Option.some.inj (Library.ok_inj ho)
        exact ⟨at_, row, hpl, hlt8, hget, haddr, hf, hinc⟩

theorem places_arp_group4_true_contradicts {s : PLink} {addr : U32}
    (hg : Link.arp_group4 Effect.Places.placesMem s addr = ok true)
    (hbh : Link.broadcast_hop4 Effect.Places.placesMem s addr = ok false)
    (hmc : ((core.num.U32.to_be_bytes addr).val.getD 0 0#u8).val / 16 ≠ 14) : False := by
  unfold Link.arp_group4 at hg
  obtain ⟨sh, hsh, hg⟩ := Library.bind_ok_inv hg
  by_cases h14 : sh = 14#u32
  · have hshv : sh.val = addr.val / 2 ^ 28 := by
      have hspec := U32.ShiftRight_IScalar_spec (x := addr) (y := 28#i32) (by decide) (by decide)
      obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec hspec
      obtain rfl := Library.ok_inj (hsh.symm.trans hr)
      rw [hrv.1]; simp [Nat.shiftRight_eq_div_pow]
    have hbe : Wire.beNat (core.num.U32.to_be_bytes addr).val = addr.val := by
      have h := CodecMeaning.u32_from_be_bytes (core.num.U32.to_be_bytes addr)
      rw [AddressOctets.u32_from_to] at h; exact h.symm
    match hb : (core.num.U32.to_be_bytes addr).val, (core.num.U32.to_be_bytes addr).property with
    | [b0, b1, b2, b3], _ =>
      rw [hb] at hbe hmc
      simp only [Wire.beNat, List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add] at hbe
      have h0 : b0.val < 256 := b0.hBounds; have h1 : b1.val < 256 := b1.hBounds
      have h2 : b2.val < 256 := b2.hBounds; have h3 : b3.val < 256 := b3.hBounds
      have hsh14 : sh.val = 14 := congrArg UScalar.val h14
      simp only [List.getD_cons_zero] at hmc
      omega
  · rw [ite_eq_right h14] at hg
    unfold Link.broadcast_hop4 at hbh
    by_cases hll : addr = LINK_LOCAL_BROADCAST
    · rw [ite_eq_left hll] at hbh; cases Library.ok_inj hbh
    · rw [ite_eq_right hll] at hbh; rw [hg] at hbh; cases Library.ok_inj hbh

theorem places_v4_not_expired_after_due {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {s1 s2 : PLink}
    (h : PlacesLinkStateRel p set v s1) (heth : s1.medium = .Ethernet)
    (hcb : PlacesCreditBound s1) (haddr : s1.addresses_len ≠ 0#usize)
    (hdue : LinkEffect.Resolve4Due Effect.Places.placesMem s1 s1.now s2) :
    PlacesLinkStateRel p set v s2 ∧ s2.medium = .Ethernet ∧ s2.now = s1.now ∧
    PlacesCreditBound s2 ∧
    ∀ n ∈ s2.neighbours.val, (n.kept = .Wanted ∨ n.kept = .Unresolved) →
      n.sent.val < 3 ∨ LinkEffect.spacedNow n.asked s2.now = false := by
  have h2 : PlacesLinkStateRel p set v s2 ∧ s2.medium = .Ethernet ∧ s2.now = s1.now ∧
      PlacesCreditBound s2 := by
    cases hdue with
    | skip _ => exact ⟨h, heth, rfl, hcb⟩
    | fail _ hfail =>
      obtain ⟨hr2, he2, hn2⟩ := places_fail_due_arp_eth_preserves h heth rfl hfail
      exact ⟨hr2, he2, hn2, placesCreditBound_fail_due_arp hcb hfail⟩
  refine ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2, fun n hn hp => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
  have hj8 : j < 8 := by rw [s2.neighbours.property] at hj; exact hj
  have hget : s2.neighbours.val[j]? = some (s2.neighbours.val[j]'hj) := List.getElem?_eq_getElem hj
  have hpend : LinkEffect.isPending (s2.neighbours.val[j]'hj).kept = true := by
    rcases hp with h0 | h0 <;> rw [h0] <;> rfl
  have hsent_le := h2.1.extra.arp_sent_le j hj8 _ hget
  by_cases hlt3 : (s2.neighbours.val[j]'hj).sent.val < 3
  · exact Or.inl hlt3
  · right
    have hsent3 : (s2.neighbours.val[j]'hj).sent = ARP_ATTEMPTS := by
      apply UScalar.eq_of_val_eq
      have h3v : ARP_ATTEMPTS.val = 3 := by simp [LinkEffect.arp_attempts_eq]
      omega
    by_contra hnotf
    have hsp : LinkEffect.spacedNow (s2.neighbours.val[j]'hj).asked s2.now = true :=
      Bool.eq_true_of_not_eq_false hnotf
    have hl2 := h2.1.lookup_inv h2.2.1
    obtain ⟨hwant, _, hnev, _, _, _, _, _, _, _⟩ := hl2.v4_lookups _ hn hp
    cases ha : (s2.neighbours.val[j]'hj).asked with
    | Never =>
      have hz := hnev ha; rw [hz] at hsent3
      have := congrArg UScalar.val hsent3; simp [LinkEffect.arp_attempts_eq] at this
    | At t0 =>
      have hf_le : (s2.neighbours.val[j]'hj).failed.until.val ≤ t0.val + 1 :=
        (hl2.v4_failed_le _ hn).2 t0 ha
      rw [ha, LinkEffect.spacedNow_iff] at hsp
      cases hdue with
      | skip hlt =>
        have hlt_due : s1.now.val < s1.arp_due.val := by scalar_tac
        have hdue_le := h.extra.arp_due_le_pending haddr j hj8 _ hget hpend hwant
        rw [hsent3, ite_eq_left rfl] at hdue_le
        have hrt := LinkEffect.readyTime_val (s1.neighbours.val[j]'hj)
        rw [ha] at hrt; simp [LinkLayerState.whenReady] at hrt
        omega
      | fail _ hfail =>
        have hlt32 : s2.owed_up_len.val < 32 := by
          have hpos : 0 < pending4Count s2 := by
            unfold pending4Count; exact List.countP_pos_iff.mpr ⟨_, hn, hpend⟩
          have hcbv := h2.2.2.2; unfold PlacesCreditBound pending4Count pending6Count at hcbv
          unfold pending4Count at hpos; omega
        have hsp1 : LinkEffect.spacedNow (s2.neighbours.val[j]'hj).asked s1.now = true := by
          rw [← h2.2.2.1, ha, LinkEffect.spacedNow_iff]; exact hsp
        have hfail_lt := Top.places_fail_due_arp_no_expired h.inv hfail hlt32
          _ hn hpend hsent3 hsp1
        have hnow_eq : s2.now.val = s1.now.val := congrArg UScalar.val h2.2.2.1
        omega

theorem places_looks_joins_of_v4_row {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {s : PLink} {a : Std.Array U8 4#usize} {n : Neighbour}
    (h : PlacesLinkStateRel p set v s) (heth : s.medium = .Ethernet)
    (hnow : s.now.val = v.ms) (hn : n ∈ s.neighbours.val)
    (hp : n.kept = .Wanted ∨ n.kept = .Unresolved) (ha : n.address = core.num.U32.from_be_bytes a)
    (hnot_exp : n.sent.val < 3 ∨ LinkEffect.spacedNow n.asked s.now = false) :
    v.Looks (p, a.val) v.lookups := by
  obtain ⟨_, hsle, hnev, _, _, lk, hlk_mem, hlk_hop, hlk_left, hlk_last⟩ :=
    (h.lookup_inv heth).v4_lookups n hn hp
  rw [ha, AddressOctets.u32_to_from] at hlk_hop
  refine View.Looks.joins hlk_mem hlk_hop ?_
  rcases hnot_exp with hlt3 | hnotsp
  · exact Or.inl (by omega)
  · right
    cases hask : n.asked with
    | Never => rw [hask] at hnotsp; simp [LinkEffect.spacedNow] at hnotsp
    | At t =>
      have htle : t.val ≤ lk.last := (hlk_last t hask).1
      have hwe : when_elapsed (.At t) s.now RETRY_MS = ok false := by
        have hs := LinkEffect.spaced_eq n.asked s.now
        unfold spaced at hs; rw [hask] at hs hnotsp; rw [hnotsp] at hs; exact hs
      rw [LinkLayerState.when_elapsed_spec] at hwe; dsimp only at hwe
      have hlt : s.now.val < t.val + RETRY_MS.val := by
        have hnot : ¬ (t.val + RETRY_MS.val ≤ s.now.val) := of_decide_eq_false (Library.ok_inj hwe)
        omega
      have h1000 : RETRY_MS.val = 1000 := by simp [LinkEffect.retry_ms_eq]
      omega

end RouterProofs.Contained.Link
