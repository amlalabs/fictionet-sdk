import RouterProofs.Contained.Link.PlacesEthTimers
import LinkLayer.Effect.Resolve4
import LinkLayer.Effect.Discovery.Resolve6Now
import LinkLayer.Effect.Ipv6Disabled

/-! # Base resolution credit bound on `Places`

Defines the standalone resolution-credit capacity invariant
`PlacesCreditBound l` (`owed_up_len + pending4Count + pending6Count ≤ 32`),
proves `Link::has_resolution_credit` sound, and proves preservation across
`owe_up`, `forget6`, `fail_resolution6`, `apply6`, and `dad_timer`. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link
open RouterProofs.Effect.Places (PLink)
open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Contained.Link

/-! ## 1. Pending row counters and `List.countP` update lemmas -/

/-- Number of pending IPv4 ARP rows in `l.neighbours`. -/
def pending4Count (l : PLink) : Nat :=
  l.neighbours.val.countP fun n => LinkEffect.isPending n.kept

/-- Predicate marking a live pending IPv6 ND6 row. -/
def isPending6 (n : nd.Neighbour6) : Bool :=
  (n.address != 0#u128) && (!n.failed) &&
    match n.entry.reach with
    | .Incomplete => true
    | _ => false

/-- Number of live pending IPv6 ND6 rows in `l.nd.cache`. -/
def pending6Count (l : PLink) : Nat :=
  l.nd.cache.val.countP isPending6

/-- Resolution-credit capacity invariant on a concrete `Places` link. -/
def PlacesCreditBound (l : PLink) : Prop :=
  l.owed_up_len.val + pending4Count l + pending6Count l ≤ 32

theorem isPending6_eq_true (n : nd.Neighbour6) :
    isPending6 n = true ↔ n.address ≠ 0#u128 ∧ n.failed = false ∧ n.entry.reach = .Incomplete := by
  unfold isPending6
  cases hrc : n.entry.reach <;> simp [bne_iff_ne]

theorem isPending6_no_neighbour6 : isPending6 nd.NO_NEIGHBOUR6 = false := by
  simp [isPending6, LinkEffect.no_neighbour6_eq]

theorem pending4Count_le_8 (l : PLink) : pending4Count l ≤ 8 := by
  unfold pending4Count; have h8 : l.neighbours.val.length = 8 := l.neighbours.property
  exact Nat.le_trans List.countP_le_length (by omega)

theorem pending6Count_le_8 (l : PLink) : pending6Count l ≤ 8 := by
  unfold pending6Count; have h8 : l.nd.cache.val.length = 8 := l.nd.cache.property
  exact Nat.le_trans List.countP_le_length (by omega)

theorem placesCreditBound_of_owed_up_le_16 {l : PLink} (h : l.owed_up_len.val ≤ 16) :
    PlacesCreditBound l := by
  unfold PlacesCreditBound
  have h4 := pending4Count_le_8 l; have h6 := pending6Count_le_8 l; omega

theorem countP_set_split {α : Type} (xs : List α) (j : Nat) (x y : α) (P : α → Bool)
    (hg : xs[j]? = some y) :
    (xs.set j x).countP P + (if P y then 1 else 0) = xs.countP P + (if P x then 1 else 0) := by
  induction xs generalizing j with
  | nil => simp at hg
  | cons a t ih =>
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hg; subst hg
      simp only [List.set_cons_zero, List.countP_cons]; split <;> split <;> omega
    | succ j =>
      simp only [List.getElem?_cons_succ] at hg
      simp only [List.set_cons_succ, List.countP_cons]
      have h := ih j hg; split <;> omega

theorem countP_set_of_imp {α : Type} (xs : List α) (j : Nat) (x y : α) (P : α → Bool)
    (hg : xs[j]? = some y) (himp : P x = true → P y = true) :
    (xs.set j x).countP P ≤ xs.countP P := by
  have h := countP_set_split xs j x y P hg
  cases hx : P x <;> cases hy : P y
  · rw [hx, hy] at h; simp at h; omega
  · rw [hx, hy] at h; simp at h; omega
  · exact absurd (himp hx) (by rw [hy]; decide)
  · rw [hx, hy] at h; simp at h; omega

theorem countP_set_dec {α : Type} (xs : List α) (j : Nat) (x y : α) (P : α → Bool)
    (hg : xs[j]? = some y) (hy : P y = true) (hx : P x = false) :
    (xs.set j x).countP P + 1 = xs.countP P ∧ 1 ≤ xs.countP P := by
  have h := countP_set_split xs j x y P hg
  rw [hy, hx] at h; simp at h; omega

theorem countP_pos_of_getElem? {α : Type} {xs : List α} {j : Nat} {y : α} {P : α → Bool}
    (hg : xs[j]? = some y) (hy : P y = true) : 1 ≤ xs.countP P := by
  have hpos := List.countP_pos_iff.mpr ⟨y, List.mem_of_getElem? hg, hy⟩; omega

/-! ## 2. Exact specification of `Link::has_resolution_credit` -/

theorem places_has_resolution_credit_spec {s : PLink} {ipv6 b : Bool}
    (h : Link.has_resolution_credit Effect.Places.placesMem s ipv6 = ok b) :
    b = true → s.owed_up_len.val + pending4Count s + pending6Count s < 32 := by
  have hloop0 : ∀ (k : Nat) (acc res : Usize) (at_ : Usize),
      8 - at_.val = k → at_.val ≤ 8 → acc.val ≤ at_.val →
      Link.has_resolution_credit_loop0 s.neighbours.to_slice acc at_ = ok res →
      res.val = acc.val + (s.neighbours.val.drop at_.val).countP (fun n => LinkEffect.isPending n.kept) := by
    intro k; induction k with
    | zero =>
      intro acc res at_ hk hle _ hr
      have h8 : s.neighbours.to_slice.len = 8#usize :=
        UScalar.eq_of_val_eq (by simp [Slice.len, Array.val_to_slice, s.neighbours.property])
      have h8v : (8#usize).val = 8 := rfl
      rw [Link.has_resolution_credit_loop0.eq_1, h8,
        ite_eq_right (fun hlt => by have : at_.val < (8#usize).val := hlt; omega)] at hr
      obtain rfl := Library.ok_inj hr
      rw [List.drop_eq_nil_of_le (by rw [s.neighbours.property]; omega)]; simp
    | succ k ih =>
      intro acc res at_ hk hle hacc hr
      have h8 : s.neighbours.to_slice.len = 8#usize :=
        UScalar.eq_of_val_eq (by simp [Slice.len, Array.val_to_slice, s.neighbours.property])
      rw [Link.has_resolution_credit_loop0.eq_1, h8, ite_eq_left (by scalar_tac)] at hr
      obtain ⟨n, hn, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨hlt, hget⟩ := places_slice_get_eq s.neighbours hn
      obtain ⟨bp, hbp, hr⟩ := Library.bind_ok_inv hr
      rw [LinkEffect.pending_eq] at hbp; obtain rfl := Library.ok_inj hbp
      obtain ⟨acc1, hacc1, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨at1, hat1, hr⟩ := Library.bind_ok_inv hr
      have hat1v : at1.val = at_.val + 1 := by rw [Library.add_val hat1]; rfl
      have hacc1v : acc1.val = acc.val + (if LinkEffect.isPending n.kept then 1 else 0) := by
        cases hp : LinkEffect.isPending n.kept with
        | true => rw [hp, ite_eq_left rfl] at hacc1; rw [Library.add_val hacc1]; rfl
        | false => rw [hp, ite_eq_right Bool.false_ne_true] at hacc1; obtain rfl := Library.ok_inj hacc1; simp
      have hrec := ih acc1 res at1 (by omega) (by omega) (by split at hacc1v <;> omega) hr
      have hdrop : s.neighbours.val.drop at_.val = n :: s.neighbours.val.drop (at_.val + 1) := by
        rw [List.drop_eq_getElem_cons hlt]
        have : s.neighbours.val[at_.val]'hlt = n := Option.some.inj (by rw [← List.getElem?_eq_getElem hlt, hget])
        rw [this]
      rw [hrec, hacc1v, hat1v, hdrop, List.countP_cons]; split <;> omega
  have hloop1 : ∀ (k : Nat) (acc res : Usize) (at_ : Usize),
      8 - at_.val = k → at_.val ≤ 8 → acc.val ≤ at_.val →
      Link.has_resolution_credit_loop1 s.nd.cache.to_slice acc at_ = ok res →
      res.val = acc.val + (s.nd.cache.val.drop at_.val).countP isPending6 := by
    intro k; induction k with
    | zero =>
      intro acc res at_ hk hle _ hr
      have h8 : s.nd.cache.to_slice.len = 8#usize :=
        UScalar.eq_of_val_eq (by simp [Slice.len, Array.val_to_slice, s.nd.cache.property])
      have h8v : (8#usize).val = 8 := rfl
      rw [Link.has_resolution_credit_loop1.eq_1, h8,
        ite_eq_right (fun hlt => by have : at_.val < (8#usize).val := hlt; omega)] at hr
      obtain rfl := Library.ok_inj hr
      rw [List.drop_eq_nil_of_le (by rw [s.nd.cache.property]; omega)]; simp
    | succ k ih =>
      intro acc res at_ hk hle hacc hr
      have h8 : s.nd.cache.to_slice.len = 8#usize :=
        UScalar.eq_of_val_eq (by simp [Slice.len, Array.val_to_slice, s.nd.cache.property])
      rw [Link.has_resolution_credit_loop1.eq_1, h8, ite_eq_left (by scalar_tac)] at hr
      obtain ⟨row, hrow, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨hlt, hget⟩ := places_slice_get_eq s.nd.cache hrow
      obtain ⟨br, hbr, hr⟩ := Library.bind_ok_inv hr
      have hbreq : br = match row.entry.reach with | .Incomplete => true | _ => false := by
        cases hrc : row.entry.reach <;> rw [hrc] at hbr <;> exact (Library.ok_inj hbr).symm
      obtain ⟨acc1, hacc1, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨at1, hat1, hr⟩ := Library.bind_ok_inv hr
      have hat1v : at1.val = at_.val + 1 := by rw [Library.add_val hat1]; rfl
      have hcond_eq : (((row.address != 0#u128) && decide (¬ row.failed = true)) && br) = isPending6 row := by
        cases hf : row.failed <;> simp [isPending6, hbreq, hf]
      have hacc1v : acc1.val = acc.val + (if isPending6 row then 1 else 0) := by
        rw [hcond_eq] at hacc1
        cases hp : isPending6 row with
        | true => rw [hp, ite_eq_left rfl] at hacc1; rw [Library.add_val hacc1]; rfl
        | false => rw [hp, ite_eq_right Bool.false_ne_true] at hacc1; obtain rfl := Library.ok_inj hacc1; simp
      have hrec := ih acc1 res at1 (by omega) (by omega) (by split at hacc1v <;> omega) hr
      have hdrop : s.nd.cache.val.drop at_.val = row :: s.nd.cache.val.drop (at_.val + 1) := by
        rw [List.drop_eq_getElem_cons hlt]
        have : s.nd.cache.val[at_.val]'hlt = row := Option.some.inj (by rw [← List.getElem?_eq_getElem hlt, hget])
        rw [this]
      rw [hrec, hacc1v, hat1v, hdrop, List.countP_cons]; split <;> omega
  intro hbt
  unfold Link.has_resolution_credit at h
  obtain ⟨sl4, hsl4, h⟩ := Library.bind_ok_inv h
  change Array.Insts.CoreConvertAsRefSlice.as_ref s.neighbours = ok sl4 at hsl4
  rw [LinkLayerState.array_as_ref_eq] at hsl4; obtain rfl := Library.ok_inj hsl4
  obtain ⟨p4, hp4, h⟩ := Library.bind_ok_inv h
  obtain ⟨sl6, hsl6, h⟩ := Library.bind_ok_inv h
  change Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.cache = ok sl6 at hsl6
  rw [LinkLayerState.array_as_ref_eq] at hsl6; obtain rfl := Library.ok_inj hsl6
  obtain ⟨p6, hp6, h⟩ := Library.bind_ok_inv h
  obtain ⟨p, hp, h⟩ := Library.bind_ok_inv h
  obtain ⟨resv, hresv, h⟩ := Library.bind_ok_inv h
  obtain ⟨i, hi, h⟩ := Library.bind_ok_inv h
  obtain ⟨cap, hcap, h⟩ := Library.bind_ok_inv h
  rw [Effect.Interface.places_up_capacity_eq] at hcap; obtain rfl := Library.ok_inj hcap
  obtain ⟨rem, hrem, h⟩ := Library.bind_ok_inv h
  have hlt_rem : i < rem := of_decide_eq_true ((Library.ok_inj h).trans hbt)
  have hlt_rem_v : i.val < rem.val := hlt_rem
  have hrem_v := Library.sub_ok_val hrem
  have h32 : (32#usize).val = 32 := rfl
  have hp4v := hloop0 8 0#usize p4 0#usize rfl (by decide) (Nat.zero_le _) hp4
  have hp6v := hloop1 8 0#usize p6 0#usize rfl (by decide) (Nat.zero_le _) hp6
  have hpv := Library.add_val hp; have hiv := Library.add_val hi
  unfold pending4Count pending6Count
  simp only [UScalar.ofNatCore_val_eq, List.drop_zero, Nat.zero_add] at hp4v hp6v
  omega

/-! ## 3. Credit-bound preservation across ND6 core and `dad_timer` -/

theorem placesCreditBound_of_fields {s s' : PLink}
    (h : PlacesCreditBound s) (hu : s'.owed_up_len.val ≤ s.owed_up_len.val)
    (h4 : pending4Count s' ≤ pending4Count s) (h6 : pending6Count s' ≤ pending6Count s) :
    PlacesCreditBound s' := by
  unfold PlacesCreditBound at h ⊢; omega

theorem placesCreditBound_owe_up {s s' : PLink} {item : OwedUp} {b : Bool}
    (hinv : PlacesLinkInv s) (hcb : PlacesCreditBound s)
    (h : Link.owe_up Effect.Places.placesMem s item = ok (b, s')) :
    PlacesCreditBound s' := by
  have hq := (LinkEffect.owe_up_run Effect.Places.placesMem).mp h
  cases (LinkEffect.queue_up_effect Effect.Places.placesMem s item s.upward_notices b s').mp hq with
  | full => exact hcb
  | @queued _ _ len _ _ _ hroom _ _ _ _ hlen =>
    have h16 : len.val ≤ 16 := by
      have hlt : s.owed_up_len.val < s.upward_notices.val := hroom
      rw [hinv.upward_notices_eq] at hlt
      have h16v : (16#usize).val = 16 := rfl
      omega
    exact placesCreditBound_of_owed_up_le_16 h16

theorem placesCreditBound_forget6 {s s' : PLink} {at_ : Usize} {row : nd.Neighbour6}
    (hextra : Top.ExtraSettleInv s) (hcb : PlacesCreditBound s)
    (hget : s.nd.cache.val[at_.val]? = some row)
    (hrun : discovery.Link.forget6 Effect.Places.placesMem s at_ = ok s') :
    PlacesCreditBound s' ∧ s'.nd.cache.val = s.nd.cache.val.set at_.val nd.NO_NEIGHBOUR6 := by
  obtain ⟨hfr, _⟩ := places_forget6_frame hget hrun
  obtain ⟨_, _, _, _, _, _, _, _, hcache⟩ := Top.places_forget6_extra_inv hextra hrun
  refine ⟨placesCreditBound_of_fields hcb (by rw [hfr]) (by unfold pending4Count; rw [hfr]) ?_, hcache⟩
  unfold pending6Count; rw [hcache]
  exact countP_set_of_imp s.nd.cache.val at_.val nd.NO_NEIGHBOUR6 row isPending6 hget
    (fun h => by rw [isPending6_no_neighbour6] at h; cases h)

theorem placesCreditBound_fail_resolution6 {s s' : PLink} {now : U64} {address : U128}
    {at_ : Usize} {row : nd.Neighbour6}
    (hinv : PlacesLinkInv s) (hcb : PlacesCreditBound s)
    (hplace : nd.Nd.place Effect.Places.placesMem s.nd address = ok at_)
    (hat : at_.val < 8) (hget : s.nd.cache.val[at_.val]? = some row)
    (hpend : isPending6 row = true)
    (hrun : discovery.Link.fail_resolution6 Effect.Places.placesMem s now address = ok s') :
    PlacesCreditBound s' ∧
      ∃ dl, s'.nd.cache.val = s.nd.cache.val.set at_.val { row with deadline := dl, failed := true } := by
  unfold discovery.Link.fail_resolution6 at hrun
  obtain ⟨at0, hpl0, hrun⟩ := Library.bind_ok_inv hrun
  obtain rfl := Library.ok_inj (hplace.symm.trans hpl0)
  obtain ⟨cap, hcap, hrun⟩ := Library.bind_ok_inv hrun
  rw [Effect.Interface.places_up_capacity_eq] at hcap; obtain rfl := Library.ok_inj hcap
  obtain ⟨⟨b, s1⟩, hqu, hrun⟩ := Library.bind_ok_inv hrun; simp only [Std.uncurry_apply_pair] at hrun
  have hpos6 : 1 ≤ pending6Count s := countP_pos_of_getElem? hget hpend
  have hlt32 : s.owed_up_len.val < 32 := by unfold PlacesCreditBound at hcb; omega
  cases (LinkEffect.queue_up_effect Effect.Places.placesMem s _ 32#usize b s1).mp hqu with
  | full hfull =>
    have : 32 ≤ s.owed_up_len.val := hfull; omega
  | @queued _ _ len _ ring' qback _ _ _ _ _ hlen =>
    simp only [↓reduceIte] at hrun
    obtain ⟨s2, hdrop, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨clen, hclen, hrun⟩ := Library.bind_ok_inv hrun
    rw [Effect.Interface.places_cache_len_eq] at hclen; obtain rfl := Library.ok_inj hclen
    obtain ⟨s3, hs3, hpass⟩ := Library.bind_ok_inv hrun
    have hkdrop := LinkEffect.drop_owed_na_to_keeps_parts Effect.Places.placesMem hdrop
    have hkpass := LinkEffect.pass_router_keeps_parts Effect.Places.placesMem hpass
    have hinv1 := Effect.Interface.places_queue_up_inv hinv (by decide) hqu
    have hinv2 : PlacesLinkInv s2 :=
      { addresses_len_le := by rw [hkdrop.addresses_len]; exact hinv1.addresses_len_le
        broadcasts_len_le := by rw [hkdrop.broadcasts_len]; exact hinv1.broadcasts_len_le
        broadcasts_cap_eq := by rw [hkdrop.broadcasts_capacity]; exact hinv1.broadcasts_cap_eq
        neighbours_used_le := by rw [hkdrop.neighbours_used]; exact hinv1.neighbours_used_le
        owed_start_lt := (Top.places_drop_owed_na_to_inv hinv1 hdrop).1.owed_start_lt
        owed_len_le := (Top.places_drop_owed_na_to_inv hinv1 hdrop).1.owed_len_le
        owed_up_start_lt := by rw [hkdrop.owed_up_start]; exact hinv1.owed_up_start_lt
        owed_up_len_le := by rw [hkdrop.owed_up_len]; exact hinv1.owed_up_len_le
        upward_notices_eq := by rw [hkdrop.upward_notices]; exact hinv1.upward_notices_eq
        own_len_le := by rw [hkdrop.nd_own_len]; exact hinv1.own_len_le
        dest_next_lt := by rw [hkdrop.nd_dest_next]; exact hinv1.dest_next_lt
        router_next_lt := by rw [hkdrop.nd_router_next]; exact hinv1.router_next_lt
        routers_empty := by rw [hkdrop.nd_routers]; exact hinv1.routers_empty
        router_told_zero := by rw [hkdrop.nd_router_told]; exact hinv1.router_told_zero
        retrans_pos := by rw [hkdrop.nd_retrans_ms]; exact hinv1.retrans_pos
        unreachable_pos := by rw [hkdrop.unreachable_ms]; exact hinv1.unreachable_pos
        device_mtu_min := by rw [hkdrop.device_mtu]; exact hinv1.device_mtu_min
        device_mtu_max := by rw [hkdrop.device_mtu]; exact hinv1.device_mtu_max
        random_ok := by rw [hkdrop.nd_random]; exact hinv1.random_ok
        nonces_ok := by rw [hkdrop.nd_nonces]; exact hinv1.nonces_ok }
    rw [ite_eq_left (show at_ < 8#usize by scalar_tac)] at hs3
    obtain ⟨_, _, hs3⟩ := Library.bind_ok_inv hs3
    obtain ⟨dl, _, hs3⟩ := Library.bind_ok_inv hs3
    obtain ⟨⟨sl, back⟩, hmut, hs3⟩ := Library.bind_ok_inv hs3
    change Array.Insts.CoreConvertAsMutSlice.as_mut s2.nd.cache = ok (sl, back) at hmut
    rw [LinkLayerState.array_as_mut_eq] at hmut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut
    simp only [Std.uncurry_apply_pair] at hs3
    obtain ⟨⟨r0, put⟩, himut, hs3⟩ := Library.bind_ok_inv hs3; simp only [Std.uncurry_apply_pair] at hs3
    have hlen8 : at_.val < s2.nd.cache.to_slice.length := by
      simp [Slice.length, Array.val_to_slice, s2.nd.cache.property]; exact hat
    obtain ⟨⟨r0', put'⟩, himut', hr0v, hputv⟩ :=
      LinkStationSend.ok_of_spec (Slice.index_mut_usize_spec s2.nd.cache.to_slice at_ hlen8)
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (himut.symm.trans himut')
    have hr0_eq : r0 = row := by
      have hg : s2.nd.cache.val[at_.val]? = some r0 := by
        rw [List.getElem?_eq_getElem (by rw [s2.nd.cache.property]; exact hat)]
        simpa [Array.val_to_slice] using congrArg some hr0v.symm
      rw [hkdrop.nd_cache] at hg; dsimp only at hg; rw [hget] at hg; exact (Option.some.inj hg).symm
    subst hr0_eq
    have hputval : (put { r0 with deadline := dl, failed := true }).val =
        s2.nd.cache.val.set at_.val { r0 with deadline := dl, failed := true } := by
      rw [hputv]; simp [Slice.set, Slice.setAtNat, Array.val_to_slice]
    have hks := LinkEffect.schedule_keeps_parts Effect.Places.placesMem hs3
    have hinv3 : PlacesLinkInv s3 :=
      { addresses_len_le := by rw [hks.addresses_len]; exact hinv2.addresses_len_le
        broadcasts_len_le := by rw [hks.broadcasts_len]; exact hinv2.broadcasts_len_le
        broadcasts_cap_eq := by rw [hks.broadcasts_capacity]; exact hinv2.broadcasts_cap_eq
        neighbours_used_le := by rw [hks.neighbours_used]; exact hinv2.neighbours_used_le
        owed_start_lt := by rw [hks.owed_start]; exact hinv2.owed_start_lt
        owed_len_le := by rw [hks.owed_len]; exact hinv2.owed_len_le
        owed_up_start_lt := by rw [hks.owed_up_start]; exact hinv2.owed_up_start_lt
        owed_up_len_le := by rw [hks.owed_up_len]; exact hinv2.owed_up_len_le
        upward_notices_eq := by rw [hks.upward_notices]; exact hinv2.upward_notices_eq
        own_len_le := by rw [hks.nd_own_len]; exact hinv2.own_len_le
        dest_next_lt := by rw [hks.nd_dest_next]; exact hinv2.dest_next_lt
        router_next_lt := by rw [hks.nd_router_next]; exact hinv2.router_next_lt
        routers_empty := by rw [hks.nd_routers]; exact hinv2.routers_empty
        router_told_zero := by rw [hks.nd_router_told]; exact hinv2.router_told_zero
        retrans_pos := by rw [hks.nd_retrans_ms]; exact hinv2.retrans_pos
        unreachable_pos := by rw [hks.unreachable_ms]; exact hinv2.unreachable_pos
        device_mtu_min := by rw [hks.device_mtu]; exact hinv2.device_mtu_min
        device_mtu_max := by rw [hks.device_mtu]; exact hinv2.device_mtu_max
        random_ok := by rw [hks.nd_random]; exact hinv2.random_ok
        nonces_ok := by rw [hks.nd_nonces]; exact hinv2.nonces_ok }
    have hpass_up : s'.owed_up_len = s3.owed_up_len := (Top.places_pass_router_inv hinv3 hpass).2.1
    have hcache' : s'.nd.cache.val = s.nd.cache.val.set at_.val { r0 with deadline := dl, failed := true } := by
      rw [hkpass.nd_cache, hks.nd_cache]
      dsimp only
      rw [LinkLayerState.arrayMutBack_val _ _ (by rw [hputval, List.length_set]; exact s2.nd.cache.property),
        hputval, hkdrop.nd_cache]
    have hdec := countP_set_dec s.nd.cache.val at_.val { r0 with deadline := dl, failed := true } r0
      isPending6 hget hpend (by simp [isPending6])
    refine ⟨?_, dl, hcache'⟩
    unfold PlacesCreditBound pending4Count pending6Count at hcb ⊢
    rw [hpass_up, hks.owed_up_len, hkdrop.owed_up_len, hkpass.neighbours, hks.neighbours,
      hkdrop.neighbours, hcache']
    dsimp only; omega

theorem placesCreditBound_apply6 {s s' : PLink} {now : U64} {address : U128}
    {after : Option nd.Entry} {actions : nd.Actions} {confirmed : discovery.Confirmed}
    (hinv : PlacesLinkInv s) (hextra : Top.ExtraSettleInv s) (hcb : PlacesCreditBound s)
    (hunr : actions.queued = .Unreachable →
      ∃ at_ row, nd.Nd.place Effect.Places.placesMem s.nd address = ok at_ ∧
        at_.val < 8 ∧ s.nd.cache.val[at_.val]? = some row ∧ isPending6 row = true)
    (hnew : ∀ en, after = some en → en.reach = .Incomplete →
      (∀ b ∈ s.nd.cache.val, b.address = address → b.failed = false → b.entry.reach = .Incomplete → False) →
      s.owed_up_len.val + pending4Count s + pending6Count s < 32)
    (hrun : discovery.Link.apply6 Effect.Places.placesMem s now address after actions confirmed = ok s') :
    PlacesCreditBound s' := by
  have hrouters : ∀ {s1 : PLink},
      LinkEffect.Apply6Routers Effect.Places.placesMem s address actions.routers s1 →
      PlacesLinkInv s1 ∧ PlacesCreditBound s1 ∧ Top.ExtraSettleInv s1 ∧
      s1.owed_up_len = s.owed_up_len ∧ s1.neighbours = s.neighbours ∧ s1.nd.cache = s.nd.cache := by
    intro s1 hr
    cases hr with
    | keep => exact ⟨hinv, hcb, hextra, rfl, rfl, rfl⟩
    | remove _ hrem =>
      have hk := LinkEffect.remove_router_keeps_parts Effect.Places.placesMem hrem
      obtain ⟨hi1, hup1, _⟩ := Top.places_remove_router_inv hinv hrem
      exact ⟨hi1, placesCreditBound_of_fields hcb (by rw [hup1])
        (by unfold pending4Count; rw [hk.neighbours]) (by unfold pending6Count; rw [hk.nd_cache]),
        (Top.places_remove_router_extra_inv hextra hrem).1, hup1, hk.neighbours, hk.nd_cache⟩
  cases (LinkEffect.apply6_effect Effect.Places.placesMem s now address after actions confirmed s').mp hrun with
  | @unreachable s1 hr hunrq hfail =>
    obtain ⟨hi1, hcb1, _, _, _, hc1⟩ := hrouters hr
    obtain ⟨at_, row, hpl, hat, hget, hp⟩ := hunr hunrq
    exact (placesCreditBound_fail_resolution6 hi1 hcb1 (by unfold nd.Nd.place at hpl ⊢; rw [hc1]; exact hpl) hat (hc1 ▸ hget) hp hfail).1
  | @kept s1 pl len hsettle hrest =>
    obtain ⟨_, hcb1, hx1, hu1, hnb1, hc1⟩ := hrouters hsettle.routers
    have hlen8 : len = 8#usize := by
      have hs := hsettle.size; rw [Effect.Interface.places_cache_len_eq] at hs; exact (Library.ok_inj hs).symm
    subst hlen8
    have hplace : ∀ {en : nd.Entry} {fresh : Bool} {slot : Usize} {sl : Slice nd.Neighbour6}
        {before : nd.Neighbour6} {s2 : PLink} {same : Bool} {since deadline : U64} {sent : U8}
        {spacedFrom : When},
        after = some en →
        (fresh = false → slot = pl ∧ pl.val < 8) →
        (fresh = true → pl = 8#usize) →
        LinkEffect.Apply6Place Effect.Places.placesMem s1 now address en actions confirmed fresh slot
          sl before s2 same since deadline sent spacedFrom s' →
        PlacesCreditBound s' := by
      intro en fresh slot sl before s2 same since deadline sent spacedFrom haeq hfr_f hfr_t hpl
      have hsl_eq : sl = s1.nd.cache.to_slice := by
        have hs := hpl.slice; change Array.Insts.CoreConvertAsRefSlice.as_ref s1.nd.cache = ok sl at hs
        rw [LinkLayerState.array_as_ref_eq] at hs; exact (Library.ok_inj hs).symm
      obtain ⟨hslot_lt, hbef_get⟩ : slot.val < 8 ∧ s1.nd.cache.val[slot.val]? = some before := by
        have hidx := hpl.row; rw [hsl_eq] at hidx
        obtain ⟨hlt, hget⟩ := places_slice_get_eq s1.nd.cache hidx
        exact ⟨by rw [s1.nd.cache.property] at hlt; exact hlt, hget⟩
      have hs2_up : s2.neighbours = s1.neighbours ∧ s2.nd.cache = s1.nd.cache ∧
          (s2.owed_up_len = s1.owed_up_len ∨
            (s2.owed_up_len.val = s1.owed_up_len.val + 1 ∧ isPending6 before = true)) := by
        cases hpl.evict with
        | keep _ => exact ⟨rfl, rfl, Or.inl rfl⟩
        | note _ hbnz hgive hnote =>
          unfold discovery.Link.note_ns_evicted at hnote
          obtain ⟨u, _, hnote⟩ := Library.bind_ok_inv hnote; obtain rfl := Library.ok_inj hnote
          cases (LinkEffect.give_up_place_effect Effect.Places.placesMem s1 before _ _).mp hgive with
          | idle => exact ⟨rfl, rfl, Or.inl rfl⟩
          | resolving hinc hlive _ hqu =>
            cases (LinkEffect.queue_up_effect Effect.Places.placesMem s1 _ _ _ _).mp hqu with
            | @queued _ _ qlen _ _ _ _ _ _ _ _ hqlen =>
              refine ⟨rfl, rfl, Or.inr ⟨hqlen, (isPending6_eq_true before).mpr ⟨hbnz, hlive, hinc⟩⟩⟩
      let moved := LinkEffect.apply6Moved fresh before same
      let restamp := LinkEffect.apply6Restamp moved confirmed en.reach actions.solicit
      let newRow : nd.Neighbour6 :=
        { address, entry := en, since, deadline, sent, failed := false,
          want_ns := LinkEffect.apply6WantNs actions.solicit moved before.want_ns,
          ns_spaced_from := spacedFrom,
          confirmed := LinkEffect.apply6Confirmed now en.reach fresh before restamp }
      obtain ⟨rows, back, written, hmut, hupd, hkfin, _⟩ :=
        LinkEffect.finish_apply6_writes Effect.Places.placesMem hpl.finish
      change Array.Insts.CoreConvertAsMutSlice.as_mut s2.nd.cache = ok (rows, back) at hmut
      rw [LinkLayerState.array_as_mut_eq] at hmut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut
      have hlen2 : slot.val < s2.nd.cache.to_slice.length := by
        simp [Slice.length, Array.val_to_slice, s2.nd.cache.property]; exact hslot_lt
      obtain ⟨wr', hwr', hwr'v⟩ := LinkStationSend.ok_of_spec (Slice.update_spec s2.nd.cache.to_slice slot newRow hlen2)
      obtain rfl := Library.ok_inj (hupd.symm.trans hwr')
      have hwrval : written.val = s2.nd.cache.val.set slot.val newRow := by
        rw [hwr'v, Slice.set_val_eq, Array.val_to_slice]
      have hcache' : s'.nd.cache.val = s1.nd.cache.val.set slot.val newRow := by
        rw [hkfin.nd_cache]; dsimp only
        rw [LinkLayerState.arrayMutBack_val _ _ (by rw [hwrval, List.length_set]; exact s2.nd.cache.property),
          hwrval, hs2_up.2.1]
      have hsplit := countP_set_split s1.nd.cache.val slot.val newRow before isPending6 hbef_get
      have hfin_u : s'.owed_up_len = s2.owed_up_len := hkfin.owed_up_len
      have hfin_4 : pending4Count s' = pending4Count s1 := by
        unfold pending4Count; rw [hkfin.neighbours, hs2_up.1]
      unfold PlacesCreditBound pending6Count at hcb1 ⊢
      rw [hfin_u, hfin_4, hcache']
      cases hnewp : isPending6 newRow with
      | false =>
        rw [hnewp] at hsplit; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hsplit
        rcases hs2_up.2.2 with heq | ⟨hinc, hbp⟩
        · rw [heq]; split at hsplit <;> omega
        · rw [hbp] at hsplit; simp at hsplit; omega
      | true =>
        rw [hnewp] at hsplit; simp only [↓reduceIte] at hsplit
        obtain ⟨ha0, _, hinc⟩ := (isPending6_eq_true newRow).mp hnewp
        dsimp only [newRow] at ha0 hinc
        cases hbp : isPending6 before with
        | true =>
          rw [hbp] at hsplit; simp only [↓reduceIte] at hsplit
          rcases hs2_up.2.2 with heq | ⟨hincu, _⟩
          · rw [heq]; omega
          · -- `fresh = true` evicted a pending `before`: `address` was absent from `s1.nd.cache`
            have hfr_true : fresh = true := by
              cases hpl.evict with
              | keep _ => omega
              | note ht _ _ _ => exact ht
            have hpl8 : pl = 8#usize := hfr_t hfr_true
            have hlt32 : s.owed_up_len.val + pending4Count s + pending6Count s < 32 := by
              refine hnew en haeq hinc fun b hb hba _ _ => ?_
              obtain ⟨_, _, hskip⟩ := Top.places_nd_place_spec hsettle.place
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hc1 ▸ hb)
              have hj8 : j < 8 := by rw [s1.nd.cache.property] at hj; exact hj
              exact hskip ha0 j (by rw [hpl8]; exact hj8) _ (List.getElem?_eq_getElem hj) hba
            unfold pending4Count at hlt32 ⊢; unfold pending6Count at hlt32
            rw [hincu, hu1, hnb1, hc1]; rw [hc1] at hsplit; omega
        | false =>
          rw [hbp] at hsplit; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hsplit
          rcases hs2_up.2.2 with heq | ⟨_, hbt⟩
          · rw [heq]
            have hlt32 : s.owed_up_len.val + pending4Count s + pending6Count s < 32 := by
              refine hnew en haeq hinc fun b hb hba hbf hbr => ?_
              cases hfr : fresh with
              | true =>
                have hpl8 : pl = 8#usize := hfr_t hfr
                obtain ⟨_, _, hskip⟩ := Top.places_nd_place_spec hsettle.place
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hc1 ▸ hb)
                have hj8 : j < 8 := by rw [s1.nd.cache.property] at hj; exact hj
                exact hskip ha0 j (by rw [hpl8]; exact hj8) _ (List.getElem?_eq_getElem hj) hba
              | false =>
                obtain ⟨hsp, hplt⟩ := hfr_f hfr
                subst hsp
                obtain ⟨_, hfound, _⟩ := Top.places_nd_place_spec hsettle.place
                obtain ⟨_, hmap⟩ := hfound hplt
                rw [hbef_get] at hmap; have hba0 : before.address = address := Option.some.inj hmap
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hc1 ▸ hb)
                have hj8 : j < 8 := by rw [s1.nd.cache.property] at hj; exact hj
                have hjeq : j = slot.val := by
                  by_contra hne
                  exact hx1.cache_nodup j slot.val hj8 hplt hne _ before
                    (List.getElem?_eq_getElem hj) hbef_get (hba.symm ▸ ha0) (hba.trans hba0.symm)
                have hbeq : s1.nd.cache.val[j]'hj = before := Option.some.inj (by rw [← List.getElem?_eq_getElem hj, hjeq, hbef_get])
                rw [hbeq] at hbf hbr
                have hbt : isPending6 before = true := (isPending6_eq_true before).mpr ⟨hba0.symm ▸ ha0, hbf, hbr⟩
                rw [hbp] at hbt; cases hbt
            unfold pending4Count at hlt32 ⊢; unfold pending6Count at hlt32
            rw [hu1, hnb1, hc1]; rw [hc1] at hsplit; omega
          · rw [hbp] at hbt; cases hbt
    cases hrest with
    | absent _ | full _ _ _ => exact hcb1
    | evictRefused _ _ _ _ _ _ _ _ hgive =>
      cases (LinkEffect.give_up_place_effect Effect.Places.placesMem s1 _ false s').mp hgive with
      | resolving _ _ _ hqu =>
        cases (LinkEffect.queue_up_effect Effect.Places.placesMem s1 _ _ false s').mp hqu with
        | full => exact hcb1
    | forget hfound hforg =>
      obtain ⟨rows, row, hasRef, hidx, _⟩ := hfound.2
      change Array.Insts.CoreConvertAsRefSlice.as_ref s1.nd.cache = ok rows at hasRef
      rw [LinkLayerState.array_as_ref_eq] at hasRef; obtain rfl := Library.ok_inj hasRef
      obtain ⟨_, hget⟩ := places_slice_get_eq s1.nd.cache hidx
      exact (placesCreditBound_forget6 hx1 hcb1 hget hforg).1
    | fresh hmiss _ _ _ hpl => exact hplace rfl (fun hc => by cases hc) (fun _ => hmiss) hpl
    | update hfound hpl =>
      have hplt : pl.val < 8 := by
        obtain ⟨hle, _, _⟩ := Top.places_nd_place_spec hsettle.place
        have : pl.val ≠ 8 := fun h8 => hfound (UScalar.eq_of_val_eq h8); omega
      exact hplace rfl (fun _ => ⟨rfl, hplt⟩) (fun hc => by cases hc) hpl

theorem placesCreditBound_dad_timer {s s' : PLink} {now : U64} {at_ : Usize}
    (hinv : PlacesLinkInv s) (hcb : PlacesCreditBound s)
    (hrun : discovery.Link.dad_timer Effect.Places.placesMem s now at_ = ok s') :
    PlacesCreditBound s' := by
  obtain ⟨_, _, _, ⟨rfl, _⟩ | ⟨_, mid, _, hmid, _, howe⟩⟩ := places_dad_timer_run hrun
  · exact hcb
  · exact placesCreditBound_owe_up (Top.placesLinkInv_copy (s' := mid) hinv
      (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) (by rw [hmid])
      (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) (by rw [hmid])
      (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) (by rw [hmid]))
      (by unfold PlacesCreditBound pending4Count pending6Count at hcb ⊢; rw [hmid]; exact hcb) howe

theorem places_queue_up_push_item {s s' : PLink} {item : OwedUp} {cap : Usize} {b : Bool}
    (hst : s.owed_up_start.val < 32) (hcap : cap = 32#usize)
    (hqu : Link.queue_up Effect.Places.placesMem s item cap = ok (b, s')) :
    s'.owed_up_start = s.owed_up_start ∧
    (∀ k < s'.owed_up_len.val, ∀ x, s'.owed_up.val[(s'.owed_up_start.val + k) % 32]? = some x →
      (k < s.owed_up_len.val ∧ s.owed_up.val[(s.owed_up_start.val + k) % 32]? = some x) ∨
      (b = true ∧ k = s.owed_up_len.val ∧ x = item)) := by
  subst hcap
  cases (LinkEffect.queue_up_effect Effect.Places.placesMem s item 32#usize b s').mp hqu with
  | full => exact ⟨rfl, fun k hk x hg => Or.inl ⟨hk, hg⟩⟩
  | @queued capacity place len ring ring' back hroom hcap hnext hread hwrite hcnt =>
    have hcap32 : capacity = 32#usize := Library.ok_inj (hcap.symm.trans (Effect.Interface.places_up_capacity_eq s))
    subst hcap32
    have hlt32 : s.owed_up_len.val < 32 := hroom
    obtain ⟨p0, hp0, hp0v⟩ := LinkLayerState.ring_at_spec s.owed_up_start s.owed_up_len 32#usize hst hlt32
    have hpeq : place = p0 := Library.ok_inj (hnext.symm.trans hp0)
    have hpm : place.val = (s.owed_up_start.val + s.owed_up_len.val) % 32 := by rw [hpeq, hp0v]; rfl
    have hplt : place.val < 32 := by omega
    have hring_val : (back ring').val = s.owed_up.val.set place.val item := by
      change Array.Insts.CoreConvertAsMutSlice.as_mut s.owed_up = ok (ring, back) at hread
      rw [LinkLayerState.array_as_mut_eq] at hread; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hread
      obtain ⟨s1, hs1, hs1v⟩ := LinkStationSend.ok_of_spec
        (Slice.update_spec s.owed_up.to_slice place item (by simp [Slice.length, Array.val_to_slice, s.owed_up.property]; exact hplt))
      obtain rfl := Library.ok_inj (hwrite.symm.trans hs1)
      have hs : ring'.val = s.owed_up.val.set place.val item := by rw [hs1v]; simp [Slice.set, Slice.setAtNat, Array.val_to_slice]
      rw [LinkLayerState.arrayMutBack_val _ _ (by rw [hs, List.length_set]; exact s.owed_up.property), hs]
    refine ⟨rfl, fun k hk x hg => ?_⟩
    dsimp only at hk hg; rw [hring_val] at hg
    by_cases hke : k = s.owed_up_len.val
    · subst hke
      rw [← hpm, List.getElem?_set_self (by rw [s.owed_up.property]; exact hplt)] at hg
      exact Or.inr ⟨rfl, rfl, (Option.some.inj hg).symm⟩
    · have hklt : k < s.owed_up_len.val := by omega
      have hne : (s.owed_up_start.val + k) % 32 ≠ place.val := by rw [hpm]; omega
      rw [List.getElem?_set_ne hne.symm] at hg
      exact Or.inl ⟨hklt, hg⟩

end RouterProofs.Contained.Link
