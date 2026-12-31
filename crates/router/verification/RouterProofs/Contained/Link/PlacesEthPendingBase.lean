import RouterProofs.Contained.Link.PlacesUpClean
import RouterProofs.Contained.Link.PlacesLookupInTime
import RouterProofs.Contained.Link.PlacesEthSlots
import LinkLayer.Effect.Resolve4
import LinkLayer.Effect.DestinationForSend
import LinkLayer.Effect.RememberNeighbour
import LinkLayer.Effect.Header
import LinkLayer.Effect.Unresolved
import LinkLayer.Effect.Discovery.ClaimOf
import LinkLayer.Top.SendTo

/-! # Preservation of Ethernet pending state across `serve`

Proves that across every link operation invoked inside `Router.serve` (`unblocked`,
`advance`, `deferred`, `header`, `wrap`, `want`, `prepare`, `emit`) under
`PlacesLinkInv`, `ExtraSettleInv`, `LinkUpCleanPoll ms`, `HintCoherent`, and
`OwnV6NonZero` at millisecond `ms`, every pending IPv4/IPv6 hop (together with
its non-empty source condition: `0 < addresses_len` for IPv4, and
`OwnV6SourceOrTentative` for IPv6) remains pending. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link RouterAccept
open RouterProofs.Effect.Places (PLink placesMem)
open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Contained.Link

/-! ## 1. Core predicates and conversion lemmas -/

/-- Every active own IPv6 address row in `l.nd.own` is nonzero, and tentative
entries are never marked anycast. -/
def OwnV6NonZero (l : PLink) : Prop :=
  ∀ j < l.nd.own_len.val, ∀ o, l.nd.own.val[j]? = some o →
    o.address ≠ 0#u128 ∧ (o.state = .Tentative → o.anycast = false)

/-- `l` holds at least one assigned (nonzero, unicast) or tentative IPv6 address. -/
def OwnV6SourceOrTentative (l : PLink) : Prop :=
  ∃ j < l.nd.own_len.val, ∃ o, l.nd.own.val[j]? = some o ∧
    o.address ≠ 0#u128 ∧ o.anycast = false ∧ (o.state = .Assigned ∨ o.state = .Tentative)

/-- `ip` is pending on `l` (IPv4 with an own IPv4 address, or IPv6 with an
assigned or tentative own IPv6 address). -/
def EthHopPending (l : PLink) : fictionet_core.addresses.Address → Prop
  | .V4 a =>
      0 < l.addresses_len.val ∧
      ∃ j < 8, ∃ n, l.neighbours.val[j]? = some n ∧
        n.address = core.num.U32.from_be_bytes a ∧ LinkEffect.isPending n.kept = true
  | .V6 a =>
      OwnV6SourceOrTentative l ∧
      ∃ j < 8, ∃ n, l.nd.cache.val[j]? = some n ∧
        n.address = core.num.U128.from_be_bytes a ∧ isPending6 n = true

/-- IPv4 neighbour-hint coherence (exact form expected by `destination_slot_v4_spec`). -/
def PlacesHintCoherent (s : PLink) : Prop :=
  s.neighbour_hint.until ≠ 0#u64 →
    ∃ n, s.neighbours.val[s.neighbour_hint.at.val]? = some n ∧
      n.kept = .Resolved ∧ n.address = s.neighbour_hint.address ∧
      n.link = s.neighbour_hint.link ∧ n.until = s.neighbour_hint.until

/-- Ethernet link readiness bundle maintained across `Router.serve` at millisecond `ms`. -/
def EthServeReady (ms : Nat) (s : PLink) : Prop :=
  PlacesLinkInv s ∧ RouterProofs.Top.ExtraSettleInv s ∧ LinkUpCleanPoll ms s ∧
    PlacesHintCoherent s ∧ s.now.val ≤ ms ∧ OwnV6NonZero s

/-- Preservation relation across a single link step inside `Router.serve`. -/
def EthServeStepPres (s s' : PLink) : Prop :=
  ∀ ip, EthHopPending s ip → EthHopPending s' ip

theorem ethServeStepPres_refl (s : PLink) : EthServeStepPres s s :=
  fun _ => id

theorem ethServeStepPres_trans {s1 s2 s3 : PLink}
    (h1 : EthServeStepPres s1 s2) (h2 : EthServeStepPres s2 s3) :
    EthServeStepPres s1 s3 :=
  fun ip hp => h2 ip (h1 ip hp)

theorem ownV6NonZero_of_fields {s s' : PLink} (h : OwnV6NonZero s)
    (hown : s'.nd.own = s.nd.own) (hownlen : s'.nd.own_len = s.nd.own_len) :
    OwnV6NonZero s' := by
  intro j hj o hg; rw [hownlen] at hj; rw [hown] at hg; exact h j hj o hg

theorem ownV6SourceOrTentative_of_fields {s s' : PLink} (h : OwnV6SourceOrTentative s)
    (hown : s'.nd.own = s.nd.own) (hownlen : s'.nd.own_len = s.nd.own_len) :
    OwnV6SourceOrTentative s' := by
  obtain ⟨j, hj, o, hg, hne, hna, hst⟩ := h
  exact ⟨j, hownlen.symm ▸ hj, o, hown.symm ▸ hg, hne, hna, hst⟩

theorem ethServeStepPres_of_fields {s s' : PLink}
    (hnb : s'.neighbours = s.neighbours) (had : s'.addresses_len = s.addresses_len)
    (hc : s'.nd.cache = s.nd.cache)
    (hown : s'.nd.own = s.nd.own) (hownlen : s'.nd.own_len = s.nd.own_len) :
    EthServeStepPres s s' := by
  intro ip hp
  cases ip with
  | V4 a => rw [EthHopPending, had, hnb]; exact hp
  | V6 a => exact ⟨ownV6SourceOrTentative_of_fields hp.1 hown hownlen, by rw [hc]; exact hp.2⟩

theorem hintCoherent_of_fields {s s' : PLink} (h : PlacesHintCoherent s)
    (hnb : s'.neighbours = s.neighbours) (hh : s'.neighbour_hint = s.neighbour_hint) :
    PlacesHintCoherent s' := by
  intro hnz; rw [hh] at hnz ⊢; rw [hnb]; exact h hnz

theorem ethHopPending_v4_to_pending {p : Nat} {l : PLink} {a : Std.Array U8 4#usize}
    (h : EthHopPending l (.V4 a)) :
    0 < l.addresses_len.val ∧ IsPendingOnLink p l (p, a.val) := by
  obtain ⟨haddr, j, hj, n, hn, hna, hpn⟩ := h
  exact ⟨haddr, rfl, Or.inl ⟨j, hj, n, hn, hpn, by rw [hna, AddressOctets.u32_to_from]⟩⟩

theorem ethHopPending_v6_to_pending {p : Nat} {l : PLink} {a : Std.Array U8 16#usize}
    (h : EthHopPending l (.V6 a)) :
    IsPendingOnLink p l (p, a.val) := by
  obtain ⟨_, j, hj, n, hn, hna, hpn⟩ := h
  exact ⟨rfl, Or.inr ⟨j, hj, n, hn, hpn, by rw [hna, AddressOctets.u128_to_from]⟩⟩

/-! ## 2. Source-address, `header .Later`, and `victim` helpers -/

private theorem assigned_source_loop_ne_zero (owned : Slice nd.Own) :
    ∀ (k : Nat) (at_ : Usize) {src : U128}, owned.length - at_.val = k → at_.val ≤ owned.length →
      nd.Nd.assigned_source_loop owned at_ = ok src → src ≠ 0#u128 →
      ∃ j, at_.val ≤ j ∧ j < owned.length ∧ ∃ o, owned.val[j]? = some o ∧
        o.address = src ∧ o.state = .Assigned ∧ o.anycast = false := by
  intro k; induction k with
  | zero =>
    intro at_ src _ _ hr hne
    rw [nd.Nd.assigned_source_loop.eq_1, ite_eq_right (by scalar_tac)] at hr
    exact absurd (Library.ok_inj hr).symm hne
  | succ k ih =>
    intro at_ src _ _ hr hne
    have hlt : at_ < Slice.len owned := by scalar_tac
    rw [nd.Nd.assigned_source_loop.eq_1, ite_eq_left hlt] at hr
    obtain ⟨o, ho, hr⟩ := Library.bind_ok_inv hr
    obtain ⟨o0, ho0, ho0v⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec owned at_ (by omega))
    obtain rfl := Library.ok_inj (ho.symm.trans ho0)
    have hget : owned.val[at_.val]? = some o := by
      rw [List.getElem?_eq_getElem (by simpa [Slice.length] using (by omega : at_.val < owned.length)), ho0v]
    cases hs : o.state with
    | Assigned =>
      rw [hs] at hr
      cases ha : o.anycast with
      | false =>
        rw [ha] at hr; simp only [Std.bind_ok, Bool.false_eq_true, not_false_eq_true, decide_true, Bool.and_true, ↓reduceIte] at hr
        obtain rfl := Library.ok_inj hr
        exact ⟨at_.val, Nat.le_refl _, by omega, o, hget, rfl, hs, ha⟩
      | true =>
        rw [ha] at hr; simp only [Std.bind_ok, not_true_eq_false, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hr
        obtain ⟨nxt, hnxt, hr⟩ := Library.bind_ok_inv hr
        have hnxtv : nxt.val = at_.val + 1 := by rw [Library.add_val hnxt]; rfl
        obtain ⟨j, hj1, hj2, o', hg', ha', hs', hna'⟩ := ih nxt (by omega) (by omega) hr hne
        exact ⟨j, by omega, hj2, o', hg', ha', hs', hna'⟩
    | Tentative | Duplicate =>
      rw [hs] at hr; simp only [Std.bind_ok, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hr
      obtain ⟨nxt, hnxt, hr⟩ := Library.bind_ok_inv hr
      have hnxtv : nxt.val = at_.val + 1 := by rw [Library.add_val hnxt]; rfl
      obtain ⟨j, hj1, hj2, o', hg', ha', hs', hna'⟩ := ih nxt (by omega) (by omega) hr hne
      exact ⟨j, by omega, hj2, o', hg', ha', hs', hna'⟩

private theorem assigned_source_loop_zero_no_assigned (owned : Slice nd.Own)
    (hnz : ∀ j < owned.length, ∀ o, owned.val[j]? = some o → o.address ≠ 0#u128) :
    ∀ (k : Nat) (at_ : Usize), owned.length - at_.val = k → at_.val ≤ owned.length →
      nd.Nd.assigned_source_loop owned at_ = ok 0#u128 →
      ∀ j, at_.val ≤ j → j < owned.length → ∀ o, owned.val[j]? = some o →
        ¬ (o.state = .Assigned ∧ o.anycast = false) := by
  intro k; induction k with
  | zero =>
    intro at_ _ _ _ j hj1 hj2; omega
  | succ k ih =>
    intro at_ _ _ hr j hj1 hj2 o hg
    have hlt : at_ < Slice.len owned := by scalar_tac
    rw [nd.Nd.assigned_source_loop.eq_1, ite_eq_left hlt] at hr
    obtain ⟨o0, ho0, hr⟩ := Library.bind_ok_inv hr
    obtain ⟨o1, ho1, ho1v⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec owned at_ (by omega))
    obtain rfl := Library.ok_inj (ho0.symm.trans ho1)
    have hget0 : owned.val[at_.val]? = some o0 := by
      rw [List.getElem?_eq_getElem (by simpa [Slice.length] using (by omega : at_.val < owned.length)), ho1v]
    cases hs0 : o0.state with
    | Assigned =>
      rw [hs0] at hr
      cases ha0 : o0.anycast with
      | false =>
        rw [ha0] at hr; simp only [Std.bind_ok, Bool.false_eq_true, not_false_eq_true, decide_true, Bool.and_true, ↓reduceIte] at hr
        exact absurd (Library.ok_inj hr) (hnz at_.val (by omega) o0 hget0)
      | true =>
        rw [ha0] at hr; simp only [Std.bind_ok, not_true_eq_false, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hr
        obtain ⟨nxt, hnxt, hr⟩ := Library.bind_ok_inv hr
        have hnxtv : nxt.val = at_.val + 1 := by rw [Library.add_val hnxt]; rfl
        by_cases hja : j = at_.val
        · subst hja; rw [hget0] at hg; obtain rfl := Option.some.inj hg; rw [ha0]; simp
        · exact ih nxt (by omega) (by omega) hr j (by omega) hj2 o hg
    | Tentative | Duplicate =>
      rw [hs0] at hr; simp only [Std.bind_ok, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hr
      obtain ⟨nxt, hnxt, hr⟩ := Library.bind_ok_inv hr
      have hnxtv : nxt.val = at_.val + 1 := by rw [Library.add_val hnxt]; rfl
      by_cases hja : j = at_.val
      · subst hja; rw [hget0] at hg; obtain rfl := Option.some.inj hg; rw [hs0]; simp
      · exact ih nxt (by omega) (by omega) hr j (by omega) hj2 o hg

private theorem has_tentative_loop_iff (owned : Slice nd.Own) :
    ∀ (k : Nat) (at_ : Usize), owned.length - at_.val = k → at_.val ≤ owned.length →
      (nd.Nd.has_tentative_loop owned at_ = ok true ↔
        ∃ j, at_.val ≤ j ∧ j < owned.length ∧ ∃ o, owned.val[j]? = some o ∧ o.state = .Tentative) := by
  intro k; induction k with
  | zero =>
    intro at_ _ _
    rw [nd.Nd.has_tentative_loop.eq_1, ite_eq_right (by scalar_tac)]
    constructor
    · intro h; cases Library.ok_inj h
    · rintro ⟨j, h1, h2, _⟩; omega
  | succ k ih =>
    intro at_ _ _
    have hlt : at_ < Slice.len owned := by scalar_tac
    rw [nd.Nd.has_tentative_loop.eq_1, ite_eq_left hlt]
    obtain ⟨o0, ho0, ho0v⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec owned at_ (by omega))
    rw [ho0, Std.bind_ok]
    have hget0 : owned.val[at_.val]? = some o0 := by
      rw [List.getElem?_eq_getElem (by simpa [Slice.length] using (by omega : at_.val < owned.length)), ho0v]
    cases hs0 : o0.state with
    | Tentative =>
      simp only [Std.bind_ok, ↓reduceIte, true_iff]
      exact ⟨at_.val, Nat.le_refl _, by omega, o0, hget0, hs0⟩
    | Assigned | Duplicate =>
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ (Slice.len owned) hlt
      simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte, hnxt]
      rw [ih nxt (by omega) (by omega)]
      constructor
      · rintro ⟨j, hj1, hj2, o, hg, hs⟩; exact ⟨j, by omega, hj2, o, hg, hs⟩
      · rintro ⟨j, hj1, hj2, o, hg, hs⟩
        by_cases hja : j = at_.val
        · subst hja; rw [hget0] at hg; obtain rfl := Option.some.inj hg; rw [hs0] at hs; cases hs
        · exact ⟨j, by omega, hj2, o, hg, hs⟩

theorem places_ownV6SourceOrTentative_of_checks {s : PLink} {src : U128} {tent : Bool}
    (hinv : PlacesLinkInv s) (hnz : OwnV6NonZero s)
    (hsrc : nd.Nd.assigned_source placesMem s.nd = ok src)
    (htent : nd.Nd.has_tentative placesMem s.nd = ok tent)
    (hsome : ¬ (src = 0#u128 ∧ tent = false)) :
    OwnV6SourceOrTentative s := by
  unfold nd.Nd.assigned_source at hsrc
  unfold nd.Nd.has_tentative at htent
  obtain ⟨owned, howned, hsrc⟩ := Library.bind_ok_inv hsrc
  obtain ⟨owned2, howned2, htent⟩ := Library.bind_ok_inv htent
  obtain rfl := Library.ok_inj (howned.symm.trans howned2)
  obtain ⟨holen, hoget⟩ := Top.places_nd_owned_spec hinv.own_len_le howned
  by_cases hsrc0 : src = 0#u128
  · have ht : tent = true := by cases tent with | true => rfl | false => exact absurd ⟨hsrc0, rfl⟩ hsome
    subst ht
    obtain ⟨j, _, hj, o, hg, hst⟩ :=
      (has_tentative_loop_iff owned owned.length 0#usize (by simp) (Nat.zero_le _)).mp htent
    have hj' : j < s.nd.own_len.val := by simpa [Slice.length] using holen ▸ hj
    have hgs : s.nd.own.val[j]? = some o := by rw [← hoget j hj']; exact hg
    have ⟨hne, hna⟩ := hnz j hj' o hgs
    exact ⟨j, hj', o, hgs, hne, hna hst, Or.inr hst⟩
  · obtain ⟨j, _, hj, o, hg, ha, hst, hna⟩ :=
      assigned_source_loop_ne_zero owned owned.length 0#usize (by simp) (Nat.zero_le _) hsrc hsrc0
    have hj' : j < s.nd.own_len.val := by simpa [Slice.length] using holen ▸ hj
    have hgs : s.nd.own.val[j]? = some o := by rw [← hoget j hj']; exact hg
    exact ⟨j, hj', o, hgs, ha.symm ▸ hsrc0, hna, Or.inl hst⟩

theorem places_ownV6SourceOrTentative_not_none {s : PLink}
    (hinv : PlacesLinkInv s) (hnz : OwnV6NonZero s) (hsrc_t : OwnV6SourceOrTentative s)
    (hsrc : nd.Nd.assigned_source placesMem s.nd = ok 0#u128)
    (htent : nd.Nd.has_tentative placesMem s.nd = ok false) : False := by
  unfold nd.Nd.assigned_source at hsrc
  unfold nd.Nd.has_tentative at htent
  obtain ⟨owned, howned, hsrc⟩ := Library.bind_ok_inv hsrc
  obtain ⟨owned2, howned2, htent⟩ := Library.bind_ok_inv htent
  obtain rfl := Library.ok_inj (howned.symm.trans howned2)
  obtain ⟨holen, hoget⟩ := Top.places_nd_owned_spec hinv.own_len_le howned
  obtain ⟨j, hj, o, hgs, _, hna, hst⟩ := hsrc_t
  have hjo : j < owned.length := by rw [holen]; exact hj
  have hgo : owned.val[j]? = some o := by rw [hoget j hj]; exact hgs
  rcases hst with hass | htent_s
  · exact assigned_source_loop_zero_no_assigned owned
      (fun i hi o' hg' => by
        have hi' : i < s.nd.own_len.val := by simpa [Slice.length] using holen ▸ hi
        exact (hnz i hi' o' (by rw [← hoget i hi']; exact hg')).1)
      owned.length 0#usize (by simp) (Nat.zero_le _) hsrc j (Nat.zero_le _) hjo o hgo ⟨hass, hna⟩
  · have htr := (has_tentative_loop_iff owned owned.length 0#usize (by simp) (Nat.zero_le _)).mpr
      ⟨j, Nat.zero_le _, hjo, o, hgo, htent_s⟩
    cases Library.ok_inj (htent.symm.trans htr)

private theorem places_first_empty_zero {s : PLink} {empty : Usize}
    (hfe : nd.Nd.first_empty placesMem s.nd = ok empty) (hlt : empty.val < 8) :
    ∃ n, s.nd.cache.val[empty.val]? = some n ∧ n.address = 0#u128 := by
  unfold nd.Nd.first_empty at hfe
  obtain ⟨sl, hsl, hfe⟩ := Library.bind_ok_inv hfe
  change Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.cache = ok sl at hsl
  rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
  have hloop : ∀ (k : Nat) (at_ : Usize), 8 - at_.val = k → at_.val ≤ 8 →
      nd.Nd.first_empty_loop s.nd.cache.to_slice at_ = ok empty →
      ∃ n, s.nd.cache.val[empty.val]? = some n ∧ n.address = 0#u128 := by
    intro k; induction k with
    | zero =>
      intro at_ _ _ hr
      rw [nd.Nd.first_empty_loop.eq_1, ite_eq_right (by simp [Slice.len, Array.val_to_slice, s.nd.cache.property]; scalar_tac)] at hr
      have heq := Library.ok_inj hr
      have : empty.val = 8 := by rw [← heq]; simp [Slice.len, Array.val_to_slice, s.nd.cache.property]
      omega
    | succ k ih =>
      intro at_ _ _ hr
      have hlt_sl : at_ < Slice.len s.nd.cache.to_slice := by
        simp [Slice.len, Array.val_to_slice, s.nd.cache.property]; scalar_tac
      rw [nd.Nd.first_empty_loop.eq_1, ite_eq_left hlt_sl] at hr
      obtain ⟨n, hn, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨_, hget⟩ := places_slice_get_eq s.nd.cache hn
      by_cases h0 : n.address = 0#u128
      · rw [ite_eq_left h0] at hr; obtain rfl := Library.ok_inj hr; exact ⟨n, hget, h0⟩
      · rw [ite_eq_right h0] at hr; obtain ⟨nxt, hnxt, hr⟩ := Library.bind_ok_inv hr
        have hnxtv : nxt.val = at_.val + 1 := by rw [Library.add_val hnxt]; rfl
        exact ih nxt (by omega) (by omega) hr
  exact hloop 8 0#usize rfl (by decide) hfe

private theorem places_victim_not_pending {s : PLink} {claim : nd.Claim} {slot : Usize}
    {before : nd.Neighbour6}
    (hclaim : claim ≠ .Router)
    (hvic : nd.Nd.victim placesMem s.nd claim = ok slot) (hne : slot ≠ 8#usize)
    (hget : s.nd.cache.val[slot.val]? = some before) :
    isPending6 before = false := by
  unfold nd.Nd.victim at hvic
  rw [Effect.Interface.places_cache_len_eq, Std.bind_ok] at hvic
  obtain ⟨empty, hfe, hvic⟩ := Library.bind_ok_inv hvic
  by_cases hem : empty < 8#usize
  · rw [ite_eq_left hem] at hvic; obtain rfl := Library.ok_inj hvic
    obtain ⟨n, hgn, h0⟩ := places_first_empty_zero hfe (by scalar_tac)
    rw [hget] at hgn; obtain rfl := Option.some.inj hgn
    simp [isPending6, h0]
  · rw [ite_eq_right hem] at hvic
    obtain ⟨sl, hsl, hvic⟩ := Library.bind_ok_inv hvic
    change Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.cache = ok sl at hsl
    rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
    have hloop : ∀ (k : Nat) (best : Usize) (best_rank : U8) (best_age : U64) (at_ : Usize),
        8 - at_.val = k → at_.val ≤ 8 →
        (best = 8#usize ∨ (best.val < 8 ∧ ∀ n, s.nd.cache.val[best.val]? = some n → isPending6 n = false)) →
        nd.Nd.victim_loop placesMem s.nd.own s.nd.own_len s.nd.cache s.nd.routers
          s.nd.base_reachable_ms s.nd.reachable_ms s.nd.retrans_ms s.nd.cur_hop_limit s.nd.link_mtu
          s.nd.dad_transmits s.nd.solicitations s.nd.solicit_at s.nd.random s.nd.nonces
          s.nd.generation s.nd.router_told s.nd.router_next s.nd.dests s.nd.enabled s.nd.enabled_at
          s.nd.rs_delay s.nd.last_rs s.nd.ns_unheld s.nd.dest_next claim 8#usize s.nd.cache.to_slice
          best best_rank best_age at_ = ok slot →
        slot = 8#usize ∨ (slot.val < 8 ∧ ∀ n, s.nd.cache.val[slot.val]? = some n → isPending6 n = false) := by
      intro k; induction k with
      | zero =>
        intro best _ _ at_ _ _ hbest hr
        rw [nd.Nd.victim_loop.eq_1, ite_eq_right (by scalar_tac)] at hr
        obtain rfl := Library.ok_inj hr; exact hbest
      | succ k ih =>
        intro best best_rank best_age at_ _ _ hbest hr
        have hlt : at_ < 8#usize := by scalar_tac
        rw [nd.Nd.victim_loop.eq_1, ite_eq_left hlt] at hr
        obtain ⟨n, hn, hr⟩ := Library.bind_ok_inv hr
        obtain ⟨_, hgn⟩ := places_slice_get_eq s.nd.cache hn
        obtain ⟨rank, hrank, hr⟩ := Library.bind_ok_inv hr
        obtain ⟨b, _, hr⟩ := Library.bind_ok_inv hr
        obtain ⟨age, _, hr⟩ := Library.bind_ok_inv hr
        obtain ⟨b1, hb1, hr⟩ := Library.bind_ok_inv hr
        obtain ⟨⟨best1, br1, ba1⟩, hpick, hr⟩ := Library.bind_ok_inv hr
        simp only [Std.uncurry_apply_pair] at hr
        obtain ⟨at1, hat1, hr⟩ := Library.bind_ok_inv hr
        have hat1v : at1.val = at_.val + 1 := by rw [Library.add_val hat1]; rfl
        have hbest1 : best1 = 8#usize ∨ (best1.val < 8 ∧ ∀ m, s.nd.cache.val[best1.val]? = some m → isPending6 m = false) := by
          split at hpick
          · rename_i hcond
            obtain ⟨rfl, _, _⟩ := Library.ok_triple_inj hpick
            right; refine ⟨by scalar_tac, fun m hgm => ?_⟩
            rw [hgn] at hgm; obtain rfl := Option.some.inj hgm
            have hb1t : b1 = true := by simp only [Bool.and_eq_true] at hcond; exact hcond.1.2
            cases hp : isPending6 n with
            | false => rfl
            | true =>
              exfalso
              obtain ⟨_, hnf, hinc⟩ := (isPending6_eq_true n).mp hp
              unfold nd.place_rank at hrank
              simp only [hnf, Bool.false_eq_true, ↓reduceIte] at hrank
              obtain ⟨_, _, hrank⟩ := Library.bind_ok_inv hrank
              rw [hinc] at hrank; obtain rfl := Library.ok_inj hrank
              unfold nd.may_take at hb1
              cases claim with
              | Router => exact hclaim rfl
              | Peer => simp only [hb1t, ok.injEq] at hb1; cases hb1
              | Send => simp only [hb1t, ok.injEq] at hb1; cases hb1
          · obtain ⟨rfl, _, _⟩ := Library.ok_triple_inj hpick; exact hbest
        exact ih best1 br1 ba1 at1 (by omega) (by omega) hbest1 hr
    rcases hloop 8 8#usize nd.PLACE_RANKS core.num.U64.MAX 0#usize rfl (by decide) (Or.inl rfl) hvic with h8 | ⟨_, hfn⟩
    · exact absurd h8 hne
    · exact hfn before hget

/-! ## 3. `apply6` and `timers` preservation of `EthServeStepPres` -/

private theorem places_give_up_place_fields {s s' : PLink} {row : nd.Neighbour6} {b : Bool}
    (hgive : discovery.Link.give_up_place placesMem s row = ok (b, s')) :
    s'.neighbours = s.neighbours ∧ s'.addresses_len = s.addresses_len ∧
      s'.neighbour_hint = s.neighbour_hint ∧ s'.nd.cache = s.nd.cache ∧
      s'.nd.own = s.nd.own ∧ s'.nd.own_len = s.nd.own_len := by
  cases (LinkEffect.give_up_place_effect placesMem s row b s').mp hgive with
  | idle _ => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | resolving _ _ _ hqu =>
    have hkq := LinkEffect.queue_up_keeps_parts placesMem hqu
    exact ⟨hkq .neighbours (by decide), hkq .addressesLen (by decide),
      hkq .neighbourHint (by decide), hkq .ndCache (by decide),
      hkq .ndOwn (by decide), hkq .ndOwnLen (by decide)⟩

theorem places_apply6_ethServeStepPres {s s' : PLink} {now : U64} {addr : U128}
    {aft : Option nd.Entry} {act : nd.Actions} {cf : discovery.Confirmed}
    (hinv : PlacesLinkInv s) (hcoh : PlacesHintCoherent s)
    (hnou : act.queued ≠ .Unreachable)
    (hkeep_pend : ∀ en, aft = some en →
      (∃ n ∈ s.nd.cache.val, n.address = addr ∧ isPending6 n = true) → en.reach = .Incomplete)
    (hno_forget_pend : aft = none →
      ∀ n ∈ s.nd.cache.val, n.address = addr → isPending6 n = false)
    (happ : discovery.Link.apply6 placesMem s now addr aft act cf = ok s') :
    EthServeStepPres s s' ∧ PlacesHintCoherent s' ∧
      s'.addresses_len = s.addresses_len ∧ s'.nd.own = s.nd.own ∧ s'.nd.own_len = s.nd.own_len := by
  have hrouters : ∀ {r1 : PLink}, LinkEffect.Apply6Routers placesMem s addr act.routers r1 →
      PlacesLinkInv r1 ∧ EthServeStepPres s r1 ∧ PlacesHintCoherent r1 ∧
        r1.addresses_len = s.addresses_len ∧ r1.nd.own = s.nd.own ∧ r1.nd.own_len = s.nd.own_len ∧ r1.nd.cache = s.nd.cache := by
    intro r1 hr
    cases hr with
    | keep => exact ⟨hinv, ethServeStepPres_refl s, hcoh, rfl, rfl, rfl, rfl⟩
    | remove _ hrem =>
      obtain ⟨hi1, hfr⟩ := places_remove_router_frame hinv hrem
      exact ⟨hi1, ethServeStepPres_of_fields (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]),
        hintCoherent_of_fields hcoh (by rw [hfr]) (by rw [hfr]),
        by rw [hfr], by rw [hfr], by rw [hfr], by rw [hfr]⟩
  cases (LinkEffect.apply6_effect placesMem s now addr aft act cf s').mp happ with
  | unreachable _ hu _ => exact absurd hu hnou
  | @kept s1 pl len hsettle hrest =>
    obtain ⟨hi1, hpres1, hcoh1, had1, hown1, hownl1, hcache1⟩ := hrouters hsettle.routers
    have hlen8 : len = 8#usize := Library.ok_inj (hsettle.size.symm.trans (Effect.Interface.places_cache_len_eq s1.nd))
    subst hlen8
    have hplace_ok : ∀ {fresh : Bool} {slot : Usize} {sl : Slice nd.Neighbour6}
        {before : nd.Neighbour6} {s2 : PLink} {same : Bool} {since deadline : U64}
        {sent : U8} {spacedFrom : When} {en : nd.Entry},
        aft = some en →
        (fresh = true → isPending6 before = false) →
        (fresh = false → slot = pl ∧ pl ≠ 8#usize) →
        LinkEffect.Apply6Place placesMem s1 now addr en act cf fresh slot sl before s2 same since deadline sent spacedFrom s' →
        EthServeStepPres s s' ∧ PlacesHintCoherent s' ∧
          s'.addresses_len = s.addresses_len ∧ s'.nd.own = s.nd.own ∧ s'.nd.own_len = s.nd.own_len := by
      intro fresh slot sl before s2 same since deadline sent spacedFrom en haft hfresh_np hnf hpl
      have hsr := hpl.slice
      change Array.Insts.CoreConvertAsRefSlice.as_ref s1.nd.cache = ok sl at hsr
      rw [LinkLayerState.array_as_ref_eq] at hsr; obtain rfl := Library.ok_inj hsr
      obtain ⟨hslot_lt, hget_bef⟩ := places_slice_get_eq s1.nd.cache hpl.row
      have hslot8 : slot.val < 8 := by rw [s1.nd.cache.property] at hslot_lt; exact hslot_lt
      have hev : EthServeStepPres s1 s2 ∧ PlacesHintCoherent s2 ∧
          s2.addresses_len = s1.addresses_len ∧ s2.nd.own = s1.nd.own ∧ s2.nd.own_len = s1.nd.own_len ∧ s2.nd.cache = s1.nd.cache := by
        cases hpl.evict with
        | keep _ => exact ⟨ethServeStepPres_refl s1, hcoh1, rfl, rfl, rfl, rfl⟩
        | note _ _ hgive hnote =>
          obtain ⟨hnbg, hadg, hnhg, hncg, howng, hownlg⟩ := places_give_up_place_fields hgive
          unfold discovery.Link.note_ns_evicted at hnote
          obtain ⟨_, _, hnote⟩ := Library.bind_ok_inv hnote; obtain rfl := Library.ok_inj hnote
          exact ⟨ethServeStepPres_of_fields hnbg hadg hncg howng hownlg,
            hintCoherent_of_fields hcoh1 hnbg hnhg, hadg, howng, hownlg, hncg⟩
      obtain ⟨_, _, _, hmut, hupd, hkfin, _⟩ := LinkEffect.finish_apply6_writes placesMem hpl.finish
      change Array.Insts.CoreConvertAsMutSlice.as_mut s2.nd.cache = ok (_, _) at hmut
      rw [LinkLayerState.array_as_mut_eq] at hmut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut
      let newRow : nd.Neighbour6 :=
        { address := addr, entry := en, since, deadline, sent, failed := false,
          want_ns := LinkEffect.apply6WantNs act.solicit (LinkEffect.apply6Moved fresh before same) before.want_ns,
          ns_spaced_from := spacedFrom,
          confirmed := LinkEffect.apply6Confirmed now en.reach fresh before
            (LinkEffect.apply6Restamp (LinkEffect.apply6Moved fresh before same) cf en.reach act.solicit) }
      obtain ⟨wr', hwr', hwr'v⟩ := LinkStationSend.ok_of_spec
        (Slice.update_spec s2.nd.cache.to_slice slot newRow (by simp [Slice.length, Array.val_to_slice, s2.nd.cache.property]; exact hslot8))
      obtain rfl := Library.ok_inj (hupd.symm.trans hwr')
      have hcache' : s'.nd.cache.val = s2.nd.cache.val.set slot.val newRow := by
        rw [hkfin.nd_cache]; dsimp only
        rw [LinkLayerState.arrayMutBack_val _ _ (by rw [hwr'v, Slice.set_val_eq, List.length_set]; simp [Array.val_to_slice, s2.nd.cache.property]),
          hwr'v, Slice.set_val_eq, Array.val_to_slice]
      have hpres2 : EthServeStepPres s2 s' := by
        intro ip hp
        cases ip with
        | V4 a => rw [EthHopPending, hkfin.addresses_len, hkfin.neighbours]; exact hp
        | V6 a =>
          obtain ⟨hown2, j, hj, n, hgn, hna, hpn⟩ := hp
          refine ⟨ownV6SourceOrTentative_of_fields hown2 hkfin.nd_own hkfin.nd_own_len, ?_⟩
          by_cases hjs : j = slot.val
          · subst hjs
            rw [hev.2.2.2.2.2, hget_bef] at hgn; obtain rfl := Option.some.inj hgn
            cases hfr : fresh with
            | true =>
              have hnp := hfresh_np hfr; rw [hnp] at hpn; cases hpn
            | false =>
              obtain ⟨hsl_eq, hplne⟩ := hnf hfr
              have hpl8 : pl.val < 8 := by
                have hle := (Top.places_nd_place_spec hsettle.place).1
                have hne : pl.val ≠ 8 := fun hc => hplne (UScalar.eq_of_val_eq hc); omega
              obtain ⟨ha0, hmap⟩ := (Top.places_nd_place_spec hsettle.place).2.1 hpl8
              rw [← hsl_eq, hget_bef] at hmap
              have hba : before.address = addr := Option.some.inj hmap
              have henr : en.reach = .Incomplete :=
                hkeep_pend en haft ⟨before, hcache1 ▸ List.mem_of_getElem? hget_bef, hba, hpn⟩
              refine ⟨slot.val, hslot8, newRow, ?_, hba.symm.trans hna, (isPending6_eq_true newRow).mpr ⟨ha0, rfl, henr⟩⟩
              rw [hcache', List.getElem?_set_self (by rw [s2.nd.cache.property]; exact hslot8)]
          · refine ⟨j, hj, n, ?_, hna, hpn⟩
            rw [hcache', List.getElem?_set_ne (Ne.symm hjs)]; exact hgn
      exact ⟨ethServeStepPres_trans hpres1 (ethServeStepPres_trans hev.1 hpres2),
        hintCoherent_of_fields hev.2.1 hkfin.neighbours hkfin.neighbour_hint,
        hkfin.addresses_len.trans (hev.2.2.1.trans had1),
        hkfin.nd_own.trans (hev.2.2.2.1.trans hown1),
        hkfin.nd_own_len.trans (hev.2.2.2.2.1.trans hownl1)⟩
    cases hrest with
    | absent _ | full _ _ _ => exact ⟨hpres1, hcoh1, had1, hown1, hownl1⟩
    | evictRefused _ _ _ _ _ _ _ _ hgive =>
      obtain ⟨hnbg, hadg, hnhg, hncg, howng, hownlg⟩ := places_give_up_place_fields hgive
      exact ⟨ethServeStepPres_trans hpres1 (ethServeStepPres_of_fields hnbg hadg hncg howng hownlg),
        hintCoherent_of_fields hcoh1 hnbg hnhg,
        hadg.trans had1, howng.trans hown1, hownlg.trans hownl1⟩
    | forget hfound hforg =>
      obtain ⟨hfr, hcache'⟩ := places_forget6_cache_frame hfound.1 hforg
      have hpres2 : EthServeStepPres s1 s' := by
        intro ip hp
        cases ip with
        | V4 a =>
          rw [EthHopPending, show s'.addresses_len = s1.addresses_len by rw [hfr],
            show s'.neighbours = s1.neighbours by rw [hfr]]
          exact hp
        | V6 a =>
          obtain ⟨hown1, j, hj, n, hgn, hna, hpn⟩ := hp
          refine ⟨ownV6SourceOrTentative_of_fields hown1 (by rw [hfr]) (by rw [hfr]), ?_⟩
          by_cases hjp : j = pl.val
          · subst hjp
            obtain ⟨_, hmap⟩ := (Top.places_nd_place_spec hsettle.place).2.1 hfound.1
            rw [hgn] at hmap
            have hba : n.address = addr := Option.some.inj hmap
            have hfp := hno_forget_pend rfl n (hcache1 ▸ List.mem_of_getElem? hgn) hba
            rw [hpn] at hfp; cases hfp
          · refine ⟨j, hj, n, ?_, hna, hpn⟩
            rw [hcache', List.getElem?_set_ne (Ne.symm hjp)]; exact hgn
      exact ⟨ethServeStepPres_trans hpres1 hpres2,
        hintCoherent_of_fields hcoh1 (by rw [hfr]) (by rw [hfr]),
        (by rw [hfr] : s'.addresses_len = s1.addresses_len).trans had1,
        (by rw [hfr] : s'.nd.own = s1.nd.own).trans hown1,
        (by rw [hfr] : s'.nd.own_len = s1.nd.own_len).trans hownl1⟩
    | fresh _ hclaim hvic hne hpl =>
      have hcl_ne : ∀ c, discovery.Link.claim_of placesMem s1 addr act.solicit = ok c → c ≠ nd.Claim.Router := by
        intro c hc
        cases (LinkEffect.claim_of_effect placesMem s1 addr act.solicit c).mp hc with
        | router hrt =>
          have hf := Top.places_nd_is_router_false s1 addr hi1
          rw [hf] at hrt; cases Library.ok_inj hrt
        | peer _ _ => intro h; cases h
        | send _ _ => intro h; cases h
      have hsr := hpl.slice
      change Array.Insts.CoreConvertAsRefSlice.as_ref s1.nd.cache = ok _ at hsr
      rw [LinkLayerState.array_as_ref_eq] at hsr; obtain rfl := Library.ok_inj hsr
      obtain ⟨_, hget_b⟩ := places_slice_get_eq s1.nd.cache hpl.row
      exact hplace_ok rfl (fun _ => places_victim_not_pending (hcl_ne _ hclaim) hvic hne hget_b) (fun h => by cases h) hpl
    | update hne hpl => exact hplace_ok rfl (fun h => by cases h) (fun _ => ⟨rfl, hne⟩) hpl

theorem places_timers_ethServeStepPres {s s' : PLink} {now : U64} {ms : Nat}
    (hready : EthServeReady ms s) (hnow_eq : now.val = min ms (U64.max - 1))
    (hrun : discovery.Link.timers placesMem s now = ok s') :
    EthServeReady ms s' ∧ EthServeStepPres s s' ∧
      (OwnV6SourceOrTentative s → OwnV6SourceOrTentative s') := by
  have hnow_le : now.val ≤ ms := by omega
  obtain ⟨hinv, hextra, hup, hcoh, hs_now, hnz⟩ := hready
  have hup' : LinkUpCleanPoll ms s' := by
    obtain ⟨hnu', hndf', hnb', had', hdue'⟩ := places_timers_noUnreach hinv hextra hnow_le hup.1 hup.2.1 hrun
    exact ⟨hnu', hndf', noDueFailV4_of_fields hup.2.2.1 hnb' had' hdue',
      places_noDueForgetNoSource_timers hinv hextra hup.2.2.2.1 hnow_eq hrun,
      places_noDueUnsendable6_timers hinv hextra hup.2.2.2.2 hnow_le hrun⟩
  have hinv' := (Top.places_timers_inv hinv hrun).1
  have hnow' := (Top.places_timers_inv hinv hrun).2
  have hextra' := (Top.places_timers_extra_inv hinv hextra hrun).1
  obtain ⟨own, cache, routers, due, hl0, hl1, hl2, _, rfl⟩ := LinkEffect.timers_steps placesMem hrun
  -- Loop 0: DAD timers only promote `.Tentative` -> `.Assigned` (preserving `address` and `own_len`).
  obtain ⟨hi0, hx0, hup0, hcoh0, hnz0, hpres0, hsot0⟩ :=
    places_timers_loop0_keeps
      (P := fun _ st => PlacesLinkInv st ∧ Top.ExtraSettleInv st ∧
        (OwedUpNoUnreach placesMem st ∧ NoDueFailV6 placesMem ms st ∧ NoDueFailV4 ms st ∧ NoDueUnsendable6 ms st) ∧
        PlacesHintCoherent st ∧ OwnV6NonZero st ∧ EthServeStepPres s st ∧
        (OwnV6SourceOrTentative s → OwnV6SourceOrTentative st))
      ⟨hinv, hextra, ⟨hup.1, hup.2.1, hup.2.2.1, hup.2.2.2.2⟩, hcoh, hnz, ethServeStepPres_refl s, id⟩
      (fun st at_ _ hlt _ ⟨hi, hx, hc, hch, hnz0, hpr, hsot⟩ =>
        ⟨fun _ => ⟨hi, hx, hc, hch, hnz0, hpr, hsot⟩, fun s1 _ _ hs1 => by
          obtain ⟨hi1, _, hlen1⟩ := Top.places_dad_timer_inv hi hs1
          obtain ⟨hx1, _⟩ := Top.places_dad_timer_extra_inv hx hs1
          have huns1 := places_noDueUnsendable6_dad_timer hi hc.2.2.2 hlt hs1
          obtain ⟨o0, hat8, hg0, ⟨rfl, _⟩ | ⟨_, mid, _, hmid, hown_mid, howe⟩⟩ := places_dad_timer_run hs1
          · exact ⟨hlen1, hi1, hx1, hc, hch, hnz0, hpr, hsot⟩
          · have hkq := LinkEffect.queue_up_keeps_parts placesMem ((LinkEffect.owe_up_run placesMem).mp howe)
            have hnb1 : s1.neighbours = st.neighbours := hkq.neighbours.trans (by rw [hmid])
            have had1 : s1.addresses_len = st.addresses_len := hkq.addresses_len.trans (by rw [hmid])
            have hnh1 : s1.neighbour_hint = st.neighbour_hint := hkq.neighbour_hint.trans (by rw [hmid])
            have hnc1 : s1.nd.cache = st.nd.cache := hkq.nd_cache.trans (by rw [hmid])
            have hown1_val : s1.nd.own.val =
                st.nd.own.val.set at_.val { o0 with state := .Assigned, deadline := core.num.U64.MAX } := by
              rw [hkq.nd_own, hown_mid]
            have hownlen1 : s1.nd.own_len = st.nd.own_len := hkq.nd_own_len.trans (by rw [hmid])
            have hnz1 : OwnV6NonZero s1 := by
              intro j hj o hg; rw [hownlen1] at hj; rw [hown1_val] at hg
              by_cases hja : j = at_.val
              · subst hja; rw [List.getElem?_set_self (by rw [st.nd.own.property]; exact hat8)] at hg
                obtain rfl := Option.some.inj hg
                exact ⟨(hnz0 at_.val hlt o0 hg0).1, fun h => by cases h⟩
              · rw [List.getElem?_set_ne (Ne.symm hja)] at hg; exact hnz0 j hj o hg
            have hsot1 : OwnV6SourceOrTentative st → OwnV6SourceOrTentative s1 := by
              rintro ⟨j, hj, ox, hgx, hne, hna, hst⟩
              refine ⟨j, hownlen1.symm ▸ hj, ?_⟩
              by_cases hja : j = at_.val
              · subst hja; rw [hg0] at hgx; obtain rfl := Option.some.inj hgx
                exact ⟨{ o0 with state := .Assigned, deadline := core.num.U64.MAX },
                  by rw [hown1_val, List.getElem?_set_self (by rw [st.nd.own.property]; exact hat8)],
                  hne, hna, Or.inl rfl⟩
              · exact ⟨ox, by rw [hown1_val, List.getElem?_set_ne (Ne.symm hja)]; exact hgx, hne, hna, hst⟩
            have hpr1 : EthServeStepPres st s1 := fun ip hp => by
              cases ip with
              | V4 a => rw [EthHopPending, had1, hnb1]; exact hp
              | V6 a => exact ⟨hsot1 hp.1, by rw [hnc1]; exact hp.2⟩
            exact ⟨hlen1, hi1, hx1,
              ⟨(places_owe_up_non_unreach_preserves (Top.placesLinkInv_copy (s' := mid) hi
                (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) (by rw [hmid])
                (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) (by rw [hmid])
                (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) (by rw [hmid])
                (by rw [hmid])) trivial howe).1 (owedUpNoUnreach_iff.mpr (by rw [show mid.owed_up = st.owed_up by rw [hmid], show mid.owed_up_start = st.owed_up_start by rw [hmid], show mid.owed_up_len = st.owed_up_len by rw [hmid]]; exact owedUpNoUnreach_iff.mp hc.1)),
               noDueFailV6_iff.mpr (by rw [hnc1]; exact noDueFailV6_iff.mp hc.2.1),
               noDueFailV4_of_fields hc.2.2.1 hnb1 had1 (hkq.arp_due.trans (by rw [hmid])), huns1⟩,
              hintCoherent_of_fields hch hnb1 hnh1, hnz1, ethServeStepPres_trans hpr hpr1,
              fun h => hsot1 (hsot h)⟩⟩) hl0
  -- Loop 1: neighbour_timer + unsendable6 per cache slot.
  obtain ⟨hi1, _, _, hcoh1, _, hpres1, hown1, hownl1⟩ :=
    places_timers_loop1_keeps
      (P := fun _ st => PlacesLinkInv st ∧ Top.ExtraSettleInv st ∧
        (OwedUpNoUnreach placesMem st ∧ NoDueFailV6 placesMem ms st ∧ NoDueFailV4 ms st ∧ NoDueUnsendable6 ms st) ∧
        PlacesHintCoherent st ∧ OwnV6NonZero st ∧ EthServeStepPres (LinkEffect.linkOfRow49 own) st ∧
        st.nd.own = (LinkEffect.linkOfRow49 own : PLink).nd.own ∧
        st.nd.own_len = (LinkEffect.linkOfRow49 own : PLink).nd.own_len)
      ⟨hi0, hx0, hup0, hcoh0, hnz0, ethServeStepPres_refl _, rfl, rfl⟩
      (fun st place row hlt8 hget ⟨hi, hx, hc, hch, hnz1, hpr, hown_st, hownl_st⟩ =>
        ⟨fun _ => ⟨hi, hx, hc, hch, hnz1, hpr, hown_st, hownl_st⟩, fun s2 s1 hne0 hstep huns => by
          have h2 : PlacesLinkInv s2 ∧ Top.ExtraSettleInv s2 ∧
              (OwedUpNoUnreach placesMem s2 ∧ NoDueFailV6 placesMem ms s2 ∧ NoDueFailV4 ms s2 ∧ NoDueUnsendable6 ms s2) ∧
              PlacesHintCoherent s2 ∧ EthServeStepPres st s2 ∧ s2.nd.own = st.nd.own ∧ s2.nd.own_len = st.nd.own_len := by
            rcases hstep with ⟨hwn, hdl_le, hs2⟩ | ⟨_, rfl⟩
            · have hmed_ne : st.medium ≠ .Ip := fun hc0 => hne0 (hx.ip_cache_empty hc0 place.val hlt8 row hget)
              have hi2 := (Top.places_neighbour_timer_inv hi hs2).1
              have hx2 := (Top.places_neighbour_timer_extra_inv hx hmed_ne (fun at_ n hpl hgn => by
                have hpeq := Top.places_nd_place_eq_of_nodup hx hlt8 hget hne0 hpl
                rw [hpeq, hget] at hgn; obtain rfl := Option.some.inj hgn; exact ⟨hwn, rfl⟩) hs2).1
              have hnodup_row : ∀ n ∈ st.nd.cache.val, n.address = row.address → n = row := fun n hn hna => by
                obtain ⟨j, hj, hgj⟩ := List.getElem_of_mem hn
                have hj8 : j < 8 := by rw [st.nd.cache.property] at hj; exact hj
                by_cases hjp : j = place.val
                · subst hjp; rw [← hgj]; exact Option.some.inj (by rw [← List.getElem?_eq_getElem hj, hget])
                · exact absurd hna.symm (hx.cache_nodup place.val j hlt8 hj8 (Ne.symm hjp) row n hget
                    (by rw [List.getElem?_eq_getElem hj, hgj]) hne0)
              have hnoninc : ∀ {after : Option nd.Entry} {act : nd.Actions},
                  row.entry.reach ≠ .Incomplete → act.queued ≠ .Unreachable →
                  (∀ en, after = some en → en.reach ≠ .Incomplete) →
                  discovery.Link.apply6 placesMem st now row.address after act .No = ok s2 →
                  PlacesLinkInv s2 ∧ Top.ExtraSettleInv s2 ∧
                    (OwedUpNoUnreach placesMem s2 ∧ NoDueFailV6 placesMem ms s2 ∧ NoDueFailV4 ms s2 ∧ NoDueUnsendable6 ms s2) ∧
                    PlacesHintCoherent s2 ∧ EthServeStepPres st s2 ∧ s2.nd.own = st.nd.own ∧ s2.nd.own_len = st.nd.own_len := by
                intro after act hnr hq hne happ
                obtain ⟨hnu2, hndf2, hnb2, had2, hdue2⟩ := places_apply6_noUnreach hi hc.1 hc.2.1 hq happ
                obtain ⟨hp2, hch2, _, hown2, hownl2⟩ := places_apply6_ethServeStepPres hi hch hq
                  (fun _ _ ⟨n, hn, hna, hpn⟩ => by
                    rw [hnodup_row n hn hna] at hpn; exact absurd ((isPending6_eq_true row).mp hpn).2.2 hnr)
                  (fun _ n hn hna => by rw [hnodup_row n hn hna]; simp [isPending6]) happ
                exact ⟨hi2, hx2, ⟨hnu2, hndf2, noDueFailV4_of_fields hc.2.2.1 hnb2 had2 hdue2,
                  places_noDueUnsendable6_apply6 hi hx hc.2.2.2 (fun en hae hinc => absurd hinc (hne en hae)) happ⟩,
                  hch2, hp2, hown2, hownl2⟩
              cases places_neighbour_timer_run hx hlt8 hget hne0 hs2 with
              | noop _ => exact ⟨hi2, hx2, hc, hch, ethServeStepPres_refl st, rfl, rfl⟩
              | forget hf hfg =>
                obtain ⟨hfr, hcache'⟩ := places_forget6_cache_frame hlt8 hfg
                refine ⟨hi2, hx2,
                  ⟨owedUpNoUnreach_iff.mpr (by rw [show s2.owed_up = st.owed_up by rw [hfr], show s2.owed_up_start = st.owed_up_start by rw [hfr], show s2.owed_up_len = st.owed_up_len by rw [hfr]]; exact owedUpNoUnreach_iff.mp hc.1),
                   noDueFailV6_iff.mpr fun n hn ha0 hf' hinc' hwn' h3' => by
                     rw [hcache'] at hn; rcases List.mem_or_eq_of_mem_set hn with hm' | rfl
                     · exact noDueFailV6_iff.mp hc.2.1 n hm' ha0 hf' hinc' hwn' h3'
                     · exact absurd (by simp [LinkEffect.no_neighbour6_eq]) ha0,
                   noDueFailV4_of_fields hc.2.2.1 (by rw [hfr]) (by rw [hfr]) (by rw [hfr]),
                   places_noDueUnsendable6_forget6 hc.2.2.2 hlt8 hfg⟩,
                  hintCoherent_of_fields hch (by rw [hfr]) (by rw [hfr]),
                  fun ip hp => by cases ip with
                    | V4 a => rw [EthHopPending, show s2.addresses_len = st.addresses_len by rw [hfr], show s2.neighbours = st.neighbours by rw [hfr]]; exact hp
                    | V6 a =>
                      obtain ⟨hown1, j, hj, n, hgn, hna, hpn⟩ := hp
                      refine ⟨ownV6SourceOrTentative_of_fields hown1 (by rw [hfr]) (by rw [hfr]), ?_⟩
                      by_cases hjp : j = place.val
                      · subst hjp; rw [hget] at hgn; obtain rfl := Option.some.inj hgn
                        have := ((isPending6_eq_true row).mp hpn).2.1; rw [hf] at this; cases this
                      · exact ⟨j, hj, n, by rw [hcache', List.getElem?_set_ne (Ne.symm hjp)]; exact hgn, hna, hpn⟩,
                  by rw [hfr], by rw [hfr]⟩
              | reachable _ hrc _ happ | delay _ hrc _ happ =>
                exact hnoninc (by rw [hrc]; intro h; cases h) (by simp [LinkEffect.no_actions_eq]) (fun _ hae h => by obtain rfl := Option.some.inj hae; cases h) happ
              | probeResend _ hrc _ _ happ =>
                exact hnoninc (by rw [hrc]; intro h; cases h) (by simp [LinkEffect.no_actions_eq]) (fun _ hae h => by obtain rfl := Option.some.inj hae; rw [hrc] at h; cases h) happ
              | probeDrop _ hrc _ _ happ =>
                exact hnoninc (by rw [hrc]; intro h; cases h) (by simp [LinkEffect.no_actions_eq]) (fun _ hae => by cases hae) happ
              | incompleteResend hff hrc _ _ happ =>
                obtain ⟨hnu2, hndf2, hnb2, had2, hdue2⟩ := places_apply6_noUnreach hi hc.1 hc.2.1 (by simp [LinkEffect.no_actions_eq]) happ
                obtain ⟨hp2, hch2, _, hown2, hownl2⟩ := places_apply6_ethServeStepPres hi hch (by simp [LinkEffect.no_actions_eq])
                  (fun en hen _ => by obtain rfl := Option.some.inj hen; exact hrc) (fun hc0 => by cases hc0) happ
                exact ⟨hi2, hx2, ⟨hnu2, hndf2, noDueFailV4_of_fields hc.2.2.1 hnb2 had2 hdue2,
                  fun hnz2' hasrc2' htent2' => by
                    have hnz0 : ∀ j < st.nd.own_len.val, ∀ o, st.nd.own.val[j]? = some o → o.address ≠ 0#u128 :=
                      fun j hj o hg => hnz2' j (hownl2.symm ▸ hj) o (hown2.symm ▸ hg)
                    have hlt_dl := (hc.2.2.2 hnz0
                      (by rw [← assigned_source_eq_of_own hown2 hownl2]; exact hasrc2')
                      (by rw [← has_tentative_eq_of_own hown2 hownl2]; exact htent2')
                      row (List.mem_of_getElem? hget) hne0 hff hrc).1 hwn; omega⟩, hch2, hp2, hown2, hownl2⟩
              | incompleteFail hff hrc _ hsp _ =>
                exfalso
                have hge3' : 3 ≤ row.sent.val := by
                  have : ¬ (row.sent.val < nd.MAX_MULTICAST_SOLICIT.val) := hsp
                  simp [LinkEffect.max_multicast_solicit_eq] at this; omega
                have hlt_dl := noDueFailV6_iff.mp hc.2.1 row (List.mem_of_getElem? hget) hne0 hff hrc hwn hge3'; omega
            · exact ⟨hi, hx, hc, hch, ethServeStepPres_refl s2, rfl, rfl⟩
          have hnz2 : OwnV6NonZero s2 := ownV6NonZero_of_fields hnz1 h2.2.2.2.2.2.1 h2.2.2.2.2.2.2
          have hi3 := (Top.places_unsendable6_inv h2.1 huns).1
          have hx3 := (Top.places_unsendable6_extra_inv h2.2.1 huns).1
          obtain ⟨row2, hget2, hrun_u⟩ := Top.places_unsendable6_run huns
          cases hrun_u with
          | stays _ | full _ _ =>
            exact ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, hnz2, ethServeStepPres_trans hpr h2.2.2.2.2.1,
              h2.2.2.2.2.2.1.trans hown_st, h2.2.2.2.2.2.2.trans hownl_st⟩
          | @ends sG _ huns_cond hgive hforg =>
            have hgp_fields : sG.neighbours = s2.neighbours ∧ sG.addresses_len = s2.addresses_len ∧
                sG.neighbour_hint = s2.neighbour_hint ∧ sG.nd.cache = s2.nd.cache ∧
                sG.nd.own = s2.nd.own ∧ sG.nd.own_len = s2.nd.own_len ∧ sG.nd.retrans_ms = s2.nd.retrans_ms := by
              cases (LinkEffect.no_source_place_effect placesMem s2 row2 true sG).mp hgive with
              | idle _ => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              | resolving _ _ _ hqu =>
                have hkq := LinkEffect.queue_up_keeps_parts placesMem hqu
                exact ⟨hkq.neighbours, hkq.addresses_len, hkq.neighbour_hint, hkq.nd_cache,
                  hkq.nd_own, hkq.nd_own_len, hkq.nd_retrans_ms⟩
            obtain ⟨hnbg, hadg, hnhg, hncg, howng, hownlg, hretg⟩ := hgp_fields
            have hG_up : OwedUpNoUnreach placesMem sG ∧ NoDueFailV6 placesMem ms sG ∧
                NoDueFailV4 ms sG ∧ NoDueUnsendable6 ms sG := by
              cases (LinkEffect.no_source_place_effect placesMem s2 row2 true sG).mp hgive with
              | idle _ => exact h2.2.2.1
              | resolving _ _ hcap hqu =>
                have hcap32 : _ = 32#usize := Library.ok_inj (hcap.symm.trans (Effect.Interface.places_up_capacity_eq s2))
                have hkq := LinkEffect.queue_up_keeps_parts placesMem hqu
                obtain ⟨_, hpush⟩ := places_queue_up_push_item h2.1.owed_up_start_lt hcap32 hqu
                exact ⟨owedUpNoUnreach_iff.mpr fun k' hk' x hg' => by
                    rcases hpush k' hk' x hg' with ⟨hk0, hg0⟩ | ⟨_, _, rfl⟩
                    · exact owedUpNoUnreach_iff.mp h2.2.2.1.1 k' hk0 x hg0
                    · trivial,
                  noDueFailV6_iff.mpr (by rw [hncg]; exact noDueFailV6_iff.mp h2.2.2.1.2.1),
                  noDueFailV4_of_fields h2.2.2.1.2.2.1 hnbg hkq.addresses_len hkq.arp_due,
                  noDueUnsendable6_of_fields h2.2.2.1.2.2.2 howng hownlg hncg hretg⟩
            obtain ⟨hfr, hcache'⟩ := places_forget6_cache_frame hlt8 hforg
            have hpres_f : EthServeStepPres s2 s1 := fun ip hp => by
              cases ip with
              | V4 a =>
                rw [EthHopPending, show s1.addresses_len = s2.addresses_len by rw [← hadg, hfr],
                  show s1.neighbours = s2.neighbours by rw [← hnbg, hfr]]; exact hp
              | V6 a =>
                rcases huns_cond.due with htentf | ⟨htentt, hel⟩
                · exact False.elim (places_ownV6SourceOrTentative_not_none h2.1 hnz2 hp.1 huns_cond.source htentf)
                · obtain ⟨hown1, j, hj, m, hgm, hma, hpm⟩ := hp
                  refine ⟨ownV6SourceOrTentative_of_fields hown1
                    ((by rw [hfr] : s1.nd.own = sG.nd.own).trans howng)
                    ((by rw [hfr] : s1.nd.own_len = sG.nd.own_len).trans hownlg), ?_⟩
                  by_cases hjp : j = place.val
                  · exfalso
                    subst hjp; rw [hget2] at hgm; obtain rfl := Option.some.inj hgm
                    obtain ⟨ha0, hrf, hinc⟩ := (isPending6_eq_true row2).mp hpm
                    have hu := (h2.2.2.1.2.2.2 (fun k hk o hg => (hnz2 k hk o hg).1)
                      huns_cond.source htentt row2 (List.mem_of_getElem? hget2) ha0 hrf hinc).2 huns_cond.wants
                    rcases hu with hlt_u | ⟨f, hfsp, hlt_f⟩
                    · omega
                    · have hnr := huns_cond.spaced; unfold discovery.Link.ns_ready at hnr
                      rw [LinkLayerState.when_elapsed_spec, hfsp] at hnr
                      have hle := of_decide_eq_true (Library.ok_inj hnr); omega
                  · exact ⟨j, hj, m, by rw [hcache', hncg, List.getElem?_set_ne (Ne.symm hjp)]; exact hgm, hma, hpm⟩
            have hown3 : s1.nd.own = st.nd.own := (show s1.nd.own = sG.nd.own by rw [hfr]).trans (howng.trans h2.2.2.2.2.2.1)
            have hownl3 : s1.nd.own_len = st.nd.own_len := (show s1.nd.own_len = sG.nd.own_len by rw [hfr]).trans (hownlg.trans h2.2.2.2.2.2.2)
            exact ⟨hi3, hx3,
              ⟨owedUpNoUnreach_iff.mpr (by rw [show s1.owed_up = sG.owed_up by rw [hfr], show s1.owed_up_start = sG.owed_up_start by rw [hfr], show s1.owed_up_len = sG.owed_up_len by rw [hfr]]; exact owedUpNoUnreach_iff.mp hG_up.1),
               noDueFailV6_iff.mpr fun n hn ha0 hf' hinc' hwn' h3' => by
                 rw [hcache'] at hn; rcases List.mem_or_eq_of_mem_set hn with hm' | rfl
                 · exact noDueFailV6_iff.mp hG_up.2.1 n hm' ha0 hf' hinc' hwn' h3'
                 · exact absurd (by simp [LinkEffect.no_neighbour6_eq]) ha0,
               noDueFailV4_of_fields hG_up.2.2.1 (by rw [hfr]) (by rw [hfr]) (by rw [hfr]),
               places_noDueUnsendable6_forget6 hG_up.2.2.2 hlt8 hforg⟩,
              hintCoherent_of_fields (hintCoherent_of_fields h2.2.2.2.1 hnbg hnhg) (by rw [hfr]) (by rw [hfr]),
              ownV6NonZero_of_fields hnz1 hown3 hownl3,
              ethServeStepPres_trans hpr (ethServeStepPres_trans h2.2.2.2.2.1 hpres_f),
              hown3.trans hown_st, hownl3.trans hownl_st⟩⟩) hl1
  have h2_eq : LinkEffect.linkOfRow routers = LinkEffect.linkOfRow cache :=
    places_timers_loop2_eq_self hi1 hl2
  let sFin : PLink := { LinkEffect.linkOfRow routers with due := due }
  have hfin_nb : sFin.neighbours = (LinkEffect.linkOfRow cache : PLink).neighbours := by dsimp only [sFin]; exact congrArg Link.neighbours h2_eq
  have hfin_nh : sFin.neighbour_hint = (LinkEffect.linkOfRow cache : PLink).neighbour_hint := by dsimp only [sFin]; exact congrArg Link.neighbour_hint h2_eq
  have hfin_ad : sFin.addresses_len = (LinkEffect.linkOfRow cache : PLink).addresses_len := by dsimp only [sFin]; exact congrArg Link.addresses_len h2_eq
  have hfin_nc : sFin.nd.cache = (LinkEffect.linkOfRow cache : PLink).nd.cache := by dsimp only [sFin]; exact congrArg (fun x => x.nd.cache) h2_eq
  have hfin_own : sFin.nd.own = (LinkEffect.linkOfRow cache : PLink).nd.own := by dsimp only [sFin]; exact congrArg (fun x => x.nd.own) h2_eq
  have hfin_ownl : sFin.nd.own_len = (LinkEffect.linkOfRow cache : PLink).nd.own_len := by dsimp only [sFin]; exact congrArg (fun x => x.nd.own_len) h2_eq
  have hown_fin : sFin.nd.own = (LinkEffect.linkOfRow49 own : PLink).nd.own := hfin_own.trans hown1
  have hownl_fin : sFin.nd.own_len = (LinkEffect.linkOfRow49 own : PLink).nd.own_len := hfin_ownl.trans hownl1
  refine ⟨⟨hinv', hextra', hup', ?_, by rw [hnow']; exact hs_now, ?_⟩, ?_, ?_⟩
  · exact hintCoherent_of_fields hcoh1 hfin_nb hfin_nh
  · exact ownV6NonZero_of_fields hnz0 hown_fin hownl_fin
  · exact ethServeStepPres_trans hpres0 (ethServeStepPres_trans hpres1
      (ethServeStepPres_of_fields hfin_nb hfin_ad hfin_nc hfin_own hfin_ownl))
  · intro hst
    exact ownV6SourceOrTentative_of_fields (hsot0 hst) hown_fin hownl_fin

end RouterProofs.Contained.Link
