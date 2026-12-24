import LinkLayer.Lemmas.Nd.Core.Apply6Repair

/-! # Multicast, NUD confirmation, and Destination Cache preservation proofs -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkLayerNdCore

attribute [local instance] LinkLayerNdCore.instDecidableEqOwnState_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqReach_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqSolicit_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqIsRouter_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqRouters_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqQueued_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqEnabled_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqConfirmed_linkLayer

/-! ## Part 3B: `is_multicast`, `confirm6`, `sending6`, `wrapping6`, `withdraw`, `install`, `request` -/

theorem is_multicast_spec (address : U128) :
    nd.is_multicast address = ok (decide (address.val / 2 ^ 120 = 0xff)) ∧
    decide (address.val / 2 ^ 120 = 0xff) = _root_.Link.Nd.isMulticast (ip6Of address) := by
  have hsh := U128.ShiftRight_IScalar_spec (x := address) (y := 120#i32) (by decide) (by decide)
  obtain ⟨r, hr, hrv, _⟩ := LinkStationSend.ok_of_spec hsh
  have hrv' : r.val = address.val / 2 ^ 120 := by
    have : r.val = address.val >>> 120 := by simpa using hrv
    rw [this, Nat.shiftRight_eq_div_pow]
  have heq : decide (r = 255#u128) = decide (address.val / 2 ^ 120 = 0xff) := by
    by_cases h : address.val / 2 ^ 120 = 0xff
    · have hr255 : r = 255#u128 := UScalar.eq_of_val_eq (by rw [hrv', h]; rfl)
      rw [decide_eq_true hr255, decide_eq_true h]
    · have hrne : r ≠ 255#u128 := fun e => h (by rw [← hrv', e]; rfl)
      rw [decide_eq_false hrne, decide_eq_false h]
  constructor
  · unfold nd.is_multicast
    rw [hr, Std.bind_ok]; exact congrArg ok heq
  · rw [Bool.eq_iff_iff, decide_eq_true_iff, isMulticast_ip6Of_iff]

theorem ip6Of_toList (a : U128) : (ip6Of a).toList = bytes16 a := by
  have hlen : (bytes16 a).length = 16 := by simp [bytes16, Wire.beBytes]
  apply List.ext_getElem
  · simp [ip6Of, hlen]
  · intro j hj1 hj2
    have hj16 : j < 16 := by simpa using hj1
    simp only [ip6Of, _root_.Link.Nd.ip6At, Vector.getElem_toList, Vector.getElem_ofFn,
      List.getD_eq_getElem?_getD, Nat.zero_add, List.getElem?_eq_getElem (by omega : j < (bytes16 a).length),
      Option.getD_some]

/-- Helper: `nud_step` on `UpperConfirm`. -/
theorem nud_step_upperConfirm_spec (before : Option nd.Entry) :
    ∃ after1,
      nd.nud_step before nd.Event.UpperConfirm = ok (after1, nd.NO_ACTIONS) ∧
      after1 = before.map (fun en =>
        match en.reach with
        | .Incomplete => en
        | _ => { en with reach := .Reachable }) := by
  cases before with
  | none =>
    exact ⟨none, LinkEffect.nud_step_none_confirm, rfl⟩
  | some en =>
    by_cases incomplete : en.reach = .Incomplete
    · exact ⟨some en, (LinkEffect.nud_step_effect _ _ _).mpr
        (.confirmSame incomplete (LinkEffect.same_eq _)), by simp [incomplete]⟩
    · refine ⟨some { en with reach := .Reachable }, (LinkEffect.nud_step_effect _ _ _).mpr
        (.confirmReachable incomplete (LinkEffect.in_state_eq _ _)), ?_⟩
      rcases hrc : en.reach <;> simp_all

theorem pending_nd_fields (row : nd.Neighbour6) :
    isPendingNd row = true ↔
      row.address ≠ 0#u128 ∧ row.failed = false ∧ row.entry.reach = .Incomplete := by
  cases live : row.failed <;> cases reach : row.entry.reach <;>
    simp [isPendingNd, live, reach, bne_iff_ne]

private theorem pending_nd_count_le_of_addresses {c : _root_.Link.Calls.Config} {s later : ArrayLink}
    {q : _root_.Link.Calls.State} (valid : StateInv c later q)
    (old : ∀ row ∈ later.nd.cache.val, isPendingNd row = true →
      ∃ entry ∈ s.nd.cache.val, isPendingNd entry = true ∧ entry.address = row.address) :
    pendingNdCount later ≤ pendingNdCount s := by
  let encode : nd.Neighbour6 → Option U128 := fun row =>
    if isPendingNd row then some row.address else none
  have encoded (row : nd.Neighbour6) (key : U128) :
      encode row = some key ↔ isPendingNd row = true ∧ row.address = key := by
    by_cases active : isPendingNd row = true <;> simp [encode, active]
  have length (state : ArrayLink) :
      (state.nd.cache.val.filterMap encode).length = pendingNdCount state := by
    rw [List.length_filterMap_eq_countP]
    unfold pendingNdCount
    congr 1
    funext row
    cases active : isPendingNd row <;> simp [encode, active]
  have distinct : later.nd.cache.val.Pairwise (fun x y =>
      isPendingNd x = true → isPendingNd y = true → x.address ≠ y.address) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj order pendingI pendingJ
    have insideI : i < 8 := by simpa [cache_len_8] using hi
    have insideJ : j < 8 := by simpa [cache_len_8] using hj
    exact valid.cache_nodup i j insideI insideJ (Nat.ne_of_lt order) _ _
      (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj)
      ((pending_nd_fields _).mp pendingI).1 ((pending_nd_fields _).mp pendingJ).1
  have unique : (later.nd.cache.val.filterMap encode).Nodup := by
    apply List.Pairwise.filterMap encode _ distinct
    intro x y different a ha b hb
    obtain ⟨liveX, rfl⟩ := (encoded x a).mp ha
    obtain ⟨liveY, rfl⟩ := (encoded y b).mp hb
    exact different liveX liveY
  have subset : later.nd.cache.val.filterMap encode ⊆ s.nd.cache.val.filterMap encode := by
    intro address found
    obtain ⟨row, present, read⟩ := List.mem_filterMap.mp found
    obtain ⟨live, rfl⟩ := (encoded row address).mp read
    obtain ⟨entry, member, liveEntry, same⟩ := old row present live
    exact List.mem_filterMap.mpr ⟨entry, member, (encoded _ _).mpr ⟨liveEntry, same⟩⟩
  have bound := unique.length_le_of_subset subset
  rwa [length, length] at bound

private theorem pending_nd_count_le_of_addresses_lt {c : _root_.Link.Calls.Config} {s later : ArrayLink}
    {q : _root_.Link.Calls.State} (valid : StateInv c later q)
    (old : ∀ row ∈ later.nd.cache.val, isPendingNd row = true →
      ∃ entry ∈ s.nd.cache.val, isPendingNd entry = true ∧ entry.address = row.address)
    (missing : ∃ entry ∈ s.nd.cache.val, isPendingNd entry = true ∧
      ∀ row ∈ later.nd.cache.val, row.address ≠ entry.address) :
    pendingNdCount later + 1 ≤ pendingNdCount s := by
  let encode : nd.Neighbour6 → Option U128 := fun row =>
    if isPendingNd row then some row.address else none
  have encoded (row : nd.Neighbour6) (key : U128) :
      encode row = some key ↔ isPendingNd row = true ∧ row.address = key := by
    by_cases active : isPendingNd row = true <;> simp [encode, active]
  have length (state : ArrayLink) :
      (state.nd.cache.val.filterMap encode).length = pendingNdCount state := by
    rw [List.length_filterMap_eq_countP]
    unfold pendingNdCount
    congr 1
    funext row
    cases active : isPendingNd row <;> simp [encode, active]
  have distinct : later.nd.cache.val.Pairwise (fun x y =>
      isPendingNd x = true → isPendingNd y = true → x.address ≠ y.address) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj order pendingI pendingJ
    have insideI : i < 8 := by simpa [cache_len_8] using hi
    have insideJ : j < 8 := by simpa [cache_len_8] using hj
    exact valid.cache_nodup i j insideI insideJ (Nat.ne_of_lt order) _ _
      (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj)
      ((pending_nd_fields _).mp pendingI).1 ((pending_nd_fields _).mp pendingJ).1
  have unique : (later.nd.cache.val.filterMap encode).Nodup := by
    apply List.Pairwise.filterMap encode _ distinct
    intro x y different a ha b hb
    obtain ⟨liveX, rfl⟩ := (encoded x a).mp ha
    obtain ⟨liveY, rfl⟩ := (encoded y b).mp hb
    exact different liveX liveY
  obtain ⟨evicted, hev_mem, hev_pend, hev_gone⟩ := missing
  have hev_not_later : evicted.address ∉ later.nd.cache.val.filterMap encode := by
    intro hmem
    obtain ⟨row, hrow, hread⟩ := List.mem_filterMap.mp hmem
    obtain ⟨_, haddr⟩ := (encoded row evicted.address).mp hread
    exact hev_gone row hrow haddr
  have unique_cons : (evicted.address :: later.nd.cache.val.filterMap encode).Nodup :=
    List.nodup_cons.mpr ⟨hev_not_later, unique⟩
  have subset : (evicted.address :: later.nd.cache.val.filterMap encode) ⊆ s.nd.cache.val.filterMap encode := by
    intro address found
    rcases List.mem_cons.mp found with rfl | found'
    · exact List.mem_filterMap.mpr ⟨evicted, hev_mem, (encoded _ _).mpr ⟨hev_pend, rfl⟩⟩
    · obtain ⟨row, present, read⟩ := List.mem_filterMap.mp found'
      obtain ⟨live, rfl⟩ := (encoded row address).mp read
      obtain ⟨entry, member, liveEntry, same⟩ := old row present live
      exact List.mem_filterMap.mpr ⟨entry, member, (encoded _ _).mpr ⟨liveEntry, same⟩⟩
  have bound := unique_cons.length_le_of_subset subset
  rw [List.length_cons, length, length] at bound
  exact bound

theorem confirm_apply_preserves_resolution_capacity {c : _root_.Link.Calls.Config}
    {s later : ArrayLink} {q : _root_.Link.Calls.State} {address : U128} {after : Option nd.Entry}
    (valid : StateInv c later q) (neighbours : later.neighbours = s.neighbours)
    (post : Apply6Post s address after nd.NO_ACTIONS later)
    (previous : ∀ entry, after = some entry → entry.reach = .Incomplete →
      ∃ row ∈ s.nd.cache.val, isPendingNd row = true ∧ row.address = address)
    (cap : ResolutionCapacity s) : ResolutionCapacity later := by
  have other := post.other_cache_mem
  have selected := post.target_cache_entry
  have old : ∀ row ∈ later.nd.cache.val, isPendingNd row = true →
      ∃ entry ∈ s.nd.cache.val, isPendingNd entry = true ∧ entry.address = row.address := by
    intro row member pending
    have live := (pending_nd_fields row).mp pending
    by_cases same : row.address = address
    · obtain ⟨entry, found, entryEq, _⟩ := selected row member same
      obtain ⟨old, present, active, key⟩ := previous entry found (entryEq ▸ live.2.2)
      exact ⟨old, present, active, key.trans same.symm⟩
    · exact ⟨row, other row member live.1 same, pending, rfl⟩
  have harp : pendingArpCount later = pendingArpCount s := by
    unfold pendingArpCount
    rw [neighbours]
  unfold ResolutionCapacity at cap ⊢
  rcases (post.routers_kept (by simp [LinkEffect.no_actions_eq]) (by simp [LinkEffect.no_actions_eq])).owed_up_step with
    ⟨_, upper⟩ | ⟨upper, missing⟩
  · have count := pending_nd_count_le_of_addresses valid old
    rw [upper, harp]
    omega
  · have count := pending_nd_count_le_of_addresses_lt valid old missing
    rw [upper, harp]
    omega

/-- Helper: the Neighbor Cache read of `q` at a neighbor held in slot `place` of `s`. -/
theorem neighbour_cache_read {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (place : Usize) (hpl : place.val < 8)
    (n : nd.Neighbour6) (hn : s.nd.cache.val[place.val]? = some n) (hnz : n.address ≠ 0#u128)
    (hlive : n.failed = false) :
    q.nd.cache (ip6Of n.address) = some (readEntry n.entry) := by
  rw [inv.cache_eq]
  have hfd : s.nd.cache.val.find? (fun nb => nb.address != 0#u128 && decide (ip6Of nb.address = ip6Of n.address)) = some n := by
    have hne_pre : ∀ j < place.val, ∀ nb, s.nd.cache.val[j]? = some nb → nb.address ≠ n.address := by
      intro j hj nb hnb heq
      exact inv.cache_nodup j place.val (by omega) hpl (by omega) _ _ hnb hn (heq ▸ hnz) hnz heq
    have hcf := cache_find_iff_place s.nd n.address place (by omega)
      (fun h => absurd h hnz) (fun _ => ⟨hnz, n, hn, rfl⟩) (fun _ => hne_pre)
    rw [ite_eq_left hpl, hn] at hcf; exact hcf
  rw [hfd]; simp [hlive]

/-- Helper: `nud_step` on `Send` for a `Stale` entry transitions to `Delay` with `NO_ACTIONS`. -/
theorem nud_step_send_stale (en : nd.Entry) (hr : en.reach = .Stale) :
    nd.nud_step (some en) (nd.Event.Send en.router) =
      ok (some { en with reach := .Delay }, nd.NO_ACTIONS) := by
  exact LinkEffect.nud_step_send_stale en.router hr

/-- Helper: `nudStep` on `Send` for a `Reachable`/`Delay`/`Probe` entry leaves `q` unchanged. -/
theorem sending6_set_same {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (address : U128) (t : Nat) (en : _root_.Link.Nd.Host.Entry)
    (haddr_nz : address ≠ 0#u128)
    (hen : q.nd.cache (ip6Of address) = some en)
    (hrc : en.reach = .reachable ∨ en.reach = .delay ∨ en.reach = .probe) :
    let r := _root_.Link.Nd.Host.nudStep (some en) (.send en.isRouter)
    { q with nd := (q.nd.setEntry t (ip6Of address) r.1 false).act (ip6Of address) r.2 } = q := by
  have hr_id : _root_.Link.Nd.Host.nudStep (some en) (.send en.isRouter) = (some en, []) := by
    rcases en with ⟨rc, la, rt⟩; dsimp only at hrc ⊢
    rcases hrc with rfl | rfl | rfl <;> rfl
  dsimp only; rw [hr_id]
  dsimp only [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
  simp only [List.contains_nil, List.filter_nil, List.map_nil, List.append_nil, Bool.false_eq_true, ↓reduceIte]
  have hch : ¬ (q.nd.cache (ip6Of address)).map (·.reach) ≠ (some en).map (·.reach) := by simp [hen]
  have hcf : (fun x => if x = ip6Of address then some en else q.nd.cache x) = q.nd.cache := by
    funext x; split_ifs with hx
    · subst hx; exact hen.symm
    · rfl
  have hns : q.nd.owedNs.filter (fun p =>
      if p.1 = ip6Of address then
        (p.2 == .multicastNs && (some en).any (·.reach == .incomplete)) ||
        (p.2 == .unicastNs && (some en).any (·.reach == .probe))
      else true) = q.nd.owedNs := by
    obtain ⟨pl, place_post⟩ := place_spec s.nd address
    have hpl_le := place_post.idx_le
    have hpl_hz := place_post.zero_full
    have hpl_lt := place_post.found
    have hpl_ne := place_post.no_dup
    rw [List.filter_eq_self]; intro p hp
    split_ifs with hp1
    · have hmem := inv.owedNs_perm.mem_iff.mp hp
      obtain ⟨nb, hnb, hfp⟩ := List.mem_filterMap.mp hmem
      by_cases hnz : (nb.address == 0#u128) = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hnz)] at hfp; cases hfp
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hnz)] at hfp
        have hnb_nz : nb.address ≠ 0#u128 := by simpa using hnz
        have hcf_nb := inv.cache_fields nb hnb hnb_nz
        have hnb_entry_eq : ∀ (hnb_a : nb.address = address), readEntry nb.entry = en := by
          intro hnb_a
          have hce := inv.cache_eq (ip6Of address)
          rw [hen, cache_find_iff_place s.nd address pl hpl_le hpl_hz hpl_lt hpl_ne] at hce
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
          have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
          have hpl_lt' : pl.val < 8 := by
            by_contra hge
            exact hpl_ne haddr_nz j (by omega) _ (List.getElem?_eq_getElem hj) hnb_a
          rw [ite_eq_left hpl_lt'] at hce
          obtain ⟨_, nb', hnb'_get, hnb'_a⟩ := hpl_lt hpl_lt'
          have hjp : pl.val = j := by
            by_contra hne_j
            exact inv.cache_nodup pl.val j hpl_lt' hj8 hne_j _ _ hnb'_get (List.getElem?_eq_getElem hj)
              (hnb'_a ▸ haddr_nz) (hnb_a ▸ haddr_nz) (hnb'_a.trans hnb_a.symm)
          rw [hjp, List.getElem?_eq_getElem hj] at hce
          simp only [Option.bind_some] at hce
          split at hce
          · cases hce
          · exact (Option.some.inj hce).symm
        cases hwn : nb.want_ns <;> simp only [readSolicit, hwn, Option.map_none, Option.map_some] at hfp
        · cases hfp
        · cases hfp
          have hnb_a : nb.address = address := ip6Of_inj hp1
          have hinc := hcf_nb.multicast_incomplete hwn
          have hrc_eq : en.reach = .incomplete := by rw [← hnb_entry_eq hnb_a]; simp [readEntry, readReach, hinc]
          rcases hrc with h | h | h <;> rw [hrc_eq] at h <;> cases h
        · cases hfp
          have hnb_a : nb.address = address := ip6Of_inj hp1
          have hpr : nb.entry.reach = .Probe :=
            (hcf_nb.want_ns_sent (by simp [hwn])).2.resolve_left (hcf_nb.unicast_resolved hwn)
          have hrc_eq : en.reach = .probe := by rw [← hnb_entry_eq hnb_a]; simp [readEntry, readReach, hpr]
          simp [hrc_eq]
    · rfl
  have hch_f : decide ((q.nd.cache (ip6Of address)).map (·.reach) ≠ (some en).map (·.reach)) = false :=
    decide_eq_false hch
  simp only [hch_f, Bool.or_false, Bool.false_and, Bool.false_eq_true, and_false, ↓reduceIte, hcf, hns, _root_.Link.Calls.pushOwedUp_nil]

/-- The state with its Destination Cache replaced. -/
abbrev withDest (q : _root_.Link.Calls.State) (d : _root_.Link.Nd.Host.DestinationCache) :
    _root_.Link.Calls.State :=
  { q with nd := { q.nd with dest := d } }

/-- The events the timer of a `Reachable` entry logs: they do not read the Destination Cache and
leave it as it was. -/
def DestFreeEv (e : _root_.Link.Calls.Ev) : Prop :=
  (∃ t a, e = .nud t a .reachableTimeout) ∨ (∃ t a, e = .collect t a) ∨
    (∃ t a act, e = .nsUnsendable t a act) ∨
    (∃ t cl a, e = .evict t cl a) ∨ (∃ s mac, e = .retargetNa s mac)

theorem nudStep_reachableTimeout_actions (o : Option _root_.Link.Nd.Host.Entry) :
    (_root_.Link.Nd.Host.nudStep o .reachableTimeout).2 = [] := by
  rcases o with _ | en
  · rfl
  · by_cases h : en.reach = .reachable <;> simp [_root_.Link.Nd.Host.nudStep, h]

theorem step_dest_eq {c : _root_.Link.Calls.Config} {q q' : _root_.Link.Calls.State}
    {e : _root_.Link.Calls.Ev} (he : DestFreeEv e) (h : _root_.Link.Calls.Step c q e q') :
    q'.nd.dest = q.nd.dest := by
  rcases he with ⟨t, a, rfl⟩ | ⟨t, a, rfl⟩ | ⟨t, a, act, rfl⟩ | ⟨t, cl, a, rfl⟩ | ⟨t, s, mac, rfl⟩
  · replace h := LinkStep.nud_iff.mp h; obtain ⟨m, h⟩ := h
    obtain rfl := h.next_of_not_passes (_root_.Link.Calls.NdState.passesRouter_reachableTimeout _ _ _)
    simp [_root_.Link.Calls.NdState.applyNud, _root_.Link.Calls.NdState.act,
      _root_.Link.Calls.NdState.setEntry, nudStep_reachableTimeout_actions]
  · replace h := LinkStep.collect_iff.mp h; obtain ⟨en, m, h⟩ := h; obtain rfl := h.next
    rfl
  · replace h := LinkStep.nsUnsendable_iff.mp h; obtain ⟨m, h⟩ := h; obtain rfl := h.next
    rfl
  · replace h := LinkStep.evict_iff.mp h; obtain ⟨m, h⟩ := h
    cases cl with
    | peer => rcases h.body with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> (rfl)
    | send =>
      rcases h.body with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
    | router =>
      rcases h.body with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  · replace h := LinkStep.retargetNa_iff.mp h; obtain ⟨_, _, h⟩ := h; obtain rfl := h.next
    rfl

theorem step_withDest {c : _root_.Link.Calls.Config} {q q' : _root_.Link.Calls.State}
    {e : _root_.Link.Calls.Ev} (d : _root_.Link.Nd.Host.DestinationCache) (he : DestFreeEv e)
    (h : _root_.Link.Calls.Step c q e q') :
    _root_.Link.Calls.Step c (withDest q d) e (withDest q' d) := by
  rcases he with ⟨t, a, rfl⟩ | ⟨t, a, rfl⟩ | ⟨t, a, act, rfl⟩ | ⟨t, cl, a, rfl⟩ | ⟨t, s, mac, rfl⟩
  · replace h := LinkStep.nud_iff.mp h; obtain ⟨m, h⟩ := h; have h1 := h.clock_le; have h2 := h.kind; have h3 := h.timer; have hm := h.missed
    obtain rfl := h.next_of_not_passes (_root_.Link.Calls.NdState.passesRouter_reachableTimeout _ _ _)
    refine LinkStep.nud_iff.mpr ⟨m, { clock_le := h1, kind := h2, timer := h3, missed := hm, selects := (fun hp => by rw [_root_.Link.Calls.NdState.passesRouter_reachableTimeout] at hp; cases hp), next := ?_ }⟩
    rw [_root_.Link.Calls.NdState.afterNud_of_not_passes _
      (_root_.Link.Calls.NdState.passesRouter_reachableTimeout _ _ _)]
    simp [_root_.Link.Calls.NdState.applyNud, _root_.Link.Calls.NdState.act,
      _root_.Link.Calls.NdState.setEntry, nudStep_reachableTimeout_actions, _root_.Link.Calls.State.at]
  · replace h := LinkStep.collect_iff.mp h; obtain ⟨en, m, h⟩ := h; have h1 := h.clock_le; have h2 := h.cache_eq; have h3 := h.collectable; have notRouter := h.not_router; have h4 := h.missed; obtain rfl := h.next
    exact LinkStep.collect_iff.mpr ⟨en, m, { clock_le := h1, not_router := notRouter, cache_eq := h2, collectable := h3, missed := h4, next := rfl }⟩
  · replace h := LinkStep.nsUnsendable_iff.mp h; obtain ⟨m, h⟩ := h; have h1 := h.clock_le; have h2 := h.ipv6_on; have h3 := h.owed; have h4 := h.unassigned; have hm := h.missed; obtain rfl := h.next
    exact LinkStep.nsUnsendable_iff.mpr ⟨m, { clock_le := h1, ipv6_on := h2, owed := h3, unassigned := h4, missed := hm, next := rfl }⟩
  · replace h := LinkStep.evict_iff.mp h; obtain ⟨m, h⟩ := h
    refine LinkStep.evict_iff.mpr ⟨m, { clock_le := h.clock_le, enabled := h.enabled, not_router := h.not_router, claim_allowed := h.claim_allowed, missed := h.missed, body := ?_ }⟩
    cases cl with
    | peer =>
      rcases h.body with ⟨en, hc, hr, h1, h2, rfl⟩ | ⟨hc, hfu, rfl⟩
      · exact Or.inl ⟨en, hc, hr, h1, h2, rfl⟩
      · exact Or.inr ⟨hc, hfu, rfl⟩
    | send =>
      rcases h.body with ⟨en, hc, hr, h1, h2, rfl⟩ | ⟨en, hc, hr, hcap, rfl⟩ | ⟨hc, hfu, rfl⟩
      · exact Or.inl ⟨en, hc, hr, h1, h2, rfl⟩
      · exact Or.inr (Or.inl ⟨en, hc, hr, hcap, rfl⟩)
      · exact Or.inr (Or.inr ⟨hc, hfu, rfl⟩)
    | router =>
      rcases h.body with ⟨en, hc, hr, hcap, rfl⟩ | ⟨en, hc, hr, rfl⟩ | ⟨hc, hfu, rfl⟩
      · exact Or.inl ⟨en, hc, hr, hcap, rfl⟩
      · exact Or.inr (Or.inl ⟨en, hc, hr, rfl⟩)
      · exact Or.inr (Or.inr ⟨hc, hfu, rfl⟩)
  · replace h := LinkStep.retargetNa_iff.mp h; obtain ⟨pre, post, h⟩ := h; obtain rfl := h.next
    exact LinkStep.retargetNa_iff.mpr ⟨pre, post, {
      known_only := h.known_only, ipv6_on := h.ipv6_on,
      owed_split := h.owed_split, specified := h.specified,
      resolved := h.resolved, next := rfl }⟩

theorem runs_dest_eq {c : _root_.Link.Calls.Config} {q q' : _root_.Link.Calls.State}
    {es : List _root_.Link.Calls.Ev} (hes : ∀ e ∈ es, DestFreeEv e)
    (h : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q') :
    q'.nd.dest = q.nd.dest := by
  induction h with
  | nil h => subst h; rfl
  | snoc _ hstep ih =>
    exact (step_dest_eq (hes _ (List.mem_append_right _ (List.mem_singleton_self _))) hstep).trans
      (ih fun e he => hes e (List.mem_append_left _ he))

theorem runs_withDest {c : _root_.Link.Calls.Config} {q q' : _root_.Link.Calls.State}
    {es : List _root_.Link.Calls.Ev} (d : _root_.Link.Nd.Host.DestinationCache)
    (hes : ∀ e ∈ es, DestFreeEv e)
    (h : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q') :
    Machines.Rfc.Runs (fun x => x = withDest q d) (_root_.Link.Calls.Step c) es (withDest q' d) := by
  induction h with
  | nil h => subst h; exact .nil rfl
  | snoc _ hstep ih =>
    exact .snoc (ih fun e he => hes e (List.mem_append_left _ he))
      (step_withDest d (hes _ (List.mem_append_right _ (List.mem_singleton_self _))) hstep)

/-- A `Reachable` entry whose ReachableTime has not run out is left alone by its timer. -/
theorem neighbour_timer_reachable_idle (s : ArrayLink) (n : nd.Neighbour6)
    (hlive : n.failed = false)
    (hrc : n.entry.reach = .Reachable) (hel : ¬ (n.since.val + s.nd.reachable_ms.val ≤ s.now.val)) :
    discovery.Link.neighbour_timer Mem s s.now n = ok s := by
  have hel_f : elapsed s.now n.since s.nd.reachable_ms = ok false := by
    rw [elapsed_spec, decide_eq_false hel]
  unfold discovery.Link.neighbour_timer
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [hlive])), hrc, hel_f, Std.bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]

/-- Helper for step 1 of `sending6_spec`: optional `set_dest` update plus `missedAt`. -/
theorem sending6_dest_step {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (address destination : U128) (haddr_nz : address ≠ 0#u128) :
    ∃ s1 es_pre q1 m q_d d1,
      (if ((¬ decide (address.val / 2 ^ 120 = 0xff)) && (¬ decide (destination.val / 2 ^ 120 = 0xff))) &&
          (destination != 0#u128)
       then do let n ← nd.Nd.set_dest Mem s.nd destination address; ok { s with nd := n }
       else ok s) = ok s1 ∧
      s1 = { s with nd := { s.nd with dests := s1.nd.dests, dest_next := s1.nd.dest_next } } ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es_pre q1 ∧
      (∀ e ∈ es_pre, SilentAt c s.now.val e) ∧
      q1 = { q with nd := { q.nd with dest := q1.nd.dest } } ∧
      _root_.Link.Calls.missedAt c q1.nd s.now.val m ∧
      (let qt := { q1 with nd := { q1.nd with missedDeadline := m } }
       q_d = if _root_.Link.Nd.isMulticast (ip6Of address) ||
           _root_.Link.Nd.isMulticast (ip6Of destination) ||
           _root_.Link.Nd.isUnspecified (ip6Of destination) then qt
         else { qt with nd := { qt.nd with dest := qt.nd.dest.sent (ip6Of destination) (ip6Of address) } }) ∧
      q_d.nd.cache = q1.nd.cache ∧
      q_d.nd.missedDeadline = m ∧
      _root_.Link.Calls.missedAt c q_d.nd s1.now.val m ∧
      StateInv c s1 q_d ∧
      StateInv c s1 { q1 with nd := { q1.nd with dest := d1 } } ∧
      q_d = { q1 with nd := { q1.nd with dest := d1, missedDeadline := m } } ∧
      (if _root_.Link.Nd.isMulticast (ip6Of address) || _root_.Link.Nd.isMulticast (ip6Of destination) ||
          _root_.Link.Nd.isUnspecified (ip6Of destination) then q1
        else { q1 with nd := { q1.nd with dest := q1.nd.dest.sent (ip6Of destination) (ip6Of address) } }) =
        { q1 with nd := { q1.nd with dest := d1 } } := by
  obtain ⟨_, hmc_a_eq⟩ := is_multicast_spec address
  obtain ⟨_, hmc_d_eq⟩ := is_multicast_spec destination
  have h1 : ∃ s1 es_pre q1,
      (if ((¬ decide (address.val / 2 ^ 120 = 0xff)) && (¬ decide (destination.val / 2 ^ 120 = 0xff))) &&
          (destination != 0#u128)
       then do let n ← nd.Nd.set_dest Mem s.nd destination address; ok { s with nd := n }
       else ok s) = ok s1 ∧
      s1 = { s with nd := { s.nd with dests := s1.nd.dests, dest_next := s1.nd.dest_next } } ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es_pre q1 ∧
      (∀ e ∈ es_pre, SilentAt c s.now.val e) ∧
      q1 = { q with nd := { q.nd with dest := q1.nd.dest } } ∧
      StateInv c s1
        (if _root_.Link.Nd.isMulticast (ip6Of address) ||
            _root_.Link.Nd.isMulticast (ip6Of destination) ||
            _root_.Link.Nd.isUnspecified (ip6Of destination) then q1
         else { q1 with nd := { q1.nd with dest := q1.nd.dest.sent (ip6Of destination) (ip6Of address) } }) := by
    by_cases hcond : address.val / 2 ^ 120 ≠ 0xff ∧ destination.val / 2 ^ 120 ≠ 0xff ∧ destination ≠ 0#u128
    · obtain ⟨hanm, hdnm, hdnz⟩ := hcond
      obtain ⟨nd1, es_pre, q1, set_dest_post⟩ :=
        set_dest_spec inv destination address hdnz hdnm haddr_nz hanm
      have hset := set_dest_post.run
      have hnd1_eq := set_dest_post.frame
      have hruns_pre := set_dest_post.runs
      have hsil_pre := set_dest_post.silent
      have hq1_eq := set_dest_post.q1_frame
      have hinv1 := set_dest_post.inv
      have hc_t : (((¬ decide (address.val / 2 ^ 120 = 0xff)) && (¬ decide (destination.val / 2 ^ 120 = 0xff))) &&
          (destination != 0#u128)) = true := by
        rw [decide_eq_false hanm, decide_eq_false hdnm, bne_iff_ne.mpr hdnz]; decide
      have hflag_f : (_root_.Link.Nd.isMulticast (ip6Of address) ||
          _root_.Link.Nd.isMulticast (ip6Of destination) ||
          _root_.Link.Nd.isUnspecified (ip6Of destination)) = false := by
        rw [← hmc_a_eq, ← hmc_d_eq, decide_eq_false hanm, decide_eq_false hdnm]
        have hu : _root_.Link.Nd.isUnspecified (ip6Of destination) = false := by
          cases hu' : _root_.Link.Nd.isUnspecified (ip6Of destination)
          · rfl
          · exact absurd ((isUnspecified_ip6Of_iff destination).mp hu') hdnz
        rw [hu]; decide
      refine ⟨{ s with nd := nd1 }, es_pre, q1, ?_, ?_, hruns_pre, hsil_pre, hq1_eq, ?_⟩
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hc_t), hset, Std.bind_ok]
      · rw [hnd1_eq]
      · rw [hflag_f]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hinv1
    · have hc_f : ¬ ((((¬ decide (address.val / 2 ^ 120 = 0xff)) && (¬ decide (destination.val / 2 ^ 120 = 0xff))) &&
          (destination != 0#u128)) = true) := by
        intro h
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
        exact hcond ⟨h.1.1, h.1.2, h.2⟩
      have hflag_t : (_root_.Link.Nd.isMulticast (ip6Of address) ||
          _root_.Link.Nd.isMulticast (ip6Of destination) ||
          _root_.Link.Nd.isUnspecified (ip6Of destination)) = true := by
        rw [← hmc_a_eq, ← hmc_d_eq]
        by_cases ha : address.val / 2 ^ 120 = 0xff
        · rw [decide_eq_true ha]; simp
        · by_cases hd : destination.val / 2 ^ 120 = 0xff
          · rw [decide_eq_true hd]; simp
          · have hdz : destination = 0#u128 := by by_contra h; exact hcond ⟨ha, hd, h⟩
            have hu : _root_.Link.Nd.isUnspecified (ip6Of destination) = true :=
              (isUnspecified_ip6Of_iff destination).mpr hdz
            rw [hu]; simp
      refine ⟨s, [], q, ?_, rfl, .nil rfl, by simp, rfl, ?_⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hc_f)]
      · rw [hflag_t]; simp only [↓reduceIte]; exact inv
  obtain ⟨s1, es_pre, q1, hs1_exec, hs1_eq, hruns_pre, hsil_pre, hq1_eq, hinv1⟩ := h1
  obtain ⟨m, hm1⟩ := _root_.Link.Calls.exists_missedAt c q1.nd s.now.val
  have hs1_now : s1.now = s.now := by rw [hs1_eq]
  cases hfl : (_root_.Link.Nd.isMulticast (ip6Of address) ||
      _root_.Link.Nd.isMulticast (ip6Of destination) ||
      _root_.Link.Nd.isUnspecified (ip6Of destination)) with
  | true =>
    rw [hfl] at hinv1; simp only [↓reduceIte] at hinv1
    let q_d := { q1 with nd := { q1.nd with missedDeadline := m } }
    have hinv_qd : StateInv c s1 q_d := hinv1.with_missedDeadline m (fun h => hm1.mpr (Or.inl h))
    have hm_qd : _root_.Link.Calls.missedAt c q_d.nd s1.now.val m := by
      rw [hs1_now]; exact ⟨fun h => Or.inl h, fun h => h.elim id (fun hov => hm1.mpr (Or.inr hov))⟩
    refine ⟨s1, es_pre, q1, m, q_d, q1.nd.dest, hs1_exec, hs1_eq, hruns_pre, hsil_pre, hq1_eq, hm1, rfl, rfl, rfl, hm_qd, hinv_qd, hinv1, rfl, rfl⟩
  | false =>
    rw [hfl] at hinv1; simp only [Bool.false_eq_true, ↓reduceIte] at hinv1
    let q_base := { q1 with nd := { q1.nd with dest := q1.nd.dest.sent (ip6Of destination) (ip6Of address) } }
    let q_d := { q_base with nd := { q_base.nd with missedDeadline := m } }
    have hinv_qd : StateInv c s1 q_d := hinv1.with_missedDeadline m (fun h => hm1.mpr (Or.inl h))
    have hm_qd : _root_.Link.Calls.missedAt c q_d.nd s1.now.val m := by
      rw [hs1_now]; exact ⟨fun h => Or.inl h, fun h => h.elim id (fun hov => hm1.mpr (Or.inr hov))⟩
    refine ⟨s1, es_pre, q1, m, q_d, q_base.nd.dest, hs1_exec, hs1_eq, hruns_pre, hsil_pre, hq1_eq, hm1, rfl, rfl, rfl, hm_qd, hinv_qd, hinv1, rfl, rfl⟩


end LinkLayerNdCore
