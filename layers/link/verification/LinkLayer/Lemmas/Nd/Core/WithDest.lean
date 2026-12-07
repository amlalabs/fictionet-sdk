import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.Nd.Core.Apply6Repair
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.NextDue
import LinkLayer.Lemmas.Nd.Core.Query
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Lemmas.Nd.HostRfc
import LinkLayer.Lemmas.StationSend
import LinkLayer.Record.Clause.Calls
import LinkLayer.Effect.Nd.DrawNonceFrom
import LinkLayer.Effect.Nd.NoActions
import LinkLayer.Effect.Nd.InState
import LinkLayer.Effect.Nd.Same
import LinkLayer.Effect.Nd.NudStep

/-! # Neighbor Discovery core proofs for `Link<Arrays>`

This file: `is_multicast_spec`, `ip6Of_toList`, `withDest`, `DestFreeEv`, `nudStep_reachableTimeout_actions`, `step_dest_eq`, and more. -/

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
  simp only [hch_f, Bool.or_false, Bool.false_eq_true, and_false, ↓reduceIte, hcf, hns, _root_.Link.Calls.pushOwedUp_nil]

/-- The state with its Destination Cache replaced. -/
abbrev withDest (q : _root_.Link.Calls.State) (d : _root_.Link.Nd.Host.DestinationCache) :
    _root_.Link.Calls.State :=
  { q with nd := { q.nd with dest := d } }

/-- The events the timer of a `Reachable` entry logs: they do not read the Destination Cache and
leave it as it was. -/
def DestFreeEv (e : _root_.Link.Calls.Ev) : Prop :=
  (∃ t a, e = .nud t a .reachableTimeout) ∨ (∃ t a, e = .collect t a) ∨
    (∃ t a act, e = .nsUnsendable t a act) ∨
    (∃ t cl a, e = .evict t cl a) ∨ (∃ t s mac, e = .retargetNa t s mac)

theorem nudStep_reachableTimeout_actions (o : Option _root_.Link.Nd.Host.Entry) :
    (_root_.Link.Nd.Host.nudStep o .reachableTimeout).2 = [] := by
  rcases o with _ | en
  · rfl
  · by_cases h : en.reach = .reachable <;> simp [_root_.Link.Nd.Host.nudStep, h]

theorem step_dest_eq {c : _root_.Link.Calls.Config} {q q' : _root_.Link.Calls.State}
    {e : _root_.Link.Calls.Ev} (he : DestFreeEv e) (h : _root_.Link.Calls.Step c q e q') :
    q'.nd.dest = q.nd.dest := by
  rcases he with ⟨t, a, rfl⟩ | ⟨t, a, rfl⟩ | ⟨t, a, act, rfl⟩ | ⟨t, cl, a, rfl⟩ | ⟨t, s, mac, rfl⟩
  · replace h := LinkStep.nud_iff.mp h; obtain ⟨m, h⟩ := h; obtain rfl := h.next
    simp [_root_.Link.Calls.NdState.applyNud, _root_.Link.Calls.NdState.act,
      _root_.Link.Calls.NdState.setEntry, nudStep_reachableTimeout_actions]
  · replace h := LinkStep.collect_iff.mp h; obtain ⟨en, m, h⟩ := h; obtain rfl := h.next
    rfl
  · replace h := LinkStep.nsUnsendable_iff.mp h; obtain ⟨m, h⟩ := h; obtain rfl := h.next
    rfl
  · replace h := LinkStep.evict_iff.mp h; obtain ⟨m, h⟩ := h
    cases cl with
    | peer => obtain ⟨_, _, _, _, _, rfl⟩ := h.body; rfl
    | send =>
      rcases h.body with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> rfl
    | router =>
      rcases h.body with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  · replace h := LinkStep.retargetNa_iff.mp h; obtain ⟨_, _, _, h⟩ := h; obtain rfl := h.next
    rfl

theorem step_withDest {c : _root_.Link.Calls.Config} {q q' : _root_.Link.Calls.State}
    {e : _root_.Link.Calls.Ev} (d : _root_.Link.Nd.Host.DestinationCache) (he : DestFreeEv e)
    (h : _root_.Link.Calls.Step c q e q') :
    _root_.Link.Calls.Step c (withDest q d) e (withDest q' d) := by
  rcases he with ⟨t, a, rfl⟩ | ⟨t, a, rfl⟩ | ⟨t, a, act, rfl⟩ | ⟨t, cl, a, rfl⟩ | ⟨t, s, mac, rfl⟩
  · replace h := LinkStep.nud_iff.mp h; obtain ⟨m, h⟩ := h; have h1 := h.clock_le; have h2 := h.kind; have h3 := h.timer; have hm := h.missed; obtain rfl := h.next
    refine LinkStep.nud_iff.mpr ⟨m, { clock_le := h1, kind := h2, timer := h3, missed := hm, next := ?_ }⟩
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
      obtain ⟨en, hc, hr, h1, h2, rfl⟩ := h.body
      exact ⟨en, hc, hr, h1, h2, rfl⟩
    | send =>
      rcases h.body with ⟨en, hc, hr, h1, h2, rfl⟩ | ⟨en, hc, hr, hcap, rfl⟩
      · exact Or.inl ⟨en, hc, hr, h1, h2, rfl⟩
      · exact Or.inr ⟨en, hc, hr, hcap, rfl⟩
    | router =>
      rcases h.body with ⟨en, hc, hr, hcap, rfl⟩ | ⟨en, hc, hr, rfl⟩ | ⟨hc, hfu, rfl⟩
      · exact Or.inl ⟨en, hc, hr, hcap, rfl⟩
      · exact Or.inr (Or.inl ⟨en, hc, hr, rfl⟩)
      · exact Or.inr (Or.inr ⟨hc, hfu, rfl⟩)
  · replace h := LinkStep.retargetNa_iff.mp h; obtain ⟨pre, post, m, h⟩ := h; obtain rfl := h.next
    exact LinkStep.retargetNa_iff.mpr ⟨pre, post, m, {
      clock_le := h.clock_le, known_only := h.known_only, ipv6_on := h.ipv6_on,
      owed_split := h.owed_split, missed := h.missed, specified := h.specified,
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

/-- Loop invariant for `Link.wrapping6_loop`: reads 16 big-endian bytes at `HEADER + 24 = 38`,
zero-padding any out-of-bounds indices. -/
theorem wrapping6_loop_spec (out : Slice U8) :
    ∀ (k : Nat) (i : Usize) (acc : U128),
      16 - i.val = k → i.val ≤ 16 → acc.val < 256 ^ i.val →
      ∃ r, Link.wrapping6_loop out acc i = ok r ∧
        r.val = acc.val * 256 ^ k +
          Wire.beNat ((List.range k).map fun j => out.val.getD (38 + i.val + j) 0#u8) := by
  intro k
  induction k with
  | zero =>
    intro i acc hk hi _
    have hi16 : i = 16#usize := UScalar.eq_of_val_eq (by have : (16#usize).val = 16 := rfl; omega)
    rw [hi16, Link.wrapping6_loop]; simp [Wire.beNat]
  | succ k ih =>
    intro i acc hk hi hacc
    have hilt : i < 16#usize := by scalar_tac
    have h14 : HEADER = 14#usize := by unfold HEADER; rfl
    have h38 : HEADER + 24#usize = ok 38#usize := by
      have hsp := Usize.add_spec (x := HEADER) (y := 24#usize) (by rw [h14]; scalar_tac)
      obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec hsp
      have : r = 38#usize := UScalar.eq_of_val_eq (by rw [hrv, h14]; rfl)
      rwa [this] at hr
    obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := 38#usize) (y := i) (by scalar_tac))
    have hat1v' : at1.val = 38 + i.val := by simpa using hat1v
    let bval := out.val.getD (38 + i.val) 0#u8
    have hbyte : (if at1 < Slice.len out then Slice.index_usize out at1 else ok 0#u8) = ok bval := by
      by_cases hlt : at1 < Slice.len out
      · have hlt_nat : 38 + i.val < out.val.length := by rw [← hat1v']; simpa [Slice.length] using hlt
        rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
        obtain ⟨x, hx, hxv⟩ := LinkStationSend.ok_of_spec
          (Slice.index_usize_spec out at1 (by simp [Slice.length]; rw [hat1v']; exact hlt_nat))
        rw [hx]; congr 1
        dsimp only [bval]; rw [LinkStationSend.getD_eq _ _ _ hlt_nat, hxv]; congr 1
      · have hge_nat : out.val.length ≤ 38 + i.val := by
          rw [← hat1v']; have h1 : ¬ (at1.val < out.val.length) := fun hc => hlt (by simpa [Slice.length] using hc); omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)]
        dsimp only [bval]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge_nat]
    have hshl : ∃ s1 : U128, acc <<< 8#i32 = ok s1 ∧ s1.val = acc.val * 256 := by
      obtain ⟨s1, hs1, hs1v, _⟩ := LinkStationSend.ok_of_spec
        (U128.ShiftLeft_IScalar_spec (x := acc) (y := 8#i32) (by decide) (by decide))
      refine ⟨s1, hs1, ?_⟩
      have hpow : acc.val * 256 < U128.size := by
        have h1 : 256 ^ i.val * 256 ≤ 256 ^ 16 := by
          have : i.val + 1 ≤ 16 := by omega
          calc 256 ^ i.val * 256 = 256 ^ (i.val + 1) := by rw [Nat.pow_succ]
            _ ≤ 256 ^ 16 := Nat.pow_le_pow_right (by omega) this
        have h2 : (256 : Nat) ^ 16 = U128.size := by
          simp [U128.size, U128.numBits, UScalarTy.numBits]
        omega
      have hval : s1.val = (acc.val <<< 8) % U128.size := by
        simpa [U128.size, UScalar.size, UScalarTy.numBits] using hs1v
      rw [hval, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hpow]
    obtain ⟨s1, hs1, hs1v⟩ := hshl
    let b128 : U128 := UScalar.cast .U128 bval
    have hb128 : b128.val = bval.val := by
      rw [UScalar.cast_val_eq]
      have := bval.hBounds
      simp [UScalarTy.numBits] at this ⊢; omega
    have hor : (s1 ||| b128).val = acc.val * 256 + bval.val := by
      rw [UScalar.val_or, hs1v, hb128]
      have hlt : bval.val < 2 ^ 8 := bval.hBounds
      rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.shiftLeft_eq]
      exact (Nat.shiftLeft_add_eq_or_of_lt hlt acc.val).symm
    obtain ⟨i5, hi5, hi5v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have hi5v' : i5.val = i.val + 1 := by simpa using hi5v
    have hacc1 : (s1 ||| b128).val < 256 ^ i5.val := by
      rw [hor, hi5v', Nat.pow_succ]
      have hlt : bval.val < 256 := bval.hBounds
      have hmul : acc.val * 256 + 256 ≤ 256 ^ i.val * 256 := by
        have : acc.val + 1 ≤ 256 ^ i.val := by omega
        calc acc.val * 256 + 256 = (acc.val + 1) * 256 := by omega
          _ ≤ 256 ^ i.val * 256 := Nat.mul_le_mul_right 256 this
      omega
    obtain ⟨r, hr, hrv⟩ := ih i5 (s1 ||| b128) (by omega) (by omega) hacc1
    refine ⟨r, ?_, ?_⟩
    · rw [Link.wrapping6_loop]
      simp only [hilt, ↓reduceIte, h38, hat1, hbyte, hs1, lift, hi5, Std.bind_ok]
      exact hr
    · have hmap : ((List.range (k + 1)).map fun j => out.val.getD (38 + i.val + j) 0#u8) =
          bval :: ((List.range k).map fun j => out.val.getD (38 + i5.val + j) 0#u8) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        refine congrArg₂ List.cons (by simp [bval]) ?_
        apply List.map_congr_left; intro j _
        simp only [Function.comp_apply, hi5v']; congr 1; omega
      rw [hmap, Wire.beNat_cons, hrv, hor, Nat.add_mul, Nat.mul_assoc, ← Nat.pow_succ']
      rw [List.length_map, List.length_range, show k.succ = k + 1 from rfl]; omega

/-- `Link.wrapping6_loop out 0 0` extracts the IPv6 destination address at IPv6 header offset 24
(Ethernet frame offset 38), matching `ip6At ((out.val.drop 14).map ofWire) 24`. -/
theorem wrapping6_dst_spec (out : Slice U8) :
    ∃ dst, Link.wrapping6_loop out 0#u128 0#usize = ok dst ∧
      ip6Of dst = _root_.Link.Nd.ip6At ((out.val.drop 14).map _root_.Link.ofWire) 24 := by
  obtain ⟨r, hr, hrv⟩ := wrapping6_loop_spec out 16 0#usize 0#u128 rfl (by decide) (by decide)
  refine ⟨r, hr, ?_⟩
  simp only [show (0#u128).val = 0 from rfl, show (0#usize).val = 0 from rfl,
    Nat.zero_mul, Nat.zero_add, Nat.add_zero] at hrv
  let bs := (List.range 16).map fun j => out.val.getD (38 + j) 0#u8
  have hbytes : Wire.beBytes 16 r.val = bs := by
    rw [hrv]
    have h := Wire.beBytes_beNat bs
    have hl : bs.length = 16 := by simp [bs]
    rwa [hl] at h
  apply Vector.ext
  intro j hj
  have h1 : (ip6Of r)[j] = _root_.Link.ofWire (Wire.byte (r.val / 256 ^ (15 - j))) := by
    simpa [ip6Of, bytes16] using LinkNdHostRfc.addr_get r.val j hj
  rw [h1]
  have hget := Wire.beBytes_getElem? 16 r.val j hj
  rw [hbytes] at hget
  have hget2 : bs[j]? = some (out.val.getD (38 + j) 0#u8) := by
    simp only [bs, List.getElem?_map, List.getElem?_range hj, Option.map_some]
  rw [hget2] at hget
  have hbeq : Wire.byte (r.val / 256 ^ (15 - j)) = out.val.getD (38 + j) 0#u8 := Option.some.inj hget.symm
  rw [hbeq]
  simp only [_root_.Link.Nd.ip6At, Vector.getElem_ofFn, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_drop, show 14 + (24 + j) = 38 + j by omega]
  cases out.val[38 + j]? with
  | none => rfl
  | some b => rfl

/-- Loop invariant for `discovery.Link.withdraw_own_loop`: shifts `t[at+1 .. i)` left by 1 into
`t[at .. i-1)`, leaving indices `< at` and `≥ i` untouched. -/
theorem withdraw_own_loop_spec (i : Usize) (hi : i.val ≤ 4) :
    ∀ (k : Nat) (at' : Usize) (cur : Std.Array nd.Own 4#usize),
      i.val - 1 - at'.val = k → at'.val < i.val →
      ∃ t', discovery.Link.withdraw_own_loop Mem cur i at' = ok t' ∧
        (∀ j < at'.val, t'.val[j]? = cur.val[j]?) ∧
        (∀ j, at'.val ≤ j → j + 1 < i.val → t'.val[j]? = cur.val[j + 1]?) ∧
        (∀ j, i.val ≤ j → j < 4 → t'.val[j]? = cur.val[j]?) := by
  intro k
  induction k with
  | zero =>
    intro at' cur hk hat
    have hi1 : at'.val + 1 = i.val := by omega
    obtain ⟨i1, hi1_eq, hi1_val⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
    have hi1v : i1.val = at'.val + 1 := by simpa using hi1_val
    have hnlt : ¬ (i1 < i) := by
      intro hlt; have : i1.val < i.val := hlt; omega
    refine ⟨cur, ?_, fun _ _ => rfl, fun j hj1 hj2 => by omega, fun _ _ _ => rfl⟩
    rw [discovery.Link.withdraw_own_loop, hi1_eq, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hnlt)]
  | succ k ih =>
    intro at' cur hk hat
    have hi1_lt : at'.val + 1 < i.val := by omega
    obtain ⟨i1, hi1_eq, hi1_val⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
    have hi1v : i1.val = at'.val + 1 := by simpa using hi1_val
    have hlt : i1 < i := by scalar_tac
    have hcur_len : cur.val.length = 4 := cur.property
    obtain ⟨nxt, hnxt, hnxtv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec cur.to_slice i1 (by simp [Slice.length, Array.val_to_slice, hcur_len]; omega))
    have hnxt_eq : cur.val[at'.val + 1]? = some nxt := by
      have h := List.getElem?_eq_getElem (by rw [hcur_len]; omega : at'.val + 1 < cur.val.length)
      simp only [Array.val_to_slice, hi1v] at hnxtv; rw [hnxtv]; exact h
    obtain ⟨sl2, hsl2, hsl2v⟩ := LinkStationSend.ok_of_spec
      (Slice.update_spec cur.to_slice at' nxt (by simp [Slice.length, Array.val_to_slice, hcur_len]; omega))
    let cur1 : Std.Array nd.Own 4#usize := arrayMutBack cur sl2
    have hcur1_val : cur1.val = cur.val.set at'.val nxt := by
      have hb : sl2.val = cur.val.set at'.val nxt := by rw [hsl2v, slice_set_val, Array.val_to_slice]
      rw [arrayMutBack_val cur sl2 (by rw [hb, List.length_set, hcur_len]; rfl), hb]
    obtain ⟨t', ht', hpre, hmid, hpost⟩ := ih i1 cur1 (by omega) (by omega)
    refine ⟨t', ?_, ?_, ?_, ?_⟩
    · rw [discovery.Link.withdraw_own_loop, hi1_eq, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true hlt),
          mem_own_ref, Std.bind_ok, hnxt, Std.bind_ok, mem_own_mut, array_as_mut_eq, Std.bind_ok]
      simp only [uncurry_apply_pair, hsl2, Std.bind_ok]; exact ht'
    · intro j hj
      rw [hpre j (by omega), hcur1_val, List.getElem?_set_ne (by omega)]
    · intro j hj1 hj2
      by_cases hjeq : j = at'.val
      · subst hjeq
        rw [hpre at'.val (by omega), hcur1_val, List.getElem?_set_self (by rw [hcur_len]; omega), hnxt_eq]
      · rw [hmid j (by omega) hj2, hcur1_val, List.getElem?_set_ne (by omega)]
    · intro j hj1 hj2
      rw [hpost j hj1 hj2, hcur1_val, List.getElem?_set_ne (by omega)]

/-- Helper: removing an element at `at < len` from a slice `l.take len` whose keys are `Nodup`
equals filtering out that key. -/
private theorem take_remove_at_eq_filter {α : Type} (key : α → U128) (l : List α)
    (len at_ : Nat) (a : U128) (hlen : len ≤ l.length) (hat : at_ < len)
    (hnodup : ((l.take len).map key).Nodup)
    (hkey : key (l[at_]'(by omega)) = a) :
    l.take at_ ++ (l.take len).drop (at_ + 1) = (l.take len).filter (fun o => key o != a) := by
  have htl : (l.take len).length = len := by rw [List.length_take]; omega
  have hsplit : l.take len = l.take at_ ++ l[at_]'(by omega) :: (l.take len).drop (at_ + 1) := by
    have h1 : (l.take len).take at_ = l.take at_ := by rw [List.take_take, Nat.min_eq_left (by omega)]
    have h2 : (l.take len)[at_]'(by rw [htl]; exact hat) = l[at_]'(by omega) := List.getElem_take
    conv_lhs => rw [← List.take_append_drop at_ (l.take len), h1, List.drop_eq_getElem_cons (by rw [htl]; exact hat), h2]
  have hmap_nodup : ((l.take at_).map key ++ a :: ((l.take len).drop (at_ + 1)).map key).Nodup := by
    rw [← hkey, ← List.map_cons, ← List.map_append, ← hsplit]; exact hnodup
  have hnot_pre : ∀ x ∈ l.take at_, key x ≠ a := by
    intro x hx heq
    have hm := List.mem_map.mpr ⟨x, hx, heq⟩
    have hnd := (List.nodup_append.mp hmap_nodup).2.2 a hm a (List.mem_cons_self)
    exact hnd rfl
  have hnot_post : ∀ x ∈ (l.take len).drop (at_ + 1), key x ≠ a := by
    intro x hx heq
    have hm := List.mem_map.mpr ⟨x, hx, heq⟩
    have hnd := List.nodup_cons.mp (List.nodup_append.mp hmap_nodup).2.1
    exact hnd.1 hm
  conv_rhs => rw [hsplit, List.filter_append, List.filter_cons]
  have hf1 : (l.take at_).filter (fun o => key o != a) = l.take at_ :=
    List.filter_eq_self.mpr (fun x hx => by simp [hnot_pre x hx])
  have hf2 : ((l.take len).drop (at_ + 1)).filter (fun o => key o != a) = (l.take len).drop (at_ + 1) :=
    List.filter_eq_self.mpr (fun x hx => by simp [hnot_post x hx])
  simp [hf1, hf2, hkey]

/-- What `withdraw_own_pure` gives about `s'`. -/
structure WithdrawOwnPurePost (s : ArrayLink) (address : U128) (s' : ArrayLink) : Prop where
  run : discovery.Link.withdraw_own Mem s address = ok s'
  frame : s' = { s with
      nd := { s.nd with own := s'.nd.own, own_len := s'.nd.own_len, generation := s'.nd.generation }
      due := s'.due }
  own_len : s'.nd.own_len.val = (if ∃ i < s.nd.own_len.val, (s.nd.own.val[i]?).map nd.Own.address = some address
      then s.nd.own_len.val - 1 else s.nd.own_len.val)
  take_eq : s'.nd.own.val.take s'.nd.own_len.val = (s.nd.own.val.take s.nd.own_len.val).filter (fun o => o.address != address)
  due_bound : (dueBound s → dueBound s')

/-- Pure spec for `discovery.Link.withdraw_own`: removes `address` from `s.nd.own` (if present),
recomputes `due := next_due`, and preserves `dueBound`. -/
theorem withdraw_own_pure (s : ArrayLink) (address : U128)
    (hlen : s.nd.own_len.val ≤ 4)
    (hnodup : ((s.nd.own.val.take s.nd.own_len.val).map nd.Own.address).Nodup) :
    ∃ s', WithdrawOwnPurePost s address s' := by
  obtain ⟨at0, own_place_post⟩ := own_place_spec s.nd address hlen
  have hat0 := own_place_post.run
  have hat0_le := own_place_post.le
  have hat0_ne := own_place_post.before
  have hat0_lt := own_place_post.found
  have hown_len4 : s.nd.own.val.length = 4 := s.nd.own.property
  by_cases hat_eq : at0 = s.nd.own_len
  · have hnot_ex : ¬ ∃ i < s.nd.own_len.val, (s.nd.own.val[i]?).map nd.Own.address = some address := by
      rintro ⟨i, hi, hget⟩
      exact hat0_ne i (by rw [hat_eq]; exact hi) hget
    have hfilt_id : (s.nd.own.val.take s.nd.own_len.val).filter (fun o => o.address != address) =
        s.nd.own.val.take s.nd.own_len.val := by
      rw [List.filter_eq_self]; intro o ho
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ho
      have hj_lt : j < s.nd.own_len.val := by rw [List.length_take] at hj; omega
      have hget : s.nd.own.val[j]? = some ((s.nd.own.val.take s.nd.own_len.val)[j]'hj) := by
        rw [← List.getElem?_take_of_lt hj_lt, List.getElem?_eq_getElem hj]
      have hne : ((s.nd.own.val.take s.nd.own_len.val)[j]'hj).address ≠ address := fun heq =>
        hat0_ne j (by rw [hat_eq]; exact hj_lt) (by rw [hget, Option.map_some, heq])
      exact bne_iff_ne.mpr hne
    refine ⟨s, { run := ?_,
                 frame := rfl,
                 own_len := by rw [ite_eq_right hnot_ex],
                 take_eq := hfilt_id.symm,
                 due_bound := id }⟩
    unfold discovery.Link.withdraw_own
    rw [hat0, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true hat_eq)]
  · have hat_lt : at0.val < s.nd.own_len.val := by
      have : at0.val ≠ s.nd.own_len.val := fun e => hat_eq (UScalar.eq_of_val_eq e)
      omega
    obtain ⟨ofound, hof_get, hof_addr⟩ := hat0_lt hat_lt
    have hex : ∃ i < s.nd.own_len.val, (s.nd.own.val[i]?).map nd.Own.address = some address :=
      ⟨at0.val, hat_lt, by rw [hof_get, Option.map_some, hof_addr]⟩
    obtain ⟨t, ht_exec, ht_pre, ht_mid, ht_post⟩ :=
      withdraw_own_loop_spec s.nd.own_len hlen (s.nd.own_len.val - 1 - at0.val) at0 s.nd.own rfl hat_lt
    obtain ⟨len1, hlen1, hlen1v⟩ := LinkStationSend.ok_of_spec
      (Usize.sub_spec (x := s.nd.own_len) (y := 1#usize) (by have h1 : (1#usize).val = 1 := rfl; omega))
    have hlen1v' : len1.val = s.nd.own_len.val - 1 := by
      have h1 : (1#usize).val = 1 := rfl; have := hlen1v.1; omega
    have ht_len4 : t.val.length = 4 := t.property
    obtain ⟨sl1, hsl1, hsl1v⟩ := LinkStationSend.ok_of_spec
      (Slice.update_spec t.to_slice len1 nd.NO_OWN (by simp [Slice.length, Array.val_to_slice, ht_len4]; omega))
    let t1 : Std.Array nd.Own 4#usize := arrayMutBack t sl1
    have ht1_val : t1.val = t.val.set len1.val nd.NO_OWN := by
      have hb : sl1.val = t.val.set len1.val nd.NO_OWN := by rw [hsl1v, slice_set_val, Array.val_to_slice]
      rw [arrayMutBack_val t sl1 (by rw [hb, List.length_set, ht_len4]; rfl), hb]
    have ht1_take : t1.val.take len1.val = (s.nd.own.val.take s.nd.own_len.val).filter (fun o => o.address != address) := by
      have hlen_l : (t1.val.take len1.val).length = s.nd.own_len.val - 1 := by
        rw [List.length_take, ht1_val, List.length_set, ht_len4]; omega
      have hlen_r : (s.nd.own.val.take at0.val ++ (s.nd.own.val.take s.nd.own_len.val).drop (at0.val + 1)).length =
          s.nd.own_len.val - 1 := by
        rw [List.length_append, List.length_take, List.length_drop, List.length_take, hown_len4]; omega
      have h_eq_cat : t1.val.take len1.val = s.nd.own.val.take at0.val ++ (s.nd.own.val.take s.nd.own_len.val).drop (at0.val + 1) := by
        apply List.ext_getElem (by omega)
        intro j hj1 hj2
        have hjl : j < len1.val := by rw [hlen_l] at hj1; omega
        have hget_l : (t1.val.take len1.val)[j]? = t.val[j]? := by
          rw [List.getElem?_take_of_lt hjl, ht1_val, List.getElem?_set_ne (by omega)]
        by_cases hja : j < at0.val
        · have hget_r : (s.nd.own.val.take at0.val ++ (s.nd.own.val.take s.nd.own_len.val).drop (at0.val + 1))[j]? =
              s.nd.own.val[j]? := by
            have htk : (s.nd.own.val.take at0.val).length = at0.val := by rw [List.length_take, hown_len4]; omega
            rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt hja]
          have heq_opt : (t1.val.take len1.val)[j]? =
              (s.nd.own.val.take at0.val ++ (s.nd.own.val.take s.nd.own_len.val).drop (at0.val + 1))[j]? := by
            rw [hget_l, ht_pre j hja, hget_r]
          rw [List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj2] at heq_opt
          exact Option.some.inj heq_opt
        · have hget_r : (s.nd.own.val.take at0.val ++ (s.nd.own.val.take s.nd.own_len.val).drop (at0.val + 1))[j]? =
              s.nd.own.val[j + 1]? := by
            have htk : (s.nd.own.val.take at0.val).length = at0.val := by rw [List.length_take, hown_len4]; omega
            rw [List.getElem?_append_right (by omega), htk, List.getElem?_drop,
                List.getElem?_take_of_lt (by omega), show at0.val + 1 + (j - at0.val) = j + 1 by omega]
          have heq_opt : (t1.val.take len1.val)[j]? =
              (s.nd.own.val.take at0.val ++ (s.nd.own.val.take s.nd.own_len.val).drop (at0.val + 1))[j]? := by
            rw [hget_l, ht_mid j (by omega) (by omega), hget_r]
          rw [List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj2] at heq_opt
          exact Option.some.inj heq_opt
      rw [h_eq_cat]
      have hget_at : s.nd.own.val[at0.val]? = some (s.nd.own.val[at0.val]'(by rw [hown_len4]; omega)) :=
        List.getElem?_eq_getElem (by rw [hown_len4]; omega)
      have hkey_at : (s.nd.own.val[at0.val]'(by rw [hown_len4]; omega)).address = address := by
        rw [hof_get] at hget_at; cases hget_at; exact hof_addr
      exact take_remove_at_eq_filter nd.Own.address s.nd.own.val s.nd.own_len.val at0.val address
        (by rw [hown_len4]; exact hlen) hat_lt hnodup hkey_at
    let gen1 := core.num.U64.wrapping_add s.nd.generation 1#u64
    let s2_pre : ArrayLink := { s with nd := { s.nd with own := t1, own_len := len1, generation := gen1 } }
    obtain ⟨d2, hd2, hd2_bound, _⟩ := next_due_spec s2_pre (by change len1.val ≤ 4; omega)
    let s' : ArrayLink := { s2_pre with due := d2 }
    refine ⟨s', { run := ?_,
                  frame := rfl,
                  own_len := by rw [ite_eq_left hex]; exact hlen1v',
                  take_eq := ht1_take,
                  due_bound := fun _ => hd2_bound }⟩
    unfold discovery.Link.withdraw_own
    rw [hat0, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hat_eq),
        ht_exec, Std.bind_ok, hlen1, Std.bind_ok, mem_own_mut, array_as_mut_eq, Std.bind_ok]
    simp only [uncurry_apply_pair, hsl1, Std.bind_ok, lift]
    change (do let i2 ← discovery.Link.next_due Mem s2_pre; ok { s2_pre with due := i2 }) = ok s'
    rw [hd2, Std.bind_ok]

/-- Spec for `discovery.Link.new_own` on an Ethernet link. -/
theorem new_own_spec (s : ArrayLink) (hmed : s.medium = .Ethernet)
    (hnonces : LinkEffect.Nd.StreamOk s.nd.nonces) (address : U128) (anycast : Bool) :
    ∃ own s',
      discovery.Link.new_own Mem s s.now address anycast = ok (own, s') ∧
      if _root_.Link.Nd.Host.NeedsDad s.nd.dad_transmits.val anycast then
        ∃ (dl nonce : U64) (nonces' : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20),
          dl.val = activeAt s.now.val ∧
          LinkEffect.Nd.DrawNonceRun s.nd.nonces nonce nonces' ∧
          own = { nd.NO_OWN with
                    address := address, anycast := anycast, state := .Tentative,
                    deadline := dl, nonce := nonce } ∧
          s' = { s with nd := { s.nd with nonces := nonces' }, due := if dl < s.due then dl else s.due }
      else
        own = { nd.NO_OWN with address := address, anycast := anycast, state := .Assigned } ∧
        s' = s := by
  obtain ⟨b, hb_exec, hb_eq⟩ := LinkStationSend.ok_of_spec
    (LinkNdHostRfc.needs_dad_rfc s.nd.dad_transmits anycast)
  have hmed_eq : { s with medium := Medium.Ethernet } = s := by cases s; simp at hmed; subst hmed; rfl
  cases hnd : _root_.Link.Nd.Host.NeedsDad s.nd.dad_transmits.val anycast with
  | true =>
    rw [hnd] at hb_eq; subst hb_eq
    obtain ⟨dl, hdl, hdlv, _⟩ := active_at_val s.now
    obtain ⟨nonce, nonces', hdraw, hrun⟩ := LinkEffect.Nd.draw_nonce_spec Mem s.nd hnonces
    let s_mid : ArrayLink := { s with nd := { s.nd with nonces := nonces' } }
    have hsch := schedule_spec s_mid dl
    have hs_mid_eq : { s with medium := Medium.Ethernet, nd := { s.nd with nonces := nonces' } } = s_mid := by
      cases s; simp at hmed; subst hmed; rfl
    refine ⟨{ nd.NO_OWN with
                address := address, anycast := anycast, state := .Tentative,
                deadline := dl, nonce := nonce },
      { s with nd := { s.nd with nonces := nonces' }, due := if dl < s.due then dl else s.due }, ?_, ?_⟩
    · unfold discovery.Link.new_own
      rw [hmed]; simp only [Std.bind_ok, uncurry_apply_pair, hb_exec, Bool.true_and, ↓reduceIte, hdl, hdraw]
      rw [hs_mid_eq, hsch]; simp only [Std.bind_ok, s_mid, hmed]
    · simp only [↓reduceIte]; exact ⟨dl, nonce, nonces', hdlv, hrun, rfl, rfl⟩
  | false =>
    rw [hnd] at hb_eq; subst hb_eq
    refine ⟨{ nd.NO_OWN with address := address, anycast := anycast, state := .Assigned }, s, ?_, ?_⟩
    · unfold discovery.Link.new_own
      rw [hmed]; simp only [Std.bind_ok, uncurry_apply_pair, hb_exec, Bool.true_and, Bool.false_eq_true, ↓reduceIte, hmed_eq]
    · simp

private theorem nodup_eraseDupsBy_loop {α : Type} [BEq α] [LawfulBEq α]
    (l acc : List α) (hacc : acc.Nodup) :
    (List.eraseDupsBy.loop (· == ·) l acc).Nodup := by
  induction l generalizing acc with
  | nil => simpa [List.eraseDupsBy.loop] using List.nodup_reverse.mpr hacc
  | cons x xs ih =>
    unfold List.eraseDupsBy.loop; split
    · exact ih acc hacc
    · rename_i h
      apply ih (x :: acc)
      rw [List.nodup_cons]
      refine ⟨fun hmem => ?_, hacc⟩
      rw [List.any_eq_true.mpr ⟨x, hmem, beq_self_eq_true x⟩] at h
      cases h

private theorem nodup_eraseDups {α : Type} [BEq α] [LawfulBEq α] (l : List α) :
    l.eraseDups.Nodup :=
  nodup_eraseDupsBy_loop l [] List.nodup_nil

/-- Exact count of occupied IPv6 address slots in `s.nd.own`: live entries in
`q.nd.own` plus distinct duplicate addresses in `q.dups`. -/
theorem own_dups_count_eq {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) :
    q.nd.own.length + (q.dups.map Prod.fst).eraseDups.length = s.nd.own_len.val := by
  let l := s.nd.own.val.take s.nd.own_len.val
  have hl_len : l.length = s.nd.own_len.val := by
    simp [l, List.length_take, s.nd.own.property]; exact inv.own_len_le
  let dupsInL : List _root_.Link.Nd.Ip6 :=
    (l.filter (fun o => decide (o.state = .Duplicate))).map (fun o => ip6Of o.address)
  have hsum : q.nd.own.length + dupsInL.length = l.length := by
    rw [inv.own_eq]
    dsimp only [dupsInL, l]
    rw [List.length_map]
    generalize s.nd.own.val.take s.nd.own_len.val = xs
    induction xs with
    | nil => simp
    | cons o os ih =>
      cases hst : o.state <;> simp [hst] <;> omega
  have hnod_L : dupsInL.Nodup := by
    have hsub : (l.filter (fun o => decide (o.state = .Duplicate))).map nd.Own.address |>.Nodup :=
      inv.own_nodup.sublist (List.Sublist.map nd.Own.address List.filter_sublist)
    have hmap : dupsInL = ((l.filter (fun o => decide (o.state = .Duplicate))).map nd.Own.address).map ip6Of := by
      simp [dupsInL, List.map_map, Function.comp]
    rw [hmap]
    exact hsub.map (fun _ _ h => ip6Of_inj h)
  have hnod_Q : (q.dups.map Prod.fst).eraseDups.Nodup := nodup_eraseDups _
  have hperm : (q.dups.map Prod.fst).eraseDups.Perm dupsInL := by
    rw [List.perm_ext_iff_of_nodup hnod_Q hnod_L]
    intro a
    rw [List.mem_eraseDups, List.mem_map]
    constructor
    · rintro ⟨⟨a', d⟩, hmem, rfl⟩
      obtain ⟨o, ho, hst, hip⟩ := (inv.dups_mem a').mp ⟨d, hmem⟩
      exact List.mem_map.mpr ⟨o, List.mem_filter.mpr ⟨ho, by simp [hst]⟩, hip⟩
    · intro hm
      obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hm
      obtain ⟨ho_l, hst⟩ := List.mem_filter.mp ho
      obtain ⟨d, hd⟩ := (inv.dups_mem (ip6Of o.address)).mpr ⟨o, ho_l, of_decide_eq_true hst, rfl⟩
      exact ⟨(ip6Of o.address, d), hd, rfl⟩
  rw [hperm.length_eq, hsum, hl_len]

/-! ## Part 4A: `dad_timer`, `neighbour_timer`, `timers_loop0/1/2`, and `timers` -/

/-- Helper: `FromU32U8.from 1#u8 = 1#u32`. -/
theorem from_u32_u8_one : core.convert.num.FromU32U8.from 1#u8 = 1#u32 := by decide

/-- Helper: `StateInv` implies `q.nd.test (ip6Of o.address) = some ⟨o.dad.sent.val, 0⟩`
for any tentative `own[at']`. -/
theorem own_test_some {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (at' : Nat) (hat : at' < s.nd.own_len.val)
    (o : nd.Own) (ho : s.nd.own.val[at']? = some o) (hst : o.state = .Tentative) :
    q.nd.test (ip6Of o.address) = some ⟨o.dad.sent.val, 0⟩ := by
  unfold _root_.Link.Calls.NdState.test
  rw [inv.own_eq]
  have hmem : o ∈ s.nd.own.val.take s.nd.own_len.val := by
    have h1 : (s.nd.own.val.take s.nd.own_len.val)[at']? = some o := by
      rw [List.getElem?_take_of_lt hat]; exact ho
    exact List.mem_of_getElem? h1
  have hnodup := inv.own_nodup
  let f : nd.Own → Option _root_.Link.Nd.Host.OwnAddress := fun x =>
    match x.state with
    | .Tentative => some ⟨ip6Of x.address, x.anycast, .tentative ⟨x.dad.sent.val, 0⟩, none, none⟩
    | .Assigned => some ⟨ip6Of x.address, x.anycast, .assigned false, none, none⟩
    | .Duplicate => none
  suffices h : ∀ l : List nd.Own, (l.map nd.Own.address).Nodup → o ∈ l →
      ((l.filterMap f).findSome? fun (x : _root_.Link.Nd.Host.OwnAddress) =>
          if x.address = ip6Of o.address then
            match x.status with | .tentative d => some d | .assigned _ => none
          else none) = some ⟨o.dad.sent.val, 0⟩ by
    exact h _ hnodup hmem
  intro l
  induction l with
  | nil => intro _ hm; cases hm
  | cons x xs ih =>
    intro hnd hm
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hm with rfl | htail
    · simp [f, hst]
    · have hne : x.address ≠ o.address := fun e => hnd.1 (e ▸ List.mem_map_of_mem htail)
      have hne_ip : ip6Of x.address ≠ ip6Of o.address := fun e => hne (ip6Of_inj e)
      cases hx : x.state <;> simp [f, hx, hne_ip, ih hnd.2 htail]

/-- Helper: setting a single tentative `own[at']` to `.Assigned` matches `List.map` in `TestEnds`. -/
theorem own_filterMap_set_assigned (l : List nd.Own) (k : Nat) (o : nd.Own) (dl : U64)
    (hk : k < l.length) (hget : l[k]? = some o) (hnd : (l.map nd.Own.address).Nodup)
    (hst : o.state = .Tentative) :
    let f : nd.Own → Option _root_.Link.Nd.Host.OwnAddress := fun x =>
      match x.state with
      | .Tentative => some ⟨ip6Of x.address, x.anycast, .tentative ⟨x.dad.sent.val, 0⟩, none, none⟩
      | .Assigned => some ⟨ip6Of x.address, x.anycast, .assigned false, none, none⟩
      | .Duplicate => none
    (l.set k { o with state := .Assigned, deadline := dl }).filterMap f =
      (l.filterMap f).map (fun x => if x.address = ip6Of o.address then { x with status := .assigned false } else x) := by
  intro f
  induction l generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      simp only [List.set_cons_zero, List.filterMap_cons, f, hst, List.map_cons, ↓reduceIte]
      congr 1
      have hmap_id : ∀ ys : List _root_.Link.Nd.Host.OwnAddress,
          (∀ y ∈ ys, y.address ≠ ip6Of x.address) →
          ys.map (fun y => if y.address = ip6Of x.address then { y with status := .assigned false } else y) = ys := by
        intro ys hys
        induction ys with
        | nil => rfl
        | cons u us ihu =>
          have hu := hys u List.mem_cons_self
          simp only [List.map_cons, hu, ↓reduceIte, ihu (fun v hv => hys v (List.mem_cons_of_mem _ hv))]
      symm; refine hmap_id _ fun y hy => ?_
      obtain ⟨z, hz, hfz⟩ := List.mem_filterMap.mp hy
      have hne : z.address ≠ x.address := fun e => hnd.1 (e ▸ List.mem_map_of_mem hz)
      have hne_ip : ip6Of z.address ≠ ip6Of x.address := fun e => hne (ip6Of_inj e)
      cases hzs : z.state <;> simp only [hzs, Option.some.injEq] at hfz
      · subst hfz; exact hne_ip
      · subst hfz; exact hne_ip
      · cases hfz
    | succ k' =>
      simp only [List.getElem?_cons_succ] at hget
      have hmem : o ∈ xs := List.mem_of_getElem? hget
      have hne : x.address ≠ o.address := fun e => hnd.1 (e ▸ List.mem_map_of_mem hmem)
      have hne_ip : ip6Of x.address ≠ ip6Of o.address := fun e => hne (ip6Of_inj e)
      simp only [List.set_cons_succ, List.filterMap_cons, f]
      cases hxs : x.state with
      | Tentative | Assigned =>
        simp only [List.map_cons, hne_ip, ↓reduceIte]
        congr 1; exact ih k' (by simpa using hk) hget hnd.2
      | Duplicate =>
        exact ih k' (by simpa using hk) hget hnd.2

end LinkLayerNdCore
