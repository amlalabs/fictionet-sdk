import RouterProofs.Top.BridgePlacesNd6
import LinkLayer.Effect.New
import LinkLayer.Effect.NdNew
import LinkLayer.Effect.Nd.Source
import LinkLayer.Effect.WhenElapsed
import LinkLayer.Effect.WhenReadyAt
import LinkLayer.Effect.Spaced
import LinkLayer.Effect.SpacedFrom
import LinkLayer.Effect.ReadyAt
import LinkLayer.Effect.Wanted
import LinkLayer.Effect.RequestHeader
import LinkLayer.Effect.FailDueArp
import LinkLayer.Effect.Emptied

/-! # Extra settling invariant for `RouterLink` links

Defines `ExtraSettleInv` and `NdTimersQuiet` for `RouterLink` links,
provides core arithmetic and array lookup helpers, and establishes
`ExtraSettleInv` on `Link::new`. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link

open RouterProofs.Effect.Places (PLink PNd)

set_option autoImplicit false

namespace RouterProofs.Top

/-! ## 1. `ExtraSettleInv` and `NdTimersQuiet` -/

/-- Settling-side structural invariant for a `RouterLink` link. -/
structure ExtraSettleInv (s : PLink) : Prop where
  enabled_yes : s.nd.enabled = .Yes
  solicit_at_max : s.nd.solicit_at = core.num.U64.MAX
  dad_transmits_eq : s.nd.dad_transmits = nd.DUP_ADDR_DETECT_TRANSMITS
  arp_sent_le : ∀ j < 8, ∀ n, s.neighbours.val[j]? = some n → n.sent.val ≤ 3
  hint_at_lt : s.neighbour_hint.at.val < 8
  cache_nodup : ∀ i j, i < 8 → j < 8 → i ≠ j → ∀ ni nj,
    s.nd.cache.val[i]? = some ni → s.nd.cache.val[j]? = some nj →
    ni.address ≠ 0#u128 → ni.address ≠ nj.address
  own_dad_inv : ∀ j < s.nd.own_len.val, ∀ o,
    s.nd.own.val[j]? = some o → o.state = .Tentative →
    o.refused = .Never ∧ o.dad.sent.val ≤ s.nd.dad_transmits.val ∧
      (0 < o.dad.sent.val →
        o.deadline.val = min (o.last.val + s.nd.retrans_ms.val) (U64.max - 1))
  cache_deadline_inv : ∀ j < 8, ∀ n,
    s.nd.cache.val[j]? = some n → n.address ≠ 0#u128 →
    (n.failed = true → n.want_ns = .Nothing ∧ n.entry.reach ≠ .Reachable) ∧
    (n.want_ns ≠ .Nothing → n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe) ∧
    (n.failed = false → match n.entry.reach with
      | .Stale => n.deadline = core.num.U64.MAX
      | .Reachable =>
        n.deadline.val = min (n.since.val + s.nd.reachable_ms.val) (U64.max - 1)
      | .Delay =>
        n.deadline.val = min (n.since.val + nd.DELAY_FIRST_PROBE_TIME_MS.val) (U64.max - 1)
      | .Incomplete | .Probe =>
        n.deadline = core.num.U64.MAX ∨
          (n.want_ns = .Nothing ∧
            n.deadline.val = min (n.since.val + s.nd.retrans_ms.val) (U64.max - 1)))
  ip_cache_empty : s.medium = .Ip → ∀ j < 8, ∀ n,
    s.nd.cache.val[j]? = some n → n.address = 0#u128
  own_dad_zero_deadline : ∀ j < s.nd.own_len.val, ∀ o,
    s.nd.own.val[j]? = some o → o.state = .Tentative → o.dad.sent = 0#u32 →
    o.deadline.val ≤ s.now.val
  due_le_dad : ∀ j < s.nd.own_len.val, ∀ o,
    s.nd.own.val[j]? = some o → o.state = .Tentative →
    s.due.val ≤ o.deadline.val
  due_le_cache : ∀ j < 8, ∀ n, s.nd.cache.val[j]? = some n →
    n.address ≠ 0#u128 → s.due.val ≤ n.deadline.val
  due_le_ns : (∃ src, nd.Nd.assigned_source Effect.Places.placesMem s.nd = ok src ∧
      (src ≠ 0#u128 ∨ nd.Nd.has_tentative Effect.Places.placesMem s.nd = ok false)) →
    ∀ j < 8, ∀ n, s.nd.cache.val[j]? = some n →
    n.address ≠ 0#u128 → n.want_ns ≠ .Nothing →
    (n.ns_spaced_from = .Never → s.due.val = 0) ∧
    (∀ f, n.ns_spaced_from = .At f →
      s.due.val ≤ min (f.val + s.nd.retrans_ms.val) (U64.max - 1))
  due_le_ns_tentative :
    nd.Nd.assigned_source Effect.Places.placesMem s.nd = ok 0#u128 →
    nd.Nd.has_tentative Effect.Places.placesMem s.nd = ok true →
    ∀ j < 8, ∀ n, s.nd.cache.val[j]? = some n →
    n.address ≠ 0#u128 → n.want_ns ≠ .Nothing →
    s.due.val ≤ LinkLayerState.activeAt (LinkLayerState.unsendableTentativeAt s.nd.retrans_ms.val n)
  arp_sent_want : ∀ j < 8, ∀ n, s.neighbours.val[j]? = some n →
    LinkEffect.isPending n.kept → 0 < n.sent.val → n.want = .Yes
  arp_due_le_pending : s.addresses_len ≠ 0#usize →
    ∀ j < 8, ∀ n, s.neighbours.val[j]? = some n →
      LinkEffect.isPending n.kept → n.want = .Yes →
      s.arp_due.val ≤ max s.now.val (max (LinkEffect.readyTime n).val
        (if n.sent = ARP_ATTEMPTS then min n.failed.until.val (U64.max - 1) else 0))
  now_lt_max : s.now.val < U64.max
  reachable_pos : 0 < s.nd.reachable_ms.val

/-- Advancing a clock strictly below `U64.max` keeps it strictly below `U64.max`. -/
theorem advancedNow_lt_max {cur now : U64} (h : cur.val < U64.max) :
    (LinkEffect.advancedNow cur now).val < U64.max := by
  rw [LinkEffect.advancedNow_val]
  have hu : 1 ≤ U64.max := by scalar_tac
  omega

/-- `nd::Nd::assigned_source` depends only on `own` and `own_len`. -/
theorem places_assigned_source_congr {n1 n2 : PNd}
    (hown : n1.own = n2.own) (hlen : n1.own_len = n2.own_len) :
    nd.Nd.assigned_source Effect.Places.placesMem n1 =
    nd.Nd.assigned_source Effect.Places.placesMem n2 := by
  unfold nd.Nd.assigned_source nd.Nd.owned
  rw [hown, hlen]

/-- `nd::Nd::has_tentative` depends only on `own` and `own_len`. -/
theorem places_has_tentative_congr {n1 n2 : PNd}
    (hown : n1.own = n2.own) (hlen : n1.own_len = n2.own_len) :
    nd.Nd.has_tentative Effect.Places.placesMem n1 =
    nd.Nd.has_tentative Effect.Places.placesMem n2 := by
  unfold nd.Nd.has_tentative nd.Nd.owned
  rw [hown, hlen]

/-- Field-by-field transport helper for `ExtraSettleInv`. -/
theorem extraSettleInv_copy {s s' : PLink} (h : ExtraSettleInv s)
    (h1 : s'.nd.enabled = s.nd.enabled := by rfl)
    (h2 : s'.nd.solicit_at = s.nd.solicit_at := by rfl)
    (h3 : s'.nd.dad_transmits = s.nd.dad_transmits := by rfl)
    (h4 : s'.neighbours = s.neighbours := by rfl)
    (h5 : s'.neighbour_hint = s.neighbour_hint := by rfl)
    (h6 : s'.nd.cache = s.nd.cache := by rfl)
    (h7 : s'.nd.own = s.nd.own := by rfl)
    (h8 : s'.nd.own_len = s.nd.own_len := by rfl)
    (h9 : s'.nd.retrans_ms = s.nd.retrans_ms := by rfl)
    (h10 : s'.nd.reachable_ms = s.nd.reachable_ms := by rfl)
    (h11 : s'.medium = s.medium := by rfl)
    (h12 : s.now.val ≤ s'.now.val := by exact Nat.le_refl _)
    (h13 : s'.due.val ≤ s.due.val := by exact Nat.le_refl _)
    (h14 : s'.now.val < U64.max := by
      first
      | assumption
      | (have hx : ExtraSettleInv _ := by assumption; exact hx.now_lt_max)
      | (have hx : ExtraSettleInv _ := by assumption; exact advancedNow_lt_max hx.now_lt_max))
    (h15 : s'.addresses_len = s.addresses_len := by rfl)
    (h16 : s'.arp_due.val ≤ s.arp_due.val := by exact Nat.le_refl _) :
    ExtraSettleInv s' :=
  { enabled_yes := h1 ▸ h.enabled_yes
    solicit_at_max := h2 ▸ h.solicit_at_max
    dad_transmits_eq := h3 ▸ h.dad_transmits_eq
    arp_sent_le := h4 ▸ h.arp_sent_le
    hint_at_lt := h5 ▸ h.hint_at_lt
    cache_nodup := h6 ▸ h.cache_nodup
    own_dad_inv := by
      rw [h7, h8, h3, h9]
      exact h.own_dad_inv
    cache_deadline_inv := by
      rw [h6, h9, h10]
      exact h.cache_deadline_inv
    ip_cache_empty := by
      rw [h11, h6]
      exact h.ip_cache_empty
    own_dad_zero_deadline := by
      intro j hj o hget hst hz
      rw [h8] at hj; rw [h7] at hget
      exact Nat.le_trans (h.own_dad_zero_deadline j hj o hget hst hz) h12
    due_le_dad := by
      intro j hj o hget hst
      rw [h8] at hj; rw [h7] at hget
      exact Nat.le_trans h13 (h.due_le_dad j hj o hget hst)
    due_le_cache := by
      intro j hj n hget hne
      rw [h6] at hget
      exact Nat.le_trans h13 (h.due_le_cache j hj n hget hne)
    due_le_ns := by
      intro hsrc j hj n hget hne hw
      rw [places_assigned_source_congr h7 h8, places_has_tentative_congr h7 h8] at hsrc
      rw [h6] at hget
      obtain ⟨hnev, hat⟩ := h.due_le_ns hsrc j hj n hget hne hw
      refine ⟨fun hn => Nat.eq_zero_of_le_zero (Nat.le_trans h13 (by rw [hnev hn])),
        fun f hf => ?_⟩
      rw [h9]
      exact Nat.le_trans h13 (hat f hf)
    due_le_ns_tentative := by
      intro hasrc htent j hj n hget hne hw
      rw [places_assigned_source_congr h7 h8] at hasrc
      rw [places_has_tentative_congr h7 h8] at htent
      rw [h6] at hget
      rw [h9]
      exact Nat.le_trans h13 (h.due_le_ns_tentative hasrc htent j hj n hget hne hw)
    arp_sent_want := h4 ▸ h.arp_sent_want
    arp_due_le_pending := by
      intro haddr j hj n hget hpend hwant
      rw [h15] at haddr; rw [h4] at hget
      have hle := h.arp_due_le_pending haddr j hj n hget hpend hwant
      omega
    now_lt_max := h14
    reachable_pos := h10 ▸ h.reachable_pos }

/-- `LinkEffect.advancedLink` preserves `ExtraSettleInv` for any `now : U64`. -/
theorem extraSettleInv_advancedLink {s : PLink} {now : U64} (h : ExtraSettleInv s) :
    ExtraSettleInv (LinkEffect.advancedLink s now) :=
  extraSettleInv_copy h
    (h12 := LinkEffect.le_advancedNow s.now now)
    (h14 := advancedNow_lt_max h.now_lt_max)

/-- Quiescence of ND6 timers at millisecond `ms` (established right after
`discovery::Link::timers` runs at `ms` with `owed_up_len = 0`). -/
structure NdTimersQuiet (ms : Nat) (s : PLink) : Prop where
  dad_quiet : ∀ j < s.nd.own_len.val, ∀ o,
    s.nd.own.val[j]? = some o → o.state = .Tentative →
    ms < o.deadline.val ∨ o.dad.sent.val ≠ s.nd.dad_transmits.val ∨
      ms < o.last.val + s.nd.retrans_ms.val
  cache_deadline_gt : ∀ j < 8, ∀ n,
    s.nd.cache.val[j]? = some n → n.address ≠ 0#u128 → ms < n.deadline.val
  cache_unsendable_quiet : ∀ (now : U64), now.val = ms →
    ∀ j < 8, ∀ n, s.nd.cache.val[j]? = some n →
    n.address ≠ 0#u128 → n.want_ns ≠ .Nothing →
    nd.Nd.assigned_source Effect.Places.placesMem s.nd = ok 0#u128 →
    nd.Nd.has_tentative Effect.Places.placesMem s.nd = ok false →
    discovery.Link.ns_ready Effect.Places.placesMem s n.ns_spaced_from now = ok false
  cache_unsendable_tentative_quiet : ∀ (now : U64), now.val = ms →
    ∀ j < 8, ∀ n, s.nd.cache.val[j]? = some n →
    n.address ≠ 0#u128 → n.want_ns ≠ .Nothing →
    nd.Nd.assigned_source Effect.Places.placesMem s.nd = ok 0#u128 →
    nd.Nd.has_tentative Effect.Places.placesMem s.nd = ok true →
    discovery.Link.ns_ready Effect.Places.placesMem s n.ns_spaced_from now = ok false ∨
      ms < LinkLayerState.unsendableBaseVal n + LinkLayerState.unsendableWaitVal s.nd.retrans_ms.val

/-- `NdTimersQuiet` depends only on `s.nd`. -/
theorem ndTimersQuiet_of_nd_eq {ms : Nat} {s s' : PLink}
    (hq : NdTimersQuiet ms s) (hnd : s'.nd = s.nd) : NdTimersQuiet ms s' :=
  { dad_quiet := by rw [hnd]; exact hq.dad_quiet
    cache_deadline_gt := by rw [hnd]; exact hq.cache_deadline_gt
    cache_unsendable_quiet := by
      intro now hnow j hj n hget hne hw hasrc htent
      have hretrans : s'.nd.retrans_ms = s.nd.retrans_ms := congrArg nd.Nd.retrans_ms hnd
      unfold discovery.Link.ns_ready
      rw [hretrans]
      exact hq.cache_unsendable_quiet now hnow j hj n (hnd ▸ hget) hne hw
        (hnd ▸ hasrc) (hnd ▸ htent)
    cache_unsendable_tentative_quiet := by
      intro now hnow j hj n hget hne hw hasrc htent
      have hretrans : s'.nd.retrans_ms = s.nd.retrans_ms := congrArg nd.Nd.retrans_ms hnd
      unfold discovery.Link.ns_ready
      rw [hretrans]
      exact hq.cache_unsendable_tentative_quiet now hnow j hj n (hnd ▸ hget) hne hw
        (hnd ▸ hasrc) (hnd ▸ htent) }

/-! ## 2. Arithmetic and lookup helpers -/

/-- Exact value of `discovery::active_at`. -/
theorem places_active_at_val {t r : U64} (h : discovery.active_at t = ok r) :
    r.val = min t.val (U64.max - 1) := by
  unfold discovery.active_at at h
  have hmax : core.num.U64.MAX.val = U64.max := LinkLayerState.u64_max_val
  have hle : t.val ≤ U64.max := by scalar_tac
  by_cases heq : t = core.num.U64.MAX
  · rw [ite_eq_left heq, LinkEffect.max_sub_one] at h
    obtain rfl := Library.ok_inj h
    rw [LinkEffect.beforeNever_val, heq, hmax]
    omega
  · rw [ite_eq_right heq] at h
    obtain rfl := Library.ok_inj h
    have hlt : t.val < U64.max := by
      have : t.val ≠ U64.max := fun hv => heq (UScalar.eq_of_val_eq (hv.trans hmax.symm))
      omega
    omega

/-- Value of `active_at (saturating_add a b)`. -/
theorem places_active_at_sat_add_val {a b r : U64}
    (h : discovery.active_at (core.num.U64.saturating_add a b) = ok r) :
    r.val = min (a.val + b.val) (U64.max - 1) := by
  rw [places_active_at_val h, Library.u64_saturating_add_val]
  omega

/-- If `when_elapsed w now dur = ok false` and `now < U64.max - 1`, then
`now < min (when_ready_at w dur) (U64.max - 1)`. -/
theorem when_ready_at_gt_of_not_elapsed {w : When} {now dur r : U64}
    (hlt : now.val < U64.max - 1)
    (hnot : when_elapsed w now dur = ok false)
    (hready : when_ready_at w dur = ok r) :
    now.val < min r.val (U64.max - 1) := by
  rw [LinkLayerState.when_elapsed_spec] at hnot
  obtain ⟨r', hr', hr'v⟩ := LinkLayerState.when_ready_at_spec w dur
  obtain rfl := Library.ok_inj (hready.symm.trans hr')
  cases w with
  | Never => cases Library.ok_inj hnot
  | At t =>
    dsimp only at hr'v
    have hfalse : decide (t.val + dur.val ≤ now.val) = false := Library.ok_inj hnot
    have hgt : now.val < t.val + dur.val := by
      have := of_decide_eq_false hfalse
      omega
    omega

/-- `discovery::same_reach a b = ok true` iff `a = b`. -/
theorem places_same_reach_true_iff {a b : nd.Reach} {res : Bool}
    (h : discovery.same_reach a b = ok res) : res = true ↔ a = b := by
  unfold discovery.same_reach at h
  cases a <;> cases b <;> simp only [ok.injEq] at h <;> subst h <;> simp

/-- `nd::Nd::owned` returns the first `own_len` elements of `n.own`. -/
theorem places_nd_owned_spec {n : PNd} {sl : Slice nd.Own}
    (hlen : n.own_len.val ≤ 8)
    (h : nd.Nd.owned Effect.Places.placesMem n = ok sl) :
    sl.length = n.own_len.val ∧
      ∀ j < n.own_len.val, sl.val[j]? = n.own.val[j]? := by
  unfold nd.Nd.owned at h
  change (do
    let s ← Array.Insts.CoreConvertAsRefSlice.as_ref n.own
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice nd.Own) s
      { «end» := n.own_len }) = ok sl at h
  rw [LinkLayerState.array_as_ref_eq, Std.bind_ok] at h
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index] at h
  have hbounds : n.own_len.val ≤ n.own.to_slice.length := by
    simp [Slice.length, Array.val_to_slice, n.own.property]; exact hlen
  rw [ite_eq_left hbounds] at h
  obtain rfl := Library.ok_inj h
  refine ⟨?_, ?_⟩
  · simp [Slice.length, List.slice, Array.val_to_slice, n.own.property, hlen]
  · intro j hj
    simp only [Slice.from_val, List.slice, List.drop_zero, Nat.sub_zero, Array.val_to_slice]
    exact List.getElem?_take_of_lt hj

/-- `nd::Nd::own_place` returns an index bounded by `n.own_len`. -/
theorem places_nd_own_place_le {n : PNd} {addr : U128} {idx : Usize}
    (hlen : n.own_len.val ≤ 8)
    (h : nd.Nd.own_place Effect.Places.placesMem n addr = ok idx) :
    idx.val ≤ n.own_len.val := by
  have hloop : ∀ (sl : Slice nd.Own) (k : Nat) (at_ res : Usize),
      sl.length - at_.val = k → at_.val ≤ sl.length →
      nd.own_place_in_loop sl addr at_ = ok res → res.val ≤ sl.length := by
    intro sl k
    induction k with
    | zero =>
      intro at_ res _ _ hr
      rw [nd.own_place_in_loop.eq_1, ite_eq_right (by scalar_tac)] at hr
      obtain rfl := Library.ok_inj hr; exact by scalar_tac
    | succ k ih =>
      intro at_ res _ _ hr
      rw [nd.own_place_in_loop.eq_1, ite_eq_left (by scalar_tac)] at hr
      obtain ⟨_, _, hr⟩ := Library.bind_ok_inv hr
      split at hr
      · obtain rfl := Library.ok_inj hr; omega
      · obtain ⟨at1, hat1, hr⟩ := Library.bind_ok_inv hr
        have hat1v := Library.add_val hat1; have hone : (1#usize).val = 1 := rfl
        exact ih at1 res (by omega) (by omega) hr
  unfold nd.Nd.own_place nd.own_place_in at h
  obtain ⟨sl, hsl, hloop_ok⟩ := Library.bind_ok_inv h
  obtain ⟨hsllen, _⟩ := places_nd_owned_spec hlen hsl
  have := hloop sl sl.length 0#usize idx (by scalar_tac) (by scalar_tac) hloop_ok
  omega

/-- Appending a tentative entry at `own_len` leaves `assigned_source` unchanged. -/
theorem places_assigned_source_append_tentative {n1 n2 : PNd} {o : nd.Own}
    (hlen1 : n1.own_len.val < 8)
    (hlen2 : n2.own_len.val = n1.own_len.val + 1)
    (hpre : ∀ j < n1.own_len.val, n2.own.val[j]? = n1.own.val[j]?)
    (hlast : n2.own.val[n1.own_len.val]? = some o)
    (htent : o.state = .Tentative) :
    nd.Nd.assigned_source Effect.Places.placesMem n2 =
    nd.Nd.assigned_source Effect.Places.placesMem n1 := by
  have howned1 : ∃ sl1, nd.Nd.owned Effect.Places.placesMem n1 = ok sl1 := by
    unfold nd.Nd.owned
    change ∃ sl1, (do
      let s ← Array.Insts.CoreConvertAsRefSlice.as_ref n1.own
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice nd.Own) s
        { «end» := n1.own_len }) = ok sl1
    rw [LinkLayerState.array_as_ref_eq, Std.bind_ok]
    simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index]
    have hb : n1.own_len.val ≤ n1.own.to_slice.length := by
      simp [Slice.length, Array.val_to_slice, n1.own.property]; omega
    rw [ite_eq_left hb]; exact ⟨_, rfl⟩
  have howned2 : ∃ sl2, nd.Nd.owned Effect.Places.placesMem n2 = ok sl2 := by
    unfold nd.Nd.owned
    change ∃ sl2, (do
      let s ← Array.Insts.CoreConvertAsRefSlice.as_ref n2.own
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice nd.Own) s
        { «end» := n2.own_len }) = ok sl2
    rw [LinkLayerState.array_as_ref_eq, Std.bind_ok]
    simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index]
    have hb : n2.own_len.val ≤ n2.own.to_slice.length := by
      simp [Slice.length, Array.val_to_slice, n2.own.property]; omega
    rw [ite_eq_left hb]; exact ⟨_, rfl⟩
  obtain ⟨sl1, hsl1⟩ := howned1
  obtain ⟨sl2, hsl2⟩ := howned2
  obtain ⟨hsl1_len, hsl1_get⟩ := places_nd_owned_spec (by omega) hsl1
  obtain ⟨hsl2_len, hsl2_get⟩ := places_nd_owned_spec (by omega) hsl2
  unfold nd.Nd.assigned_source
  rw [hsl1, hsl2, Std.bind_ok, Std.bind_ok]
  have hloop : ∀ (k : Nat) (at_ : Usize),
      n1.own_len.val - at_.val = k → at_.val ≤ n1.own_len.val →
      nd.Nd.assigned_source_loop sl2 at_ = nd.Nd.assigned_source_loop sl1 at_ := by
    intro k; induction k with
    | zero =>
      intro at_ hk hle
      have hat_eq : at_.val = n1.own_len.val := by omega
      have hnot1 : ¬ at_ < Slice.len sl1 := by scalar_tac
      have hlt2 : at_ < Slice.len sl2 := by scalar_tac
      obtain ⟨o2, ho2, ho2v⟩ := LinkStationSend.ok_of_spec
        (Slice.index_usize_spec sl2 at_ (by omega))
      have ho2_eq : o2 = o := by
        have hg : sl2.val[at_.val]? = some o2 := by
          rw [List.getElem?_eq_getElem (by rw [← Slice.length]; omega)]; exact congrArg some ho2v.symm
        rw [hsl2_get at_.val (by omega), hat_eq, hlast] at hg
        exact (Option.some.inj hg).symm
      obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
      have hnot2 : ¬ at1 < Slice.len sl2 := by scalar_tac
      rw [nd.Nd.assigned_source_loop.eq_1, ite_eq_left hlt2, ho2, Std.bind_ok, ho2_eq, htent,
        Std.bind_ok, Bool.false_and, ite_eq_right (by decide), hat1, Std.bind_ok,
        nd.Nd.assigned_source_loop.eq_1, ite_eq_right hnot2,
        nd.Nd.assigned_source_loop.eq_1, ite_eq_right hnot1]
    | succ k ih =>
      intro at_ hk hle
      have hlt1 : at_ < Slice.len sl1 := by scalar_tac
      have hlt2 : at_ < Slice.len sl2 := by scalar_tac
      obtain ⟨o1, ho1, ho1v⟩ := LinkStationSend.ok_of_spec
        (Slice.index_usize_spec sl1 at_ (by omega))
      obtain ⟨o2, ho2, ho2v⟩ := LinkStationSend.ok_of_spec
        (Slice.index_usize_spec sl2 at_ (by omega))
      have hoeq : o2 = o1 := by
        have hg1 : sl1.val[at_.val]? = some o1 := by
          rw [List.getElem?_eq_getElem (by rw [← Slice.length]; omega)]; exact congrArg some ho1v.symm
        have hg2 : sl2.val[at_.val]? = some o2 := by
          rw [List.getElem?_eq_getElem (by rw [← Slice.length]; omega)]; exact congrArg some ho2v.symm
        rw [hsl1_get at_.val (by omega)] at hg1
        rw [hsl2_get at_.val (by omega), hpre at_.val (by omega), hg1] at hg2
        exact (Option.some.inj hg2).symm
      obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
      rw [nd.Nd.assigned_source_loop.eq_1, ite_eq_left hlt2, ho2, Std.bind_ok, hoeq,
        nd.Nd.assigned_source_loop.eq_1, ite_eq_left hlt1, ho1, Std.bind_ok]
      cases o1.state with
      | Assigned =>
        cases o1.anycast with
        | false => simp only [Std.bind_ok, Bool.false_eq_true, not_false_eq_true, decide_true, Bool.and_true, ↓reduceIte]
        | true =>
          simp only [Std.bind_ok, not_true_eq_false, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hat1]
          exact ih at1 (by scalar_tac) (by scalar_tac)
      | Tentative | Duplicate =>
        simp only [Std.bind_ok, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hat1]
        exact ih at1 (by scalar_tac) (by scalar_tac)
  exact hloop n1.own_len.val 0#usize (by scalar_tac) (by scalar_tac)

/-- Appending a `Tentative` entry makes `nd::Nd::has_tentative` return `ok true`. -/
theorem places_has_tentative_of_mem {n : PNd} {idx : Nat} {o : nd.Own}
    (hlen : n.own_len.val ≤ 8) (hidx : idx < n.own_len.val)
    (hget : n.own.val[idx]? = some o) (htent : o.state = .Tentative) :
    nd.Nd.has_tentative Effect.Places.placesMem n = ok true := by
  have howned : ∃ sl, nd.Nd.owned Effect.Places.placesMem n = ok sl := by
    unfold nd.Nd.owned
    change ∃ sl, (do
      let s ← Array.Insts.CoreConvertAsRefSlice.as_ref n.own
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice nd.Own) s
        { «end» := n.own_len }) = ok sl
    rw [LinkLayerState.array_as_ref_eq, Std.bind_ok]
    simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index]
    have hb : n.own_len.val ≤ n.own.to_slice.length := by
      simp [Slice.length, Array.val_to_slice, n.own.property]; omega
    rw [ite_eq_left hb]; exact ⟨_, rfl⟩
  obtain ⟨sl, hsl⟩ := howned
  obtain ⟨hsl_len, hsl_get⟩ := places_nd_owned_spec hlen hsl
  unfold nd.Nd.has_tentative
  rw [hsl, Std.bind_ok]
  have hloop : ∀ (k : Nat) (at_ : Usize),
      idx - at_.val = k → at_.val ≤ idx →
      nd.Nd.has_tentative_loop sl at_ = ok true := by
    intro k; induction k with
    | zero =>
      intro at_ _ _
      have hat_eq : at_.val = idx := by omega
      have hlt : at_ < Slice.len sl := by scalar_tac
      obtain ⟨o', ho', ho'v⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec sl at_ (by omega))
      have hoeq : o' = o := by
        have hg : sl.val[at_.val]? = some o' := by
          rw [List.getElem?_eq_getElem (by rw [← Slice.length]; omega)]; exact congrArg some ho'v.symm
        rw [hsl_get at_.val (by omega), hat_eq, hget] at hg
        exact (Option.some.inj hg).symm
      rw [nd.Nd.has_tentative_loop.eq_1, ite_eq_left hlt, ho', Std.bind_ok, hoeq, htent,
        Std.bind_ok, ite_eq_left rfl]
    | succ k ih =>
      intro at_ _ _
      have hlt : at_ < Slice.len sl := by scalar_tac
      obtain ⟨o', ho', _⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec sl at_ (by omega))
      obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
      rw [nd.Nd.has_tentative_loop.eq_1, ite_eq_left hlt, ho', Std.bind_ok]
      cases o'.state with
      | Tentative => simp only [Std.bind_ok, ↓reduceIte]
      | Assigned | Duplicate =>
        simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte, hat1]
        exact ih at1 (by scalar_tac) (by scalar_tac)
  exact hloop idx 0#usize (by scalar_tac) (by scalar_tac)

private theorem places_nd_place_loop_spec (addr : U128) (cache : Slice nd.Neighbour6) :
    ∀ (k : Nat) (j idx : Usize),
      cache.length - j.val = k → j.val ≤ cache.length →
      nd.Nd.place_loop addr cache j = ok idx →
      idx.val ≤ cache.length ∧
      (idx.val < cache.length → (cache.val[idx.val]?).map (·.address) = some addr) ∧
      ∀ m, j.val ≤ m → m < idx.val → ∀ en, cache.val[m]? = some en → en.address ≠ addr := by
  intro k
  induction k with
  | zero =>
    intro j idx hk hle hrun
    have hnot : ¬ j < Slice.len cache := by scalar_tac
    rw [nd.Nd.place_loop.eq_1, ite_eq_right hnot] at hrun
    obtain rfl := Library.ok_inj hrun
    refine ⟨by scalar_tac, fun hlt => absurd hlt (by scalar_tac), fun m hm1 hm2 => by scalar_tac⟩
  | succ k ih =>
    intro j idx hk hle hrun
    have hlt : j < Slice.len cache := by scalar_tac
    rw [nd.Nd.place_loop.eq_1, ite_eq_left hlt] at hrun
    obtain ⟨en, hen, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨en', hen', hen'v⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec cache j (by omega))
    obtain rfl := Library.ok_inj (hen.symm.trans hen')
    have hjget : cache.val[j.val]? = some en := by
      have hlj : j.val < cache.val.length := by rw [← Slice.length]; omega
      rw [List.getElem?_eq_getElem hlj]; exact congrArg some hen'v.symm
    by_cases heq : en.address = addr
    · rw [ite_eq_left heq] at hrun
      obtain rfl := Library.ok_inj hrun
      exact ⟨by omega, fun _ => by rw [hjget]; simp [heq], fun m hm1 hm2 => by omega⟩
    · rw [ite_eq_right heq] at hrun
      obtain ⟨j1, hj1, hrun⟩ := Library.bind_ok_inv hrun
      have hj1v := Library.add_val hj1; have hone : (1#usize).val = 1 := rfl
      obtain ⟨hle', hfound, hskip⟩ := ih j1 idx (by omega) (by omega) hrun
      refine ⟨hle', hfound, fun m hm1 hm2 e hget => ?_⟩
      by_cases hmj : m = j.val
      · subst hmj; rw [hjget] at hget; obtain rfl := Option.some.inj hget; exact heq
      · exact hskip m (by omega) hm2 e hget

/-- Specification of `nd::Nd::place` on `RouterLink`. -/
theorem places_nd_place_spec {n : PNd} {addr : U128} {idx : Usize}
    (h : nd.Nd.place Effect.Places.placesMem n addr = ok idx) :
    idx.val ≤ 8 ∧
    (idx.val < 8 → addr ≠ 0#u128 ∧ (n.cache.val[idx.val]?).map (·.address) = some addr) ∧
    (addr ≠ 0#u128 → ∀ m < idx.val, ∀ en, n.cache.val[m]? = some en → en.address ≠ addr) := by
  unfold nd.Nd.place at h
  change (do
    let cache ← Array.Insts.CoreConvertAsRefSlice.as_ref n.cache
    if addr = 0#u128 then ok (Slice.len cache) else nd.Nd.place_loop addr cache 0#usize) = ok idx at h
  rw [LinkLayerState.array_as_ref_eq, Std.bind_ok] at h
  have hclen : n.cache.to_slice.length = 8 := by
    simp [Slice.length, Array.val_to_slice, n.cache.property]
  by_cases h0 : addr = 0#u128
  · rw [ite_eq_left h0] at h
    obtain rfl := Library.ok_inj h
    have hval : (Slice.len n.cache.to_slice).val = 8 := by rw [Slice.len_val]; exact hclen
    exact ⟨by omega, fun hlt => by omega, fun hne => absurd h0 hne⟩
  · rw [ite_eq_right h0] at h
    obtain ⟨hle, hfound, hskip⟩ :=
      places_nd_place_loop_spec addr n.cache.to_slice 8 0#usize idx (by rw [hclen]; rfl) (by scalar_tac) h
    rw [hclen] at hle hfound
    refine ⟨hle, fun hlt => ⟨h0, ?_⟩, fun _ m hm en hget => ?_⟩
    · simpa [Array.val_to_slice] using hfound hlt
    · exact hskip m (Nat.zero_le _) hm en (by simpa [Array.val_to_slice] using hget)

/-- Under `cache_nodup`, `nd::Nd::place` finds the exact slot holding a nonzero address. -/
theorem places_nd_place_eq_of_nodup {s : PLink} {j : Usize} {row : nd.Neighbour6} {idx : Usize}
    (hextra : ExtraSettleInv s) (hj : j.val < 8)
    (hget : s.nd.cache.val[j.val]? = some row) (hne : row.address ≠ 0#u128)
    (hplace : nd.Nd.place Effect.Places.placesMem s.nd row.address = ok idx) :
    idx = j := by
  obtain ⟨hle, hfound, hskip⟩ := places_nd_place_spec hplace
  apply UScalar.eq_of_val_eq
  by_cases hlt : idx.val < 8
  · obtain ⟨_, hmap⟩ := hfound hlt
    cases hgi : s.nd.cache.val[idx.val]? with
    | none => rw [hgi] at hmap; cases hmap
    | some ni =>
      rw [hgi] at hmap
      have heq : ni.address = row.address := Option.some.inj hmap
      by_contra hne_ij
      exact hextra.cache_nodup idx.val j.val hlt hj hne_ij ni row hgi hget (heq ▸ hne) heq
  · have h8 : idx.val = 8 := by omega
    exact absurd rfl (hskip hne j.val (by omega) row hget)

/-- Under `ExtraSettleInv`, `ready_rs` is always `false` on `RouterLink`. -/
theorem places_ready_rs_false {s : PLink} {now : U64} (hextra : ExtraSettleInv s) :
    discovery.Link.ready_rs Effect.Places.placesMem s now = ok false := by
  unfold discovery.Link.ready_rs
  rw [hextra.solicit_at_max]
  simp

/-! ## 3. `Link::new` establishes `ExtraSettleInv` -/

/-- A `RouterLink` link constructed by `Link::new` satisfies `ExtraSettleInv`. -/
theorem places_link_new_extra_inv (arenas : Effect.Interface.PlacesArenas) (medium : Medium)
    (address : Std.Array U8 6#usize) (sources : Sources) (mtu : U32) {link : PLink}
    (h : Link.new Effect.Places.placesMem Effect.Places.routerConfig arenas medium address sources mtu =
      ok (some link)) :
    ExtraSettleInv link := by
  have hrun := LinkEffect.link_new_to_run Effect.Places.placesMem Effect.Places.routerConfig
    arenas medium address sources mtu (some link) h
  cases hrun with
  | created _ _ _ _ _ _ hnd hnbMut hnbFill _ _ hfields =>
    obtain ⟨w, hw⟩ := LinkEffect.nd_new_to_run Effect.Places.placesMem sources.nd sources.dad
      arenas.own arenas.neighbours6 arenas.routers6 arenas.destinations6 mtu _ hnd
    have hisr : w.isRouter = true := Library.ok_inj (hw.isRouterEq.symm.trans Effect.Interface.places_is_router)
    change Array.Insts.CoreConvertAsMutSlice.as_mut arenas.neighbours = ok _ at hnbMut
    rw [LinkLayerState.array_as_mut_eq] at hnbMut
    obtain ⟨hnbS, hnbB⟩ := Library.ok_pair_inj hnbMut
    obtain ⟨nb1, hnb1, _, hnb1v⟩ := LinkStationSend.ok_of_spec
      (core.slice.Slice.fill.spec Neighbour.Insts.CoreCloneClone arenas.neighbours.to_slice
        NO_NEIGHBOUR (LinkLayerState.nb_clone_eq _))
    rw [← hnbS, hnb1] at hnbFill
    obtain rfl := Library.ok_inj hnbFill
    simp only [Slice.length, Array.val_to_slice, arenas.neighbours.property] at hnb1v
    have hnbVal : link.neighbours.val = List.replicate 8 NO_NEIGHBOUR := by
      rw [hfields.neighboursEq, ← hnbB, LinkLayerState.arrayMutBack_val _ _ (by rw [hnb1v]; simp)]
      simpa using hnb1v
    have hcMut := hw.cacheMut
    change Array.Insts.CoreConvertAsMutSlice.as_mut arenas.neighbours6 = ok _ at hcMut
    rw [LinkLayerState.array_as_mut_eq] at hcMut
    obtain ⟨hcS, hcB⟩ := Library.ok_pair_inj hcMut
    obtain ⟨c1, hc1, _, hc1v⟩ := LinkStationSend.ok_of_spec
      (core.slice.Slice.fill.spec nd.Neighbour6.Insts.CoreCloneClone arenas.neighbours6.to_slice
        nd.NO_NEIGHBOUR6 (LinkLayerState.nb6_clone_eq _))
    have hcFill := hw.cacheFill
    rw [← hcS, hc1] at hcFill
    obtain rfl := Library.ok_inj hcFill
    simp only [Slice.length, Array.val_to_slice, arenas.neighbours6.property] at hc1v
    have hcVal : link.nd.cache.val = List.replicate 8 nd.NO_NEIGHBOUR6 := by
      rw [hfields.ndEq, hw.cacheEq, ← hcB, LinkLayerState.arrayMutBack_val _ _ (by rw [hc1v]; simp)]
      simpa using hc1v
    have hcache0 : ∀ j < 8, ∀ n, link.nd.cache.val[j]? = some n → n.address = 0#u128 := by
      intro j hj n hget
      rw [hcVal, List.getElem?_replicate] at hget
      simp only [hj, ↓reduceIte, Option.some.injEq] at hget
      subst hget; simp [LinkEffect.no_neighbour6_eq]
    refine {
      enabled_yes := by rw [hfields.ndEq, hw.enabledEq, hisr]; rfl
      solicit_at_max := by rw [hfields.ndEq, hw.solicitAtEq]
      dad_transmits_eq := by rw [hfields.ndEq, hw.dadTransmitsEq]
      arp_sent_le := by
        intro j hj n hget
        rw [hnbVal, List.getElem?_replicate] at hget
        simp only [hj, ↓reduceIte, Option.some.injEq] at hget
        subst hget; simp [LinkEffect.no_neighbour_eq]
      hint_at_lt := by rw [hfields.neighbourHintEq, LinkEffect.empty_hint_eq]; decide
      cache_nodup := fun i _ hi _ _ ni _ hgi _ hne => absurd (hcache0 i hi ni hgi) hne
      own_dad_inv := fun j hj => by rw [hfields.ndEq, hw.ownLenEq] at hj; exact absurd hj (by scalar_tac)
      cache_deadline_inv := fun j hj n hget hne => absurd (hcache0 j hj n hget) hne
      ip_cache_empty := fun _ => hcache0
      own_dad_zero_deadline := fun j hj => by rw [hfields.ndEq, hw.ownLenEq] at hj; exact absurd hj (by scalar_tac)
      due_le_dad := fun j hj => by rw [hfields.ndEq, hw.ownLenEq] at hj; exact absurd hj (by scalar_tac)
      due_le_cache := fun j hj n hget hne => absurd (hcache0 j hj n hget) hne
      due_le_ns := fun _ j hj n hget hne => absurd (hcache0 j hj n hget) hne
      due_le_ns_tentative := fun _ _ j hj n hget hne => absurd (hcache0 j hj n hget) hne
      arp_sent_want := by
        intro j hj n hget hpend
        rw [hnbVal, List.getElem?_replicate] at hget
        simp only [hj, ↓reduceIte, Option.some.injEq] at hget
        subst hget; simp [LinkEffect.no_neighbour_eq, LinkEffect.isPending] at hpend
      arp_due_le_pending := by
        intro _ j hj n hget hpend
        rw [hnbVal, List.getElem?_replicate] at hget
        simp only [hj, ↓reduceIte, Option.some.injEq] at hget
        subst hget; simp [LinkEffect.no_neighbour_eq, LinkEffect.isPending] at hpend
      now_lt_max := by
        rw [hfields.nowEq]
        have h0 : (0#u64 : U64).val = 0 := rfl
        have hu : 0 < U64.max := by scalar_tac
        omega
      reachable_pos := by
        obtain ⟨rm, random', hfirst, hrange, _⟩ := LinkEffect.Nd.first_sample_spec sources.nd
        have hfirst' : (do let r ← sources.nd.into_stream; nd.sample_from r nd.REACHABLE_TIME_MS) =
            ok (w.reachableMs, w.nextStream) := by
          rw [hw.intoStream, Std.bind_ok, hw.sampleCall]
        obtain ⟨rfl, _⟩ := Library.ok_pair_inj (hfirst.symm.trans hfirst')
        rw [hfields.ndEq, hw.reachableEq]
        unfold _root_.Link.Nd.Host.ReachableTimeOk at hrange
        omega
    }

end RouterProofs.Top
