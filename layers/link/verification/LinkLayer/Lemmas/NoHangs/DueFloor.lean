import LinkLayer.Lemmas.WakeProgress.WakeAfter
import LinkLayer.Lemmas.NoHangs.FailedFloor

/-! # The next ND deadline is not before the clock

`lt_pureNextDue_of_quiet_and_zero_ready` puts the next Neighbor Discovery
deadline after the clock while the clock is before `u64::MAX / 2`. At any
clock it is at least `min now (u64::MAX - 1)` (`floor_le_pureNextDue`): every
deadline saturates at `u64::MAX - 1`, and a failed row's hold set at the
clock's end is the clock. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerNdCore LinkLayerProgress LinkLayerWakeProgress
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkNoHangs

/-- **The next ND deadline is at the clock or later** (to `u64::MAX - 1`),
when the timers have nothing due at the clock and no ND frame is ready. -/
theorem floor_le_pureNextDue {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (hsol : SolicitAtInv s)
    (hnd0 : discovery.Link.nd_ready_len Mem s s.now = ok 0#usize)
    (hown : ∀ i < s.nd.own_len.val, ∀ o, s.nd.own.val[i]? = some o → o.state = .Tentative →
      o.dad.sent.val = 0 ∨ s.now.val < o.last.val + s.nd.retrans_ms.val)
    (hcache : ∀ n ∈ s.nd.cache.val, n.address ≠ 0#u128 → n.failed = false →
      (n.entry.reach = .Reachable → s.now.val < n.since.val + s.nd.reachable_ms.val) ∧
      (n.entry.reach = .Delay → s.now.val < n.since.val + 5000) ∧
      ((n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe) → n.want_ns = .Nothing →
        s.now.val < n.since.val + s.nd.retrans_ms.val) ∧
      (n.want_ns ≠ .Nothing →
        (∃ asrc, nd.Nd.assigned_source Mem s.nd = ok asrc ∧ asrc ≠ 0#u128) ∨
        s.now.val < whenReady n.ns_spaced_from s.nd.retrans_ms.val))
    (hfail : FailedFloor (min s.now.val (U64.max - 1)) s)
    (hrtr : ∀ r ∈ s.nd.routers.val, r.address ≠ 0#u128 →
      s.now.val < r.since.val + r.lifetime_ms.val)
    (hrs : s.nd.solicit_at ≠ core.num.U64.MAX → s.nd.solicitations = 0#u8 →
      s.nd.solicit_at.val ≤ s.now.val → s.now.val < s.nd.enabled_at.val + 1001) :
    min s.now.val (U64.max - 1) ≤ pureNextDue s := by
  have hmax_nat := u64_max_nat
  obtain ⟨len, dad, ns, src, rs, nd_ready_len_post⟩ :=
    LinkLayerNdWire.nd_ready_len_spec s s.now inv.own_len_le
  have hdad := nd_ready_len_post.dad_run
  have hns := nd_ready_len_post.ns_run
  have hsrc := nd_ready_len_post.assigned
  have hrs_ok := nd_ready_len_post.rs_run
  have hlen_ok := nd_ready_len_post.len_run
  have hiff0 := nd_ready_len_post.len_zero_iff
  rw [hnd0, ok.injEq] at hlen_ok; subst hlen_ok
  obtain ⟨hdad_eq, hns_eq, hrs_eq⟩ := hiff0.mp rfl
  obtain ⟨dad', ready_dad_post⟩ := LinkLayerNdWire.ready_dad_spec s s.now inv.own_len_le
  have hdad' := ready_dad_post.run
  have hdad_prev := ready_dad_post.before
  rw [hdad, ok.injEq] at hdad'; subst hdad'
  obtain ⟨ns', src', ready_ns_post⟩ := LinkLayerNdWire.ready_ns_spec s s.now inv.own_len_le
  have hsrc' := ready_ns_post.assigned
  have hns' := ready_ns_post.run
  have hns_none := ready_ns_post.none
  rw [hns, ok.injEq] at hns'; subst hns'
  rw [hsrc, ok.injEq] at hsrc'; subst hsrc'
  obtain ⟨rs', hrs', hrs_iff⟩ := LinkLayerNdWire.ready_rs_spec s s.now
  rw [hrs_ok, ok.injEq] at hrs'; subst hrs'
  obtain ⟨d, hd, -, hwit⟩ := next_due_spec s inv.own_len_le
  have hd_eq : d.val = pureNextDue s := next_due_eq_pureNextDue s inv.own_len_le hd
  rw [← hd_eq]
  rcases hwit with rfl | ⟨i, hi, o, ho, hst, rfl⟩ | ⟨n, hn, hnz, rfl | ⟨hwn, hdv⟩⟩ | ⟨r, hr, hnz, rfl⟩
  · -- Witness 1: `d = s.nd.solicit_at`
    by_cases hmax : s.nd.solicit_at = core.num.U64.MAX
    · have : s.nd.solicit_at.val = U64.max := by rw [hmax]; exact u64_max_val
      omega
    · by_contra hle
      have hle' : s.nd.solicit_at.val ≤ s.now.val := by omega
      have hlt' : s.nd.solicit_at.val < U64.max - 1 := by omega
      have hpred : LinkLayerNdWire.rsReadyPred s s.now := by
        rcases hsol hmax with ⟨hs0, hsa⟩ | ⟨hpos, hlt3, l, hl, hsa⟩
        · have hs0_val : s.nd.solicitations.val = 0 := by rw [hs0]; rfl
          have hlt1001 := hrs hmax hs0 hle'
          unfold activeAt at hsa
          exact ⟨hmax, by omega, Or.inl ⟨hs0, by omega, by omega⟩⟩
        · have hsne : s.nd.solicitations ≠ 0#u8 := fun h0 => by
            have : s.nd.solicitations.val = 0 := by rw [h0]; rfl
            omega
          unfold activeAt at hsa
          exact ⟨hmax, hlt3, Or.inr ⟨hsne, by rw [hl]; omega⟩⟩
      have htrue := hrs_iff.mpr hpred
      rw [hrs_eq] at htrue; cases htrue
  · -- Witness 2: tentative own address `o.deadline`
    have hdad_not := hdad_prev i (by rw [hdad_eq]; exact hi) o ho
    have htr1 : s.nd.dad_transmits.val = 1 := by rw [inv.dad_one]; rfl
    have i_dad := inv.own_dad_inv i hi o ho hst
    have hsent_le := i_dad.sent_le
    have hsent0 := i_dad.unsent
    have hsent1 := i_dad.sent_once
    by_cases h0 : o.dad.sent.val = 0
    · have hnp : ¬ LinkLayerNdWire.dadRefusedPassed s.nd.retrans_ms s.now o :=
        fun hp => hdad_not ⟨hst, by omega, Or.inl h0, hp⟩
      unfold LinkLayerNdWire.dadRefusedPassed at hnp
      push Not at hnp
      obtain ⟨t, ht, hlt⟩ := hnp
      obtain ⟨-, hdl⟩ := hsent0 h0
      rw [hdl]; simp only [activeAt, ownRetryAt, ht]; omega
    · have hs1 : o.dad.sent.val = 1 := by omega
      obtain ⟨-, -, hdl⟩ := hsent1 hs1
      rcases hown i hi o ho hst with h0' | hlt
      · exact absurd h0' h0
      · rw [hdl]; unfold activeAt; omega
  · -- Witness 3a: cache entry `n.deadline`
    cases failed : n.failed with
    | true => exact hfail n hn hnz failed
    | false =>
      have hdl := (inv.cache_fields n hn hnz).deadline_eq failed
      obtain ⟨c1, c2, c3, -⟩ := hcache n hn hnz failed
      rw [hdl]
      cases hrc : n.entry.reach with
      | Stale => simp only [cacheDeadline, hrc]; omega
      | Reachable =>
        simp only [cacheDeadline, hrc]; unfold activeAt
        have := c1 hrc; omega
      | Delay =>
        simp only [cacheDeadline, hrc]; unfold activeAt
        have := c2 hrc; omega
      | Incomplete =>
        cases hwn : n.want_ns with
        | Nothing =>
          simp only [cacheDeadline, hrc, hwn]; unfold activeAt
          have := c3 (Or.inl hrc) hwn; omega
        | Multicast | Unicast => simp only [cacheDeadline, hrc, hwn]; omega
      | Probe =>
        cases hwn : n.want_ns with
        | Nothing =>
          simp only [cacheDeadline, hrc, hwn]; unfold activeAt
          have := c3 (Or.inr hrc) hwn; omega
        | Multicast | Unicast => simp only [cacheDeadline, hrc, hwn]; omega
  · -- Witness 3b: NS pacing deadline for `n` with `n.want_ns ≠ .Nothing`
    rw [hdv]; unfold activeAt
    obtain ⟨-, -, -, c4⟩ := hcache n hn hnz (live_of_want inv hn hnz hwn)
    rcases c4 hwn with ⟨asrc, hasrc, hasrc_ne⟩ | hlt_ns
    · rw [hsrc, ok.injEq] at hasrc; subst hasrc
      rcases hns_none hns_eq with h0 | hnone_ns
      · exact absurd h0 hasrc_ne
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
        have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
        have hnotp := hnone_ns j hj8 _ (List.getElem?_eq_getElem hj)
        unfold LinkLayerNdWire.nsReadyPred at hnotp
        cases hwm : (s.nd.cache.val[j]'hj).ns_spaced_from with
        | Never => exfalso; exact hnotp ⟨hnz, hwn, by rw [hwm]; trivial⟩
        | At t =>
          simp only [whenReady]
          by_contra hle_t
          exact hnotp ⟨hnz, hwn, by rw [hwm]; omega⟩
    · omega
  · -- Witness 4: router `r.until`
    have hrf := (inv.routers_fields r hr hnz).2
    have hlt_r := hrtr r hr hnz
    rw [hrf]; unfold activeAt; omega

#print axioms floor_le_pureNextDue

end LinkNoHangs
