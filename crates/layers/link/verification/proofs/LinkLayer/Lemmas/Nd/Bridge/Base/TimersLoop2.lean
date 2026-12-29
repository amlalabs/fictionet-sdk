import LinkLayer.Inv.State.Memory
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.Query
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Lemmas.StationSend
import LinkLayer.Effect.Elapsed
import Library

/-! # `timers_loop2`: the Default Router List pass of `timers`

`timers_loop2_noop`: the pass changes nothing while every router is live;
`timers_loop2_pure`: expiration can update destinations and queue notices while preserving the solicitation schedule. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerNdCore

set_option autoImplicit false

namespace LinkLayerNdBridge

variable {lm : _root_.Link.Calls.LinkMemory}

/-- The complete Link state returned by the generated router expiration loop. -/
abbrev timerLinkFields (s : lm.State) : LinkStateFields (lm := lm) :=
  (s.medium, s.receive_limit, s.device_mtu, s.address, s.addresses, s.addresses_len,
    s.ipv4_broadcasts, s.broadcasts_capacity, s.broadcasts_len, s.neighbours, s.neighbours_used,
    s.neighbour_hint, s.keep_ms, s.unreachable_ms, s.nd, s.owed, s.owed_start, s.owed_len,
    s.owed_up, s.owed_up_start, s.owed_up_len, s.upward_notices, s.now, s.due, s.arp_due,
    s.deferred, s.last_deferral, s.prior_deferral)

/-- Pure noop spec for `discovery.Link.timers_loop2` when all routers are strictly live. -/
theorem timers_loop2_noop :
    ∀ (m : Nat) (s : lm.State) (now : U64) (r : Usize),
      r.val ≤ 2 → 2 - r.val = m →
      (∀ j, r.val ≤ j → j < 2 → ∀ rt, s.nd.routers.val[j]? = some rt →
        rt.address ≠ 0#u128 → now.val < rt.since.val + rt.lifetime_ms.val) →
      discovery.Link.timers_loop2 lm.mem s now r = ok (timerLinkFields s) := by
  intro m; induction m with
  | zero =>
    intro s now r hle hm _
    have hnot : ¬ (r < 2#usize) := by scalar_tac
    rw [discovery.Link.timers_loop2.eq_1, routers_len_eq, Std.bind_ok, ite_eq_right hnot]
  | succ m ih =>
    intro s now r hle hm hlive
    have hr2 : r.val < 2 := by omega
    have hlt : r < 2#usize := hr2
    obtain ⟨rt, hrt, hrtv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.nd.routers.to_slice r (by simp [Slice.length, Array.val_to_slice]; omega))
    have hrt_get : s.nd.routers.val[r.val]? = some rt := by
      rw [List.getElem?_eq_getElem (by rw [routers_len_2]; exact hr2)]; simp only [Array.val_to_slice] at hrtv; rw [hrtv]
    have hcond_f : ((rt.address != 0#u128) && decide (rt.since.val + rt.lifetime_ms.val ≤ now.val)) = false := by
      by_cases hnz : rt.address ≠ 0#u128
      · have := hlive r.val (le_refl _) hr2 rt hrt_get hnz
        simp [show ¬ (rt.since.val + rt.lifetime_ms.val ≤ now.val) by omega]
      · simp [hnz]
    obtain ⟨r1, hr1, hr1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := r) (y := 1#usize) (usize_add1_bound (by omega)))
    have hr1_val : r1.val = r.val + 1 := by simpa using hr1v
    rw [discovery.Link.timers_loop2.eq_1]
    simp only [routers_len_eq, Std.bind_ok,
      ite_eq_left hlt, link_places, hrt, elapsed_spec, hcond_f, Bool.false_eq_true, ↓reduceIte, hr1]
    exact ih s now r1 (by omega) (by omega) (fun j hj1 hj2 => hlive j (by omega) hj2)

/-- What `timers_loop2_pure` gives about the result. -/
structure TimersLoop2PurePost (s : lm.State) (now : U64) (r : Usize) (out : lm.State) : Prop where
  run : discovery.Link.timers_loop2 lm.mem s now r = ok (timerLinkFields out)
  start_eq : out.owed_up_start = s.owed_up_start
  len_le : out.owed_up_len.val ≤ out.owed_up.val.length
  len_ge : s.owed_up_len.val ≤ out.owed_up_len.val
  now_eq : out.now = s.now
  notices_eq : out.upward_notices = s.upward_notices
  own_eq : out.nd.own = s.nd.own
  own_len_eq : out.nd.own_len = s.nd.own_len
  cache_eq : out.nd.cache = s.nd.cache
  retrans_ms_eq : out.nd.retrans_ms = s.nd.retrans_ms
  reachable_ms_eq : out.nd.reachable_ms = s.nd.reachable_ms
  solicitations_eq : out.nd.solicitations = s.nd.solicitations
  solicit_at_eq : out.nd.solicit_at = s.nd.solicit_at
  enabled_at_eq : out.nd.enabled_at = s.nd.enabled_at
  router_next_eq : out.nd.router_next = s.nd.router_next

/-- Pure totality and field-preservation spec for `discovery.Link.timers_loop2`. -/
theorem timers_loop2_pure :
    ∀ (m : Nat) (s : lm.State) (now : U64) (r : Usize),
      r.val ≤ 2 → 2 - r.val = m →
      s.owed_up_start.val < s.owed_up.val.length → s.owed_up_len.val ≤ s.owed_up.val.length → s.upward_notices.val ≤ s.owed_up.val.length →
      s.nd.router_next.val < 2 →
      ∃ out : lm.State, TimersLoop2PurePost s now r out := by
  intro m; induction m with
  | zero =>
    intro s now r hle hm head len limit next
    have hnot : ¬ (r < 2#usize) := by scalar_tac
    exact ⟨s,
      { run := by rw [discovery.Link.timers_loop2.eq_1, routers_len_eq, Std.bind_ok, ite_eq_right hnot]
        start_eq := rfl, len_le := len, len_ge := le_refl _, now_eq := rfl, notices_eq := rfl
        own_eq := rfl, own_len_eq := rfl, cache_eq := rfl, retrans_ms_eq := rfl, reachable_ms_eq := rfl
        solicitations_eq := rfl, solicit_at_eq := rfl, enabled_at_eq := rfl, router_next_eq := rfl }⟩
  | succ m ih =>
    intro s now r hle hm head len limit next
    have hr2 : r.val < 2 := by omega
    have hlt : r < 2#usize := hr2
    obtain ⟨rt, hrt, -⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.nd.routers.to_slice r (by simp [Slice.length, Array.val_to_slice]; omega))
    obtain ⟨r1, hr1, hr1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := r) (y := 1#usize) (usize_add1_bound (by omega)))
    have hr1_val : r1.val = r.val + 1 := by simpa using hr1v
    by_cases hcond : ((rt.address != 0#u128) && decide (rt.since.val + rt.lifetime_ms.val ≤ now.val)) = true
    · obtain ⟨sl2, hsl2, -⟩ := LinkStationSend.ok_of_spec
        (Slice.update_spec s.nd.routers.to_slice r nd.NO_ROUTER6 (by simp [Slice.length, Array.val_to_slice]; omega))
      obtain ⟨nd_dr, drop⟩ := drop_router_spec { s.nd with routers := arrayMutBack s.nd.routers sl2 } rt.address
      have nextDr : nd_dr.router_next = s.nd.router_next := by rw [drop.frame]
      obtain ⟨changed, update⟩ := routers_changed_spec { s with nd := nd_dr } 1#u64 head len limit
        (by rw [nextDr]; exact next)
      have nextChanged : changed.nd.router_next = s.nd.router_next := by rw [update.frame]; exact nextDr
      have startEq : changed.owed_up_start = s.owed_up_start := by rw [update.frame]
      have noticeEq : changed.upward_notices = s.upward_notices := by rw [update.frame]
      have ups : changed.owed_up.val.length = s.owed_up.val.length := (tablePlaces_eq.mp update.places).2.2
      obtain ⟨out, hf⟩ := ih changed now r1 (by omega) (by omega)
        (by rw [startEq, ups]; exact head) update.len_le (by rw [noticeEq, ups]; exact limit)
        (by rw [nextChanged]; exact next)
      refine ⟨out,
        { run := ?_
          start_eq := hf.start_eq.trans startEq
          len_le := hf.len_le
          len_ge := update.len_ge.trans hf.len_ge
          now_eq := hf.now_eq.trans (by rw [update.frame])
          notices_eq := hf.notices_eq.trans noticeEq
          own_eq := hf.own_eq.trans (by rw [update.frame]; change nd_dr.own = s.nd.own; rw [drop.frame])
          own_len_eq := hf.own_len_eq.trans (by rw [update.frame]; change nd_dr.own_len = s.nd.own_len; rw [drop.frame])
          cache_eq := hf.cache_eq.trans (by rw [update.frame]; change nd_dr.cache = s.nd.cache; rw [drop.frame])
          retrans_ms_eq := hf.retrans_ms_eq.trans (by rw [update.frame]; change nd_dr.retrans_ms = s.nd.retrans_ms; rw [drop.frame])
          reachable_ms_eq := hf.reachable_ms_eq.trans (by rw [update.frame]; change nd_dr.reachable_ms = s.nd.reachable_ms; rw [drop.frame])
          solicitations_eq := hf.solicitations_eq.trans (by rw [update.frame]; change nd_dr.solicitations = s.nd.solicitations; rw [drop.frame])
          solicit_at_eq := hf.solicit_at_eq.trans (by rw [update.frame]; change nd_dr.solicit_at = s.nd.solicit_at; rw [drop.frame])
          enabled_at_eq := hf.enabled_at_eq.trans (by rw [update.frame]; change nd_dr.enabled_at = s.nd.enabled_at; rw [drop.frame])
          router_next_eq := hf.router_next_eq.trans nextChanged }⟩
      rw [discovery.Link.timers_loop2.eq_1]
      simp only [routers_len_eq, Std.bind_ok, ite_eq_left hlt, link_places, hrt, elapsed_spec,
        hcond, ↓reduceIte, hsl2, drop.run, update.run, uncurry_apply_pair, hr1]
      exact hf.run
    · obtain ⟨out, hf⟩ := ih s now r1 (by omega) (by omega) head len limit next
      refine ⟨out, { hf with run := ?_ }⟩
      rw [discovery.Link.timers_loop2.eq_1]
      simp only [routers_len_eq, Std.bind_ok,
        ite_eq_left hlt, link_places, hrt, elapsed_spec, hcond, Bool.false_eq_true, ↓reduceIte, hr1]
      exact hf.run

end LinkLayerNdBridge
