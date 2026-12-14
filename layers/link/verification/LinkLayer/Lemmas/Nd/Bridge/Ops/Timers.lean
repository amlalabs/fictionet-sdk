import LinkLayer.Effect.RequestHeader
import LinkLayer.Effect.Prepare
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.Nd.Bridge.Base.CleanAt
import LinkLayer.Lemmas.Nd.Bridge.Base.LiveRow
import LinkLayer.Lemmas.Nd.Bridge.Base.Quiescent
import LinkLayer.Lemmas.Nd.Bridge.Ops.Apply6
import LinkLayer.Lemmas.Nd.Bridge.Ops.PruneOwed
import LinkLayer.Lemmas.Nd.Bridge.Ops.Request
import LinkLayer.Lemmas.Nd.Core.DadTimer
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.Router
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Lemmas.StationSend
import LinkLayer.Effect.Discovery.ResolutionSerial
import LinkLayer.Effect.Nd.NoActions
import LinkLayer.Effect.Nd.RetransTimeout
import LinkLayer.Effect.Nd.NudStep
import Library
import LinkLayer.Lemmas.U64

/-! # ND Bridge: Instantiating `LinkLayerNdRecv.NdRecvDeps` and `LinkLayerTop.TopDeps` -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerReceive LinkLayerArp LinkLayerNdCore
open LinkLayerNdRecv LinkLayerProgress

set_option autoImplicit false

namespace LinkLayerNdBridge

private theorem timers_loop2_keeps_cache_now :
    ∀ fuel (x y : ArrayLink) (now : U64) (r : Usize), 2 - r.val = fuel →
      discovery.Link.timers_loop2 Mem x now r = ok (timerLinkFields y) →
      y.nd.cache = x.nd.cache ∧ y.nd.retrans_ms = x.nd.retrans_ms ∧ y.now = x.now := by
  intro fuel
  induction fuel with
  | zero =>
    intro x y now r hcount run
    have complete : ¬ r < 2#usize := fun h => by have : r.val < 2 := h; omega
    rw [discovery.Link.timers_loop2.eq_1, routers_len_eq, Std.bind_ok, ite_eq_right complete, ok.injEq] at run
    have xy : x = y := congrArg linkOfFields run
    subst y
    exact ⟨rfl, rfl, rfl⟩
  | succ fuel ih =>
    intro x y now r hcount run
    have openSlot : r < 2#usize := show r.val < 2 by omega
    rw [discovery.Link.timers_loop2.eq_1, routers_len_eq, Std.bind_ok, ite_eq_left openSlot] at run
    simp only [array_as_ref_eq, Std.bind_ok] at run
    obtain ⟨router, _, run⟩ := result_bind_eq_ok run
    obtain ⟨elapsed, _, run⟩ := result_bind_eq_ok run
    obtain ⟨next, update, run⟩ := result_bind_eq_ok run
    obtain ⟨r', inc, run⟩ := result_bind_eq_ok run
    obtain ⟨sum, read, sumVal⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := r) (y := 1#usize) (usize_add1_bound (by have : r.val < 2 := openSlot; omega)))
    rw [read, ok.injEq] at inc
    subst r'
    have remaining : 2 - sum.val = fuel := by
      rw [sumVal]
      have : (1#usize).val = 1 := rfl
      omega
    obtain ⟨cache, retransmit, clock⟩ := ih next y now sum remaining run
    rw [cache, retransmit, clock]
    split at update
    · simp only [array_as_mut_eq, Std.bind_ok, uncurry_apply_pair] at update
      obtain ⟨_, _, update⟩ := result_bind_eq_ok update
      obtain ⟨nd', drop, update⟩ := result_bind_eq_ok update
      obtain ⟨ndOut, dropSpec⟩ := drop_router_spec _ router.address
      rw [dropSpec.run, ok.injEq] at drop
      subst nd'
      unfold discovery.Link.routers_changed at update
      simp only [lift, Std.bind_ok] at update
      obtain ⟨_, _, update⟩ := result_bind_eq_ok update
      split at update
      · unfold discovery.Link.owe_parameters at update
        obtain ⟨_, _, update⟩ := result_bind_eq_ok update
        obtain ⟨⟨_, _⟩, owe, update⟩ := result_bind_eq_ok update
        have kept := owe_up_preserves_nd_now owe
        simp only [uncurry_apply_pair] at update
        split at update <;> rw [ok.injEq] at update <;> rw [← update] <;>
          exact ⟨by rw [kept.1, dropSpec.frame], by rw [kept.1, dropSpec.frame], kept.2.1⟩
      · rw [ok.injEq] at update
        rw [← update, dropSpec.frame]
        exact ⟨rfl, rfl, rfl⟩
    · rw [ok.injEq] at update
      subst next
      exact ⟨rfl, rfl, rfl⟩

private theorem timers_no_expired {x y : ArrayLink} {now : U64}
    (htim : discovery.Link.timers Mem x now = ok y) :
    y.now = x.now ∧ y.nd.retrans_ms = x.nd.retrans_ms ∧
    (0 < x.nd.retrans_ms.val →
      HasHole y.nd.cache ∨ ∀ j < 8, ∀ n, y.nd.cache.val[j]? = some n → NotExpiredProbe now x.nd.retrans_ms n) := by
  unfold discovery.Link.timers at htim
  obtain ⟨r0, hr0, htim⟩ := result_bind_eq_ok htim
  rcases r0 with ⟨m, rl, dmtu, a, t, i, ab, bc, bl, t1, nu_, nh_, i1, u, serial, t2, i2, t3, t4, i3, i4, i5, i6, i7, i8, i9, i10, i11, nc, i12, told, rn, a1, e, i13, i14, w, w1, i15, t5, i16, i17, a2, i18, i19, unot, i20, i21, i22, dfr0, ldf0, pdf0⟩
  let s0 : ArrayLink := {
    medium := m, receive_limit := rl, device_mtu := dmtu, address := a, addresses := t, addresses_len := i, ipv4_broadcasts := ab,
    broadcasts_capacity := bc, broadcasts_len := bl,
    neighbours := t1, neighbours_used := nu_, neighbour_hint := nh_, keep_ms := i1, unreachable_ms := u, resolution_serial := serial,
    nd := {
      own := t2, own_len := i2, cache := t3, routers := t4, base_reachable_ms := i3, reachable_ms := i4,
      retrans_ms := i5, cur_hop_limit := i6, link_mtu := i7, dad_transmits := i8,
      solicitations := i9, solicit_at := i10, random := i11, nonces := nc, generation := i12, router_told := told, router_next := rn, dests := a1, enabled := e,
      enabled_at := i13, rs_delay := i14, last_rs := w, ns_unheld := w1, dest_next := i15 },
    owed := t5, owed_start := i16, owed_len := i17, owed_up := a2, owed_up_start := i18, owed_up_len := i19,
    upward_notices := unot, now := i20, due := i21, arp_due := i22, deferred := dfr0,
    last_deferral := ldf0, prior_deferral := pdf0 }
  have hs0_p := timers_loop0_preserves_cache_now x.nd.own_len.val x s0 now 0#usize (Nat.zero_le _) (by simp) hr0
  obtain ⟨r1, hr1, htim⟩ := result_bind_eq_ok htim
  rcases r1 with ⟨m1, rl1, dmtu1, a3, t6, i23, ab1, bc1, bl1, t7, nu1_, nh1_, i24, u1, serial1, n1, t8, i25, i26, a4, i27, i28, unot1, i29, i30, i31, dfr, ldf, pdf⟩
  let s1 : ArrayLink := {
    medium := m1, receive_limit := rl1, device_mtu := dmtu1, address := a3, addresses := t6, addresses_len := i23, ipv4_broadcasts := ab1,
    broadcasts_capacity := bc1, broadcasts_len := bl1,
    neighbours := t7, neighbours_used := nu1_, neighbour_hint := nh1_, keep_ms := i24, unreachable_ms := u1, resolution_serial := serial1,
    nd := n1, owed := t8, owed_start := i25, owed_len := i26, owed_up := a4, owed_up_start := i27, owed_up_len := i28,
    upward_notices := unot1, now := i29, due := i30, arp_due := i31, deferred := dfr,
    last_deferral := ldf, prior_deferral := pdf }
  have hs1_p := timers_loop1_no_expired 8 s0 s1 now 0#usize (by decide) rfl
    (fun _ => Or.inr (fun j hj => by simp at hj)) hr1
  obtain ⟨out, run2, htim⟩ := result_bind_eq_ok htim
  rcases out with ⟨medium, limit, mtu, address, addresses, addressesLen, broadcasts, broadcastCapacity,
    broadcastLen, neighbours, neighboursUsed, hint, keep, unreachable, serial2, nd', owed, owedStart, owedLen,
    up, upStart, upLen, notices, clock, due, arpDue, deferred, last, prior⟩
  let s2 : ArrayLink := linkOfFields
    (medium, limit, mtu, address, addresses, addressesLen, broadcasts, broadcastCapacity, broadcastLen,
      neighbours, neighboursUsed, hint, keep, unreachable, serial2, nd', owed, owedStart, owedLen, up,
      upStart, upLen, notices, clock, due, arpDue, deferred, last, prior)
  obtain ⟨cache, retransmit, sameClock⟩ := timers_loop2_keeps_cache_now 2 s1 s2 now 0#usize rfl run2
  obtain ⟨_, _, htim⟩ := result_bind_eq_ok htim
  obtain ⟨_, _, htim⟩ := result_bind_eq_ok htim
  obtain ⟨_, _, htim⟩ := result_bind_eq_ok htim
  obtain ⟨_, _, htim⟩ := result_bind_eq_ok htim
  rw [ok.injEq] at htim
  subst y
  refine ⟨sameClock.trans (hs1_p.1.trans hs0_p.2.2),
    retransmit.trans (hs1_p.2.1.trans hs0_p.2.1), fun hret => ?_⟩
  change HasHole s2.nd.cache ∨ ∀ j < 8, ∀ n, s2.nd.cache.val[j]? = some n → NotExpiredProbe now x.nd.retrans_ms n
  rw [cache, ← hs0_p.2.1]
  exact hs1_p.2.2 (hs0_p.2.1 ▸ hret)

theorem resolve6_now_eq_or_hole_inc {x y : ArrayLink} {now : U64} {addr : U128}
    (h : discovery.Link.resolve6_now Mem x now addr = ok y) :
    y.now = x.now ∧ y.nd.retrans_ms = x.nd.retrans_ms ∧ y.owed_len = x.owed_len ∧
    ((y.nd.cache = x.nd.cache ∧ y.due = x.due) ∨ HasHole y.nd.cache ∨ HasInc y.nd.cache) := by
  by_cases exhausted : x.resolution_serial = core.num.U64.MAX
  · rw [LinkEffect.resolve6_now_exhausted (mem := Mem) x now addr exhausted, ok.injEq] at h
    subst y
    exact ⟨rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
  unfold discovery.Link.resolve6_now at h
  obtain ⟨b, hb, h⟩ := result_bind_eq_ok h
  simp only [decide_eq_false exhausted, Bool.false_or] at h
  by_cases hskip : ((decide (addr = 0#u128) || decide (addr = 1#u128)) || b) = true
  · simp only [hskip, ↓reduceIte, ok.injEq] at h; subst h; exact ⟨rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
  · have hnz : addr ≠ 0#u128 := by intro hz; exact hskip (by simp [hz])
    simp only [hskip] at h
    obtain ⟨pl, hpl, h⟩ := result_bind_eq_ok h
    rw [cache_len_eq, Std.bind_ok] at h
    by_cases hpl8 : pl < 8#usize
    · rw [ite_eq_left hpl8] at h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      split_ifs at h
      · obtain ⟨bcr, -, h⟩ := result_bind_eq_ok h
        cases bcr with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; subst h
          exact ⟨rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
        | true =>
          simp only [↓reduceIte] at h
          obtain ⟨s1, hs1, h⟩ := result_bind_eq_ok h
          rw [note_ns_evicted_spec, ok.injEq] at hs1; subst hs1
          simp only [array_as_mut_eq, Std.bind_ok, uncurry_apply_pair] at h
          obtain ⟨sl2, hsl2, hsl2v⟩ := LinkStationSend.ok_of_spec
            (Slice.update_spec x.nd.cache.to_slice pl nd.NO_NEIGHBOUR6
              (by simp [Slice.length, Array.val_to_slice]; exact hpl8))
          rw [hsl2, Std.bind_ok] at h
          have hhole_t : HasHole (arrayMutBack x.nd.cache sl2) := by
            have hc_val : (arrayMutBack x.nd.cache sl2).val = x.nd.cache.val.set pl.val nd.NO_NEIGHBOUR6 := by
              have hb' : sl2.val = x.nd.cache.val.set pl.val nd.NO_NEIGHBOUR6 := by rw [hsl2v, slice_set_val, Array.val_to_slice]
              exact (arrayMutBack_val x.nd.cache sl2 (by rw [hb', List.length_set, cache_len_8]; rfl)).trans hb'
            exact ⟨pl.val, hpl8, nd.NO_NEIGHBOUR6, by rw [hc_val, List.getElem?_set_self (by rw [cache_len_8]; exact hpl8)], by simp [nd.NO_NEIGHBOUR6]⟩
          obtain ⟨_, -, h⟩ := result_bind_eq_ok h
          obtain ⟨_, -, h⟩ := result_bind_eq_ok h
          obtain ⟨_, -, h⟩ := result_bind_eq_ok h
          rw [cache_len_eq, Std.bind_ok] at h
          split at h
          · rw [ok.injEq] at h; subst h; exact ⟨rfl, rfl, rfl, Or.inr (Or.inl hhole_t)⟩
          · obtain ⟨_, -, h⟩ := result_bind_eq_ok h
            obtain ⟨_, -, h⟩ := result_bind_eq_ok h
            split at h
            · rw [ok.injEq] at h; subst h; exact ⟨rfl, rfl, rfl, Or.inr (Or.inl hhole_t)⟩
            · obtain ⟨rtr, -, h⟩ := result_bind_eq_ok h
              have hnud : nd.nud_step none (nd.Event.Send rtr) =
                  ok (some { reach := .Incomplete, link := Std.Array.repeat 6#usize 0#u8, router := rtr }, { nd.NO_ACTIONS with solicit := .Multicast }) := by
                exact LinkEffect.nud_step_none_send rtr
              rw [hnud, Std.bind_ok] at h
              change discovery.Link.apply6 Mem _ now addr (some { reach := .Incomplete, link := Std.Array.repeat 6#usize 0#u8, router := rtr })
                { nd.NO_ACTIONS with solicit := .Multicast } discovery.Confirmed.No = ok y at h
              obtain ⟨hnow1, hret1, hol1, hres⟩ := apply6_some_inc_makes_inc hnz rfl (by exact exhausted) (by simp [LinkEffect.no_actions_eq]) (by simp [LinkEffect.no_actions_eq]) h
              exact ⟨hnow1, hret1, hol1, hres.elim (fun heq => Or.inr (Or.inl (heq.1 ▸ hhole_t))) (fun hi => Or.inr (Or.inr hi))⟩
      · rw [ok.injEq] at h; subst h; exact ⟨rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
    · rw [ite_eq_right hpl8] at h
      obtain ⟨_, -, h⟩ := result_bind_eq_ok h
      split_ifs at h
      · rw [ok.injEq] at h; subst h; exact ⟨rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
      · obtain ⟨bcr, -, h⟩ := result_bind_eq_ok h
        cases bcr with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; subst h
          exact ⟨rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
        | true =>
          simp only [↓reduceIte] at h
          obtain ⟨_, -, h⟩ := result_bind_eq_ok h
          obtain ⟨_, -, h⟩ := result_bind_eq_ok h
          obtain ⟨_, -, h⟩ := result_bind_eq_ok h
          split at h
          · rw [ok.injEq] at h; subst h; exact ⟨rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
          · obtain ⟨_, -, h⟩ := result_bind_eq_ok h
            obtain ⟨_, -, h⟩ := result_bind_eq_ok h
            split at h
            · rw [ok.injEq] at h; subst h; exact ⟨rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
            · obtain ⟨rtr, -, h⟩ := result_bind_eq_ok h
              have hnud : nd.nud_step none (nd.Event.Send rtr) =
                  ok (some { reach := .Incomplete, link := Std.Array.repeat 6#usize 0#u8, router := rtr }, { nd.NO_ACTIONS with solicit := .Multicast }) := by
                exact LinkEffect.nud_step_none_send rtr
              rw [hnud, Std.bind_ok] at h
              change discovery.Link.apply6 Mem x now addr (some { reach := .Incomplete, link := Std.Array.repeat 6#usize 0#u8, router := rtr })
                { nd.NO_ACTIONS with solicit := .Multicast } discovery.Confirmed.No = ok y at h
              obtain ⟨hnow1, hret1, hol1, hres⟩ := apply6_some_inc_makes_inc hnz rfl (by exact exhausted) (by simp [LinkEffect.no_actions_eq]) (by simp [LinkEffect.no_actions_eq]) h
              exact ⟨hnow1, hret1, hol1, hres.elim (fun heq => Or.inl ⟨heq.1, heq.2.1⟩) (fun hi => Or.inr (Or.inr hi))⟩

private theorem expire_anycast_preserves_nd_now_due {x y : ArrayLink} {now : U64}
    (h : discovery.Link.expire_anycast_owed Mem x now = ok y) :
    y.nd = x.nd ∧ y.now = x.now ∧ y.due = x.due := by
  have hloop : ∀ (m : Nat) (a b : ArrayLink) (sz k : Usize),
      k.val ≤ a.owed_len.val → a.owed_len.val - k.val = m →
      discovery.Link.expire_anycast_owed_loop Mem a now sz k = ok
        (b.medium, b.receive_limit, b.device_mtu, b.address, b.addresses, b.addresses_len, b.ipv4_broadcasts, b.broadcasts_capacity, b.broadcasts_len, b.neighbours, b.neighbours_used, b.neighbour_hint, b.keep_ms,
         b.unreachable_ms, b.resolution_serial, b.nd, b.owed, b.owed_start, b.owed_len, b.owed_up, b.owed_up_start, b.owed_up_len,
         b.upward_notices,
         b.now, b.due, b.arp_due, b.deferred, b.last_deferral, b.prior_deferral) →
      b.nd = a.nd ∧ b.now = a.now ∧ b.due = a.due := by
    intro m; induction m with
    | zero =>
      intro a b sz k hle hm hl
      rw [discovery.Link.expire_anycast_owed_loop.eq_1, ite_eq_right (show ¬ (k < a.owed_len) by scalar_tac), ok.injEq] at hl
      have same : a = b := congrArg LinkLayerNdCore.linkOfFields hl
      subst b
      exact ⟨rfl, rfl, rfl⟩
    | succ m ih =>
      intro a b sz k hle hm hl
      have hlt : k < a.owed_len := by scalar_tac
      rw [discovery.Link.expire_anycast_owed_loop.eq_1, ite_eq_left hlt] at hl
      obtain ⟨_, -, hl⟩ := result_bind_eq_ok hl
      obtain ⟨_, -, hl⟩ := result_bind_eq_ok hl
      obtain ⟨item, -, hl⟩ := result_bind_eq_ok hl
      obtain ⟨be, -, hl⟩ := result_bind_eq_ok hl
      cases be with
      | true =>
        simp only [↓reduceIte] at hl
        obtain ⟨⟨_, a1⟩, hpop, hl⟩ := result_bind_eq_ok hl
        have hp := pop_owed_preserves_nd_now hlt hpop
        have hrec := ih a1 b sz k (by omega) (by omega) hl
        exact ⟨hrec.1.trans hp.1, hrec.2.1.trans hp.2.1, hrec.2.2.trans hp.2.2.1⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hl
        obtain ⟨k1, hk1, hl⟩ := result_bind_eq_ok hl
        have hk1v : k1.val = k.val + 1 := by
          obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
          rw [hr, ok.injEq] at hk1; subst hk1; simpa using hrv
        exact ih a b sz k1 (by omega) (by omega) hl
  unfold discovery.Link.expire_anycast_owed at h
  obtain ⟨sl, -, h⟩ := result_bind_eq_ok h
  obtain ⟨r, hr, h⟩ := result_bind_eq_ok h
  rcases r with ⟨m, rl, dmtu, a, t, i, ab, bcc, bcl, t1, nu_, nh_, i1, u, serial, n, t2, i2, i3, a1, i4, i5, unot, i6, i7, i8, dfr, ldf, pdf⟩
  simp only [uncurry_apply_pair, ok.injEq] at h; subst h
  exact hloop x.owed_len.val x _ sl.len 0#usize (Nat.zero_le _) (by simp) hr

private theorem fail_due_arp_loop_preserves_nd_now_due :
    ∀ (m : Nat) (x y : ArrayLink) (now : U64) (i : Usize),
      i.val ≤ 8 → 8 - i.val = m →
      Link.fail_due_arp_loop Mem x now i = ok y →
      y.nd = x.nd ∧ y.now = x.now ∧ y.due = x.due := by
  intro m; induction m with
  | zero =>
    intro x y now i hi hm h
    rw [Link.fail_due_arp_loop.eq_1] at h
    obtain ⟨nlen, hnlen, h⟩ := result_bind_eq_ok h
    have hnlen8 : nlen = 8#usize := by
      unfold Link.neighbours_len at hnlen
      simp only [array_as_ref_eq, Std.bind_ok, ok.injEq] at hnlen
      subst hnlen; apply UScalar.eq_of_val_eq
      simp [Slice.len, Array.val_to_slice, x.neighbours.property]
    subst hnlen8
    have hnot : ¬ (i < 8#usize) := by scalar_tac
    rw [ite_eq_right hnot, ok.injEq] at h; subst h; exact ⟨rfl, rfl, rfl⟩
  | succ m ih =>
    intro x y now i hi hm h
    rw [Link.fail_due_arp_loop.eq_1] at h
    obtain ⟨nlen, hnlen, h⟩ := result_bind_eq_ok h
    have hnlen8 : nlen = 8#usize := by
      unfold Link.neighbours_len at hnlen
      simp only [array_as_ref_eq, Std.bind_ok, ok.injEq] at hnlen
      subst hnlen; apply UScalar.eq_of_val_eq
      simp [Slice.len, Array.val_to_slice, x.neighbours.property]
    subst hnlen8
    have hlt : i < 8#usize := by scalar_tac
    rw [ite_eq_left hlt] at h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨_, -, h⟩ := result_bind_eq_ok h
    obtain ⟨x1, hx1, h⟩ := result_bind_eq_ok h
    have hx1_eq : x1.nd = x.nd ∧ x1.now = x.now ∧ x1.due = x.due := by
      split_ifs at hx1
      · obtain ⟨b1, -, hx1⟩ := result_bind_eq_ok hx1
        split_ifs at hx1
        · obtain ⟨_, -, hx1⟩ := result_bind_eq_ok hx1
          obtain ⟨⟨b2, x2⟩, howe, hx1⟩ := result_bind_eq_ok hx1
          have ho := queue_up_preserves_nd_now howe
          simp only [uncurry_apply_pair] at hx1
          split_ifs at hx1
          · obtain ⟨⟨_, _⟩, -, hx1⟩ := result_bind_eq_ok hx1
            obtain ⟨⟨_, _⟩, -, hx1⟩ := result_bind_eq_ok hx1
            obtain ⟨_, -, hx1⟩ := result_bind_eq_ok hx1
            rw [ok.injEq] at hx1; subst hx1; exact ho
          · rw [ok.injEq] at hx1; subst hx1; exact ho
        · rw [ok.injEq] at hx1; subst hx1; exact ⟨rfl, rfl, rfl⟩
      · rw [ok.injEq] at hx1; subst hx1; exact ⟨rfl, rfl, rfl⟩
      · rw [ok.injEq] at hx1; subst hx1; exact ⟨rfl, rfl, rfl⟩
    obtain ⟨i1, hi1, h⟩ := result_bind_eq_ok h
    obtain ⟨i1', hi1', hi1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (usize_add1_bound (by omega)))
    have hi1e : i1'.val = i.val + 1 := by simpa using hi1v
    rw [hi1', ok.injEq] at hi1; subst hi1
    have hrec := ih x1 y now i1' (by omega) (by omega) h
    exact ⟨hrec.1.trans hx1_eq.1, hrec.2.1.trans hx1_eq.2.1, hrec.2.2.trans hx1_eq.2.2⟩

private theorem request_header_none_nd_now_due {x y : ArrayLink}
    (h : Link.request_header Mem x = ok (none, y)) :
    y.nd = x.nd ∧ y.now = x.now ∧ y.due = x.due := by
  rcases (LinkEffect.request_header_effect Mem x none y).mp h with ⟨before⟩ | ⟨due, fail, scan⟩
  · exact ⟨rfl, rfl, rfl⟩
  · have hf := fail_due_arp_loop_preserves_nd_now_due 8 x _ x.now 0#usize (by decide) rfl fail
    rw [scan.frame]
    exact hf

/-- `prepare s₀ s.now = ok (none, s)` with `s.due ≤ s.now` and `0 < s.nd.retrans_ms` cannot leave
a cache full of non-empty non-`.Incomplete` entries containing an expired `.Probe` with `sent ≥ 3`. -/
theorem prepare_none_no_all_expired_probes {s₀ s : ArrayLink}
    (hprep : linkLayer.prepare s₀ s.now = ok (none, s))
    (hdue : s.due.val ≤ s.now.val) (hret : 0 < s.nd.retrans_ms.val) :
    HasHole s.nd.cache ∨ HasInc s.nd.cache ∨
    ∀ j < 8, ∀ n, s.nd.cache.val[j]? = some n → NotExpiredProbe s.now s.nd.retrans_ms n := by
  change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem s₀ s.now = ok (none, s) at hprep
  have run := (LinkEffect.prepare_effect Mem s₀ s.now none s).mp hprep
  set s1 : ArrayLink := { s₀ with now := if callNow s.now > s₀.now then callNow s.now else s₀.now }
  have hfin : ∀ {t : ArrayLink}, LinkEffect.PrepareArp Mem s1.now t none s →
      s.nd = t.nd ∧ s.now = t.now ∧ s.due = t.due := by
    intro t tail
    cases tail with
    | quiet _ => exact ⟨rfl, rfl, rfl⟩
    | request _ hreq =>
      have hr := request_header_none_nd_now_due hreq
      exact ⟨hr.1, hr.2.1, hr.2.2⟩
  obtain ⟨s2, s3, hs2, hs3, hs3_end⟩ : ∃ s2 s3, LinkEffect.PrepareTimers Mem s1 s2 ∧
      LinkEffect.PreparePrune Mem s2 s1.now s3 ∧
      (s.nd = s3.nd ∧ s.now = s3.now ∧ (s1.now < s3.due → s.due = s3.due)) := by
    cases run with
    | held settle _ held =>
      have clockStep : _ = s1 := Result.ok_injective (settle.advance.symm.trans (advance_spec s₀ s.now))
      rw [clockStep] at settle held
      cases held with
      | due _ hge _ _ _ =>
        exact ⟨_, _, settle.timers, settle.prune, rfl, rfl, fun hlt => absurd hge (by
          have : s1.now.val < _ := hlt; intro h; have : _ ≤ s1.now.val := h; omega)⟩
      | _ => exact ⟨_, _, settle.timers, settle.prune, rfl, rfl, fun _ => rfl⟩
    | due settle _ _ hge _ _ _ tail =>
      have clockStep : _ = s1 := Result.ok_injective (settle.advance.symm.trans (advance_spec s₀ s.now))
      rw [clockStep] at settle hge tail
      have h := hfin tail
      exact ⟨_, _, settle.timers, settle.prune, h.1, h.2.1, fun hlt => absurd hge (by scalar_tac)⟩
    | idle settle _ _ _ tail =>
      have clockStep : _ = s1 := Result.ok_injective (settle.advance.symm.trans (advance_spec s₀ s.now))
      rw [clockStep] at settle tail
      have h := hfin tail
      exact ⟨_, _, settle.timers, settle.prune, h.1, h.2.1, fun _ => h.2.2⟩
  have hprune_p : s3.now = s2.now ∧ s3.nd.retrans_ms = s2.nd.retrans_ms ∧
      ((s3.nd.cache = s2.nd.cache ∧ s3.due = s2.due) ∨
       (s2.due ≤ s1.now ∧ (0 < s2.nd.retrans_ms.val → HasHole s3.nd.cache ∨ ∀ j < 8, ∀ n, s3.nd.cache.val[j]? = some n → NotExpiredProbe s1.now s2.nd.retrans_ms n)) ∨
       HasHole s3.nd.cache ∨ HasInc s3.nd.cache) := by
    by_cases hpos : s2.owed_len > 0#usize
    · replace hs3 := hs3.run_of hpos
      rw [LinkEffect.prune_owed_eq] at hs3
      obtain ⟨t1, ht1, hs3⟩ := result_bind_eq_ok hs3
      have hexp := expire_anycast_preserves_nd_now_due hs3
      by_cases hge2 : s1.now ≥ s2.due
      · rw [ite_eq_left hge2] at ht1
        obtain ⟨ht1_now, ht1_ret, ht1_ne⟩ := timers_no_expired ht1
        refine ⟨hexp.2.1.trans ht1_now,
          by rw [hexp.1, ht1_ret],
          Or.inr (Or.inl ⟨hge2, fun hret2 => by rw [hexp.1]; exact ht1_ne hret2⟩)⟩
      · rw [ite_eq_right hge2, ok.injEq] at ht1; subst ht1
        exact ⟨hexp.2.1,
          by rw [hexp.1],
          Or.inl ⟨by rw [hexp.1], hexp.2.2⟩⟩
    · have hs3 := hs3.eq_of hpos; subst hs3
      exact ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
  by_cases hge1 : s1.now ≥ s1.due
  · replace hs2 := hs2.run_of hge1
    obtain ⟨hs2_now, hs2_ret, hs2_ne⟩ := timers_no_expired hs2
    have hnow_eq : s.now = s1.now := hs3_end.2.1.trans (hprune_p.1.trans hs2_now)
    have hret_eq : s.nd.retrans_ms = s1.nd.retrans_ms := by rw [hs3_end.1, hprune_p.2.1, hs2_ret]
    have hret1 : 0 < s1.nd.retrans_ms.val := by rw [← hret_eq]; exact hret
    rcases hprune_p.2.2 with ⟨hc3, _⟩ | ⟨_, hne3⟩ | hh3 | hi3
    · rw [hnow_eq, hret_eq, hs3_end.1, hc3]
      exact (hs2_ne hret1).imp id (fun h => Or.inr h)
    · rw [hnow_eq, hret_eq, ← hs2_ret, hs3_end.1]
      exact (hne3 (hs2_ret ▸ hret1)).imp id (fun h => Or.inr h)
    · exact Or.inl (by rw [hs3_end.1]; exact hh3)
    · exact Or.inr (Or.inl (by rw [hs3_end.1]; exact hi3))
  · have hs2 := hs2.eq_of hge1; subst hs2
    have hnow_eq : s.now = s1.now := hs3_end.2.1.trans hprune_p.1
    rcases hprune_p.2.2 with ⟨_, hd3⟩ | ⟨hge2, _⟩ | hh3 | hi3
    · exfalso
      have hlt3 : s1.now < s3.due := by rw [hd3]; scalar_tac
      have hdue_eq := hs3_end.2.2 hlt3
      rw [hnow_eq, hdue_eq] at hdue; have : s1.now.val < s3.due.val := hlt3; omega
    · exact absurd hge2 hge1
    · exact Or.inl (by rw [hs3_end.1]; exact hh3)
    · exact Or.inr (Or.inl (by rw [hs3_end.1]; exact hi3))

/-- `timers_loop1` clears any due failed `addr` row, never introduces `addr`, and when
`owed_up_len = 0` leaves no due failed row anywhere. -/
theorem timers_loop1_abs_nf_pure (addr : U128) (h0 : addr ≠ 0#u128) :
    ∀ (m : Nat) (x : ArrayLink), CachePure x → ∀ (pl : Usize),
      pl.val ≤ 8 → 8 - pl.val = m →
      (∀ j < pl.val, ∀ nb, x.nd.cache.val[j]? = some nb →
        nb.address ≠ addr ∧ (x.owed_up_len.val = 0 → nb.address ≠ 0#u128 → nb.failed = true → x.now.val < nb.deadline.val)) →
      (∀ j, pl.val ≤ j → j < 8 → ∀ nb, x.nd.cache.val[j]? = some nb →
        nb.address = addr → nb.failed = true ∧ nb.deadline.val ≤ x.now.val) →
      ∀ (y : ArrayLink), discovery.Link.timers_loop1 Mem x x.now pl =
        ok (y.medium, y.receive_limit, y.device_mtu, y.address, y.addresses, y.addresses_len, y.ipv4_broadcasts, y.broadcasts_capacity, y.broadcasts_len, y.neighbours, y.neighbours_used, y.neighbour_hint, y.keep_ms,
            y.unreachable_ms, y.resolution_serial, y.nd, y.owed, y.owed_start, y.owed_len, y.owed_up, y.owed_up_start, y.owed_up_len,
            y.upward_notices,
            y.now, y.due, y.arp_due, y.deferred, y.last_deferral, y.prior_deferral) →
      (∀ nb ∈ y.nd.cache.val, nb.address ≠ addr) ∧
      (y.owed_up_len.val = 0 → ∀ nb ∈ y.nd.cache.val, nb.address ≠ 0#u128 → nb.failed = true → y.now.val < nb.deadline.val) := by
  intro m; induction m with
  | zero =>
    intro x _ pl hle hm hpre _ y hy
    rw [discovery.Link.timers_loop1.eq_1, cache_len_eq, Std.bind_ok,
      ite_eq_right (show ¬ (pl < 8#usize) by scalar_tac), ok.injEq] at hy
    have : x = y := by cases x; cases y; simp only [Prod.mk.injEq] at hy; rcases hy with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl
    subst this
    refine ⟨fun nb hnb => ?_, fun hup0 nb hnb => ?_⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
      have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
      exact (hpre j (by omega) _ (List.getElem?_eq_getElem hj)).1
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
      have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
      exact (hpre j (by omega) _ (List.getElem?_eq_getElem hj)).2 hup0
  | succ m ih =>
    intro x hcp pl hle hm hpre hpost y hy
    have hpl8 : pl.val < 8 := by omega
    obtain ⟨n, hn, hnv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec x.nd.cache.to_slice pl (by simp [Slice.length, Array.val_to_slice]; exact hpl8))
    have hn_get : x.nd.cache.val[pl.val]? = some n := by
      rw [List.getElem?_eq_getElem (by rw [cache_len_8]; exact hpl8)]; simp only [Array.val_to_slice] at hnv; rw [hnv]
    obtain ⟨asrc, hasrc⟩ := assigned_source_pure x.nd hcp.own_len_le
    obtain ⟨pl1, hpl1, hpl1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := pl) (y := 1#usize) (usize_add1_bound (by omega)))
    have hpl1e : pl1.val = pl.val + 1 := by simpa using hpl1v
    rw [discovery.Link.timers_loop1.eq_1, cache_len_eq, Std.bind_ok, ite_eq_left (show pl < 8#usize by scalar_tac),
      mem_cache_ref, Std.bind_ok, hn, Std.bind_ok] at hy
    by_cases hnz : n.address ≠ 0#u128
    · have hnz_b : (n.address != 0#u128) = true := by simp [hnz]
      cases hwn : n.want_ns with
      | Nothing =>
        have hn_eq : { n with want_ns := nd.Solicit.Nothing } = n := by cases n; simp only at hwn; subst hwn; rfl
        simp only [hnz_b, ↓reduceIte, hwn, Std.bind_ok, hasrc, uncurry_apply_pair,
          not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, Bool.true_and, hn_eq] at hy
        by_cases hdl : n.deadline ≤ x.now
        · simp only [decide_eq_true hdl, ↓reduceIte] at hy
          obtain ⟨x1, neighbour_timer_quiescent_pure_post⟩ :=
            neighbour_timer_quiescent_pure x hcp pl hpl8 n hn_get hnz hwn
          have hnt := neighbour_timer_quiescent_pure_post.run
          have hcp1 := neighbour_timer_quiescent_pure_post.cache_pure
          have hx1_now := neighbour_timer_quiescent_pure_post.now_eq
          have hup1 := neighbour_timer_quiescent_pure_post.owed_up_len_ge
          have hx1_oth := neighbour_timer_quiescent_pure_post.others_kept
          rw [hnt, Std.bind_ok, hpl1, Std.bind_ok] at hy
          have hpl_step : ∀ nb, x1.nd.cache.val[pl.val]? = some nb →
              nb.address ≠ addr ∧ (x1.owed_up_len.val = 0 → nb.address ≠ 0#u128 → nb.failed = true → x1.now.val < nb.deadline.val) := by
            intro nb hnb
            unfold discovery.Link.neighbour_timer at hnt
            cases hfl : n.failed with
            | true =>
              simp only [hfl, ↓reduceIte] at hnt
              obtain ⟨xa, apply6_existing_slot_pure_post⟩ :=
                apply6_existing_slot_pure x hcp pl hpl8 n hn_get hnz hwn none nd.NO_ACTIONS (by simp [LinkEffect.no_actions_eq])
                  (by simp) ⟨fun h => by simp [LinkEffect.no_actions_eq] at h, fun h => by simp [LinkEffect.no_actions_eq] at h⟩
                  (fun _ h => by cases h)
                  (fun _ same => by cases same)
              have happa := apply6_existing_slot_pure_post.run
              have hplnone := apply6_existing_slot_pure_post.none_slot
              rw [happa, ok.injEq] at hnt; subst hnt
              rw [(hplnone (by simp [LinkEffect.no_actions_eq]) rfl).1, Option.some.injEq] at hnb; subst hnb
              exact ⟨by intro h; exact h0 (by simpa [nd.NO_NEIGHBOUR6] using h.symm), fun _ hnz' => by simp [nd.NO_NEIGHBOUR6] at hnz'⟩
            | false =>
              have haddr_ne : n.address ≠ addr := fun heq => by
                have := (hpost pl.val (le_refl _) hpl8 n hn_get heq).1; rw [hfl] at this; cases this
              simp only [hfl, Bool.false_eq_true, ↓reduceIte] at hnt
              cases hrc : n.entry.reach with
              | Stale =>
                simp only [hrc, ok.injEq] at hnt; subst hnt
                rw [hn_get, Option.some.injEq] at hnb; subst hnb
                exact ⟨haddr_ne, fun _ _ hbf => by rw [hfl] at hbf; cases hbf⟩
              | Reachable =>
                simp only [hrc, elapsed_spec, Std.bind_ok] at hnt
                by_cases hel : n.since.val + x.nd.reachable_ms.val ≤ x.now.val
                · simp only [decide_eq_true hel, ↓reduceIte] at hnt
                  have hnud : nd.nud_step (some n.entry) nd.Event.ReachableTimeout = ok (some { n.entry with reach := .Stale }, nd.NO_ACTIONS) := by
                    exact LinkEffect.nud_step_reachable_timeout hrc
                  simp only [hnud, Std.bind_ok, uncurry_apply_pair, LinkEffect.no_actions_eq] at hnt
                  obtain ⟨xa, apply6_existing_slot_pure_post⟩ :=
                    apply6_existing_slot_pure x hcp pl hpl8 n hn_get hnz hwn (some { n.entry with reach := .Stale }) nd.NO_ACTIONS (by simp [LinkEffect.no_actions_eq])
                      (fun _ => hfl) ⟨fun h => by simp [LinkEffect.no_actions_eq] at h, fun h => by simp [LinkEffect.no_actions_eq] at h⟩
                      (fun _ h1 h2 _ => by cases h1; rcases h2 with h2 | h2 <;> simp at h2)
                      (by intro en same incomplete; cases same; cases incomplete)
                  have happa := apply6_existing_slot_pure_post.run
                  have hpla := apply6_existing_slot_pure_post.some_slot
                  simp only [LinkEffect.no_actions_eq] at happa; rw [happa, ok.injEq] at hnt; subst hnt
                  obtain ⟨nb1, hnb1, hnb1a, _, hnb1l, _, _⟩ := hpla (by simp [LinkEffect.no_actions_eq]) _ rfl
                  rw [hnb1, Option.some.injEq] at hnb; subst hnb
                  exact ⟨hnb1a ▸ haddr_ne, fun _ _ hbf => by rw [hnb1l] at hbf; cases hbf⟩
                · simp only [decide_eq_false hel, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hnt; subst hnt
                  rw [hn_get, Option.some.injEq] at hnb; subst hnb
                  exact ⟨haddr_ne, fun _ _ hbf => by rw [hfl] at hbf; cases hbf⟩
              | Delay =>
                have h5000 : nd.DELAY_FIRST_PROBE_TIME_MS.val = 5000 := by simp [nd.DELAY_FIRST_PROBE_TIME_MS]
                simp only [hrc, elapsed_spec, h5000, Std.bind_ok] at hnt
                by_cases hel : n.since.val + 5000 ≤ x.now.val
                · simp only [decide_eq_true hel, ↓reduceIte] at hnt
                  have hnud : nd.nud_step (some n.entry) nd.Event.DelayTimeout = ok (some { n.entry with reach := .Probe }, { nd.NO_ACTIONS with solicit := .Unicast }) := by
                    exact LinkEffect.nud_step_delay_timeout hrc
                  simp only [hnud, Std.bind_ok, uncurry_apply_pair, LinkEffect.no_actions_eq] at hnt
                  obtain ⟨xa, apply6_existing_slot_pure_post⟩ :=
                    apply6_existing_slot_pure x hcp pl hpl8 n hn_get hnz hwn (some { n.entry with reach := .Probe }) { nd.NO_ACTIONS with solicit := .Unicast } (by simp [LinkEffect.no_actions_eq])
                      (fun _ => hfl) ⟨fun h => by simp at h, fun _ => ⟨_, rfl, rfl⟩⟩
                      (fun _ _ _ _ => by simp)
                      (by intro en same incomplete; cases same; cases incomplete)
                  have happa := apply6_existing_slot_pure_post.run
                  have hpla := apply6_existing_slot_pure_post.some_slot
                  simp only [LinkEffect.no_actions_eq] at happa; rw [happa, ok.injEq] at hnt; subst hnt
                  obtain ⟨nb1, hnb1, hnb1a, _, hnb1l, _, _⟩ := hpla (by simp [LinkEffect.no_actions_eq]) _ rfl
                  rw [hnb1, Option.some.injEq] at hnb; subst hnb
                  exact ⟨hnb1a ▸ haddr_ne, fun _ _ hbf => by rw [hnb1l] at hbf; cases hbf⟩
                · simp only [decide_eq_false hel, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hnt; subst hnt
                  rw [hn_get, Option.some.injEq] at hnb; subst hnb
                  exact ⟨haddr_ne, fun _ _ hbf => by rw [hfl] at hbf; cases hbf⟩
              | Incomplete =>
                simp only [hrc, elapsed_spec, Std.bind_ok] at hnt
                by_cases hel : n.since.val + x.nd.retrans_ms.val ≤ x.now.val
                · simp only [decide_eq_true hel, ↓reduceIte] at hnt
                  by_cases hlt3 : n.sent < nd.MAX_MULTICAST_SOLICIT
                  · have hnud : nd.nud_step (some n.entry) (nd.Event.RetransTimeout n.sent) = ok (some n.entry, { nd.NO_ACTIONS with solicit := .Multicast }) := by
                      exact LinkEffect.nud_step_retrans (LinkEffect.retrans_timeout_incomplete_resend hrc hlt3)
                    simp only [hnud, Std.bind_ok, uncurry_apply_pair, LinkEffect.no_actions_eq] at hnt
                    obtain ⟨xa, apply6_existing_slot_pure_post⟩ :=
                      apply6_existing_slot_pure x hcp pl hpl8 n hn_get hnz hwn (some n.entry) { nd.NO_ACTIONS with solicit := .Multicast } (by simp [LinkEffect.no_actions_eq])
                        (fun _ => hfl) ⟨fun _ => ⟨n.entry, rfl, hrc⟩, fun h => by simp at h⟩
                        (fun _ _ _ _ => by simp)
                        (fun _ _ _ => hrc)
                    have happa := apply6_existing_slot_pure_post.run
                    have hpla := apply6_existing_slot_pure_post.some_slot
                    simp only [LinkEffect.no_actions_eq] at happa; rw [happa, ok.injEq] at hnt; subst hnt
                    obtain ⟨nb1, hnb1, hnb1a, _, hnb1l, _, _⟩ := hpla (by simp [LinkEffect.no_actions_eq]) _ rfl
                    rw [hnb1, Option.some.injEq] at hnb; subst hnb
                    exact ⟨hnb1a ▸ haddr_ne, fun _ _ hbf => by rw [hnb1l] at hbf; cases hbf⟩
                  · have hnud : nd.nud_step (some n.entry) (nd.Event.RetransTimeout n.sent) = ok (none, { nd.NO_ACTIONS with queued := .Unreachable }) := by
                      exact LinkEffect.nud_step_retrans (LinkEffect.retrans_timeout_incomplete_unreachable hrc hlt3)
                    simp only [hnud, Std.bind_ok, uncurry_apply_pair] at hnt
                    obtain ⟨xa, apply6_existing_slot_pure_post⟩ :=
                      apply6_existing_slot_pure x hcp pl hpl8 n hn_get hnz hwn none { nd.NO_ACTIONS with queued := .Unreachable } (by simp [LinkEffect.no_actions_eq])
                        (by simp) ⟨fun h => by simp [LinkEffect.no_actions_eq] at h, fun h => by simp [LinkEffect.no_actions_eq] at h⟩
                        (fun _ h => by cases h)
                        (fun _ same => by cases same)
                    have happa := apply6_existing_slot_pure_post.run
                    have hup_unr := apply6_existing_slot_pure_post.unreachable_len
                    have hplunr := apply6_existing_slot_pure_post.unreachable_slot
                    rw [happa, ok.injEq] at hnt; subst hnt
                    obtain ⟨hroom_c, hfull_c⟩ := hplunr rfl
                    by_cases hroom : x.owed_up_len.val < 32
                    · obtain ⟨dl, _, hslot⟩ := hroom_c hroom
                      have hup_inc : x.owed_up_len.val + 1 ≤ xa.owed_up_len.val := by
                        have grown := hup_unr rfl hroom
                        split at grown <;> omega
                      rw [hslot, Option.some.injEq] at hnb; subst hnb
                      exact ⟨haddr_ne, fun hup0 => by omega⟩
                    · have hxa_eq := hfull_c hroom; subst hxa_eq
                      rw [hn_get, Option.some.injEq] at hnb; subst hnb
                      exact ⟨haddr_ne, fun _ _ hbf => by rw [hfl] at hbf; cases hbf⟩
                · simp only [decide_eq_false hel, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hnt; subst hnt
                  rw [hn_get, Option.some.injEq] at hnb; subst hnb
                  exact ⟨haddr_ne, fun _ _ hbf => by rw [hfl] at hbf; cases hbf⟩
              | Probe =>
                simp only [hrc, elapsed_spec, Std.bind_ok] at hnt
                by_cases hel : n.since.val + x.nd.retrans_ms.val ≤ x.now.val
                · simp only [decide_eq_true hel, ↓reduceIte] at hnt
                  by_cases hlt3 : n.sent < nd.MAX_UNICAST_SOLICIT
                  · have hnud : nd.nud_step (some n.entry) (nd.Event.RetransTimeout n.sent) = ok (some n.entry, { nd.NO_ACTIONS with solicit := .Unicast }) := by
                      exact LinkEffect.nud_step_retrans (LinkEffect.retrans_timeout_probe_resend hrc hlt3)
                    simp only [hnud, Std.bind_ok, uncurry_apply_pair, LinkEffect.no_actions_eq] at hnt
                    obtain ⟨xa, apply6_existing_slot_pure_post⟩ :=
                      apply6_existing_slot_pure x hcp pl hpl8 n hn_get hnz hwn (some n.entry) { nd.NO_ACTIONS with solicit := .Unicast } (by simp [LinkEffect.no_actions_eq])
                        (fun _ => hfl) ⟨fun h => by simp at h, fun _ => ⟨n.entry, rfl, hrc⟩⟩
                        (fun _ _ _ _ => by simp)
                        (by intro en same incomplete; cases same; rw [hrc] at incomplete; cases incomplete)
                    have happa := apply6_existing_slot_pure_post.run
                    have hpla := apply6_existing_slot_pure_post.some_slot
                    simp only [LinkEffect.no_actions_eq] at happa; rw [happa, ok.injEq] at hnt; subst hnt
                    obtain ⟨nb1, hnb1, hnb1a, _, hnb1l, _, _⟩ := hpla (by simp [LinkEffect.no_actions_eq]) _ rfl
                    rw [hnb1, Option.some.injEq] at hnb; subst hnb
                    exact ⟨hnb1a ▸ haddr_ne, fun _ _ hbf => by rw [hnb1l] at hbf; cases hbf⟩
                  · have hnud : nd.nud_step (some n.entry) (nd.Event.RetransTimeout n.sent) = ok (none, nd.NO_ACTIONS) := by
                      exact LinkEffect.nud_step_retrans (LinkEffect.retrans_timeout_probe_unreachable hrc hlt3)
                    simp only [hnud, Std.bind_ok, uncurry_apply_pair, LinkEffect.no_actions_eq] at hnt
                    obtain ⟨xa, apply6_existing_slot_pure_post⟩ :=
                      apply6_existing_slot_pure x hcp pl hpl8 n hn_get hnz hwn none nd.NO_ACTIONS (by simp [LinkEffect.no_actions_eq])
                        (by simp) ⟨fun h => by simp [LinkEffect.no_actions_eq] at h, fun h => by simp [LinkEffect.no_actions_eq] at h⟩
                        (fun _ h => by cases h)
                        (fun _ same => by cases same)
                    have happa := apply6_existing_slot_pure_post.run
                    have hplnone := apply6_existing_slot_pure_post.none_slot
                    simp only [LinkEffect.no_actions_eq] at happa; rw [happa, ok.injEq] at hnt; subst hnt
                    rw [(hplnone (by simp [LinkEffect.no_actions_eq]) rfl).1, Option.some.injEq] at hnb; subst hnb
                    exact ⟨by intro h; exact h0 (by simpa [nd.NO_NEIGHBOUR6] using h.symm), fun _ hnz' => by simp [nd.NO_NEIGHBOUR6] at hnz'⟩
                · simp only [decide_eq_false hel, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hnt; subst hnt
                  rw [hn_get, Option.some.injEq] at hnb; subst hnb
                  exact ⟨haddr_ne, fun _ _ hbf => by rw [hfl] at hbf; cases hbf⟩
          refine ih x1 hcp1 pl1 (by omega) (by omega) ?_ ?_ y (hx1_now ▸ hy)
          · intro j hj nb hnb
            by_cases hjp : j = pl.val
            · subst hjp; exact hpl_step nb hnb
            · rw [hx1_oth j (by omega) hjp] at hnb
              have hp := hpre j (by omega) nb hnb
              exact ⟨hp.1, fun hup0 => hx1_now ▸ hp.2 (by omega)⟩
          · intro j hj1 hj2 nb hnb
            rw [hx1_oth j hj2 (by omega)] at hnb
            rw [hx1_now]; exact hpost j (by omega) hj2 nb hnb
        · simp only [decide_eq_false hdl, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, hpl1] at hy
          have haddr_ne : n.address ≠ addr := fun heq => hdl (hpost pl.val (le_refl _) hpl8 n hn_get heq).2
          refine ih x hcp pl1 (by omega) (by omega) ?_ (fun j hj1 hj2 => hpost j (by omega) hj2) y hy
          intro j hj nb hnb
          by_cases hjp : j = pl.val
          · subst hjp; rw [hn_get, Option.some.injEq] at hnb; subst hnb
            exact ⟨haddr_ne, fun _ _ _ => by have : ¬ (n.deadline.val ≤ x.now.val) := hdl; omega⟩
          · exact hpre j (by omega) nb hnb
      | Multicast | Unicast =>
        obtain ⟨hn_live_n, hrc_ip⟩ := hcp.want_ns_live n (List.mem_of_getElem? hn_get) hnz (by rw [hwn]; intro h; cases h)
        have haddr_ne : n.address ≠ addr := fun heq => by
          have := (hpost pl.val (le_refl _) hpl8 n hn_get heq).1; rw [hn_live_n] at this; cases this
        by_cases ha0 : asrc = 0#u128
        · obtain ⟨dl_ns, hdl_ns, hdl_nsv, _⟩ := active_at_val (core.num.U64.saturating_add x.now x.nd.retrans_ms)
          have hdl_ns_val : dl_ns.val = activeAt (x.now.val + x.nd.retrans_ms.val) := by
            rw [hdl_nsv, Library.u64_saturating_add_val]; unfold activeAt; simp only [u64_max_nat]; omega
          obtain ⟨⟨entry, back_mut⟩, hidx_mut, hentry_eq, hback_val⟩ := LinkStationSend.ok_of_spec
            (Slice.index_mut_usize_spec x.nd.cache.to_slice pl (by simp [Slice.length, Array.val_to_slice]; exact hpl8))
          have hentry_n : entry = n := by
            rw [hentry_eq]; simp only [Array.val_to_slice] at hnv ⊢; rw [← hnv]
          let nb1 : nd.Neighbour6 := { n with since := x.now, deadline := dl_ns, sent := core.num.U8.saturating_add n.sent 1#u8, want_ns := .Nothing }
          let c_arr : Std.Array nd.Neighbour6 8#usize := arrayMutBack x.nd.cache (back_mut nb1)
          have hc_val : c_arr.val = x.nd.cache.val.set pl.val nb1 := by
            have hb : (back_mut nb1).val = x.nd.cache.val.set pl.val nb1 := by
              rw [hback_val, slice_set_val, Array.val_to_slice]
            exact (arrayMutBack_val x.nd.cache (back_mut nb1) (by rw [hb, List.length_set, cache_len_8]; rfl)).trans hb
          let x1 : ArrayLink := { x with nd := { x.nd with cache := c_arr } }
          simp only [hnz_b, ↓reduceIte, hwn, Std.bind_ok, hasrc, uncurry_apply_pair,
            ha0, decide_true, array_as_mut_eq,
            hidx_mut, lift, hentry_n] at hy
          rcases hrc_ip with hr | hr <;>
            simp only [hr, Std.bind_ok, uncurry_apply_pair, ↓reduceIte, hdl_ns, hpl1,
              Bool.false_and, Bool.false_eq_true] at hy <;>
          ( have hcp1 : CachePure x1 := by
              obtain ⟨hr1, hr2, hu, ho, hos, hol, hus, hul, hnd, hdl, hwni, hun, hrn⟩ := hcp
              refine ⟨hr1, hr2, hu, ho, hos, hol, hus, hul, ?_, ?_, ?_, hun, hrn⟩
              · intro i j hi hj hij n1 n2 hn1 hn2 h1nz h2nz
                change c_arr.val[i]? = some n1 at hn1; change c_arr.val[j]? = some n2 at hn2
                rw [hc_val] at hn1 hn2
                by_cases hip : i = pl.val
                · subst hip; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hpl8)] at hn1; cases hn1
                  rw [List.getElem?_set_ne hij] at hn2
                  exact hnd pl.val j hpl8 hj hij n n2 hn_get hn2 hnz h2nz
                · by_cases hjp : j = pl.val
                  · subst hjp; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hpl8)] at hn2; cases hn2
                    rw [List.getElem?_set_ne (Ne.symm hip)] at hn1
                    exact hnd i pl.val hi hpl8 hij n1 n hn1 hn_get h1nz hnz
                  · rw [List.getElem?_set_ne (Ne.symm hip)] at hn1; rw [List.getElem?_set_ne (Ne.symm hjp)] at hn2
                    exact hnd i j hi hj hij n1 n2 hn1 hn2 h1nz h2nz
              · intro nb hnb hnbz hnb_live hnbw; change nb ∈ c_arr.val at hnb; rw [hc_val] at hnb
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                by_cases hjp : j = pl.val
                · subst hjp; rw [List.getElem_set_self]; unfold cacheDeadline
                  simp only [nb1, hr, hdl_ns_val]; rfl
                · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz hnb_live hnbw ⊢
                  exact hdl _ (List.getElem_mem (by simpa using hj)) hnbz hnb_live hnbw
              · intro nb hnb hnbz hnbw; change nb ∈ c_arr.val at hnb; rw [hc_val] at hnb
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                by_cases hjp : j = pl.val
                · subst hjp; rw [List.getElem_set_self] at hnbw; exact absurd rfl hnbw
                · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz hnbw ⊢
                  exact hwni _ (List.getElem_mem (by simpa using hj)) hnbz hnbw
            refine ih x1 hcp1 pl1 (by omega) (by omega) ?_ ?_ y (by simpa [x1, c_arr, nb1] using hy)
            · intro j hj nb hnb
              change c_arr.val[j]? = some nb at hnb; rw [hc_val] at hnb
              by_cases hjp : j = pl.val
              · subst hjp; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hpl8), Option.some.injEq] at hnb; subst hnb
                exact ⟨haddr_ne, fun _ _ hbf => by simp [nb1, hn_live_n] at hbf⟩
              · rw [List.getElem?_set_ne (Ne.symm hjp)] at hnb
                exact hpre j (by omega) nb hnb
            · intro j hj1 hj2 nb hnb
              change c_arr.val[j]? = some nb at hnb; rw [hc_val, List.getElem?_set_ne (by omega)] at hnb
              exact hpost j (by omega) hj2 nb hnb )
        · simp only [hnz_b, ↓reduceIte, hwn, Std.bind_ok, hasrc, uncurry_apply_pair,
            decide_eq_false ha0, Bool.and_false, Bool.false_and,
            Bool.false_eq_true, hpl1] at hy
          refine ih x hcp pl1 (by omega) (by omega) ?_ (fun j hj1 hj2 => hpost j (by omega) hj2) y hy
          intro j hj nb hnb
          by_cases hjp : j = pl.val
          · subst hjp; rw [hn_get, Option.some.injEq] at hnb; subst hnb
            exact ⟨haddr_ne, fun _ _ hbf => by rw [hn_live_n] at hbf; cases hbf⟩
          · exact hpre j (by omega) nb hnb
    · have hnz_eq : n.address = 0#u128 := Classical.not_not.mp hnz
      have hnz_f : (n.address != 0#u128) = false := by simp [hnz_eq]
      simp only [hnz_f, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, hpl1] at hy
      refine ih x hcp pl1 (by omega) (by omega) ?_ (fun j hj1 hj2 => hpost j (by omega) hj2) y hy
      intro j hj nb hnb
      by_cases hjp : j = pl.val
      · subst hjp; rw [hn_get, Option.some.injEq] at hnb; subst hnb
        exact ⟨hnz_eq ▸ Ne.symm h0, fun _ hnz' => absurd hnz_eq hnz'⟩
      · exact hpre j (by omega) nb hnb

end LinkLayerNdBridge
