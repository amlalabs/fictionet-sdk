import LinkLayer.Effect.Discovery.Timers
import LinkLayer.Effect.FailDueArp
import LinkLayer.Effect.Discovery.ExpireAnycastOwed
import LinkLayer.Effect.Discovery.RoutersChanged
import LinkLayer.Effect.RequestHeader
import LinkLayer.Effect.Prepare
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.Nd.Bridge.Base.CachePass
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
import LinkLayer.Effect.Nd.RetransTimeout
import LinkLayer.Effect.Nd.NudStep
import Library
import LinkLayer.Lemmas.U64
import LinkLayer.Effect.Constants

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
      have kept := LinkEffect.routers_changed_frame Mem update
      exact ⟨by rw [kept, dropSpec.frame], by rw [kept, dropSpec.frame], by rw [kept]⟩
    · rw [ok.injEq] at update
      subst next
      exact ⟨rfl, rfl, rfl⟩

private theorem timers_no_expired {x y : ArrayLink} {now : U64}
    (htim : discovery.Link.timers Mem x now = ok y) :
    y.now = x.now ∧ y.nd.retrans_ms = x.nd.retrans_ms ∧
    (0 < x.nd.retrans_ms.val →
      HasHole y.nd.cache ∨ ∀ j < 8, ∀ n, y.nd.cache.val[j]? = some n → NotExpiredProbe now x.nd.retrans_ms n) := by
  obtain ⟨r0, r1, r2, _, hr0, hr1, run2, -, rfl⟩ := LinkEffect.timers_steps Mem htim
  let s0 : ArrayLink := LinkEffect.linkOfRow49 r0
  let s1 : ArrayLink := LinkEffect.linkOfRow r1
  let s2 : ArrayLink := LinkEffect.linkOfRow r2
  have hs0_p := timers_loop0_preserves_cache_now x.nd.own_len.val x s0 now 0#usize (Nat.zero_le _) (by simp) hr0
  have hs1_p := timers_loop1_no_expired 8 s0 s1 now 0#usize (by decide) rfl
    (fun _ => Or.inr (fun j hj => by simp at hj)) hr1
  obtain ⟨cache, retransmit, sameClock⟩ := timers_loop2_keeps_cache_now 2 s1 s2 now 0#usize rfl run2
  refine ⟨sameClock.trans (hs1_p.1.trans hs0_p.2.2),
    retransmit.trans (hs1_p.2.1.trans hs0_p.2.1), fun hret => ?_⟩
  change HasHole s2.nd.cache ∨ ∀ j < 8, ∀ n, s2.nd.cache.val[j]? = some n → NotExpiredProbe now x.nd.retrans_ms n
  rw [cache, ← hs0_p.2.1]
  exact hs1_p.2.2 (hs0_p.2.1 ▸ hret)

private theorem expire_anycast_preserves_nd_now_due {x y : ArrayLink} {now : U64}
    (h : discovery.Link.expire_anycast_owed Mem x now = ok y) :
    y.nd = x.nd ∧ y.now = x.now ∧ y.due = x.due := by
  have kept := LinkEffect.expire_anycast_owed_keeps_parts Mem h
  exact ⟨kept.nd, kept.now, kept.due⟩

private theorem request_header_none_nd_now_due {x y : ArrayLink}
    (h : Link.request_header Mem x = ok (none, y)) :
    y.nd = x.nd ∧ y.now = x.now ∧ y.due = x.due := by
  rcases (LinkEffect.request_header_effect Mem x none y).mp h with ⟨before⟩ | ⟨due, fail, scan⟩
  · exact ⟨rfl, rfl, rfl⟩
  · have kept := LinkEffect.fail_due_arp_keeps_parts Mem fail
    rw [scan.frame]
    exact ⟨kept.nd, kept.now, kept.due⟩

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
  intro m x hcp pl _ hm hpre hpost y hy
  obtain ⟨y', hy', pass⟩ := timers_loop1_pass m hcp pl hm
  have hyEq : y' = y := by
    have eq := Library.ok_inj (hy'.symm.trans hy)
    cases y'; cases y
    simp only [LinkMarkFree.rowOf, Prod.mk.injEq] at eq
    rcases eq with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rfl
  subst hyEq
  refine ⟨fun nb hnb => ?_, fun hup0 nb hnb hnz hfl => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
    have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
    have hget : y'.nd.cache.val[j]? = some (y'.nd.cache.val[j]'hj) := List.getElem?_eq_getElem hj
    by_cases hlt : j < pl.val
    · rw [pass.others j (by omega)] at hget
      exact (hpre j hlt _ hget).1
    · intro hEq
      obtain ⟨row, hrow, haddr, hnotDue⟩ := pass.row_after j _ (by omega) hj8 hget (hEq ▸ h0)
      exact hnotDue (hpost j (by omega) hj8 row hrow (haddr.symm.trans hEq))
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
    have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
    have hget : y'.nd.cache.val[j]? = some (y'.nd.cache.val[j]'hj) := List.getElem?_eq_getElem hj
    by_cases hlt : j < pl.val
    · rw [pass.others j (by omega)] at hget
      have hle := pass.owed_up_len_le
      rw [pass.now_eq]
      exact (hpre j hlt _ hget).2 (by omega) hnz hfl
    · exact pass.failed_no_notice hup0 j _ (by omega) hj8 hget hnz hfl

end LinkLayerNdBridge
