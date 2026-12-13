import LinkLayer.Effect.Prepare
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Request
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.Nd.Bridge.Base.CleanAt
import LinkLayer.Lemmas.Nd.Bridge.Results
import LinkLayer.Lemmas.Nd.Bridge.Base.LiveRow
import LinkLayer.Lemmas.Nd.Bridge.Base.NdRecvDeps
import LinkLayer.Lemmas.Nd.Bridge.Base.Quiescent
import LinkLayer.Lemmas.Nd.Bridge.Ops.Apply6
import LinkLayer.Lemmas.Nd.Bridge.Ops.PruneOwed
import LinkLayer.Lemmas.Nd.Bridge.Ops.Request
import LinkLayer.Lemmas.Nd.Bridge.Ops.Timers
import LinkLayer.Lemmas.Nd.Core.Apply6
import LinkLayer.Lemmas.Nd.Core.Apply6Repair
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.NeighbourTimer
import LinkLayer.Lemmas.Nd.Core.NextDue
import LinkLayer.Lemmas.Nd.Core.Query
import LinkLayer.Lemmas.Nd.Core.Router
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Lemmas.Nd.Core.WithDest
import LinkLayer.Lemmas.Nd.HostRfc
import LinkLayer.Lemmas.Nd.Recv.Deps
import LinkLayer.Lemmas.Nd.Recv.SilentAt
import LinkLayer.Lemmas.Nd.Wire.Header
import LinkLayer.Lemmas.StationSend
import LinkLayer.Effect.Nd.NoActions
import LinkLayer.Effect.Nd.NudStep

/-! # ND Bridge: `resolve6` with a stale row that would fill the active set

The first case of `resolve6_top_spec`'s `stale_fill`: with
`stale_would_fill_active s (.V6 a) = ok true`, seven active rows and no
active or tentative work before, `resolve6` leaves some.
-/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerReceive LinkLayerArp LinkLayerNdWire LinkLayerNdCore
open LinkLayerNdRecv LinkLayerProgress

set_option autoImplicit false

namespace LinkLayerNdBridge

theorem resolve6_stale_fill_active {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (addr : U128) (s' : ArrayLink) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State)
    (resolve6_post : Resolve6SpecPost c s q addr s' es q') (hres : discovery.Link.resolve6 Mem s s.now addr = ok s')
    (hnow' : s'.now = s.now) (inv' : StateInv c s' q')
    (a : Std.Array U8 16#usize) (haddr_eq : addr = core.num.U128.from_be_bytes a)
    (hguard :
      (∃ (s₀ : ArrayLink), linkLayer.prepare s₀ s.now = ok (none, s)) ∨
        Link.stale_would_fill_active Mem s' (fictionet_core.addresses.Address.V6 a) = ok true ∧
            activeCount ↑s'.nd.cache = 7 ∨
          Link.destination Mem s' (fictionet_core.addresses.Address.V6 a) = ok none)
    (hresolve_pres : HasActiveOrTentative s → HasActiveOrTentative s')
    (hstale : Link.stale_would_fill_active Mem s (fictionet_core.addresses.Address.V6 a) = ok true)
    (hac7 : activeCount ↑s.nd.cache = 7) (h1 : addr ≠ 1#u128) (hhat0 : ¬HasActiveOrTentative s) :
    HasActiveOrTentative s' := by
  have ha16 : a.val.length = 16 := a.property
  have hstale_info : a.val[0]'(by omega) ≠ 255#u8 ∧ addr ≠ 0#u128 ∧ addr.val / 2 ^ 120 ≠ 0xff ∧
      ∃ k < 8, ∃ nb, s.nd.cache.val[k]? = some nb ∧ nb.address = addr ∧ nb.failed = false ∧
        (nb.entry.reach = .Stale ∨ nb.entry.reach = .Reachable) := by
    unfold Link.stale_would_fill_active at hstale
    obtain ⟨b0, hb0, hstale⟩ := result_bind_eq_ok hstale
    have hb0_eq : b0 = a.val[0]'(by omega) := by
      obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec (Array.index_usize_spec a 0#usize (by scalar_tac))
      rw [hr, ok.injEq] at hb0; subst hb0; simpa using hrv
    subst hb0_eq
    by_cases h255 : a.val[0]'(by omega) = 255#u8
    · rw [ite_eq_left h255, ok.injEq] at hstale; cases hstale
    · rw [ite_eq_right h255] at hstale
      simp only [lift, Std.bind_ok, ← haddr_eq] at hstale
      obtain ⟨oe, hoe, hoe_spec⟩ := entry_spec s.nd addr
      rw [hoe, Std.bind_ok] at hstale
      cases oe with
      | none => simp only [ok.injEq] at hstale; cases hstale
      | some en =>
        have hreach_st : en.reach = .Stale ∨ en.reach = .Reachable := by
          cases hr : en.reach <;> simp only [hr, Std.bind_ok] at hstale
          all_goals
            obtain ⟨_, -, hstale⟩ := result_bind_eq_ok hstale
            obtain ⟨_, -, hstale⟩ := result_bind_eq_ok hstale
            obtain ⟨_, -, hstale⟩ := result_bind_eq_ok hstale
            try (simp only [Bool.false_and, ok.injEq] at hstale; cases hstale)
          · exact Or.inr rfl
          · exact Or.inl rfl
        have hfind := hoe_spec
        cases hfn : s.nd.cache.val.find? (fun nb => nb.address != 0#u128 && decide (ip6Of nb.address = ip6Of addr)) with
        | none => rw [hfn] at hfind; simp at hfind
        | some nb =>
          rw [hfn] at hfind; simp only [Option.bind_some] at hfind
          have hnb_live : nb.failed = false := by
            cases hfl : nb.failed
            · rfl
            · rw [hfl] at hfind; simp at hfind
          simp only [hnb_live, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hfind
          have hnb_mem := List.mem_of_find?_eq_some hfn
          have hnb_p := List.find?_some hfn
          simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hnb_p
          have hnb_a : nb.address = addr := ip6Of_inj hnb_p.2
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hnb_mem
          have hk8 : k < 8 := by rw [cache_len_8] at hk; exact hk
          have hm : addr.val / 2 ^ 120 ≠ 0xff := by
            intro hff
            have hbyte0 : addr.val / 2 ^ 120 = (a.val[0]'(by omega)).val := by
              rw [haddr_eq]
              have hget := LinkNdHostRfc.addr_get (core.num.U128.from_be_bytes a).val 0 (by decide)
              have hfb := LinkLayerNdWire.from_be_bytes_get a 0 (by decide)
              have hpow : (256 : Nat) ^ 15 = 2 ^ 120 := by decide
              have hlt : (core.num.U128.from_be_bytes a).val / 2 ^ 120 < 256 := by
                have := (core.num.U128.from_be_bytes a).hBounds; simp [UScalarTy.numBits] at this; omega
              have hv1 : ((ip6Of (core.num.U128.from_be_bytes a))[0]).toNat = (core.num.U128.from_be_bytes a).val / 2 ^ 120 := by
                have : (ip6Of (core.num.U128.from_be_bytes a))[0] = _root_.Link.ofWire (Wire.byte ((core.num.U128.from_be_bytes a).val / 2 ^ 120)) := by
                  simpa [ip6Of, bytes16, hpow] using hget
                rw [this]; exact (Wire.byte_val _).trans (Nat.mod_eq_of_lt hlt)
              have hv2 : ((ip6Of (core.num.U128.from_be_bytes a))[0]).toNat = (a.val[0]'(by omega)).val := by
                rw [hfb]; rfl
              omega
            exact h255 (UScalar.eq_of_val_eq (by rw [← hbyte0, hff]; rfl))
          exact ⟨h255, hnb_a ▸ hnb_p.1, hm, k, hk8, _, List.getElem?_eq_getElem hk, hnb_a, hnb_live, hfind ▸ hreach_st⟩
  obtain ⟨ha0_ne255, h0, hm, k_st, hk_st8, nb_st, hnb_st_get, hnb_st_a, hnb_st_live, hnb_st_r⟩ := hstale_info
  -- Since `activeCount s = 7 > 0` and `¬ HasActiveOrTentative s`, we MUST have `s.due ≤ s.now`!
  have hdue : s.due ≤ s.now := by
    by_contra hnot
    have hac_pos : 0 < activeCount s.nd.cache.val := by omega
    unfold activeCount at hac_pos
    obtain ⟨nb, hnb_mem, hpred⟩ := List.countP_pos_iff.mp hac_pos
    simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hpred
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb_mem
    have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
    have hnz : (s.nd.cache.val[j]'hj).address ≠ 0#u128 := hpred.1.1
    have hnf : (s.nd.cache.val[j]'hj).failed = false := hpred.1.2
    apply hhat0; right; left
    refine ⟨j, hj8, _, List.getElem?_eq_getElem hj, hnz, Or.inr ⟨hnf, ?_⟩⟩
    cases hrc : (s.nd.cache.val[j]'hj).entry.reach <;> simp [hrc] at hpred
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · right; right; refine ⟨rfl, ?_⟩
      by_cases hwn : (s.nd.cache.val[j]'hj).want_ns = .Nothing
      · right; right
        have hdb := (inv.due_bound.2.2.1 _ hnb_mem hnz).1
        have hdl := (inv.cache_fields _ hnb_mem hnz).deadline_eq hnf
        have hlt_now : s.now.val < s.due.val := by have : ¬ (s.due.val ≤ s.now.val) := hnot; omega
        rw [hdl] at hdb; unfold cacheDeadline at hdb
        simp only [hwn, hrc] at hdb; unfold activeAt at hdb; omega
      · left; exact hwn
  rcases hguard with ⟨s₀, hprep₀⟩ | hguard_s'
  · -- Branch 1: `prepare s₀ s.now = ok (none, s)` contradicts `activeCount s = 7` + 1 `.Stale` + `¬ HasActiveOrTentative s`!
    exfalso
    have hret_pos : 0 < s.nd.retrans_ms.val := (cachePure_of_stateInv inv).retrans_pos
    have hp := prepare_none_no_all_expired_probes hprep₀ hdue hret_pos
    have hno_inc : ¬ HasInc s.nd.cache := by
      rintro ⟨j, hj8, nb, hnb, hnz, hnf, hinc⟩
      exact hhat0 (Or.inr (Or.inl ⟨j, hj8, nb, hnb, hnz, Or.inr ⟨hnf, Or.inl hinc⟩⟩))
    have hno_hole : ¬ HasHole s.nd.cache := by
      rintro ⟨j_h, hj_h8, nb_h, hnb_h, hzh⟩
      -- Counting: 7 active slots + 1 `.Stale` slot (`k_st`) + 1 hole (`j_h`) = 9 > 8!
      have hact_le : activeCount s.nd.cache.val ≤ 6 := by
        have hlen8 : s.nd.cache.val.length = 8 := cache_len_8 s.nd
        have hne_hk : j_h ≠ k_st := by
          intro heq; subst heq; rw [hnb_st_get, Option.some.injEq] at hnb_h; subst hnb_h
          exact h0 (hnb_st_a.symm.trans hzh)
        have hcp1 : ∀ (ys : List nd.Neighbour6) (p : nd.Neighbour6 → Bool) (k : Nat),
            k < ys.length → (∀ y, ys[k]? = some y → p y = false) → ys.countP p + 1 ≤ ys.length := by
          intro ys p; induction ys with
          | nil => intro _ h; simp at h
          | cons hd tl iha =>
            intro k hk hpk; cases k with
            | zero =>
              have h0 : p hd = false := hpk hd rfl
              have hle := List.countP_le_length (p := p) (l := tl)
              rw [List.countP_cons, h0]; simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
            | succ k' =>
              have hih := iha k' (by simp at hk; omega) (fun y hy => hpk y hy)
              rw [List.countP_cons, List.length_cons]; split_ifs <;> omega
        have hcp_sum : ∀ (l : List nd.Neighbour6) (p : nd.Neighbour6 → Bool) (i1 i2 : Nat),
            i1 < l.length → i2 < l.length → i1 ≠ i2 →
            (∀ x, l[i1]? = some x → p x = false) →
            (∀ x, l[i2]? = some x → p x = false) →
            l.countP p + 2 ≤ l.length := by
          intro l p
          induction l with
          | nil => intro _ _ h1; simp at h1
          | cons x xs ih =>
            intro i1 i2 h1 h2 hne hp1 hp2
            cases i1 with
            | zero =>
              cases i2 with
              | zero => exact absurd rfl hne
              | succ i2' =>
                have hpx : p x = false := hp1 x rfl
                have h1_xs := hcp1 xs p i2' (by simp at h2; omega) (fun y hy => hp2 y hy)
                rw [List.countP_cons, hpx, List.length_cons]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
            | succ i1' =>
              cases i2 with
              | zero =>
                have hpx : p x = false := hp2 x rfl
                have h1_xs := hcp1 xs p i1' (by simp at h1; omega) (fun y hy => hp1 y hy)
                rw [List.countP_cons, hpx, List.length_cons]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
              | succ i2' =>
                have hih := ih i1' i2' (by simp at h1; omega) (by simp at h2; omega) (by omega)
                  (fun y hy => hp1 y hy) (fun y hy => hp2 y hy)
                rw [List.countP_cons, List.length_cons]; split_ifs <;> omega
        unfold activeCount
        have hle8 : s.nd.cache.val.countP
            (fun n => n.address != 0#u128 && !n.failed && match n.entry.reach with | .Incomplete | .Delay | .Probe => true | _ => false) + 2 ≤
            s.nd.cache.val.length :=
          hcp_sum s.nd.cache.val _ j_h k_st (by omega) (by omega) hne_hk
            (fun x hx => by rw [hnb_h, Option.some.injEq] at hx; subst hx; simp [hzh])
            (fun x hx => by
              rw [hnb_st_get, Option.some.injEq] at hx; subst hx
              rcases hnb_st_r with h | h <;> simp [h])
        have hle6 : s.nd.cache.val.countP
            (fun n => n.address != 0#u128 && !n.failed && match n.entry.reach with | .Incomplete | .Delay | .Probe => true | _ => false) ≤ 6 := by
          omega
        exact hle6
      omega
    rcases hp with hhole | hinc | hall_ok
    · exact hno_hole hhole
    · exact hno_inc hinc
    · have hac_pos : 0 < activeCount s.nd.cache.val := by omega
      unfold activeCount at hac_pos
      obtain ⟨nb, hnb_mem, hpred⟩ := List.countP_pos_iff.mp hac_pos
      simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hpred
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb_mem
      have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
      have hnz : (s.nd.cache.val[j]'hj).address ≠ 0#u128 := hpred.1.1
      have hnf : (s.nd.cache.val[j]'hj).failed = false := hpred.1.2
      apply hhat0; right; left
      refine ⟨j, hj8, _, List.getElem?_eq_getElem hj, hnz, Or.inr ⟨hnf, ?_⟩⟩
      cases hrc : (s.nd.cache.val[j]'hj).entry.reach <;> simp [hrc] at hpred
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · right; right; refine ⟨rfl, ?_⟩
        by_cases hwn : (s.nd.cache.val[j]'hj).want_ns = .Nothing
        · by_cases hdl : (s.nd.cache.val[j]'hj).deadline ≤ s.now
          · exact Or.inr (hall_ok j hj8 _ (List.getElem?_eq_getElem hj) hnz hnf hrc hwn hdl)
          · right; right
            have hdl_eq := (inv.cache_fields _ hnb_mem hnz).deadline_eq hnf
            have hgt : s.now.val < (s.nd.cache.val[j]'hj).deadline.val := by have : ¬ ((s.nd.cache.val[j]'hj).deadline.val ≤ s.now.val) := hdl; omega
            rw [hdl_eq] at hgt; unfold cacheDeadline at hgt
            simp only [hwn, hrc] at hgt; unfold activeAt at hgt; omega
        · left; exact hwn
  · -- Branch 2 or 3: unfold `resolve6` (`timers` -> `s1`, then `resolve6_now` -> `s'`)!
    have hcond_f : (((decide (addr = 0#u128) || decide (addr = 1#u128)) || decide (addr.val / 2 ^ 120 = 0xff))) = false := by
      rw [decide_eq_false h0, decide_eq_false h1, decide_eq_false hm]; rfl
    have hres_u := hres
    have hdis_f : Link.ipv6_disabled Mem s = ok false := by
      unfold Link.ipv6_disabled
      have h1280 : 1280 ≤ s.device_mtu.val := Nat.le_trans inv.mtu_bounds.1 inv.mtu_bounds.2
      have : ¬ (s.device_mtu < nd.MIN_LINK_MTU) := by
        intro hlt; have : s.device_mtu.val < nd.MIN_LINK_MTU.val := hlt; simp [nd.MIN_LINK_MTU] at this; omega
      simp [this]
    unfold discovery.Link.resolve6 at hres_u
    simp only [hdis_f, Std.bind_ok, Bool.false_or, (is_multicast_spec addr).1, hcond_f, Bool.false_eq_true, ↓reduceIte] at hres_u
    obtain ⟨s1, _, q1, timers_quiescent_full_post⟩ :=
      timers_quiescent_full inv hdue
    have htim := timers_quiescent_full_post.run
    have hs1_now := timers_quiescent_full_post.now_eq
    have inv1 := timers_quiescent_full_post.inv
    have hq1 := timers_quiescent_full_post.quiescent
    rw [ite_eq_left hdue, htim, Std.bind_ok] at hres_u
    have hrn1 : discovery.Link.resolve6_now Mem s1 s1.now addr = ok s' := hs1_now ▸ hres_u
    by_cases hhat1 : HasActiveOrTentative s1
    · exact resolve6_now_preserves_hasActiveOrTentative inv1 addr hrn1 hhat1
    · -- `¬ HasActiveOrTentative s1` + `TimersQuiescentFull s1` -> `activeCount s1 = 0`!
      have hac1_zero : activeCount s1.nd.cache.val = 0 := by
        by_contra hpos
        have hac_pos : 0 < activeCount s1.nd.cache.val := by omega
        unfold activeCount at hac_pos
        obtain ⟨nb, hnb_mem, hpred⟩ := List.countP_pos_iff.mp hac_pos
        simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hpred
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb_mem
        have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
        have hnz : (s1.nd.cache.val[j]'hj).address ≠ 0#u128 := hpred.1.1
        have hnf : (s1.nd.cache.val[j]'hj).failed = false := hpred.1.2
        have hq := hq1
        apply hhat1; right; left
        refine ⟨j, hj8, _, List.getElem?_eq_getElem hj, hnz, Or.inr ⟨hnf, ?_⟩⟩
        cases hrc : (s1.nd.cache.val[j]'hj).entry.reach <;> simp [hrc] at hpred
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · right; right; refine ⟨rfl, ?_⟩
          by_cases hwn : (s1.nd.cache.val[j]'hj).want_ns = .Nothing
          · right; right; exact (hq.2.1 _ hnb_mem hnz hnf hwn).2.2 (Or.inr hrc)
          · left; exact hwn
      -- `nb_st` (live `.Stale`/`.Reachable` for `addr`) is STILL at slot `k_st` in `s1`!
      obtain ⟨nb_st1, timers_preserves_inactive_post⟩ :=
        timers_preserves_inactive inv htim hk_st8 hnb_st_get hnb_st_live hnb_st_r
      have hs1_st := timers_preserves_inactive_post.slot
      have hnb_st1_a0 := timers_preserves_inactive_post.address_eq
      have hnb_st1_live := timers_preserves_inactive_post.failed_eq
      have hnb_st1_r := timers_preserves_inactive_post.reach
      have hnb_st1_a : nb_st1.address = addr := hnb_st1_a0.trans hnb_st_a
      -- Now analyze `resolve6_now Mem s1 s1.now addr = ok s'`!
      have hrn_p := resolve6_now_eq_or_hole_inc hrn1
      rcases hrn_p.2.2.2 with ⟨hc_eq, _⟩ | hhole_s' | hinc_s'
      · -- `s'.nd.cache = s1.nd.cache`: contradicts BOTH Branch 2 (`activeCount s' = 7`) and Branch 3 (`destination s' = none`)!
        exfalso
        rcases hguard_s' with ⟨_, hac7'⟩ | hdest_none'
        · rw [hc_eq] at hac7'; omega
        · obtain ⟨om, hom, -, hne255⟩ := LinkLayerNdWire.destination_v6_spec s' a (Nat.le_trans inv'.mtu_bounds.1 inv'.mtu_bounds.2)
          rw [hdest_none', ok.injEq] at hom; subst hom
          have hres_none' : nd.Nd.resolved Mem s'.nd addr = ok none := by
            have := hne255 ha0_ne255; rw [haddr_eq, ← this]; exact hdest_none'
          obtain ⟨r, hr, hrf⟩ := LinkLayerNdCore.resolved_spec s'.nd addr
          rw [hres_none', ok.injEq] at hr; subst hr
          have hnb_mem' : nb_st1 ∈ s'.nd.cache.val := List.mem_of_getElem? (hc_eq ▸ hs1_st)
          have hfind_some : (s'.nd.cache.val.find? (fun x => x.address != 0#u128 && decide (ip6Of x.address = ip6Of addr))).isSome = true := by
            rw [List.find?_isSome]; exact ⟨nb_st1, hnb_mem', by rw [bne_iff_ne.mpr (hnb_st1_a ▸ h0), decide_eq_true (congrArg ip6Of hnb_st1_a)]; rfl⟩
          cases hfn : s'.nd.cache.val.find? (fun x => x.address != 0#u128 && decide (ip6Of x.address = ip6Of addr)) with
          | none => rw [hfn] at hfind_some; cases hfind_some
          | some x =>
            rw [hfn] at hrf; simp only [Option.bind_some] at hrf
            have hx_mem := List.mem_of_find?_eq_some hfn
            have hx_p := List.find?_some hfn
            simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hx_p
            have hx_a : x.address = addr := ip6Of_inj hx_p.2
            obtain ⟨jx, hjx, rfl⟩ := List.getElem_of_mem hx_mem
            have hjx8 : jx < 8 := by rw [cache_len_8] at hjx; exact hjx
            have hjx_eq : jx = k_st := by
              by_contra hne
              exact inv1.cache_nodup jx k_st hjx8 hk_st8 hne _ nb_st1
                (hc_eq ▸ List.getElem?_eq_getElem hjx) hs1_st hx_p.1 (hnb_st1_a ▸ h0) (hx_a.trans hnb_st1_a.symm)
            subst hjx_eq
            have hge : s1.nd.cache.val[jx]? = some (s'.nd.cache.val[jx]'hjx) := by
              rw [← hc_eq]; exact List.getElem?_eq_getElem hjx
            rw [hs1_st, Option.some.injEq] at hge
            rw [← hge, hnb_st1_live] at hrf
            rcases hnb_st1_r with hrc | hrc <;> simp [hrc] at hrf
      · -- `HasHole s'.nd.cache`: in `resolve6_now`, `pl < 8` eviction branch reaches `apply6` inserting `.Incomplete`!
        unfold discovery.Link.resolve6_now at hrn1
        simp only [(is_multicast_spec addr).1, Std.bind_ok, hcond_f, Bool.false_eq_true, ↓reduceIte] at hrn1
        obtain ⟨pl, place_post⟩ := place_spec s1.nd addr
        have hpl := place_post.run
        have hpl_le := place_post.idx_le
        have hpl_lt := place_post.found
        have hpl_ge := place_post.no_dup
        have hpl8 : pl < 8#usize := by
          by_contra hge
          have hpl_eq8 : pl.val = 8 := by have : ¬ (pl.val < 8) := hge; omega
          exact hpl_ge h0 k_st (by omega) nb_st1 hs1_st hnb_st1_a
        rw [hpl, Std.bind_ok, cache_len_eq, Std.bind_ok, ite_eq_left hpl8] at hrn1
        obtain ⟨en0, hen0, -⟩ := LinkStationSend.ok_of_spec
          (Slice.index_usize_spec s1.nd.cache.to_slice pl (by simp [Slice.length, Array.val_to_slice]; exact hpl8))
        obtain ⟨ac, hac_eq, hacv⟩ := active_count_spec s1.nd
        have hac0 : ac.val = 0 := by rw [hacv.1, hac1_zero]
        obtain ⟨ac1, hac1, hac1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := ac) (y := 1#usize) (usize_add1_bound (by omega)))
        have hac1e : ac1.val = ac.val + 1 := by simpa using hac1v
        have hlt8 : ac1 < 8#usize := by show ac1.val < (8#usize).val; have : (8#usize).val = 8 := rfl; omega
        simp only [array_as_ref_eq, Std.bind_ok, hen0, hac_eq, hac1, cache_len_eq] at hrn1
        have hnot_eq : s' ≠ s1 := by
          intro heq; subst s'
          rcases hguard_s' with ⟨_, hac7'⟩ | hdest_none'
          · omega
          · obtain ⟨om, hom, -, hne255⟩ := LinkLayerNdWire.destination_v6_spec s1 a (Nat.le_trans inv1.mtu_bounds.1 inv1.mtu_bounds.2)
            rw [hdest_none', ok.injEq] at hom; subst hom
            have hres_none' : nd.Nd.resolved Mem s1.nd addr = ok none := by
              have := hne255 ha0_ne255; rw [haddr_eq, ← this]; exact hdest_none'
            obtain ⟨r, hr, hrf⟩ := LinkLayerNdCore.resolved_spec s1.nd addr
            rw [hres_none', ok.injEq] at hr; subst hr
            have hnb_mem' : nb_st1 ∈ s1.nd.cache.val := List.mem_of_getElem? hs1_st
            have hfind_some : (s1.nd.cache.val.find? (fun x => x.address != 0#u128 && decide (ip6Of x.address = ip6Of addr))).isSome = true := by
              rw [List.find?_isSome]; exact ⟨nb_st1, hnb_mem', by rw [bne_iff_ne.mpr (hnb_st1_a ▸ h0), decide_eq_true (congrArg ip6Of hnb_st1_a)]; rfl⟩
            cases hfn : s1.nd.cache.val.find? (fun x => x.address != 0#u128 && decide (ip6Of x.address = ip6Of addr)) with
            | none => rw [hfn] at hfind_some; cases hfind_some
            | some x =>
              rw [hfn] at hrf; simp only [Option.bind_some] at hrf
              have hx_mem := List.mem_of_find?_eq_some hfn
              have hx_p := List.find?_some hfn
              simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hx_p
              have hx_a : x.address = addr := ip6Of_inj hx_p.2
              obtain ⟨jx, hjx, rfl⟩ := List.getElem_of_mem hx_mem
              have hjx8 : jx < 8 := by rw [cache_len_8] at hjx; exact hjx
              have hjx_eq : jx = k_st := by
                by_contra hne
                exact inv1.cache_nodup jx k_st hjx8 hk_st8 hne _ nb_st1
                  (List.getElem?_eq_getElem hjx) hs1_st hx_p.1 (hnb_st1_a ▸ h0) (hx_a.trans hnb_st1_a.symm)
              subst hjx_eq
              have hge := List.getElem?_eq_getElem hjx
              rw [hs1_st, Option.some.injEq] at hge
              rw [← hge, hnb_st1_live] at hrf
              rcases hnb_st1_r with hrc | hrc <;> simp [hrc] at hrf
        obtain ⟨b1, -, hrn1⟩ := result_bind_eq_ok hrn1
        by_cases htrig : (((b1 && decide (s1.due = core.num.U64.MAX)) && decide (s1.owed_up_len = 0#usize)) && decide (ac1 < 8#usize)) = true
        · rw [ite_eq_left htrig] at hrn1
          obtain ⟨bcr, -, hrn1⟩ := result_bind_eq_ok hrn1
          cases bcr with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hrn1
            exact absurd hrn1.symm hnot_eq
          | true =>
          simp only [↓reduceIte, note_ns_evicted_spec, Std.bind_ok, array_as_mut_eq, uncurry_apply_pair] at hrn1
          obtain ⟨sl2, hsl2, hsl2v⟩ := LinkStationSend.ok_of_spec
            (Slice.update_spec s1.nd.cache.to_slice pl nd.NO_NEIGHBOUR6
              (by simp [Slice.length, Array.val_to_slice]; exact hpl8))
          rw [hsl2, Std.bind_ok] at hrn1
          let t_arr : Std.Array nd.Neighbour6 8#usize := arrayMutBack s1.nd.cache sl2
          have ht_val : t_arr.val = s1.nd.cache.val.set pl.val nd.NO_NEIGHBOUR6 := by
            have hb' : sl2.val = s1.nd.cache.val.set pl.val nd.NO_NEIGHBOUR6 := by rw [hsl2v, slice_set_val, Array.val_to_slice]
            exact (arrayMutBack_val s1.nd.cache sl2 (by rw [hb', List.length_set, cache_len_8]; rfl)).trans hb'
          let nd_ev : ArrayNd := { s1.nd with ns_unheld := whenMax s1.nd.ns_unheld en0.ns_spaced_from }
          let nd_t : ArrayNd := { nd_ev with cache := t_arr }
          have ht_ac0 : activeCount t_arr.val = 0 := by
            by_contra hpos
            have hp : 0 < activeCount t_arr.val := by omega
            unfold activeCount at hp
            obtain ⟨x, hx_mem, hxp⟩ := List.countP_pos_iff.mp hp
            rw [ht_val] at hx_mem
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx_mem
            by_cases hjp : j = pl.val
            · subst hjp; rw [List.getElem_set_self] at hxp; simp [nd.NO_NEIGHBOUR6] at hxp
            · rw [List.getElem_set_ne (Ne.symm hjp)] at hxp
              have hpos1 : 0 < activeCount s1.nd.cache.val :=
                List.countP_pos_iff.mpr ⟨_, List.getElem_mem (by simpa using hj), hxp⟩
              omega
          obtain ⟨ac', hac'_eq, hac'v⟩ := active_count_spec nd_t
          have hac'0 : ac'.val = 0 := by rw [hac'v.1]; exact ht_ac0
          obtain ⟨ac1', hac1', hac1'v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := ac') (y := 1#usize) (usize_add1_bound (by omega)))
          have hac1'e : ac1'.val = ac'.val + 1 := by simpa using hac1'v
          have hnot_ge : ¬ (ac1' ≥ 8#usize) := by intro h; have h8 : (8#usize).val = 8 := rfl; have : 8 ≤ ac1'.val := h; omega
          let s_t : ArrayLink := { s1 with nd := nd_t }
          obtain ⟨v', victim_post⟩ := victim_spec nd_t (apply6ClaimVal s_t addr .Multicast)
          have hv' := victim_post.run
          have hv'_ne := victim_post.full
          have hv'_ne8 : v' ≠ 8#usize := by
            intro hv8
            have hpl_mem : nd.NO_NEIGHBOUR6 ∈ nd_t.cache.val := by
              change nd.NO_NEIGHBOUR6 ∈ t_arr.val; rw [ht_val]
              exact List.mem_of_getElem? (List.getElem?_set_self (by rw [cache_len_8]; exact hpl8))
            exact (hv'_ne (by rw [hv8]; rfl) nd.NO_NEIGHBOUR6 hpl_mem).1 (by simp [nd.NO_NEIGHBOUR6])
          rw [is_router_spec, Std.bind_ok] at hrn1
          let b2 : Bool := decide (addr ≠ 0#u128 ∧ ∃ r ∈ nd_t.routers.val, r.address = addr)
          obtain ⟨ac_r, hac_r, hrn1⟩ := result_bind_eq_ok hrn1
          have hac_eq_r : ac_r = ac' := by
            rw [← ok.injEq, ← hac_r, ← hac'_eq]
          subst hac_eq_r
          obtain ⟨ac1_r, hac1_r, hrn1⟩ := result_bind_eq_ok hrn1
          rw [hac1', ok.injEq] at hac1_r; subst hac1_r
          rw [ite_eq_right (by intro h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact hnot_ge h.2)] at hrn1
          rw [claim_of_spec s_t addr .Multicast, Std.bind_ok] at hrn1
          obtain ⟨v_r, hv_r, hrn1⟩ := result_bind_eq_ok hrn1
          have hv_eq_r : v_r = v' := by rw [← ok.injEq, ← hv_r, ← hv']
          subst hv_eq_r
          rw [ite_eq_right hv'_ne8] at hrn1
          let rtr : nd.IsRouter := if b2 then .Yes else .No
          have hrtr_eq : (if b2 = true then ok nd.IsRouter.Yes else ok nd.IsRouter.No) = ok rtr := by
            dsimp only [rtr]; cases b2 <;> rfl
          rw [hrtr_eq, Std.bind_ok] at hrn1
          have hnud : nd.nud_step none (nd.Event.Send rtr) =
              ok (some { reach := .Incomplete, link := Std.Array.repeat 6#usize 0#u8, router := rtr }, { nd.NO_ACTIONS with solicit := .Multicast }) := by
            exact LinkEffect.nud_step_none_send rtr
          rw [hnud, Std.bind_ok] at hrn1
          change discovery.Link.apply6 Mem s_t s1.now addr
            (some { reach := .Incomplete, link := Std.Array.repeat 6#usize 0#u8, router := rtr })
            { nd.NO_ACTIONS with solicit := .Multicast } discovery.Confirmed.No = ok s' at hrn1
          obtain ⟨-, -, -, hres_a⟩ := apply6_some_inc_makes_inc h0 rfl (by simp [LinkEffect.no_actions_eq]) (by simp [LinkEffect.no_actions_eq]) hrn1
          rcases hres_a with ⟨_, _, hvac⟩ | ⟨j, hj8, nb, hnb, hnz, hnf, hinc⟩
          · exact absurd (hvac v_r hv') hv'_ne8
          · exact Or.inr (Or.inl ⟨j, hj8, nb, hnb, hnz, Or.inr ⟨hnf, Or.inl hinc⟩⟩)
        · exfalso; rw [ite_eq_right htrig, ok.injEq] at hrn1; exact hnot_eq hrn1.symm
      · obtain ⟨j, hj8, nb, hnb, hnz, hnf, hinc⟩ := hinc_s'
        exact Or.inr (Or.inl ⟨j, hj8, nb, hnb, hnz, Or.inr ⟨hnf, Or.inl hinc⟩⟩)

end LinkLayerNdBridge
