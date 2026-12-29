import LinkLayer.Lemmas.Progress.FirstSolicit
import LinkLayer.Step.DisabledV6Eth.Arrive
import LinkLayer.Effect.Constants


/-! # Disabled Ethernet proof: Prepare -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerTop
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerDisabledV6Eth

variable {lm : _root_.Link.Calls.LinkMemory}

/-- `MeetsRfc.prepare` for `DisabledV6EthRel`. -/
theorem disabled_prepare {c : _root_.Link.Calls.Config} {s : lm.State} {l h} (now : U64)
    (hrel : DisabledV6EthRel c s l h) :
    ∃ o s' es, lm.layer.prepare s now = ok (o, s') ∧
      DisabledV6EthRel c s' (l ++ es) h ∧
      (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
      (∀ hd, o = some hd → hd.len.val ≤ max 60 (14 + c.station.deviceMtu) ∧ hd.len.val ≤ max 60 (14 + c.station.deviceMtu) ∧
        Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
          ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) ∧
        (∀ out : Slice U8, out.length = hd.len.val →
          ∃ s'' out' es', lm.layer.emit s' now out = ok (s'', out') ∧
            out'.length = hd.len.val ∧
            DisabledV6EthRel c s'' (l ++ es ++ es') (h ++ [.down (.unit hd.requested out'.val)]) ∧
            (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock (l ++ es) now) es' ∧
            Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es) es'
              ((_root_.Link.Calls.rfc c).clock (l ++ es) now) ((_root_.Link.Calls.rfc c).clock (l ++ es) now)) ∧
        (∀ f : fictionet_interface_datagrams.SendRefusal,
          ∃ s'' es', lm.layer.unsent s' now f = ok s'' ∧
            DisabledV6EthRel c s'' (l ++ es ++ es') (h ++ [.down (.request hd.requested), .unsent f]) ∧
            (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock (l ++ es) now) es' ∧
            Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es) es'
              ((_root_.Link.Calls.rfc c).clock (l ++ es) now) ((_root_.Link.Calls.rfc c).clock (l ++ es) now)) ∧
        (∃ s'' es', lm.layer.deferred s' now = ok s'' ∧
          Machines.Calls.DeferredThen (_root_.Link.Calls.rfc c) _root_.Link.Calls.linkReading
            (DisabledV6EthRel c) s'' (l ++ es) es' h hd.requested now ∧
          (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock (l ++ es) now) es' ∧
          Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es) es'
            ((_root_.Link.Calls.rfc c).clock (l ++ es) now) ((_root_.Link.Calls.rfc c).clock (l ++ es) now))) ∧
      (o = none →
        Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
          ((_root_.Link.Calls.rfc c).clock l now + 1) ((_root_.Link.Calls.rfc c).clock l now) ∧
        ((∃ s'', lm.takes.pull s' now = ok (.Nothing, s'')) →
          (∀ w : U64, lm.layer.wake s' = ok w → (_root_.Link.Calls.rfc c).clock l now < w.val →
            ¬ (_root_.Link.Calls.rfc c).Due (l ++ es) ((_root_.Link.Calls.rfc c).clock l now)) ∧
          ∀ w : U64, lm.layer.wake s' = ok w → w.val = U64.max →
            (_root_.Link.Calls.rfc c).Recoverable (l ++ es) ((_root_.Link.Calls.rfc c).latest (l ++ es)) →
            (_root_.Link.Calls.rfc c).Finished (l ++ es))) := by
  obtain ⟨q, hrun, hkept, inv⟩ := hrel
  obtain ⟨es_t, q1, hadv, hnow1_val, hle, hlt_max, hrun_t, hsil_t, hclk1, hnd1, hdups1, inv1, -⟩ :=
    disabled_tick inv now
  let now1 : U64 := if callNow now > s.now then callNow now else s.now
  let s1 : lm.State := { s with now := now1 }
  have hclk_eq := disabled_clock_eq_max hrun inv now
  have hnow_le_now1 : min now.val (U64.max - 1) ≤ now1.val := by rw [hnow1_val]; exact le_max_right _ _
  have hnot_due : ¬ (s1.now ≥ s1.due) := by
    change ¬ (now1 ≥ s.due); rw [inv.nd_empty.due_max]
    intro hge
    have hge' : (core.num.U64.MAX).val ≤ now1.val := hge
    have hlt' : now1.val < U64.max := hlt_max
    rw [u64_max_val] at hge'; omega
  have hpr : LinkEffect.PreparePrune lm.mem s1 s1.now s1 := by
    by_cases hpos : s1.owed_len > 0#usize
    · exact .owed hpos (prune_owed_noop hnot_due inv1.shadow.owed_start_lt inv1.shadow.owed_len_le inv1.nd_empty.owed_no_nd)
    · exact .empty hpos
  have hsettle : LinkEffect.PrepareSettle lm.mem s now s1 s1 s1 :=
    { advance := hadv, timers := .early hnot_due, prune := hpr }
  have h60 : MIN_FRAME.val = 60 := by simp [LinkEffect.min_frame_eq]
  by_cases hheld : LinkEffect.deferredAt s1.deferred s1.now = true
  · -- The layer below deferred a frame at the link's time: nothing is offered.
    have hprep : lm.layer.prepare s now = ok (none, s1) :=
      (LinkEffect.prepare_effect lm.mem s now _ s1).mpr (.held hsettle hheld (by
        by_cases hz : s1.owed_len = 0#usize
        · exact .idle hz hnot_due
        · exact .owed hz))
    have hrun1 := runs_append hrun hrun_t
    have hkept1 : Machines.Calls.Kept (_root_.Link.Calls.rfc c) _root_.Link.Calls.linkReading (l ++ es_t) h := by
      simpa using disabled_kept_extend hrun hrun_t hkept (xs := [])
        (by simp [Machines.Calls.tookBelow, List.flatMap_eq_nil_iff]; intro e he; exact (hsil_t e he).1)
        (by simp [Machines.Calls.tookAbove, List.flatMap_eq_nil_iff]; intro e he; exact (hsil_t e he).2.1)
        (by simp [Machines.Calls.ups, List.flatMap_eq_nil_iff]; intro e he; exact (hsil_t e he).2.2.1)
        (by simp [Machines.Calls.downs, List.flatMap_eq_nil_iff]; intro e he; exact (hsil_t e he).2.2.2.1)
    have hrel1 : DisabledV6EthRel c s1 (l ++ es_t) h := ⟨q1, hrun1, hkept1, inv1⟩
    have hat1 : (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es_t :=
      fun e he t' ht' => by
        rw [hclk_eq, ← hnow1_val]
        rcases (hsil_t e he).2.2.2.2 with hnone | hsome
        · rw [hnone] at ht'; cases ht'
        · rw [hsome] at ht'; exact Option.some.inj ht'.symm
    refine ⟨none, s1, es_t, hprep, hrel1, hat1, ?_, ?_⟩
    · intro _ hc; cases hc
    intro _
    refine ⟨disabled_onTime hrun1 inv1 _ _, fun _ => ⟨fun _ _ _ ⟨_, runs', owed⟩ => (by
      have on := ((LinkLayerProgress.runs_agree runs' hrun1).solicitationOwed owed).1
      rw [inv1.q_ipv6_disabled] at on; cases on), fun w hw hw_max _ => ?_⟩⟩
    have hw_eq := LinkEffect.wake_max_plain lm.mem hw hw_max
    unfold LinkEffect.plainWake at hw_eq
    have hup0 : s1.owed_up_len = 0#usize := by
      by_contra hne
      have hpos : s1.owed_up_len > 0#usize := by have : s1.owed_up_len.val ≠ 0 := fun e => hne (UScalar.eq_of_val_eq e); scalar_tac
      simp only [decide_eq_true hpos, Bool.or_true, ↓reduceIte] at hw_eq
      have := u64_max_nat; rw [hw_eq] at hw_max; simp at hw_max; omega
    have h0_1 : s1.owed_len = 0#usize := by
      by_contra hne
      have hpos : s1.owed_len > 0#usize := by have : s1.owed_len.val ≠ 0 := fun e => hne (UScalar.eq_of_val_eq e); scalar_tac
      simp only [decide_eq_true hpos, Bool.true_or, ↓reduceIte] at hw_eq
      have := u64_max_nat; rw [hw_eq] at hw_max; simp at hw_max; omega
    have hq_owed_nil : q1.arp.owed = [] := by
      have hrel_a := inv1.shadow.owed_arp_rel
      rw [show (shadowLink s1).owed_len = 0#usize from h0_1] at hrel_a
      simp [ringElems, owedArps] at hrel_a
      exact hrel_a
    have hq_up_nil : q1.nd.owedUp = [] := by
      change (shadowState q1).nd.owedUp = []
      rw [inv1.shadow.owed_up_eq, show (shadowLink s1).owed_up_len = 0#usize from hup0]
      simp [ringElems]
    exact ⟨q1, hrun1, ⟨⟨hq_owed_nil, inv1.fresh⟩, hq_up_nil, inv1.q_missed_false,
      fun hc => by rw [inv1.q_ipv6_disabled] at hc; cases hc⟩⟩
  have hdef : LinkEffect.deferredAt s1.deferred s1.now = false := by simpa using hheld
  have hdef_of : ∀ {s_p : lm.State} {es_p : List _root_.Link.Calls.Ev}
      (rq : fictionet_interface_frames.Device),
      min now.val (U64.max - 1) ≤ s_p.now.val →
      DisabledV6EthRel c s_p (l ++ es_p) h →
      ∃ s'' es', lm.layer.deferred s_p now = ok s'' ∧
        Machines.Calls.DeferredThen (_root_.Link.Calls.rfc c) _root_.Link.Calls.linkReading
          (DisabledV6EthRel c) s'' (l ++ es_p) es' h rq now ∧
        (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock (l ++ es_p) now) es' ∧
        Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es_p) es'
          ((_root_.Link.Calls.rfc c).clock (l ++ es_p) now) ((_root_.Link.Calls.rfc c).clock (l ++ es_p) now) :=
    fun rq hle hrel' => disabled_deferred rq hle hrel'
  by_cases h0 : s1.owed_len = 0#usize
  · -- No owed replies: check ARP `request_header` on `inv1.shadow`!
    obtain ⟨o, s2_sh, es_rh, q2_sh, post_rh⟩ := request_header_spec inv1.shadow
    let s2 : lm.State := withMtu s.device_mtu s2_sh
    obtain ⟨hrh_real, hd2, hnd2, hdue2, ho2, hos2, hol2⟩ :=
      request_header_withMtu s.device_mtu (shadowLink s1) o s2_sh post_rh.run
    have hs1_eq_rh : withMtu s.device_mtu (shadowLink s1) = s1 := withMtu_self inv1.s_link_mtu
    rw [hs1_eq_rh] at hrh_real
    have hsh_s2 : shadowLink s2 = s2_sh := by
      dsimp only [s2]; rw [shadowLink_withMtu]; have hdm : s2_sh.device_mtu = 1500#u32 := hd2
      dsimp only [shadowLink]; rw [← hdm]; exact withMtu_self (by rw [hdm, hnd2]; rfl)
    have hnow2 : s2.now = s1.now := congrArg (·.now) post_rh.frame
    -- `owed_up` only gains 4-byte `.unreachable` notices from `fail_due_arp`!
    have howedUp_v4 : ∀ u ∈ q2_sh.nd.owedUp.drop q1.nd.owedUp.length,
        ∃ nh silent, u = .unreachable nh silent ∧ nh.length = 4 := by
      cases (LinkEffect.request_header_effect lm.mem (shadowLink s1) o s2_sh).mp post_rh.run with
      | early _ =>
        have : q2_sh.nd.owedUp = q1.nd.owedUp :=
          post_rh.inv.owed_up_eq.trans inv1.shadow.owed_up_eq.symm
        rw [this, List.drop_length]; simp
      | @scanned s_sc _ _ _ hfail hscan =>
        obtain ⟨s_sc', failed, hfail_r, htrace⟩ :=
          fail_due_arp_read (shadowLink s1) (shadowLink s1).now inv1.shadow.owed_up_start_lt inv1.shadow.owed_up_len_le
        rw [hfail_r, ok.injEq] at hfail; subst s_sc'
        have hup_s2 : s2_sh.owed_up = s_sc.owed_up ∧ s2_sh.owed_up_start = s_sc.owed_up_start ∧
            s2_sh.owed_up_len = s_sc.owed_up_len := by
          rw [hscan.frame]; exact ⟨rfl, rfl, rfl⟩
        have hscan_pref : ∀ {idx : Nat} {sx sz : lm.State} {ts : List U32},
            ArpFailureScan s1.now idx sx sz ts →
            sx.owed_up_start.val < sx.owed_up.val.length → sx.owed_up_len.val ≤ sx.owed_up.val.length →
            ∃ ex, (ringElems sz.owed_up.val sz.owed_up_start.val sz.owed_up_len.val sz.owed_up.val.length).map readOwedUp =
                (ringElems sx.owed_up.val sx.owed_up_start.val sx.owed_up_len.val sx.owed_up.val.length).map readOwedUp ++ ex := by
          intro idx sx sz ts tr
          induction tr with
          | done _ => intro _ _; exact ⟨[], by simp⟩
          | skip _ _ _ ih2 => exact ih2
          | @expire _ sx' sy' sz' r' _ u' _ ih2 =>
            intro hst_x hlen_x
            have hst_y : sy'.owed_up_start.val < sy'.owed_up.val.length := by rw [u'.places, u'.fields]; exact hst_x
            have hlen_y : sy'.owed_up_len.val ≤ sy'.owed_up.val.length := by rw [u'.places, u'.length]; exact u'.room
            obtain ⟨ex', hex'⟩ := ih2 hst_y hlen_y
            refine ⟨[.unreachable (bytes4 r'.address) true] ++ ex', ?_⟩
            rw [hex', u'.queue, List.map_append, List.append_assoc]
            simp [readOwedUp]
        have htr_ring : ∀ {idx : Nat} {a b : lm.State} {fs : List U32},
            ArpFailureScan s1.now idx a b fs →
            a.owed_up_start.val < a.owed_up.val.length → a.owed_up_len.val ≤ a.owed_up.val.length →
            ∀ u ∈ ((ringElems b.owed_up.val b.owed_up_start.val b.owed_up_len.val b.owed_up.val.length).map readOwedUp).drop
              ((ringElems a.owed_up.val a.owed_up_start.val a.owed_up_len.val a.owed_up.val.length).map readOwedUp).length,
            ∃ nh silent, u = .unreachable nh silent ∧ nh.length = 4 := by
          intro idx a b fs tr
          induction tr with
          | done _ => intro _ _ u hu; rw [List.drop_length] at hu; cases hu
          | skip _ _ _ ih => exact ih
          | @expire i sa su sf row tail upd htail_tr ih =>
            intro hst_a hlen_a u hu
            have hring_u := upd.queue
            have hst_u : su.owed_up_start.val < su.owed_up.val.length := by rw [upd.places, upd.fields]; exact hst_a
            have hlen_u : su.owed_up_len.val ≤ su.owed_up.val.length := by rw [upd.places, upd.length]; exact upd.room
            have hl_u_eq : (ringElems su.owed_up.val su.owed_up_start.val su.owed_up_len.val su.owed_up.val.length).map readOwedUp =
                (ringElems sa.owed_up.val sa.owed_up_start.val sa.owed_up_len.val sa.owed_up.val.length).map readOwedUp ++
                  [.unreachable (bytes4 row.address) true] := by
              rw [hring_u, List.map_append]; simp [readOwedUp]
            have hu_or : u ∈ ((ringElems sf.owed_up.val sf.owed_up_start.val sf.owed_up_len.val sf.owed_up.val.length).map readOwedUp).drop
                  ((ringElems su.owed_up.val su.owed_up_start.val su.owed_up_len.val su.owed_up.val.length).map readOwedUp).length ∨
                u = .unreachable (bytes4 row.address) true := by
              obtain ⟨ex, hex⟩ := hscan_pref htail_tr hst_u hlen_u
              rw [hex, hl_u_eq, List.append_assoc, List.drop_left] at hu
              rcases List.mem_cons.mp hu with rfl | hmem
              · exact Or.inr rfl
              · exact Or.inl (by rw [hex, List.drop_left]; exact hmem)
            rcases hu_or with htail | rfl
            · exact ih hst_u hlen_u u htail
            · exact ⟨bytes4 row.address, true, rfl, by simp [bytes4, Wire.beBytes]⟩
        change ∀ u ∈ List.drop (shadowState q1).nd.owedUp.length q2_sh.nd.owedUp, _
        rw [post_rh.inv.owed_up_eq, inv1.shadow.owed_up_eq, hup_s2.1, hup_s2.2.1, hup_s2.2.2]
        exact htr_ring htrace inv1.shadow.owed_up_start_lt inv1.shadow.owed_up_len_le
    obtain ⟨es_rh', hrun_rh, hb_rh', ha_rh', hu_rh', hd_rh', ht_rh'⟩ :=
      project_arp_runs (c := c) inv1.shadow.bareIp_false inv1.q_ipv6_disabled inv1.q_missed_false
        (List.flatMap_eq_nil_iff.mpr fun e he => (post_rh.silent e he).above_nil)
        (List.flatMap_eq_nil_iff.mpr fun e he => (post_rh.silent e he).up_nil)
        (fun e he => Or.inl (post_rh.silent e he).below_nil)
        (fun e he => Or.inl (post_rh.silent e he).down_nil)
        howedUp_v4 post_rh.runs
    let q2 : _root_.Link.Calls.State := { q2_sh with nd := { q1.nd with owedUp := q2_sh.nd.owedUp } }
    have hne2 : NdEmpty s2 q2 :=
      { due_max := by dsimp only [s2, withMtu]; rw [hdue2]; exact inv1.nd_empty.due_max
        own_len_zero := by dsimp only [s2, withMtu]; rw [hnd2]; exact inv1.nd_empty.own_len_zero
        cache_empty := by dsimp only [s2, withMtu]; rw [hnd2]; exact inv1.nd_empty.cache_empty
        routers_empty := by dsimp only [s2, withMtu]; rw [hnd2]; exact inv1.nd_empty.routers_empty
        router_told_zero := by dsimp only [s2, withMtu]; rw [hnd2]; exact inv1.nd_empty.router_told_zero
        router_next_zero := by dsimp only [s2, withMtu]; rw [hnd2]; exact inv1.nd_empty.router_next_zero
        enabled_no := by dsimp only [s2, withMtu]; rw [hnd2]; exact inv1.nd_empty.enabled_no
        solicit_at_max := by dsimp only [s2, withMtu]; rw [hnd2]; exact inv1.nd_empty.solicit_at_max
        owed_no_nd := by dsimp only [s2, withMtu]; rw [ho2, hos2, hol2]; exact inv1.nd_empty.owed_no_nd
        q_own_nil := inv1.nd_empty.q_own_nil,
        q_dups_nil := by
          cases hd : q2_sh.dups with
          | nil => rfl
          | cons x _ =>
            exfalso
            obtain ⟨o, ho, -⟩ := (post_rh.inv.dups_mem x.1).mp ⟨x.2, by rw [hd]; exact List.mem_cons_self⟩
            have h0 : s2_sh.nd.own_len.val = 0 := by rw [hnd2]; change s1.nd.own_len.val = 0; rw [inv1.nd_empty.own_len_zero]; rfl
            simp [h0] at ho,
        q_cache_none := inv1.nd_empty.q_cache_none,
        q_routers_none := inv1.nd_empty.q_routers_none,
        q_owedNa_nil := inv1.nd_empty.q_owedNa_nil,
        q_owedNs_nil := inv1.nd_empty.q_owedNs_nil,
        q_enabled_none := inv1.nd_empty.q_enabled_none,
        q_rs_nil := inv1.nd_empty.q_rs_nil }
    have hsh_inv2 : StateInv (shadowCfg c) (shadowLink s2) (shadowState q2) := by
      have hq2_eq : shadowState q2 = { q2_sh with nd := { (shadowState q1).nd with owedUp := q2_sh.nd.owedUp } } := rfl
      rw [hsh_s2, hq2_eq]
      exact stateInv_replace_nd inv1.shadow post_rh.inv hnd2 hnow2
        hne2.owed_no_nd inv1.nd_empty.q_owedNa_nil
        (LinkLayerProgress.runs_keeps_deferrals post_rh.runs
          (LinkLayerProgress.no_deferred_of_below_nil fun e he => (post_rh.silent e he).below_nil))
    obtain ⟨es_fl, q2_fl, hrun_fl, hsil_fl, hclk_fl, hfresh_fl, inv2_sh', hnd2_fl, hdups2_fl, -⟩ :=
      disabled_flush_arp hsh_inv2 inv1.q_ipv6_disabled inv1.q_missed_false inv1.q_link_mtu hne2
    have hcap2 : ResolutionCapacity (shadowLink s2) := by
      rw [hsh_s2]
      exact request_header_preserves_resolution_capacity inv1.shadow post_rh.run inv1.cap
    have hs2_nd_rh : s2.nd = s1.nd := by
      have h1 : s2.nd = { s2_sh.nd with link_mtu := s.device_mtu } := rfl
      have h2 : (shadowLink s1).nd = { s.nd with link_mtu := 1500#u32 } := rfl
      rw [h1, hnd2, h2]
      have hlm : s.nd.link_mtu = s.device_mtu := inv.s_link_mtu
      dsimp only [s1]; generalize s.nd = nd0 at hlm ⊢; cases nd0; simp only at hlm ⊢; subst hlm; rfl
    have inv2 : DisabledV6EthInv c s2 q2_fl :=
      mk_disabled_inv inv1 rfl hs2_nd_rh
        hdue2 (by rw [hnow2]; exact hlt_max) hne2.owed_no_nd
        (by rw [hnd2_fl]; exact inv1.q_link_mtu)
        (by rw [hnd2_fl]; exact inv1.q_ipv6_disabled)
        (by rw [hnd2_fl]; exact inv1.q_missed_false)
        (by rw [hnd2_fl]; exact hne2.q_own_nil) (by rw [hdups2_fl]; exact hne2.q_dups_nil)
        (by rw [hnd2_fl]; exact hne2.q_cache_none) (by rw [hnd2_fl]; exact hne2.q_routers_none)
        (by rw [hnd2_fl]; exact hne2.q_owedNa_nil) (by rw [hnd2_fl]; exact hne2.q_owedNs_nil)
        (by rw [hnd2_fl]; exact hne2.q_enabled_none) (by rw [hnd2_fl]; exact hne2.q_rs_nil)
        inv2_sh' hcap2 hfresh_fl
    have hprep : lm.layer.prepare s now = ok (o, s2) := by
      by_cases harp_lt : s1.now < s1.arp_due
      · have hrh_eff := (LinkEffect.request_header_effect lm.mem s1 o s2).mp hrh_real
        generalize s2 = s2' at hrh_eff
        cases hrh_eff with
        | early _ =>
          exact (LinkEffect.prepare_effect lm.mem s now none s1).mpr (.idle hsettle hdef h0 hnot_due (.quiet harp_lt))
        | scanned hge _ _ => exact absurd harp_lt hge
      · exact (LinkEffect.prepare_effect lm.mem s now o s2).mpr (.idle hsettle hdef h0 hnot_due (.request harp_lt hrh_real))
    have hrun_es : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) (es_t ++ es_rh' ++ es_fl) q2_fl :=
      runs_append (runs_append hrun_t hrun_rh) hrun_fl
    have hrun2 := runs_append hrun hrun_es
    have hkept2 : Machines.Calls.Kept (_root_.Link.Calls.rfc c) _root_.Link.Calls.linkReading (l ++ (es_t ++ es_rh' ++ es_fl)) h := by
      have ht_b : es_t.flatMap (_root_.Link.Calls.rfc c).below = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).1
      have ht_a : es_t.flatMap (_root_.Link.Calls.rfc c).above = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).2.1
      have ht_u : es_t.flatMap (_root_.Link.Calls.rfc c).up = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).2.2.1
      have ht_d : es_t.flatMap (_root_.Link.Calls.rfc c).down = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).2.2.2.1
      have hf_b : es_fl.flatMap (_root_.Link.Calls.rfc c).below = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_fl e he).below_nil
      have hf_a : es_fl.flatMap (_root_.Link.Calls.rfc c).above = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_fl e he).above_nil
      have hf_u : es_fl.flatMap (_root_.Link.Calls.rfc c).up = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_fl e he).up_nil
      have hf_d : es_fl.flatMap (_root_.Link.Calls.rfc c).down = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_fl e he).down_nil
      have hrh_b : es_rh.flatMap (_root_.Link.Calls.rfc (shadowCfg c)).below = [] :=
        List.flatMap_eq_nil_iff.mpr fun e he => (post_rh.silent e he).below_nil
      have hrh_d : es_rh.flatMap (_root_.Link.Calls.rfc (shadowCfg c)).down = [] :=
        List.flatMap_eq_nil_iff.mpr fun e he => (post_rh.silent e he).down_nil
      simpa using disabled_kept_extend hrun hrun_es hkept (xs := [])
        (by simp [Machines.Calls.tookBelow, ht_b, hf_b, hb_rh', hrh_b])
        (by simp [Machines.Calls.tookAbove, ht_a, hf_a, ha_rh'])
        (by simp [Machines.Calls.ups, ht_u, hf_u, hu_rh'])
        (by simp [Machines.Calls.downs, ht_d, hf_d, hd_rh', hrh_d])
    have hat2 : (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) (es_t ++ es_rh' ++ es_fl) := by
      intro e he t' ht'; rw [hclk_eq, ← hnow1_val]
      rcases List.mem_append.mp he with h1 | h3
      · rcases List.mem_append.mp h1 with h1a | h2
        · rcases (hsil_t e h1a).2.2.2.2 with hnone | hsome
          · rw [hnone] at ht'; cases ht'
          · rw [hsome] at ht'; exact Option.some.inj ht'.symm
        · obtain ⟨e0, he0, hte0, -⟩ := ht_rh' e h2
          rw [hte0] at ht'
          rcases (post_rh.silent e0 he0).time_eq with hnone | hsome
          · rw [hnone] at ht'; cases ht'
          · rw [hsome] at ht'; exact Option.some.inj ht'.symm
      · have ht_fl := (hsil_fl e h3).time_eq
        rw [ht_fl] at ht'
        have hclk2 : q2.arp.clock = now1.val := by
          have hce := hsh_inv2.clock_eq
          change q2.arp.clock = s2.now.val at hce
          rw [hce, hnow2]
        rw [hclk2] at ht'; exact Option.some.inj ht'.symm
    have hrel2 : DisabledV6EthRel c s2 (l ++ (es_t ++ es_rh' ++ es_fl)) h := ⟨q2_fl, hrun2, hkept2, inv2⟩
    refine ⟨o, s2, es_t ++ es_rh' ++ es_fl, hprep, hrel2, hat2, ?_, ?_⟩
    · intro hd ho_eq
      subst ho_eq
      obtain ⟨rfl, idx, hwanted, hidx_lt⟩ := post_rh.some_header _ rfl
      have hrecheck_sh := (request_header_some_post inv1.shadow post_rh.run).1
      have hs2_eq_self : withMtu s.device_mtu (shadowLink s2) = s2 := withMtu_self inv2.s_link_mtu
      have hrecheck_real : Link.request_header lm.mem s2 = ok (some ⟨MIN_FRAME, (), 0#usize⟩, s2) := by
        obtain ⟨hr, -⟩ := request_header_withMtu s.device_mtu (shadowLink s2) _ (shadowLink s2)
          (by rw [hsh_s2]; exact hrecheck_sh)
        rwa [hs2_eq_self] at hr
      have emptyQueue : s2.owed_len = 0#usize := by
        dsimp only [s2, withMtu]; rw [hol2]; exact h0
      have heldClock : min now.val (U64.max - 1) ≤ s2.now.val := by rw [hnow2]; exact hnow_le_now1
      have ownLength : s2.nd.own_len.val ≤ 4 := by rw [inv2.nd_empty.own_len_zero]; decide
      have output := arp_output_at ownLength now heldClock emptyQueue
        (nd_ready_len_zero inv2.nd_empty) hrecheck_real
      have projectRequest (out : Slice U8) (hout_len : out.length = MIN_FRAME.val) :
          ∃ s3 out' es q3 flushed qf,
            lm.layer.emit s2 now out = ok (s3, out') ∧
            out'.length = 60 ∧
            Machines.Rfc.Runs (fun x => x = q2_fl) (_root_.Link.Calls.Step c) es q3 ∧
            es.flatMap (_root_.Link.Calls.rfc c).below = [] ∧
            es.flatMap (_root_.Link.Calls.rfc c).above = [] ∧
            es.flatMap (_root_.Link.Calls.rfc c).up = [] ∧
            es.flatMap (_root_.Link.Calls.rfc c).down = [.frame (out'.val.map _root_.Link.ofWire)] ∧
            (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
              (_root_.Link.Calls.rfc c).time e = some s2.now.val) ∧
            Machines.Rfc.Runs (fun x => x = q3) (_root_.Link.Calls.Step c) flushed qf ∧
            (∀ e ∈ flushed, LinkSilentStamped c s2.now.val e) ∧
            DisabledV6EthInv c s3 qf := by
        obtain ⟨s3_sh, out', es_wr, q3_sh, post_wr⟩ :=
          write_request_spec inv2.shadow idx (by rw [hsh_s2]; exact hwanted) hidx_lt out (by rw [h60] at hout_len; exact hout_len)
        let s3 : lm.State := withMtu s.device_mtu s3_sh
        obtain ⟨hwr_real, hd3, hnd3, hdue3, ho3, hos3, hol3⟩ :=
          write_request_withMtu s.device_mtu (shadowLink s2) out s3_sh out' post_wr.run
        rw [hs2_eq_self] at hwr_real
        have hsh_s3 : shadowLink s3 = s3_sh := by
          dsimp only [s3]; rw [shadowLink_withMtu]; have hdm : s3_sh.device_mtu = 1500#u32 := hd3
          dsimp only [shadowLink]; rw [← hdm]; exact withMtu_self (by rw [hdm, hnd3]; rfl)
        have hemit_real : lm.layer.emit s2 now out = ok (s3, out') :=
          (output.1 out).trans hwr_real
        have hq3_nd : q3_sh.nd = (shadowState q2_fl).nd :=
          post_wr.nd_same inv2.q_missed_false (inv2.not_overdue_shadow s2.now.val)
        obtain ⟨es_wr', hrun_wr, hb_wr', ha_wr', hu_wr', hd_wr', ht_wr'⟩ :=
          project_arp_runs (c := c) inv2.shadow.bareIp_false inv2.q_ipv6_disabled inv2.q_missed_false
            post_wr.above_out post_wr.up_out
            (fun e he => Or.inl (List.flatMap_eq_nil_iff.mp post_wr.below_out e he))
            (fun e he => by
              by_cases hde : (_root_.Link.Calls.rfc (shadowCfg c)).down e = []
              · exact Or.inl hde
              · right
                have hmem_e : ∀ d0 ∈ (_root_.Link.Calls.rfc (shadowCfg c)).down e, d0 = .frame (out'.val.map _root_.Link.ofWire) := by
                  intro d0 hd0
                  have h1 : d0 ∈ es_wr.flatMap (_root_.Link.Calls.rfc (shadowCfg c)).down := List.mem_flatMap.mpr ⟨e, he, hd0⟩
                  rw [post_wr.down_frame, List.mem_singleton] at h1; exact h1
                have hlen_le1 : ((_root_.Link.Calls.rfc (shadowCfg c)).down e).length ≤ 1 := by
                  cases e <;> simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps]
                  rename_i se; cases se <;> simp
                cases hdl : (_root_.Link.Calls.rfc (shadowCfg c)).down e with
                | nil => exact absurd hdl hde
                | cons d0 rest =>
                  have hrest : rest = [] := by rw [hdl] at hlen_le1; cases rest with | nil => rfl | cons _ _ => simp at hlen_le1
                  subst hrest
                  have hd0 := hmem_e d0 (by rw [hdl]; exact List.mem_cons_self)
                  subst hd0
                  exact ⟨out'.val.map _root_.Link.ofWire, rfl, by simp [post_wr.out_len]⟩)
            (by change ∀ u ∈ List.drop (shadowState q2_fl).nd.owedUp.length q3_sh.nd.owedUp, _; rw [hq3_nd, List.drop_length]; simp)
            post_wr.runs
        let q3 : _root_.Link.Calls.State := { q3_sh with nd := { q2_fl.nd with owedUp := q3_sh.nd.owedUp } }
        have hne3 : NdEmpty s3 q3 :=
          { due_max := by dsimp only [s3, withMtu]; rw [hdue3]; exact inv2.nd_empty.due_max
            own_len_zero := by dsimp only [s3, withMtu]; rw [hnd3]; exact inv2.nd_empty.own_len_zero
            cache_empty := by dsimp only [s3, withMtu]; rw [hnd3]; exact inv2.nd_empty.cache_empty
            routers_empty := by dsimp only [s3, withMtu]; rw [hnd3]; exact inv2.nd_empty.routers_empty
            router_told_zero := by dsimp only [s3, withMtu]; rw [hnd3]; exact inv2.nd_empty.router_told_zero
            router_next_zero := by dsimp only [s3, withMtu]; rw [hnd3]; exact inv2.nd_empty.router_next_zero
            enabled_no := by dsimp only [s3, withMtu]; rw [hnd3]; exact inv2.nd_empty.enabled_no
            solicit_at_max := by dsimp only [s3, withMtu]; rw [hnd3]; exact inv2.nd_empty.solicit_at_max
            owed_no_nd := by dsimp only [s3, withMtu]; rw [ho3, hos3, hol3]; exact inv2.nd_empty.owed_no_nd
            q_own_nil := inv2.nd_empty.q_own_nil,
            q_dups_nil := by
              cases hd : q3_sh.dups with
              | nil => rfl
              | cons x _ =>
                exfalso
                obtain ⟨o, ho, -⟩ := (post_wr.inv.dups_mem x.1).mp ⟨x.2, by rw [hd]; exact List.mem_cons_self⟩
                have h0 : s3_sh.nd.own_len.val = 0 := by rw [hnd3]; change s2.nd.own_len.val = 0; rw [inv2.nd_empty.own_len_zero]; rfl
                simp [h0] at ho,
            q_cache_none := inv2.nd_empty.q_cache_none, q_routers_none := inv2.nd_empty.q_routers_none,
            q_owedNa_nil := inv2.nd_empty.q_owedNa_nil, q_owedNs_nil := inv2.nd_empty.q_owedNs_nil,
            q_enabled_none := inv2.nd_empty.q_enabled_none, q_rs_nil := inv2.nd_empty.q_rs_nil }
        have hsh_inv3 : StateInv (shadowCfg c) (shadowLink s3) (shadowState q3) := by
          have hq3_eq : shadowState q3 = { q3_sh with nd := { (shadowState q2_fl).nd with owedUp := q3_sh.nd.owedUp } } := rfl
          rw [hsh_s3, hq3_eq]
          exact stateInv_replace_nd inv2.shadow post_wr.inv hnd3 post_wr.now_eq
            hne3.owed_no_nd inv2.nd_empty.q_owedNa_nil
            (LinkLayerProgress.runs_keeps_deferrals post_wr.runs
              (LinkLayerProgress.no_deferred_of_flatMap_below post_wr.below_out (by simp)))
        obtain ⟨es_fl3, q3_fl, hrun_fl3, hsil_fl3, hclk_fl3, hfresh_fl3, inv3_sh', hnd3_fl, hdups3_fl, -⟩ :=
          disabled_flush_arp hsh_inv3 inv2.q_ipv6_disabled inv2.q_missed_false inv2.q_link_mtu hne3
        have hcap3 : ResolutionCapacity (shadowLink s3) := by
          obtain ⟨shadowEmit, _⟩ := emit_shadow_comm inv2 now out s3 out' hemit_real
          exact LinkLayerResCap.emit_preserves_resolution_capacity inv2.cap shadowEmit
        have hs3_nd : s3.nd = s2.nd := by
          have h1 : s3.nd = { s3_sh.nd with link_mtu := s.device_mtu } := rfl
          have h2 : (shadowLink s2).nd = { s2.nd with link_mtu := 1500#u32 } := rfl
          rw [h1, hnd3, h2]
          have hlm : s2.nd.link_mtu = s.device_mtu := inv2.s_link_mtu
          generalize s2.nd = nd0 at hlm ⊢; cases nd0; simp only at hlm ⊢; subst hlm; rfl
        have inv3 : DisabledV6EthInv c s3 q3_fl :=
          mk_disabled_inv inv2 rfl hs3_nd
            hdue3 (by dsimp only [s3, withMtu]; rw [post_wr.now_eq]; exact inv2.now_lt_max) hne3.owed_no_nd
            (by rw [hnd3_fl]; exact inv2.q_link_mtu)
            (by rw [hnd3_fl]; exact inv2.q_ipv6_disabled)
            (by rw [hnd3_fl]; exact inv2.q_missed_false)
            (by rw [hnd3_fl]; exact hne3.q_own_nil) (by rw [hdups3_fl]; exact hne3.q_dups_nil)
            (by rw [hnd3_fl]; exact hne3.q_cache_none) (by rw [hnd3_fl]; exact hne3.q_routers_none)
            (by rw [hnd3_fl]; exact hne3.q_owedNa_nil) (by rw [hnd3_fl]; exact hne3.q_owedNs_nil)
            (by rw [hnd3_fl]; exact hne3.q_enabled_none) (by rw [hnd3_fl]; exact hne3.q_rs_nil)
            inv3_sh' hcap3 hfresh_fl3
        have clock : q3.arp.clock = s2.now.val := by
          have runClock := hsh_inv3.clock_eq
          change q3.arp.clock = s3.now.val at runClock
          rw [runClock]
          exact congrArg (·.val) post_wr.now_eq
        refine ⟨s3, out', es_wr', q3, es_fl3, q3_fl, hemit_real, post_wr.out_len, hrun_wr,
          hb_wr'.trans post_wr.below_out, ha_wr', hu_wr', hd_wr'.trans post_wr.down_frame,
          ?_, hrun_fl3, ?_, inv3⟩
        · intro e he
          obtain ⟨e0, he0, time, -⟩ := ht_wr' e he
          rw [time]
          exact post_wr.time_ok e0 he0
        · intro e he
          rw [← clock]
          exact hsil_fl3 e he
      have hemit_part : ∀ out : Slice U8, out.length = MIN_FRAME.val →
          ∃ s'' out' es', lm.layer.emit s2 now out = ok (s'', out') ∧
            out'.length = MIN_FRAME.val ∧
            DisabledV6EthRel c s'' (l ++ (es_t ++ es_rh' ++ es_fl) ++ es') (h ++ [.down (.unit () out'.val)]) ∧
            (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock (l ++ (es_t ++ es_rh' ++ es_fl)) now) es' ∧
            Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ (es_t ++ es_rh' ++ es_fl)) es'
              ((_root_.Link.Calls.rfc c).clock (l ++ (es_t ++ es_rh' ++ es_fl)) now)
              ((_root_.Link.Calls.rfc c).clock (l ++ (es_t ++ es_rh' ++ es_fl)) now) := by
        intro out hout_len
        obtain ⟨s3, out', es_wr', q3, es_fl3, q3_fl, hemit_real, hlen, hrun_wr,
          hb_wr', ha_wr', hu_wr', hd_wr', htime, hrun_fl3, hsil_fl3, inv3⟩ :=
          projectRequest out hout_len
        have hrun_es3 := runs_append hrun_wr hrun_fl3
        have hrun3 := runs_append hrun2 hrun_es3
        have hkept3 := disabled_kept_extend hrun2 hrun_es3 hkept2
          (xs := [.down (.unit () out'.val)])
          (by have hf_b : es_fl3.flatMap (_root_.Link.Calls.rfc c).below = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_fl3 e he).below_nil
              simp [Machines.Calls.tookBelow, hb_wr', hf_b])
          (by have hf_a : es_fl3.flatMap (_root_.Link.Calls.rfc c).above = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_fl3 e he).above_nil
              simp [Machines.Calls.tookAbove, ha_wr', hf_a])
          (by have hf_u : es_fl3.flatMap (_root_.Link.Calls.rfc c).up = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_fl3 e he).up_nil
              simp [Machines.Calls.ups, hu_wr', hf_u])
          (by have hf_d : es_fl3.flatMap (_root_.Link.Calls.rfc c).down = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_fl3 e he).down_nil
              simp [Machines.Calls.downs, hd_wr', hf_d, _root_.Link.Calls.linkReading])
        have hclk2 : (_root_.Link.Calls.rfc c).clock (l ++ (es_t ++ es_rh' ++ es_fl)) now = s2.now.val := by
          rw [disabled_clock_eq_max hrun2 inv2 now, Nat.max_eq_left (by rw [hnow2]; exact hnow_le_now1)]
        refine ⟨s3, out', es_wr' ++ es_fl3, hemit_real, by rw [h60]; exact hlen,
          ⟨q3_fl, hrun3, hkept3, inv3⟩,
          (fun e he t' ht' => by
            rw [hclk2]
            rcases List.mem_append.mp he with h1 | h2
            · rcases htime e h1 with hnone | hsome
              · rw [hnone] at ht'; cases ht'
              · rw [hsome] at ht'; exact Option.some.inj ht'.symm
            · rw [(hsil_fl3 e h2).time_eq] at ht'
              exact Option.some.inj ht'.symm),
          disabled_onTime hrun3 inv3 _ _⟩
      refine ⟨by rw [h60]; omega, by rw [h60]; omega, disabled_onTime hrun2 inv2 _ _, hemit_part, ?_,
        hdef_of _ (by rw [hnow2]; exact hnow_le_now1) hrel2⟩
      intro f
      obtain ⟨scr, bk, hscr, hscr_len⟩ := LinkLayerTop.scratch_slice_ok MIN_FRAME (by rw [h60]; decide)
      obtain ⟨s3, out', es_wr', q3, es_fl3, q3_fl, hemit_real, hlen, hrun_wr,
        hb_wr', ha_wr', hu_wr', hd_wr', htime, hrun_fl3, hsil_fl3, inv3⟩ :=
        projectRequest scr hscr_len
      have huns_real : lm.layer.unsent s2 now f = ok s3 := by
        rw [output.2 f scr bk hscr, hemit_real, Std.bind_ok]
        rfl
      -- Rewrite the single `down = [.frame _]` event in `es_wr'` to `.deviceRefusedOwn (readSendRefusal f) _`!
      have hclk2 : (_root_.Link.Calls.rfc c).clock (l ++ (es_t ++ es_rh' ++ es_fl)) now = s2.now.val := by
        rw [disabled_clock_eq_max hrun2 inv2 now, Nat.max_eq_left (by rw [hnow2]; exact hnow_le_now1)]
      have hruns_mem : ∀ {q_a q_b : _root_.Link.Calls.State} {es0 : List _root_.Link.Calls.Ev} {e0 : _root_.Link.Calls.Ev},
          Machines.Rfc.Runs (fun x => x = q_a) (_root_.Link.Calls.Step c) es0 q_b → e0 ∈ es0 →
          ∃ qa qb, _root_.Link.Calls.Step c qa e0 qb := by
        intro q_a q_b es0 e0 hr
        induction hr with
        | nil _ => intro hm; cases hm
        | snoc _ hst ih =>
          intro hm
          rcases List.mem_append.mp hm with h1 | h2
          · exact ih h1
          · rw [List.mem_singleton] at h2; subst h2; exact ⟨_, _, hst⟩
      obtain ⟨es_u, post_u⟩ :=
        LinkLayerTop.unsent_run_of_emit_run (c := c) (t := s2.now.val)
          hrun_wr hb_wr' ha_wr' hu_wr' hd_wr' htime
          (fun e he hdn => by
            intro t a opts ip icmp r w heq; subst heq
            have hmem : _root_.Link.Calls.Down.frame w ∈ es_wr'.flatMap (_root_.Link.Calls.rfc c).down :=
              List.mem_flatMap.mpr ⟨_, he, by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps]⟩
            rw [hd_wr', List.mem_singleton] at hmem; cases hmem
            obtain ⟨_, _, hst_d⟩ := hruns_mem hrun_wr he
            obtain ⟨_, _, step⟩ := LinkStep.dadNs_iff.mp hst_d
            have := nd_wire_len_gt_60 step.encodes; simp [hlen] at this)
          f
      have hrun_es_u := runs_append post_u.runs hrun_fl3
      have hrun3_u := runs_append hrun2 hrun_es_u
      have hkept3_u := disabled_kept_extend hrun2 hrun_es_u hkept2
        (xs := [.down (.request ()), .unsent f])
        (by have hf_b : es_fl3.flatMap (_root_.Link.Calls.rfc c).below = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_fl3 e he).below_nil
            simp [Machines.Calls.tookBelow, post_u.below_eq, hf_b, _root_.Link.Calls.linkReading]; cases f <;> rfl)
        (by have hf_a : es_fl3.flatMap (_root_.Link.Calls.rfc c).above = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_fl3 e he).above_nil
            simp [Machines.Calls.tookAbove, post_u.above_nil, hf_a])
        (by have hf_u : es_fl3.flatMap (_root_.Link.Calls.rfc c).up = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_fl3 e he).up_nil
            simp [Machines.Calls.ups, post_u.up_nil, hf_u])
        (by have hf_d : es_fl3.flatMap (_root_.Link.Calls.rfc c).down = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_fl3 e he).down_nil
            simp [Machines.Calls.downs, post_u.down_eq, hf_d, _root_.Link.Calls.linkReading])
      exact ⟨s3, es_u ++ es_fl3, huns_real, ⟨q3_fl, hrun3_u, hkept3_u, inv3⟩,
        (fun e he t' ht' => by
          rw [hclk2]
          rcases List.mem_append.mp he with h1 | h2
          · rcases post_u.time_ok e h1 with hnone | hsome
            · rw [hnone] at ht'; cases ht'
            · rw [hsome] at ht'; exact Option.some.inj ht'.symm
          · rw [(hsil_fl3 e h2).time_eq] at ht'
            exact Option.some.inj ht'.symm),
        disabled_onTime hrun3_u inv3 _ _⟩
    · intro hnone
      subst hnone
      refine ⟨disabled_onTime hrun2 inv2 _ _, fun _ => ⟨fun _ _ _ ⟨_, runs', owed⟩ => (by
      have on := ((LinkLayerProgress.runs_agree runs' hrun2).solicitationOwed owed).1
      rw [inv2.q_ipv6_disabled] at on; cases on), fun w hw hw_max _ => ?_⟩⟩
      -- `wake s2 = U64.MAX` -> `owed_len = 0`, `owed_up_len = 0`, `arp_due = U64.MAX`, so `q2_fl` is `Done`!
      have hw_eq := LinkEffect.wake_max_plain lm.mem hw hw_max
      unfold LinkEffect.plainWake at hw_eq
      have hup0 : s2.owed_up_len = 0#usize := by
        by_contra hne
        have hpos : s2.owed_up_len > 0#usize := by have : s2.owed_up_len.val ≠ 0 := fun e => hne (UScalar.eq_of_val_eq e); scalar_tac
        simp only [decide_eq_true hpos, Bool.or_true, ↓reduceIte] at hw_eq
        have := u64_max_nat; rw [hw_eq] at hw_max; simp at hw_max; omega
      have h0_2 : s2.owed_len = 0#usize := by dsimp only [s2, withMtu]; rw [hol2]; exact h0
      have hq_owed_nil : q2_fl.arp.owed = [] := by
        have hrel_a := inv2.shadow.owed_arp_rel
        rw [show (shadowLink s2).owed_len = 0#usize from h0_2] at hrel_a
        simp [ringElems, owedArps] at hrel_a
        exact hrel_a
      have hq_up_nil : q2_fl.nd.owedUp = [] := by
        change (shadowState q2_fl).nd.owedUp = []
        rw [inv2.shadow.owed_up_eq, show (shadowLink s2).owed_up_len = 0#usize from hup0]
        simp [ringElems]
      exact ⟨q2_fl, hrun2, ⟨⟨hq_owed_nil, inv2.fresh⟩, hq_up_nil, inv2.q_missed_false,
        fun hc => by rw [inv2.q_ipv6_disabled] at hc; cases hc⟩⟩
  · -- `s1.owed_len > 0`: head item at offset 0 is `Owed.Arp`!
    have hpos : 0 < s1.owed_len.val := by have : s1.owed_len.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq e); omega
    have hne := h0
    let idx := s1.owed_start
    have idxBelowCapacity : idx.val < 8 := inv1.shadow.owed_start_lt
    obtain ⟨item, hitem, -⟩ := Library.ok_of_spec
      (Slice.index_usize_spec s1.owed.to_slice idx
        (by simpa [Slice.length, Array.val_to_slice, s1.owed.property] using idxBelowCapacity))
    have hidxv : idx.val = (s1.owed_start.val + 0) % 8 := by
      simp [idx, Nat.mod_eq_of_lt idxBelowCapacity]
    have hitem_mem := ring_at_mem (k := 0#usize) hpos hidxv hitem
    cases hitem_c : item with
    | Nd out_nd => rw [hitem_c] at hitem_mem; exact absurd hitem_mem (inv1.nd_empty.owed_no_nd out_nd)
    | Arp arp =>
      obtain ⟨n_len, post_len⟩ := LinkLayerNdWire.owed_len_of_spec (lm := lm) (.Arp arp)
      have hn60 : n_len = MIN_FRAME := by
        have := post_len.arp_len arp rfl; exact UScalar.eq_of_val_eq (by rw [this, h60])
      subst hn60
      have hprep : lm.layer.prepare s now = ok (some ⟨MIN_FRAME, (), 0#usize⟩, s1) :=
        (LinkEffect.prepare_effect lm.mem s now _ s1).mpr
          (.owed hsettle hdef hne (mem_owed_ref s1.owed) (by rw [← hitem_c]; exact hitem) post_len.run)
      have hrun1 := runs_append hrun hrun_t
      have hkept1 : Machines.Calls.Kept (_root_.Link.Calls.rfc c) _root_.Link.Calls.linkReading (l ++ es_t) h := by
        simpa using disabled_kept_extend hrun hrun_t hkept (xs := [])
          (by simp [Machines.Calls.tookBelow, List.flatMap_eq_nil_iff]; intro e he; exact (hsil_t e he).1)
          (by simp [Machines.Calls.tookAbove, List.flatMap_eq_nil_iff]; intro e he; exact (hsil_t e he).2.1)
          (by simp [Machines.Calls.ups, List.flatMap_eq_nil_iff]; intro e he; exact (hsil_t e he).2.2.1)
          (by simp [Machines.Calls.downs, List.flatMap_eq_nil_iff]; intro e he; exact (hsil_t e he).2.2.2.1)
      have hrel1 : DisabledV6EthRel c s1 (l ++ es_t) h := ⟨q1, hrun1, hkept1, inv1⟩
      have hat1 : (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es_t :=
        fun e he t' ht' => by
          rw [hclk_eq, ← hnow1_val]
          rcases (hsil_t e he).2.2.2.2 with hnone | hsome
          · rw [hnone] at ht'; cases ht'
          · rw [hsome] at ht'; exact Option.some.inj ht'.symm
      -- Pop item 0 (`Owed.Arp arp`) from `s1`
      obtain ⟨item_p, s2, post_pop⟩ := pop_owed_spec s1 0#usize inv1.shadow.owed_start_lt inv1.shadow.owed_len_le hpos
      have hring_cons_p : ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8 =
          item_p :: ringElems s2.owed.val s2.owed_start.val s2.owed_len.val 8 := by
        have hsp := post_pop.split
        have hrg := post_pop.ring
        simp only [show (0#usize).val = 0 from rfl, List.take_zero, List.nil_append] at hsp hrg
        rw [hrg]; exact hsp
      have hitem_p_eq : item_p = .Arp arp := by
        have hlt8 : (s1.owed_start.val + 0) % 8 < s1.owed.val.length := by rw [owed_len_8]; exact Nat.mod_lt _ (by decide)
        have hidx_eq : idx.val = (s1.owed_start.val + 0) % 8 := by simpa using hidxv
        have hget : (ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8)[0]? = some (.Arp arp) := by
          simp only [ringElems, List.getElem?_map, List.getElem?_range hpos, Option.map_some, List.getD_eq_getElem _ _ hlt8]
          simp only [Slice.index_usize, Slice.getElem?_Usize_eq, Array.val_to_slice, hidx_eq, List.getElem?_eq_getElem hlt8] at hitem
          rw [ok.injEq] at hitem; rw [hitem, hitem_c]
        rw [hring_cons_p] at hget; simp at hget; exact hget
      subst hitem_p_eq
      have hring_cons : ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8 =
          Owed.Arp arp :: ringElems s2.owed.val s2.owed_start.val s2.owed_len.val 8 := hring_cons_p
      have hno_nd2 : ∀ out, Owed.Nd out ∉ ringElems s2.owed.val s2.owed_start.val s2.owed_len.val 8 := by
        intro out hout; exact inv1.nd_empty.owed_no_nd out (by rw [hring_cons]; exact List.mem_cons_of_mem _ hout)
      have howed_arp_cons : owedArps (ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8) =
          arp :: owedArps (ringElems s2.owed.val s2.owed_start.val s2.owed_len.val 8) := by
        rw [hring_cons]; rfl
      have hrel_arp : List.Forall₂ (ArpOwedRel (s1.address.val.map _root_.Link.ofWire))
          (owedArps (ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8)) q1.arp.owed :=
        inv1.shadow.owed_arp_rel
      rw [howed_arp_cons] at hrel_arp
      cases hq_ow : q1.arp.owed with
      | nil => rw [hq_ow] at hrel_arp; cases hrel_arp
      | cons o_arp rest_arp =>
        rw [hq_ow] at hrel_arp
        cases hrel_arp with
        | cons hrel_o hrel_rest =>
          let q2 : _root_.Link.Calls.State := { q1 with arp := { q1.arp with owed := rest_arp } }
          have hs2_f := post_pop.frame
          have hsh2_f : shadowLink s2 = { shadowLink s1 with owed := s2.owed, owed_start := s2.owed_start, owed_len := s2.owed_len } := by
            rw [hs2_f]; rfl
          have hsh_inv2 : StateInv (shadowCfg c) (shadowLink s2) (shadowState q2) := by
            rw [hsh2_f]
            have hnds2 : owedNds (ringElems s2.owed.val s2.owed_start.val s2.owed_len.val 8) = [] := by
              unfold owedNds; rw [List.filterMap_eq_nil_iff]
              intro it hm; cases it with | Arp _ => rfl | Nd o => exact absurd hm (hno_nd2 o)
            exact
              (LinkStateFrame.inv_frame inv1.shadow [.owed, .owedStart, .owedLen] [.arpOwed]
                (by frame_same)
                (by frame_same)
                (by
                  state_frame_rest
                  case owedStartLt => exact post_pop.owed_start_lt
                  case owedLenLe =>
                    dsimp only; have h1 := post_pop.owed_len_dec
                    have h2 : s1.owed_len.val ≤ 8 := inv1.shadow.owed_len_le; omega
                  case owedArpRel => exact hrel_rest
                  case owedNdRel =>
                    exact ⟨[], [], by simp [q2, shadowState, inv1.nd_empty.q_owedNa_nil], by simp, by
                      change List.Forall₂ _ (owedNds (ringElems s2.owed.val s2.owed_start.val s2.owed_len.val 8)) []
                      rw [hnds2]; exact .nil⟩
                  case deferredNowFresh =>
                    refine deferredNowFresh_of_sublist inv1.shadow.deferred_now_fresh rfl rfl rfl fun out hout => ?_
                    change out ∈ owedNds (ringElems s2.owed.val s2.owed_start.val s2.owed_len.val 8) at hout
                    rw [hnds2] at hout; cases hout))
          have hcap2 : ResolutionCapacity (shadowLink s2) :=
            inv1.cap.frame (by rw [hsh2_f]) (by rw [hsh2_f]) (by rw [hsh2_f]) (by rw [hsh2_f])
          have inv2 : DisabledV6EthInv c s2 q2 :=
            mk_disabled_inv inv1 (by rw [hs2_f]) (by rw [hs2_f]) (by rw [hs2_f])
              (by rw [hs2_f]; exact hlt_max) hno_nd2
              inv1.q_link_mtu inv1.q_ipv6_disabled inv1.q_missed_false
              inv1.nd_empty.q_own_nil inv1.nd_empty.q_dups_nil inv1.nd_empty.q_cache_none
              inv1.nd_empty.q_routers_none inv1.nd_empty.q_owedNa_nil inv1.nd_empty.q_owedNs_nil
              inv1.nd_empty.q_enabled_none inv1.nd_empty.q_rs_nil hsh_inv2 hcap2 inv1.fresh
          have hno_adv : Link.advance lm.mem s1 now = ok s1 := by
            rw [advance_spec, ite_eq_right (not_callNow_gt hnow_le_now1)]
          have hemit_any : ∀ (out : Slice U8), out.length = 60 →
              ∃ out' r, ArpReplyStepPost (shadowLink s1) arp o_arp out out' r ∧
                lm.layer.emit s1 now out = ok (s2, out') := by
            intro out hout60
            obtain ⟨out', r, post_rep⟩ := arp_reply_step inv1.shadow arp o_arp hrel_o out hout60
            refine ⟨out', r, post_rep, ?_⟩
            change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit lm.mem s1 now out = _
            unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
            rw [hno_adv, Std.bind_ok, ite_eq_right hne, post_pop.run, Std.bind_ok]
            simp only [uncurry_apply_pair]
            have hwr_eq : Link.write_arp lm.mem s2 arp out = Link.write_arp lm.mem (shadowLink s1) arp out := by
              rw [hs2_f]; rfl
            rw [hwr_eq, post_rep.run, Std.bind_ok]
          refine ⟨some ⟨MIN_FRAME, (), 0#usize⟩, s1, es_t, hprep, hrel1, hat1, ?_, fun hc => by cases hc⟩
          intro hd hhd; cases hhd
          refine ⟨by rw [h60]; omega, by rw [h60]; omega, disabled_onTime hrun1 inv1 _ _, ?_, ?_,
            hdef_of _ hnow_le_now1 hrel1⟩
          · -- `emit` on `Owed.Arp arp`
            intro out hout_len
            obtain ⟨out', r, post_rep, hemit_real⟩ := hemit_any out (by rw [h60] at hout_len; exact hout_len)
            have hst_rep : _root_.Link.Calls.Step c q1 (.station (.reply r (out'.val.map _root_.Link.ofWire))) q2 :=
              LinkStep.station_iff.mpr ⟨q2.arp, q1.nd.missedDeadline,
                { station := ⟨o_arp, rest_arp, hq_ow, post_rep.encodes, rfl⟩, missed := rfl, next := by cases q1; rfl,
                  ip_not_nd := (fun _ _ _ hc => by cases hc), medium := Or.inr inv1.shadow.bareIp_false }⟩
            have hrun2 := runs_append hrun1 (runs_single hst_rep)
            have hkept2 := disabled_kept_extend hrun1 (runs_single hst_rep) hkept1
              (xs := [.down (.unit () out'.val)])
              (by simp [Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
              (by simp [Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
              (by simp [Machines.Calls.ups, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
              (by simp [Machines.Calls.downs, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading])
            exact ⟨s2, out', [.station (.reply r (out'.val.map _root_.Link.ofWire))], hemit_real,
              by dsimp only; rw [h60]; exact post_rep.out_len, ⟨q2, hrun2, hkept2, inv2⟩,
              (fun e he t' ht' => by simp at he; subst he; simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at ht'),
              disabled_onTime hrun2 inv2 _ _⟩
          · -- `unsent` on `Owed.Arp arp`
            intro f
            obtain ⟨s_scr, back_scr, hscr, hscr_len⟩ := LinkLayerTop.scratch_slice_ok MIN_FRAME (by rw [h60]; omega)
            obtain ⟨out', r, post_rep, hemit_scr⟩ := hemit_any s_scr (by rw [hscr_len, h60])
            have hemit_s1_now : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit lm.mem s1 s1.now s_scr = ok (s2, out') := by
              change lm.layer.emit s1 s1.now s_scr = ok (s2, out')
              rw [LinkLayerTop.emit_eq_at_now s1 now hnow_le_now1 s_scr]; exact hemit_scr
            have hle_scr : MIN_FRAME ≤ Slice.len (Array.repeat 96#usize 0#u8).to_slice := by
              have hsz : (Slice.len (Array.repeat 96#usize 0#u8).to_slice).val = 96 := by
                simp [Slice.len, Array.val_to_slice, Array.repeat_val]
              change MIN_FRAME.val ≤ (Slice.len (Array.repeat 96#usize 0#u8).to_slice).val
              omega
            have huns_real : lm.layer.unsent s1 now f = ok s2 := by
              change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent lm.mem s1 now f = _
              unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent
              rw [hno_adv, Std.bind_ok, ite_eq_right hne]
              unfold Link.drop_unsent
              rw [ite_eq_right hne, mem_owed_ref, Std.bind_ok, hitem, Std.bind_ok, hitem_c, post_len.run, Std.bind_ok]
              simp only [lift, Std.bind_ok, ite_eq_left hle_scr, hscr, uncurry_apply_pair, hemit_s1_now]
            let ev := _root_.Link.Calls.Ev.deviceRefusedOwn (readSendRefusal f) (.reply r (out'.val.map _root_.Link.ofWire))
            have hst_drop : _root_.Link.Calls.Step c q1 ev q2 :=
              ⟨q2.arp, q1.nd.missedDeadline, ⟨o_arp, rest_arp, hq_ow, post_rep.encodes, rfl⟩, rfl, by cases q1; rfl, inv1.shadow.bareIp_false⟩
            have hrun2 := runs_append hrun1 (runs_single hst_drop)
            have hkept2 := disabled_kept_extend hrun1 (runs_single hst_drop) hkept1
              (xs := [.down (.request ()), .unsent f])
              (by simp [Machines.Calls.tookBelow, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading]; cases f <;> rfl)
              (by simp [Machines.Calls.tookAbove, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
              (by simp [Machines.Calls.ups, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
              (by simp [Machines.Calls.downs, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading])
            exact ⟨s2, [ev], huns_real, ⟨q2, hrun2, hkept2, inv2⟩,
              (fun e he t' ht' => by simp at he; subst he; simp [ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.OwnRefused.time] at ht'),
              disabled_onTime hrun2 inv2 _ _⟩


end LinkLayerDisabledV6Eth
