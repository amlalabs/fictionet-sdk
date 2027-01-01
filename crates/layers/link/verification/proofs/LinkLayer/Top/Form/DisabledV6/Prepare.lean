import LinkLayer.Effect.Entry
import LinkLayer.Top.Deps.Wrap
import LinkLayer.Top.Form.PacketsUp
import LinkLayer.Top.Form.EventSetting
import LinkLayer.Top.Form.DisabledV6.PrepareOwed
import LinkLayer.Top.Form.FirstSolicit

/-! # `prepare` on Ethernet under MTU 1280

Nothing owed: an ARP request goes out, or nothing. A frame held or owed is `PrepareOwed`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open Machines Machines.Calls
open LinkLayerState LinkLayerArp LinkLayerTop LinkLayerDisabledV6Eth

set_option autoImplicit false

namespace LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory}

/-- `MeetsRfc.prepare` for `DisabledV6EthConfigRel c₀`. -/
theorem disabledV6EthConfigRel_prepare {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed} (now : U64)
    (hrel : DisabledV6EthConfigRel c₀ s l h) :
    DisabledV6EthConfigPreparePost c₀ s l h now := by
  obtain ⟨cs, body⟩ := hrel
  let c := effectiveConfig c₀ cs
  let q := cs.state
  have inv : DisabledV6EthInv c s q := body.inv
  obtain ⟨es_t, q1, hadv, hnow1_val, hle, hlt_max, hrun_t, hsil_t, hclk1, hnd1, hdups1, inv1, -⟩ :=
    disabled_tick inv now
  let now1 : U64 := if callNow now > s.now then callNow now else s.now
  let s1 : lm.State := { s with now := now1 }
  have hclk_eq := disabledV6EthConfig_clock_eq_max body.runs inv now
  have hnow_le_now1 : min now.val (U64.max - 1) ≤ now1.val := by rw [hnow1_val]; exact le_max_right _ _
  have hnot_due : ¬ (s1.now ≥ s1.due) := by
    change ¬ (now1 ≥ s.due); rw [inv.nd_empty.due_max]
    intro hge; have hge' : (core.num.U64.MAX).val ≤ now1.val := hge; have hlt' : now1.val < U64.max := hlt_max; rw [u64_max_val] at hge'; omega
  have hpr : LinkEffect.PreparePrune lm.mem s1 s1.now s1 := by
    by_cases hpos : s1.owed_len > 0#usize
    · exact .owed hpos (prune_owed_noop hnot_due inv1.shadow.owed_start_lt inv1.shadow.owed_len_le inv1.nd_empty.owed_no_nd)
    · exact .empty hpos
  have hsettle : LinkEffect.PrepareSettle lm.mem s now s1 s1 s1 :=
    { advance := hadv, timers := .early hnot_due, prune := hpr }
  have h60 : MIN_FRAME.val = 60 := by simp [MIN_FRAME]
  by_cases hheld : LinkEffect.deferredAt s1.deferred s1.now = true
  · exact disabledV6EthConfigRel_prepare_held body now1 s1 hnow1_val hrun_t hsil_t inv1 hsettle hnot_due hheld
  have hdef : LinkEffect.deferredAt s1.deferred s1.now = false := by simpa using hheld
  by_cases h0 : s1.owed_len = 0#usize
  · obtain ⟨o, s2_sh, es_rh, q2_sh, post_rh⟩ := request_header_spec inv1.shadow
    let s2 : lm.State := withMtu s.device_mtu s2_sh
    obtain ⟨hrh_real, hd2, hnd2, hdue2, ho2, hos2, hol2⟩ :=
      request_header_withMtu s.device_mtu (shadowLink s1) o s2_sh post_rh.run
    rw [withMtu_withMtu, withMtu_self inv1.s_link_mtu] at hrh_real
    have hsh_s2 : shadowLink s2 = s2_sh := by
      dsimp only [s2]; rw [shadowLink_withMtu]; have hdm : s2_sh.device_mtu = 1500#u32 := hd2
      dsimp only [shadowLink]; rw [← hdm]; exact withMtu_self (by rw [hdm, hnd2]; rfl)
    have hnow2 : s2.now = s1.now := congrArg (·.now) post_rh.frame
    have howedUp_v4 : ∀ u ∈ q2_sh.nd.owedUp.drop q1.nd.owedUp.length,
        ∃ nh silent, u = .unreachable nh silent ∧ nh.length = 4 := by
      cases (LinkEffect.request_header_effect lm.mem (shadowLink s1) o s2_sh).mp post_rh.run with
      | early _ =>
        have : q2_sh.nd.owedUp = q1.nd.owedUp := post_rh.inv.owed_up_eq.trans inv1.shadow.owed_up_eq.symm
        rw [this, List.drop_length]; simp
      | @scanned s_sc _ _ _ hfail hscan =>
        obtain ⟨s_sc', failed, hfail_r, htrace⟩ :=
          fail_due_arp_read (shadowLink s1) (shadowLink s1).now inv1.shadow.owed_up_start_lt inv1.shadow.owed_up_len_le
        rw [hfail_r, ok.injEq] at hfail; subst s_sc'
        have hup_s2 : s2_sh.owed_up = s_sc.owed_up ∧ s2_sh.owed_up_start = s_sc.owed_up_start ∧
            s2_sh.owed_up_len = s_sc.owed_up_len := by rw [hscan.frame]; exact ⟨rfl, rfl, rfl⟩
        have hscan_pref : ∀ {idx : Nat} {sx sz : lm.State} {ts : List U32},
            ArpFailureScan s1.now idx sx sz ts → sx.owed_up_start.val < sx.owed_up.val.length → sx.owed_up_len.val ≤ sx.owed_up.val.length →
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
            rw [hex', u'.queue, List.map_append, List.append_assoc]; simp [readOwedUp]
        have htr_ring : ∀ {idx : Nat} {a b : lm.State} {fs : List U32},
            ArpFailureScan s1.now idx a b fs → a.owed_up_start.val < a.owed_up.val.length → a.owed_up_len.val ≤ a.owed_up.val.length →
            ∀ u ∈ ((ringElems b.owed_up.val b.owed_up_start.val b.owed_up_len.val b.owed_up.val.length).map readOwedUp).drop
              ((ringElems a.owed_up.val a.owed_up_start.val a.owed_up_len.val a.owed_up.val.length).map readOwedUp).length,
            ∃ nh silent, u = .unreachable nh silent ∧ nh.length = 4 := by
          intro idx a b fs tr
          induction tr with
          | done _ => intro _ _ u hu; rw [List.drop_length] at hu; cases hu
          | skip _ _ _ ih => exact ih
          | @expire i sa su sf row tail upd htail_tr ih =>
            intro hst_a hlen_a u hu
            have hst_u : su.owed_up_start.val < su.owed_up.val.length := by rw [upd.places, upd.fields]; exact hst_a
            have hlen_u : su.owed_up_len.val ≤ su.owed_up.val.length := by rw [upd.places, upd.length]; exact upd.room
            have hl_u_eq : (ringElems su.owed_up.val su.owed_up_start.val su.owed_up_len.val su.owed_up.val.length).map readOwedUp =
                (ringElems sa.owed_up.val sa.owed_up_start.val sa.owed_up_len.val sa.owed_up.val.length).map readOwedUp ++
                  [.unreachable (bytes4 row.address) true] := by rw [upd.queue, List.map_append]; simp [readOwedUp]
            obtain ⟨ex, hex⟩ := hscan_pref htail_tr hst_u hlen_u
            rw [hex, hl_u_eq, List.append_assoc, List.drop_left] at hu
            rcases List.mem_cons.mp hu with rfl | hmem
            · exact ⟨bytes4 row.address, true, rfl, by simp [bytes4, Wire.beBytes]⟩
            · exact ih hst_u hlen_u u (by rw [hex, List.drop_left]; exact hmem)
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
        q_own_nil := inv1.nd_empty.q_own_nil
        q_dups_nil := by
          cases hd : q2_sh.dups with
          | nil => rfl
          | cons x _ =>
            exfalso
            obtain ⟨o, ho, -⟩ := (post_rh.inv.dups_mem x.1).mp ⟨x.2, by rw [hd]; exact List.mem_cons_self⟩
            have h0v : s2_sh.nd.own_len.val = 0 := by rw [hnd2]; change s1.nd.own_len.val = 0; rw [inv1.nd_empty.own_len_zero]; rfl
            simp [h0v] at ho
        q_cache_none := inv1.nd_empty.q_cache_none, q_routers_none := inv1.nd_empty.q_routers_none
        q_owedNa_nil := inv1.nd_empty.q_owedNa_nil, q_owedNs_nil := inv1.nd_empty.q_owedNs_nil
        q_enabled_none := inv1.nd_empty.q_enabled_none, q_rs_nil := inv1.nd_empty.q_rs_nil }
    have hsh_inv2 : StateInv (shadowCfg c) (shadowLink s2) (shadowState q2) := by
      have hq2_eq : shadowState q2 = { q2_sh with nd := { (shadowState q1).nd with owedUp := q2_sh.nd.owedUp } } := rfl
      rw [hsh_s2, hq2_eq]
      exact stateInv_replace_nd inv1.shadow post_rh.inv hnd2 hnow2
        hne2.owed_no_nd inv1.nd_empty.q_owedNa_nil
        (LinkLayerProgress.runs_keeps_deferrals post_rh.runs
          (LinkLayerProgress.no_deferred_of_below_nil fun e he => (post_rh.silent e he).below_nil))
    obtain ⟨es_fl, q2_fl, hrun_fl, hsil_fl, _, hfresh_fl, inv2_sh', hnd2_fl, hdups2_fl, -⟩ :=
      disabled_flush_arp hsh_inv2 inv1.q_ipv6_disabled inv1.q_missed_false inv1.q_link_mtu hne2
    have hcap2 : ResolutionCapacity (shadowLink s2) := by
      rw [hsh_s2]; exact request_header_preserves_resolution_capacity inv1.shadow post_rh.run inv1.cap
    have hs2_nd_rh : s2.nd = s1.nd := by
      have h1 : s2.nd = { s2_sh.nd with link_mtu := s.device_mtu } := rfl
      have h2 : (shadowLink s1).nd = { s.nd with link_mtu := 1500#u32 } := rfl
      rw [h1, hnd2, h2]; have hlm := inv.s_link_mtu; dsimp only [s1]
      generalize s.nd = nd0 at hlm ⊢; cases nd0; simp only at hlm ⊢; subst hlm; rfl
    have inv2 : DisabledV6EthInv c s2 q2_fl :=
      mk_disabled_inv inv1 rfl hs2_nd_rh hdue2 (by rw [hnow2]; exact hlt_max) hne2.owed_no_nd
        (by rw [hnd2_fl]; exact inv1.q_link_mtu) (by rw [hnd2_fl]; exact inv1.q_ipv6_disabled)
        (by rw [hnd2_fl]; exact inv1.q_missed_false) (by rw [hnd2_fl]; exact hne2.q_own_nil)
        (by rw [hdups2_fl]; exact hne2.q_dups_nil) (by rw [hnd2_fl]; exact hne2.q_cache_none)
        (by rw [hnd2_fl]; exact hne2.q_routers_none) (by rw [hnd2_fl]; exact hne2.q_owedNa_nil)
        (by rw [hnd2_fl]; exact hne2.q_owedNs_nil) (by rw [hnd2_fl]; exact hne2.q_enabled_none)
        (by rw [hnd2_fl]; exact hne2.q_rs_nil) inv2_sh' hcap2 hfresh_fl
    have hprep : lm.layer.prepare s now = ok (o, s2) := by
      by_cases harp_lt : s1.now < s1.arp_due
      · have hrh_eff := (LinkEffect.request_header_effect lm.mem s1 o s2).mp hrh_real
        generalize s2 = s2' at hrh_eff
        cases hrh_eff with
        | early _ => exact (LinkEffect.prepare_effect lm.mem s now none s1).mpr (.idle hsettle hdef h0 hnot_due (.quiet harp_lt))
        | scanned hge _ _ => exact absurd harp_lt hge
      · exact (LinkEffect.prepare_effect lm.mem s now o s2).mpr (.idle hsettle hdef h0 hnot_due (.request harp_lt hrh_real))
    have hrun_es := runs_append (runs_append hrun_t hrun_rh) hrun_fl
    have body2 : DisabledV6EthConfigRelBody c₀ s2 (l ++ (es_t ++ es_rh' ++ es_fl).map LinkConfigEv.normal) h { cs with state := q2_fl } := by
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
      simpa only [List.append_nil] using body.extend_normal hrun_es (xs := [])
        (by
          change ((es_t ++ es_rh') ++ es_fl).flatMap (_root_.Link.Calls.rfc c).below = _
          simp only [List.flatMap_append, ht_b, hb_rh', hf_b, hrh_b, List.append_nil]
          rfl)
        (by
          change ((es_t ++ es_rh') ++ es_fl).flatMap (_root_.Link.Calls.rfc c).above = _
          simp only [List.flatMap_append, ht_a, ha_rh', hf_a, List.append_nil]
          rfl)
        (by
          change List.Forall₂ _ _ (((es_t ++ es_rh') ++ es_fl).flatMap (_root_.Link.Calls.rfc c).up)
          simp only [List.flatMap_append, ht_u, hu_rh', hf_u, List.append_nil]
          exact .nil)
        (by
          change List.Forall₂ _ _ (((es_t ++ es_rh') ++ es_fl).flatMap (_root_.Link.Calls.rfc c).down)
          simp only [List.flatMap_append, ht_d, hd_rh', hf_d, hrh_d, List.append_nil]
          exact .nil) inv2
    have hat2 : (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now)
        ((es_t ++ es_rh' ++ es_fl).map LinkConfigEv.normal) :=
      disabledV6EthConfig_at_map_normal fun e he t' ht' => by
        rw [hclk_eq, ← hnow1_val]
        have ht0 : (_root_.Link.Calls.rfc c).time e = some t' := ht'
        rcases List.mem_append.mp he with h1 | h3
        · rcases List.mem_append.mp h1 with h1a | h2
          · rcases (hsil_t e h1a).2.2.2.2 with hnone | hsome
            · rw [hnone] at ht0; cases ht0
            · rw [hsome] at ht0; exact Option.some.inj ht0.symm
          · obtain ⟨e0, he0, hte0, -⟩ := ht_rh' e h2
            rw [hte0] at ht0
            rcases (post_rh.silent e0 he0).time_eq with hnone | hsome
            · rw [hnone] at ht0; cases ht0
            · rw [hsome] at ht0; exact Option.some.inj ht0.symm
        · have ht_fl := (hsil_fl e h3).time_eq
          rw [ht_fl] at ht0
          have hclk2 : q2.arp.clock = now1.val := by
            have hce := hsh_inv2.clock_eq; change q2.arp.clock = s2.now.val at hce; rw [hce, hnow2]
          rw [hclk2] at ht0; exact Option.some.inj ht0.symm
    refine ⟨o, s2, (es_t ++ es_rh' ++ es_fl).map LinkConfigEv.normal, hprep,
      ⟨{ cs with state := q2_fl }, body2⟩, hat2, ?_, ?_, linkConfigKept_quiet_no_setting body.kept body2.kept (fun e he => by simp at he; rcases he with ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩ <;> exact ⟨_, rfl⟩)⟩
    · intro hd ho_eq; subst ho_eq
      obtain ⟨rfl, idx, hwanted, hidx_lt⟩ := post_rh.some_header _ rfl
      have hrecheck_sh := (request_header_some_post inv1.shadow post_rh.run).1
      have hs2_eq_self : withMtu s.device_mtu (shadowLink s2) = s2 := withMtu_self inv2.s_link_mtu
      have hrecheck_real : Link.request_header lm.mem s2 = ok (some ⟨MIN_FRAME, (), 0#usize⟩, s2) := by
        obtain ⟨hr, -⟩ := request_header_withMtu s.device_mtu (shadowLink s2) _ (shadowLink s2)
          (by rw [hsh_s2]; exact hrecheck_sh)
        rwa [hs2_eq_self] at hr
      have emptyQueue : s2.owed_len = 0#usize := by dsimp only [s2, withMtu]; rw [hol2]; exact h0
      have heldClock : min now.val (U64.max - 1) ≤ s2.now.val := by rw [hnow2]; exact hnow_le_now1
      have ownLength : s2.nd.own_len.val ≤ 4 := by rw [inv2.nd_empty.own_len_zero]; decide
      have output := arp_output_at ownLength now heldClock emptyQueue
        (nd_ready_len_zero inv2.nd_empty) hrecheck_real
      have projectRequest (out : Slice U8) (hout_len : out.length = MIN_FRAME.val) :
          ∃ s3 out' es q3 flushed qf,
            lm.layer.emit s2 now out = ok (s3, out') ∧ out'.length = 60 ∧
            Machines.Rfc.Runs (fun x => x = q2_fl) (_root_.Link.Calls.Step c) es q3 ∧
            es.flatMap (_root_.Link.Calls.rfc c).below = [] ∧
            es.flatMap (_root_.Link.Calls.rfc c).above = [] ∧
            es.flatMap (_root_.Link.Calls.rfc c).up = [] ∧
            es.flatMap (_root_.Link.Calls.rfc c).down = [.frame (out'.val.map _root_.Link.ofWire)] ∧
            (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some s2.now.val) ∧
            Machines.Rfc.Runs (fun x => x = q3) (_root_.Link.Calls.Step c) flushed qf ∧
            (∀ e ∈ flushed, LinkSilentStamped c s2.now.val e) ∧ DisabledV6EthInv c s3 qf := by
        obtain ⟨s3_sh, out', es_wr, q3_sh, post_wr⟩ :=
          write_request_spec inv2.shadow idx (by rw [hsh_s2]; exact hwanted) hidx_lt out (by rw [h60] at hout_len; exact hout_len)
        let s3 : lm.State := withMtu s.device_mtu s3_sh
        obtain ⟨hwr_real, hd3, hnd3, hdue3, ho3, hos3, hol3⟩ :=
          write_request_withMtu s.device_mtu (shadowLink s2) out s3_sh out' post_wr.run
        rw [hs2_eq_self] at hwr_real
        have hsh_s3 : shadowLink s3 = s3_sh := by
          dsimp only [s3]; rw [shadowLink_withMtu]; have hdm : s3_sh.device_mtu = 1500#u32 := hd3
          dsimp only [shadowLink]; rw [← hdm]; exact withMtu_self (by rw [hdm, hnd3]; rfl)
        have hemit_real : lm.layer.emit s2 now out = ok (s3, out') := (output.1 out).trans hwr_real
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
                  cases e <;> simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps]; rename_i se; cases se <;> simp
                cases hdl : (_root_.Link.Calls.rfc (shadowCfg c)).down e with
                | nil => exact absurd hdl hde
                | cons d0 rest =>
                  have hrest : rest = [] := by rw [hdl] at hlen_le1; cases rest with | nil => rfl | cons _ _ => simp at hlen_le1
                  subst hrest; have hd0 := hmem_e d0 (by rw [hdl]; exact List.mem_cons_self); subst hd0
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
            q_own_nil := inv2.nd_empty.q_own_nil
            q_dups_nil := by
              cases hd : q3_sh.dups with
              | nil => rfl
              | cons x _ =>
                exfalso
                obtain ⟨o, ho, -⟩ := (post_wr.inv.dups_mem x.1).mp ⟨x.2, by rw [hd]; exact List.mem_cons_self⟩
                have h0v : s3_sh.nd.own_len.val = 0 := by rw [hnd3]; change s2.nd.own_len.val = 0; rw [inv2.nd_empty.own_len_zero]; rfl
                simp [h0v] at ho
            q_cache_none := inv2.nd_empty.q_cache_none, q_routers_none := inv2.nd_empty.q_routers_none
            q_owedNa_nil := inv2.nd_empty.q_owedNa_nil, q_owedNs_nil := inv2.nd_empty.q_owedNs_nil
            q_enabled_none := inv2.nd_empty.q_enabled_none, q_rs_nil := inv2.nd_empty.q_rs_nil }
        have hsh_inv3 : StateInv (shadowCfg c) (shadowLink s3) (shadowState q3) := by
          have hq3_eq : shadowState q3 = { q3_sh with nd := { (shadowState q2_fl).nd with owedUp := q3_sh.nd.owedUp } } := rfl
          rw [hsh_s3, hq3_eq]
          exact stateInv_replace_nd inv2.shadow post_wr.inv hnd3 post_wr.now_eq
            hne3.owed_no_nd inv2.nd_empty.q_owedNa_nil
            (LinkLayerProgress.runs_keeps_deferrals post_wr.runs
              (LinkLayerProgress.no_deferred_of_flatMap_below post_wr.below_out (by simp)))
        obtain ⟨es_fl3, q3_fl, hrun_fl3, hsil_fl3, _, hfresh_fl3, inv3_sh', hnd3_fl, hdups3_fl, -⟩ :=
          disabled_flush_arp hsh_inv3 inv2.q_ipv6_disabled inv2.q_missed_false inv2.q_link_mtu hne3
        have hcap3 : ResolutionCapacity (shadowLink s3) := by
          obtain ⟨shadowEmit, _⟩ := emit_shadow_comm inv2 now out s3 out' hemit_real
          exact LinkLayerResCap.emit_preserves_resolution_capacity inv2.cap shadowEmit
        have hs3_nd : s3.nd = s2.nd := by
          have h1 : s3.nd = { s3_sh.nd with link_mtu := s.device_mtu } := rfl
          have h2 : (shadowLink s2).nd = { s2.nd with link_mtu := 1500#u32 } := rfl
          rw [h1, hnd3, h2]; have hlm := inv2.s_link_mtu
          generalize s2.nd = nd0 at hlm ⊢; cases nd0; simp only at hlm ⊢; subst hlm; rfl
        have inv3 : DisabledV6EthInv c s3 q3_fl :=
          mk_disabled_inv inv2 rfl hs3_nd hdue3 (by dsimp only [s3, withMtu]; rw [post_wr.now_eq]; exact inv2.now_lt_max)
            hne3.owed_no_nd (by rw [hnd3_fl]; exact inv2.q_link_mtu)
            (by rw [hnd3_fl]; exact inv2.q_ipv6_disabled) (by rw [hnd3_fl]; exact inv2.q_missed_false)
            (by rw [hnd3_fl]; exact hne3.q_own_nil) (by rw [hdups3_fl]; exact hne3.q_dups_nil)
            (by rw [hnd3_fl]; exact hne3.q_cache_none) (by rw [hnd3_fl]; exact hne3.q_routers_none)
            (by rw [hnd3_fl]; exact hne3.q_owedNa_nil) (by rw [hnd3_fl]; exact hne3.q_owedNs_nil)
            (by rw [hnd3_fl]; exact hne3.q_enabled_none) (by rw [hnd3_fl]; exact hne3.q_rs_nil)
            inv3_sh' hcap3 hfresh_fl3
        have clock : q3.arp.clock = s2.now.val := by
          have runClock := hsh_inv3.clock_eq; change q3.arp.clock = s3.now.val at runClock
          rw [runClock]; exact congrArg (·.val) post_wr.now_eq
        refine ⟨s3, out', es_wr', q3, es_fl3, q3_fl, hemit_real, post_wr.out_len, hrun_wr,
          hb_wr'.trans post_wr.below_out, ha_wr', hu_wr', hd_wr'.trans post_wr.down_frame,
          (fun e he => by obtain ⟨e0, he0, time, -⟩ := ht_wr' e he; rw [time]; exact post_wr.time_ok e0 he0),
          hrun_fl3, (fun e he => by rw [← clock]; exact hsil_fl3 e he), inv3⟩
      have hclk2 : (linkConfigRfc c₀).clock (l ++ (es_t ++ es_rh' ++ es_fl).map LinkConfigEv.normal) now = s2.now.val := by
        rw [disabledV6EthConfig_clock_eq_max body2.runs body2.inv now, Nat.max_eq_left heldClock]
      refine ⟨by rw [h60]; omega, by rw [h60]; omega, disabledV6EthConfig_onTime body2.runs body2.inv _ _, ?_, ?_,
        disabledV6EthConfigRel_deferred _ heldClock ⟨{ cs with state := q2_fl }, body2⟩⟩
      · intro out hout_len
        obtain ⟨s3, out', es_wr', q3, es_fl3, q3_fl, hemit_real, hlen, hrun_wr,
          hb_wr', ha_wr', hu_wr', hd_wr', htime, hrun_fl3, hsil_fl3, inv3⟩ := projectRequest out hout_len
        have body3 := body2.extend_normal (runs_append hrun_wr hrun_fl3) (xs := [.down (.unit () out'.val)])
          (by have hf_b : es_fl3.flatMap (_root_.Link.Calls.rfc c).below = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_fl3 e he).below_nil
              change (es_wr' ++ es_fl3).flatMap (_root_.Link.Calls.rfc c).below = _
              simp only [List.flatMap_append, hb_wr', hf_b, List.append_nil]; rfl)
          (by have hf_a : es_fl3.flatMap (_root_.Link.Calls.rfc c).above = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_fl3 e he).above_nil
              change (es_wr' ++ es_fl3).flatMap (_root_.Link.Calls.rfc c).above = _
              simp only [List.flatMap_append, ha_wr', hf_a, List.append_nil]; rfl)
          (by have hf_u : es_fl3.flatMap (_root_.Link.Calls.rfc c).up = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_fl3 e he).up_nil
              change List.Forall₂ _ _ ((es_wr' ++ es_fl3).flatMap (_root_.Link.Calls.rfc c).up)
              simp only [List.flatMap_append, hu_wr', hf_u, List.append_nil]; exact .nil)
          (by have hf_d : es_fl3.flatMap (_root_.Link.Calls.rfc c).down = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_fl3 e he).down_nil
              change List.Forall₂ _ _ ((es_wr' ++ es_fl3).flatMap (_root_.Link.Calls.rfc c).down)
              simp only [List.flatMap_append, hd_wr', hf_d, List.append_nil]
              exact .cons (by simp [_root_.Link.Calls.linkReading]) .nil) inv3
          (.inr fun e there => (List.mem_append.mp there).elim
            (plainFrame_of_short hrun_wr hb_wr' (by simp [hd_wr', hlen.le]) e)
            fun last => plainFrame_of_silent (hsil_fl3 e last).below_nil (hsil_fl3 e last).down_nil)
        exact ⟨s3, out', (es_wr' ++ es_fl3).map LinkConfigEv.normal, hemit_real, by rw [h60]; exact hlen,
          ⟨{ cs with state := q3_fl }, body3⟩,
          (disabledV6EthConfig_at_map_normal fun e he t' ht' => by
            rw [hclk2]; have ht0 : (_root_.Link.Calls.rfc c).time e = some t' := ht'
            rcases List.mem_append.mp he with h1 | h2
            · rcases htime e h1 with hnone | hsome
              · rw [hnone] at ht0; cases ht0
              · rw [hsome] at ht0; exact Option.some.inj ht0.symm
            · rw [(hsil_fl3 e h2).time_eq] at ht0; exact Option.some.inj ht0.symm),
          disabledV6EthConfig_onTime body3.runs body3.inv _ _, linkConfigKept_logs_no_setting body2.kept body3.kept (fun e he => by simp at he; rcases he with ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩ <;> exact ⟨_, rfl⟩) (by simp)⟩
      · intro f
        obtain ⟨scr, bk, hscr, hscr_len⟩ := LinkLayerTop.scratch_slice_ok MIN_FRAME (by rw [h60]; decide)
        obtain ⟨s3, out', es_wr', q3, es_fl3, q3_fl, hemit_real, hlen, hrun_wr,
          hb_wr', ha_wr', hu_wr', hd_wr', htime, hrun_fl3, hsil_fl3, inv3⟩ := projectRequest scr hscr_len
        have huns_real : lm.layer.unsent s2 now f = ok s3 := by rw [output.2 f scr bk hscr, hemit_real, Std.bind_ok]; rfl
        have hruns_mem : ∀ {q_a q_b : _root_.Link.Calls.State} {es0 : List _root_.Link.Calls.Ev} {e0 : _root_.Link.Calls.Ev},
            Machines.Rfc.Runs (fun x => x = q_a) (_root_.Link.Calls.Step c) es0 q_b → e0 ∈ es0 →
            ∃ qa qb, _root_.Link.Calls.Step c qa e0 qb := by
          intro q_a q_b es0 e0 hr
          induction hr with
          | nil _ => intro hm; cases hm
          | snoc _ hst ih => intro hm; rcases List.mem_append.mp hm with h1 | h2; exact ih h1; rw [List.mem_singleton] at h2; subst h2; exact ⟨_, _, hst⟩
        obtain ⟨es_u, post_u⟩ :=
          LinkLayerTop.unsent_run_of_emit_run (c := c) (t := s2.now.val)
            hrun_wr hb_wr' ha_wr' hu_wr' hd_wr' htime
            (fun e he _ => by
              intro t a opts ip icmp r w heq; subst heq
              have hmem : _root_.Link.Calls.Down.frame w ∈ es_wr'.flatMap (_root_.Link.Calls.rfc c).down :=
                List.mem_flatMap.mpr ⟨_, he, by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps]⟩
              rw [hd_wr', List.mem_singleton] at hmem; cases hmem
              obtain ⟨_, _, hst_d⟩ := hruns_mem hrun_wr he
              obtain ⟨_, _, step⟩ := LinkStep.dadNs_iff.mp hst_d
              have := nd_wire_len_gt_60 step.encodes; simp [hlen] at this) f
        have body3 := body2.extend_normal (runs_append post_u.runs hrun_fl3) (xs := [.down (.request ()), .unsent f])
          (by have hf_b : es_fl3.flatMap (_root_.Link.Calls.rfc c).below = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_fl3 e he).below_nil
              change (es_u ++ es_fl3).flatMap (_root_.Link.Calls.rfc c).below = _
              simp only [List.flatMap_append, post_u.below_eq, hf_b, List.append_nil]
              cases f <;> rfl)
          (by have hf_a : es_fl3.flatMap (_root_.Link.Calls.rfc c).above = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_fl3 e he).above_nil
              change (es_u ++ es_fl3).flatMap (_root_.Link.Calls.rfc c).above = _
              simp only [List.flatMap_append, post_u.above_nil, hf_a, List.append_nil]; rfl)
          (by have hf_u : es_fl3.flatMap (_root_.Link.Calls.rfc c).up = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_fl3 e he).up_nil
              change List.Forall₂ _ _ ((es_u ++ es_fl3).flatMap (_root_.Link.Calls.rfc c).up)
              simp only [List.flatMap_append, post_u.up_nil, hf_u, List.append_nil]; exact .nil)
          (by have hf_d : es_fl3.flatMap (_root_.Link.Calls.rfc c).down = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_fl3 e he).down_nil
              change List.Forall₂ _ _ ((es_u ++ es_fl3).flatMap (_root_.Link.Calls.rfc c).down)
              simp only [List.flatMap_append, post_u.down_eq, hf_d, List.append_nil]
              exact .cons (by simp [_root_.Link.Calls.linkReading]) .nil) inv3
        exact ⟨s3, (es_u ++ es_fl3).map LinkConfigEv.normal, huns_real, ⟨{ cs with state := q3_fl }, body3⟩,
          (disabledV6EthConfig_at_map_normal fun e he t' ht' => by
            rw [hclk2]; have ht0 : (_root_.Link.Calls.rfc c).time e = some t' := ht'
            rcases List.mem_append.mp he with h1 | h2
            · rcases post_u.time_ok e h1 with hnone | hsome
              · rw [hnone] at ht0; cases ht0
              · rw [hsome] at ht0; exact Option.some.inj ht0.symm
            · rw [(hsil_fl3 e h2).time_eq] at ht0; exact Option.some.inj ht0.symm),
          disabledV6EthConfig_onTime body3.runs body3.inv _ _, linkConfigKept_logs_no_setting body2.kept body3.kept (fun e he => by simp at he; rcases he with ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩ <;> exact ⟨_, rfl⟩) (by simp)⟩
    · intro hnone; subst hnone
      refine ⟨disabledV6EthConfig_onTime body2.runs body2.inv _ _,
        fun _ => ⟨fun _ _ _ => linkConfig_not_due_without_ipv6 body2.runs body2.inv,
          fun w hw hw_max _ => ?_⟩⟩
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
        simp [ringElems, owedArps] at hrel_a; exact hrel_a
      have hq_up_nil : q2_fl.nd.owedUp = [] := by
        change (shadowState q2_fl).nd.owedUp = []
        rw [inv2.shadow.owed_up_eq, show (shadowLink s2).owed_up_len = 0#usize from hup0]
        simp [ringElems]
      exact ⟨{ cs with state := q2_fl }, body2.runs, ⟨⟨hq_owed_nil, inv2.fresh⟩, hq_up_nil, inv2.q_missed_false,
        fun hc => by rw [inv2.q_ipv6_disabled] at hc; cases hc⟩⟩
  · exact disabledV6EthConfigRel_prepare_owed body now1 s1 rfl hnow1_val hlt_max hrun_t hsil_t inv1 hsettle hdef h0

/-- The exact prepared Link and chosen log keep the reached ARP record. -/
theorem DisabledV6EthConfigRel.prepare_arp_record {c₀ : _root_.Link.Calls.Config}
    {before after : lm.State} {now : U64} {offer : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    {start events : List LinkConfigEv} {crossed : LinkCrossed}
    (prior : DisabledV6EthConfigRel c₀ before start crossed)
    (returned : DisabledV6EthConfigRel c₀ after (start ++ events) crossed)
    (normal : ∀ ev ∈ events, ∃ ordinary, ev = .normal ordinary)
    (ran : lm.layer.prepare before now = ok (offer, after)) (within : after.now.val < U64.max)
    (record : LinkArpRecord c₀ before start) : LinkArpRecord c₀ after (start ++ events) := by
  obtain ⟨cs, here⟩ := prior
  obtain ⟨next, there⟩ := returned
  refine arp_record_of_no_frame (tail := []) here.kept (by simpa only [List.append_nil] using there.kept)
    normal (by simp) ?_ ?_ record
  · intro old out oldRun outRun entry member earlier held
    rw [(linkConfigRuns_agree oldRun here.runs).2.arp_eq] at earlier
    rw [(linkConfigRuns_agree outRun there.runs).2.arp_eq] at member
    have fresh := there.inv.fresh entry member
    have bound : after.now.val < entry.2.merged + before.keep_ms.val := by
      change (shadowLink after).now.val < entry.2.merged + (shadowLink before).keep_ms.val
      rw [← here.inv.shadow.station_timeout, ← there.inv.shadow.clock_eq]
      exact fresh
    exact (prepare_keeps_arp_rows (q := cs.state) ran).1 entry
      (here.inv.shadow.arp_entry_held_at earlier held bound within)
  · intro old _ _ _ asked known row member at_ stamp
    exact asked ((prepare_keeps_arp_rows (q := old.state) ran).2 known row member at_ stamp)

#print axioms DisabledV6EthConfigRel.prepare_arp_record

private theorem DisabledV6EthConfigRel.output_arp_record {c₀ : _root_.Link.Calls.Config}
    {before after : lm.State}
    {start events : List LinkConfigEv} {crossed tail : LinkCrossed}
    (prior : DisabledV6EthConfigRel c₀ before start crossed)
    (returned : DisabledV6EthConfigRel c₀ after (start ++ events) (crossed ++ tail))
    (normal : ∀ ev ∈ events, ∃ ordinary, ev = .normal ordinary)
    (noFrame : ∀ frame, .below frame ∉ tail)
    (rows : ArpOutputRecord before after) (within : after.now.val < U64.max)
    (record : LinkArpRecord c₀ before start) : LinkArpRecord c₀ after (start ++ events) := by
  obtain ⟨cs, here⟩ := prior
  obtain ⟨next, there⟩ := returned
  have kept := here.kept
  have keptAfter := there.kept
  refine arp_record_of_no_frame kept keptAfter normal noFrame ?_ ?_ record
  · intro old out oldRun outRun entry member earlier held
    rw [(linkConfigRuns_agree oldRun here.runs).2.arp_eq] at earlier
    rw [(linkConfigRuns_agree outRun there.runs).2.arp_eq] at member
    have fresh := there.inv.fresh entry member
    have bound : after.now.val < entry.2.merged + before.keep_ms.val := by
      change (shadowLink after).now.val < entry.2.merged + (shadowLink before).keep_ms.val
      rw [← here.inv.shadow.station_timeout, ← there.inv.shadow.clock_eq]
      exact fresh
    exact rows.pairs after.now entry (here.inv.shadow.arp_entry_held_at earlier held bound within)
  · intro prior out _ outRun asked known row member at_ stamp
    rcases rows.requests prior.state known row member at_ stamp with earlier | newStamp
    · exact asked earlier
    · rw [(linkConfigRuns_agree outRun there.runs).2.arp_eq]
      exact arp_record_of_pending_attempt there.runs there.inv.shadow rfl member newStamp.1 newStamp.2 stamp

/-- A native Link output keeps its ARP pairs, and the request stamp it
actually writes has the same address and time in the selected log. -/
theorem DisabledV6EthConfigRel.emit_arp_record {c₀ : _root_.Link.Calls.Config}
    {before after : lm.State} {now : U64} {buffer wire : Slice U8}
    {start events : List LinkConfigEv} {crossed : LinkCrossed}
    (prior : DisabledV6EthConfigRel c₀ before start crossed)
    (returned : DisabledV6EthConfigRel c₀ after (start ++ events)
      (crossed ++ [.down (.unit () wire.val)]))
    (normal : ∀ ev ∈ events, ∃ ordinary, ev = .normal ordinary)
    (ran : lm.layer.emit before now buffer = ok (after, wire)) (within : after.now.val < U64.max)
    (record : LinkArpRecord c₀ before start) : LinkArpRecord c₀ after (start ++ events) :=
  prior.output_arp_record returned normal (by simp) (emit_arp_rows ran).to_record within record

/-- Wrapping an actual transport frame retains the ARP record of the selected output run. -/
theorem DisabledV6EthConfigRel.wrap_arp_record {c₀ : _root_.Link.Calls.Config}
    {before after : lm.State} {now : U64} {buffer wire : Slice U8}
    {request : fictionet_interface_packets.Frame U32} {body padded : List U8}
    {start events : List LinkConfigEv} {crossed : LinkCrossed}
    (prior : DisabledV6EthConfigRel c₀ before start crossed)
    (returned : DisabledV6EthConfigRel c₀ after (start ++ events)
      (crossed ++ [.above (.unit request body), .down (.unit () padded)]))
    (normal : ∀ ev ∈ events, ∃ ordinary, ev = .normal ordinary)
    (ran : lm.layer.wrap before now request buffer = ok (after, wire)) (within : after.now.val < U64.max)
    (record : LinkArpRecord c₀ before start) : LinkArpRecord c₀ after (start ++ events) :=
  prior.output_arp_record returned normal (by simp) (wrap_arp_rows ran).to_record within record

/-- Discarding a prepared Ethernet frame preserves the record on the actual
unsent suffix, including any internal request attempt. -/
theorem DisabledV6EthConfigRel.unsent_arp_record {c₀ : _root_.Link.Calls.Config}
    {before after : lm.State} {now : U64} {why : fictionet_interface_datagrams.SendRefusal}
    {start events : List LinkConfigEv} {crossed tail : LinkCrossed}
    (prior : DisabledV6EthConfigRel c₀ before start crossed)
    (returned : DisabledV6EthConfigRel c₀ after (start ++ events) (crossed ++ tail))
    (normal : ∀ ev ∈ events, ∃ ordinary, ev = .normal ordinary)
    (noFrame : ∀ frame, .below frame ∉ tail)
    (ran : lm.layer.unsent before now why = ok after) (within : after.now.val < U64.max)
    (record : LinkArpRecord c₀ before start) : LinkArpRecord c₀ after (start ++ events) :=
  prior.output_arp_record returned normal noFrame (LinkLayerArp.unsent_arp_record ran) within record

/-- Deferral can move Link's clock without writing any ARP row. -/
theorem DisabledV6EthConfigRel.deferred_arp_record {c₀ : _root_.Link.Calls.Config}
    {before after : lm.State} {now : U64}
    {start events : List LinkConfigEv} {crossed tail : LinkCrossed}
    (prior : DisabledV6EthConfigRel c₀ before start crossed)
    (returned : DisabledV6EthConfigRel c₀ after (start ++ events) (crossed ++ tail))
    (normal : ∀ ev ∈ events, ∃ ordinary, ev = .normal ordinary)
    (noFrame : ∀ frame, .below frame ∉ tail)
    (ran : lm.layer.deferred before now = ok after) (within : after.now.val < U64.max)
    (record : LinkArpRecord c₀ before start) : LinkArpRecord c₀ after (start ++ events) := by
  obtain rfl := Library.ok_inj ((LinkEffect.deferred_eq lm.mem before now).symm.trans ran)
  have rows : (LinkEffect.markDeferred (LinkEffect.advancedLink before now)).neighbours = before.neighbours := rfl
  exact prior.output_arp_record returned normal noFrame (ArpOutputRows.of_rows rows).to_record within record

/-- The upper call keeps the rows, interpreted at the clock of its returned history. -/
theorem DisabledV6EthConfigRel.call_arp_record {c₀ : _root_.Link.Calls.Config}
    {before after : lm.State} {now : U64}
    {request : fictionet_interface_packets.LinkCall} {answer : fictionet_interface_packets.LinkAnswer}
    {start events : List LinkConfigEv} {crossed : LinkCrossed}
    (prior : DisabledV6EthConfigRel c₀ before start crossed)
    (returned : DisabledV6EthConfigRel c₀ after (start ++ events) (crossed ++ [.above (.call request), .up (.answer answer)]))
    (normal : ∀ ev ∈ events, ∃ ordinary, ev = .normal ordinary)
    (ran : Link.call lm.mem before now request = ok (answer, after)) (within : after.now.val < U64.max)
    (record : LinkArpRecord c₀ before start) : LinkArpRecord c₀ after (start ++ events) :=
  prior.output_arp_record returned normal (by simp) (ArpOutputRows.of_rows (call_keeps_arp_rows ran)).to_record within record

#print axioms DisabledV6EthConfigRel.call_arp_record
#print axioms DisabledV6EthConfigRel.deferred_arp_record
#print axioms DisabledV6EthConfigRel.unsent_arp_record
#print axioms DisabledV6EthConfigRel.emit_arp_record
#print axioms DisabledV6EthConfigRel.wrap_arp_record

end LinkLayerForm
