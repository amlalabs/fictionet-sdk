import LinkLayer.Lemmas.NoHangs.SilentArp
import LinkLayer.Top.Form.Agree
import LinkLayer.Top.Form.PacketsUp
import LinkLayer.Top.Form.EventSetting
import LinkLayer.Top.Form.DisabledV6.Pull
import LinkLayer.Lemmas.Nd.ConfirmAbsent

/-! # `refused`, `pull`, `want` and `call` on Ethernet under MTU 1280 -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open Machines Machines.Calls
open LinkLayerState LinkLayerArp LinkLayerTop LinkLayerDisabledV6Eth

set_option autoImplicit false

namespace LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory}

/-- Helper: lift `(_root_.Link.Calls.rfc _).At` across `List.map LinkConfigEv.normal`. -/
theorem disabledV6EthConfig_at_map_normal {c₀ : _root_.Link.Calls.Config}
    {es : List _root_.Link.Calls.Ev} {t : Nat}
    (hat : ∀ e ∈ es, ∀ t', (_root_.Link.Calls.rfc c₀).time e = some t' → t' = t) :
    (linkConfigRfc c₀).At t (es.map LinkConfigEv.normal) := by
  intro e he t' ht'
  obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
  exact hat e0 he0 t' ht'

private theorem retry_after_pop_no_router_cfg (s : lm.State) (start len : Usize)
    (empty : ∀ r ∈ s.nd.routers.val, r.address = 0#u128)
    (told : s.nd.router_told = 0#u128) (next : s.nd.router_next = 0#usize) :
    LinkEffect.retryAfterPop lm.mem s { s with owed_up_start := start, owed_up_len := len } =
      ok { s with owed_up_start := start, owed_up_len := len } := by
  let popped : lm.State := { s with owed_up_start := start, owed_up_len := len }
  change LinkEffect.retryAfterPop lm.mem s popped = ok popped
  have same : popped.medium = s.medium := rfl
  cases medium : s.medium with
  | Ip => exact LinkEffect.retryAfterPop_bare lm.mem medium same
  | Ethernet =>
    rw [LinkEffect.retryAfterPop_ethernet lm.mem medium same]
    by_cases full : s.owed_up_len = s.upward_notices
    · rw [ite_eq_left full, LinkLayerNdCore.default_router_eq _ (by rw [next]; decide),
        LinkLayerNdCore.selectedRouter_eq_zero empty, told, Std.bind_ok]
      rfl
    · rw [ite_eq_right full]

private theorem arpFailureScan_ring_cfg {now : U64} {idx : Nat} {s final : lm.State} {failed : List U32}
    (scan : ArpFailureScan now idx s final failed) :
    ringElems final.owed_up.val final.owed_up_start.val final.owed_up_len.val final.owed_up.val.length =
      ringElems s.owed_up.val s.owed_up_start.val s.owed_up_len.val s.owed_up.val.length ++
        failed.map OwedUp.Unreachable4 := by
  induction scan with
  | done _ => simp
  | skip _ _ _ ih => exact ih
  | expire step _ ih =>
    rw [ih, step.queue, List.append_assoc]; rfl

/-- `refused` continuation for `DisabledV6EthConfigRel c₀`. -/
theorem disabledV6EthConfigRel_refused_with_arp_record {c₀ : _root_.Link.Calls.Config} {s : lm.State}
    {l : List LinkConfigEv} {h : LinkCrossed} (now : U64) (why : fictionet_interface_packets.Taken)
    (hrel : DisabledV6EthConfigRel c₀ s l h) :
    ∃ s'' es', lm.takes.refused s now why = ok s'' ∧
      DisabledV6EthConfigRel c₀ s'' (l ++ es') (h ++ [.above (.refusal why)]) ∧
      (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es' ∧
      Machines.Calls.OnTime (linkConfigRfc c₀) l es'
        ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
      (∀ e ∈ es', ¬ e.IsSetting) ∧
      (LinkArpTableHeld c₀ s l → LinkArpTableHeld c₀ s'' (l ++ es')) ∧
      (LinkArpRequestsRecorded c₀ s l → LinkArpRequestsRecorded c₀ s'' (l ++ es')) := by
  obtain ⟨cs, body⟩ := hrel
  have inv := body.inv
  have hst : _root_.Link.Calls.Step (effectiveConfig c₀ cs) cs.state (.station .taken) cs.state :=
    LinkStep.station_iff.mpr ⟨cs.state.arp, cs.state.nd.missedDeadline,
      { station := rfl, missed := rfl, next := by cases cs.state; rfl,
        ip_not_nd := fun _ _ _ hc => (by cases hc), medium := Or.inl rfl }⟩
  have body' := body.extend_normal (runs_single hst)
    (xs := [.above (.refusal why)])
    (by simp [Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
    (by simp [Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading])
    (by simp [Machines.Calls.ups, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
    (by simp [Machines.Calls.downs, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
    inv
  exact ⟨s, [.normal (.station .taken)], rfl, ⟨cs, body'⟩,
    fun e he => by simp at he; subst he; simp [linkConfigRfc, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps],
    disabledV6EthConfig_onTime body'.runs body'.inv _ _, by simp,
    fun pairs => ⟨cs, body'.runs, pairs.read body.runs⟩,
    fun requests => ⟨cs, body'.runs, requests.read body.runs⟩⟩

theorem disabledV6EthConfigRel_refused {c₀ : _root_.Link.Calls.Config} {s : lm.State}
    {l : List LinkConfigEv} {h : LinkCrossed} (now : U64) (why : fictionet_interface_packets.Taken)
    (hrel : DisabledV6EthConfigRel c₀ s l h) :
    ∃ s'' es', lm.takes.refused s now why = ok s'' ∧
      DisabledV6EthConfigRel c₀ s'' (l ++ es') (h ++ [.above (.refusal why)]) ∧
      (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es' ∧
      Machines.Calls.OnTime (linkConfigRfc c₀) l es'
        ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
      ∀ e ∈ es', ¬ e.IsSetting := by
  obtain ⟨s'', es', run, rel, at_, on, plain, _, _⟩ := disabledV6EthConfigRel_refused_with_arp_record now why hrel
  exact ⟨s'', es', run, rel, at_, on, plain⟩

/-- The selected pull and refusal keep the ARP record on their exact logs. -/
theorem disabledV6EthConfigRel_pull_with_arp_record {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed} (now : U64)
    (hrel : DisabledV6EthConfigRel c₀ s l h) :
    ∃ p s' es, lm.takes.pull s now = ok (p, s') ∧
      DisabledV6EthConfigRel c₀ s' (l ++ es) (h ++ Machines.Calls.pulled p) ∧
      (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
      Machines.Calls.OnTime (linkConfigRfc c₀) l es
        ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
      (∀ x, p = .Up x → ∀ why, True → ∃ s'' es', lm.takes.refused s' now why = ok s'' ∧
        DisabledV6EthConfigRel c₀ s'' (l ++ es ++ es') (h ++ [.up (.record x), .above (.refusal why)]) ∧
        (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock (l ++ es) now) es' ∧
        Machines.Calls.OnTime (linkConfigRfc c₀) (l ++ es) es'
          ((linkConfigRfc c₀).clock (l ++ es) now) ((linkConfigRfc c₀).clock (l ++ es) now) ∧
        (∀ e ∈ es', ¬ e.IsSetting) ∧
        (LinkArpRecord c₀ s' (l ++ es) → LinkArpRecord c₀ s'' (l ++ es ++ es'))) ∧
      (∀ e ∈ es, ¬ e.IsSetting) ∧
      (LinkArpRecord c₀ s l → LinkArpRecord c₀ s' (l ++ es)) := by
  obtain ⟨cs, body⟩ := hrel
  let c := effectiveConfig c₀ cs
  let q := cs.state
  have inv : DisabledV6EthInv c s q := body.inv
  by_cases hfast : ((s.owed_up_len = 0#usize) && (now < s.due) && (now < s.arp_due)) = true
  · refine ⟨.Nothing, s, [], ?_, ⟨cs, by simpa [Machines.Calls.pulled] using body⟩,
      by simp [Machines.Rfc.At],
      disabledV6EthConfig_onTime (es := []) (by simpa using body.runs) inv _ _,
      (fun _ hc => by cases hc), (by simp),
      fun record => by simpa only [List.append_nil] using record⟩
    change Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull lm.mem s now = _
    unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
    simp only [hfast, ↓reduceIte]
  · have hfast_f : ((s.owed_up_len = 0#usize) && (now < s.due) && (now < s.arp_due)) = false :=
      Bool.eq_false_iff.mpr hfast
    obtain ⟨es_t, q1, hadv, hnow1_val, hle, hlt_max, hrun_t, hsil_t, hclk1, hnd1, hdups1, inv1, -⟩ :=
      disabled_tick inv now
    let now1 : U64 := if callNow now > s.now then callNow now else s.now
    let s1 : lm.State := { s with now := now1 }
    have hclk_eq := disabledV6EthConfig_clock_eq_max body.runs inv now
    have hnot_due : ¬ (now1 >= s1.due) := by
      change ¬ (now1 >= s.due)
      rw [inv.nd_empty.due_max]
      intro hge
      have hge' : (core.num.U64.MAX).val ≤ now1.val := hge
      have hlt' : now1.val < U64.max := hlt_max
      rw [u64_max_val] at hge'; omega
    obtain ⟨s2, es_a, q2, hscan_real, hrun_a, hsil_a, hd2, hnd2, hdue2, hnow2, ho2, hos2, hol2, inv2, keepsPairs, keepsRequests⟩ :
        ∃ s2 es_a q2,
          (if now1 >= s1.arp_due then Link.fail_due_arp lm.mem s1 now1 else ok s1) = ok s2 ∧
          Machines.Rfc.Runs (fun x => x = q1) (_root_.Link.Calls.Step c) es_a q2 ∧
          (∀ e ∈ es_a, (_root_.Link.Calls.rfc c).below e = [] ∧ (_root_.Link.Calls.rfc c).above e = [] ∧
            (_root_.Link.Calls.rfc c).up e = [] ∧ (_root_.Link.Calls.rfc c).down e = [] ∧
            ((_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some now1.val)) ∧
          s2.device_mtu = s1.device_mtu ∧ s2.nd = s1.nd ∧ s2.due = s1.due ∧ s2.now = now1 ∧
          s2.owed = s1.owed ∧ s2.owed_start = s1.owed_start ∧ s2.owed_len = s1.owed_len ∧
          DisabledV6EthInv c s2 q2 ∧
          (∀ entry, ArpEntryHasRow s1 entry → ArpEntryHasRow s2 entry) ∧
          (∀ state, ArpRequestsRecorded s1 state → ArpRequestsRecorded s2 state) := by
      by_cases harp : now1 >= s1.arp_due
      · obtain ⟨s2, failed, hread, trace⟩ :=
          fail_due_arp_read s1 now1 inv1.shadow.owed_up_start_lt inv1.shadow.owed_up_len_le
        obtain ⟨hread_sh, hd2, hnd2, hdue2, ho2, hos2, hol2⟩ :=
          fail_due_arp_withMtu 1500#u32 hread
        obtain ⟨s2_sh, failed_sh, hread_sh2, trace_sh⟩ :=
          fail_due_arp_read (shadowLink s1) now1 inv1.shadow.owed_up_start_lt inv1.shadow.owed_up_len_le
        have hs2_sh_eq : s2_sh = shadowLink s2 := ok.injEq.mp (hread_sh2.symm.trans hread_sh)
        subst hs2_sh_eq
        obtain ⟨es_sh, q_sh2, post_a⟩ := arp_failure_scan_runs trace_sh inv1.shadow rfl
        have hring_sh := arpFailureScan_ring_cfg trace_sh
        have hou_v4 : ∀ u ∈ q_sh2.nd.owedUp.drop q1.nd.owedUp.length, ∃ nh silent, u = .unreachable nh silent ∧ nh.length = 4 := by
          intro u hu
          have hq1_ou : q1.nd.owedUp = (ringElems (shadowLink s1).owed_up.val (shadowLink s1).owed_up_start.val
              (shadowLink s1).owed_up_len.val (shadowLink s1).owed_up.val.length).map readOwedUp := inv1.shadow.owed_up_eq
          rw [post_a.inv.owed_up_eq, hring_sh, List.map_append, hq1_ou, List.drop_left] at hu
          obtain ⟨item, hmem_i, rfl⟩ := List.mem_map.mp hu
          obtain ⟨addr, -, rfl⟩ := List.mem_map.mp hmem_i
          exact ⟨bytes4 addr, _, rfl, by simp [bytes4]⟩
        obtain ⟨es_a, hrun_a, hba, haa, hua, hda, hta⟩ :=
          project_arp_runs (c := c) inv1.shadow.bareIp_false inv1.q_ipv6_disabled inv1.q_missed_false
            (List.flatMap_eq_nil_iff.mpr fun e he => (post_a.silent e he).above_nil)
            (List.flatMap_eq_nil_iff.mpr fun e he => (post_a.silent e he).up_nil)
            (fun e he => Or.inl (post_a.silent e he).below_nil)
            (fun e he => Or.inl (post_a.silent e he).down_nil)
            hou_v4 post_a.runs
        let q2 : _root_.Link.Calls.State := { q_sh2 with nd := { q1.nd with owedUp := q_sh2.nd.owedUp } }
        have hnow2 : s2.now = now1 := congrArg (·.now) post_a.frame
        have hsh2 : StateInv (shadowCfg c) (shadowLink s2) (shadowState q2) := by
          have hsh_eq : shadowState q2 = { q_sh2 with nd := { (shadowState q1).nd with owedUp := q_sh2.nd.owedUp } } := rfl
          rw [hsh_eq]
          exact stateInv_replace_nd inv1.shadow post_a.inv
            (by dsimp [shadowLink, withMtu]; rw [hnd2])
            (by dsimp [shadowLink, withMtu]; exact hnow2)
            (by dsimp [shadowLink, withMtu]; rw [ho2, hos2, hol2]; exact inv1.nd_empty.owed_no_nd)
            inv1.nd_empty.q_owedNa_nil
            (LinkLayerProgress.runs_keeps_deferrals post_a.runs
              (LinkLayerProgress.no_deferred_of_below_nil fun e he => (post_a.silent e he).below_nil))
        have hcap2 : ResolutionCapacity (shadowLink s2) := trace_sh.preserves_capacity inv1.cap
        have hdups2 : q2.dups = [] := by
          cases hd : q_sh2.dups with
          | nil => rfl
          | cons x _ =>
            exfalso
            obtain ⟨o, ho, -⟩ := (post_a.inv.dups_mem x.1).mp ⟨x.2, by rw [hd]; exact List.mem_cons_self⟩
            have htake : (shadowLink s2).nd.own.val.take (shadowLink s2).nd.own_len.val = [] := by
              change s2.nd.own.val.take s2.nd.own_len.val = []
              rw [hnd2, inv1.nd_empty.own_len_zero]; rfl
            rw [htake] at ho; cases ho
        obtain ⟨es_f, q2', hrun_f, hsil_f, hclk_f, hfresh_f, hsh2', hnd_f, hdups_f, -⟩ :=
          disabled_flush_arp hsh2 inv1.q_ipv6_disabled inv1.q_missed_false (by rw [hd2]; exact inv1.q_link_mtu)
            { inv1.nd_empty with
              due_max := by rw [hdue2]; exact inv1.nd_empty.due_max
              own_len_zero := by rw [hnd2]; exact inv1.nd_empty.own_len_zero
              cache_empty := by rw [hnd2]; exact inv1.nd_empty.cache_empty
              routers_empty := by rw [hnd2]; exact inv1.nd_empty.routers_empty
              router_told_zero := by rw [hnd2]; exact inv1.nd_empty.router_told_zero
              router_next_zero := by rw [hnd2]; exact inv1.nd_empty.router_next_zero
              enabled_no := by rw [hnd2]; exact inv1.nd_empty.enabled_no
              solicit_at_max := by rw [hnd2]; exact inv1.nd_empty.solicit_at_max
              owed_no_nd := by rw [ho2, hos2, hol2]; exact inv1.nd_empty.owed_no_nd
              q_dups_nil := hdups2 }
        have inv2 : DisabledV6EthInv c s2 q2' :=
          mk_disabled_inv inv1 hd2 hnd2 hdue2 (by rw [hnow2]; exact hlt_max)
            (by rw [ho2, hos2, hol2]; exact inv1.nd_empty.owed_no_nd)
            (by rw [hnd_f]; exact inv1.q_link_mtu) (by rw [hnd_f]; exact inv1.q_ipv6_disabled)
            (by rw [hnd_f]; exact inv1.q_missed_false) (by rw [hnd_f]; exact inv1.nd_empty.q_own_nil)
            (by rw [hdups_f]; exact hdups2) (by rw [hnd_f]; exact inv1.nd_empty.q_cache_none)
            (by rw [hnd_f]; exact inv1.nd_empty.q_routers_none) (by rw [hnd_f]; exact inv1.nd_empty.q_owedNa_nil)
            (by rw [hnd_f]; exact inv1.nd_empty.q_owedNs_nil) (by rw [hnd_f]; exact inv1.nd_empty.q_enabled_none)
            (by rw [hnd_f]; exact inv1.nd_empty.q_rs_nil) hsh2' hcap2 hfresh_f
        refine ⟨s2, es_a ++ es_f, q2', by rw [ite_eq_left harp]; exact hread, runs_append hrun_a hrun_f,
          fun e he => ?_, hd2, hnd2, hdue2, hnow2, ho2, hos2, hol2, inv2,
          (fail_due_arp_keeps_record (q := q) hread).1, fun state => (fail_due_arp_keeps_record (q := state) hread).2⟩
        rcases List.mem_append.mp he with h1 | h2
        · obtain ⟨e0, he0, hte0, -⟩ := hta e h1
          exact ⟨List.flatMap_eq_nil_iff.mp (hba.trans (List.flatMap_eq_nil_iff.mpr fun x hx => (post_a.silent x hx).below_nil)) e h1,
            List.flatMap_eq_nil_iff.mp haa e h1,
            List.flatMap_eq_nil_iff.mp hua e h1,
            List.flatMap_eq_nil_iff.mp (hda.trans (List.flatMap_eq_nil_iff.mpr fun x hx => (post_a.silent x hx).down_nil)) e h1,
            by rw [hte0]; exact (post_a.silent e0 he0).time_eq⟩
        · have hs := hsil_f e h2
          have hclk2 : q2.arp.clock = now1.val := by
            have hce2 : q2.arp.clock = s2.now.val := hsh2.clock_eq
            rw [hnow2] at hce2; exact hce2
          exact ⟨hs.below_nil, hs.above_nil, hs.up_nil, hs.down_nil, Or.inr (by rw [← hclk2]; exact hs.time_eq)⟩
      · exact ⟨s1, [], q1, ite_eq_right harp, .nil rfl, by simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, inv1, fun _ => id, fun _ => id⟩
    let es_pre := es_t ++ es_a
    have hrun_pre := runs_append hrun_t hrun_a
    have hsil_pre : ∀ e ∈ es_pre, (_root_.Link.Calls.rfc c).below e = [] ∧ (_root_.Link.Calls.rfc c).above e = [] ∧
        (_root_.Link.Calls.rfc c).up e = [] ∧ (_root_.Link.Calls.rfc c).down e = [] ∧
        ((_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some now1.val) := fun e he => by
      rcases List.mem_append.mp he with h1 | h2
      · exact hsil_t e h1
      · exact hsil_a e h2
    have hb_pre : es_pre.flatMap (_root_.Link.Calls.rfc c).below = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_pre e he).1
    have ha_pre : es_pre.flatMap (_root_.Link.Calls.rfc c).above = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_pre e he).2.1
    have hu_pre : es_pre.flatMap (_root_.Link.Calls.rfc c).up = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_pre e he).2.2.1
    have hd_pre : es_pre.flatMap (_root_.Link.Calls.rfc c).down = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_pre e he).2.2.2.1
    have hpo_step : lm.takes.pull s now =
        (if s2.owed_up_len = 0#usize then ok (fictionet_core.layer.Pulled.Nothing, s2)
         else do
           let item ← Slice.index_usize s2.owed_up.to_slice s2.owed_up_start
           let cap ← Link.up_capacity lm.mem s2
           let i ← after s2.owed_up_start cap
           let i1 ← s2.owed_up_len - 1#usize
           let popped := { s2 with owed_up_start := i, owed_up_len := i1 }
           let out ← LinkEffect.retryAfterPop lm.mem s2 popped
           ok (fictionet_core.layer.Pulled.Up (queuedNotice item), out)) := by
      change Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull lm.mem s now = _
      unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
      simp only [hfast_f, Bool.false_eq_true, ↓reduceIte]
      unfold Link.pull_owed
      rw [hadv, Std.bind_ok]
      have hnd' : ¬ (s1.now >= s1.due) := hnot_due
      rw [ite_eq_right hnd', Std.bind_ok]
      change (do let self3 ← (if now1 ≥ s1.arp_due then Link.fail_due_arp lm.mem s1 now1 else ok s1); _) = _
      rw [hscan_real, bind_tc_ok]
      split
      · rfl
      · rw [mem_owed_up_ref, Std.bind_ok]
        unfold LinkEffect.retryAfterPop
        congr 1; funext item
        have packet : core.array.Array.index
            (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8))
            EMPTY_PACKET () = ok EMPTY_PACKET.to_slice := rfl
        cases media : s2.medium <;> cases item <;> simp [queuedNotice, lift, Std.bind_ok, packet]
    have finish {state : _root_.Link.Calls.State} {native : lm.State} {events : List _root_.Link.Calls.Ev}
        {p : fictionet_core.layer.Pulled (fictionet_interface_packets.ToIp (Slice U8))}
        (returned : DisabledV6EthConfigRelBody c₀ native (l ++ events.map LinkConfigEv.normal)
          (h ++ Machines.Calls.pulled p) { cs with state })
        (rows : native.neighbours = s2.neighbours) (clock : native.now = now1) :
        LinkArpRecord c₀ s l → LinkArpRecord c₀ native (l ++ events.map LinkConfigEv.normal) := by
      intro record
      refine arp_record_of_no_frame body.kept returned.kept (linkEvents_map_normal _)
        (by intro frame member; cases p <;> simp [Machines.Calls.pulled] at member) ?_ ?_ record
      · intro prior final priorRun finalRun entry member early row
        rw [(linkConfigRuns_agree priorRun body.runs).2.arp_eq] at early
        rw [(linkConfigRuns_agree finalRun returned.runs).2.arp_eq] at member
        have fresh := returned.inv.fresh entry member
        have bound : now1.val < entry.2.merged + s.keep_ms.val := by
          change now1.val < entry.2.merged + (shadowLink s).keep_ms.val
          rw [← clock]
          change (shadowLink native).now.val < _
          rw [← returned.inv.shadow.clock_eq, ← inv.shadow.station_timeout]
          exact fresh
        have live := inv.shadow.arp_entry_held_at early row bound hlt_max
        have carried := keepsPairs entry live
        simpa only [ArpEntryHasRow, rows, clock, hnow2] using carried
      · intro _ _ _ _ asked prior row member at_ stamp
        have after := keepsRequests _ prior
        exact asked ((after.same (congrArg (·.val) rows)) row member at_ stamp)
    by_cases h0 : s2.owed_up_len = 0#usize
    · have hpull : lm.takes.pull s now = ok (.Nothing, s2) := by rw [hpo_step, ite_eq_left h0]
      have body2 := body.extend_normal hrun_pre (xs := Machines.Calls.pulled .Nothing)
        (by rw [hb_pre]; rfl) (by rw [ha_pre]; rfl) (by rw [hu_pre]; exact .nil) (by rw [hd_pre]; exact .nil) inv2
      refine ⟨.Nothing, s2, es_pre.map LinkConfigEv.normal, hpull, ⟨{ cs with state := q2 }, body2⟩,
        disabledV6EthConfig_at_map_normal fun e he t' ht' => by
          rw [hclk_eq, ← hnow1_val]
          rcases (hsil_pre e he).2.2.2.2 with hnone | hsome
          · have : (_root_.Link.Calls.rfc c).time e = some t' := ht'; rw [hnone] at this; cases this
          · have : (_root_.Link.Calls.rfc c).time e = some t' := ht'; rw [hsome] at this; exact Option.some.inj this.symm,
        disabledV6EthConfig_onTime body2.runs body2.inv _ _, (fun _ hc => by cases hc),
        linkConfigKept_logs_no_setting body.kept body2.kept (linkEvents_map_normal _) (linkUncalled_pulled _),
        finish (p := .Nothing) body2 rfl hnow2⟩
    · have hpos : 0 < s2.owed_up_len.val := by
        have : s2.owed_up_len.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq e); omega
      have hst_lt : s2.owed_up_start.val < s2.owed_up.val.length := inv2.shadow.owed_up_start_lt
      obtain ⟨item, hitem, hitem_v⟩ := LinkStationSend.ok_of_spec
        (Slice.index_usize_spec s2.owed_up.to_slice s2.owed_up_start
          (by simpa using hst_lt))
      simp only [_root_.Link.Calls.LinkMemory.up_slice_val] at hitem_v
      obtain ⟨nxt, hnxt, hnxt_v, hnxt_lt⟩ := up_next_spec s2 hst_lt
      obtain ⟨len1, hlen1, hlen1_v⟩ := LinkStationSend.ok_of_spec
        (Usize.sub_spec (x := s2.owed_up_len) (y := 1#usize) (by scalar_tac))
      let s3 : lm.State := { s2 with owed_up_start := nxt, owed_up_len := len1 }
      have hring_pop :
          ringElems s2.owed_up.val s2.owed_up_start.val s2.owed_up_len.val s2.owed_up.val.length =
            item :: ringElems s3.owed_up.val s3.owed_up_start.val s3.owed_up_len.val s3.owed_up.val.length :=
        up_pop hst_lt (by scalar_tac) hnxt_v hitem_v
      have hq2_up : q2.nd.owedUp = readOwedUp item ::
          (ringElems s3.owed_up.val s3.owed_up_start.val s3.owed_up_len.val s3.owed_up.val.length).map readOwedUp := by
        have h_ou : q2.nd.owedUp = (ringElems s2.owed_up.val s2.owed_up_start.val s2.owed_up_len.val s2.owed_up.val.length).map readOwedUp :=
          inv2.shadow.owed_up_eq
        rw [h_ou, hring_pop, List.map_cons]
      let q3 : _root_.Link.Calls.State :=
        { q2 with nd := { q2.nd with owedUp :=
            (ringElems s3.owed_up.val s3.owed_up_start.val s3.owed_up_len.val s3.owed_up.val.length).map readOwedUp } }
      have hstep3 : _root_.Link.Calls.Step c q2 (.up (readOwedUp item) none) q3 :=
        disabled_up_step inv2.nd_empty.q_routers_none inv2.router_told_none hq2_up
      have hsh3 : StateInv (shadowCfg c) (shadowLink s3) (shadowState q3) :=
        LinkStateFrame.inv_frame inv2.shadow [.owedUpStart, .owedUpLen] [.ndOwedUp]
          (by frame_same) (by frame_same)
          (by
            state_frame_rest
            case nbTold => exact (hq2_up ▸ inv2.shadow.nb_told).tail
            case owedUpStartLt => exact hnxt_lt
            case owedUpLenLe => have hle2 : s2.owed_up_len.val ≤ s2.owed_up.val.length := inv2.shadow.owed_up_len_le; change len1.val ≤ s2.owed_up.val.length; omega
            case owedUpEq => rfl)
      have hcap3 : ResolutionCapacity (shadowLink s3) :=
        inv2.cap.frame rfl rfl (by change len1.val ≤ s2.owed_up_len.val; omega)
      have inv3 : DisabledV6EthInv c s3 q3 :=
        mk_disabled_inv inv2 rfl rfl rfl (by change s2.now.val < U64.max; rw [hnow2]; exact hlt_max)
          inv2.nd_empty.owed_no_nd inv2.q_link_mtu inv2.q_ipv6_disabled inv2.q_missed_false
          inv2.nd_empty.q_own_nil inv2.nd_empty.q_dups_nil inv2.nd_empty.q_cache_none
          inv2.nd_empty.q_routers_none inv2.nd_empty.q_owedNa_nil inv2.nd_empty.q_owedNs_nil
          inv2.nd_empty.q_enabled_none inv2.nd_empty.q_rs_nil hsh3 hcap3 inv2.fresh
      have hrun_es : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c)
          (es_pre ++ [.up (readOwedUp item) none]) q3 := .snoc hrun_pre hstep3
      have hpull : lm.takes.pull s now = ok (.Up (queuedNotice item), s3) := by
        have retry : LinkEffect.retryAfterPop lm.mem s2 s3 = ok s3 :=
          retry_after_pop_no_router_cfg s2 nxt len1 inv2.nd_empty.routers_empty inv2.nd_empty.router_told_zero
            inv2.nd_empty.router_next_zero
        rw [hpo_step, ite_eq_right h0]
        simp only [hitem, up_capacity_spec, hnxt, hlen1, Std.bind_ok]
        change (do let out ← LinkEffect.retryAfterPop lm.mem s2 s3; ok (fictionet_core.layer.Pulled.Up (queuedNotice item), out)) = _
        rw [retry, bind_tc_ok]
      have hrel_up : _root_.Link.Calls.linkReading.up (.record (queuedNotice item)) (readOwedUp item) := by
        cases item with
        | Address report => cases report <;> rfl
        | Parameters _ => rfl
        | Unreachable hop | NoSource hop | GivenUp hop =>
          simp [queuedNotice, readOwedUp, _root_.Link.Calls.linkReading,
            _root_.Link.Calls.linkAddressOf, LinkLayerNdWire.to_be_bytes16_eq]
        | Unreachable4 hop =>
          simp [queuedNotice, readOwedUp, _root_.Link.Calls.linkReading,
            _root_.Link.Calls.linkAddressOf, LinkLayerArp.to_be_bytes4_eq]
      have body3 := body.extend_normal hrun_es (xs := Machines.Calls.pulled (.Up (queuedNotice item)))
        (by rw [List.flatMap_append, hb_pre]; rfl)
        (by rw [List.flatMap_append, ha_pre]; rfl)
        (by rw [List.flatMap_append, hu_pre, List.nil_append]; exact List.Forall₂.cons hrel_up .nil)
        (by rw [List.flatMap_append, hd_pre]; exact .nil) inv3
      exact ⟨.Up (queuedNotice item), s3, (es_pre ++ [_root_.Link.Calls.Ev.up (readOwedUp item) none]).map LinkConfigEv.normal,
        hpull, ⟨{ cs with state := q3 }, body3⟩,
        (disabledV6EthConfig_at_map_normal fun e he t' ht' => by
          rw [hclk_eq, ← hnow1_val]
          rcases List.mem_append.mp he with h1 | h2
          · rcases (hsil_pre e h1).2.2.2.2 with hnone | hsome
            · have : (_root_.Link.Calls.rfc c).time e = some t' := ht'; rw [hnone] at this; cases this
            · have : (_root_.Link.Calls.rfc c).time e = some t' := ht'; rw [hsome] at this; exact Option.some.inj this.symm
          · simp at h2; subst h2; cases ht'),
        disabledV6EthConfig_onTime body3.runs body3.inv _ _,
        (fun x0 hx0 why _ => by
          cases hx0
          obtain ⟨s'', es', refused, rel, at_time, on_time, normal, pairs, requests⟩ :=
            disabledV6EthConfigRel_refused_with_arp_record now why ⟨{ cs with state := q3 }, body3⟩
          exact ⟨s'', es', refused, by simpa [Machines.Calls.pulled, List.append_assoc] using rel,
            at_time, on_time, normal, fun prior => ⟨pairs prior.1, requests prior.2⟩⟩),
        linkConfigKept_logs_no_setting body.kept body3.kept (linkEvents_map_normal _) (linkUncalled_pulled _),
        finish (p := .Up (queuedNotice item)) body3 rfl hnow2⟩

/-- `MeetsRfc.pull` for `DisabledV6EthConfigRel c₀`. -/
theorem disabledV6EthConfigRel_pull {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed} (now : U64)
    (hrel : DisabledV6EthConfigRel c₀ s l h) :
    ∃ p s' es, lm.takes.pull s now = ok (p, s') ∧
      DisabledV6EthConfigRel c₀ s' (l ++ es) (h ++ Machines.Calls.pulled p) ∧
      (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
      Machines.Calls.OnTime (linkConfigRfc c₀) l es
        ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
      (∀ x, p = .Up x → ∀ why, True → ∃ s'' es', lm.takes.refused s' now why = ok s'' ∧
        DisabledV6EthConfigRel c₀ s'' (l ++ es ++ es') (h ++ [.up (.record x), .above (.refusal why)]) ∧
        (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock (l ++ es) now) es' ∧
        Machines.Calls.OnTime (linkConfigRfc c₀) (l ++ es) es'
          ((linkConfigRfc c₀).clock (l ++ es) now) ((linkConfigRfc c₀).clock (l ++ es) now) ∧
        ∀ e ∈ es', ¬ e.IsSetting) ∧
      ∀ e ∈ es, ¬ e.IsSetting := by
  obtain ⟨p, s', es, run, rel, at_, time, refuses, normal, _⟩ :=
    disabledV6EthConfigRel_pull_with_arp_record now hrel
  exact ⟨p, s', es, run, rel, at_, time, fun x up why ok => by
    obtain ⟨out, tail, called, reached, timed, on, plain, _⟩ := refuses x up why ok
    exact ⟨out, tail, called, reached, timed, on, plain⟩, normal⟩

#print axioms disabledV6EthConfigRel_pull_with_arp_record

/-- The actual lookup without IPv6 keeps the pairs and request times in its returned record. -/
theorem disabledV6EthConfigRel_want_with_arp_record {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed} (now : U64)
    (rq : fictionet_interface_packets.Frame U32) (hrel : DisabledV6EthConfigRel c₀ s l h) :
    ∃ s' es, lm.layer.want s now rq = ok s' ∧
      DisabledV6EthConfigRel c₀ s' (l ++ es) h ∧
      (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
      Machines.Calls.OnTime (linkConfigRfc c₀) l es
        ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
      (∀ e ∈ es, ¬ e.IsSetting) ∧
      (LinkArpTableHeld c₀ s l → LinkArpTableHeld c₀ s' (l ++ es)) ∧
      (LinkArpRequestsRecorded c₀ s l → LinkArpRequestsRecorded c₀ s' (l ++ es)) := by
  obtain ⟨cs, body⟩ := hrel
  let c := effectiveConfig c₀ cs
  have inv : DisabledV6EthInv c s cs.state := body.inv
  obtain ⟨es_t, q1, hadv, hnow1_val, hle, hlt_max, hrun_t, hsil_t, hclk1, hnd1, hdups1, inv1, -⟩ :=
    disabled_tick inv now
  let now1 : U64 := if callNow now > s.now then callNow now else s.now
  let s1 : lm.State := { s with now := now1 }
  have hclk_eq := disabledV6EthConfig_clock_eq_max body.runs inv now
  have ht_b : es_t.flatMap (_root_.Link.Calls.rfc c).below = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).1
  have ht_a : es_t.flatMap (_root_.Link.Calls.rfc c).above = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).2.1
  have ht_u : es_t.flatMap (_root_.Link.Calls.rfc c).up = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).2.2.1
  have ht_d : es_t.flatMap (_root_.Link.Calls.rfc c).down = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).2.2.2.1
  have quiet : ∀ ev ∈ es_t, LinkSilentAt c now1.val ev := fun ev member =>
    ⟨List.flatMap_eq_nil_iff.mp ht_b ev member, List.flatMap_eq_nil_iff.mp ht_a ev member,
      List.flatMap_eq_nil_iff.mp ht_u ev member, List.flatMap_eq_nil_iff.mp ht_d ev member,
      (hsil_t ev member).2.2.2.2⟩
  obtain ⟨_, asked1, table1⟩ := LinkNoHangs.runs_arp_record hrun_t quiet
  have hat1 : (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) (es_t.map LinkConfigEv.normal) :=
    disabledV6EthConfig_at_map_normal fun e he t' ht' => by
      rw [hclk_eq, ← hnow1_val]
      rcases (hsil_t e he).2.2.2.2 with hnone | hsome
      · have : (_root_.Link.Calls.rfc c).time e = some t' := ht'; rw [hnone] at this; cases this
      · have : (_root_.Link.Calls.rfc c).time e = some t' := ht'; rw [hsome] at this; exact Option.some.inj this.symm
  have hm_eth : s.medium = .Ethernet := inv.shadow.medium
  have hs_eth : { s with medium := Medium.Ethernet } = s := by cases s; simp only at hm_eth ⊢; rw [hm_eth]
  cases hhop : rq.next_hop with
  | V6 a =>
    have hwant : lm.layer.want s now rq = ok s1 := by
      change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want lm.mem s now rq = _
      unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
      rw [hm_eth]
      simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hs_eth, hadv, Std.bind_ok, hhop, lift]
      unfold discovery.Link.resolve6
      obtain ⟨hmcast, -⟩ := LinkLayerNdCore.is_multicast_spec (core.num.U128.from_be_bytes a)
      rw [inv1.ipv6_disabled_true, Std.bind_ok, hmcast, Std.bind_ok]
      simp only [Bool.true_or, ↓reduceIte]; rfl
    have body1 : DisabledV6EthConfigRelBody c₀ s1 (l ++ es_t.map LinkConfigEv.normal) h { cs with state := q1 } := by
      simpa only [List.append_nil] using body.extend_normal hrun_t (xs := []) (by rw [ht_b]; rfl) (by rw [ht_a]; rfl)
        (by rw [ht_u]; exact .nil) (by rw [ht_d]; exact .nil) inv1
    refine ⟨s1, es_t.map LinkConfigEv.normal, hwant, ⟨{ cs with state := q1 }, body1⟩, hat1,
      disabledV6EthConfig_onTime body1.runs body1.inv _ _, linkConfigKept_quiet_no_setting body.kept body1.kept (by simp),
      ?_, ?_⟩
    · intro pairs
      have covered : ∀ entry ∈ (shadowState q1).arp.table, ArpEntryHasRow (shadowLink s1) entry :=
        inv.shadow.arp_table_held_of_fresh_sublist
          (returned := inv1.shadow) (recorded := pairs.read body.runs)
          rfl rfl table1 inv1.fresh hlt_max
      exact ⟨_, body1.runs, covered⟩
    · intro requests
      refine ⟨_, body1.runs, fun row member at_ asked => ?_⟩
      rw [asked1]
      exact requests.read body.runs row member at_ asked
  | V4 a =>
    let addr := core.num.U32.from_be_bytes a
    obtain ⟨s2_sh, es_r4, q2_sh, post_r4⟩ := resolve4_spec inv1.shadow addr
    let s2 : lm.State := withMtu s.device_mtu s2_sh
    obtain ⟨hr4_real, hd2, hnd2, hdue2, ho2, hos2, hol2⟩ :=
      resolve4_withMtu s.device_mtu (shadowLink s1) s1.now addr s2_sh post_r4.run
    rw [withMtu_withMtu, withMtu_self inv1.s_link_mtu] at hr4_real
    have hwant : lm.layer.want s now rq = ok s2 := by
      change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want lm.mem s now rq = _
      unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
      rw [hm_eth]
      simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hs_eth, hadv, Std.bind_ok, hhop, lift]
      exact hr4_real
    have hsh_s2 : shadowLink s2 = s2_sh := by
      dsimp only [s2]; rw [shadowLink_withMtu]; dsimp only [shadowLink]
      have hdm : s2_sh.device_mtu = 1500#u32 := hd2
      rw [← hdm]; exact withMtu_self (by rw [hdm, hnd2]; rfl)
    have hnow2 : s2.now = s1.now := congrArg (·.now) post_r4.frame
    have hs2_nd : s2.nd = s1.nd := by
      have h1 : s2.nd = { s2_sh.nd with link_mtu := s.device_mtu } := rfl
      have h2 : (shadowLink s1).nd = { s.nd with link_mtu := 1500#u32 } := rfl
      rw [h1, hnd2, h2]; have hlm := inv.s_link_mtu; dsimp only [s1]
      generalize s.nd = nd0 at hlm ⊢; cases nd0; simp only at hlm ⊢; subst hlm; rfl
    obtain ⟨forgot, recordSh, forgetRun, silent, recordInv, recordFrame, sub, kept, _, _, _⟩ :=
      post_r4.inv.forget_entries (fun entry => ArpEntryHasRow (shadowLink s1) entry ∧ ¬ ArpEntryHasRow s2_sh entry)
        (fun _ _ displaced => displaced.2)
    have sameOwed : recordSh.nd.owedUp = q2_sh.nd.owedUp := by rw [recordFrame]
    have hcombRun := runs_append post_r4.runs forgetRun
    have hcombAbove : (es_r4 ++ forgot).flatMap (_root_.Link.Calls.rfc (shadowCfg c)).above = [] :=
      List.flatMap_eq_nil_iff.mpr fun e he => (List.mem_append.mp he).elim
        (fun h => (post_r4.silent e h).above_nil) (fun h => (silent e h).above_nil)
    have hcombUp : (es_r4 ++ forgot).flatMap (_root_.Link.Calls.rfc (shadowCfg c)).up = [] :=
      List.flatMap_eq_nil_iff.mpr fun e he => (List.mem_append.mp he).elim
        (fun h => (post_r4.silent e h).up_nil) (fun h => (silent e h).up_nil)
    obtain ⟨projected, projectedRun, below, above, up, down, untimed⟩ :=
      project_arp_runs (c := c) inv1.shadow.bareIp_false inv1.q_ipv6_disabled inv1.q_missed_false
        hcombAbove hcombUp
        (fun e he => (List.mem_append.mp he).elim (fun h => Or.inl (post_r4.silent e h).below_nil) (fun h => Or.inl (silent e h).below_nil))
        (fun e he => (List.mem_append.mp he).elim (fun h => Or.inl (post_r4.silent e h).down_nil) (fun h => Or.inl (silent e h).down_nil))
        (by rw [sameOwed]; exact post_r4.owed_up_v4) hcombRun
    let record : _root_.Link.Calls.State := { recordSh with nd := { q1.nd with owedUp := recordSh.nd.owedUp } }
    have hsh3 : StateInv (shadowCfg c) (shadowLink s2) (shadowState record) := by
      rw [hsh_s2]
      have hsh_eq : shadowState record = { recordSh with nd := { (shadowState q1).nd with owedUp := recordSh.nd.owedUp } } := rfl
      rw [hsh_eq]
      exact stateInv_replace_nd inv1.shadow recordInv
        hnd2 hnow2
        (by rw [ho2, hos2, hol2]; exact inv1.nd_empty.owed_no_nd)
        inv1.nd_empty.q_owedNa_nil
        (LinkLayerProgress.runs_keeps_deferrals hcombRun
          (LinkLayerProgress.no_deferred_of_below_nil fun e he =>
            (List.mem_append.mp he).elim (fun h => (post_r4.silent e h).below_nil) (fun h => (silent e h).below_nil)))
    have hdups3 : record.dups = [] := by
      cases hd : recordSh.dups with
      | nil => rfl
      | cons x _ =>
        exfalso
        obtain ⟨o, ho, -⟩ := (recordInv.dups_mem x.1).mp ⟨x.2, by rw [hd]; exact List.mem_cons_self⟩
        have htake : s2_sh.nd.own.val.take s2_sh.nd.own_len.val = [] := by
          rw [hnd2]; change s1.nd.own.val.take s1.nd.own_len.val = []
          rw [inv1.nd_empty.own_len_zero]; rfl
        rw [htake] at ho; cases ho
    have hclk3 : record.arp.clock = q1.arp.clock := by
      have h1 := hsh3.clock_eq
      have h2 := inv1.shadow.clock_eq
      change record.arp.clock = s2.now.val at h1
      change q1.arp.clock = s1.now.val at h2
      rw [h1, h2, hnow2]
    have hfresh3 : ∀ ea ∈ record.arp.table, record.arp.clock < ea.2.merged + c.station.timeout := fun ea hea => by
      rw [hclk3]
      exact inv1.fresh ea (post_r4.table_sublist.subset (sub.subset hea))
    have inv3 : DisabledV6EthInv c s2 record :=
      mk_disabled_inv inv1 rfl hs2_nd hdue2 (by rw [hnow2]; exact hlt_max)
        (by dsimp only [s2, withMtu]; rw [ho2, hos2, hol2]; exact inv1.nd_empty.owed_no_nd)
        inv1.q_link_mtu inv1.q_ipv6_disabled inv1.q_missed_false
        inv1.nd_empty.q_own_nil hdups3 inv1.nd_empty.q_cache_none
        inv1.nd_empty.q_routers_none inv1.nd_empty.q_owedNa_nil inv1.nd_empty.q_owedNs_nil
        inv1.nd_empty.q_enabled_none inv1.nd_empty.q_rs_nil
        hsh3
        (by rw [hsh_s2]; exact LinkLayerResCap.resolve4_preserves_resolution_capacity inv1.cap inv1.shadow.notice_places.room post_r4.run)
        hfresh3
    have belowEmpty : projected.flatMap (_root_.Link.Calls.rfc c).below = [] :=
      below.trans (List.flatMap_eq_nil_iff.mpr fun e he =>
        (List.mem_append.mp he).elim (fun h => (post_r4.silent e h).below_nil) (fun h => (silent e h).below_nil))
    have downEmpty : projected.flatMap (_root_.Link.Calls.rfc c).down = [] :=
      down.trans (List.flatMap_eq_nil_iff.mpr fun e he =>
        (List.mem_append.mp he).elim (fun h => (post_r4.silent e h).down_nil) (fun h => (silent e h).down_nil))
    have body2 : DisabledV6EthConfigRelBody c₀ s2
        (l ++ (es_t ++ projected).map LinkConfigEv.normal) h { cs with state := record } := by
      simpa only [List.append_nil] using
        body.extend_normal (LinkLayerState.runs_append hrun_t projectedRun) (xs := [])
          (by rw [List.flatMap_append, ht_b, belowEmpty]; rfl)
          (by rw [List.flatMap_append, ht_a, above]; rfl)
          (by rw [List.flatMap_append, ht_u, up]; exact .nil)
          (by rw [List.flatMap_append, ht_d, downEmpty]; exact .nil) inv3
    have atForgot : (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now)
        (projected.map LinkConfigEv.normal) :=
      disabledV6EthConfig_at_map_normal fun ev member tick stamp => by
        change (_root_.Link.Calls.rfc c).time ev = some tick at stamp
        obtain ⟨original, originalMember, stampEq, _⟩ := untimed ev member
        rcases List.mem_append.mp originalMember with h1 | h2
        · rcases (post_r4.silent original h1).time_eq with hnone | hsome
          · rw [stampEq, hnone] at stamp; cases stamp
          · rw [stampEq, hsome] at stamp
            have hclk_cfg := disabledV6EthConfig_clock_eq_max body.runs body.inv now
            rw [hclk_cfg, ← hnow1_val]
            exact Option.some.inj stamp.symm
        · rw [stampEq, (silent original h2).time_eq] at stamp
          cases stamp
    have atAll : (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now)
        ((es_t ++ projected).map LinkConfigEv.normal) := by
      rw [List.map_append]
      intro ev member tick stamp
      exact (List.mem_append.mp member).elim (fun earlier => hat1 ev earlier tick stamp)
        (fun later => atForgot ev later tick stamp)
    refine ⟨s2, (es_t ++ projected).map LinkConfigEv.normal, hwant, ⟨{ cs with state := record }, body2⟩, atAll,
      disabledV6EthConfig_onTime body2.runs body2.inv _ _,
      linkConfigKept_quiet_no_setting body.kept body2.kept (by
        intro ev member
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
        exact ⟨_, rfl⟩), ?_, ?_⟩
    · intro pairs
      have retained : ∀ entry ∈ (shadowState q1).arp.table, ArpEntryHasRow (shadowLink s1) entry :=
        inv.shadow.arp_table_held_of_fresh_sublist
          (returned := inv1.shadow) (recorded := pairs.read body.runs)
          rfl rfl table1 inv1.fresh hlt_max
      refine ⟨_, body2.runs, fun entry member => ?_⟩
      change entry ∈ recordSh.arp.table at member
      change ArpEntryHasRow s2_sh entry
      by_contra missing
      exact kept entry member ⟨retained entry (post_r4.table_sublist.subset (sub.subset member)), missing⟩
    · intro requests
      refine ⟨_, body2.runs, fun row member at_ asked => ?_⟩
      have before : ArpRequestsRecorded (shadowLink s1) (shadowState q1) := by
        intro old inside time stamp
        change (bytes4 old.address, time.val) ∈ q1.arp.asked
        rw [asked1]
        exact requests.read body.runs old inside time stamp
      have hsame_asked : record.arp.asked = q2_sh.arp.asked := by
        change recordSh.arp.asked = q2_sh.arp.asked
        rw [recordFrame]
      change (bytes4 row.address, at_.val) ∈ record.arp.asked
      rw [hsame_asked]
      exact post_r4.requests_recorded before row member at_ asked

/-- `MeetsRfc.want` for `DisabledV6EthConfigRel c₀`. -/
theorem disabledV6EthConfigRel_want {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed} (now : U64)
    (rq : fictionet_interface_packets.Frame U32) (hrel : DisabledV6EthConfigRel c₀ s l h) :
    ∃ s' es, lm.layer.want s now rq = ok s' ∧
      DisabledV6EthConfigRel c₀ s' (l ++ es) h ∧
      (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
      Machines.Calls.OnTime (linkConfigRfc c₀) l es
        ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
      ∀ e ∈ es, ¬ e.IsSetting := by
  obtain ⟨s', es, run, rel, at_, onTime, ordinary, _, _⟩ :=
    disabledV6EthConfigRel_want_with_arp_record now rq hrel
  exact ⟨s', es, run, rel, at_, onTime, ordinary⟩

/-- `MeetsRfc.call` for `DisabledV6EthConfigRel c₀` (all 5 `LinkCall` constructors). -/
theorem disabledV6EthConfigRel_call {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {l : List LinkConfigEv} {h : LinkCrossed} (now : U64)
    (call : fictionet_interface_packets.LinkCall) (hrel : DisabledV6EthConfigRel c₀ s l h) :
    ∃ x s' es, linkApi.call s now call = ok (x, s') ∧
      DisabledV6EthConfigRel c₀ s' (l ++ es) (h ++ [.above (.call call), .up (.answer x)]) ∧
      (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) es ∧
      Machines.Calls.OnTime (linkConfigRfc c₀) l es
        ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) ∧
      (∀ e ∈ es, ∃ ev, e = LinkConfigEv.normal ev) ∧
      ∀ e ∈ es, e.IsSetting → e.IsCall call := by
  obtain ⟨cs, body⟩ := hrel
  let c := effectiveConfig c₀ cs
  have inv : DisabledV6EthInv c s cs.state := body.inv
  obtain ⟨es_t, q1, hadv, hnow1_val, hle, hlt_max, hrun_t, hsil_t, hclk1, hnd1, hdups1, inv1, -⟩ :=
    disabled_tick inv now
  let now1 : U64 := if callNow now > s.now then callNow now else s.now
  let s1 : lm.State := { s with now := now1 }
  have hclk_eq := disabledV6EthConfig_clock_eq_max body.runs inv now
  have hq1_at : q1.at now1.val = q1 := by
    cases q1 with | mk arp _ _ _ _ => cases arp; simp only at hclk1; subst hclk1; rfl
  have ht_b : es_t.flatMap (_root_.Link.Calls.rfc c).below = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).1
  have ht_a : es_t.flatMap (_root_.Link.Calls.rfc c).above = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).2.1
  have ht_u : es_t.flatMap (_root_.Link.Calls.rfc c).up = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).2.2.1
  have ht_d : es_t.flatMap (_root_.Link.Calls.rfc c).down = [] := List.flatMap_eq_nil_iff.mpr fun e he => (hsil_t e he).2.2.2.1
  have hat_snoc : ∀ (ev : _root_.Link.Calls.Ev),
      ((_root_.Link.Calls.rfc c).time ev = none ∨ (_root_.Link.Calls.rfc c).time ev = some now1.val) →
      (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) ((es_t ++ [ev]).map LinkConfigEv.normal) := fun ev hev =>
    disabledV6EthConfig_at_map_normal fun e he t' ht' => by
      rw [hclk_eq, ← hnow1_val]
      have ht0 : (_root_.Link.Calls.rfc c).time e = some t' := ht'
      rcases List.mem_append.mp he with h1 | h2
      · rcases (hsil_t e h1).2.2.2.2 with hnone | hsome
        · rw [hnone] at ht0; cases ht0
        · rw [hsome] at ht0; exact Option.some.inj ht0.symm
      · simp at h2; subst h2
        rcases hev with hnone | hsome
        · rw [hnone] at ht0; cases ht0
        · rw [hsome] at ht0; exact Option.some.inj ht0.symm
  cases call with
  | Address4 rq =>
    obtain ⟨s2_sh, q2_sh, post_a4⟩ := address4_spec_with_frame inv1.shadow rq
    let s2 : lm.State := withMtu s.device_mtu s2_sh
    obtain ⟨ha4_real, hd2, hnd2, hdue2⟩ :=
      address4_withMtu s.device_mtu (shadowLink s1) rq s2_sh post_a4.run
    rw [withMtu_withMtu, withMtu_self inv1.s_link_mtu] at ha4_real
    have hsh_s2 : shadowLink s2 = s2_sh := by
      dsimp only [s2]; rw [shadowLink_withMtu]; dsimp only [shadowLink]
      have hdm : s2_sh.device_mtu = 1500#u32 := hd2
      rw [← hdm]; exact withMtu_self (by rw [hdm, hnd2]; rfl)
    obtain ⟨hstep2, hdis2, hmiss2, hmtu2, hown2, hdups2, hcache2, hrouters2, hona2, hons2, hen2, hrs2⟩ :=
      unshadow_address4 inv1 post_a4.step
    let q2 := unshadowState s.device_mtu.val q2_sh
    have hsh_q2 : shadowState q2 = q2_sh := shadowState_unshadowState hdis2 hmiss2 hmtu2
    have hnow2 : s2.now = s1.now := by change s2_sh.now = s1.now; rw [post_a4.frame]; rfl
    have hfresh2 : ∀ ea ∈ q2.arp.table, q2.arp.clock < ea.2.merged + c.station.timeout := by
      obtain ⟨-, table, clock⟩ := address4_step_keeps post_a4.step
      change ∀ ea ∈ q2_sh.arp.table, q2_sh.arp.clock < _
      rw [table, clock]
      exact inv1.fresh
    have hcap2 : ResolutionCapacity (shadowLink s2) := by
      rw [hsh_s2]; exact inv1.cap.frame (by rw [post_a4.frame]) (by rw [post_a4.frame]) (by rw [post_a4.frame])
        (by rw [post_a4.frame])
    have hs2_nd : s2.nd = s1.nd := by
      have h1 : s2.nd = { s2_sh.nd with link_mtu := s.device_mtu } := rfl
      have h2 : (shadowLink s1).nd = { s.nd with link_mtu := 1500#u32 } := rfl
      rw [h1, hnd2, h2]; have hlm := inv.s_link_mtu; dsimp only [s1]
      generalize s.nd = nd0 at hlm ⊢; cases nd0; simp only at hlm ⊢; subst hlm; rfl
    have inv2 : DisabledV6EthInv c s2 q2 :=
      mk_disabled_inv inv1 rfl hs2_nd hdue2 (by rw [hnow2]; exact hlt_max)
        (address4_no_nd (s' := s2_sh) inv1.shadow.addrs4_len inv1.shadow.owed_start_lt inv1.shadow.owed_len_le post_a4.run
          inv1.nd_empty.owed_no_nd)
        rfl rfl rfl hown2 hdups2 hcache2 hrouters2 hona2 hons2 hen2 hrs2
        (by rw [hsh_s2, hsh_q2]; exact post_a4.inv) hcap2 hfresh2
    have hcall : linkApi.call s now (.Address4 rq) = ok (.Done, s2) := by
      change Link.call lm.mem s now (.Address4 rq) = _; unfold Link.call; rw [hadv, Std.bind_ok]
      change (do let s2' ← Link.address4 lm.mem s1 rq; ok (fictionet_interface_packets.LinkAnswer.Done, s2')) = _
      rw [ha4_real, bind_tc_ok]
    have body2 := body.extend_normal (.snoc hrun_t hstep2)
      (xs := [.above (.call (.Address4 rq)), .up (.answer fictionet_interface_packets.LinkAnswer.Done)])
      (by rw [List.flatMap_append, ht_b]; rfl)
      (by rw [List.flatMap_append, ht_a, List.nil_append]; cases rq <;> rfl)
      (by rw [List.flatMap_append, ht_u, List.nil_append]; exact .cons rfl .nil)
      (by rw [List.flatMap_append, ht_d]; exact .nil) inv2
    exact ⟨.Done, s2, (es_t ++ [_root_.Link.Calls.Ev.address4 (readAddress4Request rq)]).map LinkConfigEv.normal,
      hcall, ⟨{ cs with state := q2 }, body2⟩, hat_snoc _ (Or.inl rfl),
      disabledV6EthConfig_onTime body2.runs body2.inv _ _, (fun e he => by simp at he; rcases he with ⟨a, -, rfl⟩ | rfl <;> exact ⟨_, rfl⟩), linkConfigKept_logs_call body.kept body2.kept (fun e he => by simp at he; rcases he with ⟨a, -, rfl⟩ | rfl <;> exact ⟨_, rfl⟩)⟩
  | Address rq =>
    have hreq_run : discovery.Link.request lm.mem s1 s1.now rq = ok s1 :=
      disabledV6EthInv_request6_noop inv1 s1.now rq
    have hst_req : _root_.Link.Calls.Step c q1 (.request now1.val (readAddressRequest rq) q1.nd.own []) q1 := by
      refine ⟨by rw [hclk1], false, missedAt_false_of_not_overdue inv1.q_missed_false (inv1.not_overdue_real now1.val), ?_⟩
      cases rq with
      | Install addr anyc pref val =>
        left; refine ⟨Or.inl inv1.q_ipv6_disabled, rfl, rfl, ?_⟩
        rw [hq1_at]; cases q1 with | mk _ _ _ nd0 _ => cases nd0; have hm := inv1.q_missed_false; simp only at hm; subst hm; rfl
      | Withdraw addr =>
        right
        refine ⟨by simp [readAddressRequest, _root_.Link.Nd.Host.AddressRequestAllowed, _root_.Link.Nd.Host.without, inv1.nd_empty.q_own_nil]; exact Or.inl ⟨ip6Of addr, LinkLayerState.ip6Of_toList addr⟩,
          trivial, none, (fun _ h => by cases h), (fun _ => rfl), ?_⟩
        rw [hq1_at]; cases q1 with | mk _ _ dups nd0 _ =>
          cases nd0; have hm := inv1.q_missed_false; have hd := inv1.nd_empty.q_dups_nil
          have hna := inv1.nd_empty.q_owedNa_nil; simp only [readAddressRequest] at hm hd hna ⊢
          subst hm hd hna; simp [_root_.Link.Calls.filterAssignedNa]
    have hcall : linkApi.call s now (.Address rq) = ok (.Done, s1) := by
      change Link.call lm.mem s now (.Address rq) = _; unfold Link.call; rw [hadv, Std.bind_ok]
      change (do let s2' ← discovery.Link.request lm.mem s1 s1.now rq; ok (fictionet_interface_packets.LinkAnswer.Done, s2')) = _
      rw [hreq_run, bind_tc_ok]
    have body2 := body.extend_normal (.snoc hrun_t hst_req)
      (xs := [.above (.call (.Address rq)), .up (.answer fictionet_interface_packets.LinkAnswer.Done)])
      (by rw [List.flatMap_append, ht_b]; rfl)
      (by rw [List.flatMap_append, ht_a, List.nil_append]; cases rq <;> rfl)
      (by rw [List.flatMap_append, ht_u, List.nil_append]; exact .cons rfl .nil)
      (by rw [List.flatMap_append, ht_d]; exact .nil) inv1
    exact ⟨.Done, s1, (es_t ++ [_root_.Link.Calls.Ev.request now1.val (readAddressRequest rq) q1.nd.own []]).map LinkConfigEv.normal,
      hcall, ⟨{ cs with state := q1 }, body2⟩, hat_snoc _ (Or.inr rfl),
      disabledV6EthConfig_onTime body2.runs body2.inv _ _, (fun e he => by simp at he; rcases he with ⟨a, -, rfl⟩ | rfl <;> exact ⟨_, rfl⟩), linkConfigKept_logs_call body.kept body2.kept (fun e he => by simp at he; rcases he with ⟨a, -, rfl⟩ | rfl <;> exact ⟨_, rfl⟩)⟩
  | Confirm cf =>
    have hcf_run : discovery.Link.confirm6 lm.mem s1 s1.now cf = ok s1 := by
      unfold discovery.Link.confirm6; rw [inv1.ipv6_disabled_true, Std.bind_ok]; simp only [↓reduceIte]
    have hcall : linkApi.call s now (.Confirm cf) = ok (.Done, s1) := by
      change Link.call lm.mem s now (.Confirm cf) = _; unfold Link.call; rw [hadv, Std.bind_ok]
      change (do let s2' ← discovery.Link.confirm6 lm.mem s1 s1.now cf; ok (fictionet_interface_packets.LinkAnswer.Done, s2')) = _
      rw [hcf_run, bind_tc_ok]
    have hst_cf : _root_.Link.Calls.Step c q1 (.confirm now1.val ⟨bytes16 cf.neighbor⟩) q1 :=
      LinkStep.confirm_absent cf.neighbor hclk1
        (missedAt_false_of_not_overdue inv1.q_missed_false (inv1.not_overdue_real now1.val))
        (inv1.nd_empty.q_cache_none _) inv1.nd_empty.q_owedNs_nil inv1.q_missed_false
    have body2 := body.extend_normal (.snoc hrun_t hst_cf)
      (xs := [.above (.call (.Confirm cf)), .up (.answer fictionet_interface_packets.LinkAnswer.Done)])
      (by rw [List.flatMap_append, ht_b]; rfl) (by rw [List.flatMap_append, ht_a]; rfl)
      (by rw [List.flatMap_append, ht_u, List.nil_append]; exact .cons rfl .nil)
      (by rw [List.flatMap_append, ht_d]; exact .nil) inv1
    exact ⟨.Done, s1, (es_t ++ [_root_.Link.Calls.Ev.confirm now1.val ⟨bytes16 cf.neighbor⟩]).map LinkConfigEv.normal,
      hcall, ⟨{ cs with state := q1 }, body2⟩, hat_snoc _ (Or.inr rfl),
      disabledV6EthConfig_onTime body2.runs body2.inv _ _, (fun e he => by simp at he; rcases he with ⟨a, -, rfl⟩ | rfl <;> exact ⟨_, rfl⟩), linkConfigKept_logs_call body.kept body2.kept (fun e he => by simp at he; rcases he with ⟨a, -, rfl⟩ | rfl <;> exact ⟨_, rfl⟩)⟩
  | Report addr =>
    have hrep_run : discovery.Link.report lm.mem s1 addr = ok none := by
      unfold discovery.Link.report
      obtain ⟨pl, post_pl⟩ := LinkLayerNdCore.own_place_spec s1.nd addr (by rw [inv1.nd_empty.own_len_zero]; decide)
      have hpl_eq : pl = s1.nd.own_len := by
        have hle := post_pl.le; have h0v : s1.nd.own_len.val = 0 := by rw [inv1.nd_empty.own_len_zero]; rfl
        exact UScalar.eq_of_val_eq (by omega)
      rw [post_pl.run, Std.bind_ok, ite_eq_left hpl_eq]
    have hcall : linkApi.call s now (.Report addr) = ok (.Unreported, s1) := by
      change Link.call lm.mem s now (.Report addr) = _; unfold Link.call; dsimp only; rw [hadv, Std.bind_ok, hrep_run, Std.bind_ok]
    have hst_rep : _root_.Link.Calls.Step c q1 (.queryReport (bytes16 addr) none) q1 :=
      ⟨by simp [_root_.Link.Calls.State.reportOf, inv1.nd_empty.q_own_nil, inv1.nd_empty.q_dups_nil], rfl⟩
    have body2 := body.extend_normal (.snoc hrun_t hst_rep)
      (xs := [.above (.call (.Report addr)), .up (.answer fictionet_interface_packets.LinkAnswer.Unreported)])
      (by rw [List.flatMap_append, ht_b]; rfl) (by rw [List.flatMap_append, ht_a]; rfl)
      (by rw [List.flatMap_append, ht_u, List.nil_append]; exact .cons rfl .nil)
      (by rw [List.flatMap_append, ht_d]; exact .nil) inv1
    exact ⟨.Unreported, s1, (es_t ++ [_root_.Link.Calls.Ev.queryReport (bytes16 addr) none]).map LinkConfigEv.normal,
      hcall, ⟨{ cs with state := q1 }, body2⟩, hat_snoc _ (Or.inl rfl),
      disabledV6EthConfig_onTime body2.runs body2.inv _ _, (fun e he => by simp at he; rcases he with ⟨a, -, rfl⟩ | rfl <;> exact ⟨_, rfl⟩), linkConfigKept_logs_call body.kept body2.kept (fun e he => by simp at he; rcases he with ⟨a, -, rfl⟩ | rfl <;> exact ⟨_, rfl⟩)⟩
  | Parameters =>
    let router := LinkLayerNdCore.selectedRouter s1.nd
    let p : fictionet_interface_packets.LinkParameters :=
      { link_mtu := s1.nd.link_mtu, cur_hop_limit := s1.nd.cur_hop_limit, router := router }
    have parameters : discovery.Link.parameters lm.mem s1 = ok p := by
      unfold discovery.Link.parameters
      rw [LinkLayerNdCore.default_router_eq _ (by rw [inv1.nd_empty.router_next_zero]; decide), Std.bind_ok]
    have hcall : linkApi.call s now .Parameters = ok (.Parameters p, s1) := by
      change Link.call lm.mem s now .Parameters = _; unfold Link.call; rw [hadv, Std.bind_ok]
      change (do let lp ← discovery.Link.parameters lm.mem s1; ok (fictionet_interface_packets.LinkAnswer.Parameters lp, s1)) = _
      rw [parameters, bind_tc_ok]
    have hp_eq : readParameters p = q1.nd.vars.parameters (routerOf router) := by
      have hhop : q1.nd.vars.curHopLimit = s1.nd.cur_hop_limit.val :=
        congrArg _root_.Link.Nd.Host.Variables.curHopLimit inv1.shadow.vars_eq
      have hlm : s1.nd.link_mtu = s1.device_mtu := inv1.s_link_mtu
      have hqm : q1.nd.vars.linkMtu = s1.device_mtu.val := inv1.q_link_mtu
      simp only [readParameters_eq, p, _root_.Link.Nd.Host.Variables.parameters, hhop, hlm, hqm]
    have selected := LinkLayerNdCore.selectedRouter_default inv1.shadow
    have hst_p : _root_.Link.Calls.Step c q1 (.queryParameters (readParameters p)) q1 :=
      ⟨⟨routerOf router, selected, hp_eq⟩, rfl⟩
    have body2 := body.extend_normal (.snoc hrun_t hst_p)
      (xs := [.above (.call .Parameters), .up (.answer (.Parameters p))])
      (by rw [List.flatMap_append, ht_b]; rfl) (by rw [List.flatMap_append, ht_a]; rfl)
      (by rw [List.flatMap_append, ht_u, List.nil_append]; exact .cons rfl .nil)
      (by rw [List.flatMap_append, ht_d]; exact .nil) inv1
    exact ⟨.Parameters p, s1, (es_t ++ [_root_.Link.Calls.Ev.queryParameters (readParameters p)]).map LinkConfigEv.normal,
      hcall, ⟨{ cs with state := q1 }, body2⟩, hat_snoc _ (Or.inl rfl),
      disabledV6EthConfig_onTime body2.runs body2.inv _ _, (fun e he => by simp at he; rcases he with ⟨a, -, rfl⟩ | rfl <;> exact ⟨_, rfl⟩), linkConfigKept_logs_call body.kept body2.kept (fun e he => by simp at he; rcases he with ⟨a, -, rfl⟩ | rfl <;> exact ⟨_, rfl⟩)⟩

end LinkLayerForm
