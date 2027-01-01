import LinkLayer.Step.DisabledV6Eth.ModelProjection


/-! # Disabled Ethernet proof: Tick -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerTop
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerDisabledV6Eth

variable {lm : _root_.Link.Calls.LinkMemory}

/-! ## Section 3: Recoverability, `OnTime`, `clock`, `tick`, and `wake` -/

private theorem drain_owedUp_steps {c : _root_.Link.Calls.Config} :
    ∀ (us : List _root_.Link.Calls.Up) (q : _root_.Link.Calls.State),
      q.nd.owedUp = us → (∀ a, q.nd.routers a = none) → q.nd.routerTold = none →
      ∃ q', Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) (us.map .up) q' ∧
        q' = { q with nd := { q.nd with owedUp := [] } } := by
  intro us
  induction us with
  | nil =>
    intro q hq _ _
    exact ⟨q, .nil rfl, by cases q with | mk _ _ _ nd0 _ => cases nd0; simp only at hq; subst hq; rfl⟩
  | cons u rest ih =>
    intro q hq empty told
    let q1 : _root_.Link.Calls.State := { q with nd := { q.nd with owedUp := rest } }
    have hst : _root_.Link.Calls.Step c q (.up u) q1 := disabled_up_step empty told hq
    obtain ⟨q', hr', hq'⟩ := ih q1 rfl empty told
    refine ⟨q', ?_, by rw [hq']⟩
    have h1 : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) [.up u] q1 :=
      .snoc (log := []) (.nil rfl) hst
    simpa [List.singleton_append] using runs_append h1 hr'

/-- Any state under `DisabledV6EthInv` is `Recoverable` at every time `t`:
draining ARP replies and upward reports uses only untimed own events and reaches `Done`. -/
theorem disabled_recoverable_any {c : _root_.Link.Calls.Config} {s : lm.State}
    {l : List _root_.Link.Calls.Ev} {q : _root_.Link.Calls.State}
    (hrun : Machines.Rfc.Runs (fun q₀ => q₀ = _root_.Link.Calls.State.initial c)
      (_root_.Link.Calls.Step c) l q)
    (inv : DisabledV6EthInv c s q) (t : Nat) :
    (_root_.Link.Calls.rfc c).Recoverable l t := by
  have henc := LinkLayerProgress.arp_owed_encodable_of_stateInv inv.shadow
  obtain ⟨ext1, hown1, htime1, hrun1⟩ :=
    LinkLayerProgress.drain_arp_owed (c := c) inv.shadow.bareIp_false q.arp.owed.length q rfl henc
  let q1 : _root_.Link.Calls.State := { q with arp := { q.arp with owed := [] } }
  obtain ⟨q2, hrun2, hq2⟩ := drain_owedUp_steps (c := c) q1.nd.owedUp q1 rfl
    inv.nd_empty.q_routers_none inv.router_told_none
  refine ⟨ext1 ++ q1.nd.owedUp.map .up, ?_, ?_, q2,
    runs_append hrun (runs_append hrun1 hrun2), ?_⟩
  · intro e he
    rcases List.mem_append.mp he with h1 | h2
    · exact hown1 e h1
    · rw [List.mem_map] at h2; obtain ⟨u, -, rfl⟩ := h2; exact ⟨rfl, rfl⟩
  · intro e he t' ht'
    rcases List.mem_append.mp he with h1 | h2
    · rw [htime1 e h1] at ht'; cases ht'
    · rw [List.mem_map] at h2; obtain ⟨u, -, rfl⟩ := h2; cases ht'
  · subst hq2
    refine ⟨⟨rfl, ?_⟩, rfl, inv.q_missed_false, fun h => by rw [inv.q_ipv6_disabled] at h; cases h⟩
    intro ea hea
    exact inv.fresh ea hea

theorem disabled_onTime {c : _root_.Link.Calls.Config} {s' : lm.State}
    {l es : List _root_.Link.Calls.Ev} {q' : _root_.Link.Calls.State}
    (hrun : Machines.Rfc.Runs (fun q₀ => q₀ = _root_.Link.Calls.State.initial c)
      (_root_.Link.Calls.Step c) (l ++ es) q')
    (inv' : DisabledV6EthInv c s' q') (t t' : Nat) :
    Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es t t' :=
  fun _ => disabled_recoverable_any hrun inv' t

theorem disabled_clock_eq_max {c : _root_.Link.Calls.Config} {s : lm.State}
    {l : List _root_.Link.Calls.Ev} {q : _root_.Link.Calls.State}
    (hrun : Machines.Rfc.Runs (fun q₀ => q₀ = _root_.Link.Calls.State.initial c)
      (_root_.Link.Calls.Step c) l q)
    (inv : DisabledV6EthInv c s q) (now : U64) :
    (_root_.Link.Calls.rfc c).clock l now = max s.now.val (min now.val (U64.max - 1)) := by
  have hclk : q.arp.clock = s.now.val := inv.shadow.clock_eq
  simp only [Machines.Rfc.clock, Machines.callTime, ← LinkLayerTop.runs_clock_eq_latest hrun, hclk]
  omega

/-- Flush expired ARP table entries (keeping `q.arp.table` fresh) with zero RFC side-effects. -/
theorem disabled_flush_arp {c : _root_.Link.Calls.Config} {s : lm.State}
    {q : _root_.Link.Calls.State} (inv_sh : StateInv (shadowCfg c) (shadowLink s) (shadowState q))
    (hdis : q.nd.ipv6Disabled = true) (hmiss : q.nd.missedDeadline = false)
    (hmtu : q.nd.vars.linkMtu = s.device_mtu.val)
    (hne : NdEmpty s q) :
    ∃ es qf,
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es qf ∧
      (∀ e ∈ es, LinkSilentStamped c q.arp.clock e) ∧
      qf.arp.clock = q.arp.clock ∧
      (∀ ea ∈ qf.arp.table, qf.arp.clock < ea.2.merged + c.station.timeout) ∧
      StateInv (shadowCfg c) (shadowLink s) (shadowState qf) ∧
      qf.nd = q.nd ∧ qf.dups = q.dups ∧
      OnlyTime q.arp.clock es := by
  obtain ⟨es, q_sh', post⟩ := inv_sh.flush_expired_with_nd
  have hnod_sh : ¬ (shadowState q).nd.Overdue (shadowCfg c) (shadowState q).arp.clock := by
    intro hod
    rcases hod.2 with ⟨a, d, ht, -⟩ | ⟨a, en, hc, -⟩ | ⟨a, act, hns, -⟩ |
        ⟨sol, hna, -⟩ | ⟨r, dl, hr, -⟩
    · simp [_root_.Link.Calls.NdState.test, shadowState, hne.q_own_nil] at ht
    · rw [show (shadowState q).nd.cache a = none from hne.q_cache_none a] at hc; cases hc
    · rw [show (shadowState q).nd.owedNs = [] from hne.q_owedNs_nil] at hns; cases hns
    · rw [show (shadowState q).nd.owedNa = [] from hne.q_owedNa_nil] at hna; cases hna
    · rw [show (shadowState q).nd.routers r = none from hne.q_routers_none r] at hr; cases hr
  have hnd_f : q_sh'.nd = (shadowState q).nd := post.nd_kept hmiss hnod_sh
  obtain ⟨es', hrun_r, hbr, har, hur, hdr, htr⟩ :=
    project_arp_runs (c := c) inv_sh.bareIp_false hdis hmiss
      (List.flatMap_eq_nil_iff.mpr fun e he => (post.silent e he).above_nil)
      (List.flatMap_eq_nil_iff.mpr fun e he => (post.silent e he).up_nil)
      (fun e he => Or.inl (post.silent e he).below_nil)
      (fun e he => Or.inl (post.silent e he).down_nil)
      (by
        rw [hnd_f]
        have : (shadowState q).nd.owedUp = q.nd.owedUp := rfl
        rw [this, List.drop_length]; simp)
      post.runs
  let qf : _root_.Link.Calls.State := { q_sh' with nd := { q.nd with owedUp := q_sh'.nd.owedUp } }
  have hqf_nd : qf.nd = q.nd := by
    dsimp only [qf]
    have hou : q_sh'.nd.owedUp = q.nd.owedUp := by rw [hnd_f]; rfl
    cases q with | mk _ _ _ nd0 _ =>
      cases nd0; simp only at hou ⊢; rw [hou]
  have hsh_qf : shadowState qf = q_sh' := by
    have hnd_eq : (shadowState qf).nd = q_sh'.nd := by
      rw [hnd_f]; simp only [shadowState, hqf_nd]
    cases q_sh'; dsimp only [shadowState, qf] at hnd_eq ⊢; congr 1
  have hdups : qf.dups = q.dups := by
    rw [hne.q_dups_nil]
    cases hd : q_sh'.dups with
    | nil => rfl
    | cons x _ =>
      exfalso
      obtain ⟨o, ho, -⟩ := (post.inv.dups_mem x.1).mp ⟨x.2, by rw [hd]; exact List.mem_cons_self⟩
      have htake : (shadowLink s).nd.own.val.take (shadowLink s).nd.own_len.val = [] := by
        change s.nd.own.val.take s.nd.own_len.val = []
        rw [hne.own_len_zero]; rfl
      rw [htake] at ho; cases ho
  refine ⟨es', qf, hrun_r, fun e he => ?_, post.clock_eq, post.fresh, by rw [hsh_qf]; exact post.inv, hqf_nd, hdups, fun e he => ?_⟩
  · obtain ⟨e0, he0, hte0, -⟩ := htr e he
    exact
      { below_nil := List.flatMap_eq_nil_iff.mp (hbr.trans (List.flatMap_eq_nil_iff.mpr fun x hx => (post.silent x hx).below_nil)) e he
        above_nil := List.flatMap_eq_nil_iff.mp har e he
        up_nil := List.flatMap_eq_nil_iff.mp hur e he
        down_nil := List.flatMap_eq_nil_iff.mp (hdr.trans (List.flatMap_eq_nil_iff.mpr fun x hx => (post.silent x hx).down_nil)) e he
        time_eq := hte0.trans (post.silent e0 he0).time_eq }
  · obtain ⟨e0, he0, hte0, same⟩ := htr e he
    rcases same with rfl | ⟨t, rfl⟩
    · exact .inr (post.flushes _ he0)
    · have at_ : some t = some q.arp.clock := hte0.trans (post.silent e0 he0).time_eq
      cases at_
      exact .inl rfl

/-- Advance `s` to `now` under `DisabledV6EthInv`, emitting `[.tick now1]` and flushing stale ARP. -/
theorem disabled_tick {c : _root_.Link.Calls.Config} {s : lm.State}
    {q : _root_.Link.Calls.State} (inv : DisabledV6EthInv c s q) (now : U64) :
    let now1 : U64 := if callNow now > s.now then callNow now else s.now
    let s1 : lm.State := { s with now := now1 }
    ∃ es q1,
      Link.advance lm.mem s now = ok s1 ∧
      now1.val = max s.now.val (min now.val (U64.max - 1)) ∧
      s.now.val ≤ now1.val ∧
      now1.val < U64.max ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q1 ∧
      (∀ e ∈ es, (_root_.Link.Calls.rfc c).below e = [] ∧ (_root_.Link.Calls.rfc c).above e = [] ∧
        (_root_.Link.Calls.rfc c).up e = [] ∧ (_root_.Link.Calls.rfc c).down e = [] ∧
        ((_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some now1.val)) ∧
      q1.arp.clock = now1.val ∧
      q1.nd = q.nd ∧ q1.dups = q.dups ∧
      DisabledV6EthInv c s1 q1 ∧
      OnlyTime now1.val es ∧ .tick now1.val ∈ es := by
  let now1 : U64 := if callNow now > s.now then callNow now else s.now
  let s1 : lm.State := { s with now := now1 }
  have hnow1_val : now1.val = max s.now.val (min now.val (U64.max - 1)) := advance_now_val s now
  have hle : s.now.val ≤ now1.val := by rw [hnow1_val]; exact le_max_left _ _
  have hlt_max : now1.val < U64.max := by
    rw [hnow1_val]
    have h1 := inv.now_lt_max
    have h2 : min now.val (U64.max - 1) < U64.max := by
      have := u64_max_nat; omega
    omega
  have hstep_t : _root_.Link.Calls.Step c q (.tick now1.val) (q.at now1.val) := by
    have hclk : q.arp.clock = s.now.val := inv.shadow.clock_eq
    refine ⟨by rw [hclk]; exact hle, false,
      missedAt_false_of_not_overdue inv.q_missed_false (inv.not_overdue_real now1.val), ?_⟩
    cases q with | mk arp _ _ nd0 _ =>
      cases arp; cases nd0
      have hm := inv.q_missed_false; simp only [_root_.Link.Calls.State.at] at hm ⊢; subst hm; rfl
  have inv1_sh : StateInv (shadowCfg c) (shadowLink s1) (shadowState (q.at now1.val)) :=
    inv.shadow.tick now1 hle
  have hne1 : NdEmpty s1 (q.at now1.val) :=
    { inv.nd_empty with }
  obtain ⟨es_f, q1, hrun_f, hsil_f, hclk_f, hfresh_f, inv1_sh', hnd1, hdups1, only_f⟩ :=
    disabled_flush_arp inv1_sh inv.q_ipv6_disabled inv.q_missed_false inv.q_link_mtu hne1
  have hrun1 : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) (.tick now1.val :: es_f) q1 :=
    runs_append (runs_single hstep_t) hrun_f
  refine ⟨.tick now1.val :: es_f, q1, advance_spec s now, hnow1_val, hle, hlt_max, hrun1, ?_, ?_, hnd1, hdups1, ?_,
    List.forall_mem_cons.mpr ⟨.inl rfl, only_f⟩, List.mem_cons_self⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl | hmem
    · exact ⟨rfl, rfl, rfl, rfl, Or.inr rfl⟩
    · have hs := hsil_f e hmem
      exact ⟨hs.below_nil, hs.above_nil, hs.up_nil, hs.down_nil, Or.inr hs.time_eq⟩
  · exact hclk_f
  · exact
      { device_mtu_eq := inv.device_mtu_eq
        station_device_mtu_eq := inv.station_device_mtu_eq
        device_mtu_lt := inv.device_mtu_lt
        s_link_mtu := inv.s_link_mtu
        q_link_mtu := by rw [hnd1]; exact inv.q_link_mtu
        q_ipv6_disabled := by rw [hnd1]; exact inv.q_ipv6_disabled
        q_missed_false := by rw [hnd1]; exact inv.q_missed_false
        now_lt_max := hlt_max
        nd_empty :=
          { due_max := inv.nd_empty.due_max
            own_len_zero := inv.nd_empty.own_len_zero
            cache_empty := inv.nd_empty.cache_empty
            routers_empty := inv.nd_empty.routers_empty
            router_told_zero := inv.nd_empty.router_told_zero
            router_next_zero := inv.nd_empty.router_next_zero
            enabled_no := inv.nd_empty.enabled_no
            solicit_at_max := inv.nd_empty.solicit_at_max
            owed_no_nd := inv.nd_empty.owed_no_nd
            q_own_nil := by rw [hnd1]; exact inv.nd_empty.q_own_nil
            q_dups_nil := by rw [hdups1]; exact inv.nd_empty.q_dups_nil
            q_cache_none := by rw [hnd1]; exact inv.nd_empty.q_cache_none
            q_routers_none := by rw [hnd1]; exact inv.nd_empty.q_routers_none
            q_owedNa_nil := by rw [hnd1]; exact inv.nd_empty.q_owedNa_nil
            q_owedNs_nil := by rw [hnd1]; exact inv.nd_empty.q_owedNs_nil
            q_enabled_none := by rw [hnd1]; exact inv.nd_empty.q_enabled_none
            q_rs_nil := by rw [hnd1]; exact inv.nd_empty.q_rs_nil }
        shadow := inv1_sh'
        cap := inv.cap.frame rfl rfl (le_refl _)
        fresh := hfresh_f }


end LinkLayerDisabledV6Eth
