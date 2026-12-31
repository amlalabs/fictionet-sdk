import LinkLayer.Lemmas.Progress.SimInvDef.Base

/-! # Notice pull and solicited Neighbor Advertisement progress steps -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerProgress

/-- What a notice pull gives about the log and next state. -/
structure SimStepUpPost (c : _root_.Link.Calls.Config) (dom : List Ip6) (rdom : List Ip6)
    (q : _root_.Link.Calls.State) (cur_t : Nat) (es : List _root_.Link.Calls.Ev)
    (q' : _root_.Link.Calls.State) : Prop where
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q'
  routers_eq : q'.nd.routers = q.nd.routers
  own : ∀ e ∈ es, (_root_.Link.Calls.rfc c).Own e
  from_at : (_root_.Link.Calls.rfc c).From cur_t es
  inv : SimInv c dom rdom q' cur_t
  rank_lt : simRank dom q' < simRank dom q

/-- Consume the head notice. If the first pop queues a router report,
consume the next head too, so the queue is shorter. -/
theorem sim_step_up {c : _root_.Link.Calls.Config} {dom rdom : List Ip6}
    {q : _root_.Link.Calls.State} {cur_t : Nat}
    (si : SimInv c dom rdom q cur_t) {u : _root_.Link.Calls.Up} {rest : List _root_.Link.Calls.Up}
    (hu : q.nd.owedUp = u :: rest) :
    ∃ es q', SimStepUpPost c dom rdom q cur_t es q' := by
  suffices ∃ es q', Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      (∀ e ∈ es, ∃ (notice : _root_.Link.Calls.Up) (selected : Option Ip6), e = .up notice selected) ∧
      ∃ queue router, queue.length = rest.length ∧
        q' = { q with nd := { q.nd with owedUp := queue, routerTold := router } } by
    obtain ⟨es, q', runs, events, queue, router, length, rfl⟩ := this
    refine ⟨es, _, runs, rfl, ?_, ?_, ?_, ?_⟩
    · intro e he
      obtain ⟨_, _, rfl⟩ := events e he
      exact ⟨rfl, rfl⟩
    · intro e he t ht
      obtain ⟨_, _, rfl⟩ := events e he
      cases ht
    · exact
        { dom_nodup := si.dom_nodup, dom_valid := si.dom_valid, arp_owed_nil := si.arp_owed_nil
          clock_le := si.clock_le, ipv6_enabled := si.ipv6_enabled, missed_false := si.missed_false
          not_overdue := si.not_overdue, transmits_one := si.transmits_one, bareIp_false := si.bareIp_false,
          mtu_bounds := si.mtu_bounds, own_nodup := si.own_nodup, own_valid := si.own_valid, dad_inv := si.dad_inv
          cache_dom := si.cache_dom, cache_link := si.cache_link, sent_le := si.sent_le
          owedNs_nodup := si.owedNs_nodup, owedNs_uniq := si.owedNs_uniq, owedNs_inv := si.owedNs_inv
          owedNa_inv := si.owedNa_inv, routers_dom := si.routers_dom, places_agree := si.places_agree
          unsendable := si.unsendable }
    · change queue.length + _ + (dom.map (simCacheWeight q)).sum +
          (q.nd.owedNa.map (simNaWeight q)).sum < simRank dom q
      unfold simRank
      rw [hu, length]
      simp only [List.length_cons]
      omega
  let popped : _root_.Link.Calls.State := { q with nd := { q.nd with owedUp := rest } }
  by_cases full : c.bareIp = false ∧ c.maxOwedUp = some q.nd.owedUp.length
  · obtain ⟨router, allowed⟩ := q.nd.exists_defaultRouter si.places_agree
    by_cases same : router = q.nd.routerTold
    · have step : _root_.Link.Calls.Step c q (.up u router) popped := by
        refine ⟨[], rest, hu, ?_⟩
        simp only [ite_eq_left full, ite_eq_left same]
        exact ⟨allowed, rfl⟩
      exact ⟨_, popped, runs_single_step step, by simp, rest, _, rfl, rfl⟩
    · let report := _root_.Link.Calls.Up.parameters (q.nd.vars.parameters router)
      let queued := { popped with nd := { popped.nd with owedUp := rest ++ [report], routerTold := router } }
      have room : ¬ q.nd.owedUp.length ≤ rest.length := by rw [hu]; simp
      have first : _root_.Link.Calls.Step c q (.up u router) queued := by
        refine ⟨[], rest, hu, ?_⟩
        rw [ite_eq_left full, ite_eq_right same]
        refine ⟨allowed, ?_⟩
        simp [queued, popped, report, _root_.Link.Calls.NdState.tell, full.2, room]
      obtain ⟨next, queue, head⟩ : ∃ next queue, rest ++ [report] = next :: queue := by
        cases rest with
        | nil => exact ⟨report, [], rfl⟩
        | cons next rest => exact ⟨next, rest ++ [report], rfl⟩
      let final := { popped with nd := { popped.nd with owedUp := queue, routerTold := router } }
      have second : _root_.Link.Calls.Step c queued (.up next router) final := by
        refine ⟨[], queue, head, ?_⟩
        split
        · exact ⟨allowed, by simp [queued, final, popped]⟩
        · simp [queued, final, popped]
      have length : queue.length = rest.length := by
        have lengths := congrArg List.length head
        simp at lengths
        omega
      refine ⟨[.up u router, .up next router], final,
        runs_append (runs_single_step first) (runs_single_step second), ?_, queue, router, length, rfl⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨u, router, rfl⟩
      · obtain rfl := List.mem_singleton.mp he
        exact ⟨next, router, rfl⟩
  · have step : _root_.Link.Calls.Step c q (.up u) popped := by
      refine ⟨[], rest, hu, ?_⟩
      rw [ite_eq_right full]
      rfl
    exact ⟨_, popped, runs_single_step step, by simp, rest, _, rfl, rfl⟩

/-- What `sim_step_na` gives about `es`, `q'`. -/
structure SimStepNaPost (c : _root_.Link.Calls.Config) (dom : List Ip6) (rdom : List Ip6) (q : _root_.Link.Calls.State) (cur_t : Nat) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q'
  routers_eq : q'.nd.routers = q.nd.routers
  own : ∀ e ∈ es, (_root_.Link.Calls.rfc c).Own e
  from_time : (_root_.Link.Calls.rfc c).From cur_t es
  inv : SimInv c dom rdom q' cur_t
  rank_lt : simRank dom q' < simRank dom q

/-- Priority 2: emit a ready solicited Neighbor Advertisement at `cur_t`.
Under `answerOnlyKnownNs`, if the neighbor cache currently holds a resolved
entry whose link address differs from `s.replyMac`, emit one `.retargetNa` step
first so the emitted frame matches the cache entry. -/
theorem sim_step_na {c : _root_.Link.Calls.Config} {dom rdom : List Ip6}
    {q : _root_.Link.Calls.State} {cur_t : Nat}
    (si : SimInv c dom rdom q cur_t) {s : _root_.Link.Calls.Solicited}
    (hs : s ∈ q.nd.owedNa)
    (hany_bound : (q.nd.own.any fun o => o.address == s.target && o.anycast) = true →
      cur_t ≤ s.received + maxAnycastDelayTime ∨
        q.nd.Moved cur_t (s.received + maxAnycastDelayTime) (fun _ => True))
    (hsrc_ready : c.answerOnlyKnownNs = true ∨ isUnspecified s.ip.src = true ∨
      (q.nd.cache s.ip.src).any (·.reach != .incomplete) = true) :
    ∃ es q', SimStepNaPost c dom rdom q cur_t es q' := by
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hs
  obtain ⟨hrecv, hass, hloop, hmcast, hdom_s, htype, hok, htgt, hreply_mac⟩ := si.owedNa_inv s hs
  let anyc : Bool := q.nd.own.any fun o => o.address == s.target && o.anycast
  -- Step 1 (optional): choose `dstMac`, target `s1` (possibly retargeted), and prefix run `es_pre` to `q_mid`
  have hprep : ∃ (dstMac : Mac) (s1 : _root_.Link.Calls.Solicited)
      (es_pre : List _root_.Link.Calls.Ev) (q_mid : _root_.Link.Calls.State),
      s1.received = s.received ∧ s1.ip = s.ip ∧ s1.icmp = s.icmp ∧ s1.target = s.target ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es_pre q_mid ∧
      (∀ e ∈ es_pre, (_root_.Link.Calls.rfc c).Own e) ∧
      (_root_.Link.Calls.rfc c).From cur_t es_pre ∧
      q_mid.arp.clock ≤ cur_t ∧ q_mid.nd.ipv6Disabled = false ∧ q_mid.nd.missedDeadline = false ∧
      ¬ Late c q_mid.nd cur_t ∧
      q_mid.nd.owedNa = pre ++ s1 :: post ∧
      q_mid.nd.own = q.nd.own ∧ q_mid.nd.cache = q.nd.cache ∧ q_mid.nd.vars = q.nd.vars ∧
      q_mid.nd.routers = q.nd.routers ∧
      { q_mid.at cur_t with nd := { q_mid.nd with owedNa := pre ++ post, missedDeadline := false } } =
        { q.at cur_t with nd := { q.nd with owedNa := pre ++ post, missedDeadline := false } } ∧
      (isMulticast (if isUnspecified s.ip.src then allNodes else s.ip.src) = true →
        dstMac = multicastMac (if isUnspecified s.ip.src then allNodes else s.ip.src)) ∧
      (isMulticast (if isUnspecified s.ip.src then allNodes else s.ip.src) = false →
        if c.answerOnlyKnownNs then
          s1.replyMac = some dstMac ∧
          ∀ en m, q.nd.cache (if isUnspecified s.ip.src then allNodes else s.ip.src) = some en →
            en.reach ≠ .incomplete → en.linkAddr = some m → dstMac = m
        else ∃ en, q.nd.cache (if isUnspecified s.ip.src then allNodes else s.ip.src) = some en ∧
          en.reach ≠ .incomplete ∧ en.linkAddr = some dstMac) := by
    cases hu : isUnspecified s.ip.src with
    | true =>
      refine ⟨multicastMac allNodes, s, [], q, rfl, rfl, rfl, rfl, .nil rfl,
        (fun _ h => by cases h), (fun _ h => by cases h),
        si.clock_le, si.ipv6_enabled, si.missed_false, si.not_overdue, hsplit, rfl, rfl, rfl, rfl, rfl,
        (fun _ => rfl), (fun h => by simp only [] at h; cases h)⟩
    | false =>
      by_cases hkn : c.answerOnlyKnownNs = true
      · cases hc : q.nd.cache s.ip.src with
        | none =>
          cases hrm : s.replyMac with
          | none =>
            have hs_some := hreply_mac hkn hu
            rw [hrm] at hs_some; cases hs_some
          | some m =>
            refine ⟨m, s, [], q, rfl, rfl, rfl, rfl, .nil rfl,
              (fun _ h => by cases h), (fun _ h => by cases h),
              si.clock_le, si.ipv6_enabled, si.missed_false, si.not_overdue, hsplit, rfl, rfl, rfl, rfl, rfl,
              (fun h => by simp [hmcast] at h), (fun _ => by
                simp only [hkn, ↓reduceIte, hrm, true_and]
                intro en m' hc'
                simp only [Bool.false_eq_true, ↓reduceIte] at hc'
                rw [hc] at hc'; cases hc')⟩
        | some en =>
          by_cases hinc : en.reach = .incomplete
          · cases hrm : s.replyMac with
            | none =>
              have hs_some := hreply_mac hkn hu
              rw [hrm] at hs_some; cases hs_some
            | some m =>
              refine ⟨m, s, [], q, rfl, rfl, rfl, rfl, .nil rfl,
                (fun _ h => by cases h), (fun _ h => by cases h),
                si.clock_le, si.ipv6_enabled, si.missed_false, si.not_overdue, hsplit, rfl, rfl, rfl, rfl, rfl,
                (fun h => by simp [hmcast] at h), (fun _ => by
                  simp only [hkn, ↓reduceIte, hrm, true_and]
                  intro en' m' hc' hne'
                  simp only [Bool.false_eq_true, ↓reduceIte] at hc'
                  rw [hc, Option.some.injEq] at hc'; subst hc'
                  exact absurd hinc hne')⟩
          · obtain ⟨m, hm⟩ := si.cache_link s.ip.src en hc hinc
            let s1 : _root_.Link.Calls.Solicited := { s with replyMac := some m }
            let q_mid : _root_.Link.Calls.State :=
              { q with nd := { q.nd with owedNa := pre ++ s1 :: post } }
            have hstep_rt : _root_.Link.Calls.Step c q (.retargetNa s m) q_mid :=
              LinkStep.retargetNa_iff.mpr ⟨pre, post,
                { known_only := hkn, ipv6_on := si.ipv6_enabled,
                  owed_split := hsplit,
                  specified := hu, resolved := ⟨en, hc, hinc, hm⟩, next := rfl }⟩
            have hnod_mid : ¬ Late c q_mid.nd cur_t := by
              rintro ⟨-, h1 | h2 | h3 | ⟨s', hs', hany', hready', hlt'⟩ | h5⟩
              · exact si.not_overdue ⟨si.ipv6_enabled, Or.inl h1⟩
              · exact si.not_overdue ⟨si.ipv6_enabled, Or.inr (Or.inl h2)⟩
              · exact si.not_overdue ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inl h3))⟩
              · rcases List.mem_append.mp hs' with hpre | hcons
                · exact si.not_overdue ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inr (Or.inl
                    ⟨s', by rw [hsplit]; exact List.mem_append_left _ hpre, hany', hready', hlt'⟩)))⟩
                · rcases List.mem_cons.mp hcons with rfl | hpost
                  · exact si.not_overdue ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inr (Or.inl
                      ⟨s, hs, hany', hready', hlt'⟩)))⟩
                  · exact si.not_overdue ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inr (Or.inl
                      ⟨s', by rw [hsplit]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hpost),
                        hany', hready', hlt'⟩)))⟩
              · exact si.not_overdue ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inr (Or.inr h5)))⟩
            refine ⟨m, s1, [.retargetNa s m], q_mid, rfl, rfl, rfl, rfl, runs_single_step hstep_rt,
              (fun e he => by simp at he; subst he; exact ⟨rfl, rfl⟩),
              (fun e he t' ht => by
                simp only [List.mem_singleton] at he; subst he
                simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at ht),
              si.clock_le, si.ipv6_enabled, si.missed_false, hnod_mid, rfl, rfl, rfl, rfl, rfl,
              (by simp [q_mid, _root_.Link.Calls.State.at]),
              (fun h => by simp [hmcast] at h), (fun _ => by
                simp only [hkn, ↓reduceIte, s1, true_and]
                intro en' m' hc' _ hm'
                simp only [Bool.false_eq_true, ↓reduceIte] at hc'
                rw [hc, Option.some.injEq] at hc'; subst hc'
                rw [hm, Option.some.injEq] at hm'; exact hm')⟩
      · have hkn_f : c.answerOnlyKnownNs = false := Bool.eq_false_iff.mpr hkn
        have hres : (q.nd.cache s.ip.src).any (·.reach != .incomplete) = true := by
          rcases hsrc_ready with h0 | h1 | h2
          · exact absurd h0 hkn
          · rw [hu] at h1; cases h1
          · exact h2
        cases hc : q.nd.cache s.ip.src with
        | none => rw [hc] at hres; cases hres
        | some en =>
          rw [hc] at hres
          simp only [Option.any_some, bne_iff_ne] at hres
          obtain ⟨m, hm⟩ := si.cache_link s.ip.src en hc hres
          refine ⟨m, s, [], q, rfl, rfl, rfl, rfl, .nil rfl,
            (fun _ h => by cases h), (fun _ h => by cases h),
            si.clock_le, si.ipv6_enabled, si.missed_false, si.not_overdue, hsplit, rfl, rfl, rfl, rfl, rfl,
            (fun h => by simp [hmcast] at h), (fun _ => by
              simp only [hkn_f, Bool.false_eq_true, ↓reduceIte]
              exact ⟨en, hc, hres, hm⟩)⟩
  obtain ⟨dstMac, s1, es_pre, q_mid, hs1_recv, hs1_ip, hs1_icmp, hs1_tgt, hrun_pre, hown_pre, hfrom_pre,
    hmid_clk, hmid_en, hmid_md, hmid_nod, hmid_split, hmid_own, hmid_cache, hmid_vars, hmid_routers,
    hmid_next, hdm1, hdm2⟩ := hprep
  have hsnd : q_mid.nd.sender c = q.nd.sender c := by
    unfold _root_.Link.Calls.NdState.sender
    rw [hmid_vars]
    congr 1
    · funext a
      simp [_root_.Link.Calls.NdState.assigned, hmid_own]
    · funext a
      simp [_root_.Link.Calls.NdState.tentative, _root_.Link.Calls.NdState.test, hmid_own]
  have hwf : (q_mid.nd.sender c).WellFormedUpTo c.deviceMtu := by
    rw [hsnd]; exact si.sender_wf
  obtain ⟨opts, ip, icmp, r, w, hip_dst, hr_dst, hopt, heie⟩ :=
    build_na_encodes hwf rfl (fun _ => id) s1 anyc dstMac
      (by rw [hsnd, hs1_tgt]; exact hass)
      (by rw [hs1_ip]; exact hloop) (fun _ => by rw [hs1_ip]; exact hmcast)
      (by rw [hs1_icmp]; exact htype) (by rw [hs1_ip, hs1_icmp]; exact hok)
      (by rw [hs1_icmp, hs1_tgt]; exact htgt) (by rw [hs1_ip]; exact hdm1)
  set rep := naReply false (q_mid.nd.sender c).mac s1.ip.src s1.ip.dst s1.target anyc false true
  have hrep_dst : rep.destination = (if isUnspecified s.ip.src then allNodes else s.ip.src) := by
    simp only [rep, naReply, hs1_ip]
    by_cases hu : s.ip.src = unspecified
    · have hut := (isUnspecified_iff_eq _).mpr hu
      rw [ite_eq_left_of_eq_true _ _ (eq_true hu), ite_eq_left_of_eq_true _ _ (eq_true hut)]
    · have huf : isUnspecified s.ip.src = false := by
        cases h : isUnspecified s.ip.src
        · rfl
        · exact absurd ((isUnspecified_iff_eq _).mp h) hu
      rw [ite_eq_right_of_eq_false _ _ (eq_false hu), ite_eq_right_of_eq_false _ _ (by simp [huf])]
  -- The reply answers `s1` at any time from its receipt to the end of its
  -- window; past the window only as one a deferral moved (`NaAnswers`).
  have hans_at : ∀ tt, s1.received ≤ tt → (anyc = true → tt ≤ s1.received + maxAnycastDelayTime) →
      Answers false c.station.recog.station
        (fun a => q_mid.nd.own.any fun o => o.address == a && o.anycast)
        (fun _ => false) [(s1.received, s1.ip.src, s1.ip.dst, s1.target)] [(tt, rep)] := by
    intro tt hle hwin
    refine ⟨id, fun _ _ h => h, fun i => ?_⟩
    have hi : i = ⟨0, by simp⟩ := Fin.ext (by
      have hlt : i.val < 1 := by exact i.isLt
      change i.val = 0; omega)
    subst hi
    refine ⟨hle, fun h => ?_, true, ?_⟩
    · simp only [Bool.or_false, hmid_own, hs1_tgt] at h
      exact hwin h
    · change rep = naReply false c.station.recog.station s1.ip.src s1.ip.dst s1.target
        (q_mid.nd.own.any fun o => o.address == s1.target && o.anycast) false true
      simp only [rep, _root_.Link.Calls.NdState.sender, hmid_own, hs1_tgt, anyc]
  have hdef : q_mid.nd.deferrals = q.nd.deferrals := by
    have h := congrArg (fun x : _root_.Link.Calls.State => x.nd.deferrals) hmid_next
    simpa [_root_.Link.Calls.State.at] using h
  have hans : _root_.Link.Calls.NaAnswers c q_mid.nd s1 cur_t rep := by
    by_cases hwin : anyc = true → cur_t ≤ s.received + maxAnycastDelayTime
    · exact Or.inl (hans_at _ (by rw [hs1_recv]; exact hrecv) (fun h => by rw [hs1_recv]; exact hwin h))
    · have ha : anyc = true := Classical.byContradiction fun hna => hwin (fun h => absurd h hna)
      have hmv : q.nd.Moved cur_t (s.received + maxAnycastDelayTime) (fun _ => True) := by
        rcases hany_bound ha with h | h
        · exact absurd (fun _ => h) hwin
        · exact h
      obtain ⟨b, hb, hd, -⟩ := hmv
      refine Or.inr ⟨⟨b, by rw [hdef]; exact hb, by rw [hs1_recv]; exact hd, trivial⟩,
        hans_at _ (Nat.le_add_right _ _) (fun _ => le_refl _)⟩
  let q' : _root_.Link.Calls.State :=
    { q.at cur_t with nd := { q.nd with owedNa := pre ++ post, missedDeadline := false } }
  have hstep : _root_.Link.Calls.Step c q_mid (.na cur_t s1 rep opts ip icmp r w) q' := by
    refine LinkStep.na_iff.mpr ⟨pre, post, false, { clock_le := hmid_clk, ethernet := si.bareIp_false, ipv6_on := hmid_en, owed_split := hmid_split, missed := missedAt_of_not_late hmid_md hmid_nod, answers := hans, encodes := heie, dst_eq := hip_dst, unicast_resolved := ?_, tlla := hopt, next := hmid_next.symm }⟩
    intro hnmc
    rw [hip_dst, hrep_dst] at hnmc ⊢
    rw [hmid_cache]
    have hdm := hdm2 hnmc
    by_cases hkn : c.answerOnlyKnownNs = true
    · simp only [hkn, ↓reduceIte] at hdm ⊢
      exact ⟨by rw [hr_dst]; exact hdm.1, fun en m hc' hne' hm' => hr_dst.trans (hdm.2 en m hc' hne' hm')⟩
    · have hkn_f : c.answerOnlyKnownNs = false := Bool.eq_false_iff.mpr hkn
      simp only [hkn_f, Bool.false_eq_true, ↓reduceIte] at hdm ⊢
      obtain ⟨en, hc, hne, hm⟩ := hdm
      exact ⟨en, dstMac, hc, hne, hm, hr_dst⟩
  have hnod' : ¬ Late c q'.nd cur_t := by
    rintro ⟨-, h1 | h2 | h3 | ⟨s', hs', hany', hready', hlt'⟩ | h5⟩
    · exact si.not_overdue ⟨si.ipv6_enabled, Or.inl h1⟩
    · exact si.not_overdue ⟨si.ipv6_enabled, Or.inr (Or.inl h2)⟩
    · exact si.not_overdue ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inl h3))⟩
    · have hs'_mem : s' ∈ q.nd.owedNa := by
        rw [hsplit]; simp only [q', List.mem_append] at hs' ⊢
        rcases hs' with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)
      exact si.not_overdue ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inr (Or.inl ⟨s', hs'_mem, hany', hready', hlt'⟩)))⟩
    · exact si.not_overdue ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inr (Or.inr h5)))⟩
  refine ⟨es_pre ++ [.na cur_t s1 rep opts ip icmp r w], q',
    runs_append hrun_pre (runs_single_step hstep), rfl,
    own_append hown_pre (fun e he => by simp at he; subst he; exact ⟨rfl, rfl⟩),
    from_append hfrom_pre (fun e he t' ht => by
      simp only [List.mem_singleton] at he; subst he
      simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at ht; omega),
    ?_, ?_⟩
  · refine
      { dom_nodup := si.dom_nodup, dom_valid := si.dom_valid
        arp_owed_nil := si.arp_owed_nil, clock_le := le_refl _
        ipv6_enabled := si.ipv6_enabled, missed_false := rfl, not_overdue := hnod'
        transmits_one := si.transmits_one, bareIp_false := si.bareIp_false, mtu_bounds := si.mtu_bounds
        own_nodup := si.own_nodup, own_valid := si.own_valid, dad_inv := si.dad_inv
        cache_dom := si.cache_dom, cache_link := si.cache_link, sent_le := si.sent_le
        owedNs_nodup := si.owedNs_nodup, owedNs_uniq := si.owedNs_uniq, owedNs_inv := si.owedNs_inv
        owedNa_inv := fun s' hs' => by
          apply si.owedNa_inv s'
          rw [hsplit]; simp only [q', List.mem_append] at hs' ⊢
          rcases hs' with h | h
          · exact Or.inl h
          · exact Or.inr (List.mem_cons_of_mem _ h)
        routers_dom := si.routers_dom, places_agree := si.places_agree, unsendable := si.unsendable }
  · unfold simRank
    have hna_lt : (q'.nd.owedNa.map (simNaWeight q')).sum < (q.nd.owedNa.map (simNaWeight q)).sum := by
      have hfn : simNaWeight q' = simNaWeight q := rfl
      rw [hfn, hsplit]
      simp only [q', List.map_append, List.map_cons, List.sum_append, List.sum_cons]
      have hpos : 0 < simNaWeight q s := by unfold simNaWeight; split <;> omega
      omega
    have hc_eq : (dom.map (simCacheWeight q')).sum = (dom.map (simCacheWeight q)).sum := rfl
    simp only [q', hc_eq] at hna_lt ⊢
    omega

/-- Drop an expired unresolved anycast solicited NA at `cur_t`. -/
theorem sim_step_expire_anycast {c : _root_.Link.Calls.Config} {dom rdom : List Ip6}
    {q : _root_.Link.Calls.State} {cur_t : Nat}
    (si : SimInv c dom rdom q cur_t) {s : _root_.Link.Calls.Solicited}
    (hs : s ∈ q.nd.owedNa)
    (hany : (q.nd.own.any fun o => o.address == s.target && o.anycast) = true)
    (hexp : s.received + maxAnycastDelayTime < cur_t)
    (hspec : isUnspecified s.ip.src = false)
    (hunres : (q.nd.cache s.ip.src).all (·.reach == .incomplete) = true) :
    ∃ es q', SimStepNaPost c dom rdom q cur_t es q' := by
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hs
  let q' : _root_.Link.Calls.State :=
    { q.at cur_t with nd := { q.nd with owedNa := pre ++ post, missedDeadline := false } }
  have hstep : _root_.Link.Calls.Step c q (.expireUnresolvedAnycastNa cur_t s) q' :=
    LinkStep.expireUnresolvedAnycastNa_iff.mpr ⟨pre, post, false,
      { clock_le := si.clock_le, ipv6_on := si.ipv6_enabled, owed_split := hsplit,
        missed := missedAt_of_not_late si.missed_false si.not_overdue,
        anycast := hany, delay_passed := hexp, src_specified := hspec, src_unresolved := hunres, next := rfl }⟩
  have hnod' : ¬ Late c q'.nd cur_t := by
    rintro ⟨-, h1 | h2 | h3 | ⟨s', hs', hany', hready', hlt'⟩ | h5⟩
    · exact si.not_overdue ⟨si.ipv6_enabled, Or.inl h1⟩
    · exact si.not_overdue ⟨si.ipv6_enabled, Or.inr (Or.inl h2)⟩
    · exact si.not_overdue ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inl h3))⟩
    · have hs'_mem : s' ∈ q.nd.owedNa := by
        rw [hsplit]; simp only [q', List.mem_append] at hs' ⊢
        rcases hs' with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)
      exact si.not_overdue ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inr (Or.inl ⟨s', hs'_mem, hany', hready', hlt'⟩)))⟩
    · exact si.not_overdue ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inr (Or.inr h5)))⟩
  refine ⟨[.expireUnresolvedAnycastNa cur_t s], q', runs_single_step hstep, rfl,
    fun e he => by simp at he; subst he; exact ⟨rfl, rfl⟩,
    fun e he t' ht => by
      simp only [List.mem_singleton] at he; subst he
      simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at ht; omega,
    ?_, ?_⟩
  · refine
      { dom_nodup := si.dom_nodup, dom_valid := si.dom_valid
        arp_owed_nil := si.arp_owed_nil, clock_le := le_refl _
        ipv6_enabled := si.ipv6_enabled, missed_false := rfl, not_overdue := hnod'
        transmits_one := si.transmits_one, bareIp_false := si.bareIp_false, mtu_bounds := si.mtu_bounds
        own_nodup := si.own_nodup, own_valid := si.own_valid, dad_inv := si.dad_inv
        cache_dom := si.cache_dom, cache_link := si.cache_link, sent_le := si.sent_le
        owedNs_nodup := si.owedNs_nodup, owedNs_uniq := si.owedNs_uniq, owedNs_inv := si.owedNs_inv
        owedNa_inv := fun s' hs' => by
          apply si.owedNa_inv s'
          rw [hsplit]; simp only [q', List.mem_append] at hs' ⊢
          rcases hs' with h | h
          · exact Or.inl h
          · exact Or.inr (List.mem_cons_of_mem _ h)
        routers_dom := si.routers_dom, places_agree := si.places_agree, unsendable := si.unsendable }
  · unfold simRank
    have hna_lt : (q'.nd.owedNa.map (simNaWeight q')).sum < (q.nd.owedNa.map (simNaWeight q)).sum := by
      have hfn : simNaWeight q' = simNaWeight q := rfl
      rw [hfn, hsplit]
      simp only [q', List.map_append, List.map_cons, List.sum_append, List.sum_cons]
      have hpos : 0 < simNaWeight q s := by unfold simNaWeight; split <;> omega
      omega
    have hc_eq : (dom.map (simCacheWeight q')).sum = (dom.map (simCacheWeight q)).sum := rfl
    simp only [q', hc_eq] at hna_lt ⊢
    omega


/-- The link that only answers known sources is done with an owed answer: it sends it, or drops one whose time is over. -/
theorem sim_step_answer {c : _root_.Link.Calls.Config} {dom rdom : List Ip6}
    {q : _root_.Link.Calls.State} {cur_t : Nat} (knownSources : c.answerOnlyKnownNs = true)
    (si : SimInv c dom rdom q cur_t) {s : _root_.Link.Calls.Solicited} (hs : s ∈ q.nd.owedNa) :
    ∃ es q', SimStepNaPost c dom rdom q cur_t es q' := by
  by_cases expired : (q.nd.own.any fun o => o.address == s.target && o.anycast) = true ∧
      s.received + maxAnycastDelayTime < cur_t
  · by_cases ready : isUnspecified s.ip.src = true ∨ (q.nd.cache s.ip.src).any (·.reach != .incomplete) = true
    · refine sim_step_na si hs (fun _ => .inr ?_) (.inl knownSources)
      by_contra still
      exact si.not_overdue ⟨si.ipv6_enabled, .inr (.inr (.inr (.inl ⟨s, hs, expired.1, ready, expired.2, still⟩)))⟩
    · push Not at ready
      refine sim_step_expire_anycast si hs expired.1 expired.2 (Bool.eq_false_iff.mpr ready.1) ?_
      cases found : q.nd.cache s.ip.src with
      | none => rfl
      | some en => simpa [found] using ready.2
  · refine sim_step_na si hs (fun anycast => .inl ?_) (.inl knownSources)
    by_contra late
    exact expired ⟨anycast, by omega⟩

end LinkLayerProgress
