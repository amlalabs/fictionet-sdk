import LinkLayer.Lemmas.Progress.Passed
import LinkLayer.Inv.State.Awaits
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Emit
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Progress.Agree
import LinkLayer.Lemmas.StationSend
import LinkLayer.Record.Clause.Calls
import LinkLayer.Record.Clause.Station
import LinkLayer.Lemmas.Progress.NdBuild
import LinkLayer.Record.Clause.Sender
import LinkLayer.Effect.Wake

/-! # Progress, recoverability, `wake`, quiescence, and `linkRank` for `Link<Arrays>`

This file: `build_na_encodes`, `ready_owed_offset_loop_spec`, `ready_owed_offset_spec`, `wake_eval`, `list_mem_owedNds_iff`, `list_mem_owedArps_iff`, and more. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerProgress

theorem build_na_encodes {maxMtu : Nat} {s : Sender} (hwf : s.WellFormedUpTo maxMtu) (hrole : s.role = .host)
    (hprox : ∀ a, ¬ s.proxied a)
    (sol : _root_.Link.Calls.Solicited) (anyc : Bool) (dstMac : Mac)
    (hass : s.assigned sol.target)
    (hsrc_loop : isLoopback sol.ip.src = false)
    (hsrc_mcast : isUnspecified sol.ip.src = false → isMulticast sol.ip.src = false)
    (hns_type : _root_.Link.byteAt sol.icmp 0 = Kind.neighborSolicitation.type)
    (hns_ok : commonBroken .neighborSolicitation sol.ip sol.icmp = [])
    (hns_tgt : ip6At sol.icmp 8 = sol.target)
    (hdst_mac : isMulticast (if isUnspecified sol.ip.src then allNodes else sol.ip.src) = true →
      dstMac = multicastMac (if isUnspecified sol.ip.src then allNodes else sol.ip.src)) :
    let rep := naReply false s.mac sol.ip.src sol.ip.dst sol.target anyc false true
    ∃ opts ip icmp r w,
      ip.dst = rep.destination ∧ r.dst = dstMac ∧
      hasOption opts optTargetLinkAddr = rep.tlla.isSome ∧
      EncodesInEthernetUpTo maxMtu s (.answers sol.ip sol.icmp)
        (.na rep.router rep.solicited rep.override rep.target) opts ip icmp r w := by
  dsimp only
  set rep := naReply false s.mac sol.ip.src sol.ip.dst sol.target anyc false true
  have hdst_eq : rep.destination = (if isUnspecified sol.ip.src then allNodes else sol.ip.src) := by
    simp only [rep, naReply]
    by_cases hu : sol.ip.src = unspecified
    · have hut : isUnspecified sol.ip.src = true := (isUnspecified_iff_eq _).mpr hu
      rw [ite_eq_left_of_eq_true _ _ (eq_true hu), ite_eq_left_of_eq_true _ _ (eq_true hut)]
    · have huf : isUnspecified sol.ip.src = false := by
        cases h : isUnspecified sol.ip.src
        · rfl
        · exact absurd ((isUnspecified_iff_eq _).mp h) hu
      rw [ite_eq_right_of_eq_false _ _ (eq_false hu), ite_eq_right_of_eq_false _ _ (by simp [huf])]
  have hsol_eq : rep.solicited = !isUnspecified sol.ip.src := by
    simp only [rep, naReply]
    by_cases hu : sol.ip.src = unspecified
    · have hut : isUnspecified sol.ip.src = true := (isUnspecified_iff_eq _).mpr hu
      rw [hut]; simp [hu]
    · have huf : isUnspecified sol.ip.src = false := by
        cases h : isUnspecified sol.ip.src
        · rfl
        · exact absurd ((isUnspecified_iff_eq _).mp h) hu
      rw [huf]; simp [hu]
  have htlla_some : rep.tlla = some s.mac := by simp [rep, naReply]
  let opt : RawOption := ⟨optTargetLinkAddr, 1, s.mac.toList⟩
  let ip : IpFields := ⟨sol.target, rep.destination, 255, [], 0, none⟩
  let icmp := build ip (.na rep.router rep.solicited rep.override rep.target) [opt]
  obtain ⟨hlen, h0, h1, hbody, hdrop, hres, hcs⟩ :=
    build_common_na ip rep.router rep.solicited rep.override rep.target [opt]
  have htgt_ok := hwf.2.2.2.1 sol.target (Or.inl hass)
  have hnot_dad : ¬ s.dadInProgress sol.target := fun hd => hwf.2.2.2.2 sol.target hd hass
  have hdst_unspec : isUnspecified rep.destination = false := by
    rw [hdst_eq]
    cases hu : isUnspecified sol.ip.src
    · exact hu
    · exact allNodes_props.1
  have hdst_loop : isLoopback rep.destination = false := by
    rw [hdst_eq]
    cases hu : isUnspecified sol.ip.src
    · exact hsrc_loop
    · exact allNodes_props.2.1
  have hmcast_sol : isMulticast rep.destination = true → rep.solicited = false := by
    intro hm
    rw [hdst_eq] at hm
    rw [hsol_eq]
    cases hu : isUnspecified sol.ip.src
    · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hm
      rw [hsrc_mcast hu] at hm; cases hm
    · rfl
  have hlen32 : icmp.length = 32 := by
    simpa [icmp, opt, RawOption.bytes] using hlen
  let s' : Sender := { s with linkMtu := max minLinkMtu (min s.linkMtu maxEthernetMtu) }
  have hwf' : s'.WellFormed := ⟨le_max_left _ _, by dsimp only [s', minLinkMtu, maxEthernetMtu]; omega, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2⟩
  have henc : _root_.Link.Nd.EncodesUpTo maxMtu s (.answers sol.ip sol.icmp)
      (.na rep.router rep.solicited rep.override rep.target) [opt] ip icmp := by
    refine ⟨hwf, ?_, hwf', by simp [Body.kind, Kind.fixedLen, hlen32], h0, h1, hbody, hdrop, hres, hcs,
      ?_, rfl, hdst_unspec, hdst_loop, htgt_ok.2.1, ?_, ?_⟩
    · have := hwf.1
      simp only [IpFields.packetSize, ip, hlen32, List.length_nil, minLinkMtu] at this ⊢
      omega
    · intro o ho
      simp only [List.mem_singleton] at ho; subst ho
      refine ⟨?_, ?_⟩
      · refine ⟨by simp [opt, optTargetLinkAddr], by simp [opt], by simp [opt], by simp [opt],
          fun _ => ⟨rfl, by simp [opt]⟩,
          fun h => by simp [opt, optTargetLinkAddr, optPrefixInfo] at h,
          fun h => by simp [opt, optTargetLinkAddr, optRedirectedHeader] at h,
          fun h => by simp [opt, optTargetLinkAddr, optMtu] at h⟩
      · exact ⟨fun h => by simp [opt, optTargetLinkAddr, optSourceLinkAddr] at h, fun _ => rfl⟩
    · have := hwf'.1
      simp only [IpFields.packetSize, ip, hlen32, List.length_nil, minLinkMtu] at this ⊢
      omega
    · refine ⟨hass, ?_, htgt_ok.2.2, hmcast_sol, ?_⟩
      · simp [rep, naReply, hrole]
      · refine ⟨hns_type, hns_ok, hdst_eq, hsol_eq, hns_tgt.symm,
          Or.inl (by rwa [hns_tgt]), by rwa [hns_tgt], fun _ => by simp [hasOption, opt],
          fun hp => absurd hp (hprox _)⟩
  obtain ⟨r, w, hrdst, heie⟩ := encodes_in_eth_of_encodes (dstMac := dstMac)
    henc rfl rfl rfl (fun hm => by
      change dstMac = multicastMac rep.destination
      change isMulticast rep.destination = true at hm
      rw [hdst_eq] at hm ⊢
      exact hdst_mac hm)
  exact ⟨[opt], ip, icmp, r, w, rfl, hrdst, by simp [hasOption, opt, htlla_some], heie⟩

/-! ## Section 4: `wake` and quiescence -/

/-- `wake` when nothing is deferred at the link's time. -/
theorem wake_eval (s : ArrayLink) (hdef : LinkEffect.deferredAt s.deferred s.now = false) :
    linkLayer.wake s = ok (if (s.owed_len > 0#usize) || (s.owed_up_len > 0#usize) then 0#u64
      else if s.arp_due < s.due then s.arp_due else s.due) :=
  LinkEffect.wake_plain Mem s hdef

theorem list_mem_owedNds_iff {l : List Owed} {out : ndwire.NdOut} :
    out ∈ owedNds l ↔ Owed.Nd out ∈ l := by
  unfold owedNds
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, h⟩
    cases x with
    | Arp _ => cases h
    | Nd m => simp at h; subst h; exact hx
  · intro h
    exact ⟨.Nd out, h, rfl⟩

theorem list_mem_owedArps_iff {l : List Owed} {a : ArpOut} :
    a ∈ owedArps l ↔ Owed.Arp a ∈ l := by
  unfold owedArps
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, h⟩
    cases x with
    | Arp b => simp at h; subst h; exact hx
    | Nd _ => cases h
  · intro h
    exact ⟨.Arp a, h, rfl⟩

theorem forall₂_mem_right {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {b : β} (hb : b ∈ l₂) : ∃ a ∈ l₁, R a b := by
  induction h with
  | nil => cases hb
  | cons hr _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨a, ha, hab⟩ := ih hb'
      exact ⟨a, List.mem_cons_of_mem _ ha, hab⟩

theorem forall₂_mem_left {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {a : α} (ha : a ∈ l₁) : ∃ b ∈ l₂, R a b := by
  induction h with
  | nil => cases ha
  | cons hr _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨b, hb, hab⟩ := ih ha'
      exact ⟨b, List.mem_cons_of_mem _ hb, hab⟩

/-- Before the time the link asks to be woken at, no deadline passes. -/
theorem wake_before_timers {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    {w : U64} (hplain : w = LinkEffect.plainWake s)
    {t : Nat} (pos : 0 < t) (ht : w.val = U64.max ∨ t ≤ w.val) :
    s.owed_len.val = 0 ∧ ¬ TimerPassed c q.nd t := by
  have hw_eq := hplain
  unfold LinkEffect.plainWake at hw_eq
  have hready_eq : s.owed_len.val = 0 ∧ s.owed_up_len.val = 0 := by
    by_cases hc : (s.owed_len > 0#usize) || (s.owed_up_len > 0#usize)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at hw_eq
      subst hw_eq
      have h0 : (0#u64).val = 0 := rfl
      have hmax := u64_max_nat
      omega
    · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hc
      have h1 : ¬ (0 < s.owed_len.val) := fun h => hc.1 (by scalar_tac)
      have h2 : ¬ (0 < s.owed_up_len.val) := fun h => hc.2 (by scalar_tac)
      omega
  have hw_le_due : w.val ≤ s.due.val := by
    have hc : ((s.owed_len > 0#usize) || (s.owed_up_len > 0#usize)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact ⟨by scalar_tac, by scalar_tac⟩
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at hw_eq
    rw [hw_eq]
    split <;> rename_i h
    · scalar_tac
    · exact le_refl _
  have hdue_bound : ∀ d : Nat, s.due.val ≤ activeAt d → t ≤ d := by
    intro d hd
    unfold activeAt at hd
    have hmax := u64_max_nat
    rcases ht with hwm | htw
    · omega
    · omega
  have hvars := inv.vars_eq
  have hret_eq : q.nd.vars.retransTimer = s.nd.retrans_ms.val := by rw [hvars]
  have htr1 : c.transmits = 1 := by rw [inv.transmits_eq, inv.dad_one]; rfl
  refine ⟨hready_eq.1, ?_⟩
  rintro (⟨a, d, htest, hcase⟩ | ⟨a, en, hc, hcase⟩ | ⟨a, act, hmem, sends, hlt⟩ | ⟨a, d, hrt, hlt⟩)
  · -- Case 1: tentative address DAD timer
    unfold _root_.Link.Calls.NdState.test at htest
    rw [List.findSome?_eq_some_iff] at htest
    obtain ⟨l₁, ox, l₂, hown_eq, hox, -⟩ := htest
    have hox_mem : ox ∈ q.nd.own := by rw [hown_eq]; simp
    rw [inv.own_eq, List.mem_filterMap] at hox_mem
    obtain ⟨o, ho_take, ho_eq⟩ := hox_mem
    obtain ⟨i, hi_len, ho_get⟩ : ∃ i < s.nd.own_len.val, s.nd.own.val[i]? = some o := by
      obtain ⟨i, hi, hget⟩ := List.getElem_of_mem ho_take
      have hown4 : s.nd.own.val.length = 4 := s.nd.own.property
      have hown_le := inv.own_len_le
      have hi1 : i < s.nd.own_len.val := by
        simp only [List.length_take] at hi; omega
      have hi2 : i < s.nd.own.val.length := by omega
      refine ⟨i, hi1, ?_⟩
      rw [List.getElem?_eq_getElem hi2]
      rw [List.getElem_take] at hget
      exact congrArg some hget
    cases hst : o.state with
    | Tentative =>
      simp only [hst, Option.some.injEq] at ho_eq
      subst ho_eq
      simp only at hox
      split at hox
      · rename_i haeq
        simp only [Option.some.injEq] at hox
        subst hox
        have hd_le := inv.due_bound.2.1 i hi_len o ho_get hst
        have i_dad := inv.own_dad_inv i hi_len o ho_get hst
        have hsent_le := i_dad.sent_le
        have hstart_le := i_dad.started_le
        have hsent0 := i_dad.unsent
        have hsent1 := i_dad.sent_once
        rcases hcase with ⟨hlt1, hlt2⟩ | ⟨heq1, hlt2⟩
        · have hs0 : o.dad.sent.val = 0 := by dsimp only at hlt1; omega
          obtain ⟨hdt, hdl⟩ := hsent0 hs0
          rw [← haeq, hdt] at hlt2
          simp only [List.getLast?_nil] at hlt2
          rw [inv.dadRetryAt_eq hi_len ho_get hst] at hlt2
          have ht_le := hdue_bound _ (hdl ▸ hd_le)
          omega
        · have hs1 : o.dad.sent.val = 1 := by dsimp only at heq1; omega
          obtain ⟨hdt, -, hdl⟩ := hsent1 hs1
          rw [← haeq, hdt] at hlt2
          simp only [List.getLast?_singleton, Option.getD_some] at hlt2
          have ht_le := hdue_bound _ (hdl ▸ hd_le)
          rw [hret_eq] at hlt2
          omega
      · cases hox
    | Assigned =>
      simp only [hst, Option.some.injEq] at ho_eq
      subst ho_eq
      simp only at hox
      split at hox <;> cases hox
    | Duplicate =>
      simp [hst] at ho_eq
  · -- Case 2: Neighbor Cache entry timer
    rw [inv.cache_eq] at hc
    cases hfind : s.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = a)) with
    | none => rw [hfind] at hc; cases hc
    | some n =>
      rw [hfind] at hc
      have hlive : n.failed = false := by
        cases hfl : n.failed
        · rfl
        · simp [hfl] at hc
      simp only [Option.bind_some, hlive, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hc
      subst hc
      have hn_mem := List.mem_of_find?_eq_some hfind
      have hn_pred := List.find?_some hfind
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hn_pred
      obtain ⟨hnz, haeq⟩ := hn_pred
      have hdb := (inv.due_bound.2.2.1 n hn_mem hnz).1
      have n_cf := inv.cache_fields n hn_mem hnz
      have hdl := n_cf.deadline_eq hlive
      rcases hcase with ⟨hr, hlt⟩ | ⟨hr, hnotM, hnotU, hlt⟩
      · cases hnr : n.entry.reach <;> simp [readEntry, readReach, hnr] at hr
        simp only [cacheDeadline, hnr] at hdl
        have ht_le := hdue_bound _ (hdl ▸ hdb)
        have hdp : delayFirstProbeTime = 5000 := rfl
        rw [← haeq, ← n_cf.settled_since hlive (by simp [hnr]), hdp] at hlt
        omega
      · have hwn : n.want_ns = .Nothing := by
          have hbz : (n.address == 0#u128) = false := beq_false_of_ne hnz
          cases hwn' : n.want_ns with
          | Nothing => rfl
          | Multicast =>
            have hmem_f : (a, Action.multicastNs) ∈
                s.nd.cache.val.filterMap (fun n =>
                  if n.address == 0#u128 then none
                  else (readSolicit n.want_ns).map (ip6Of n.address, ·)) := by
              rw [List.mem_filterMap]
              exact ⟨n, hn_mem, by simp [hbz, hwn', readSolicit, haeq]⟩
            exact absurd (inv.owedNs_perm.mem_iff.mpr hmem_f) hnotM
          | Unicast =>
            have hmem_f : (a, Action.unicastNs) ∈
                s.nd.cache.val.filterMap (fun n =>
                  if n.address == 0#u128 then none
                  else (readSolicit n.want_ns).map (ip6Of n.address, ·)) := by
              rw [List.mem_filterMap]
              exact ⟨n, hn_mem, by simp [hbz, hwn', readSolicit, haeq]⟩
            exact absurd (inv.owedNs_perm.mem_iff.mpr hmem_f) hnotU
        cases hnr : n.entry.reach <;> simp [readEntry, readReach, hnr] at hr <;>
        · simp only [cacheDeadline, hnr, hwn] at hdl
          have ht_le := hdue_bound _ (hdl ▸ hdb)
          rw [← haeq, ← n_cf.since_eq hlive hwn, hret_eq] at hlt
          omega
  · -- Case 3: owedNs
    have hmem_f := inv.owedNs_perm.mem_iff.mp hmem
    rw [List.mem_filterMap] at hmem_f
    obtain ⟨n, hn_mem, hn_eq⟩ := hmem_f
    by_cases hnz : n.address = 0#u128
    · simp [hnz] at hn_eq
    · have hbz : (n.address == 0#u128) = false := beq_false_of_ne hnz
      simp only [hbz, Bool.false_eq_true, ↓reduceIte] at hn_eq
      have hwn : n.want_ns ≠ .Nothing := by
        intro h; rw [h] at hn_eq; cases hn_eq
      have haeq : ip6Of n.address = a := by
        cases h : n.want_ns <;> rw [h] at hn_eq <;> simp [readSolicit] at hn_eq
        · exact hn_eq.1
        · exact hn_eq.1
      have hdb := (inv.due_bound.2.2.1 n hn_mem hnz).2 hwn
      rw [nsDueAt_sends (inv.awaitsTest_iff.not.mpr sends)] at hdb
      have ht_le := hdue_bound _ hdb
      have hsn : n.since.val ≤ q.nd.since a :=
        haeq ▸ ((inv.cache_fields n hn_mem hnz).since_owed (LinkLayerNdCore.live_of_want inv hn_mem hnz hwn)).1
      have hwr_le : whenReady n.ns_spaced_from s.nd.retrans_ms.val ≤
          q.nd.since a + s.nd.retrans_ms.val := by
        cases hl : n.ns_spaced_from with
        | Never => simp [whenReady]
        | At l =>
          have hll := inv.cache_spaced_le_since n hn_mem hnz l hl
          simp only [whenReady]
          omega
      rw [hret_eq] at hlt
      have hmax1 : q.nd.since a ≤ max ((q.nd.nsTimes a).getLast?.getD 0) (q.nd.since a) :=
        le_max_right _ _
      have hmax2 : max ((q.nd.nsTimes a).getLast?.getD 0) (q.nd.since a) + s.nd.retrans_ms.val ≤
          max (max ((q.nd.nsTimes a).getLast?.getD 0) (q.nd.since a) + s.nd.retrans_ms.val)
            q.nd.retransChangedAt :=
        le_max_left _ _
      omega
  · -- Case 5: a default router, whose deadline bounds `due`
    rw [inv.routers_eq] at hrt
    cases hf : s.nd.routers.val.find? (fun r => r.address != 0#u128 && decide (ip6Of r.address = a)) with
    | none => rw [hf] at hrt; cases hrt
    | some r =>
      rw [hf] at hrt; simp only [Option.map_some, Option.some.injEq] at hrt
      have hr_mem := List.mem_of_find?_eq_some hf
      have hp := List.find?_some hf
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hp
      have hdb := inv.due_bound.2.2.2 r hr_mem hp.1
      have hdl := (inv.routers_fields r hr_mem hp.1).2
      rw [hdl] at hdb
      have := hdue_bound _ hdb
      omega

/-- With no reply owed by the link, none is late. -/
theorem no_answer_of_empty {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    {live : List _root_.Link.Calls.Solicited} (hperm : q.nd.owedNa.Perm live)
    (hlive : List.Forall₂ (NdNaRel c q s.address)
      (owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)) live)
    (empty : s.owed_len.val = 0) (t : Nat) : ¬ AnswerPassed q.nd t := by
  rintro ⟨sol, owed, -⟩
  obtain ⟨out, member, -⟩ := forall₂_mem_right hlive (hperm.mem_iff.mp owed)
  have there := list_mem_owedNds_iff.mp member
  simp [ringElems, empty] at there

theorem wake_not_overdue {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    {live : List _root_.Link.Calls.Solicited}
    (hperm : q.nd.owedNa.Perm live)
    (hnodrop : List.Forall₂ (NdNaRel c q s.address)
      (owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)) live)
    {w : U64} (hplain : w = LinkEffect.plainWake s)
    {t : Nat} (hnow_lt : s.now.val < t) (ht : w.val = U64.max ∨ t ≤ w.val) :
    ¬ q.nd.Overdue c t := by
  obtain ⟨empty, ahead⟩ := wake_before_timers inv hplain (by omega) ht
  exact fun overdue => (passed_of_overdue overdue).elim ahead (no_answer_of_empty hperm hnodrop empty t)

theorem quiescent_owed_empty {s : ArrayLink}
    {w : U64} (hw : linkLayer.wake s = ok w) (hw_max : w.val = U64.max) :
    s.owed_len.val = 0 ∧ s.owed_up_len.val = 0 := by
  have hw_eq := LinkEffect.wake_max_plain Mem hw hw_max
  unfold LinkEffect.plainWake at hw_eq
  have hmax := u64_max_nat
  by_cases hc : (s.owed_len > 0#usize) || (s.owed_up_len > 0#usize)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at hw_eq
    subst hw_eq; simp at hw_max; omega
  · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hc
    have h1 : ¬ (0 < s.owed_len.val) := fun h => hc.1 (by scalar_tac)
    have h2 : ¬ (0 < s.owed_up_len.val) := fun h => hc.2 (by scalar_tac)
    omega

theorem quiescent_finished_state {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    {w : U64} (hw : linkLayer.wake s = ok w) (hw_max : w.val = U64.max)
    (howed0 : s.owed_len.val = 0)
    (hnm : q.nd.missedDeadline = false)
    {live : List _root_.Link.Calls.Solicited}
    (hperm : q.nd.owedNa.Perm live)
    (hnodrop : List.Forall₂ (NdNaRel c q s.address)
      (owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)) live)
    (htable_fresh : ∀ ea ∈ q.arp.table, q.arp.clock < ea.2 + c.station.timeout) :
    _root_.Link.Calls.Done c q := by
  have hup0 : s.owed_up_len.val = 0 := (quiescent_owed_empty hw hw_max).2
  have hw_eq := LinkEffect.wake_max_plain Mem hw hw_max
  unfold LinkEffect.plainWake at hw_eq
  have hmax := u64_max_nat
  have hdue_max : s.due.val = U64.max := by
    have hc : ((s.owed_len > 0#usize) || (s.owed_up_len > 0#usize)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact ⟨by scalar_tac, by scalar_tac⟩
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at hw_eq
    rw [hw_eq] at hw_max
    split at hw_max <;> rename_i h
    · have : s.arp_due.val < s.due.val := by scalar_tac
      have := s.due.hBounds; simp [UScalarTy.numBits] at this; omega
    · exact hw_max
  have hring_nil : ringElems s.owed.val s.owed_start.val s.owed_len.val 8 = [] := by
    rw [howed0]; rfl
  have harp_owed_nil : q.arp.owed = [] := by
    have h := inv.owed_arp_rel
    rw [hring_nil] at h; simp [owedArps] at h; exact h
  have howedUp_nil : q.nd.owedUp = [] := by
    rw [inv.owed_up_eq, hup0]; rfl
  have hlive_nil : live = [] := by
    rw [hring_nil] at hnodrop; simp [owedNds] at hnodrop; exact hnodrop
  have howedNa_nil : q.nd.owedNa = [] := by
    rw [hlive_nil] at hperm; exact hperm.symm.nil_eq.symm
  have untested : ∀ i < s.nd.own_len.val, ∀ o, s.nd.own.val[i]? = some o → o.state ≠ .Tentative := by
    intro i hi_len o' ho'_get hs'
    have hdb := inv.due_bound.2.1 i hi_len o' ho'_get hs'
    have i_dad := inv.own_dad_inv i hi_len o' ho'_get hs'
    have hsent_le := i_dad.sent_le
    by_cases h0 : o'.dad.sent.val = 0
    · have hdl := (i_dad.unsent h0).2; unfold activeAt at hdl; omega
    · have hdl := (i_dad.sent_once (by omega)).2.2; unfold activeAt at hdl; omega
  have sends : ¬ awaitsTest s.nd := by
    rintro ⟨-, o, member, state⟩
    obtain ⟨i, inside, rfl⟩ := List.getElem_of_mem member
    have inside : i < s.nd.own_len.val := by simp at inside; omega
    exact untested i inside _ (by rw [← List.getElem?_take_of_lt inside]; exact List.getElem?_eq_getElem _) state
  have howedNs_nil : q.nd.owedNs = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro p hp
    have hf := inv.owedNs_perm.mem_iff.mp hp
    rw [List.mem_filterMap] at hf
    obtain ⟨n, hn_mem, hn_eq⟩ := hf
    by_cases hnz : n.address = 0#u128
    · simp [hnz] at hn_eq
    · have hbz : (n.address == 0#u128) = false := beq_false_of_ne hnz
      simp only [hbz, Bool.false_eq_true, ↓reduceIte] at hn_eq
      have hwn : n.want_ns ≠ .Nothing := by intro h; rw [h] at hn_eq; cases hn_eq
      have hdb := (inv.due_bound.2.2.1 n hn_mem hnz).2 hwn
      rw [nsDueAt_sends sends] at hdb
      unfold activeAt at hdb; omega
  refine ⟨⟨harp_owed_nil, htable_fresh⟩, howedUp_nil, hnm, fun _ =>
    ⟨howedNa_nil, howedNs_nil, ?_, ?_, ?_, ?_⟩⟩
  · -- No tentative own
    intro o ho d hst
    rw [inv.own_eq, List.mem_filterMap] at ho
    obtain ⟨o', ho'_take, ho'_eq⟩ := ho
    obtain ⟨i, hi_len, ho'_get⟩ : ∃ i < s.nd.own_len.val, s.nd.own.val[i]? = some o' := by
      obtain ⟨i, hi, hget⟩ := List.getElem_of_mem ho'_take
      have hown4 : s.nd.own.val.length = 4 := s.nd.own.property
      have hown_le := inv.own_len_le
      have hi1 : i < s.nd.own_len.val := by simp [List.length_take] at hi; omega
      have hi2 : i < s.nd.own.val.length := by omega
      refine ⟨i, hi1, ?_⟩
      rw [List.getElem?_eq_getElem hi2, ← hget, List.getElem_take]
    cases hs' : o'.state with
    | Tentative => exact absurd hs' (untested i hi_len o' ho'_get)
    | Assigned =>
      simp only [hs', Option.some.injEq] at ho'_eq
      subst ho'_eq; simp at hst
    | Duplicate => simp [hs'] at ho'_eq
  · -- Cache entries are reachable or stale
    intro a en hc
    rw [inv.cache_eq] at hc
    cases hf : s.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = a)) with
    | none => rw [hf] at hc; cases hc
    | some n =>
      rw [hf] at hc
      have hlive : n.failed = false := by
        cases hfl : n.failed
        · rfl
        · simp [hfl] at hc
      simp only [Option.bind_some, hlive, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hc
      subst hc
      have hn_mem := List.mem_of_find?_eq_some hf
      have hp := List.find?_some hf
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hp
      obtain ⟨hdb1, hdb2⟩ := inv.due_bound.2.2.1 n hn_mem hp.1
      have hdl := (inv.cache_fields n hn_mem hp.1).deadline_eq
      replace hdl := hdl hlive
      cases hr : n.entry.reach with
      | Reachable => exact Or.inl (by simp [readEntry, readReach, hr])
      | Stale => exact Or.inr (by simp [readEntry, readReach, hr])
      | Delay => simp only [cacheDeadline, hr, activeAt] at hdl; omega
      | Incomplete =>
        cases hwn : n.want_ns with
        | Nothing => simp only [cacheDeadline, hr, hwn, activeAt] at hdl; omega
        | Multicast | Unicast =>
          have h2 := hdb2 (by rw [hwn]; intro h; cases h); rw [nsDueAt_sends sends] at h2; unfold activeAt at h2; omega
      | Probe =>
        cases hwn : n.want_ns with
        | Nothing => simp only [cacheDeadline, hr, hwn, activeAt] at hdl; omega
        | Multicast | Unicast =>
          have h2 := hdb2 (by rw [hwn]; intro h; cases h); rw [nsDueAt_sends sends] at h2; unfold activeAt at h2; omega
  · -- No routers: a listed one would make `due` finite
    intro a
    rw [inv.routers_eq]
    cases hf : s.nd.routers.val.find? (fun r => r.address != 0#u128 && decide (ip6Of r.address = a)) with
    | none => rfl
    | some r =>
      exfalso
      have hr_mem := List.mem_of_find?_eq_some hf
      have hp := List.find?_some hf
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hp
      have hdb := inv.due_bound.2.2.2 r hr_mem hp.1
      have hdl := (inv.routers_fields r hr_mem hp.1).2
      unfold activeAt at hdl; omega
  · -- Ages
    have hage_elem : ∀ o ∈ q.nd.own, age q.arp.clock o = (some o, none) := by
      intro o ho
      rw [inv.own_eq, List.mem_filterMap] at ho
      obtain ⟨o', -, ho'⟩ := ho
      cases hs' : o'.state with
      | Tentative =>
        simp only [hs', Option.some.injEq] at ho'; subst ho'
        rfl
      | Assigned =>
        simp only [hs', Option.some.injEq] at ho'; subst ho'
        rfl
      | Duplicate =>
        simp [hs'] at ho'
    have hages : ∀ l : List OwnAddress, (∀ o ∈ l, age q.arp.clock o = (some o, none)) →
        Ages q.arp.clock l l [] := by
      intro l hl
      induction l with
      | nil => exact ⟨rfl, rfl⟩
      | cons x xs ih =>
        have hx := hl x List.mem_cons_self
        have ⟨h1, h2⟩ := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
        constructor
        · simp only [List.filterMap_cons, hx, ← h1]
        · simp only [List.filterMap_cons, hx, ← h2]
    exact hages q.nd.own hage_elem

/-! ## Section 3: Constructive `Recoverable` (`not_overdue_recoverable`) and `MeetsRfc` wrappers -/

theorem runs_append {S E : Type} {Init : S → Prop} {Step : S → E → S → Prop}
    {l₁ l₂ : List E} {q₁ q₂ : S}
    (h1 : Machines.Rfc.Runs Init Step l₁ q₁)
    (h2 : Machines.Rfc.Runs (fun x => x = q₁) Step l₂ q₂) :
    Machines.Rfc.Runs Init Step (l₁ ++ l₂) q₂ := by
  induction h2 with
  | nil h0 => subst h0; simpa using h1
  | snoc _ hstep ih =>
    rw [← List.append_assoc]
    exact Machines.Rfc.Runs.snoc ih hstep

theorem runs_single_step {c : _root_.Link.Calls.Config}
    {q q' : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev}
    (h : _root_.Link.Calls.Step c q e q') :
    Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) [e] q' := by
  have h1 : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) ([] ++ [e]) q' :=
    Machines.Rfc.Runs.snoc (Machines.Rfc.Runs.nil rfl) h
  simpa using h1

theorem from_append {E B U W D : Type} {r : Machines.Rfc E B U W D} {t : Nat} {es₁ es₂ : List E}
    (h1 : r.From t es₁) (h2 : r.From t es₂) : r.From t (es₁ ++ es₂) := by
  intro e he t' ht
  rcases List.mem_append.mp he with h | h
  · exact h1 e h t' ht
  · exact h2 e h t' ht

theorem from_mono {E B U W D : Type} {r : Machines.Rfc E B U W D} {t₁ t₂ : Nat} {es : List E}
    (hle : t₁ ≤ t₂) (h : r.From t₂ es) : r.From t₁ es :=
  fun e he t' ht => Nat.le_trans hle (h e he t' ht)

theorem own_append {E B U W D : Type} {r : Machines.Rfc E B U W D} {es₁ es₂ : List E}
    (h1 : ∀ e ∈ es₁, r.Own e) (h2 : ∀ e ∈ es₂, r.Own e) : ∀ e ∈ es₁ ++ es₂, r.Own e := by
  intro e he
  rcases List.mem_append.mp he with h | h
  · exact h1 e h
  · exact h2 e h

theorem list_sum_map_le {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h x List.mem_cons_self
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

theorem list_sum_map_sub {α : Type} (l : List α) (f g : α → Nat) (a : α) (k : Nat)
    (hnodup : l.Nodup) (ha : a ∈ l)
    (heq : ∀ x ∈ l, x ≠ a → g x ≤ f x) (hsub : g a + k ≤ f a) :
    (l.map g).sum + k ≤ (l.map f).sum := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.nodup_cons] at hnodup
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | hxs
    · have hrest := list_sum_map_le xs g f (fun y hy =>
        heq y (List.mem_cons_of_mem _ hy) (fun h => hnodup.1 (h ▸ hy)))
      omega
    · have hxne : x ≠ a := fun h => hnodup.1 (h ▸ hxs)
      have hxle := heq x List.mem_cons_self hxne
      have hrest := ih hnodup.2 hxs (fun y hy hne => heq y (List.mem_cons_of_mem _ hy) hne)
      omega

theorem list_sum_map_add {α : Type} (l : List α) (f g : α → Nat) (a : α) (k : Nat)
    (hnodup : l.Nodup) (ha : a ∈ l)
    (heq : ∀ x ∈ l, x ≠ a → g x ≤ f x) (hadd : g a ≤ f a + k) :
    (l.map g).sum ≤ (l.map f).sum + k := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.nodup_cons] at hnodup
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | hxs
    · have hrest := list_sum_map_le xs g f (fun y hy =>
        heq y (List.mem_cons_of_mem _ hy) (fun h => hnodup.1 (h ▸ hy)))
      omega
    · have hxne : x ≠ a := fun h => hnodup.1 (h ▸ hxs)
      have hxle := heq x List.mem_cons_self hxne
      have hrest := ih hnodup.2 hxs (fun y hy hne => heq y (List.mem_cons_of_mem _ hy) hne)
      omega

def listMin : (l : List Nat) → l ≠ [] → Nat
  | [x], _ => x
  | x :: y :: rest, _ => min x (listMin (y :: rest) (by simp))

theorem listMin_mem : ∀ (l : List Nat) (h : l ≠ []), listMin l h ∈ l
  | [x], _ => List.mem_cons_self
  | x :: y :: rest, _ => by
    simp only [listMin]
    by_cases hle : x ≤ listMin (y :: rest) (by simp)
    · rw [Nat.min_eq_left hle]; exact List.mem_cons_self
    · rw [Nat.min_eq_right (by omega)]
      exact List.mem_cons_of_mem _ (listMin_mem (y :: rest) (by simp))

theorem listMin_le : ∀ (l : List Nat) (h : l ≠ []) (z : Nat), z ∈ l → listMin l h ≤ z
  | [x], _, z, hz => by simp only [List.mem_singleton] at hz; subst hz; exact le_refl _
  | x :: y :: rest, _, z, hz => by
    simp only [listMin]
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact Nat.min_le_left _ _
    · exact Nat.le_trans (Nat.min_le_right _ _) (listMin_le (y :: rest) (by simp) z hz')

theorem ages_of_valid_none (now : Nat) (own : List OwnAddress)
    (h : ∀ o ∈ own, o.validUntil = none ∧ o.preferredUntil = none ∧
      (∀ b, o.status = .assigned b → b = false)) :
    Ages now own own [] := by
  have hage : ∀ o ∈ own, age now o = (some o, none) := by
    intro o ho
    obtain ⟨hv, hp, hb⟩ := h o ho
    cases hst : o.status with
    | tentative d => simp [age, addressState, alive, hv, hp, hst]
    | assigned b =>
      have hbf := hb b hst
      subst hbf
      simp [age, addressState, alive, hv, hp, hst]
  induction own with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    have hx := hage x List.mem_cons_self
    have ⟨h1, h2⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      (fun y hy => hage y (List.mem_cons_of_mem _ hy))
    constructor
    · simp only [List.filterMap_cons, hx, ← h1]
    · simp only [List.filterMap_cons, hx, ← h2]

def listDedup {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => if x ∈ xs then listDedup xs else x :: listDedup xs

theorem mem_listDedup {α : Type} [DecidableEq α] {l : List α} {a : α} :
    a ∈ listDedup l ↔ a ∈ l := by
  induction l with
  | nil => simp [listDedup]
  | cons x xs ih =>
    simp only [listDedup]
    by_cases hx : x ∈ xs
    · simp only [hx, ↓reduceIte, ih, List.mem_cons]
      exact ⟨fun h => Or.inr h, fun h => h.elim (fun he => he ▸ hx) id⟩
    · simp only [hx, ↓reduceIte, List.mem_cons, ih]

theorem nodup_listDedup {α : Type} [DecidableEq α] (l : List α) : (listDedup l).Nodup := by
  induction l with
  | nil => simp [listDedup]
  | cons x xs ih =>
    simp only [listDedup]
    by_cases hx : x ∈ xs
    · simp only [hx, ↓reduceIte]; exact ih
    · simp only [hx, ↓reduceIte, List.nodup_cons]
      exact ⟨by rwa [mem_listDedup], ih⟩

theorem drain_arp_owed {c : _root_.Link.Calls.Config} (hbare : c.bareIp = false) :
    ∀ (n : Nat) (q : _root_.Link.Calls.State),
      q.arp.owed.length = n →
      (∀ o ∈ q.arp.owed, ∃ r w, _root_.Link.Arp.EthReplyEncodes o.st o.chk o.before o.after o.request o.reply r w) →
      ∃ ext, (∀ e ∈ ext, (_root_.Link.Calls.rfc c).Own e) ∧
        (∀ e ∈ ext, (_root_.Link.Calls.rfc c).time e = none) ∧
        Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) ext
          { q with arp := { q.arp with owed := [] } } := by
  intro n
  induction n with
  | zero =>
    intro q hlen _
    have hnil : q.arp.owed = [] := List.eq_nil_of_length_eq_zero hlen
    refine ⟨[], (fun _ h => by cases h), (fun _ h => by cases h), ?_⟩
    have hq : { q with arp := { q.arp with owed := [] } } = q := by
      cases q with
      | mk arp addrs4 dups nd =>
        cases arp; simp only at hnil; subst hnil; rfl
    rw [hq]
    exact Machines.Rfc.Runs.nil rfl
  | succ n ih =>
    intro q hlen hall
    cases ho : q.arp.owed with
    | nil => simp [ho] at hlen
    | cons o rest =>
      obtain ⟨r, w, henc⟩ := hall o (by rw [ho]; exact List.mem_cons_self)
      let q1 : _root_.Link.Calls.State := { q with arp := { q.arp with owed := rest } }
      have hstep : _root_.Link.Calls.Step c q (.station (.reply r w)) q1 := by
        refine LinkStep.station_iff.mpr ⟨{ q.arp with owed := rest }, q.nd.missedDeadline, { station := ?_, missed := rfl, next := rfl, ip_not_nd := (fun _ _ _ h => by cases h), medium := Or.inr hbare }⟩
        exact LinkStationStep.reply_iff.mpr ⟨o, rest, { owed_eq := ho, encodes := henc, next := rfl }⟩
      have hlen1 : q1.arp.owed.length = n := by simp [q1, ho] at hlen ⊢; omega
      have hall1 : ∀ o' ∈ q1.arp.owed, ∃ r w, _root_.Link.Arp.EthReplyEncodes o'.st o'.chk o'.before o'.after o'.request o'.reply r w :=
        fun o' ho' => hall o' (by rw [ho]; exact List.mem_cons_of_mem _ ho')
      obtain ⟨ext, hown, htime, hrun⟩ := ih q1 hlen1 hall1
      refine ⟨.station (.reply r w) :: ext, ?_, ?_, ?_⟩
      · intro e he
        rcases List.mem_cons.mp he with rfl | he'
        · exact ⟨rfl, rfl⟩
        · exact hown e he'
      · intro e he
        rcases List.mem_cons.mp he with rfl | he'
        · rfl
        · exact htime e he'
      · have hcons : (.station (.reply r w) :: ext) = [.station (.reply r w)] ++ ext := rfl
        rw [hcons]
        have hqeq : { q1 with arp := { q1.arp with owed := [] } } = { q with arp := { q.arp with owed := [] } } := rfl
        rw [← hqeq]
        exact runs_append (runs_single_step hstep) hrun

theorem arp_owed_encodable_of_stateInv {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) :
    ∀ o ∈ q.arp.owed, ∃ r w, _root_.Link.Arp.EthReplyEncodes o.st o.chk o.before o.after o.request o.reply r w := by
  intro o ho
  obtain ⟨arp, -, hrel⟩ := forall₂_mem_right inv.owed_arp_rel ho
  let arr : Std.Array U8 60#usize := Array.repeat 60#usize 0#u8
  let buf : Slice U8 := arr.to_slice
  obtain ⟨out', r, arp_reply_step_post⟩ :=
    LinkLayerArp.arp_reply_step inv arp o hrel buf (by simp [buf, arr, Array.val_to_slice])
  have henc := arp_reply_step_post.encodes
  exact ⟨r, out'.val.map _root_.Link.ofWire, henc⟩

end LinkLayerProgress
