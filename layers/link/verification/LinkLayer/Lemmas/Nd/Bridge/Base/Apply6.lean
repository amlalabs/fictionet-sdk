import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Nd.Bridge.Base.CleanAt
import LinkLayer.Lemmas.Nd.Core.Apply6
import LinkLayer.Lemmas.Nd.Core.Apply6Repair
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.NextDue
import LinkLayer.Lemmas.Nd.Core.Query
import LinkLayer.Lemmas.Nd.Core.Router
import LinkLayer.Lemmas.Nd.Recv.SilentAt
import LinkLayer.Lemmas.Nd.Wire.Octets
import LinkLayer.Record.Clause.Calls

/-! # ND Bridge: Instantiating `LinkLayerNdRecv.NdRecvDeps` and `LinkLayerTop.TopDeps`

This file: `owe_nd_na_writable_bridge`, `apply6_ndRecv`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerReceive LinkLayerArp LinkLayerNdWire LinkLayerNdCore
open LinkLayerNdRecv LinkLayerProgress

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerNdBridge

attribute [local instance] LinkLayerNdBridge.instDecidableEqSolicit_linkLayer
attribute [local instance] LinkLayerNdBridge.instDecidableEqRouters_linkLayer
attribute [local instance] LinkLayerNdBridge.instDecidableEqQueued_linkLayer
attribute [local instance] LinkLayerNdBridge.instDecidableEqReach_linkLayer

/-! ## Section 2: `owe_nd_na_writable` and `apply6_ndRecv` -/

private theorem isUnspecified_eq_true_iff (a : _root_.Link.Nd.Ip6) :
    _root_.Link.Nd.isUnspecified a = true ↔ a = _root_.Link.Nd.unspecified := by
  refine ⟨fun h => ?_, fun h => by subst h; decide⟩
  simp only [_root_.Link.Nd.isUnspecified] at h
  have hall := List.all_eq_true.mp h
  apply Vector.ext
  intro i hi
  have hmem : a[i] ∈ a.toList := by simp [Vector.mem_toList_iff]
  have h0 : a[i] = 0 := beq_iff_eq.mp (hall (a[i]) hmem)
  simp [_root_.Link.Nd.unspecified, h0]

/-- Any `NdNaRel`-related queued Neighbor Advertisement passes `ndwire.writable`. -/
theorem owe_nd_na_writable_bridge {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (out : ndwire.NdOut) (sol : _root_.Link.Calls.Solicited)
    (hrel : NdNaRel c q s.address out sol) :
    ndwire.writable out s.address = ok true := by
  obtain ⟨target, htgt_eq, hhdr, hsrc⟩ := hrel.header_source
  have hdst_eq := hrel.destination_eq
  have hopt := hrel.option_eq
  have hass : q.nd.assigned sol.target = true := hrel.target_assigned
  have hnm_t := hrel.target_nonmcast
  have hnlb_src := hrel.src_nonloopback
  have hnm_src := hrel.src_nonmcast
  have htype := hrel.icmp_type
  have hcb := hrel.icmp_valid
  have htgt_icmp := hrel.icmp_target
  dsimp only [ndNaReplyOf, ndNaAnycastOf] at hhdr hdst_eq hopt
  have hwf := LinkLayerNdWire.sender_wellFormed inv
  have hmac : s.address.val.map _root_.Link.ofWire = (q.nd.sender c).mac.toList := by
    change s.address.val.map _root_.Link.ofWire = c.station.recog.station.toList
    rw [inv.station_mac]
    apply List.ext_getElem
    · simp [LinkLayerState.macOf, s.address.property]
    · intro i hi1 hi2
      have hi6 : i < 6 := by simpa [s.address.property] using hi1
      simp [LinkLayerState.macOf, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [s.address.property]; exact hi6)]
  have hnot_dad : ¬ (q.nd.sender c).dadInProgress (ip6Of target) := by
    rw [htgt_eq]
    intro hdad
    exact (hwf.2.2.2.2 sol.target hdad) (by simpa [_root_.Link.Calls.NdState.sender] using hass)
  have hmtu_ge : 1280 ≤ (q.nd.sender c).linkMtu := by
    have := inv.mtu_bounds.1
    simpa [_root_.Link.Calls.NdState.sender, inv.vars_eq] using this
  have hopt_len : LinkLayerNdWire.optLen out ≤ 8 := by
    cases ho : out.option <;> simp [LinkLayerNdWire.optLen, ho]
  have hallNodes_nu : _root_.Link.Nd.isUnspecified _root_.Link.Nd.allNodes = false := by decide
  have hallNodes_nlb : _root_.Link.Nd.isLoopback _root_.Link.Nd.allNodes = false := by decide
  have hunsp_u : _root_.Link.Nd.isUnspecified _root_.Link.Nd.unspecified = true := by decide
  have hdst_nu : _root_.Link.Nd.isUnspecified (ip6Of out.destination) = false := by
    rw [hdst_eq]; unfold _root_.Link.Nd.Host.naReply
    by_cases hu : sol.ip.src = _root_.Link.Nd.unspecified
    · simp [hu, hallNodes_nu]
    · simp only [hu, ↓reduceIte]
      cases h : _root_.Link.Nd.isUnspecified sol.ip.src with
      | false => rfl
      | true => exact absurd ((isUnspecified_eq_true_iff _).mp h) hu
  have hdst_nlb : _root_.Link.Nd.isLoopback (ip6Of out.destination) = false := by
    rw [hdst_eq]; unfold _root_.Link.Nd.Host.naReply
    by_cases hu : sol.ip.src = _root_.Link.Nd.unspecified
    · simp [hu, hallNodes_nlb]
    · simp [hu, hnlb_src]
  have hsrc_nlb : _root_.Link.Nd.isLoopback (ip6Of out.source) = false := by
    rw [hsrc, htgt_eq]
    exact (hwf.2.2.2.1 sol.target (Or.inl (by simp [_root_.Link.Calls.NdState.sender, hass]))).2.1
  have hdst_mc_sol :
      _root_.Link.Nd.isMulticast (ip6Of out.destination) = true →
      (_root_.Link.Nd.Host.naReply false (macOf s.address) sol.ip.src sol.ip.dst sol.target
        (q.nd.own.any fun o => o.address == sol.target && o.anycast) false true).solicited = false := by
    rw [hdst_eq]; unfold _root_.Link.Nd.Host.naReply
    by_cases hu : sol.ip.src = _root_.Link.Nd.unspecified
    · simp [hu]
    · simp only [hu, ↓reduceIte]; intro hm; rw [hnm_src] at hm; cases hm
  have hdst_if :
      ip6Of out.destination =
        if _root_.Link.Nd.isUnspecified sol.ip.src then _root_.Link.Nd.allNodes else sol.ip.src := by
    rw [hdst_eq]; unfold _root_.Link.Nd.Host.naReply
    by_cases hu : sol.ip.src = _root_.Link.Nd.unspecified
    · simp [hu, hunsp_u]
    · have huf : _root_.Link.Nd.isUnspecified sol.ip.src = false := by
        cases h : _root_.Link.Nd.isUnspecified sol.ip.src with
        | false => rfl
        | true => exact absurd ((isUnspecified_eq_true_iff _).mp h) hu
      simp [hu, huf]
  have hsol_flag :
      (_root_.Link.Nd.Host.naReply false (macOf s.address) sol.ip.src sol.ip.dst sol.target
        (q.nd.own.any fun o => o.address == sol.target && o.anycast) false true).solicited =
      !_root_.Link.Nd.isUnspecified sol.ip.src := by
    unfold _root_.Link.Nd.Host.naReply
    by_cases hu : sol.ip.src = _root_.Link.Nd.unspecified
    · simp [hu, hunsp_u]
    · have huf : _root_.Link.Nd.isUnspecified sol.ip.src = false := by
        cases h : _root_.Link.Nd.isUnspecified sol.ip.src with
        | false => rfl
        | true => exact absurd ((isUnspecified_eq_true_iff _).mp h) hu
      simp [hu, huf]
  have htlla_mc :
      _root_.Link.Nd.isMulticast sol.ip.dst = true →
      _root_.Link.Nd.hasOption (LinkLayerNdWire.optRawList out s.address) _root_.Link.Nd.optTargetLinkAddr = true := by
    intro hmc
    have ht_some : (_root_.Link.Nd.Host.naReply false (macOf s.address) sol.ip.src sol.ip.dst sol.target
        (q.nd.own.any fun o => o.address == sol.target && o.anycast) false true).tlla.isSome = true := by
      simp [_root_.Link.Nd.Host.naReply, hmc]
    rw [ht_some] at hopt
    simp only [↓reduceIte] at hopt
    simp [LinkLayerNdWire.optRawList, hopt, _root_.Link.Nd.hasOption, _root_.Link.Nd.optTargetLinkAddr]
  refine LinkLayerNdWire.ndwire_writable_spec out s.address (q.nd.sender c) (.answers sol.ip sol.icmp)
    hwf hmac (fun _ => by rw [hhdr]; rfl) ?_
  dsimp only
  rw [hhdr]
  simp only [LinkNdEmitRfc.kindOf, LinkNdEmitRfc.bodyOf, _root_.Link.Nd.Kind.fixedLen]
  refine ⟨hdst_nu, hdst_nlb, hsrc_nlb, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [_root_.Link.Calls.NdState.sender, hsrc, htgt_eq] using hass
  · simp [_root_.Link.Calls.NdState.sender, _root_.Link.Nd.Host.naReply]
  · rw [← htgt_eq] at hnm_t; exact hnm_t
  · exact hdst_mc_sol
  · exact htype
  · exact hcb
  · exact hdst_if
  · exact hsol_flag
  · rw [htgt_icmp]; exact htgt_eq
  · left; simpa [_root_.Link.Calls.NdState.sender, htgt_icmp] using hass
  · rw [htgt_icmp, ← htgt_eq]; exact hnot_dad
  · exact htlla_mc
  · intro hp; simp [_root_.Link.Calls.NdState.sender] at hp

/-- Helper: `apply6` preserves `TimersQuiescent` when `actions = nd.NO_ACTIONS` and every
new reachability state is `.Stale` or matches the previous reachability state. -/
private theorem apply6_preserves_quiescent {c : _root_.Link.Calls.Config}
    {s s' : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (addr : U128) (after : Option nd.Entry)
    (hs'_eq : s' = { s with
      nd := { s.nd with
        cache := s'.nd.cache, routers := s'.nd.routers, dests := s'.nd.dests,
        generation := s'.nd.generation, ns_unheld := s'.nd.ns_unheld }
      owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len,
      owed_up := s'.owed_up, owed_up_len := s'.owed_up_len, due := s'.due })
    (hpost : Apply6Post s addr after nd.NO_ACTIONS s')
    (hq : TimersQuiescent s)
    (hafter : ∀ en, after = some en → en.reach = .Stale ∨
      ∃ en0, (s.nd.cache.val.find? (fun nb => nb.address != 0#u128 && decide (ip6Of nb.address = ip6Of addr))).bind
        (fun nb => if nb.failed then none else some nb.entry) = some en0 ∧
        en0.reach = en.reach) :
    TimersQuiescent s' := by
  have hnow : s'.now = s.now := by rw [hs'_eq]
  have hret : s'.nd.retrans_ms = s.nd.retrans_ms := by rw [hs'_eq]
  have hreach : s'.nd.reachable_ms = s.nd.reachable_ms := by rw [hs'_eq]
  have hown : s'.nd.own = s.nd.own := by rw [hs'_eq]
  have hown_len : s'.nd.own_len = s.nd.own_len := by rw [hs'_eq]
  have hno_mut := hpost.routers_kept (by simp [nd.NO_ACTIONS]) (by simp [nd.NO_ACTIONS])
  have hup_eq : s'.owed_up_len = s.owed_up_len := hno_mut.2.2.2.2
  have hret_pos : 0 < s.nd.retrans_ms.val := by have := inv.retrans_bounds.1; omega
  have hreach_pos : 0 < s.nd.reachable_ms.val := by have := inv.reachable_bounds.1; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [hown_len, hown, hnow, hret]; exact hq.1
  · intro n hn hnz hlive hwn
    by_cases hna : n.address = addr
    · obtain ⟨en, ha_eq, hen_eq, hcases, -⟩ := hpost.target_cache_entry n hn hna
      rcases hcases with ⟨nb, hnb_mem, hnb_addr, hnb_rc, hsn, hsent_eq, hwn_eq⟩ | hsn
      · rcases hafter en ha_eq with hst | ⟨en0, hbind, _⟩
        · rw [hen_eq, hst]
          exact ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by rcases h with ⟨h, _⟩ | h <;> cases h)⟩
        · have hnb_nz : nb.address ≠ 0#u128 := hnb_addr.trans hna.symm ▸ hnz
          have hnb_live : nb.failed = false := by
            cases hf : s.nd.cache.val.find? (fun x => x.address != 0#u128 && decide (ip6Of x.address = ip6Of addr)) with
            | none => rw [hf] at hbind; cases hbind
            | some nb' =>
              rw [hf] at hbind
              have hmem' := List.mem_of_find?_eq_some hf
              have hp' := List.find?_some hf
              simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hp'
              obtain ⟨j, hj, hget'⟩ := List.getElem_of_mem hmem'
              obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hnb_mem
              have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
              have hi8 : i < 8 := by rw [cache_len_8] at hi; exact hi
              have haddr_eq : nb'.address = nb.address := (ip6Of_inj hp'.2).trans hnb_addr.symm
              have hji : j = i := by
                by_contra hne
                exact inv.cache_nodup j i hj8 hi8 hne nb' nb
                  (by rw [List.getElem?_eq_getElem hj, hget'])
                  (by rw [List.getElem?_eq_getElem hi, hget]) hp'.1 hnb_nz haddr_eq
              subst hji
              have hnb_eq : nb' = nb := by rw [← hget', hget]
              subst hnb_eq
              cases hfl : nb'.failed with
              | false => rfl
              | true => simp [hfl] at hbind
          have hnb_wn : nb.want_ns = .Nothing := hwn_eq.symm.trans hwn
          have hq2 := hq.2.1 nb hnb_mem hnb_nz hnb_live hnb_wn
          rw [hnow, hreach, hret, hsn, hsent_eq, hup_eq, hen_eq, ← hnb_rc]
          exact hq2
      · rw [hnow, hreach, hret, hsn]
        exact ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega⟩
    · have hn_s := hpost.other_cache_mem n hn hnz hna
      rw [hnow, hreach, hret, hup_eq]
      exact hq.2.1 n hn_s hnz hlive hwn
  · rw [hno_mut.1, hnow]; exact hq.2.2

/-- Bridge theorem instantiating `NdRecvDeps.apply6_spec`. Handles both non-zero unicast
addresses (via `LinkLayerNdCore.apply6_spec`) and `after = none` with zero/multicast address
(direct cache-miss execution). -/
theorem apply6_ndRecv {c : _root_.Link.Calls.Config}
    {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q)
    (hmiss : q.nd.Overdue c s.now.val → q.nd.missedDeadline = true)
    (addr : U128) (after : Option nd.Entry) (actions : nd.Actions) (confirmed : discovery.Confirmed) :
    (after.isSome → addr ≠ 0#u128 ∧ addr.val / 2 ^ 120 ≠ 0xff) →
    (∀ en, after = some en →
      (en.reach = .Incomplete ∨ en.reach = .Delay ∨ en.reach = .Probe) → addr ≠ 1#u128) →
    actions.queued ≠ .Unreachable →
    actions.solicit = .Nothing →
    (∀ en, after = some en →
      (en.reach = .Incomplete ∨ en.reach = .Delay ∨ en.reach = .Probe) →
      ∃ nb ∈ s.nd.cache.val, nb.address = addr ∧ nb.failed = false ∧ nb.entry.reach = en.reach) →
    (∀ en, after = some en → (∀ nb ∈ s.nd.cache.val, nb.address ≠ addr) → actions = nd.NO_ACTIONS) →
    let confBool : Bool := (match confirmed with | .Yes => true | .No => false) &&
      after.any (fun e => match e.reach with | .Reachable => true | _ => false)
    let q_app : _root_.Link.Calls.State :=
      { q with nd :=
          ((q.nd.setObservedEntry s.now.val (ip6Of addr) (after.map readEntry) confBool).act
            (ip6Of addr) (LinkLayerNdRecv.readActions actions)) }
    ∃ s' es q',
      discovery.Link.apply6 Mem s s.now addr after actions confirmed = ok s' ∧
      s' = { s with
        nd := { s.nd with
          cache := s'.nd.cache, routers := s'.nd.routers, dests := s'.nd.dests,
          generation := s'.nd.generation, ns_unheld := s'.nd.ns_unheld }
        owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len,
        owed_up := s'.owed_up, owed_up_len := s'.owed_up_len, due := s'.due } ∧
      (actions = nd.NO_ACTIONS →
        s'.nd.routers = s.nd.routers ∧ s'.nd.dests = s.nd.dests ∧
        s'.nd.generation = s.nd.generation ∧
        s'.owed_up = s.owed_up ∧ s'.owed_up_len = s.owed_up_len ∧
        s'.owed_len.val ≤ s.owed_len.val ∧
        (TimersQuiescent s →
          (∀ en, after = some en → en.reach = .Stale ∨
            ∃ en0, (s.nd.cache.val.find? (fun nb => nb.address != 0#u128 && decide (ip6Of nb.address = ip6Of addr))).bind
              (fun nb => if nb.failed then none else some nb.entry) = some en0 ∧
              en0.reach = en.reach) →
          TimersQuiescent s')) ∧
      Machines.Rfc.Runs (fun x => x = q_app) (_root_.Link.Calls.Step c) es q' ∧
      (∀ e ∈ es, (∃ a, e = .collect s.now.val a) ∨ (∃ act, e = .nsUnsendable s.now.val (ip6Of addr) act)) ∧
      StateInv c s' q' := by
  intro hafter_nz hafter_lb hnu hsol_none hact_ex hfresh_no confBool q_app
  have hm : _root_.Link.Calls.missedAt c q.nd s.now.val q.nd.missedDeadline :=
    ⟨fun h => Or.inl h, fun h => h.elim id hmiss⟩
  have hread_act_eq : LinkLayerNdCore.readActions actions = LinkLayerNdRecv.readActions actions := by
    unfold LinkLayerNdCore.readActions LinkLayerNdRecv.readActions; rfl
  have hconf_eq :
      (LinkLayerNdCore.readConfirmed confirmed && (after.map readEntry).any (·.reach == .reachable)) =
      confBool := by
    dsimp only [confBool, LinkLayerNdCore.readConfirmed]
    cases after with
    | none => simp
    | some en => rcases en with ⟨erc, elk, ertr⟩; cases confirmed <;> cases erc <;> rfl
  have hq_base_eq :
      (let n1 := (q.nd.setEntry s.now.val (ip6Of addr) (after.map readEntry)
          (LinkLayerNdCore.readConfirmed confirmed && (after.map readEntry).any (·.reach == .reachable))).act
          (ip6Of addr) (LinkLayerNdCore.readActions actions)
          (if actions.queued = .Unreachable then some 32 else none)
       let hop := ip6Of addr
       ({ q with nd := { n1 with
            failedUntil := if true then (fun a => if a = hop then none else n1.failedUntil a) else n1.failedUntil
            since := fun x => if x = ip6Of addr ∧ actions.solicit ≠ .Nothing then s.now.val else n1.since x
            missedDeadline := q.nd.missedDeadline } } :
        _root_.Link.Calls.State)) = q_app := by
    dsimp only [q_app]
    rw [hconf_eq, hread_act_eq]
    simp only [hsol_none, hnu, ne_eq, not_true_eq_false, and_false, ↓reduceIte]
    cases q with
    | mk arp a4 dups nd0 failed4 =>
      dsimp only [_root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.act]
      rfl
  by_cases hgood : addr ≠ 0#u128 ∧ addr.val / 2 ^ 120 ≠ 0xff
  · obtain ⟨haddr_nz, haddr_nm⟩ := hgood
    obtain ⟨v, victim_post⟩ := victim_spec s.nd
    have hv := victim_post.run
    have hv_le := victim_post.idx_le
    have hv_lt := victim_post.found
    have hv_full := victim_post.full
    by_cases hroom : (∀ en, after = some en → (∀ nb ∈ s.nd.cache.val, nb.address ≠ addr) →
        ∃ nb ∈ s.nd.cache.val, nb.address = 0#u128 ∨
          ((nb.entry.reach = .Stale ∨ nb.entry.reach = .Reachable) ∧ nb.want_ns = .Nothing))
    · have hinc_sol : ∀ en, after = some en → (en.reach = .Incomplete ∨ en.reach = .Probe) →
          (∀ nb ∈ s.nd.cache.val, nb.address = addr → nb.failed = true ∨ nb.entry.reach ≠ en.reach) →
          actions.solicit ≠ .Nothing := by
        intro en ha hrc hall
        obtain ⟨nb, hnb, hna, hlive, hnr⟩ := hact_ex en ha (hrc.elim Or.inl (fun h => Or.inr (Or.inr h)))
        rcases hall nb hnb hna with hfl | hne
        · rw [hlive] at hfl; cases hfl
        · exact absurd hnr hne
      have hact_b : ∀ en, after = some en →
          (en.reach = .Incomplete ∨ en.reach = .Delay ∨ en.reach = .Probe) →
          (∀ nb ∈ s.nd.cache.val, nb.address = addr →
            nb.failed = true ∨ nb.entry.reach = .Reachable ∨ nb.entry.reach = .Stale) →
          activeCount s.nd.cache.val + 1 < 8 := by
        intro en ha hrc hall
        obtain ⟨nb, hnb, hna, hlive, hnr⟩ := hact_ex en ha hrc
        rcases hall nb hnb hna with hfl | hr | hr
        · rw [hlive] at hfl; cases hfl
        · rw [hr] at hnr; rcases hrc with h | h | h <;> rw [h] at hnr <;> cases hnr
        · rw [hr] at hnr; rcases hrc with h | h | h <;> rw [h] at hnr <;> cases hnr
      obtain ⟨s', es, q', happ, hs'_eq, hpost, hruns, hsil, hinv'⟩ :=
        LinkLayerNdCore.apply6_spec inv addr after actions confirmed q.nd.missedDeadline hm
          haddr_nz haddr_nm hafter_lb
          ⟨(fun h => by rw [hsol_none] at h; cases h), (fun h => by rw [hsol_none] at h; cases h)⟩
          hinc_sol hnu hact_b (fun h => absurd hsol_none h) hroom true (by simp)
      have hruns' : Machines.Rfc.Runs (fun x => x = q_app) (_root_.Link.Calls.Step c) es q' := by
        rw [← hq_base_eq]; exact hruns
      refine ⟨s', es, q', happ, hs'_eq, ?_, hruns',
        fun e he => (hsil e he).2.elim Or.inl (fun ⟨h, _⟩ => Or.inr h), hinv'⟩
      intro hno
      subst hno
      have hnm := hpost.routers_kept (by simp [nd.NO_ACTIONS]) (by simp [nd.NO_ACTIONS])
      exact ⟨hnm.1, hnm.2.1, hnm.2.2.1, hnm.2.2.2.1, hnm.2.2.2.2, hpost.owed_len_le,
        fun hq_s ha_r => apply6_preserves_quiescent inv addr after hs'_eq hpost hq_s ha_r⟩
    · -- Fresh insert into a cache with no victim (`victim = 8`): physical `apply6` is a no-op; model takes one `.collect`!
      push Not at hroom
      obtain ⟨en, hafter_eq, habs, hno_vic⟩ := hroom
      subst hafter_eq
      have hacts_no : actions = nd.NO_ACTIONS := hfresh_no en rfl habs
      subst hacts_no
      have hv8 : v = 8#usize := by
        apply UScalar.eq_of_val_eq
        by_contra hne
        have h8v : (8#usize).val = 8 := rfl
        have hlt : v.val < 8 := by omega
        obtain ⟨nb, hnb_get, hnb_ok⟩ := hv_lt hlt
        have hnb_mem := List.mem_of_getElem? hnb_get
        rcases hnb_ok with h0 | hsr
        · exact (hno_vic nb hnb_mem).1 h0
        · exact (hno_vic nb hnb_mem).2 hsr.1 hsr.2
      have hen_inact : en.reach = .Stale ∨ en.reach = .Reachable := by
        cases hrc : en.reach with
        | Stale => exact Or.inl rfl
        | Reachable => exact Or.inr rfl
        | Incomplete => obtain ⟨nb, hnb, hna, _, _⟩ := hact_ex en rfl (Or.inl hrc); exact absurd hna (habs nb hnb)
        | Delay => obtain ⟨nb, hnb, hna, _, _⟩ := hact_ex en rfl (Or.inr (Or.inl hrc)); exact absurd hna (habs nb hnb)
        | Probe => obtain ⟨nb, hnb, hna, _, _⟩ := hact_ex en rfl (Or.inr (Or.inr hrc)); exact absurd hna (habs nb hnb)
      obtain ⟨pl, place_post⟩ := place_spec s.nd addr
      have hpl := place_post.run
      have hpl_le := place_post.idx_le
      have hpl_lt := place_post.found
      have hpl8 : pl = 8#usize := by
        apply UScalar.eq_of_val_eq
        by_contra hne
        have h8v : (8#usize).val = 8 := rfl
        have hlt : pl.val < 8 := by omega
        obtain ⟨_, nb, hnb_get, hnb_a⟩ := hpl_lt hlt
        exact habs nb (List.mem_of_getElem? hnb_get) hnb_a
      have happ_noop : discovery.Link.apply6 Mem s s.now addr (some en) nd.NO_ACTIONS confirmed = ok s := by
        unfold discovery.Link.apply6
        simp only [nd.NO_ACTIONS, Std.bind_ok, Bool.false_eq_true, ↓reduceIte,
          hpl, hpl8, cache_len_eq, hv, hv8]
      have hq_cache_none : q.nd.cache (ip6Of addr) = none := by
        have hf : s.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = ip6Of addr)) = none := by
          rw [List.find?_eq_none]
          intro nb hnb; simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, not_and]
          intro _ heq; exact habs nb hnb (ip6Of_inj heq)
        rw [inv.cache_eq, hf]; rfl
      have hnot_in_owedNs : ∀ act, (ip6Of addr, act) ∉ q.nd.owedNs := by
        intro act hm_ns
        have hm' := inv.owedNs_perm.mem_iff.mp hm_ns
        rw [List.mem_filterMap] at hm'
        obtain ⟨nb, hnb, hfp⟩ := hm'
        by_cases hnz : nb.address = 0#u128
        · simp [hnz] at hfp
        · simp only [hnz, beq_iff_eq, ↓reduceIte, Option.map_eq_some_iff, Prod.mk.injEq] at hfp
          obtain ⟨_, _, ha_eq, _⟩ := hfp
          exact habs nb hnb (ip6Of_inj ha_eq)
      obtain ⟨mc, hmc⟩ := exists_missedAt c q_app.nd s.now.val
      let q_col : _root_.Link.Calls.State :=
        { q_app.at s.now.val with nd := { q_app.nd.setEntry s.now.val (ip6Of addr) none false with missedDeadline := mc } }
      have hstep_col : _root_.Link.Calls.Step c q_app (.collect s.now.val (ip6Of addr)) q_col := by
        refine LinkStep.collect_iff.mpr ⟨readEntry en, mc, { clock_le := Nat.le_of_eq inv.clock_eq, cache_eq := ?_, collectable := ?_, missed := hmc, next := rfl }⟩
        · dsimp only [q_app, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setObservedEntry,
            _root_.Link.Calls.NdState.setEntry, LinkLayerNdRecv.readActions, nd.NO_ACTIONS]
          simp
        · rcases hen_inact with h | h <;> simp [readEntry, readReach, h]
      have hq_col_cache : q_col.nd.cache = q.nd.cache := by
        funext a
        dsimp only [q_col, q_app, _root_.Link.Calls.NdState.setEntry, _root_.Link.Calls.NdState.setObservedEntry,
          _root_.Link.Calls.NdState.act, LinkLayerNdRecv.readActions, nd.NO_ACTIONS]
        split_ifs with ha
        · subst ha; exact hq_cache_none.symm
        · rfl
      have hq_col_owedNs : q_col.nd.owedNs = q.nd.owedNs := by
        dsimp only [q_col, q_app, _root_.Link.Calls.NdState.setEntry, _root_.Link.Calls.NdState.setObservedEntry,
          _root_.Link.Calls.NdState.act, LinkLayerNdRecv.readActions]
        simp only [nd.NO_ACTIONS, List.filter_nil, List.map_nil, List.append_nil, List.filter_filter]
        rw [List.filter_eq_self]
        intro p hp; cases p with | mk a act =>
          by_cases ha : a = ip6Of addr
          · subst ha; exact absurd hp (hnot_in_owedNs act)
          · simp [ha]
      have hq_col_since : ∀ nb ∈ s.nd.cache.val, nb.address ≠ 0#u128 → q_col.nd.since (ip6Of nb.address) = q.nd.since (ip6Of nb.address) := by
        intro nb hnb _
        have hne : ip6Of nb.address ≠ ip6Of addr := fun h => habs nb hnb (ip6Of_inj h)
        dsimp only [q_col, q_app, _root_.Link.Calls.NdState.setEntry, _root_.Link.Calls.NdState.setObservedEntry,
          _root_.Link.Calls.NdState.act, LinkLayerNdRecv.readActions, nd.NO_ACTIONS]
        simp [hne]
      have hq_col_sent : ∀ nb ∈ s.nd.cache.val, nb.address ≠ 0#u128 → q_col.nd.sent (ip6Of nb.address) = q.nd.sent (ip6Of nb.address) := by
        intro nb hnb _
        have hne : ip6Of nb.address ≠ ip6Of addr := fun h => habs nb hnb (ip6Of_inj h)
        dsimp only [q_col, q_app, _root_.Link.Calls.NdState.setEntry, _root_.Link.Calls.NdState.setObservedEntry,
          _root_.Link.Calls.NdState.act, LinkLayerNdRecv.readActions, nd.NO_ACTIONS]
        simp [hne]
      have hq_col_arp : q_col.arp = q.arp := by
        dsimp only [q_col, q_app, _root_.Link.Calls.State.at]
        cases ha : q.arp; simp [← inv.clock_eq, ha]
      have hq_col_eq : q_col = { q with nd := { q.nd with
          since := q_col.nd.since, sent := q_col.nd.sent,
          missedDeadline := mc,
          failedUntil := fun a => if a = ip6Of addr then none else q.nd.failedUntil a } } := by
        have hnd_eq : q_col.nd = { q.nd with
            since := q_col.nd.since, sent := q_col.nd.sent,
            missedDeadline := mc,
            failedUntil := fun a => if a = ip6Of addr then none else q.nd.failedUntil a } := by
          cases q with
          | mk arp a4 dups nd0 failed4 =>
            cases nd0
            simp only [q_col, q_app, _root_.Link.Calls.State.at, _root_.Link.Calls.NdState.setEntry,
              _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.act,
              LinkLayerNdRecv.readActions, nd.NO_ACTIONS, _root_.Link.Calls.pushOwedUp,
              List.append_nil, List.contains_nil, Bool.false_eq_true, ↓reduceIte,
              _root_.Link.Calls.NdState.mk.injEq, true_and, and_true] at hq_col_cache hq_col_owedNs ⊢
            exact ⟨hq_col_cache, hq_col_owedNs, by simp⟩
        dsimp only [q_col, q_app, _root_.Link.Calls.State.at] at hq_col_arp hnd_eq ⊢
        cases q with
        | mk arp a4 dups nd0 failed4 =>
          simp only [_root_.Link.Calls.State.mk.injEq, true_and, and_true]
          exact ⟨hq_col_arp, hnd_eq⟩
      have hinv_col : StateInv c s q_col := by
        rw [hq_col_eq]
        exact
          { inv with
            owed_nd_rel := by
              obtain ⟨dr, lv, hp, hd, hl⟩ := inv.owed_nd_rel
              refine ⟨dr, lv, hp, ?_, hl⟩
              intro x hx
              rcases hd x hx with hmd | h2
              · left
                have hmd_app : q_app.nd.missedDeadline = true := hmd
                exact hmc.2 (Or.inl hmd_app)
              · exact Or.inr h2
            cache_fields := fun nb hnb hnz => by
              obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := inv.cache_fields nb hnb hnz
              exact ⟨fun hfl => by rw [hq_col_since nb hnb hnz]; exact h1 hfl, h2,
                fun hfl => by rw [hq_col_sent nb hnb hnz]; exact h3 hfl, h4, h5, h6, h7, h8, h9, h10⟩
            nd_cooldown := NdCooldownInv.clearWithoutFailure inv.nd_cooldown
              (fun row hrow _ heq _ => absurd heq (habs row hrow))
              (fun a => by
                dsimp only
                by_cases ha : a = addr
                · subst ha; simp
                · have hip : ip6Of a ≠ ip6Of addr := fun h => ha (ip6Of_inj h)
                  simp [ha, hip]) }
      refine ⟨s, [.collect s.now.val (ip6Of addr)], q_col, happ_noop,
        by cases s with | mk _ _ _ _ _ _ _ nd0 _ _ _ _ _ _ _ _ _ _ => cases nd0; rfl,
        fun _ => ⟨rfl, rfl, rfl, rfl, rfl, le_refl _, fun hq _ => hq⟩,
        runs_single hstep_col,
        fun e he => by simp only [List.mem_singleton] at he; subst he; exact Or.inl ⟨ip6Of addr, rfl⟩,
        hinv_col⟩
  · -- `addr = 0#u128 ∨ addr.val / 2 ^ 120 = 0xff`: then `after = none`!
    have hafter_none : after = none := by
      cases ha : after with
      | none => rfl
      | some en => exact absurd (hafter_nz (by simp [ha])) hgood
    subst hafter_none
    -- Check `q.nd.cache (ip6Of addr) = none` and `nd.Nd.place s.nd addr = ok 8#usize`
    have hno_cache : ∀ nb ∈ s.nd.cache.val, nb.address ≠ 0#u128 → nb.address ≠ addr := by
      intro nb hnb hnbz hna
      rcases not_and_or.mp hgood with h0 | hm_a
      · exact hnbz (hna.trans (Classical.not_not.mp h0))
      · exact (inv.cache_nonmcast nb hnb hnbz) (hna ▸ Classical.not_not.mp hm_a)
    have hq_cache_none : q.nd.cache (ip6Of addr) = none := by
      have hf : s.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = ip6Of addr)) = none := by
        rw [List.find?_eq_none]
        intro nb hnb
        simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, not_and]
        intro hnbz heq; exact hno_cache nb hnb hnbz (ip6Of_inj heq)
      rw [inv.cache_eq, hf]; rfl
    have hplace8 : ∀ n : ArrayNd, n.cache = s.nd.cache → nd.Nd.place Mem n addr = ok 8#usize := by
      intro n hnc
      obtain ⟨p, place_post⟩ := place_spec n addr
      have hp := place_post.run
      have hple := place_post.idx_le
      have hpz := place_post.zero_full
      have hplt := place_post.found
      by_cases h0 : addr = 0#u128
      · have hp8 : p = 8#usize := UScalar.eq_of_val_eq (hpz h0)
        rwa [hp8] at hp
      · by_cases hlt : p.val < 8
        · obtain ⟨hnz, nb, hnb_get, hnb_a⟩ := hplt hlt
          rw [hnc] at hnb_get
          exact absurd hnb_a (hno_cache nb (List.mem_of_getElem? hnb_get) (hnb_a ▸ hnz))
        · have h8v : (8#usize).val = 8 := rfl
          have hp8 : p = 8#usize := UScalar.eq_of_val_eq (by have : p.val ≤ 8 := hple; omega)
          rwa [hp8] at hp
    have hnot_in_owedNs : ∀ act, (ip6Of addr, act) ∉ q.nd.owedNs := by
      intro act hm_ns
      have hm' := inv.owedNs_perm.mem_iff.mp hm_ns
      rw [List.mem_filterMap] at hm'
      obtain ⟨nb, hnb, hfp⟩ := hm'
      by_cases hnz : nb.address = 0#u128
      · simp [hnz] at hfp
      · simp only [hnz, beq_iff_eq, ↓reduceIte, Option.map_eq_some_iff, Prod.mk.injEq] at hfp
        obtain ⟨_, _, ha_eq, _⟩ := hfp
        exact hno_cache nb hnb hnz (ip6Of_inj ha_eq)
    -- Step 1: `actions.routers`
    have hstep1 : ∃ s1 : ArrayLink,
        (do let b ← match actions.routers with | .Keep => ok false | .Remove => ok true
            if b then discovery.Link.remove_router Mem s addr else ok s) = ok s1 ∧
        s1 = { s with nd := { s.nd with routers := s1.nd.routers, dests := s1.nd.dests, generation := s1.nd.generation } } ∧
        (actions.routers = .Keep → s1 = s) ∧
        StateInv c s1 { q with nd :=
          if actions.routers = .Remove then
            { q.nd with
              routers := fun x => if x = ip6Of addr then none else q.nd.routers x
              dest := q.nd.dest.dropRouter (ip6Of addr) }
          else q.nd } := by
      cases hrr : actions.routers with
      | Keep => exact ⟨s, by simp, rfl, fun _ => rfl, by simpa using inv⟩
      | Remove =>
        obtain ⟨s1, remove_router_post⟩ := remove_router_spec s addr
        have hs1 := remove_router_post.run
        have hs1_eq := remove_router_post.frame
        have hrm_r := remove_router_post.routers
        have hrm_d := remove_router_post.dests
        by_cases h0 : addr = 0#u128
        · -- `addr = 0`: `remove_router` is a no-op and `q.nd.routers (ip6Of 0) = none`, `dest` has no hop `0`!
          have hs1_r : s1.nd.routers = s.nd.routers := by
            rw [Std.Array.eq_iff]; apply List.ext_getElem?
            intro j
            by_cases hj : j < 2
            · have := hrm_r j hj; simp [h0] at this; exact this
            · rw [List.getElem?_eq_none (by rw [routers_len_2]; omega), List.getElem?_eq_none (by rw [routers_len_2]; omega)]
          have hs1_d : s1.nd.dests = s.nd.dests := by
            rw [Std.Array.eq_iff]; apply List.ext_getElem?
            intro j
            by_cases hj : j < 8
            · have := hrm_d j hj; simp [h0] at this; exact this
            · rw [List.getElem?_eq_none (by rw [dests_len_8]; omega), List.getElem?_eq_none (by rw [dests_len_8]; omega)]
          have hqr0 : (fun x => if x = ip6Of addr then none else q.nd.routers x) = q.nd.routers := by
            funext x; split_ifs with hx
            · subst hx; symm; rw [inv.routers_eq, Option.map_eq_none_iff, List.find?_eq_none]
              intro r hr; simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, not_and]
              intro hrz heq; exact hrz ((ip6Of_inj heq).trans h0)
            · rfl
          have hqd0 : q.nd.dest.dropRouter (ip6Of addr) = q.nd.dest := by
            funext x; unfold _root_.Link.Nd.Host.DestinationCache.dropRouter
            cases hd : q.nd.dest x with
            | none => rfl
            | some h =>
              rw [inv.dests_eq] at hd
              cases hf : s.nd.dests.val.find? (fun d => d.destination != 0#u128 && decide (ip6Of d.destination = x)) with
              | none => rw [hf] at hd; cases hd
              | some d0 =>
                rw [hf] at hd; simp only [Option.map_some, Option.some.injEq] at hd
                have hp := List.find?_some hf
                simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hp
                have hhop_nz := (inv.dests_nonmcast d0 (List.mem_of_find?_eq_some hf) hp.1).2.1
                have hne : h ≠ ip6Of addr := fun e => hhop_nz ((ip6Of_inj (hd.trans e)).trans h0)
                simp [hne]
          refine ⟨s1, by simp [hs1], hs1_eq, (fun h => by cases h), ?_⟩
          simp only [↓reduceIte, hqr0, hqd0]
          have hs1_nd : s1.nd = { s.nd with generation := s1.nd.generation } := by
            have h1 : s1.nd = { s.nd with routers := s1.nd.routers, dests := s1.nd.dests, generation := s1.nd.generation } := by rw [hs1_eq]
            rw [h1, hs1_r, hs1_d]
          exact { inv with
            medium := by rw [hs1_eq]; exact inv.medium
            station_hw := by rw [hs1_eq]; exact inv.station_hw
            station_mac := by rw [hs1_eq]; exact inv.station_mac
            station_timeout := by rw [hs1_eq]; exact inv.station_timeout
            station_broadcasts := by rw [hs1_eq]; exact inv.station_broadcasts
            keep_ms_eq := by rw [hs1_eq]; exact inv.keep_ms_eq
            transmits_eq := by rw [hs1_nd]; exact inv.transmits_eq
            dad_one := by rw [hs1_nd]; exact inv.dad_one
            loopback_s := by rw [hs1_nd]; exact inv.loopback_s
            clock_eq := by rw [hs1_eq]; exact inv.clock_eq
            addrs4_len := by rw [hs1_eq]; exact inv.addrs4_len
            addrs4_nodup := by rw [hs1_eq]; exact inv.addrs4_nodup
            addrs4_eq := by rw [hs1_eq]; exact inv.addrs4_eq
            nb_nodup := by rw [hs1_eq]; exact inv.nb_nodup
            nb_resolved_in_table := by rw [hs1_eq]; exact inv.nb_resolved_in_table
            table_in_nb := by rw [hs1_eq]; exact inv.table_in_nb
            table_pro := by rw [hs1_eq]; exact inv.table_pro
            asked_bound := by rw [hs1_eq]; exact inv.asked_bound
            nb_asked_le := by rw [hs1_eq]; exact inv.nb_asked_le
            unheld_le := by rw [hs1_eq]; exact inv.unheld_le
            arp_due_bound := by rw [hs1_eq]; exact inv.arp_due_bound
            nb_want_unicast := by rw [hs1_eq]; exact inv.nb_want_unicast
            nb_arp_unresolved_wanted := by rw [hs1_eq]; exact inv.nb_arp_unresolved_wanted
            nb_arp_attempts := by rw [hs1_eq]; exact inv.nb_arp_attempts
            nb_arp_waiting := by rw [hs1_eq]; exact inv.nb_arp_waiting
            nb_arp_cooldown := by rw [hs1_eq]; exact inv.nb_arp_cooldown
            owed_start_lt := by rw [hs1_eq]; exact inv.owed_start_lt
            owed_len_le := by rw [hs1_eq]; exact inv.owed_len_le
            owed_arp_rel := by rw [hs1_eq]; exact inv.owed_arp_rel
            owed_nd_rel := by rw [hs1_eq]; exact inv.owed_nd_rel
            owed_up_start_lt := by rw [hs1_eq]; exact inv.owed_up_start_lt
            owed_up_len_le := by rw [hs1_eq]; exact inv.owed_up_len_le
            owed_up_eq := by rw [hs1_eq]; exact inv.owed_up_eq
            own_len_le := by rw [hs1_nd]; exact inv.own_len_le
            own_nonzero := by rw [hs1_nd]; exact inv.own_nonzero
            own_nodup := by rw [hs1_nd]; exact inv.own_nodup
            own_eq := by rw [hs1_nd]; exact inv.own_eq
            dups_mem := by rw [hs1_nd]; exact inv.dups_mem
            own_dad_inv := by rw [hs1_eq, hs1_nd]; exact inv.own_dad_inv
            own_refused_inv := by (try rw [hs1_eq]); (try rw [hs1_nd]); exact inv.own_refused_inv
            active_count_lt := by rw [hs1_nd]; exact inv.active_count_lt
            cache_nodup := by rw [hs1_nd]; exact inv.cache_nodup
            cache_nonmcast := by rw [hs1_nd]; exact inv.cache_nonmcast
            cache_eq := by rw [hs1_nd]; exact inv.cache_eq
            cache_fields := by rw [hs1_eq, hs1_nd]; exact inv.cache_fields
            cache_failed := by rw [hs1_nd]; exact inv.cache_failed
            nd_cooldown := by rw [hs1_eq, hs1_nd]; exact inv.nd_cooldown
            owedNs_perm := by rw [hs1_nd]; exact inv.owedNs_perm
            nsTimes_bound := by rw [hs1_nd]; exact inv.nsTimes_bound
            ns_unheld_le := by rw [hs1_eq, hs1_nd]; exact inv.ns_unheld_le
            cache_spaced_le_since := by rw [hs1_nd]; exact inv.cache_spaced_le_since
            retransChangedAt_le := by rw [hs1_eq]; exact inv.retransChangedAt_le
            routers_nodup := by rw [hs1_nd]; exact inv.routers_nodup
            routers_eq := by rw [hs1_nd]; exact inv.routers_eq
            routers_fields := by rw [hs1_eq, hs1_nd]; exact inv.routers_fields
            dests_nodup := by rw [hs1_nd]; exact inv.dests_nodup
            dests_nonmcast := by rw [hs1_nd]; exact inv.dests_nonmcast
            dest_next_lt := by rw [hs1_nd]; exact inv.dest_next_lt
            dests_eq := by rw [hs1_nd]; exact inv.dests_eq
            vars_eq := by rw [hs1_nd]; exact inv.vars_eq
            mtu_bounds := by rw [hs1_nd]; exact inv.mtu_bounds
            retrans_bounds := by rw [hs1_nd]; exact inv.retrans_bounds
            reachable_bounds := by rw [hs1_nd]; exact inv.reachable_bounds
            enabled_eq := by rw [hs1_nd]; exact inv.enabled_eq
            enabled_inv := by rw [hs1_eq, hs1_nd]; exact inv.enabled_inv
            rs_len := by rw [hs1_eq, hs1_nd]; exact inv.rs_len
            rs_last := by rw [hs1_eq, hs1_nd]; exact inv.rs_last
            rs_solicit_at := by rw [hs1_nd]; exact inv.rs_solicit_at
            due_bound := by rw [hs1_eq, hs1_nd]; exact inv.due_bound }
        · -- `addr ≠ 0` and multicast: `remove_router` updates routers/dests matching `q.nd`
          have hr_gets : ∀ j < 2, s1.nd.routers.val[j]? =
              (s.nd.routers.val[j]?).map (fun r => if r.address = addr then nd.NO_ROUTER6 else r) := fun j hj => by
            simpa [h0] using hrm_r j hj
          have hd_gets : ∀ j < 8, s1.nd.dests.val[j]? =
              (s.nd.dests.val[j]?).map (fun d => if d.hop = addr then nd.NO_DEST6 else d) := fun j hj => by
            simpa [h0] using hrm_d j hj
          have hd_map : s1.nd.dests.val = s.nd.dests.val.map (fun d => if d.hop = addr then nd.NO_DEST6 else d) := by
            apply List.ext_getElem?; intro j
            by_cases hj : j < 8
            · rw [hd_gets j hj, List.getElem?_map]
            · rw [List.getElem?_eq_none (by rw [dests_len_8]; omega), List.getElem?_eq_none (by simp [dests_len_8]; omega)]
          have hr_map : s1.nd.routers.val = s.nd.routers.val.map (fun r => if r.address = addr then nd.NO_ROUTER6 else r) := by
            apply List.ext_getElem?; intro j
            by_cases hj : j < 2
            · rw [hr_gets j hj, List.getElem?_map]
            · rw [List.getElem?_eq_none (by rw [routers_len_2]; omega), List.getElem?_eq_none (by simp [routers_len_2]; omega)]
          refine ⟨s1, by simp [hs1], hs1_eq, (fun h => by cases h), ?_⟩
          simp only [↓reduceIte]
          have hs1_nd : s1.nd = { s.nd with routers := s1.nd.routers, dests := s1.nd.dests, generation := s1.nd.generation } := by rw [hs1_eq]
          exact { inv with
            medium := by rw [hs1_eq]; exact inv.medium
            station_hw := by rw [hs1_eq]; exact inv.station_hw
            station_mac := by rw [hs1_eq]; exact inv.station_mac
            station_timeout := by rw [hs1_eq]; exact inv.station_timeout
            station_broadcasts := by rw [hs1_eq]; exact inv.station_broadcasts
            keep_ms_eq := by rw [hs1_eq]; exact inv.keep_ms_eq
            transmits_eq := by rw [hs1_nd]; exact inv.transmits_eq
            dad_one := by rw [hs1_nd]; exact inv.dad_one
            loopback_s := by rw [hs1_nd]; exact inv.loopback_s
            clock_eq := by rw [hs1_eq]; exact inv.clock_eq
            addrs4_len := by rw [hs1_eq]; exact inv.addrs4_len
            addrs4_nodup := by rw [hs1_eq]; exact inv.addrs4_nodup
            addrs4_eq := by rw [hs1_eq]; exact inv.addrs4_eq
            nb_nodup := by rw [hs1_eq]; exact inv.nb_nodup
            nb_resolved_in_table := by rw [hs1_eq]; exact inv.nb_resolved_in_table
            table_in_nb := by rw [hs1_eq]; exact inv.table_in_nb
            table_pro := by rw [hs1_eq]; exact inv.table_pro
            asked_bound := by rw [hs1_eq]; exact inv.asked_bound
            nb_asked_le := by rw [hs1_eq]; exact inv.nb_asked_le
            unheld_le := by rw [hs1_eq]; exact inv.unheld_le
            arp_due_bound := by rw [hs1_eq]; exact inv.arp_due_bound
            nb_want_unicast := by rw [hs1_eq]; exact inv.nb_want_unicast
            nb_arp_unresolved_wanted := by rw [hs1_eq]; exact inv.nb_arp_unresolved_wanted
            nb_arp_attempts := by rw [hs1_eq]; exact inv.nb_arp_attempts
            nb_arp_waiting := by rw [hs1_eq]; exact inv.nb_arp_waiting
            nb_arp_cooldown := by rw [hs1_eq]; exact inv.nb_arp_cooldown
            owed_start_lt := by rw [hs1_eq]; exact inv.owed_start_lt
            owed_len_le := by rw [hs1_eq]; exact inv.owed_len_le
            owed_arp_rel := by rw [hs1_eq]; exact inv.owed_arp_rel
            owed_nd_rel := by
              rw [hs1_eq]; obtain ⟨dr, lv, hp, hd, hl⟩ := inv.owed_nd_rel
              exact ⟨dr, lv, hp, hd, hl.imp fun _ _ h => by simpa [NdNaRel, _root_.Link.Calls.NdState.assigned] using h⟩
            owed_up_start_lt := by rw [hs1_eq]; exact inv.owed_up_start_lt
            owed_up_len_le := by rw [hs1_eq]; exact inv.owed_up_len_le
            owed_up_eq := by rw [hs1_eq]; exact inv.owed_up_eq
            own_len_le := by rw [hs1_nd]; exact inv.own_len_le
            own_nonzero := by rw [hs1_nd]; exact inv.own_nonzero
            own_nodup := by rw [hs1_nd]; exact inv.own_nodup
            own_eq := by rw [hs1_nd]; exact inv.own_eq
            dups_mem := by rw [hs1_nd]; exact inv.dups_mem
            own_dad_inv := by rw [hs1_eq, hs1_nd]; exact inv.own_dad_inv
            own_refused_inv := by (try rw [hs1_eq]); (try rw [hs1_nd]); exact inv.own_refused_inv
            active_count_lt := by rw [hs1_nd]; exact inv.active_count_lt
            cache_nodup := by rw [hs1_nd]; exact inv.cache_nodup
            cache_nonmcast := by rw [hs1_nd]; exact inv.cache_nonmcast
            cache_eq := by rw [hs1_nd]; exact inv.cache_eq
            cache_fields := by rw [hs1_eq, hs1_nd]; exact inv.cache_fields
            cache_failed := by rw [hs1_nd]; exact inv.cache_failed
            nd_cooldown := by rw [hs1_eq, hs1_nd]; exact inv.nd_cooldown
            owedNs_perm := by rw [hs1_nd]; exact inv.owedNs_perm
            nsTimes_bound := by rw [hs1_nd]; exact inv.nsTimes_bound
            ns_unheld_le := by rw [hs1_eq, hs1_nd]; exact inv.ns_unheld_le
            cache_spaced_le_since := by rw [hs1_nd]; exact inv.cache_spaced_le_since
            retransChangedAt_le := by rw [hs1_eq]; exact inv.retransChangedAt_le
            routers_nodup := by
              intro i j hi hj hij r1 r2 hr1 hr2 h1nz h2nz
              rw [hr_gets i hi] at hr1; rw [hr_gets j hj] at hr2
              cases h1 : s.nd.routers.val[i]? with
              | none => rw [h1] at hr1; simp at hr1
              | some x1 =>
                rw [h1] at hr1; simp only [Option.map_some, Option.some.injEq] at hr1
                cases h2 : s.nd.routers.val[j]? with
                | none => rw [h2] at hr2; simp at hr2
                | some x2 =>
                  rw [h2] at hr2; simp only [Option.map_some, Option.some.injEq] at hr2
                  split_ifs at hr1 with hx1
                  · subst hr1; simp [nd.NO_ROUTER6] at h1nz
                  · split_ifs at hr2 with hx2
                    · subst hr2; simp [nd.NO_ROUTER6] at h2nz
                    · subst hr1; subst hr2; exact inv.routers_nodup i j hi hj hij x1 x2 h1 h2 h1nz h2nz
            routers_eq := by
              intro a
              change (if a = ip6Of addr then none else q.nd.routers a) = _
              rw [routers_find?_remove s.nd.routers.val addr s1.nd.routers.val (routers_len_2 s.nd) (routers_len_2 s1.nd) hr_gets a, inv.routers_eq a]
            routers_fields := by
              intro r hr hnz; rw [hr_map] at hr; rw [hs1_eq]
              obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
              split_ifs at hnz ⊢ with hxa
              · simp [nd.NO_ROUTER6] at hnz
              · exact inv.routers_fields x hx hnz
            dests_nodup := by
              intro i j hi hj hij d1 d2 hd1 hd2 h1nz h2nz
              rw [hd_gets i hi] at hd1; rw [hd_gets j hj] at hd2
              cases h1 : s.nd.dests.val[i]? with
              | none => rw [h1] at hd1; simp at hd1
              | some x1 =>
                rw [h1] at hd1; simp only [Option.map_some, Option.some.injEq] at hd1
                cases h2 : s.nd.dests.val[j]? with
                | none => rw [h2] at hd2; simp at hd2
                | some x2 =>
                  rw [h2] at hd2; simp only [Option.map_some, Option.some.injEq] at hd2
                  split_ifs at hd1 with hx1
                  · subst hd1; simp [nd.NO_DEST6] at h1nz
                  · split_ifs at hd2 with hx2
                    · subst hd2; simp [nd.NO_DEST6] at h2nz
                    · subst hd1; subst hd2; exact inv.dests_nodup i j hi hj hij x1 x2 h1 h2 h1nz h2nz
            dests_nonmcast := by
              intro d hd hnz; rw [hd_map] at hd
              obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
              split_ifs at hnz ⊢ with hxa
              · simp [nd.NO_DEST6] at hnz
              · exact inv.dests_nonmcast x hx hnz
            dest_next_lt := by rw [hs1_nd]; exact inv.dest_next_lt
            dests_eq := by
              intro a
              change _root_.Link.Nd.Host.DestinationCache.dropRouter q.nd.dest (ip6Of addr) a = _
              rw [hd_map, dests_find?_drop_router s.nd.dests.val addr h0
                (fun i j hi hj hij x y hx hy h1 h2 => inv.dests_nodup i j (by rw [dests_len_8] at hi; exact hi) (by rw [dests_len_8] at hj; exact hj) hij x y hx hy h1 h2) a]
              unfold _root_.Link.Nd.Host.DestinationCache.dropRouter; rw [inv.dests_eq a]
            vars_eq := by rw [hs1_nd]; exact inv.vars_eq
            mtu_bounds := by rw [hs1_nd]; exact inv.mtu_bounds
            retrans_bounds := by rw [hs1_nd]; exact inv.retrans_bounds
            reachable_bounds := by rw [hs1_nd]; exact inv.reachable_bounds
            enabled_eq := by rw [hs1_nd]; exact inv.enabled_eq
            enabled_inv := by rw [hs1_eq, hs1_nd]; exact inv.enabled_inv
            rs_len := by rw [hs1_eq, hs1_nd]; exact inv.rs_len
            rs_last := by rw [hs1_eq, hs1_nd]; exact inv.rs_last
            rs_solicit_at := by rw [hs1_nd]; exact inv.rs_solicit_at
            due_bound := by
              obtain ⟨d1, d2, d3, d4⟩ := inv.due_bound
              refine ⟨by rw [hs1_eq, hs1_nd]; exact d1, by rw [hs1_eq, hs1_nd]; exact d2,
                by rw [hs1_eq, hs1_nd]; exact d3, ?_⟩
              intro r hr hnz; rw [hr_map] at hr; rw [hs1_eq]
              obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
              split_ifs at hnz ⊢ with hxa
              · simp [nd.NO_ROUTER6] at hnz
              · exact d4 x hx hnz }
    obtain ⟨s1, hs1_exec, hs1_eq, hs1_keep, hinv1⟩ := hstep1
    -- Step 2: `actions.queued ≠ .Unreachable` (`hnu`), so `actions.queued` is `.Keep` or `.Send` and `apply6` is a no-op on the cache (`place = 8`)!
    let q1 : _root_.Link.Calls.State := { q with nd :=
      if actions.routers = .Remove then
        { q.nd with
          routers := fun x => if x = ip6Of addr then none else q.nd.routers x
          dest := q.nd.dest.dropRouter (ip6Of addr) }
      else q.nd }
    have hset_id : q.nd.setEntry s.now.val (ip6Of addr) none confBool = q.nd := by
      have hconf_f : confBool = false := by simp [confBool]
      unfold _root_.Link.Calls.NdState.setEntry
      simp only [hq_cache_none, Option.map_none, hconf_f, Bool.or_false, ne_eq, not_true_eq_false, decide_false, and_false, ↓reduceIte]
      have hca_eq : (fun a => if a = ip6Of addr then none else q.nd.cache a) = q.nd.cache := by
        funext a; split_ifs with ha
        · subst ha; exact hq_cache_none.symm
        · rfl
      have hns_eq : q.nd.owedNs.filter (fun p => if p.1 = ip6Of addr then false else true) = q.nd.owedNs := by
        rw [List.filter_eq_self]
        intro p hp; cases p with | mk a act =>
          simp only [ite_eq_right_iff, Bool.false_eq_true, imp_false]
          intro ha; subst ha; exact hnot_in_owedNs act hp
      have hsn_eq : (fun a => if a = ip6Of addr ∧ false = true then s.now.val else q.nd.since a) = q.nd.since := by
        funext a; simp
      have hst_eq : (fun a => if a = ip6Of addr ∧ false = true then 0 else q.nd.sent a) = q.nd.sent := by
        funext a; simp
      cases hnd : q.nd
      simp only [hnd] at hca_eq hns_eq hsn_eq hst_eq
      simp only [Option.any, Bool.and_false, Bool.or_self, hca_eq, hns_eq, hsn_eq, hst_eq]
    have hsol_nil : (LinkLayerNdRecv.readActions actions).filter (fun x => x == .multicastNs || x == .unicastNs) = [] := by
      unfold LinkLayerNdRecv.readActions
      cases actions.routers <;> cases actions.queued <;> simp [hsol_none]
    have hrm_iff : (LinkLayerNdRecv.readActions actions).contains .removeRouter = decide (actions.routers = .Remove) := by
      unfold LinkLayerNdRecv.readActions
      cases actions.routers <;> cases actions.queued <;> simp [hsol_none]
    have hunr_f : (LinkLayerNdRecv.readActions actions).contains .addressUnreachable = false := by
      unfold LinkLayerNdRecv.readActions
      cases hqq : actions.queued with
      | Unreachable => exact absurd hqq hnu
      | Keep | Send => cases actions.routers <;> simp [hsol_none]
    have hs1_cache : s1.nd.cache = s.nd.cache := by rw [hs1_eq]
    have hqa_eq : q_app = { q1 with nd := { q1.nd with
        failedUntil := fun x => if x = ip6Of addr then none else q1.nd.failedUntil x } } := by
      dsimp only [q_app, q1, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setObservedEntry]
      rw [Option.map_none, hset_id, hsol_nil, hrm_iff, hunr_f]
      cases actions.routers <;> simp
    have hinv_app : StateInv c s1 q_app := by
      rw [hqa_eq]
      exact
        { hinv1 with
          nd_cooldown := hinv1.nd_cooldown.clearWithoutFailure
            (key := addr)
            (fun row hmem hnz haddr _ => by
              rcases not_and_or.mp hgood with h0 | hm_a
              · exact absurd (haddr.trans (Classical.not_not.mp h0)) hnz
              · exact absurd (haddr ▸ Classical.not_not.mp hm_a) (hinv1.cache_nonmcast row hmem hnz))
            (fun a => by
              dsimp only
              by_cases ha : a = addr
              · subst ha; simp
              · have hne : ip6Of a ≠ ip6Of addr := fun h => ha (ip6Of_inj h)
                simp [ha, hne, q1]) }
    have hpl8 : nd.Nd.place Mem s1.nd addr = ok 8#usize := hplace8 s1.nd hs1_cache
    have happ_ok : discovery.Link.apply6 Mem s s.now addr none actions confirmed = ok s1 := by
      unfold discovery.Link.apply6
      have hlt_f : ¬ (8#usize < 8#usize) := by decide
      cases hrr : actions.routers <;> simp only [hrr, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at hs1_exec ⊢
      · rw [ok.injEq] at hs1_exec; subst hs1_exec
        cases hqq : actions.queued with
        | Unreachable => exact absurd hqq hnu
        | Keep | Send =>
          simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte, hpl8, cache_len_eq,
            ite_eq_right_of_eq_false _ _ (eq_false hlt_f)]
      · rw [hs1_exec, Std.bind_ok]
        cases hqq : actions.queued with
        | Unreachable => exact absurd hqq hnu
        | Keep | Send =>
          simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte, hpl8, cache_len_eq,
            ite_eq_right_of_eq_false _ _ (eq_false hlt_f)]
    refine ⟨s1, [], q_app, happ_ok, by rw [hs1_eq], ?_, .nil rfl, by simp, hinv_app⟩
    intro hno
    have hs1_id := hs1_keep (by rw [hno]; simp [nd.NO_ACTIONS])
    subst hs1_id
    exact ⟨rfl, rfl, rfl, rfl, rfl, le_refl _, fun hq _ => hq⟩

end LinkLayerNdBridge
