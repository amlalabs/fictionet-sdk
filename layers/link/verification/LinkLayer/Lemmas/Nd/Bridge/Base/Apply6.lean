import LinkLayer.Inv.State.FrameTactic
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Nd.Bridge.Base.CleanAt
import LinkLayer.Lemmas.Nd.Core.Apply6
import LinkLayer.Lemmas.Nd.Core.Apply6Repair
import LinkLayer.Lemmas.Nd.Core.RemoveRouter
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.NextDue
import LinkLayer.Lemmas.Nd.Core.Query
import LinkLayer.Lemmas.Nd.Core.Router
import LinkLayer.Lemmas.Nd.Recv.SilentAt
import LinkLayer.Lemmas.Nd.Wire.Octets
import LinkLayer.Record.Clause.Calls
import LinkLayer.Effect.Nd.NoActions
import LinkLayer.Record.Clause.Sender

/-! # ND Bridge: Instantiating `LinkLayerNdRecv.NdRecvDeps` and `LinkLayerTop.TopDeps`

This file: `owe_nd_na_writable_bridge`, `apply6_ndRecv`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerReceive LinkLayerArp LinkLayerNdWire LinkLayerNdCore
open LinkLayerNdRecv LinkLayerProgress

set_option autoImplicit false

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
      simp [LinkLayerState.macOf, List.getD_eq_getElem?_getD]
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
    hwf (fun _ => hmac) (fun _ => by rw [hhdr]; rfl) ?_
  unfold LinkLayerNdWire.WritePreconditions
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
      resolution_serial := s'.resolution_serial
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
  have hno_mut := hpost.routers_kept (by simp [LinkEffect.no_actions_eq]) (by simp [LinkEffect.no_actions_eq])
  have hup_le : s.owed_up_len.val ≤ s'.owed_up_len.val := hno_mut.owed_up_le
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
          rw [hnow, hreach, hret, hsn, hsent_eq, hen_eq, ← hnb_rc]
          exact ⟨hq2.1, hq2.2.1, fun h => hq2.2.2 (h.elim (fun ⟨h1, h2⟩ => Or.inl ⟨h1, h2.elim Or.inl (fun hlt => Or.inr (by omega))⟩) Or.inr)⟩
      · rw [hnow, hreach, hret, hsn]
        exact ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega⟩
    · have hn_s := hpost.other_cache_mem n hn hnz hna
      have hq2 := hq.2.1 n hn_s hnz hlive hwn
      rw [hnow, hreach, hret]
      exact ⟨hq2.1, hq2.2.1, fun h => hq2.2.2 (h.elim (fun ⟨h1, h2⟩ => Or.inl ⟨h1, h2.elim Or.inl (fun hlt => Or.inr (by omega))⟩) Or.inr)⟩
  · rw [hno_mut.routers, hnow]; exact hq.2.2

/-- Bridge theorem instantiating `NdRecvDeps.apply6_spec`. Handles both non-zero unicast
addresses (via `LinkLayerNdCore.apply6_spec`) and `after = none` with zero/multicast address
(direct cache-miss execution). -/
theorem apply6_ndRecv_keep {c : _root_.Link.Calls.Config}
    {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q)
    (hmiss : q.nd.Overdue c s.now.val → q.nd.missedDeadline = true)
    (addr : U128) (after : Option nd.Entry) (actions : nd.Actions) (confirmed : discovery.Confirmed)
    (hkeep : actions.routers = .Keep) :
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
        resolution_serial := s'.resolution_serial
        nd := { s.nd with
          cache := s'.nd.cache, routers := s'.nd.routers, dests := s'.nd.dests,
          generation := s'.nd.generation, ns_unheld := s'.nd.ns_unheld }
        owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len,
        owed_up := s'.owed_up, owed_up_len := s'.owed_up_len, due := s'.due } ∧
      (actions = nd.NO_ACTIONS →
        s'.nd.routers = s.nd.routers ∧ s'.nd.dests = s.nd.dests ∧
        s'.nd.generation = s.nd.generation ∧
        s'.owed_len.val ≤ s.owed_len.val ∧
        (TimersQuiescent s →
          (∀ en, after = some en → en.reach = .Stale ∨
            ∃ en0, (s.nd.cache.val.find? (fun nb => nb.address != 0#u128 && decide (ip6Of nb.address = ip6Of addr))).bind
              (fun nb => if nb.failed then none else some nb.entry) = some en0 ∧
              en0.reach = en.reach) →
          TimersQuiescent s')) ∧
      (Machines.Rfc.Runs (fun x => x = q_app) (_root_.Link.Calls.Step c) es q' ∨
          LinkLayerNdCore.Apply6Refusal c s q addr after q.nd.missedDeadline s' es q') ∧
      (∀ e ∈ es,
        (∃ cl a, a ≠ ip6Of addr ∧ e = .evict s.now.val cl a) ∨
        (∃ act, e = .nsUnsendable s.now.val (ip6Of addr) act) ∨
        (∃ sol mac, e = .retargetNa sol mac)) ∧
      (∀ e ∈ es.tail, ¬ ∃ cl a, e = .evict s.now.val cl a) ∧
      (((after = none ∨ ∃ nb ∈ s.nd.cache.val, nb.address = addr) →
          q'.nd.cache (ip6Of addr) = after.map readEntry) ∧
        ∀ en, q'.nd.cache (ip6Of addr) = some en → after.map readEntry = some en) ∧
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
    have hinc_sol : ∀ en, after = some en → (en.reach = .Incomplete ∨ en.reach = .Probe) →
        (∀ nb ∈ s.nd.cache.val, nb.address = addr → nb.failed = true ∨ nb.entry.reach ≠ en.reach) →
        actions.solicit ≠ .Nothing := by
      intro en ha hrc hall
      obtain ⟨nb, hnb, hna, hlive, hnr⟩ := hact_ex en ha (hrc.elim Or.inl (fun h => Or.inr (Or.inr h)))
      rcases hall nb hnb hna with hfl | hne
      · rw [hlive] at hfl; cases hfl
      · exact absurd hnr hne
    have hfresh_keep_routers : ∀ en, after = some en →
        (∀ nb ∈ s.nd.cache.val, nb.address ≠ addr) → actions.routers = .Keep := by
      intro en ha habs
      rw [hfresh_no en ha habs]; simp [LinkEffect.no_actions_eq]
    have hfull_or_refused : ∀ en, after = some en →
        (∀ nb ∈ s.nd.cache.val, nb.address ≠ addr) →
        (en.reach = .Stale ∨ en.reach = .Reachable) ∨
        ((∃ v, nd.Nd.victim Mem s.nd (apply6ClaimVal s addr actions.solicit) = ok v ∧ v.val < 8) ∧
          s.owed_up_len.val < 32) := by
      intro en ha habs
      left
      cases hrc : en.reach with
      | Stale => exact Or.inl rfl
      | Reachable => exact Or.inr rfl
      | Incomplete => obtain ⟨nb, hnb, hna, _, _⟩ := hact_ex en ha (Or.inl hrc); exact absurd hna (habs nb hnb)
      | Delay => obtain ⟨nb, hnb, hna, _, _⟩ := hact_ex en ha (Or.inr (Or.inl hrc)); exact absurd hna (habs nb hnb)
      | Probe => obtain ⟨nb, hnb, hna, _, _⟩ := hact_ex en ha (Or.inr (Or.inr hrc)); exact absurd hna (habs nb hnb)
    obtain ⟨s', es, q', happ, hs'_eq, hpost, hruns, hsil, ⟨_, htail⟩, hinv'⟩ :=
      LinkLayerNdCore.apply6_spec inv addr after actions confirmed q.nd.missedDeadline hm
        haddr_nz haddr_nm hafter_lb
        ⟨(fun h => by rw [hsol_none] at h; cases h), (fun h => by rw [hsol_none] at h; cases h)⟩
        hinc_sol hnu (fun h => absurd hsol_none h) hfresh_keep_routers hfull_or_refused true (by simp)
    have hruns' : Machines.Rfc.Runs (fun x => x = q_app) (_root_.Link.Calls.Step c) es q' ∨
        LinkLayerNdCore.Apply6Refusal c s q addr after q.nd.missedDeadline s' es q' := by
      rw [← hq_base_eq]; exact hruns
    have hcache_after : (after = none ∨ ∃ nb ∈ s.nd.cache.val, nb.address = addr) →
        q'.nd.cache (ip6Of addr) = after.map readEntry := by
      intro hcond
      rw [hinv'.cache_eq]
      cases ha : after with
      | none =>
        have hnone_s' : ∀ nb ∈ s'.nd.cache.val, nb.address ≠ addr := by
          intro nb hnb hna
          obtain ⟨en, heq, _⟩ := hpost.target_cache_entry nb hnb hna
          rw [ha] at heq; cases heq
        have hf : s'.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = ip6Of addr)) = none := by
          rw [List.find?_eq_none]
          intro nb hnb h; simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h
          exact hnone_s' nb hnb (ip6Of_inj h.2)
        rw [hf]; rfl
      | some en =>
        have hex : ∃ nb ∈ s.nd.cache.val, nb.address = addr := by
          rcases hcond with h | h
          · rw [ha] at h; cases h
          · exact h
        obtain ⟨nb', hnb'_mem, hnb'_a⟩ := hpost.target_cache_exists en ha (Or.inl hex)
        obtain ⟨en', ha', hnb'_e, _, _⟩ := hpost.target_cache_entry nb' hnb'_mem hnb'_a
        have hnb'_live : nb'.failed = false := hpost.target_cache_live nb' hnb'_mem hnb'_a
        rw [ha, Option.some.injEq] at ha'; subst ha'
        have hf : s'.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = ip6Of addr)) = some nb' := by
          obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hnb'_mem
          have hi8 : i < 8 := by rw [cache_len_8] at hi; exact hi
          rw [List.find?_eq_some_iff_getElem]
          refine ⟨by simp [hnb'_a, haddr_nz], i, hi, hget, ?_⟩
          intro j hj
          have hj8 : j < 8 := by omega
          rw [Bool.not_eq_true']
          by_contra h
          simp only [Bool.not_eq_false, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h
          exact hinv'.cache_nodup j i hj8 hi8 (by omega) _ _
            (List.getElem?_eq_getElem (by omega)) (by rw [List.getElem?_eq_getElem hi, hget])
            h.1 (hnb'_a ▸ haddr_nz) ((ip6Of_inj h.2).trans hnb'_a.symm)
        rw [hf]; simp [hnb'_live, hnb'_e]
    have cacheEntry : ∀ en, q'.nd.cache (ip6Of addr) = some en →
        after.map readEntry = some en := by
      intro en found
      rw [hinv'.cache_eq] at found
      cases cache : s'.nd.cache.val.find? (fun nb => nb.address != 0#u128 && decide (ip6Of nb.address = ip6Of addr)) with
      | none => simp [cache] at found
      | some nb =>
        have key := List.find?_some cache
        simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at key
        obtain ⟨entry, selected, actual, _, _⟩ :=
          hpost.target_cache_entry nb (List.mem_of_find?_eq_some cache) (ip6Of_inj key.2)
        have live := hpost.target_cache_live nb (List.mem_of_find?_eq_some cache) (ip6Of_inj key.2)
        simp only [cache, Option.bind_some, live, Bool.false_eq_true, ↓reduceIte] at found
        rw [selected, Option.map_some, ← found, actual]
    refine ⟨s', es, q', happ, hs'_eq, ?_, hruns', ?_, htail, ⟨hcache_after, cacheEntry⟩, hinv'⟩
    · intro hno
      subst hno
      have hnm := hpost.routers_kept (by simp [LinkEffect.no_actions_eq]) (by simp [LinkEffect.no_actions_eq])
      exact ⟨hnm.routers, hnm.dests, hnm.generation, hpost.owed_len_le,
        fun hq_s ha_r => apply6_preserves_quiescent inv addr after hs'_eq hpost hq_s ha_r⟩
    · intro e he
      rcases (hsil e he).2 with hevict | hretarget | ⟨hunsendable, _⟩
      · exact Or.inl hevict
      · exact Or.inr (Or.inr hretarget)
      · exact Or.inr (Or.inl hunsendable)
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
      | Remove => rw [hrr] at hkeep; cases hkeep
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
      simp only [hq_cache_none, Option.map_none, hconf_f, Bool.or_false, ne_eq, not_true_eq_false, decide_false]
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
      simp [hkeep]
    have hinv_app : StateInv c s1 q_app := by
      rw [hqa_eq]
      exact
        (LinkStateFrame.inv_frame hinv1 [] [.ndFailedUntil]
          (by frame_same)
          (by frame_same)
          (by
            state_frame_rest
            case ndCooldown =>
              exact hinv1.nd_cooldown.clearWithoutFailure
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
                      simp [ha, hne, q1])))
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
    have cacheEmpty : q_app.nd.cache (ip6Of addr) = none := by
      simp [q_app, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setObservedEntry,
        _root_.Link.Calls.NdState.setEntry]
    refine ⟨s1, [], q_app, happ_ok, by rw [hs1_eq], ?_, Or.inl (.nil rfl), by simp, by simp,
      ⟨fun _ => cacheEmpty, fun en found => by rw [cacheEmpty] at found; cases found⟩, hinv_app⟩
    intro hno
    have hs1_id := hs1_keep (by rw [hno]; simp [LinkEffect.no_actions_eq])
    subst hs1_id
    exact ⟨rfl, rfl, rfl, le_refl _, fun hq _ => hq⟩


/-- The RFC host state told of a router commutes with an observed entry and
actions that queue nothing up. -/
private theorem toldOf_setObserved_act (cap : Option Nat) (n : _root_.Link.Calls.NdState)
    (d : Option _root_.Link.Nd.Ip6) (t : Nat) (a : _root_.Link.Nd.Ip6) (e : Option _root_.Link.Nd.Host.Entry)
    (conf : Bool) (acts : List _root_.Link.Nd.Host.Action)
    (hunr : acts.contains .addressUnreachable = false) :
    ((toldOf cap n d).setObservedEntry t a e conf).act a acts =
      toldOf cap ((n.setObservedEntry t a e conf).act a acts) d := by
  have hnot : _root_.Link.Nd.Host.Action.addressUnreachable ∉ acts := by simpa using hunr
  have hlen : ((n.setObservedEntry t a e conf).act a acts).owedUp = n.owedUp := by
    simp [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setObservedEntry,
      _root_.Link.Calls.NdState.setEntry, hnot]
  unfold toldOf _root_.Link.Calls.NdState.tell
  have hrt : ((n.setObservedEntry t a e conf).act a acts).routerTold = n.routerTold := rfl
  have hvars : ((n.setObservedEntry t a e conf).act a acts).vars = n.vars := rfl
  rw [hrt, hlen, hvars]
  by_cases h1 : d = n.routerTold
  · simp only [h1, ↓reduceIte]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : cap.any (· ≤ n.owedUp.length) = true
    · simp only [h2, ↓reduceIte]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      simp [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setObservedEntry,
        _root_.Link.Calls.NdState.setEntry, hnot]

/-- Bridge theorem instantiating `NdRecvDeps.apply6_spec`: a kept router list
by `apply6_ndRecv_keep`; a removed router by `remove_router` first
(`remove_router_stateInv`), whose default router the event names. -/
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
    (actions.routers = .Remove → addr ≠ 0#u128 ∧ ∃ nb ∈ s.nd.cache.val, nb.address = addr) →
    let confBool : Bool := (match confirmed with | .Yes => true | .No => false) &&
      after.any (fun e => match e.reach with | .Reachable => true | _ => false)
    let n1 : _root_.Link.Calls.NdState :=
      (q.nd.setObservedEntry s.now.val (ip6Of addr) (after.map readEntry) confBool).act
        (ip6Of addr) (LinkLayerNdRecv.readActions actions)
    ∃ d s' es q',
      ((LinkLayerNdRecv.readActions actions).contains .removeRouter = true → n1.DefaultRouter d) ∧
      discovery.Link.apply6 Mem s s.now addr after actions confirmed = ok s' ∧
      s' = { s with
        resolution_serial := s'.resolution_serial
        nd := { s.nd with
          cache := s'.nd.cache
          routers := s'.nd.routers
          dests := s'.nd.dests
          generation := s'.nd.generation
          ns_unheld := s'.nd.ns_unheld
          router_told := s'.nd.router_told }
        owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len,
        owed_up := s'.owed_up, owed_up_len := s'.owed_up_len, due := s'.due } ∧
      (actions = nd.NO_ACTIONS →
        s'.nd.routers = s.nd.routers ∧ s'.nd.dests = s.nd.dests ∧
        s'.nd.generation = s.nd.generation ∧
        s'.owed_len.val ≤ s.owed_len.val ∧
        (TimersQuiescent s →
          (∀ en, after = some en → en.reach = .Stale ∨
            ∃ en0, (s.nd.cache.val.find? (fun nb => nb.address != 0#u128 && decide (ip6Of nb.address = ip6Of addr))).bind
              (fun nb => if nb.failed then none else some nb.entry) = some en0 ∧
              en0.reach = en.reach) →
          TimersQuiescent s')) ∧
      (Machines.Rfc.Runs (fun x => x =
          { q with
            nd := if (LinkLayerNdRecv.readActions actions).contains .removeRouter = true then toldOf c.maxOwedUp n1 d else n1 })
          (_root_.Link.Calls.Step c) es q' ∨
          LinkLayerNdCore.Apply6Refusal c s q addr after q.nd.missedDeadline s' es q') ∧
      (∀ e ∈ es,
        (∃ cl a, a ≠ ip6Of addr ∧ e = .evict s.now.val cl a) ∨
        (∃ act, e = .nsUnsendable s.now.val (ip6Of addr) act) ∨
        (∃ sol mac, e = .retargetNa sol mac)) ∧
      (∀ e ∈ es.tail, ¬ ∃ cl a, e = .evict s.now.val cl a) ∧
      (((after = none ∨ ∃ nb ∈ s.nd.cache.val, nb.address = addr) →
          q'.nd.cache (ip6Of addr) = after.map readEntry) ∧
        ∀ en, q'.nd.cache (ip6Of addr) = some en → after.map readEntry = some en) ∧
      StateInv c s' q' := by
  intro hafter_nz hafter_lb hnu hsol_none hact_ex hfresh_no hrm confBool n1
  cases hkr : actions.routers with
  | Keep =>
    have hno_rm : (LinkLayerNdRecv.readActions actions).contains .removeRouter = false := by
      unfold LinkLayerNdRecv.readActions
      rw [hkr]; cases actions.solicit <;> cases actions.queued <;> rfl
    obtain ⟨s', es, q', h1, h2, h3, h4, h5, h6, h7, h8⟩ := apply6_ndRecv_keep inv hmiss addr after actions
      confirmed hkr hafter_nz hafter_lb hnu hsol_none hact_ex hfresh_no
    have ht : s'.nd.router_told = s.nd.router_told := by rw [h2]
    refine ⟨none, s', es, q', ?_, h1, ?_, h3, ?_, h5, h6, h7, h8⟩
    · intro h; rw [hno_rm] at h; cases h
    · rw [ht]; exact h2
    · simpa only [hno_rm, Bool.false_eq_true, ↓reduceIte] using h4
  | Remove =>
    obtain ⟨haddr, nb0, hnb0, hnb0a⟩ := hrm hkr
    have head := inv.owed_up_start_lt
    have length := inv.owed_up_len_le
    have limit : s.upward_notices.val ≤ 32 := Nat.le_trans inv.upward_notices_le (by decide)
    obtain ⟨s1, post⟩ := remove_router_spec s addr head length limit inv.router_next.2
    obtain ⟨d, hd, inv1⟩ := remove_router_stateInv inv haddr post
    let q1 : _root_.Link.Calls.State := { q with nd := toldOf c.maxOwedUp (routerRemoved q.nd (ip6Of addr)) d }
    have hs1 := post.frame
    have hs1_cache : s1.nd.cache = s.nd.cache := by rw [hs1]
    have hs1_now : s1.now = s.now := by rw [hs1]
    obtain ⟨o1, r1, hq1⟩ := toldOf_eq c.maxOwedUp (routerRemoved q.nd (ip6Of addr)) d
    have hmiss1 : q1.nd.Overdue c s1.now.val → q1.nd.missedDeadline = true := by
      intro hov
      change (toldOf c.maxOwedUp (routerRemoved q.nd (ip6Of addr)) d).Overdue c s1.now.val at hov
      change (toldOf c.maxOwedUp (routerRemoved q.nd (ip6Of addr)) d).missedDeadline = true
      rw [hq1] at hov ⊢
      rw [hs1_now] at hov
      exact hmiss (_root_.Link.Calls.overdue_of_routers_sub c q.nd s.now.val
        (fun x => if x = ip6Of addr then none else q.nd.routers x) (q.nd.dest.dropRouter (ip6Of addr))
        (fun a dd h => by split at h <;> first | cases h | exact h) hov)
    let actions' : nd.Actions := { actions with routers := .Keep }
    obtain ⟨s', es, q', h1, h2, h3, h4, h5, h6, h7, h8⟩ := apply6_ndRecv_keep inv1 hmiss1 addr after actions'
      confirmed rfl hafter_nz hafter_lb hnu hsol_none
      (by rw [hs1_cache]; exact hact_ex)
      (fun en hen hnone => absurd hnb0a (by rw [← hs1_cache] at hnb0; exact hnone nb0 hnb0))
    have hrun : discovery.Link.apply6 Mem s s.now addr after actions confirmed = ok s' := by
      rw [apply6_remove_eq s s.now addr after actions confirmed hkr, post.run, Std.bind_ok, ← hs1_now]
      exact h1
    have hrm_true : (LinkLayerNdRecv.readActions actions).contains .removeRouter = true := by
      unfold LinkLayerNdRecv.readActions; rw [hkr]; rfl
    have hacts : LinkLayerNdRecv.readActions actions =
        .removeRouter :: LinkLayerNdRecv.readActions actions' := by
      unfold LinkLayerNdRecv.readActions; rw [hkr]; rfl
    have hunr' : (LinkLayerNdRecv.readActions actions').contains .addressUnreachable = false := by
      unfold LinkLayerNdRecv.readActions
      cases hqq : actions.queued with
      | Unreachable => exact absurd hqq hnu
      | Keep | Send => simp [actions', hsol_none]
    have hrm' : (LinkLayerNdRecv.readActions actions').contains .removeRouter = false := by
      unfold LinkLayerNdRecv.readActions
      simp only [actions']
      cases actions.solicit <;> cases actions.queued <;> rfl
    have hrm'' : _root_.Link.Nd.Host.Action.removeRouter ∉ LinkLayerNdRecv.readActions actions' := by
      simpa using hrm'
    have hremoved : ((routerRemoved q.nd (ip6Of addr)).setObservedEntry s.now.val (ip6Of addr)
          (after.map readEntry) confBool).act (ip6Of addr) (LinkLayerNdRecv.readActions actions') = n1 := by
      show _ = (q.nd.setObservedEntry s.now.val (ip6Of addr) (after.map readEntry) confBool).act
        (ip6Of addr) (LinkLayerNdRecv.readActions actions)
      rw [hacts]
      simp only [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setObservedEntry,
        _root_.Link.Calls.NdState.setEntry, routerRemoved, List.contains_cons, hrm', hunr']
      simp
    have hX : ((q1.nd.setObservedEntry s1.now.val (ip6Of addr) (after.map readEntry) confBool).act
        (ip6Of addr) (LinkLayerNdRecv.readActions actions')) = toldOf c.maxOwedUp n1 d := by
      rw [hs1_now]
      change ((toldOf c.maxOwedUp (routerRemoved q.nd (ip6Of addr)) d).setObservedEntry
        s.now.val (ip6Of addr) (after.map readEntry) confBool).act (ip6Of addr)
          (LinkLayerNdRecv.readActions actions') = _
      rw [toldOf_setObserved_act _ _ _ _ _ _ _ _ hunr', hremoved]
    refine ⟨d, s', es, q', fun _ => ?_, hrun, ?_, ?_, ?_, ?_, ?_, ?_, h8⟩
    · refine defaultRouter_congr hd ?_ ?_ ?_ ?_
      · rw [← hremoved]
        simp [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setObservedEntry,
          _root_.Link.Calls.NdState.setEntry, routerRemoved, hrm'']
      · intro x hx
        have hxa : x ≠ ip6Of addr := by
          intro h; subst h; simp [routerRemoved] at hx
        rw [← hremoved]
        simp [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setObservedEntry,
          _root_.Link.Calls.NdState.setEntry, routerRemoved, hxa]
      · rw [← hremoved]
        simp [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setObservedEntry,
          _root_.Link.Calls.NdState.setEntry, hrm'']
      · rw [← hremoved]
        simp [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setObservedEntry,
          _root_.Link.Calls.NdState.setEntry]
    · rw [h2, hs1]
    · intro hno; rw [hno] at hkr; simp [LinkEffect.no_actions_eq] at hkr
    · simp only [hrm_true, ↓reduceIte]
      rcases h4 with h | h
      · rw [hX] at h
        exact Or.inl h
      · exfalso
        exact h.fresh nb0 (by rw [hs1_cache]; exact hnb0) hnb0a
    · intro e he; rw [← hs1_now]; exact h5 e he
    · intro e he; rw [← hs1_now]; exact h6 e he
    · rw [← hs1_cache]; exact h7

end LinkLayerNdBridge
