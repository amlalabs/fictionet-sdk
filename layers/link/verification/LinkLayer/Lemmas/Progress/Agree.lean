import Link.Facts.NdHost
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Lemmas.Progress.StateAgree
import LinkLayer.Record.Clause.Calls
import LinkLayer.Record.Clause.Own
import LinkLayer.Record.Clause.Station

/-! # Progress, recoverability, `wake`, quiescence, and `linkRank` for `Link<Arrays>`

This file: `step_agree_send6`, `step_agree`, `runs_agree`, `runs_split_append`, `step_clock_eq`, `latest_append_singleton`, and more. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerProgress

theorem step_agree_send6 {c : _root_.Link.Calls.Config}
    {q₁ q₂ q₁' q₂' : _root_.Link.Calls.State}
    {t : Nat} {f : _root_.StackBoundary.Frame} {hop : Ip6} {r : _root_.Link.Eth.Request} {w : _root_.Link.Bytes}
    (h : StateAgree q₁ q₂)
    (h1 : _root_.Link.Calls.Step c q₁ (.send6 t f hop r w) q₁')
    (h2 : _root_.Link.Calls.Step c q₂ (.send6 t f hop r w) q₂') :
    StateAgree q₁' q₂' := by
  replace h1 := LinkStep.send6_iff.mp h1
  obtain ⟨m₁, h1⟩ := h1
  have hm1 := h1.missed
  have hrest1 := h1.next
  replace h2 := LinkStep.send6_iff.mp h2
  obtain ⟨m₂, h2⟩ := h2
  have hm2 := h2.missed
  have hrest2 := h2.next
  have hm := h.missedAt_eq t hm1 hm2
  let dst := ip6At f.bytes 24
  let qt₁ : _root_.Link.Calls.State := { q₁.at t with nd := { q₁.nd with missedDeadline := m₁ } }
  let qt₂ : _root_.Link.Calls.State := { q₂.at t with nd := { q₂.nd with missedDeadline := m₂ } }
  let s₁ : _root_.Link.Calls.State :=
    if isMulticast hop || isMulticast dst || isUnspecified dst then qt₁
    else { qt₁ with nd := { qt₁.nd with dest := qt₁.nd.dest.sent dst hop } }
  let s₂ : _root_.Link.Calls.State :=
    if isMulticast hop || isMulticast dst || isUnspecified dst then qt₂
    else { qt₂ with nd := { qt₂.nd with dest := qt₂.nd.dest.sent dst hop } }
  have hs_agree : StateAgree s₁ s₂ := by
    dsimp only [s₁, s₂, qt₁, qt₂]
    split
    · exact { h with arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq], missedDeadline_eq := hm }
    · exact { h with arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq],
                     dest_eq := by dsimp only; rw [h.dest_eq], missedDeadline_eq := hm }
  change (if isMulticast hop then q₁' = s₁ else
    ∃ en m', q₁.nd.cache hop = some en ∧ en.reach ≠ .incomplete ∧ en.linkAddr = some m' ∧ r.dst = m' ∧
      let st := nudStep (some en) (.send en.isRouter)
      q₁' = { s₁ with nd := (s₁.nd.setEntry t hop st.1 false).act hop st.2 }) at hrest1
  change (if isMulticast hop then q₂' = s₂ else
    ∃ en m', q₂.nd.cache hop = some en ∧ en.reach ≠ .incomplete ∧ en.linkAddr = some m' ∧ r.dst = m' ∧
      let st := nudStep (some en) (.send en.isRouter)
      q₂' = { s₂ with nd := (s₂.nd.setEntry t hop st.1 false).act hop st.2 }) at hrest2
  by_cases hmc : isMulticast hop = true
  · simp only [hmc, ↓reduceIte] at hrest1 hrest2
    rw [hrest1, hrest2]; exact hs_agree
  · simp only [hmc, Bool.false_eq_true, ↓reduceIte] at hrest1 hrest2
    obtain ⟨en₁, _, hc1, -, -, -, hq1'⟩ := hrest1
    obtain ⟨en₂, _, hc2, -, -, -, hq2'⟩ := hrest2
    rw [h.cache_eq, hc2] at hc1; cases hc1
    rw [hq1', hq2']
    exact (hs_agree.setEntry_agree t hop (nudStep (some en₁) (.send en₁.isRouter)).1 false).act_agree hop
      (nudStep (some en₁) (.send en₁.isRouter)).2

/-- Every recorded per-address DAD nonce is a valid 48-bit value and only present
when enhanced DAD is enabled. -/
def DadNonceBound (c : _root_.Link.Calls.Config) (q : _root_.Link.Calls.State) : Prop :=
  ∀ a v, q.nd.dadNonce a = some v → c.enhancedDad = true ∧ v < 2 ^ 48

private theorem step_dadNonce_bound {c : _root_.Link.Calls.Config}
    {q q' : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev}
    (hb : DadNonceBound c q) (hstep : _root_.Link.Calls.Step c q e q') :
    DadNonceBound c q' := by
  cases e with
  | station _ =>
    obtain ⟨_, _, _, _, rfl, _, _⟩ := hstep; exact hb
  | ipv6DisabledDrop _ _ =>
    replace hstep := LinkStep.ipv6DisabledDrop_iff.mp hstep; obtain rfl := hstep.next; exact hb
  | tick _ =>
    obtain ⟨_, _, _, rfl⟩ := hstep; exact hb
  | arpResolutionFailed _ =>
    replace hstep := LinkStep.arpResolutionFailed_iff.mp hstep; obtain rfl := hstep.next; exact hb
  | address4 rq =>
    cases rq with
    | install _ => subst hstep; split <;> exact hb
    | withdraw _ => subst hstep; exact hb
  | nd _ _ _ _ _ out _ declined =>
    replace hstep := LinkStep.nd_iff.mp hstep
    obtain ⟨_, hstep⟩ := hstep
    have hrest := hstep.outcome
    cases out with
    | discard => obtain rfl := hstep.discard_next; exact hb
    | routerRedirect => cases hrest
    | accept body os =>
      obtain ⟨n', hacc, -, rfl⟩ := hrest
      have observeNonce (t : Nat) (a : Ip6) (e : Option Entry) :
          (q.nd.observe t a e declined).dadNonce = q.nd.dadNonce := by
        cases declined <;> rfl
      have hsame : n'.dadNonce = q.nd.dadNonce := by
        cases body <;> simp only [_root_.Link.Calls.Accepts] at hacc
        case rs =>
          cases declined <;> simp only [Bool.false_eq_true, ↓reduceIte] at hacc
          rw [hacc]
        case redirect target destination =>
          obtain ⟨_, rfl⟩ := hacc
          exact observeNonce _ _ _
        case ra hop managed other lifetime reachable retrans =>
          obtain ⟨_, _, _, _, _, hbranch⟩ := hacc
          rcases hbranch with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> exact observeNonce _ _ _
        case ns target =>
          cases ht : q.nd.test target with
          | none =>
            rw [ht] at hacc
            by_cases assigned : q.nd.assigned target = true
            · simp only [assigned, ↓reduceIte, _root_.Link.Calls.NdState.WithObservation] at hacc
              obtain ⟨_, next⟩ := hacc
              split at next
              · split at next
                · rw [next]; exact observeNonce _ _ _
                · split at next <;> rw [next] <;> exact observeNonce _ _ _
              · rw [next]; exact observeNonce _ _ _
            · cases declined <;> simp [assigned] at hacc
              rw [hacc]
          | some d =>
            rw [ht] at hacc
            cases dropped : declined
            · simp only [dropped, Bool.false_eq_true, ↓reduceIte] at hacc
              split at hacc
              · cases hv : dadOnNsNonce _ _ _ _ <;> rw [hv] at hacc
                · rw [hacc]
                · obtain ⟨_, _, -, rfl⟩ := hacc; rfl
                · obtain ⟨_, _, -, rfl⟩ := hacc; rfl
              · cases hv : (dadOnNs _ _ _).2 <;> rw [hv] at hacc
                · rw [hacc]; rfl
                · obtain ⟨_, _, -, rfl⟩ := hacc; rfl
                · obtain ⟨_, _, -, rfl⟩ := hacc; rfl
            · simp [dropped] at hacc
        case na router solicited override target =>
          cases declined <;> simp only [Bool.false_eq_true, ↓reduceIte] at hacc
          cases ht : q.nd.test target with
          | none =>
            rw [ht] at hacc
            dsimp only at hacc
            by_cases assigned : q.nd.assigned target = true
            · rw [ite_eq_left assigned] at hacc
              rw [hacc]
            · rw [ite_eq_right assigned] at hacc
              rw [hacc]
              rfl
          | some d =>
            rw [ht] at hacc; obtain ⟨_, _, -, rfl⟩ := hacc; rfl
      intro a v hv; exact hb a v (hsame ▸ hv)
  | na _ _ _ _ _ _ _ _ =>
    replace hstep := LinkStep.na_iff.mp hstep; obtain ⟨_, _, _, hstep⟩ := hstep; obtain rfl := hstep.next; exact hb
  | dropUnresolvedNa _ _ =>
    replace hstep := LinkStep.dropUnresolvedNa_iff.mp hstep; obtain ⟨_, _, _, hstep⟩ := hstep; obtain rfl := hstep.next; exact hb
  | expireUnresolvedAnycastNa _ _ =>
    replace hstep := LinkStep.expireUnresolvedAnycastNa_iff.mp hstep; obtain ⟨_, _, _, hstep⟩ := hstep; obtain rfl := hstep.next; exact hb
  | ns _ _ _ _ _ _ _ _ =>
    replace hstep := LinkStep.ns_iff.mp hstep; obtain ⟨_, hstep⟩ := hstep; obtain rfl := hstep.next; exact hb
  | nsUnsendable _ _ _ =>
    replace hstep := LinkStep.nsUnsendable_iff.mp hstep; obtain ⟨_, hstep⟩ := hstep; obtain rfl := hstep.next; exact hb
  | dadNs _ _ _ _ _ _ _ =>
    replace hstep := LinkStep.dadNs_iff.mp hstep; obtain ⟨_, _, hstep⟩ := hstep; obtain rfl := hstep.next; exact hb
  | dadEnd _ _ =>
    replace hstep := LinkStep.dadEnd_iff.mp hstep
    obtain ⟨_, _, _, hstep⟩ := hstep
    obtain ⟨_, _, -, hn'⟩ := hstep.ends
    obtain rfl := hstep.next
    intro a v hv; exact hb a v (by rw [hn'] at hv; exact hv)
  | rs _ _ _ _ _ _ =>
    replace hstep := LinkStep.rs_iff.mp hstep; obtain ⟨_, hstep⟩ := hstep; obtain rfl := hstep.next; exact hb
  | nud _ _ ev =>
    replace hstep := LinkStep.nud_iff.mp hstep; obtain ⟨_, hstep⟩ := hstep; obtain rfl := hstep.next
    intro a v hv
    apply hb a v
    simp only [_root_.Link.Calls.NdState.applyNud] at hv
    split_ifs at hv
    · exact hv
    · cases ev <;> simpa [_root_.Link.Calls.NdState.setEntry, _root_.Link.Calls.NdState.act] using hv
    · cases ev <;> simpa [_root_.Link.Calls.NdState.setEntry, _root_.Link.Calls.NdState.act] using hv
  | resolve _ _ =>
    replace hstep := LinkStep.resolve_iff.mp hstep; obtain ⟨_, hstep⟩ := hstep; obtain rfl := hstep.next
    intro a v hv; exact hb a v (by simpa [_root_.Link.Calls.NdState.setEntry, _root_.Link.Calls.NdState.act] using hv)
  | send6 _ _ hop _ _ =>
    replace hstep := LinkStep.send6_iff.mp hstep
    obtain ⟨_, hstep⟩ := hstep
    have hrest := hstep.next
    dsimp only at hrest
    by_cases hmc : isMulticast hop = true
    · simp only [hmc, ↓reduceIte] at hrest; subst hrest; split <;> exact hb
    · simp only [hmc, Bool.false_eq_true, ↓reduceIte] at hrest
      obtain ⟨_, _, -, -, -, -, rfl⟩ := hrest; split <;> exact hb
  | collect _ _ =>
    replace hstep := LinkStep.collect_iff.mp hstep; obtain ⟨_, _, hstep⟩ := hstep; obtain rfl := hstep.next; exact hb
  | evict _ _ _ =>
    obtain ⟨_, read⟩ := LinkStep.evict_iff.mp hstep
    intro a v hv; exact hb a v (read.frame.2.2 ▸ hv)
  | retargetNa _ _ _ =>
    obtain ⟨_, _, _, read⟩ := LinkStep.retargetNa_iff.mp hstep
    obtain rfl := read.next; exact hb
  | collectDest _ =>
    subst hstep; exact hb
  | collectRouter _ _ =>
    replace hstep := LinkStep.collectRouter_iff.mp hstep; obtain ⟨_, hstep⟩ := hstep; obtain rfl := hstep.next; exact hb
  | routerExpires _ _ =>
    replace hstep := LinkStep.routerExpires_iff.mp hstep; obtain ⟨_, _, hstep⟩ := hstep; obtain rfl := hstep.next; exact hb
  | age _ _ _ =>
    replace hstep := LinkStep.age_iff.mp hstep; obtain ⟨_, hstep⟩ := hstep; obtain rfl := hstep.next; exact hb
  | request _ rq _ _ =>
    obtain ⟨_, _, _, hdisj⟩ := hstep
    rcases hdisj with ⟨_, _, _, rfl⟩ | ⟨_, _, nonce, hlt, hed, rfl⟩
    · exact hb
    · intro a v hv
      cases rq with
      | install addr _ _ _ =>
        dsimp only at hv
        split at hv
        · have hne : c.enhancedDad = true := by
            cases hce : c.enhancedDad
            · rw [hed hce] at hv; cases hv
            · rfl
          exact ⟨hne, (hlt v hv).2⟩
        · exact hb a v hv
      | withdraw addr =>
        dsimp only at hv
        split at hv
        · cases hv
        · exact hb a v hv
  | confirm _ _ =>
    obtain ⟨_, _, _, hdisj⟩ := hstep
    rcases hdisj with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact hb
  | queryReport _ _ | queryParameters _ | sendRefused _ _ _ =>
    obtain ⟨_, rfl⟩ := hstep; exact hb
  | deviceRefusedSend _ _ _ =>
    subst hstep; exact hb
  | deviceRefusedOwn _ dropped =>
    change _root_.Link.Calls.StepOwn c q dropped q' at hstep
    cases dropped with
    | dadNs _ _ =>
      replace hstep := LinkStepOwn.dadNs_iff.mp hstep; obtain ⟨_, _, hstep⟩ := hstep; obtain rfl := hstep.next; exact hb
    | keep =>
      rw [_root_.Link.Calls.stepOwn_iff_step _ _ _ _ (fun _ _ h => by cases h)] at hstep
      subst hstep; exact hb
    | reply _ _ | request _ _ _ _ _ | na _ _ _ _ _ _ _ _ | ns _ _ _ _ _ _ _ _ | rs _ _ _ _ _ _ =>
      rw [_root_.Link.Calls.stepOwn_iff_step _ _ _ _ (fun _ _ h => by cases h)] at hstep
      exact step_dadNonce_bound hb hstep
  | up _ =>
    obtain ⟨_, _, _, rfl⟩ := hstep; exact hb
  | bareIpIn _ _ | bareIpOut _ =>
    obtain ⟨_, rfl, _⟩ := hstep; exact hb
termination_by match e with | .deviceRefusedOwn _ _ => 1 | _ => 0

private theorem runs_dadNonce_bound {c : _root_.Link.Calls.Config} {l : List _root_.Link.Calls.Ev}
    {q : _root_.Link.Calls.State}
    (hrun : Machines.Rfc.Runs (fun x => x = _root_.Link.Calls.State.initial c) (_root_.Link.Calls.Step c) l q) :
    DadNonceBound c q := by
  induction hrun with
  | nil h0 => subst h0; intro a v hv; simp [_root_.Link.Calls.State.initial] at hv
  | snoc _ hstep ih => exact step_dadNonce_bound ih hstep

theorem step_agree {c : _root_.Link.Calls.Config}
    {q₁ q₂ q₁' q₂' : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev}
    (h : StateAgree q₁ q₂)
    (hb1 : DadNonceBound c q₁) (hb2 : DadNonceBound c q₂)
    (h1 : _root_.Link.Calls.Step c q₁ e q₁')
    (h2 : _root_.Link.Calls.Step c q₂ e q₂') :
    StateAgree q₁' q₂' := by
  cases e with
  | station se =>
    replace h1 := LinkStep.station_iff.mp h1
    obtain ⟨arp₁, m₁, h1⟩ := h1
    have hs1 := h1.station
    have hm1 := h1.missed
    obtain rfl := h1.next
    replace h2 := LinkStep.station_iff.mp h2
    obtain ⟨arp₂, m₂, h2⟩ := h2
    have hs2 := h2.station
    have hm2 := h2.missed
    obtain rfl := h2.next
    have hst_eq : q₁.station c = q₂.station c := by simp [_root_.Link.Calls.State.station, h.addrs4_eq]
    rw [hst_eq, h.arp_eq] at hs1
    have harp := station_step_det hs1 hs2
    have hm : m₁ = m₂ := by
      cases se with
      | arp _ _ t _ _ | request t _ _ _ _ | flush t _ _ => exact h.missedAt_eq t hm1 hm2
      | bad _ _ | ip _ _ _ | arpBad _ _ _ | arpIgnored _ _ | reply _ _ | send _ _ | taken | forget _ _ =>
        rw [hm1, hm2, h.missedDeadline_eq]
    exact { h with arp_eq := harp, missedDeadline_eq := hm }
  | ipv6DisabledDrop _ _ =>
    replace h1 := LinkStep.ipv6DisabledDrop_iff.mp h1; obtain rfl := h1.next; replace h2 := LinkStep.ipv6DisabledDrop_iff.mp h2; obtain rfl := h2.next; exact h
  | tick t =>
    obtain ⟨-, m₁, hm1, rfl⟩ := h1; obtain ⟨-, m₂, hm2, rfl⟩ := h2
    exact { h with arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq],
                   missedDeadline_eq := h.missedAt_eq t hm1 hm2 }
  | arpResolutionFailed _ =>
    replace h1 := LinkStep.arpResolutionFailed_iff.mp h1
    obtain rfl := h1.next
    replace h2 := LinkStep.arpResolutionFailed_iff.mp h2
    obtain rfl := h2.next
    exact { h with owedUp_perm := h.owedUp_perm.append_right _ }
  | nd _ _ _ _ _ _ _ _ => exact step_agree_nd h h1 h2
  | na t s reply opts ip icmp r w =>
    replace h1 := LinkStep.na_iff.mp h1
    obtain ⟨pre₁, post₁, m₁, h1⟩ := h1
    have hna1 := h1.owed_split
    have hm1 := h1.missed
    obtain rfl := h1.next
    replace h2 := LinkStep.na_iff.mp h2
    obtain ⟨pre₂, post₂, m₂, h2⟩ := h2
    have hna2 := h2.owed_split
    have hm2 := h2.missed
    obtain rfl := h2.next
    exact { h with
            arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq]
            owedNa_perm := perm_remove_middle h.owedNa_perm hna1 hna2
            missedDeadline_eq := h.missedAt_eq t hm1 hm2 }
  | dropUnresolvedNa t s =>
    replace h1 := LinkStep.dropUnresolvedNa_iff.mp h1
    obtain ⟨pre₁, post₁, m₁, h1⟩ := h1
    have hna1 := h1.owed_split
    have hm1 := h1.missed
    obtain rfl := h1.next
    replace h2 := LinkStep.dropUnresolvedNa_iff.mp h2
    obtain ⟨pre₂, post₂, m₂, h2⟩ := h2
    have hna2 := h2.owed_split
    have hm2 := h2.missed
    obtain rfl := h2.next
    exact { h with
            arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq]
            owedNa_perm := perm_remove_middle h.owedNa_perm hna1 hna2
            missedDeadline_eq := h.missedAt_eq t hm1 hm2 }
  | expireUnresolvedAnycastNa t s =>
    replace h1 := LinkStep.expireUnresolvedAnycastNa_iff.mp h1
    obtain ⟨pre₁, post₁, m₁, h1⟩ := h1
    have hna1 := h1.owed_split
    have hm1 := h1.missed
    obtain rfl := h1.next
    replace h2 := LinkStep.expireUnresolvedAnycastNa_iff.mp h2
    obtain ⟨pre₂, post₂, m₂, h2⟩ := h2
    have hna2 := h2.owed_split
    have hm2 := h2.missed
    obtain rfl := h2.next
    exact { h with
            arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq]
            owedNa_perm := perm_remove_middle h.owedNa_perm hna1 hna2
            missedDeadline_eq := h.missedAt_eq t hm1 hm2 }
  | ns t target act _ _ _ _ _ =>
    replace h1 := LinkStep.ns_iff.mp h1
    obtain ⟨m₁, h1⟩ := h1
    have hm1 := h1.missed
    obtain rfl := h1.next
    replace h2 := LinkStep.ns_iff.mp h2
    obtain ⟨m₂, h2⟩ := h2
    have hm2 := h2.missed
    obtain rfl := h2.next
    exact { h with
            arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq]
            owedNs_perm := h.owedNs_perm.erase (target, act)
            nsTimes_eq := by funext x; dsimp only; rw [h.nsTimes_eq]
            sent_eq := by funext x; dsimp only; rw [h.sent_eq]
            since_eq := by funext x; dsimp only; rw [h.since_eq]
            missedDeadline_eq := h.missedAt_eq t hm1 hm2 }
  | nsUnsendable t target act =>
    replace h1 := LinkStep.nsUnsendable_iff.mp h1
    obtain ⟨m₁, h1⟩ := h1
    have hm1 := h1.missed
    obtain rfl := h1.next
    replace h2 := LinkStep.nsUnsendable_iff.mp h2
    obtain ⟨m₂, h2⟩ := h2
    have hm2 := h2.missed
    obtain rfl := h2.next
    exact { h with
            arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq]
            owedNs_perm := h.owedNs_perm.erase (target, act)
            sent_eq := by funext x; dsimp only; rw [h.sent_eq]
            since_eq := by funext x; dsimp only; rw [h.since_eq]
            missedDeadline_eq := h.missedAt_eq t hm1 hm2 }
  | dadNs t a opts _ _ _ _ =>
    replace h1 := LinkStep.dadNs_iff.mp h1
    obtain ⟨d₁, m₁, h1⟩ := h1
    have ht1 := h1.test_eq
    have ho1 := h1.enhanced_opts
    have hm1 := h1.missed
    obtain rfl := h1.next
    replace h2 := LinkStep.dadNs_iff.mp h2
    obtain ⟨d₂, m₂, h2⟩ := h2
    have ht2 := h2.test_eq
    have ho2 := h2.enhanced_opts
    have hm2 := h2.missed
    obtain rfl := h2.next
    rw [h.test_eq, ht2] at ht1; cases ht1
    have hdn_a : q₁.nd.dadNonce a = q₂.nd.dadNonce a := by
      by_cases hed : c.enhancedDad = true
      · have hopts := (ho1 hed).symm.trans (ho2 hed)
        cases hn1 : q₁.nd.dadNonce a with
        | none =>
          cases hn2 : q₂.nd.dadNonce a with
          | none => rfl
          | some v2 => rw [hn1, hn2] at hopts; cases hopts
        | some v1 =>
          cases hn2 : q₂.nd.dadNonce a with
          | none => rw [hn1, hn2] at hopts; cases hopts
          | some v2 =>
            rw [hn1, hn2] at hopts
            simp only [dadNonceOptions, List.cons.injEq, and_true] at hopts
            exact congrArg some (nonceRawOption_inj (hb1 a v1 hn1).2 (hb2 a v2 hn2).2 hopts)
      · cases hn1 : q₁.nd.dadNonce a with
        | some v1 => exact absurd (hb1 a v1 hn1).1 hed
        | none =>
          cases hn2 : q₂.nd.dadNonce a with
          | some v2 => exact absurd (hb2 a v2 hn2).1 hed
          | none => rfl
    exact { h with
            arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq]
            own_eq := by simp [_root_.Link.Calls.NdState.setTest, h.own_eq]
            dadTimes_eq := by funext x; dsimp only; rw [h.dadTimes_eq]
            dadRefused_eq := by funext x; dsimp only; rw [h.dadRefused_eq]
            missedDeadline_eq := h.missedAt_eq t hm1 hm2
            dadNonce_sent_eq := by
              intro o ho dx hst hsent
              simp only [_root_.Link.Calls.NdState.setTest, List.mem_map] at ho
              obtain ⟨o0, ho0, rfl⟩ := ho
              by_cases hoa : o0.address = a
              · simp only [hoa, ↓reduceIte] at hst ⊢
                cases hst0 : o0.status with
                | assigned _ => simp [hst0] at hst
                | tentative _ => exact hdn_a
              · simp only [hoa, ↓reduceIte] at hst ⊢
                exact h.dadNonce_sent_eq o0 ho0 dx hst hsent }
  | dadEnd t a =>
    replace h1 := LinkStep.dadEnd_iff.mp h1
    obtain ⟨d₁, n₁', m₁, h1⟩ := h1
    have he1 := h1.ends
    have hm1 := h1.missed
    obtain rfl := h1.next
    replace h2 := LinkStep.dadEnd_iff.mp h2
    obtain ⟨d₂, n₂', m₂, h2⟩ := h2
    have he2 := h2.ends
    have hm2 := h2.missed
    obtain rfl := h2.next
    have hdis_eq : n₁'.ipv6Disabled = n₂'.ipv6Disabled := by
      obtain ⟨own₁', rep₁, ⟨d₁', -, hrep₁, -⟩, hn₁'⟩ := he1
      obtain ⟨own₂', rep₂, ⟨d₂', -, hrep₂, -⟩, hn₂'⟩ := he2
      simp only [DadVerdict.report, Option.toList_some] at hrep₁ hrep₂
      rw [hn₁', hn₂']; simp [hrep₁, hrep₂, h.ipv6Disabled_eq]
    have hnd := ends_agree h he1 he2 hdis_eq (fun hc => by cases hc)
    exact { hnd with
            arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq]
            dadFinished_eq := by dsimp only; rw [hnd.dadFinished_eq]
            missedDeadline_eq := by dsimp only; rw [hnd.missedDeadline_eq, h.missedAt_eq t hm1 hm2] }
  | rs t _ _ _ _ _ =>
    replace h1 := LinkStep.rs_iff.mp h1
    obtain ⟨m₁, h1⟩ := h1
    have hm1 := h1.missed
    obtain rfl := h1.next
    replace h2 := LinkStep.rs_iff.mp h2
    obtain ⟨m₂, h2⟩ := h2
    have hm2 := h2.missed
    obtain rfl := h2.next
    exact { h with
            arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq]
            rs_eq := by dsimp only; rw [h.rs_eq]
            missedDeadline_eq := h.missedAt_eq t hm1 hm2 }
  | nud t a ev =>
    replace h1 := LinkStep.nud_iff.mp h1
    obtain ⟨m₁, h1⟩ := h1
    have hm1 := h1.missed
    obtain rfl := h1.next
    replace h2 := LinkStep.nud_iff.mp h2
    obtain ⟨m₂, h2⟩ := h2
    have hm2 := h2.missed
    obtain rfl := h2.next
    have hn := h.applyNud_agree c.resolutionOwedUp c.unreachableMs t a ev
    exact { hn with
            arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq]
            missedDeadline_eq := h.missedAt_eq t hm1 hm2 }
  | resolve t a =>
    replace h1 := LinkStep.resolve_iff.mp h1
    obtain ⟨m₁, h1⟩ := h1
    have hm1 := h1.missed
    obtain rfl := h1.next
    replace h2 := LinkStep.resolve_iff.mp h2
    obtain ⟨m₂, h2⟩ := h2
    have hm2 := h2.missed
    obtain rfl := h2.next
    have hact := (h.setEntry_agree t a (nudStep none (.send (q₂.nd.routers a).isSome)).1 false).act_agree a (nudStep none (.send (q₂.nd.routers a).isSome)).2
    rw [h.routers_eq]
    exact { hact with
            arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq]
            missedDeadline_eq := h.missedAt_eq t hm1 hm2 }
  | send6 t f hop r w => exact step_agree_send6 h h1 h2
  | collect t a =>
    replace h1 := LinkStep.collect_iff.mp h1
    obtain ⟨_, m₁, h1⟩ := h1
    have hm1 := h1.missed
    obtain rfl := h1.next
    replace h2 := LinkStep.collect_iff.mp h2
    obtain ⟨_, m₂, h2⟩ := h2
    have hm2 := h2.missed
    obtain rfl := h2.next
    have hse := h.setEntry_agree t a none false
    exact { hse with arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq],
                     missedDeadline_eq := h.missedAt_eq t hm1 hm2 }
  | evict t cl a =>
    replace h1 := LinkStep.evict_iff.mp h1
    obtain ⟨m₁, h1⟩ := h1
    replace h2 := LinkStep.evict_iff.mp h2
    obtain ⟨m₂, h2⟩ := h2
    have hse := h.setEntry_agree t a none false
    have hmd := h.missedAt_eq t h1.missed h2.missed
    have hb1 := h1.body
    have hb2 := h2.body
    cases cl with
    | peer =>
      obtain ⟨_, _, _, _, _, rfl⟩ := hb1
      obtain ⟨_, _, _, _, _, rfl⟩ := hb2
      exact { hse with arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq], missedDeadline_eq := hmd }
    | send =>
      rcases hb1 with ⟨e1, hc1, hst1, _, _, rfl⟩ | ⟨e1, hc1, hinc1, _, rfl⟩ <;>
        rcases hb2 with ⟨e2, hc2, hst2, _, _, rfl⟩ | ⟨e2, hc2, hinc2, _, rfl⟩
      · exact { hse with arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq], missedDeadline_eq := hmd }
      · rw [h.cache_eq] at hc1; rw [hc1, Option.some.injEq] at hc2; subst hc2; rw [hst1] at hinc2; cases hinc2
      · rw [h.cache_eq] at hc1; rw [hc1, Option.some.injEq] at hc2; subst hc2; rw [hinc1] at hst2; cases hst2
      · exact { hse with arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq],
                         owedUp_perm := by dsimp only; exact h.owedUp_perm.append_right _,
                         missedDeadline_eq := hmd }
    | router =>
      rcases hb1 with ⟨e1, hc1, hinc1, _, rfl⟩ | ⟨e1, hc1, hne1, rfl⟩ | ⟨hc1, _, rfl⟩ <;>
        rcases hb2 with ⟨e2, hc2, hinc2, _, rfl⟩ | ⟨e2, hc2, hne2, rfl⟩ | ⟨hc2, _, rfl⟩
      · exact { hse with arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq],
                         owedUp_perm := by dsimp only; exact h.owedUp_perm.append_right _,
                         missedDeadline_eq := hmd }
      · rw [h.cache_eq] at hc1; rw [hc1, Option.some.injEq] at hc2; subst hc2
        rcases hne2 with h' | h' | h' | h' <;> rw [hinc1] at h' <;> cases h'
      · rw [h.cache_eq] at hc1; rw [hc1] at hc2; cases hc2
      · rw [h.cache_eq] at hc1; rw [hc1, Option.some.injEq] at hc2; subst hc2
        rcases hne1 with h' | h' | h' | h' <;> rw [hinc2] at h' <;> cases h'
      · exact { hse with arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq], missedDeadline_eq := hmd }
      · rw [h.cache_eq] at hc1; rw [hc1] at hc2; cases hc2
      · rw [h.cache_eq] at hc1; rw [hc1] at hc2; cases hc2
      · rw [h.cache_eq] at hc1; rw [hc1] at hc2; cases hc2
      · exact { h with arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq], missedDeadline_eq := hmd }
  | retargetNa t s mac =>
    replace h1 := LinkStep.retargetNa_iff.mp h1
    obtain ⟨pre1, post1, m₁, h1⟩ := h1
    replace h2 := LinkStep.retargetNa_iff.mp h2
    obtain ⟨pre2, post2, m₂, h2⟩ := h2
    have hmd := h.missedAt_eq t h1.missed h2.missed
    have hs1 := h1.owed_split
    have hs2 := h2.owed_split
    obtain rfl := h1.next
    obtain rfl := h2.next
    have hperm : (pre1 ++ { s with replyMac := some mac } :: post1).Perm
        (pre2 ++ { s with replyMac := some mac } :: post2) := by
      have hp1 : (s :: (pre1 ++ post1)).Perm (s :: (pre2 ++ post2)) := by
        have ha : (s :: (pre1 ++ post1)).Perm (pre1 ++ s :: post1) := List.perm_middle.symm
        have hb : (pre2 ++ s :: post2).Perm (s :: (pre2 ++ post2)) := List.perm_middle
        have hmid : (pre1 ++ s :: post1).Perm (pre2 ++ s :: post2) := by
          rw [← hs1, ← hs2]; exact h.owedNa_perm
        exact ha.trans (hmid.trans hb)
      have hpp := (List.perm_cons s).mp hp1
      exact List.perm_middle.trans (((List.perm_cons _).mpr hpp).trans List.perm_middle.symm)
    exact { h with arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq],
                   owedNa_perm := hperm,
                   missedDeadline_eq := hmd }
  | collectDest d =>
    subst h1; subst h2
    exact { h with dest_eq := by dsimp only; rw [h.dest_eq] }
  | collectRouter t a =>
    replace h1 := LinkStep.collectRouter_iff.mp h1
    obtain ⟨m₁, h1⟩ := h1
    have hm1 := h1.missed
    obtain rfl := h1.next
    replace h2 := LinkStep.collectRouter_iff.mp h2
    obtain ⟨m₂, h2⟩ := h2
    have hm2 := h2.missed
    obtain rfl := h2.next
    exact { h with
            arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq]
            routers_eq := by funext x; dsimp only; rw [h.routers_eq]
            dest_eq := by dsimp only; rw [h.dest_eq]
            missedDeadline_eq := h.missedAt_eq t hm1 hm2 }
  | routerExpires t a =>
    replace h1 := LinkStep.routerExpires_iff.mp h1
    obtain ⟨_, m₁, h1⟩ := h1
    have hm1 := h1.missed
    obtain rfl := h1.next
    replace h2 := LinkStep.routerExpires_iff.mp h2
    obtain ⟨_, m₂, h2⟩ := h2
    have hm2 := h2.missed
    obtain rfl := h2.next
    exact { h with
            arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq]
            routers_eq := by funext x; dsimp only; rw [h.routers_eq]
            dest_eq := by dsimp only; rw [h.dest_eq]
            missedDeadline_eq := h.missedAt_eq t hm1 hm2 }
  | age t own' reports =>
    replace h1 := LinkStep.age_iff.mp h1
    obtain ⟨m₁, h1⟩ := h1
    have haged1 := h1.ages
    have hm1 := h1.missed
    obtain rfl := h1.next
    replace h2 := LinkStep.age_iff.mp h2
    obtain ⟨m₂, h2⟩ := h2
    have hm2 := h2.missed
    obtain rfl := h2.next
    exact { h with
            arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq]
            own_eq := rfl
            owedNa_perm := by simp only [_root_.Link.Calls.filterAssignedNa]; exact h.owedNa_perm.filter _
            owedUp_perm := _root_.Link.Calls.pushOwedUp_perm h.owedUp_perm
            missedDeadline_eq := h.missedAt_eq t hm1 hm2
            dadNonce_sent_eq := by
              intro o ho dx hst hsent
              rw [haged1.1, List.mem_filterMap] at ho
              obtain ⟨o0, ho0, hage⟩ := ho
              have ho_eq : o0 = o := by
                unfold age at hage
                cases has : addressState t o0.validUntil o0.preferredUntil with
                | invalid => simp [has] at hage
                | preferred =>
                  cases hst0 : o0.status with
                  | tentative _ => simp [has, hst0] at hage; exact hage
                  | assigned dep =>
                    cases dep
                    · simp [has, hst0] at hage; rw [← hage, hst0] at hst; cases hst
                    · simp [has, hst0] at hage; rw [← hage] at hst; cases hst
                | deprecated =>
                  cases hst0 : o0.status with
                  | tentative _ => simp [has, hst0] at hage; exact hage
                  | assigned dep =>
                    cases dep
                    · simp [has, hst0] at hage; rw [← hage] at hst; cases hst
                    · simp [has, hst0] at hage; rw [← hage, hst0] at hst; cases hst
              subst ho_eq
              exact h.dadNonce_sent_eq o0 ho0 dx hst hsent }
  | address4 rq =>
    cases rq with
    | install a =>
      subst h1; subst h2
      simp only [h.addrs4_eq]
      split
      · exact { h with addrs4_eq := rfl }
      · exact h
    | withdraw a =>
      subst h1; subst h2
      exact { h with addrs4_eq := by dsimp only; rw [h.addrs4_eq] }
  | request t rq own' reports =>
    obtain ⟨-, m₁, hm1, h1'⟩ := h1
    obtain ⟨-, m₂, hm2, h2'⟩ := h2
    have hmeq := h.missedAt_eq t hm1 hm2
    rcases h1' with ⟨hc1, -, -, rfl⟩ | ⟨hall1, hc1, nonce₁, _, _, rfl⟩
    · rcases h2' with ⟨-, -, -, rfl⟩ | ⟨-, hc2, _, _, _, rfl⟩
      · exact { h with arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq],
                       missedDeadline_eq := hmeq }
      · exfalso
        cases rq with
        | withdraw _ => exact hc1.elim
        | install a _ pref val =>
          rcases hc1 with hdis | hinv | ⟨hsf, hpv⟩ | ⟨hcap, hno, hnd⟩
          · rw [h.ipv6Disabled_eq, hc2.1] at hdis; cases hdis
          · exact hinv hc2.2.1
          · rcases hc2.2.2.1 with hst | ⟨hp, hv⟩
            · rw [hsf] at hst; cases hst
            · rcases hpv with hp' | hv'
              · cases pref <;> simp at hp hp'
              · cases val <;> simp at hv hv'
          · rw [← h.own_eq, ← h.dups_eq] at hc2
            rcases hc2.2.2.2 with hf | ho | hd
            · rw [hcap] at hf; cases hf
            · simp [ho] at hno
            · simp [hd] at hnd
    · rcases h2' with ⟨hc2, -, -, rfl⟩ | ⟨-, -, nonce₂, _, _, rfl⟩
      · exfalso
        cases rq with
        | withdraw _ => exact hc2.elim
        | install a _ pref val =>
          rcases hc2 with hdis | hinv | ⟨hsf, hpv⟩ | ⟨hcap, hno, hnd⟩
          · rw [← h.ipv6Disabled_eq, hc1.1] at hdis; cases hdis
          · exact hinv hc1.2.1
          · rcases hc1.2.2.1 with hst | ⟨hp, hv⟩
            · rw [hsf] at hst; cases hst
            · rcases hpv with hp' | hv'
              · cases pref <;> simp at hp hp'
              · cases val <;> simp at hv hv'
          · rw [h.own_eq, h.dups_eq] at hc1
            rcases hc1.2.2.2 with hf | ho | hd
            · rw [hcap] at hf; cases hf
            · simp [ho] at hno
            · simp [hd] at hnd
      · exact { h with
                arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq]
                dups_eq := by cases rq <;> simp [h.dups_eq]
                own_eq := rfl
                owedNa_perm := by
                  simp only [_root_.Link.Calls.filterAssignedNa]
                  cases rq with
                  | install a anycast _ _ =>
                    simp only [h.own_eq]
                    exact (h.owedNa_perm.filter _).filter _
                  | withdraw _ => exact h.owedNa_perm.filter _
                owedUp_perm := by
                  dsimp only
                  rw [h.owedUp_perm.length_eq]
                  split
                  · exact h.owedUp_perm
                  · exact h.owedUp_perm.append_right _
                started_eq := by cases rq <;> (funext x; simp [h.started_eq])
                dadTimes_eq := by cases rq <;> (funext x; simp [h.dadTimes_eq])
                dadRefused_eq := by cases rq <;> (funext x; simp [h.dadRefused_eq])
                enabled_eq := by cases rq <;> simp [h.enabled_eq]
                missedDeadline_eq := hmeq
                dadNonce_sent_eq := by
                  intro o ho dx hst hsent
                  cases rq with
                  | install a anycast pref val =>
                    dsimp only
                    rcases hall1 with ⟨addr, haddr, -, -, -, hdad⟩ | ⟨hnv, -, -⟩
                    · by_cases hoa : o.address.toList = a
                      · exfalso
                        have hEq : o.address = addr := Vector.ext fun i hi => by
                          have := congrArg (·[i]?) (hoa.trans haddr.symm)
                          simpa [hi] using this
                        split_ifs at hdad <;>
                          (rw [hdad.1, List.mem_append] at ho
                           rcases ho with ho_w | ho_s
                           · have hne : o.address ≠ addr := by simpa [without] using (List.mem_filter.mp ho_w).2
                             exact hne hEq
                           · simp only [List.mem_singleton] at ho_s; subst ho_s
                             simp at hst; try (subst hst; exact hsent rfl))
                      · simp only [hoa, ↓reduceIte]
                        split_ifs at hdad <;>
                          (rw [hdad.1, List.mem_append] at ho
                           rcases ho with ho_w | ho_s
                           · exact h.dadNonce_sent_eq o (List.mem_filter.mp ho_w).1 dx hst hsent
                           · simp only [List.mem_singleton] at ho_s; subst ho_s
                             exact absurd haddr hoa)
                    · exact absurd hc1.2.1 hnv
                  | withdraw a =>
                    dsimp only
                    by_cases hoa : o.address.toList = a
                    · simp [hoa]
                    · simp only [hoa, ↓reduceIte]
                      rcases hall1 with ⟨addr, _, hwo, -⟩ | ⟨-, hwo, -⟩
                      · rw [hwo, without, List.mem_filter] at ho
                        exact h.dadNonce_sent_eq o ho.1 dx hst hsent
                      · rw [hwo] at ho
                        exact h.dadNonce_sent_eq o ho dx hst hsent }
  | confirm t cf =>
    obtain ⟨-, m₁, hm1, hrest1⟩ := h1
    obtain ⟨-, m₂, hm2, hrest2⟩ := h2
    have hm := h.missedAt_eq t hm1 hm2
    rcases hrest1 with ⟨a₁, ha1, rfl⟩ | ⟨hno1, rfl⟩
    · rcases hrest2 with ⟨a₂, ha2, rfl⟩ | ⟨hno2, rfl⟩
      · have ha : a₁ = a₂ := by
          apply Vector.ext; intro j hj
          have := congrArg (fun l => l[j]?) (ha1.trans ha2.symm)
          simpa [Vector.getElem?_toList, hj] using this
        subst ha
        have hact := (h.setEntry_agree t a₁ (nudStep (q₂.nd.cache a₁) (Confirm.event cf)).1
            ((nudStep (q₂.nd.cache a₁) (Confirm.event cf)).1.any (·.reach == .reachable))).act_agree a₁
            (nudStep (q₂.nd.cache a₁) (Confirm.event cf)).2
        rw [h.cache_eq]
        exact { hact with arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq],
                          missedDeadline_eq := hm }
      · exact absurd ⟨a₁, ha1⟩ hno2
    · rcases hrest2 with ⟨a₂, ha2, rfl⟩ | ⟨-, rfl⟩
      · exact absurd ⟨a₂, ha2⟩ hno1
      · exact { h with arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq],
                       missedDeadline_eq := hm }
  | queryReport _ _ | queryParameters _ | sendRefused _ _ _ =>
    obtain ⟨-, rfl⟩ := h1; obtain ⟨-, rfl⟩ := h2; exact h
  | deviceRefusedSend _ _ _ =>
    subst h1; subst h2; exact h
  | deviceRefusedOwn _ dropped =>
    change _root_.Link.Calls.StepOwn c q₁ dropped q₁' at h1
    change _root_.Link.Calls.StepOwn c q₂ dropped q₂' at h2
    cases dropped with
    | dadNs t a =>
      replace h1 := LinkStepOwn.dadNs_iff.mp h1
      obtain ⟨d₁, m₁, h1⟩ := h1
      have hm1 := h1.missed
      obtain rfl := h1.next
      replace h2 := LinkStepOwn.dadNs_iff.mp h2
      obtain ⟨d₂, m₂, h2⟩ := h2
      have hm2 := h2.missed
      obtain rfl := h2.next
      exact { h with
              arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq]
              dadRefused_eq := by simp [h.dadRefused_eq]
              missedDeadline_eq := h.missedAt_eq t hm1 hm2 }
    | keep => rw [_root_.Link.Calls.stepOwn_iff_step _ _ _ _ (fun _ _ h => by cases h)] at h1 h2; subst h1; subst h2; exact h
    | reply _ _ | request _ _ _ _ _ | na _ _ _ _ _ _ _ _
    | ns _ _ _ _ _ _ _ _ | rs _ _ _ _ _ _ =>
      rw [_root_.Link.Calls.stepOwn_iff_step _ _ _ _ (fun _ _ h => by cases h)] at h1 h2
      exact step_agree h hb1 hb2 h1 h2
  | up u =>
    obtain ⟨pre₁, post₁, hu1, rfl⟩ := h1
    obtain ⟨pre₂, post₂, hu2, rfl⟩ := h2
    exact { h with owedUp_perm := perm_remove_middle h.owedUp_perm hu1 hu2 }
  | bareIpIn _ _ | bareIpOut _ =>
    obtain ⟨-, rfl, -⟩ := h1; obtain ⟨-, rfl, -⟩ := h2; exact h
termination_by match e with | .deviceRefusedOwn _ _ => 1 | _ => 0

theorem runs_agree {c : _root_.Link.Calls.Config} {l : List _root_.Link.Calls.Ev}
    {q₁ q₂ : _root_.Link.Calls.State}
    (h1 : Machines.Rfc.Runs (fun x => x = _root_.Link.Calls.State.initial c) (_root_.Link.Calls.Step c) l q₁)
    (h2 : Machines.Rfc.Runs (fun x => x = _root_.Link.Calls.State.initial c) (_root_.Link.Calls.Step c) l q₂) :
    StateAgree q₁ q₂ := by
  induction l using List.reverseRecOn generalizing q₁ q₂ with
  | nil =>
    have e1 := runs_nil_eq h1
    have e2 := runs_nil_eq h2
    rw [e1, e2]; exact .refl _
  | append_singleton xs x ih =>
    generalize hl1 : xs ++ [x] = l1 at h1
    cases h1 with
    | nil _ => simp at hl1
    | snoc r1 s1 =>
      rename_i log1 p1 e1
      have hlog1 := List.append_inj_left' hl1 rfl
      have he1 : x = e1 := by have := List.append_inj_right' hl1 rfl; simpa using this
      subst hlog1; subst he1
      generalize hl2 : xs ++ [x] = l2 at h2
      cases h2 with
      | nil _ => simp at hl2
      | snoc r2 s2 =>
        rename_i log2 p2 e2
        have hlog2 := List.append_inj_left' hl2 rfl
        have he2 : x = e2 := by have := List.append_inj_right' hl2 rfl; simpa using this
        subst hlog2; subst he2
        exact step_agree (ih r1 r2) (runs_dadNonce_bound r1) (runs_dadNonce_bound r2) s1 s2

theorem runs_split_append {Q E : Type} {init : Q → Prop} {step : Q → E → Q → Prop}
    {l₁ l₂ : List E} {q' : Q}
    (h : Machines.Rfc.Runs init step (l₁ ++ l₂) q') :
    ∃ q, Machines.Rfc.Runs init step l₁ q ∧ Machines.Rfc.Runs (fun x => x = q) step l₂ q' := by
  induction l₂ using List.reverseRecOn generalizing q' with
  | nil =>
    simp only [List.append_nil] at h
    exact ⟨q', h, .nil rfl⟩
  | append_singleton xs x ih =>
    rw [← List.append_assoc] at h
    generalize hl : (l₁ ++ xs) ++ [x] = l at h
    cases h with
    | nil _ => simp at hl
    | snoc r s =>
      rename_i log p e
      have hlog := List.append_inj_left' hl rfl
      have he : x = e := by have := List.append_inj_right' hl rfl; simpa using this
      subst hlog; subst he
      obtain ⟨q, hr1, hr2⟩ := ih r
      exact ⟨q, hr1, .snoc hr2 s⟩

theorem step_clock_eq {c : _root_.Link.Calls.Config}
    {q q' : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev}
    (h : _root_.Link.Calls.Step c q e q') :
    q'.arp.clock = match (_root_.Link.Calls.rfc c).time e with
      | none => q.arp.clock
      | some t => t := by
  simp only [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps]
  cases e with
  | station se =>
    replace h := LinkStep.station_iff.mp h
    obtain ⟨arp', _, h⟩ := h
    have hs := h.station
    obtain rfl := h.next
    cases se with
    | bad _ _ => rw [hs.2]
    | ip _ _ _ => rw [hs.2.2.2]
    | arp _ _ t _ _ => rw [(LinkStationStep.arp_iff.mp hs).next]
    | arpBad _ _ _ => rw [hs.2.2.2]
    | arpIgnored _ _ => rw [hs.2.2.2]
    | reply _ _ => replace hs := LinkStationStep.reply_iff.mp hs; obtain ⟨_, _, hs⟩ := hs; obtain rfl := hs.next; rfl
    | request t _ _ _ _ => rw [(LinkStationStep.request_iff.mp hs).next]
    | send _ _ => rw [hs.2]
    | flush t _ _ => rw [hs.2.2.2]
    | taken => rw [hs]
    | forget _ _ => obtain ⟨-, next⟩ := hs; rw [next]
  | ipv6DisabledDrop _ _ => replace h := LinkStep.ipv6DisabledDrop_iff.mp h; obtain rfl := h.next; rfl
  | tick t => obtain ⟨-, -, -, rfl⟩ := h; rfl
  | arpResolutionFailed _ => replace h := LinkStep.arpResolutionFailed_iff.mp h; obtain rfl := h.next; rfl
  | nd _ _ t _ _ out _ _ =>
    replace h := LinkStep.nd_iff.mp h
    obtain ⟨_, h⟩ := h
    have hrest := h.outcome
    cases out with
    | discard => obtain rfl := h.discard_next; rfl
    | accept _ _ => obtain ⟨_, -, -, rfl⟩ := hrest; rfl
    | routerRedirect => cases hrest
  | na t _ _ _ _ _ _ _ => replace h := LinkStep.na_iff.mp h; obtain ⟨_, _, _, h⟩ := h; obtain rfl := h.next; rfl
  | dropUnresolvedNa t _ => replace h := LinkStep.dropUnresolvedNa_iff.mp h; obtain ⟨_, _, _, h⟩ := h; obtain rfl := h.next; rfl
  | expireUnresolvedAnycastNa t _ => replace h := LinkStep.expireUnresolvedAnycastNa_iff.mp h; obtain ⟨_, _, _, h⟩ := h; obtain rfl := h.next; rfl
  | ns t _ _ _ _ _ _ _ => replace h := LinkStep.ns_iff.mp h; obtain ⟨_, h⟩ := h; obtain rfl := h.next; rfl
  | nsUnsendable t _ _ => replace h := LinkStep.nsUnsendable_iff.mp h; obtain ⟨_, h⟩ := h; obtain rfl := h.next; rfl
  | dadNs t _ _ _ _ _ _ => replace h := LinkStep.dadNs_iff.mp h; obtain ⟨_, _, h⟩ := h; obtain rfl := h.next; rfl
  | dadEnd t _ => replace h := LinkStep.dadEnd_iff.mp h; obtain ⟨_, _, _, h⟩ := h; obtain rfl := h.next; rfl
  | rs t _ _ _ _ _ => replace h := LinkStep.rs_iff.mp h; obtain ⟨_, h⟩ := h; obtain rfl := h.next; rfl
  | nud t _ _ => replace h := LinkStep.nud_iff.mp h; obtain ⟨_, h⟩ := h; obtain rfl := h.next; rfl
  | resolve t _ => replace h := LinkStep.resolve_iff.mp h; obtain ⟨_, h⟩ := h; obtain rfl := h.next; rfl
  | send6 t _ hop _ _ =>
    replace h := LinkStep.send6_iff.mp h
    obtain ⟨_, h⟩ := h
    have hrest := h.next
    dsimp only at hrest
    by_cases hmc : isMulticast hop = true
    · simp only [hmc, ↓reduceIte] at hrest; subst hrest; split <;> rfl
    · simp only [hmc, Bool.false_eq_true, ↓reduceIte] at hrest
      obtain ⟨_, _, -, -, -, -, rfl⟩ := hrest; split <;> rfl
  | collect t _ => replace h := LinkStep.collect_iff.mp h; obtain ⟨_, _, h⟩ := h; obtain rfl := h.next; rfl
  | evict t _ _ =>
    obtain ⟨_, read⟩ := LinkStep.evict_iff.mp h
    exact read.frame.1
  | retargetNa t _ _ => replace h := LinkStep.retargetNa_iff.mp h; obtain ⟨_, _, _, h⟩ := h; obtain rfl := h.next; rfl
  | collectDest _ => subst h; rfl
  | collectRouter t _ => replace h := LinkStep.collectRouter_iff.mp h; obtain ⟨_, h⟩ := h; obtain rfl := h.next; rfl
  | routerExpires t _ => replace h := LinkStep.routerExpires_iff.mp h; obtain ⟨_, _, h⟩ := h; obtain rfl := h.next; rfl
  | age t _ _ => replace h := LinkStep.age_iff.mp h; obtain ⟨_, h⟩ := h; obtain rfl := h.next; rfl
  | address4 rq =>
    cases rq with
    | install _ => subst h; split <;> rfl
    | withdraw _ => subst h; rfl
  | request t _ _ _ =>
    obtain ⟨-, _, -, hrest⟩ := h
    rcases hrest with ⟨-, -, -, rfl⟩ | ⟨-, -, -, -, -, rfl⟩ <;> rfl
  | confirm t _ =>
    obtain ⟨-, _, -, hrest⟩ := h
    rcases hrest with ⟨_, -, rfl⟩ | ⟨-, rfl⟩ <;> rfl
  | queryReport _ _ | queryParameters _ | sendRefused _ _ _ => obtain ⟨-, rfl⟩ := h; rfl
  | deviceRefusedSend _ _ _ => subst h; rfl
  | deviceRefusedOwn _ dropped =>
    change _root_.Link.Calls.StepOwn c q dropped q' at h
    change q'.arp.clock = match dropped.time with | none => q.arp.clock | some t => t
    cases dropped with
    | dadNs t a =>
      replace h := LinkStepOwn.dadNs_iff.mp h; obtain ⟨d, m, h⟩ := h; obtain rfl := h.next; rfl
    | keep =>
      rw [_root_.Link.Calls.stepOwn_iff_step _ _ _ _ (fun _ _ h => by cases h)] at h; subst h; rfl
    | reply _ _ | request _ _ _ _ _ | na _ _ _ _ _ _ _ _
    | ns _ _ _ _ _ _ _ _ | rs _ _ _ _ _ _ =>
      rw [_root_.Link.Calls.stepOwn_iff_step _ _ _ _ (fun _ _ h => by cases h)] at h
      rw [_root_.Link.Calls.ownRefused_time_eq c _ (fun _ _ h => by cases h)]
      exact step_clock_eq h
  | up _ => obtain ⟨_, _, -, rfl⟩ := h; rfl
  | bareIpIn _ _ | bareIpOut _ => obtain ⟨-, rfl, -⟩ := h; rfl
termination_by match e with | .deviceRefusedOwn _ _ => 1 | _ => 0

theorem latest_append_singleton {E B U W D : Type} (r : Machines.Rfc E B U W D)
    (l : List E) (e : E) :
    r.latest (l ++ [e]) = max (r.latest l) ((r.time e).getD 0) := by
  induction l with
  | nil => simp [Machines.Rfc.latest]
  | cons x xs ih =>
    simp only [List.cons_append, Machines.Rfc.latest, ih]
    omega

theorem runs_clock_le_latest {c : _root_.Link.Calls.Config} {l : List _root_.Link.Calls.Ev}
    {q : _root_.Link.Calls.State}
    (h : Machines.Rfc.Runs (fun x => x = _root_.Link.Calls.State.initial c) (_root_.Link.Calls.Step c) l q) :
    q.arp.clock ≤ (_root_.Link.Calls.rfc c).latest l := by
  induction h with
  | nil h0 => subst h0; simp [_root_.Link.Calls.State.initial, Machines.Rfc.latest]
  | @snoc log p q' e _ hstep ih =>
    rw [latest_append_singleton, step_clock_eq hstep]
    cases (_root_.Link.Calls.rfc c).time e with
    | none => simp only [Option.getD_none]; omega
    | some t => simp only [Option.getD_some]; omega

theorem missedDeadline_not_recoverable {c : _root_.Link.Calls.Config}
    {l : List _root_.Link.Calls.Ev} {q : _root_.Link.Calls.State}
    (hrun : Machines.Rfc.Runs (fun x => x = _root_.Link.Calls.State.initial c) (_root_.Link.Calls.Step c) l q)
    (hm : q.nd.missedDeadline = true) :
    ∀ t, ¬ (_root_.Link.Calls.rfc c).Recoverable l t := by
  rintro t ⟨ext, -, -, q_fin, hrun_all, hdone⟩
  obtain ⟨q₁, hrun₁, hrun_ext⟩ := runs_split_append hrun_all
  have hag := runs_agree hrun hrun₁
  have hm₁ : q₁.nd.missedDeadline = true := by rw [← hag.missedDeadline_eq]; exact hm
  exact missedDeadline_not_finishable hm₁ ext q_fin hrun_ext hdone

theorem overdue_not_recoverable {c : _root_.Link.Calls.Config}
    {l : List _root_.Link.Calls.Ev} {q : _root_.Link.Calls.State} {t : Nat}
    (hrun : Machines.Rfc.Runs (fun x => x = _root_.Link.Calls.State.initial c) (_root_.Link.Calls.Step c) l q)
    (hod : q.nd.Overdue c t) :
    ¬ (_root_.Link.Calls.rfc c).Recoverable l t := by
  rintro ⟨ext, hown, hfrom, q_fin, hrun_all, hdone⟩
  obtain ⟨q₁, hrun₁, hrun_ext⟩ := runs_split_append hrun_all
  have hag := runs_agree hrun hrun₁
  have hod₁ : q₁.nd.Overdue c t := (hag.overdue_iff t).mp hod
  exact overdue_not_finishable hod₁ ext q_fin hrun_ext hown hfrom hdone

theorem dropped_not_recoverable {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {l : List _root_.Link.Calls.Ev} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q)
    (hrun : Machines.Rfc.Runs (fun x => x = _root_.Link.Calls.State.initial c) (_root_.Link.Calls.Step c) l q)
    {dropped live : List _root_.Link.Calls.Solicited}
    (hperm : q.nd.owedNa.Perm (dropped ++ live))
    (hdrop : ∀ x ∈ dropped, q.nd.missedDeadline = true ∨
      ((q.nd.own.any fun o => o.address == x.target && o.anycast) = true ∧
        (isUnspecified x.ip.src = true ∨
          (q.nd.cache x.ip.src).any (·.reach != .incomplete) = true) ∧
        x.received + 1000 < s.now.val))
    {x : _root_.Link.Calls.Solicited} (hx : x ∈ dropped) :
    ∀ t, s.now.val ≤ t → ¬ (_root_.Link.Calls.rfc c).Recoverable l t := by
  intro t ht ⟨ext, hown, hfrom, q_fin, hrun_all, hdone⟩
  obtain ⟨q₁, hrun₁, hrun_ext⟩ := runs_split_append hrun_all
  have hag := runs_agree hrun hrun₁
  rcases hdrop x hx with hm | ⟨hany, hready, hlt⟩
  · have hm₁ : q₁.nd.missedDeadline = true := by rw [← hag.missedDeadline_eq]; exact hm
    exact missedDeadline_not_finishable hm₁ ext q_fin hrun_ext hdone
  · have hod : q.nd.Overdue c t := by
      refine ⟨inv.ipv6_enabled, Or.inr (Or.inr (Or.inr (Or.inl ⟨x, ?_, hany, hready, ?_⟩)))⟩
      · exact hperm.mem_iff.mpr (List.mem_append_left live hx)
      · have hmax : maxAnycastDelayTime = 1000 := rfl
        omega
    exact overdue_not_finishable ((hag.overdue_iff t).mp hod) ext q_fin hrun_ext hown hfrom hdone

end LinkLayerProgress
