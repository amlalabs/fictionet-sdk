import LinkLayer.Inv.State.NewTick.Step
import LinkLayer.Lemmas.Progress.Agree
import LinkLayer.Record.Clause.Calls
import LinkLayer.Record.Clause.Own
import LinkLayer.Top.Form.Rule

/-! # Two runs of the form over one log agree -/

open Aeneas Aeneas.Std Result
open LinkLayerState LinkDriven
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerForm

theorem linkStep_dadNonce_bound {c : _root_.Link.Calls.Config}
    {q q' : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev}
    (hb : LinkLayerProgress.DadNonceBound c q) (hstep : _root_.Link.Calls.Step c q e q') :
    LinkLayerProgress.DadNonceBound c q' := by
  cases e with
  | station _ => obtain ⟨_, _, _, _, rfl, _, _⟩ := hstep; exact hb
  | ipv6DisabledDrop _ _ =>
    replace hstep := LinkStep.ipv6DisabledDrop_iff.mp hstep; obtain rfl := hstep.next; exact hb
  | tick _ => obtain ⟨_, _, _, rfl⟩ := hstep; exact hb
  | deferred _ => obtain ⟨_, _, _, _, _, rfl⟩ := hstep; exact hb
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
          obtain ⟨_, rfl⟩ := hacc; exact observeNonce _ _ _
        case ra hop managed other lifetime reachable retrans =>
          obtain ⟨_, _, _, _, _, hbranch⟩ := hacc
          rcases hbranch with ⟨_, _, _, _, hn⟩ | ⟨_, _, hn⟩ <;>
            (obtain ⟨_, _, rfl⟩ := _root_.Link.Calls.NdState.eq_of_tellIf hn; exact observeNonce _ _ _)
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
            rw [ht] at hacc; dsimp only at hacc
            by_cases assigned : q.nd.assigned target = true
            · rw [ite_eq_left assigned] at hacc; rw [hacc]
            · rw [ite_eq_right assigned] at hacc
              obtain ⟨_, _, hacc⟩ := _root_.Link.Calls.NdState.eq_of_ifRoutersChanged hacc
              rw [hacc]; rfl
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
  | nud _ _ ev _ =>
    replace hstep := LinkStep.nud_iff.mp hstep; obtain ⟨_, hstep⟩ := hstep; obtain ⟨_, _, _, rfl⟩ := hstep.next_applyNud
    intro a v hv; apply hb a v
    simp only [_root_.Link.Calls.NdState.applyNud] at hv
    split_ifs at hv
    · exact hv
    · cases ev <;> simpa [_root_.Link.Calls.NdState.setEntry, _root_.Link.Calls.NdState.act] using hv
    · cases ev <;> simpa [_root_.Link.Calls.NdState.setEntry, _root_.Link.Calls.NdState.act] using hv
  | resolve _ _ =>
    replace hstep := LinkStep.resolve_iff.mp hstep; obtain ⟨_, hstep⟩ := hstep; obtain rfl := hstep.next
    intro a v hv; exact hb a v (by simpa [_root_.Link.Calls.NdState.setEntry, _root_.Link.Calls.NdState.act] using hv)
  | send6 _ _ hop _ _ =>
    replace hstep := LinkStep.send6_iff.mp hstep; obtain ⟨_, hstep⟩ := hstep
    have hrest := hstep.next; dsimp only at hrest
    by_cases hmc : isMulticast hop = true
    · simp only [hmc, ↓reduceIte] at hrest; subst hrest; split <;> exact hb
    · simp only [hmc, Bool.false_eq_true, ↓reduceIte] at hrest
      obtain ⟨_, _, -, -, -, -, rfl⟩ := hrest; split <;> exact hb
  | collect _ _ =>
    replace hstep := LinkStep.collect_iff.mp hstep; obtain ⟨_, _, hstep⟩ := hstep; obtain rfl := hstep.next; exact hb
  | evict _ _ _ =>
    obtain ⟨_, read⟩ := LinkStep.evict_iff.mp hstep
    intro a v hv; exact hb a v (read.frame.2.2.1 ▸ hv)
  | retargetNa _ _ =>
    obtain ⟨_, _, read⟩ := LinkStep.retargetNa_iff.mp hstep; obtain rfl := read.next; exact hb
  | collectDest _ => subst hstep; exact hb
  | collectRouter _ _ =>
    replace hstep := LinkStep.collectRouter_iff.mp hstep; obtain ⟨_, hstep⟩ := hstep; obtain ⟨_, _, rfl⟩ := hstep.next_eq; exact hb
  | routerExpires _ _ =>
    replace hstep := LinkStep.routerExpires_iff.mp hstep; obtain ⟨_, _, hstep⟩ := hstep; obtain ⟨_, _, rfl⟩ := hstep.next_eq; exact hb
  | age _ _ _ =>
    replace hstep := LinkStep.age_iff.mp hstep; obtain ⟨_, hstep⟩ := hstep; obtain rfl := hstep.next; exact hb
  | request _ rq _ _ =>
    obtain ⟨_, _, _, hdisj⟩ := hstep
    rcases hdisj with ⟨_, _, _, rfl⟩ | ⟨_, _, nonce, hlt, hed, rfl⟩
    · exact hb
    · intro a v hv
      cases rq with
      | install addr _ _ _ =>
        dsimp only at hv; split at hv
        · have hne : c.enhancedDad = true := by
            cases hce : c.enhancedDad
            · rw [hed hce] at hv; cases hv
            · rfl
          exact ⟨hne, (hlt v hv).2⟩
        · exact hb a v hv
      | withdraw _ => exact hb a v hv
  | confirm _ _ =>
    obtain ⟨_, _, _, hdisj⟩ := hstep
    rcases hdisj with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact hb
  | queryReport _ _ | queryParameters _ | sendRefused _ _ _ => obtain ⟨_, rfl⟩ := hstep; exact hb
  | deviceRefusedSend _ _ _ => subst hstep; exact hb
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
      exact linkStep_dadNonce_bound hb hstep
  | up _ _ => obtain ⟨_, _, rfl⟩ := _root_.Link.Calls.step_up_frame hstep; exact hb
  | bareIpIn _ _ | bareIpOut _ => obtain ⟨_, rfl, _⟩ := hstep; exact hb
termination_by match e with | .deviceRefusedOwn _ _ => 1 | _ => 0

/-- Every reachable `linkConfigRfc c₀` state satisfies `DadNonceBound`. -/
theorem linkConfigRuns_dadNonce_bound {c₀ : _root_.Link.Calls.Config}
    {l : List LinkConfigEv} {cs : LinkConfigState}
    (hrun : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs) :
    LinkLayerProgress.DadNonceBound (effectiveConfig c₀ cs) cs.state := by
  induction hrun with
  | nil h0 =>
    subst h0; intro a v hv; simp [linkConfigInit, _root_.Link.Calls.State.initial] at hv
  | @snoc _ cs₁ cs₂ ev _ hstep ih =>
    cases ev with
    | normal _ | directAddress4 _ | directRequest6 _ _ _ _ =>
      have h1 := linkStep_dadNonce_bound ih hstep.1
      simpa [effectiveConfig, hstep.2] using h1
    | directSetIpv4Broadcasts _ | directSetAddress _ =>
      rw [hstep]; exact ih
    | directLearn4 _ _ _ => rw [hstep.2]; exact ih

/-- Two `linkConfigRfc c₀` runs over the same event log agree on the settings and
satisfy `LinkLayerProgress.StateAgree`. -/
theorem linkConfigRuns_agree {c₀ : _root_.Link.Calls.Config}
    {l : List LinkConfigEv} {cs₁ cs₂ : LinkConfigState}
    (h1 : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs₁)
    (h2 : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs₂) :
    (cs₁.broadcasts = cs₂.broadcasts ∧ cs₁.address = cs₂.address) ∧ LinkLayerProgress.StateAgree cs₁.state cs₂.state := by
  induction h1 generalizing cs₂ with
  | nil h0 =>
    subst h0
    have heq := LinkLayerProgress.runs_nil_eq h2
    subst heq
    exact ⟨⟨rfl, rfl⟩, .refl _⟩
  | @snoc log p₁ q₁ ev hr₁ hs₁ ih =>
    generalize hlog : log ++ [ev] = l' at h2
    cases h2 with
    | nil _ => exact absurd (congrArg List.length hlog) (by simp)
    | @snoc log₂ p₂ _ ev₂ hr₂ hs₂ =>
      have hlogEq := List.append_inj_left' hlog rfl
      subst hlogEq
      have hevEq : ev = ev₂ := by
        have h := List.append_inj_right' hlog rfl
        simpa using h
      subst hevEq
      obtain ⟨hb_eq, hag⟩ := ih hr₂
      have hcfg : effectiveConfig c₀ p₁ = effectiveConfig c₀ p₂ := by
        simp [effectiveConfig, hb_eq]
      cases ev with
      | normal _ | directAddress4 _ | directRequest6 _ _ _ _ =>
        have hdb1 := linkConfigRuns_dadNonce_bound hr₁
        have hdb2 : LinkLayerProgress.DadNonceBound (effectiveConfig c₀ p₁) p₂.state := by
          rw [hcfg]; exact linkConfigRuns_dadNonce_bound hr₂
        exact ⟨⟨by rw [hs₁.2.1, hs₂.2.1, hb_eq.1], by rw [hs₁.2.2, hs₂.2.2, hb_eq.2]⟩,
          LinkLayerProgress.step_agree hag hdb1 hdb2 hs₁.1 (hcfg ▸ hs₂.1)⟩
      | directSetIpv4Broadcasts bs =>
        rw [hs₁, hs₂]
        refine ⟨⟨rfl, hb_eq.2⟩, { hag with arp_eq := ?_ }⟩
        simp only [filterBroadcastArp, hag.arp_eq]
      | directSetAddress address =>
        rw [hs₁, hs₂]
        refine ⟨⟨hb_eq.1, rfl⟩, { hag with arp_eq := ?_ }⟩
        simp only [readdressed, hag.arp_eq]
      | directLearn4 address mac clock =>
        rw [hs₁.2, hs₂.2]
        refine ⟨hb_eq, { hag with arp_eq := ?_ }⟩
        simp only [taughtState, hag.arp_eq]

/-- The log settles the held IPv4 addresses: two `linkConfigRfc c₀` runs over the same event
log hold the same ones, in the same order. -/
theorem linkConfigRuns_addrs4 {c₀ : _root_.Link.Calls.Config}
    {l : List LinkConfigEv} {cs₁ cs₂ : LinkConfigState}
    (h1 : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs₁)
    (h2 : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs₂) :
    cs₁.state.addrs4 = cs₂.state.addrs4 :=
  (linkConfigRuns_agree h1 h2).2.addrs4_eq

/-- The failed IPv4 addresses still have unanswered requests in the same record. -/
private def FailureRequests (q : _root_.Link.Calls.State) : Prop :=
  ∀ address expiry, (address, expiry) ∈ q.failed4 → ∃ t, (address, t) ∈ q.arp.unanswered

private theorem filter_failure_requests {q : _root_.Link.Calls.State}
    (prior : FailureRequests q) (keep : _root_.Link.Bytes → Bool) :
    FailureRequests { q with
      failed4 := q.failed4.filter (fun row => keep row.1)
      arp := { q.arp with unanswered := q.arp.unanswered.filter (fun row => keep row.1) } } := by
  intro address expiry held
  obtain ⟨wasHeld, kept⟩ := List.mem_filter.mp held
  obtain ⟨t, asked⟩ := prior address expiry wasHeld
  exact ⟨t, List.mem_filter.mpr ⟨asked, kept⟩⟩

private theorem step_failure_requests {c : _root_.Link.Calls.Config}
    {q q' : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev}
    (prior : FailureRequests q) (step : _root_.Link.Calls.Step c q e q') :
    FailureRequests q' := by
  cases e with
  | station e =>
    obtain ⟨_, _, got⟩ := LinkStep.station_iff.mp step
    have native := got.station
    obtain rfl := got.next
    cases e with
    | arp _ _ time checks packet =>
      obtain ⟨_, _, _, _, _, _, _, rfl⟩ := native
      unfold _root_.Link.Station.State.unansweredAfter
      cases learned : q.arp.learns packet.spa time
          (_root_.Link.Arp.receiveWithLock _root_.Link.Station.lockMs time (q.station c).st checks q.arp.table packet).1
      · simpa only [FailureRequests, learned, Bool.false_eq_true, ↓reduceIte] using prior
      · simpa only [FailureRequests, learned, ↓reduceIte] using
          filter_failure_requests prior (fun address => address != packet.spa)
    | request _ _ _ _ _ =>
      obtain ⟨_, _, _, _, _, rfl⟩ := native
      intro address expiry held
      obtain ⟨t, found⟩ := prior address expiry held
      exact ⟨t, List.mem_append_left _ found⟩
    | reply _ _ => obtain ⟨_, _, _, _, rfl⟩ := native; exact prior
    | flush _ _ _ => obtain ⟨_, _, _, rfl⟩ := native; exact prior
    | bad _ _ | forget _ _ => obtain ⟨_, rfl⟩ := native; exact prior
    | ip _ _ _ | arpBad _ _ _ | arpIgnored _ _ =>
      obtain ⟨_, _, _, rfl⟩ := native; exact prior
    | send _ _ => obtain ⟨_, rfl⟩ := native; exact prior
    | taken => subst native; exact prior
  | arpResolutionFailed nextHop =>
    have failed := LinkStep.arpResolutionFailed_iff.mp step
    obtain ⟨_, last, time, _⟩ := failed.exhausted
    obtain ⟨row, member, _⟩ := List.mem_map.mp (List.mem_of_getLast? time)
    obtain ⟨asked, matched⟩ := List.mem_filter.mp member
    obtain rfl := failed.next
    intro address expiry held
    rcases List.mem_cons.mp held with named | previous
    · have addressEq := (Prod.mk.inj named).1
      exact ⟨row.2, by rw [addressEq, ← (of_decide_eq_true matched).1]; exact asked⟩
    · exact prior address expiry (List.mem_filter.mp previous).1
  | nd _ _ _ _ _ out _ _ _ =>
    obtain ⟨_, got⟩ := LinkStep.nd_iff.mp step
    cases out with
    | discard => obtain rfl := got.discard_next; exact prior
    | accept _ _ => obtain ⟨_, _, _, rfl⟩ := got.outcome; exact prior
    | routerRedirect => cases got.outcome
  | send6 _ _ hop _ _ =>
    obtain ⟨_, got⟩ := LinkStep.send6_iff.mp step
    have next := got.next
    dsimp only at next
    by_cases group : isMulticast hop = true
    · simp only [group, ↓reduceIte] at next; subst next; split <;> exact prior
    · simp only [group, Bool.false_eq_true, ↓reduceIte] at next
      obtain ⟨_, _, _, _, _, _, rfl⟩ := next; split <;> exact prior
  | evict _ claim _ =>
    obtain ⟨_, got⟩ := LinkStep.evict_iff.mp step
    have body := got.body
    cases claim with
    | peer => rcases body with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact prior
    | send => rcases body with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact prior
    | router => rcases body with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact prior
  | address4 rq =>
    cases rq with
    | install _ => subst step; split <;> exact prior
    | withdraw _ => subst step; exact prior
  | request _ _ _ _ =>
    obtain ⟨_, _, _, branches⟩ := step
    rcases branches with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;> exact prior
  | confirm _ _ =>
    obtain ⟨_, _, _, branches⟩ := step
    rcases branches with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact prior
  | deviceRefusedOwn _ dropped =>
    change _root_.Link.Calls.StepOwn c q dropped q' at step
    cases dropped with
    | dadNs _ _ =>
      obtain ⟨_, _, got⟩ := LinkStepOwn.dadNs_iff.mp step
      obtain rfl := got.next
      exact prior
    | keep =>
      rw [_root_.Link.Calls.stepOwn_iff_step _ _ _ _ (fun _ _ h => by cases h)] at step
      subst step; exact prior
    | reply _ _ | request _ _ _ _ _ | na _ _ _ _ _ _ _ _ | ns _ _ _ _ _ _ _ _ | rs _ _ _ _ _ _ =>
      rw [_root_.Link.Calls.stepOwn_iff_step _ _ _ _ (fun _ _ h => by cases h)] at step
      exact step_failure_requests prior step
  | ipv6DisabledDrop _ _ => obtain rfl := (LinkStep.ipv6DisabledDrop_iff.mp step).next; exact prior
  | tick _ => obtain ⟨_, _, _, rfl⟩ := step; exact prior
  | deferred _ => obtain ⟨_, _, _, _, _, rfl⟩ := step; exact prior
  | na _ _ _ _ _ _ _ _ => obtain ⟨_, _, _, got⟩ := LinkStep.na_iff.mp step; obtain rfl := got.next; exact prior
  | dropUnresolvedNa _ _ =>
    obtain ⟨_, _, _, got⟩ := LinkStep.dropUnresolvedNa_iff.mp step; obtain rfl := got.next; exact prior
  | expireUnresolvedAnycastNa _ _ =>
    obtain ⟨_, _, _, got⟩ := LinkStep.expireUnresolvedAnycastNa_iff.mp step; obtain rfl := got.next; exact prior
  | retargetNa _ _ => obtain ⟨_, _, got⟩ := LinkStep.retargetNa_iff.mp step; obtain rfl := got.next; exact prior
  | ns _ _ _ _ _ _ _ _ => obtain ⟨_, got⟩ := LinkStep.ns_iff.mp step; obtain rfl := got.next; exact prior
  | nsUnsendable _ _ _ =>
    obtain ⟨_, got⟩ := LinkStep.nsUnsendable_iff.mp step; obtain rfl := got.next; exact prior
  | dadNs _ _ _ _ _ _ _ =>
    obtain ⟨_, _, got⟩ := LinkStep.dadNs_iff.mp step; obtain rfl := got.next; exact prior
  | dadEnd _ _ => obtain ⟨_, _, _, got⟩ := LinkStep.dadEnd_iff.mp step; obtain rfl := got.next; exact prior
  | rs _ _ _ _ _ _ => obtain ⟨_, got⟩ := LinkStep.rs_iff.mp step; obtain rfl := got.next; exact prior
  | nud _ _ _ _ => obtain ⟨_, got⟩ := LinkStep.nud_iff.mp step; obtain ⟨_, _, _, rfl⟩ := got.next_applyNud; exact prior
  | resolve _ _ => obtain ⟨_, got⟩ := LinkStep.resolve_iff.mp step; obtain rfl := got.next; exact prior
  | collect _ _ => obtain ⟨_, _, got⟩ := LinkStep.collect_iff.mp step; obtain rfl := got.next; exact prior
  | collectDest _ => subst step; exact prior
  | collectRouter _ _ _ =>
    obtain ⟨_, got⟩ := LinkStep.collectRouter_iff.mp step; obtain ⟨_, _, rfl⟩ := got.next_eq; exact prior
  | routerExpires _ _ _ =>
    obtain ⟨_, _, got⟩ := LinkStep.routerExpires_iff.mp step; obtain ⟨_, _, rfl⟩ := got.next_eq; exact prior
  | age _ _ _ => obtain ⟨_, got⟩ := LinkStep.age_iff.mp step; obtain rfl := got.next; exact prior
  | queryReport _ _ | queryParameters _ | sendRefused _ _ _ => obtain ⟨_, rfl⟩ := step; exact prior
  | deviceRefusedSend _ _ _ => subst step; exact prior
  | up _ _ => obtain ⟨_, _, rfl⟩ := _root_.Link.Calls.step_up_frame step; exact prior
  | bareIpIn _ _ | bareIpOut _ => obtain ⟨_, rfl, _⟩ := step; exact prior
termination_by match e with | .deviceRefusedOwn _ _ => 1 | _ => 0

/-- A recorded IPv4 failure has an unanswered request in the same reached RFC run. -/
theorem linkConfigRuns_failure_request {c : _root_.Link.Calls.Config}
    {events : List LinkConfigEv} {cs : LinkConfigState}
    (run : Machines.Rfc.Runs (· = linkConfigInit c) (LinkConfigStep c) events cs)
    {address : _root_.Link.Bytes} {expiry : Nat} (held : (address, expiry) ∈ cs.state.failed4) :
    ∃ t, (address, t) ∈ cs.state.arp.unanswered := by
  have reached : FailureRequests cs.state := by
    clear held
    induction run with
    | nil start =>
      subst start
      exact fun _ _ no => nomatch no
    | @snoc _ before after ev _ step prior =>
      cases ev with
      | normal _ | directAddress4 _ | directRequest6 _ _ _ _ => exact step_failure_requests prior step.1
      | directSetAddress _ => rw [step]; exact prior
      | directSetIpv4Broadcasts addresses =>
        rw [step]
        exact filter_failure_requests prior
          (fun address => !isIpv4BroadcastBool (withBroadcasts c addresses).station address)
      | directLearn4 address _ _ =>
        rw [step.2]
        exact filter_failure_requests prior (fun sender => decide (sender ≠ bytes4 address))
  exact reached address expiry held

/-- At the returned native link, each entry of the same recorded ARP table has a live row. -/
def LinkArpTableHeld (c : _root_.Link.Calls.Config) (s : ArrayLink)
    (events : List LinkConfigEv) : Prop :=
  ∃ cs, Machines.Rfc.Runs (· = linkConfigInit c) (LinkConfigStep c) events cs ∧
    ∀ entry ∈ cs.state.arp.table, ArpEntryHasRow s entry

theorem LinkArpTableHeld.read {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {events : List LinkConfigEv} {cs : LinkConfigState} (held : LinkArpTableHeld c s events)
    (runs : Machines.Rfc.Runs (· = linkConfigInit c) (LinkConfigStep c) events cs) :
    ∀ entry ∈ cs.state.arp.table, ArpEntryHasRow s entry := by
  obtain ⟨prior, ran, table⟩ := held
  have arp : prior.state.arp = cs.state.arp := (linkConfigRuns_agree ran runs).2.arp_eq
  rw [← arp]
  exact table

/-- Each request time retained in the native rows was logged for the same address. -/
def LinkArpRequestsRecorded (c : _root_.Link.Calls.Config) (s : ArrayLink)
    (events : List LinkConfigEv) : Prop :=
  ∃ cs, Machines.Rfc.Runs (· = linkConfigInit c) (LinkConfigStep c) events cs ∧
    ArpRequestsRecorded s cs.state

theorem LinkArpRequestsRecorded.read {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {events : List LinkConfigEv} {cs : LinkConfigState} (recorded : LinkArpRequestsRecorded c s events)
    (runs : Machines.Rfc.Runs (· = linkConfigInit c) (LinkConfigStep c) events cs) :
    ArpRequestsRecorded s cs.state := by
  obtain ⟨prior, ran, requests⟩ := recorded
  intro row member at_ when_
  have arp := (linkConfigRuns_agree ran runs).2.arp_eq
  rw [← arp]
  exact requests row member at_ when_

/-- Both ARP facts hold at the same native Link and for the same recorded log. -/
def LinkArpRecord (c : _root_.Link.Calls.Config) (s : ArrayLink)
    (events : List LinkConfigEv) : Prop :=
  LinkArpTableHeld c s events ∧ LinkArpRequestsRecorded c s events

/-- Of two states that agree, the second is done when the first is. -/
theorem done_agree {c : _root_.Link.Calls.Config} {q q' : _root_.Link.Calls.State}
    (agree : LinkLayerProgress.StateAgree q q') (done : _root_.Link.Calls.Done c q) : _root_.Link.Calls.Done c q' := by
  obtain ⟨arp, up, missed, six⟩ := done
  refine ⟨?_, ?_, agree.missedDeadline_eq ▸ missed, fun on => ?_⟩
  · have same : q'.station c = q.station c := by
      simp only [_root_.Link.Calls.State.station, agree.addrs4_eq]
    rw [same, ← agree.arp_eq]
    exact arp
  · exact (agree.owedUp_perm.symm.trans (up ▸ .refl _)).eq_nil
  · obtain ⟨na, ns, own, cache, routers, ages⟩ := six (agree.ipv6Disabled_eq.trans on)
    refine ⟨(agree.owedNa_perm.symm.trans (na ▸ .refl _)).eq_nil, (agree.owedNs_perm.symm.trans (ns ▸ .refl _)).eq_nil,
      ?_, ?_, ?_, ?_⟩
    · rw [← agree.own_eq]; exact own
    · rw [← agree.cache_eq]; exact cache
    · rw [← agree.routers_eq]; exact routers
    · rw [← agree.own_eq, ← agree.arp_eq]; exact ages

#print axioms done_agree

end LinkLayerForm
