import StackProofs.Top.Glue.PollEntryLinkConfigPull
import LinkLayer.Lemmas.Progress.Agree
import LinkLayer.Lemmas.Progress.OnTime
import LinkLayer.Top.Deps.Mark
import LinkLayer.Top.Deps.Wake
import LinkLayer.Effect.Unblocked

/-! # Evolving Link RFC recoverability, quiescence, and `finish_linkConfigRel` (`LinkConfigRel`)

Proves recoverability and core `MeetsRfc` obligations for the IPv6-capable
Ethernet evolving Link relation `LinkConfigRel c₀` over `linkConfigRfc c₀`:
1. `linkConfig_clock_eq_max`: RFC clock agrees with `max s.now (min now (U64.max - 1))`.
2. `linkConfigRuns_dadNonce_bound` and `linkConfigRuns_agree`: log determinism
   (`StateAgree`) across both normal and direct configuration events.
3. `linkConfig_missedDeadline_not_recoverable`, `linkConfig_overdue_not_recoverable`,
   `linkConfig_dropped_not_recoverable`, `linkConfig_not_overdue_recoverable`, and
   `linkConfig_onTime_of_cleanAt`.
4. `FinishLinkConfigPost` and `finish_linkConfigRel`: generic step-to-`LinkConfigRel`
   packager supplying `At` and `OnTime`.
5. `LinkConfigRel.mark`, `linkConfigRel_unblocked_spec`, and
   `linkConfigRel_quiescent_finished`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_link
open LinkLayerState LinkLayerTop LinkLayerArp LinkLayerNdCore LinkLayerNdBridge LinkDriven LinkEffect
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace StackGlue.Poll

/-- `linkConfigRfc c₀` clock at `(l, now)` matches `max s.now (min now (U64.max - 1))`. -/
theorem linkConfig_clock_eq_max {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {l : List LinkConfigEv} {cs : LinkConfigState}
    (hrun : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs)
    (inv : StateInv (effectiveConfig c₀ cs) s cs.state) (now : U64) :
    (linkConfigRfc c₀).clock l now = max s.now.val (min now.val (U64.max - 1)) := by
  simp only [Machines.Rfc.clock, Machines.callTime, ← linkConfigRuns_clock_eq_latest hrun, inv.clock_eq]
  omega

private theorem linkStep_dadNonce_bound {c : _root_.Link.Calls.Config}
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

/-- Once `missedDeadline = true`, no `linkConfigRfc c₀` extension can reach `Done`. -/
theorem linkConfig_missedDeadline_not_finishable {c₀ : _root_.Link.Calls.Config}
    {cs : LinkConfigState} (hm : cs.state.nd.missedDeadline = true) :
    ∀ ext cs', Machines.Rfc.Runs (fun x => x = cs) (LinkConfigStep c₀) ext cs' →
      ¬ _root_.Link.Calls.Done (effectiveConfig c₀ cs') cs'.state := by
  intro ext cs' hruns
  have hm' : cs'.state.nd.missedDeadline = true := by
    induction hruns with
    | nil h0 => subst h0; exact hm
    | @snoc _ _ _ ev _ hstep ih =>
      cases ev with
      | normal _ | directAddress4 _ | directRequest6 _ _ _ _ =>
        exact LinkLayerProgress.step_missedDeadline_mono hstep.1 ih
      | directSetIpv4Broadcasts _ | directSetAddress _ => rw [hstep]; exact ih
      | directLearn4 _ _ _ => rw [hstep.2]; exact ih
  intro hdone
  have hf := hdone.2.2.1
  rw [hm'] at hf
  cases hf

/-- A `linkConfigRfc c₀` log reaching `missedDeadline = true` is never recoverable. -/
theorem linkConfig_missedDeadline_not_recoverable {c₀ : _root_.Link.Calls.Config}
    {l : List LinkConfigEv} {cs : LinkConfigState}
    (hrun : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs)
    (hm : cs.state.nd.missedDeadline = true) :
    ∀ t, ¬ (linkConfigRfc c₀).Recoverable l t := by
  rintro t ⟨ext, -, -, cs_fin, hrun_all, hdone⟩
  obtain ⟨cs₁, hrun₁, hrun_ext⟩ := LinkLayerProgress.runs_split_append hrun_all
  obtain ⟨-, hag⟩ := linkConfigRuns_agree hrun hrun₁
  have hm₁ : cs₁.state.nd.missedDeadline = true := by rw [← hag.missedDeadline_eq]; exact hm
  exact linkConfig_missedDeadline_not_finishable hm₁ ext cs_fin hrun_ext hdone

/-- Once overdue with no deferral at or after `t`, no `Own` `From t` extension
in `linkConfigRfc c₀` can reach `Done`. -/
theorem linkConfig_overdue_not_finishable {c₀ : _root_.Link.Calls.Config}
    {cs : LinkConfigState} {t : Nat}
    (hod : cs.state.nd.Overdue (effectiveConfig c₀ cs) t)
    (hnd : ∀ x, t ≤ x → cs.state.nd.deferrals x = none) :
    ∀ ext cs', Machines.Rfc.Runs (fun x => x = cs) (LinkConfigStep c₀) ext cs' →
      (∀ e ∈ ext, (linkConfigRfc c₀).Own e) →
      (linkConfigRfc c₀).From t ext →
      ¬ _root_.Link.Calls.Done (effectiveConfig c₀ cs') cs'.state := by
  intro ext
  induction ext generalizing cs with
  | nil =>
    intro cs' hruns _ _
    have hcs : cs' = cs := LinkLayerProgress.runs_nil_eq hruns
    subst hcs
    exact LinkLayerProgress.overdue_not_done hod
  | cons ev rest ih =>
    intro cs' hruns hown hfrom hdone
    obtain ⟨cs₁, hstep, hruns₁⟩ := LinkLayerProgress.runs_cons_split hruns
    have hown_ev := hown ev (by simp)
    have hrest_own : ∀ e ∈ rest, (linkConfigRfc c₀).Own e := fun x hx => hown x (by simp [hx])
    have hrest_from : (linkConfigRfc c₀).From t rest := fun x hx t' ht' => hfrom x (by simp [hx]) t' ht'
    cases ev with
    | normal e =>
      have hown_e : (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).Own e := hown_ev
      cases htime : (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).time e with
      | none =>
        have hod₁ : cs₁.state.nd.Overdue (effectiveConfig c₀ cs₁) t := by
          have h := LinkLayerProgress.untimed_own_preserves_overdue hstep.1 hown_e htime hod
          simpa [effectiveConfig, hstep.2] using h
        have hnd₁ : ∀ x, t ≤ x → cs₁.state.nd.deferrals x = none := by
          rw [LinkLayerProgress.untimed_own_keeps_deferrals hstep.1 hown_e htime]; exact hnd
        exact ih hod₁ hnd₁ cs' hruns₁ hrest_own hrest_from hdone
      | some t' =>
        have hle : t ≤ t' := hfrom (.normal e) (by simp) t' htime
        have hod' := LinkLayerProgress.overdue_mono hod hle hnd
        have hm₁ := LinkLayerProgress.timed_step_sets_missed hstep.1 htime hod'
        exact linkConfig_missedDeadline_not_finishable hm₁ rest cs' hruns₁ hdone
    | directAddress4 rq =>
      have hnd_eq : cs₁.state.nd = cs.state.nd := by
        have hs := hstep.1
        cases rq with
        | install _ => simp [_root_.Link.Calls.Step] at hs; rw [hs]; split <;> rfl
        | withdraw _ => simp [_root_.Link.Calls.Step] at hs; rw [hs]
      have hod₁ : cs₁.state.nd.Overdue (effectiveConfig c₀ cs₁) t := by
        simpa [effectiveConfig, hstep.2, hnd_eq] using hod
      have hnd₁ : ∀ x, t ≤ x → cs₁.state.nd.deferrals x = none := by
        rw [hnd_eq]; exact hnd
      exact ih hod₁ hnd₁ cs' hruns₁ hrest_own hrest_from hdone
    | directSetIpv4Broadcasts bs =>
      have hnd_eq : cs₁.state.nd = cs.state.nd := by rw [hstep]; rfl
      have hod₁ : cs₁.state.nd.Overdue (effectiveConfig c₀ cs₁) t := by
        rw [hnd_eq]; exact hod
      have hnd₁ : ∀ x, t ≤ x → cs₁.state.nd.deferrals x = none := by
        rw [hnd_eq]; exact hnd
      exact ih hod₁ hnd₁ cs' hruns₁ hrest_own hrest_from hdone
    | directSetAddress address =>
      have hnd_eq : cs₁.state.nd = cs.state.nd := by rw [hstep]; rfl
      exact ih (by rw [hnd_eq]; exact hod) (by rw [hnd_eq]; exact hnd) cs' hruns₁ hrest_own hrest_from hdone
    | directLearn4 address mac clock =>
      have hnd_eq : cs₁.state.nd = cs.state.nd := by rw [hstep.2]; rfl
      exact ih (by rw [hnd_eq]; exact hod) (by rw [hnd_eq]; exact hnd) cs' hruns₁ hrest_own hrest_from hdone
    | directRequest6 t' rq own' reports =>
      have hle : t ≤ t' := hfrom (.directRequest6 t' rq own' reports) (by simp) t' rfl
      have hod' := LinkLayerProgress.overdue_mono hod hle hnd
      have hm₁ := LinkLayerProgress.timed_step_sets_missed hstep.1 rfl hod'
      exact linkConfig_missedDeadline_not_finishable hm₁ rest cs' hruns₁ hdone

/-- An overdue `linkConfigRfc c₀` state with no deferrals at or after `t` is not recoverable at `t`. -/
theorem linkConfig_overdue_not_recoverable {c₀ : _root_.Link.Calls.Config}
    {l : List LinkConfigEv} {cs : LinkConfigState} {t : Nat}
    (hrun : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs)
    (hod : cs.state.nd.Overdue (effectiveConfig c₀ cs) t)
    (hnd : ∀ x, t ≤ x → cs.state.nd.deferrals x = none) :
    ¬ (linkConfigRfc c₀).Recoverable l t := by
  rintro ⟨ext, hown, hfrom, cs_fin, hrun_all, hdone⟩
  obtain ⟨cs₁, hrun₁, hrun_ext⟩ := LinkLayerProgress.runs_split_append hrun_all
  obtain ⟨hb_eq, hag⟩ := linkConfigRuns_agree hrun hrun₁
  have hod₁ : cs₁.state.nd.Overdue (effectiveConfig c₀ cs₁) t := by
    have h := (hag.overdue_iff (c := effectiveConfig c₀ cs) t).mp hod
    simpa [effectiveConfig, hb_eq] using h
  have hnd₁ : ∀ x, t ≤ x → cs₁.state.nd.deferrals x = none := by
    rw [← hag.deferrals_eq]; exact hnd
  exact linkConfig_overdue_not_finishable hod₁ hnd₁ ext cs_fin hrun_ext hown hfrom hdone

/-- A `linkConfigRfc c₀` state with any dropped owed NA cannot recover at any `t ≥ s.now`. -/
theorem linkConfig_dropped_not_recoverable {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {l : List LinkConfigEv} {cs : LinkConfigState}
    (inv : StateInv (effectiveConfig c₀ cs) s cs.state)
    (hrun : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs)
    {dropped live : List _root_.Link.Calls.Solicited}
    (hperm : cs.state.nd.owedNa.Perm (dropped ++ live))
    (hdrop : ∀ x ∈ dropped, cs.state.nd.missedDeadline = true ∨
      ((cs.state.nd.own.any fun o => o.address == x.target && o.anycast) = true ∧
        (isUnspecified x.ip.src = true ∨
          (cs.state.nd.cache x.ip.src).any (·.reach != .incomplete) = true) ∧
        x.received + 1000 < s.now.val ∧
          ∀ t, s.now.val ≤ t + 1 → cs.state.nd.deferrals t = none))
    {x : _root_.Link.Calls.Solicited} (hx : x ∈ dropped) :
    ∀ t, s.now.val ≤ t → ¬ (linkConfigRfc c₀).Recoverable l t := by
  intro t ht
  rcases hdrop x hx with hm | ⟨hany, hready, hlt, hnod⟩
  · exact linkConfig_missedDeadline_not_recoverable hrun hm t
  · have hod : cs.state.nd.Overdue (effectiveConfig c₀ cs) t := by
      refine ⟨inv.ipv6_enabled, Or.inr (Or.inr (Or.inr (Or.inl ⟨x, ?_, hany, hready, ?_, ?_⟩)))⟩
      · exact hperm.mem_iff.mpr (List.mem_append_left live hx)
      · have hmax : maxAnycastDelayTime = 1000 := rfl; omega
      · rintro ⟨s', hs', -⟩; rw [hnod (t - 1) (by omega)] at hs'; cases hs'
    exact linkConfig_overdue_not_recoverable hrun hod (fun y hy => hnod y (by omega))

/-- Any clean `StateInv` state at `clock ≤ t` is recoverable in `linkConfigRfc c₀` at `t`. -/
theorem linkConfig_not_overdue_recoverable {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {l : List LinkConfigEv} {cs : LinkConfigState} {t : Nat}
    (hrun : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs)
    (inv : StateInv (effectiveConfig c₀ cs) s cs.state)
    (hnm : cs.state.nd.missedDeadline = false)
    (hnod : ¬ cs.state.nd.Overdue (effectiveConfig c₀ cs) t)
    (hclk : cs.state.arp.clock ≤ t)
    {live : List _root_.Link.Calls.Solicited}
    (hperm : cs.state.nd.owedNa.Perm live)
    (hnodrop : List.Forall₂ (NdNaRel (effectiveConfig c₀ cs) cs.state s.address)
      (owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)) live) :
    (linkConfigRfc c₀).Recoverable l t := by
  let c := effectiveConfig c₀ cs
  obtain ⟨ext1, hown1, htime1, hrun1⟩ :=
    LinkLayerProgress.drain_arp_owed inv.bareIp_false cs.state.arp.owed.length cs.state rfl
      (LinkLayerProgress.arp_owed_encodable_of_stateInv inv)
  obtain ⟨dom, rdom, si⟩ := LinkLayerProgress.stateInv_to_simInv inv hnm hnod hclk hperm hnodrop
  obtain ⟨ext2, q_fin, sim_finish_post⟩ :=
    LinkLayerProgress.sim_finish inv.answerOnlyKnownNs_eq
      (fun k hk => by rw [inv.maxResolutionOwedUp_eq] at hk; cases hk; decide)
      (LinkLayerProgress.simRank dom { cs.state with arp := { cs.state.arp with owed := [] } } +
        LinkLayerProgress.simRouters rdom { cs.state with arp := { cs.state.arp with owed := [] } })
      { cs.state with arp := { cs.state.arp with owed := [] } } t (le_refl _) si
  refine ⟨(ext1 ++ ext2).map LinkConfigEv.normal, ?_, ?_, { cs with state := q_fin },
    linkConfigRuns_append_normal hrun (LinkLayerProgress.runs_append hrun1 sim_finish_post.runs),
    sim_finish_post.done⟩
  · intro ev hev
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hev
    rcases List.mem_append.mp he with h1 | h2
    · exact hown1 e h1
    · exact sim_finish_post.own e h2
  · intro ev hev t' ht'
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hev
    rcases List.mem_append.mp he with h1 | h2
    · have ht1 := htime1 e h1
      change (_root_.Link.Calls.rfc c).time e = some t' at ht'
      rw [ht1] at ht'; cases ht'
    · exact sim_finish_post.from_at e h2 t' ht'

/-- `At` for mapped normal events from per-event time bounds. -/
theorem linkConfig_at_of_normal_time_eq {c₀ : _root_.Link.Calls.Config}
    {cs : LinkConfigState} {t : Nat} {es : List _root_.Link.Calls.Ev}
    (ht : ∀ e ∈ es, (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).time e = none ∨
      (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).time e = some t) :
    (linkConfigRfc c₀).At t (es.map LinkConfigEv.normal) := by
  intro ev hev t' ht'
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hev
  change (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).time e = some t' at ht'
  rcases ht e he with h | h
  · rw [h] at ht'; cases ht'
  · rw [h] at ht'; exact Option.some.inj ht'.symm

/-- `OnTime` for mapped normal extensions under `linkConfigRfc c₀` from `CleanAt` preservation. -/
theorem linkConfig_onTime_of_cleanAt {c₀ : _root_.Link.Calls.Config}
    {s s' : StackDriven.LinkState} {l : List LinkConfigEv} {es : List _root_.Link.Calls.Ev}
    {cs : LinkConfigState} {q' : _root_.Link.Calls.State} {t t' : Nat}
    (hrun : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs)
    (hrun_es : Machines.Rfc.Runs (fun x => x = cs.state)
      (_root_.Link.Calls.Step (effectiveConfig c₀ cs)) es q')
    (inv : StateInv (effectiveConfig c₀ cs) s cs.state)
    (inv' : StateInv (effectiveConfig c₀ cs) s' q')
    (quiet : Quiet (effectiveConfig c₀ cs) s cs.state)
    (hclk_pre : s.now.val ≤ t') (hclk_post : q'.arp.clock ≤ t)
    (hclean : LinkLayerTop.CleanAt (effectiveConfig c₀ cs) s cs.state t' →
      LinkLayerTop.CleanAt (effectiveConfig c₀ cs) s' q' t) :
    Machines.Calls.OnTime (linkConfigRfc c₀) l (es.map LinkConfigEv.normal) t t' := by
  intro hrec
  have hnm : cs.state.nd.missedDeadline = false := by
    cases hm : cs.state.nd.missedDeadline
    · rfl
    · exact absurd hrec (linkConfig_missedDeadline_not_recoverable hrun hm t')
  have hnod : ¬ cs.state.nd.Overdue (effectiveConfig c₀ cs) t' := fun hod =>
    linkConfig_overdue_not_recoverable hrun hod
      (no_deferral_of_quiet inv quiet hnm hclk_pre hod) hrec
  obtain ⟨dropped, live, hperm, hdrop, hlive⟩ := inv.owed_nd_rel
  have hdrop_nil : dropped = [] := by
    cases hd : dropped with
    | nil => rfl
    | cons x rest =>
      exfalso
      exact linkConfig_dropped_not_recoverable inv hrun hperm hdrop
        (by rw [hd]; exact List.mem_cons_self) t' hclk_pre hrec
  rw [hdrop_nil, List.nil_append] at hperm
  obtain ⟨hnm', hnod', live', hperm', hlive'⟩ := hclean ⟨hnm, hnod, live, hperm, hlive⟩
  exact linkConfig_not_overdue_recoverable (linkConfigRuns_append_normal hrun hrun_es)
    inv' hnm' hnod' hclk_post hperm' hlive'

/-- Result bundle returned by `finish_linkConfigRel`. -/
structure FinishLinkConfigPost (c₀ : _root_.Link.Calls.Config)
    (s s' : StackDriven.LinkState) (l : List LinkConfigEv) (cs : LinkConfigState)
    (now : U64) (h xs : LinkCrossed)
    (es_all : List _root_.Link.Calls.Ev) (q_fin : _root_.Link.Calls.State) : Prop where
  runs : Machines.Rfc.Runs (fun x => x = cs.state)
    (_root_.Link.Calls.Step (effectiveConfig c₀ cs)) es_all q_fin
  body : LinkConfigRelBody c₀ s' (l ++ es_all.map LinkConfigEv.normal) (h ++ xs) { cs with state := q_fin }
  rel : LinkConfigRel c₀ s' (l ++ es_all.map LinkConfigEv.normal) (h ++ xs)
  at_time : (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now) (es_all.map LinkConfigEv.normal)
  on_time : Machines.Calls.OnTime (linkConfigRfc c₀) l (es_all.map LinkConfigEv.normal)
    ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now)
  inv : StateInv (effectiveConfig c₀ cs) s' q_fin
  late : NsLate s' q_fin
  solicit_at : SolicitAtInv s'
  table_fresh : ∀ ea ∈ q_fin.arp.table, q_fin.arp.clock < ea.2 + (effectiveConfig c₀ cs).station.timeout
  clean : LinkLayerTop.CleanAt (effectiveConfig c₀ cs) s cs.state (max s.now.val (min now.val (U64.max - 1))) →
    LinkLayerTop.CleanAt (effectiveConfig c₀ cs) s' q_fin (max s.now.val (min now.val (U64.max - 1)))

/-- Generic timed-step packager for `LinkConfigRel`: appends `flush_expired_clean`
to produce `LinkConfigRel`, `At`, and `OnTime` at `linkConfigRfc c₀`. -/
theorem finish_linkConfigRel {c₀ : _root_.Link.Calls.Config}
    {s s' : StackDriven.LinkState} {l : List LinkConfigEv} {es : List _root_.Link.Calls.Ev}
    {cs : LinkConfigState} {q' : _root_.Link.Calls.State} {now : U64}
    {h xs : LinkCrossed}
    (body : LinkConfigRelBody c₀ s l h cs)
    (hrun_es : Machines.Rfc.Runs (fun x => x = cs.state)
      (_root_.Link.Calls.Step (effectiveConfig c₀ cs)) es q')
    (hb : es.flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).below =
      Machines.Calls.tookBelow linkReading h xs)
    (ha : es.flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).above =
      Machines.Calls.tookAbove linkReading h xs)
    (hu : List.Forall₂ linkReading.up (Machines.Calls.ups xs)
      (es.flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).up))
    (hd : List.Forall₂ linkReading.down (Machines.Calls.downs xs)
      (es.flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).down))
    (htime : ∀ e ∈ es, (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).time e = none ∨
      (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).time e =
        some (max s.now.val (min now.val (U64.max - 1))))
    (inv' : StateInv (effectiveConfig c₀ cs) s' q') (hsol' : SolicitAtInv s')
    (hcap' : ResolutionCapacity s')
    (hclk_eq : q'.arp.clock = max s.now.val (min now.val (U64.max - 1)))
    (hclean : LinkLayerTop.CleanAt (effectiveConfig c₀ cs) s cs.state (max s.now.val (min now.val (U64.max - 1))) →
      LinkLayerTop.CleanAt (effectiveConfig c₀ cs) s' q' (max s.now.val (min now.val (U64.max - 1))))
    (hxs : ∀ t, Machines.Calls.Ev.deferred t ∉ xs := by
      intro t hmem
      simp [deferred_not_mem_pulled, deferred_not_mem_answer] at hmem) :
    ∃ es_all q_fin, FinishLinkConfigPost c₀ s s' l cs now h xs es_all q_fin := by
  have hN : s'.now.val = max s.now.val (min now.val (U64.max - 1)) := by
    rw [← inv'.clock_eq, hclk_eq]
  have hnodef : ∀ e ∈ es, ∀ t, e ≠ .deferred t := no_deferred_of_below hb hxs
  have quiet' : Quiet (effectiveConfig c₀ cs) s' q' :=
    Quiet.of_clean hrun_es body.inv body.quiet (by rw [hN]; exact le_max_left _ _)
      hnodef (by rw [hN]; exact hclean)
  obtain ⟨esf, qf, flPost⟩ := flush_expired_clean inv' quiet'
  have hrun_all : Machines.Rfc.Runs (fun x => x = cs.state)
      (_root_.Link.Calls.Step (effectiveConfig c₀ cs)) (es ++ esf) qf :=
    runs_append hrun_es flPost.runs
  have hkept_all : Machines.Calls.Kept (linkConfigRfc c₀) linkReading
      (l ++ (es ++ esf).map LinkConfigEv.normal) (h ++ xs) := by
    apply linkConfigKept_extend_normal body.runs hrun_all body.kept
    · rw [List.flatMap_append, hb,
        List.flatMap_eq_nil_iff.mpr (fun e he => (flPost.silent e he).below_nil), List.append_nil]
    · rw [List.flatMap_append, ha,
        List.flatMap_eq_nil_iff.mpr (fun e he => (flPost.silent e he).above_nil), List.append_nil]
    · rw [List.flatMap_append,
        List.flatMap_eq_nil_iff.mpr (fun e he => (flPost.silent e he).up_nil), List.append_nil]
      exact hu
    · rw [List.flatMap_append,
        List.flatMap_eq_nil_iff.mpr (fun e he => (flPost.silent e he).down_nil), List.append_nil]
      exact hd
  have hclk := linkConfig_clock_eq_max body.runs body.inv now
  have hat_all : (linkConfigRfc c₀).At ((linkConfigRfc c₀).clock l now)
      ((es ++ esf).map LinkConfigEv.normal) := by
    rw [hclk]
    apply linkConfig_at_of_normal_time_eq
    intro e he
    rcases List.mem_append.mp he with h1 | h2
    · exact htime e h1
    · exact Or.inr (by rw [(flPost.silent e h2).time_eq, hclk_eq])
  have hclean_all : LinkLayerTop.CleanAt (effectiveConfig c₀ cs) s cs.state
      (max s.now.val (min now.val (U64.max - 1))) →
      LinkLayerTop.CleanAt (effectiveConfig c₀ cs) s' qf (max s.now.val (min now.val (U64.max - 1))) :=
    fun hcl => flPost.clean (max s.now.val (min now.val (U64.max - 1))) (le_of_eq hclk_eq) (hclean hcl)
  have hon_all : Machines.Calls.OnTime (linkConfigRfc c₀) l
      ((es ++ esf).map LinkConfigEv.normal)
      ((linkConfigRfc c₀).clock l now) ((linkConfigRfc c₀).clock l now) := by
    rw [hclk]
    exact linkConfig_onTime_of_cleanAt body.runs hrun_all body.inv flPost.inv body.quiet
      (le_max_left _ _) (by rw [flPost.clock_eq, hclk_eq]) hclean_all
  have hnodef_all : ∀ e ∈ es ++ esf, ∀ t, e ≠ .deferred t := fun e he => by
    rcases List.mem_append.mp he with h1 | h2
    · exact hnodef e h1
    · exact LinkLayerProgress.no_deferred_of_below_nil (fun x hx => (flPost.silent x hx).below_nil) e h2
  have lateF : NsLate s' qf :=
    NsLate.of_runs hrun_all body.inv body.ns_late (by rw [hN]; exact le_max_left _ _) hnodef_all
  have qnextF : QuietNext (effectiveConfig c₀ cs) s' qf := by
    intro hsome hod
    rw [LinkLayerProgress.runs_keeps_deferrals hrun_all hnodef_all] at hsome
    have heq := body.inv.deferral_at_now (by rw [hN]; exact le_max_left _ _) hsome
    rw [heq] at hsome hod
    exact body.quiet_next hsome (LinkLayerProgress.runs_overdue_next_back hrun_all hnodef_all
      (by rw [body.inv.timerSlack_eq]; decide) body.inv.clock_eq (by rw [flPost.inv.clock_eq, heq])
      hsome (linkConfigRuns_nsKind body.runs) (linkConfigRuns_ownNodup body.runs) hod)
  let bodyF : LinkConfigRelBody c₀ s' (l ++ (es ++ esf).map LinkConfigEv.normal) (h ++ xs)
      { cs with state := qf } :=
    { runs := linkConfigRuns_append_normal body.runs hrun_all
      kept := hkept_all
      inv := flPost.inv
      solicit_at := hsol'
      cap_fresh := ⟨hcap', flPost.fresh⟩
      quiet := flPost.quiet
      ns_late := lateF
      quiet_next := qnextF }
  exact ⟨es ++ esf, qf,
    { runs := hrun_all
      body := bodyF
      rel := ⟨{ cs with state := qf }, bodyF⟩
      at_time := hat_all
      on_time := hon_all
      inv := flPost.inv
      late := lateF
      solicit_at := hsol'
      table_fresh := flPost.fresh
      clean := hclean_all }⟩

/-- Updating only `s.deferred` preserves `LinkConfigRel` under the same bounds as `TopRel.mark`. -/
theorem LinkConfigRel.mark {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {l : List LinkConfigEv} {h : LinkCrossed}
    (hrel : LinkConfigRel c₀ s l h) (d : When)
    (hd : ∀ t : U64, d = .At t → t.val ≤ s.now.val)
    (hl : ∀ t : U64, d = .At t → s.last_deferral = .At t) :
    LinkConfigRel c₀ { s with deferred := d } l h := by
  obtain ⟨cs, body⟩ := hrel
  exact ⟨cs, { body with inv := StateInv.mark body.inv d hd hl }⟩

/-- `MeetsRfc.unblocked` for `LinkConfigRel c₀`. -/
theorem linkConfigRel_unblocked_spec {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {l : List LinkConfigEv} {h : LinkCrossed}
    (hrel : LinkConfigRel c₀ s l h) :
    ∃ s', linkLayer.unblocked s = ok s' ∧ LinkConfigRel c₀ s' l h :=
  ⟨_, LinkEffect.unblocked_eq Mem s,
    hrel.mark .Never (fun _ hn => nomatch hn) (fun _ hn => nomatch hn)⟩

/-- Quiescence (`wake = U64.max ∧ Recoverable → Finished`) for `LinkConfigRel c₀`. -/
theorem linkConfigRel_quiescent_finished {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {l : List LinkConfigEv} {cs : LinkConfigState}
    (inv : StateInv (effectiveConfig c₀ cs) s cs.state)
    (hrun : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs)
    {w : U64} (hw : linkLayer.wake s = ok w) (hw_max : w.val = U64.max)
    (htable_fresh : ∀ ea ∈ cs.state.arp.table,
      cs.state.arp.clock < ea.2 + (effectiveConfig c₀ cs).station.timeout)
    (hrec : (linkConfigRfc c₀).Recoverable l ((linkConfigRfc c₀).latest l)) :
    (linkConfigRfc c₀).Finished l := by
  have howed0 : s.owed_len.val = 0 := (LinkLayerProgress.quiescent_owed_empty hw hw_max).1
  have hclk_le : s.now.val ≤ (linkConfigRfc c₀).latest l := by
    rw [← inv.clock_eq, linkConfigRuns_clock_eq_latest hrun]
  have hnm : cs.state.nd.missedDeadline = false := by
    cases hm : cs.state.nd.missedDeadline
    · rfl
    · exact absurd hrec (linkConfig_missedDeadline_not_recoverable hrun hm _)
  obtain ⟨dropped, live, hperm, hdrop, hlive⟩ := inv.owed_nd_rel
  have hdrop_nil : dropped = [] := by
    cases hd : dropped with
    | nil => rfl
    | cons x rest =>
      exfalso
      exact linkConfig_dropped_not_recoverable inv hrun hperm hdrop
        (by rw [hd]; exact List.mem_cons_self) _ hclk_le hrec
  rw [hdrop_nil, List.nil_append] at hperm
  exact ⟨cs, hrun,
    LinkLayerProgress.quiescent_finished_state inv hw hw_max howed0 hnm hperm hlive htable_fresh⟩

#print axioms linkConfig_clock_eq_max
#print axioms linkConfigRuns_dadNonce_bound
#print axioms linkConfigRuns_agree
#print axioms linkConfig_missedDeadline_not_finishable
#print axioms linkConfig_missedDeadline_not_recoverable
#print axioms linkConfig_overdue_not_finishable
#print axioms linkConfig_overdue_not_recoverable
#print axioms linkConfig_dropped_not_recoverable
#print axioms linkConfig_not_overdue_recoverable
#print axioms linkConfig_at_of_normal_time_eq
#print axioms linkConfig_onTime_of_cleanAt
#print axioms finish_linkConfigRel
#print axioms LinkConfigRel.mark
#print axioms linkConfigRel_unblocked_spec
#print axioms linkConfigRel_quiescent_finished

end StackGlue.Poll
