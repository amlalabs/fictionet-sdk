import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Lemmas.Progress.Deadline

/-! # Progress, recoverability, `wake`, quiescence, and `linkRank` for `Link<Arrays>`

This file: `step_agree_send6`, `step_agree`, `runs_agree`, `runs_split_append`, `step_clock_eq`, `latest_append_singleton`, and more. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerProgress

theorem step_agree_send6 {c : _root_.Link.Calls.Config}
    {q₁ q₂ q₁' q₂' : _root_.Link.Calls.State}
    {t : Nat} {f : _root_.StackBoundary.Frame} {hop : Ip6} {r : _root_.Link.Eth.Request} {w : _root_.Link.Bytes}
    (h : StateAgree q₁ q₂)
    (h1 : _root_.Link.Calls.Step c q₁ (.send6 t f hop r w) q₁')
    (h2 : _root_.Link.Calls.Step c q₂ (.send6 t f hop r w) q₂') :
    StateAgree q₁' q₂' := by
  obtain ⟨-, -, -, -, -, -, -, -, m₁, hm1, hrest1⟩ := h1
  obtain ⟨-, -, -, -, -, -, -, -, m₂, hm2, hrest2⟩ := h2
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

theorem step_agree {c : _root_.Link.Calls.Config}
    {q₁ q₂ q₁' q₂' : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev}
    (h : StateAgree q₁ q₂)
    (h1 : _root_.Link.Calls.Step c q₁ e q₁')
    (h2 : _root_.Link.Calls.Step c q₂ e q₂') :
    StateAgree q₁' q₂' := by
  cases e with
  | station se =>
    obtain ⟨arp₁, m₁, hs1, hm1, rfl, -⟩ := h1
    obtain ⟨arp₂, m₂, hs2, hm2, rfl, -⟩ := h2
    have hst_eq : q₁.station c = q₂.station c := by simp [_root_.Link.Calls.State.station, h.addrs4_eq]
    rw [hst_eq, h.arp_eq] at hs1
    have harp := station_step_det hs1 hs2
    have hm : m₁ = m₂ := by
      cases se with
      | arp _ _ t _ _ | request t _ _ _ _ | flush t _ _ => exact h.missedAt_eq t hm1 hm2
      | bad _ _ | ip _ _ _ | arpBad _ _ _ | arpIgnored _ _ | reply _ _ | send _ _ | taken | holdBack | forget _ _ =>
        rw [hm1, hm2, h.missedDeadline_eq]
    exact { h with arp_eq := harp, missedDeadline_eq := hm }
  | ipv6DisabledDrop _ _ =>
    obtain ⟨-, -, -, -, rfl⟩ := h1; obtain ⟨-, -, -, -, rfl⟩ := h2; exact h
  | tick t =>
    obtain ⟨-, m₁, hm1, rfl⟩ := h1; obtain ⟨-, m₂, hm2, rfl⟩ := h2
    exact { h with arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq],
                   missedDeadline_eq := h.missedAt_eq t hm1 hm2 }
  | arpResolutionFailed _ =>
    obtain ⟨-, -, -, -, -, -, -, -, rfl⟩ := h1
    obtain ⟨-, -, -, -, -, -, -, -, rfl⟩ := h2
    exact { h with owedUp_perm := h.owedUp_perm.append_right _ }
  | nd _ _ _ _ _ _ _ => exact step_agree_nd h h1 h2
  | na t s reply opts ip icmp r w =>
    obtain ⟨-, -, -, pre₁, post₁, m₁, hna1, hm1, -, -, -, -, -, rfl⟩ := h1
    obtain ⟨-, -, -, pre₂, post₂, m₂, hna2, hm2, -, -, -, -, -, rfl⟩ := h2
    exact { h with
            arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq]
            owedNa_perm := perm_remove_middle h.owedNa_perm hna1 hna2
            missedDeadline_eq := h.missedAt_eq t hm1 hm2 }
  | dropUnresolvedNa t s =>
    obtain ⟨-, -, pre₁, post₁, m₁, hna1, hm1, -, -, -, rfl⟩ := h1
    obtain ⟨-, -, pre₂, post₂, m₂, hna2, hm2, -, -, -, rfl⟩ := h2
    exact { h with
            arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq]
            owedNa_perm := perm_remove_middle h.owedNa_perm hna1 hna2
            missedDeadline_eq := h.missedAt_eq t hm1 hm2 }
  | expireUnresolvedAnycastNa t s =>
    obtain ⟨-, -, pre₁, post₁, m₁, hna1, hm1, -, -, -, -, rfl⟩ := h1
    obtain ⟨-, -, pre₂, post₂, m₂, hna2, hm2, -, -, -, -, rfl⟩ := h2
    exact { h with
            arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq]
            owedNa_perm := perm_remove_middle h.owedNa_perm hna1 hna2
            missedDeadline_eq := h.missedAt_eq t hm1 hm2 }
  | ns t target act _ _ _ _ _ =>
    obtain ⟨-, -, -, -, -, -, -, m₁, hm1, rfl⟩ := h1
    obtain ⟨-, -, -, -, -, -, -, m₂, hm2, rfl⟩ := h2
    exact { h with
            arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq]
            owedNs_perm := h.owedNs_perm.erase (target, act)
            nsTimes_eq := by funext x; dsimp only; rw [h.nsTimes_eq]
            sent_eq := by funext x; dsimp only; rw [h.sent_eq]
            since_eq := by funext x; dsimp only; rw [h.since_eq]
            missedDeadline_eq := h.missedAt_eq t hm1 hm2 }
  | nsUnsendable t target act =>
    obtain ⟨-, -, -, -, m₁, hm1, rfl⟩ := h1
    obtain ⟨-, -, -, -, m₂, hm2, rfl⟩ := h2
    exact { h with
            arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq]
            owedNs_perm := h.owedNs_perm.erase (target, act)
            sent_eq := by funext x; dsimp only; rw [h.sent_eq]
            since_eq := by funext x; dsimp only; rw [h.since_eq]
            missedDeadline_eq := h.missedAt_eq t hm1 hm2 }
  | dadNs t a _ _ _ _ _ =>
    obtain ⟨-, -, -, d₁, ht1, -, -, -, -, -, m₁, hm1, rfl⟩ := h1
    obtain ⟨-, -, -, d₂, ht2, -, -, -, -, -, m₂, hm2, rfl⟩ := h2
    rw [h.test_eq, ht2] at ht1; cases ht1
    exact { h with
            arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq]
            own_eq := by simp [_root_.Link.Calls.NdState.setTest, h.own_eq]
            dadTimes_eq := by funext x; dsimp only; rw [h.dadTimes_eq]
            dadRefused_eq := by funext x; dsimp only; rw [h.dadRefused_eq]
            missedDeadline_eq := h.missedAt_eq t hm1 hm2 }
  | dadEnd t a =>
    obtain ⟨-, d₁, -, -, n₁', m₁, he1, hm1, rfl⟩ := h1
    obtain ⟨-, d₂, -, -, n₂', m₂, he2, hm2, rfl⟩ := h2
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
    obtain ⟨-, -, -, -, -, -, m₁, hm1, rfl⟩ := h1
    obtain ⟨-, -, -, -, -, -, m₂, hm2, rfl⟩ := h2
    exact { h with
            arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq]
            rs_eq := by dsimp only; rw [h.rs_eq]
            missedDeadline_eq := h.missedAt_eq t hm1 hm2 }
  | nud t a ev =>
    obtain ⟨-, -, -, m₁, hm1, rfl⟩ := h1
    obtain ⟨-, -, -, m₂, hm2, rfl⟩ := h2
    have hn := h.applyNud_agree c.resolutionOwedUp t a ev
    exact { hn with
            arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq]
            missedDeadline_eq := h.missedAt_eq t hm1 hm2 }
  | resolve t a =>
    obtain ⟨-, -, -, -, -, -, -, -, m₁, hm1, rfl⟩ := h1
    obtain ⟨-, -, -, -, -, -, -, -, m₂, hm2, rfl⟩ := h2
    have hact := (h.setEntry_agree t a (nudStep none (.send (q₂.nd.routers a).isSome)).1 false).act_agree a (nudStep none (.send (q₂.nd.routers a).isSome)).2
    rw [h.routers_eq]
    exact { hact with
            arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq]
            missedDeadline_eq := h.missedAt_eq t hm1 hm2 }
  | send6 t f hop r w => exact step_agree_send6 h h1 h2
  | collect t a =>
    obtain ⟨-, _, m₁, -, -, hm1, rfl⟩ := h1
    obtain ⟨-, _, m₂, -, -, hm2, rfl⟩ := h2
    have hse := h.setEntry_agree t a none false
    exact { hse with arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq],
                     missedDeadline_eq := h.missedAt_eq t hm1 hm2 }
  | collectDest d =>
    subst h1; subst h2
    exact { h with dest_eq := by dsimp only; rw [h.dest_eq] }
  | collectRouter t a =>
    obtain ⟨-, -, m₁, hm1, rfl⟩ := h1
    obtain ⟨-, -, m₂, hm2, rfl⟩ := h2
    exact { h with
            arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq]
            routers_eq := by funext x; dsimp only; rw [h.routers_eq]
            dest_eq := by dsimp only; rw [h.dest_eq]
            missedDeadline_eq := h.missedAt_eq t hm1 hm2 }
  | routerExpires t a =>
    obtain ⟨-, _, -, -, m₁, hm1, rfl⟩ := h1
    obtain ⟨-, _, -, -, m₂, hm2, rfl⟩ := h2
    exact { h with
            arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq]
            routers_eq := by funext x; dsimp only; rw [h.routers_eq]
            dest_eq := by dsimp only; rw [h.dest_eq]
            missedDeadline_eq := h.missedAt_eq t hm1 hm2 }
  | age t own' reports =>
    obtain ⟨-, -, m₁, hm1, rfl⟩ := h1
    obtain ⟨-, -, m₂, hm2, rfl⟩ := h2
    exact { h with
            arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq]
            own_eq := rfl
            owedNa_perm := by simp only [_root_.Link.Calls.filterAssignedNa]; exact h.owedNa_perm.filter _
            owedUp_perm := _root_.Link.Calls.pushOwedUp_perm h.owedUp_perm
            missedDeadline_eq := h.missedAt_eq t hm1 hm2 }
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
    rcases h1' with ⟨hc1, -, -, rfl⟩ | ⟨-, hc1, rfl⟩
    · rcases h2' with ⟨-, -, -, rfl⟩ | ⟨-, hc2, rfl⟩
      · exact { h with arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq],
                       missedDeadline_eq := hmeq }
      · exfalso
        cases rq with
        | withdraw _ => exact hc1.elim
        | install a _ pref val =>
          rcases hc1 with hinv | ⟨hsf, hpv⟩ | ⟨hcap, hno, hnd⟩
          · exact hinv hc2.1
          · rcases hc2.2.1 with hst | ⟨hp, hv⟩
            · rw [hsf] at hst; cases hst
            · rcases hpv with hp' | hv'
              · cases pref <;> simp at hp hp'
              · cases val <;> simp at hv hv'
          · rw [← h.own_eq, ← h.dups_eq] at hc2
            rcases hc2.2.2 with hf | ho | hd
            · rw [hcap] at hf; cases hf
            · simp [ho] at hno
            · simp [hd] at hnd
    · rcases h2' with ⟨hc2, -, -, rfl⟩ | ⟨-, -, rfl⟩
      · exfalso
        cases rq with
        | withdraw _ => exact hc2.elim
        | install a _ pref val =>
          rcases hc2 with hinv | ⟨hsf, hpv⟩ | ⟨hcap, hno, hnd⟩
          · exact hinv hc1.1
          · rcases hc1.2.1 with hst | ⟨hp, hv⟩
            · rw [hsf] at hst; cases hst
            · rcases hpv with hp' | hv'
              · cases pref <;> simp at hp hp'
              · cases val <;> simp at hv hv'
          · rw [h.own_eq, h.dups_eq] at hc1
            rcases hc1.2.2 with hf | ho | hd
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
                missedDeadline_eq := hmeq }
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
      obtain ⟨-, -, -, d₁, -, -, -, m₁, hm1, rfl⟩ := h1
      obtain ⟨-, -, -, d₂, -, -, -, m₂, hm2, rfl⟩ := h2
      exact { h with
              arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq]
              dadRefused_eq := by simp [h.dadRefused_eq]
              missedDeadline_eq := h.missedAt_eq t hm1 hm2 }
    | keep => rw [_root_.Link.Calls.stepOwn_iff_step _ _ _ _ (fun _ _ h => by cases h)] at h1 h2; subst h1; subst h2; exact h
    | reply _ _ | request _ _ _ _ _ | na _ _ _ _ _ _ _ _
    | ns _ _ _ _ _ _ _ _ | rs _ _ _ _ _ _ =>
      rw [_root_.Link.Calls.stepOwn_iff_step _ _ _ _ (fun _ _ h => by cases h)] at h1 h2
      exact step_agree h h1 h2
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
        exact step_agree (ih r1 r2) s1 s2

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
    obtain ⟨arp', -, hs, -, rfl, -⟩ := h
    cases se with
    | bad _ _ => rw [hs.2]
    | ip _ _ _ => rw [hs.2.2.2]
    | arp _ _ t _ _ => rw [hs.2.2.2.2.2.2]
    | arpBad _ _ _ => rw [hs.2.2.2]
    | arpIgnored _ _ => rw [hs.2.2.2]
    | reply _ _ => obtain ⟨_, _, -, -, rfl⟩ := hs; rfl
    | request t _ _ _ _ => rw [hs.2.2.2.2.2]
    | send _ _ => rw [hs.2]
    | flush t _ _ => rw [hs.2.2.2]
    | taken => rw [hs]
    | holdBack => rw [hs.2]
    | forget _ _ => rw [hs.2.2]
  | ipv6DisabledDrop _ _ => obtain ⟨-, -, -, -, rfl⟩ := h; rfl
  | tick t => obtain ⟨-, -, -, rfl⟩ := h; rfl
  | arpResolutionFailed _ => obtain ⟨-, -, -, -, -, -, -, -, rfl⟩ := h; rfl
  | nd _ _ t _ _ out _ =>
    obtain ⟨-, -, -, -, -, _, -, hrest⟩ := h
    cases out with
    | discard => obtain ⟨-, rfl⟩ := hrest; rfl
    | accept _ _ => obtain ⟨_, -, -, rfl⟩ := hrest; rfl
    | routerRedirect => cases hrest
  | na t _ _ _ _ _ _ _ => obtain ⟨-, -, -, _, _, _, -, -, -, -, -, -, -, rfl⟩ := h; rfl
  | dropUnresolvedNa t _ => obtain ⟨-, -, _, _, _, -, -, -, -, -, rfl⟩ := h; rfl
  | expireUnresolvedAnycastNa t _ => obtain ⟨-, -, _, _, _, -, -, -, -, -, -, rfl⟩ := h; rfl
  | ns t _ _ _ _ _ _ _ => obtain ⟨-, -, -, -, -, -, -, _, -, rfl⟩ := h; rfl
  | nsUnsendable t _ _ => obtain ⟨-, -, -, -, _, -, rfl⟩ := h; rfl
  | dadNs t _ _ _ _ _ _ => obtain ⟨-, -, -, _, -, -, -, -, -, -, _, -, rfl⟩ := h; rfl
  | dadEnd t _ => obtain ⟨-, _, -, -, _, _, -, -, rfl⟩ := h; rfl
  | rs t _ _ _ _ _ => obtain ⟨-, -, -, -, -, -, _, -, rfl⟩ := h; rfl
  | nud t _ _ => obtain ⟨-, -, -, _, -, rfl⟩ := h; rfl
  | resolve t _ => obtain ⟨-, -, -, -, -, -, -, -, _, -, rfl⟩ := h; rfl
  | send6 t _ hop _ _ =>
    obtain ⟨-, -, -, -, -, -, -, -, _, -, hrest⟩ := h
    dsimp only at hrest
    by_cases hmc : isMulticast hop = true
    · simp only [hmc, ↓reduceIte] at hrest; subst hrest; split <;> rfl
    · simp only [hmc, Bool.false_eq_true, ↓reduceIte] at hrest
      obtain ⟨_, _, -, -, -, -, rfl⟩ := hrest; split <;> rfl
  | collect t _ => obtain ⟨-, _, _, -, -, -, rfl⟩ := h; rfl
  | collectDest _ => subst h; rfl
  | collectRouter t _ => obtain ⟨-, -, _, -, rfl⟩ := h; rfl
  | routerExpires t _ => obtain ⟨-, _, -, -, _, -, rfl⟩ := h; rfl
  | age t _ _ => obtain ⟨-, -, _, -, rfl⟩ := h; rfl
  | address4 rq =>
    cases rq with
    | install _ => subst h; split <;> rfl
    | withdraw _ => subst h; rfl
  | request t _ _ _ =>
    obtain ⟨-, _, -, hrest⟩ := h
    rcases hrest with ⟨-, -, -, rfl⟩ | ⟨-, -, rfl⟩ <;> rfl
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
      obtain ⟨-, -, -, d, -, -, -, m, -, rfl⟩ := h; rfl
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

/-! ## Section 2: Constructive ND Ethernet encoding builders -/

theorem u16_length (n : Nat) : (_root_.Link.u16 n).length = 2 := by
  rw [_root_.Link.u16_eq]; rfl

theorem byteAt_append_left_lt {a b : _root_.Link.Bytes} {i : Nat} (hi : i < a.length) :
    _root_.Link.byteAt (a ++ b) i = _root_.Link.byteAt a i := by
  unfold _root_.Link.byteAt
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem byteAt_append_right_ge {a b : _root_.Link.Bytes} {i : Nat} (hi : a.length ≤ i) :
    _root_.Link.byteAt (a ++ b) i = _root_.Link.byteAt b (i - a.length) := by
  unfold _root_.Link.byteAt
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

theorem ip6At_append_right_ge {a b : _root_.Link.Bytes} {i : Nat} (hi : a.length ≤ i) :
    ip6At (a ++ b) i = ip6At b (i - a.length) := by
  apply Vector.ext
  intro j hj
  simp only [ip6At, Vector.getElem_ofFn, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega), show i + j - a.length = (i - a.length) + j by omega]

theorem ip6At_of_toList (v : Ip6) (rest : _root_.Link.Bytes) :
    ip6At (v.toList ++ rest) 0 = v := by
  apply Vector.ext
  intro j hj
  simp only [ip6At, Vector.getElem_ofFn, Nat.zero_add, List.getD_eq_getElem?_getD]
  have hlt : j < v.toList.length := by simp [hj]
  rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
  simp

theorem encodes_in_eth_of_encodes {s : Sender} {cause : Cause} {body : Body}
    {opts : List RawOption} {ip : IpFields} {icmp : _root_.Link.Bytes} {dstMac : Mac}
    (henc : _root_.Link.Nd.Encodes s cause body opts ip icmp)
    (hext : ip.extensionHeaders = []) (hsec : ip.securityOverhead = 0)
    (hcdst : ip.checksumDestination = none)
    (hmcast : isMulticast ip.dst = true → dstMac = multicastMac ip.dst) :
    ∃ r w, r.dst = dstMac ∧ EncodesInEthernet s cause body opts ip icmp r w := by
  have hwf : s.WellFormed := henc.1
  have hhop : ip.hopLimit = 255 := henc.2.2.2.2.2.2.2.2.2.1
  have hmtu_le : ip.packetSize icmp.length ≤ s.linkMtu := henc.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmtu_max : s.linkMtu ≤ maxEthernetMtu := hwf.2.1
  have hpsize : ip.packetSize icmp.length = 40 + icmp.length := by
    simp [IpFields.packetSize, hext, hsec]
  have hicmp_le : icmp.length ≤ 1460 := by
    have : maxEthernetMtu = 1500 := rfl
    omega
  let hdr : _root_.Link.Bytes :=
    [0x60, 0, 0, 0] ++ _root_.Link.u16 icmp.length ++ [58, 255] ++ ip.src.toList ++ ip.dst.toList
  let pkt : _root_.Link.Bytes := hdr ++ icmp
  let r : Request := ⟨dstMac, s.mac, none, .typed etherTypeIPv6 pkt⟩
  have hhdr_len : hdr.length = 40 := by
    simp [hdr, u16_length]
  have hpkt_len : pkt.length = 40 + icmp.length := by
    simp [pkt, hhdr_len]
  have hsend : _root_.Link.Model.sendable r = true := by
    simp only [_root_.Link.Model.sendable, r, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq]
    have hhl := _root_.Link.Eth.header_length ⟨dstMac, s.mac, none, .typed etherTypeIPv6 pkt⟩
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hhl
    refine ⟨⟨⟨hwf.2.2.1, ?_⟩, ?_⟩, trivial⟩
    · rw [hhl]; simp only [Client.data, hpkt_len, FrameLimit.withoutFcs]; omega
    · exact ⟨⟨by decide, by decide⟩, by decide⟩
  have heth : _root_.Link.Eth.Encodes r (_root_.Link.Model.frame r) :=
    (_root_.Link.Model.encodes_frame hsend).1
  have hmatch : Ipv6PacketMatches {} true ip icmp pkt := by
    refine ⟨hdr, icmp, none, rfl, hhdr_len, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hcdst⟩
    · simp [hdr, _root_.Link.byteAt]
    · have h4 : _root_.Link.be16At hdr 4 = icmp.length := by
        have h1 : hdr = [0x60, 0, 0, 0] ++ (_root_.Link.u16 icmp.length ++ ([58, 255] ++ ip.src.toList ++ ip.dst.toList)) := by
          simp [hdr, List.append_assoc]
        rw [h1]
        have hlen4 : ([0x60, 0, 0, 0] : _root_.Link.Bytes).length = 4 := rfl
        have := _root_.Link.be16At_append_right [0x60, 0, 0, 0]
          (_root_.Link.u16 icmp.length ++ ([58, 255] ++ ip.src.toList ++ ip.dst.toList)) 0
        rw [hlen4, Nat.add_zero] at this
        rw [this, _root_.Link.be16At_u16 icmp.length (by omega)]
      exact h4
    · have h7 : _root_.Link.byteAt hdr 7 = 255 := by
        have h1 : hdr = ([0x60, 0, 0, 0] ++ _root_.Link.u16 icmp.length) ++ ([58, 255] ++ ip.src.toList ++ ip.dst.toList) := by
          simp [hdr, List.append_assoc]
        rw [h1, byteAt_append_right_ge (by simp [u16_length])]
        simp [u16_length, _root_.Link.byteAt]
      rw [h7, hhop]
    · have h8 : ip6At hdr 8 = ip.src := by
        have h1 : hdr = ([0x60, 0, 0, 0] ++ _root_.Link.u16 icmp.length ++ [58, 255]) ++ (ip.src.toList ++ ip.dst.toList) := by
          simp [hdr, List.append_assoc]
        rw [h1, ip6At_append_right_ge (by simp [u16_length])]
        have hlen8 : ([0x60, 0, 0, 0] ++ _root_.Link.u16 icmp.length ++ [58, 255]).length = 8 := by
          simp [u16_length]
        rw [hlen8, Nat.sub_self, ip6At_of_toList]
      exact h8
    · have h24 : ip6At hdr 24 = ip.dst := by
        have h1 : hdr = ([0x60, 0, 0, 0] ++ _root_.Link.u16 icmp.length ++ [58, 255] ++ ip.src.toList) ++ (ip.dst.toList ++ []) := by
          simp [hdr, List.append_assoc]
        rw [h1, ip6At_append_right_ge (by simp [u16_length])]
        have hlen24 : ([0x60, 0, 0, 0] ++ _root_.Link.u16 icmp.length ++ [58, 255] ++ ip.src.toList).length = 24 := by
          simp [u16_length]
        rw [hlen24, Nat.sub_self, ip6At_of_toList]
      exact h24
    · have h6 : _root_.Link.byteAt hdr 6 = 58 := by
        have h1 : hdr = ([0x60, 0, 0, 0] ++ _root_.Link.u16 icmp.length) ++ ([58, 255] ++ ip.src.toList ++ ip.dst.toList) := by
          simp [hdr, List.append_assoc]
        rw [h1, byteAt_append_right_ge (by simp [u16_length])]
        simp [u16_length, _root_.Link.byteAt]
      rw [h6, hext, hsec]
      exact .upper true
    · simp [hext, hsec]
  exact ⟨r, _root_.Link.Model.frame r, rfl, henc, rfl, ⟨⟨pkt, rfl⟩, rfl, hmcast⟩, heth,
    pkt, rfl, hmatch, Or.inl hsec⟩

theorem solicitedNode_not_unspecified (a : Ip6) : isUnspecified (solicitedNode a) = false := by
  unfold isUnspecified
  rw [List.all_eq_false]
  refine ⟨(solicitedNode a).toList[0]'(by simp), List.getElem_mem _, ?_⟩
  simp [solicitedNode]

theorem solicitedNode_not_loopback (a : Ip6) : isLoopback (solicitedNode a) = false := by
  unfold isLoopback
  apply beq_false_of_ne
  intro h
  have h0 := congrArg (fun v : Ip6 => v[0]) h
  simp [solicitedNode, loopback] at h0

theorem solicitedNode_is_multicast (a : Ip6) : isMulticast (solicitedNode a) = true := by
  simp [isMulticast, solicitedNode]

theorem solicitedNode_is_solicitedNode (a : Ip6) : isSolicitedNode (solicitedNode a) = true := by
  unfold isSolicitedNode
  apply beq_iff_eq.mpr
  apply Vector.ext
  intro j hj
  simp only [solicitedNode, Vector.getElem_ofFn]
  split
  · rfl
  · simp [List.getD_eq_getElem?_getD, Vector.getElem?_toList, hj, ‹¬ j < 13›]

theorem allNodes_props :
    isUnspecified allNodes = false ∧ isLoopback allNodes = false ∧ isMulticast allNodes = true := by
  decide

theorem checksum_build (ip : IpFields) (body : Body) (opts : List RawOption) :
    let icmp := build ip body opts
    _root_.Link.be16At icmp 2 = checksumFor ip icmp := by
  dsimp only [build]
  set z := unsummed body opts
  have hz_ge : 4 ≤ z.length := by simp [z, unsummed]
  have ht2 : z.take 2 = [UInt8.ofNat body.kind.type, 0] := by simp [z, unsummed]
  have ht2_len : (z.take 2).length = 2 := by rw [ht2]; rfl
  have hu16_len : (_root_.Link.u16 (checksumFor ip z)).length = 2 := u16_length _
  have hlen : (z.take 2 ++ _root_.Link.u16 (checksumFor ip z) ++ z.drop 4).length = z.length := by
    simp [ht2_len, hu16_len]; omega
  have hcs_lt : checksumFor ip z < 65536 := by
    unfold checksumFor; dsimp only; omega
  have hbe : _root_.Link.be16At (z.take 2 ++ _root_.Link.u16 (checksumFor ip z) ++ z.drop 4) 2 =
      checksumFor ip z := by
    rw [List.append_assoc]
    have h1 := _root_.Link.be16At_append_right (z.take 2)
      (_root_.Link.u16 (checksumFor ip z) ++ z.drop 4) 0
    rw [ht2_len, Nat.add_zero] at h1
    rw [h1, _root_.Link.be16At_u16 _ hcs_lt]
  have hcs_eq : checksumFor ip (z.take 2 ++ _root_.Link.u16 (checksumFor ip z) ++ z.drop 4) =
      checksumFor ip z := by
    set cs := checksumFor ip z
    have ht : (z.take 2 ++ _root_.Link.u16 cs ++ z.drop 4).take 2 = z.take 2 := by
      rw [List.append_assoc, List.take_left' ht2_len]
    have hd : (z.take 2 ++ _root_.Link.u16 cs ++ z.drop 4).drop 4 = z.drop 4 := by
      exact List.drop_left' (by simp [ht2_len, hu16_len])
    change 0xFFFF - onesSum (pseudoHeader ip.src ip.pseudoDestination
        (z.take 2 ++ _root_.Link.u16 cs ++ z.drop 4).length ++
        ((z.take 2 ++ _root_.Link.u16 cs ++ z.drop 4).take 2 ++ [0, 0] ++
          (z.take 2 ++ _root_.Link.u16 cs ++ z.drop 4).drop 4)) = cs
    rw [hlen, ht, hd]
    rfl
  rw [hbe, hcs_eq]

theorem build_common_ns (ip : IpFields) (target : Ip6) (opts : List RawOption) :
    let icmp := build ip (.ns target) opts
    icmp.length = 24 + (opts.flatMap RawOption.bytes).length ∧
    _root_.Link.byteAt icmp 0 = Kind.neighborSolicitation.type ∧
    _root_.Link.byteAt icmp 1 = 0 ∧
    bodyOf .neighborSolicitation icmp = .ns target ∧
    icmp.drop 24 = opts.flatMap RawOption.bytes ∧
    fixedReservedZero .neighborSolicitation icmp ∧
    _root_.Link.be16At icmp 2 = checksumFor ip icmp := by
  dsimp only
  set z := unsummed (.ns target) opts
  set icmp := build ip (.ns target) opts
  have ht2 : z.take 2 = [UInt8.ofNat 135, 0] := rfl
  have hd4 : z.drop 4 = [0, 0, 0, 0] ++ target.toList ++ opts.flatMap RawOption.bytes := by
    simp [z, unsummed, afterChecksum]
  have hicmp_eq : icmp = [UInt8.ofNat 135, 0] ++ _root_.Link.u16 (checksumFor ip z) ++
      ([0, 0, 0, 0] ++ target.toList ++ opts.flatMap RawOption.bytes) := by
    simp [icmp, build, z, ht2, hd4]
  have h4_len : ([UInt8.ofNat 135, 0] ++ _root_.Link.u16 (checksumFor ip z)).length = 4 := by
    simp [u16_length]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, checksum_build ip (.ns target) opts⟩
  · rw [hicmp_eq]; simp [u16_length]; omega
  · rw [hicmp_eq, List.append_assoc, byteAt_append_left_lt (by decide)]; decide
  · rw [hicmp_eq, List.append_assoc, byteAt_append_left_lt (by decide)]; decide
  · simp only [bodyOf, Body.ns.injEq]
    rw [hicmp_eq]
    have h8 : ([UInt8.ofNat 135, 0] ++ _root_.Link.u16 (checksumFor ip z) ++ [0, 0, 0, 0]).length = 8 := by
      simp [u16_length]
    have hrew : [UInt8.ofNat 135, 0] ++ _root_.Link.u16 (checksumFor ip z) ++
        ([0, 0, 0, 0] ++ target.toList ++ opts.flatMap RawOption.bytes) =
        ([UInt8.ofNat 135, 0] ++ _root_.Link.u16 (checksumFor ip z) ++ [0, 0, 0, 0]) ++
        (target.toList ++ opts.flatMap RawOption.bytes) := by
      simp [List.append_assoc]
    rw [hrew, ip6At_append_right_ge (by omega), h8, Nat.sub_self, ip6At_of_toList]
  · rw [hicmp_eq]
    have hrew : [UInt8.ofNat 135, 0] ++ _root_.Link.u16 (checksumFor ip z) ++
        ([0, 0, 0, 0] ++ target.toList ++ opts.flatMap RawOption.bytes) =
        ([UInt8.ofNat 135, 0] ++ _root_.Link.u16 (checksumFor ip z) ++ [0, 0, 0, 0] ++ target.toList) ++
        opts.flatMap RawOption.bytes := by
      simp [List.append_assoc]
    rw [hrew]
    exact List.drop_left' (by simp [u16_length])
  · intro i hi4 hi8
    rw [hicmp_eq, byteAt_append_right_ge (by omega), h4_len]
    obtain rfl | rfl | rfl | rfl : i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    all_goals simp [_root_.Link.byteAt]

theorem build_common_na (ip : IpFields) (r so o : Bool) (target : Ip6) (opts : List RawOption) :
    let icmp := build ip (.na r so o target) opts
    icmp.length = 24 + (opts.flatMap RawOption.bytes).length ∧
    _root_.Link.byteAt icmp 0 = Kind.neighborAdvertisement.type ∧
    _root_.Link.byteAt icmp 1 = 0 ∧
    bodyOf .neighborAdvertisement icmp = .na r so o target ∧
    icmp.drop 24 = opts.flatMap RawOption.bytes ∧
    fixedReservedZero .neighborAdvertisement icmp ∧
    _root_.Link.be16At icmp 2 = checksumFor ip icmp := by
  dsimp only
  set z := unsummed (.na r so o target) opts
  set icmp := build ip (.na r so o target) opts
  let flags : UInt8 := UInt8.ofNat ((if r then 128 else 0) + (if so then 64 else 0) + (if o then 32 else 0))
  have ht2 : z.take 2 = [UInt8.ofNat 136, 0] := rfl
  have hd4 : z.drop 4 = [flags, 0, 0, 0] ++ target.toList ++ opts.flatMap RawOption.bytes := by
    simp [z, unsummed, afterChecksum, flags]
  have hicmp_eq : icmp = [UInt8.ofNat 136, 0] ++ _root_.Link.u16 (checksumFor ip z) ++
      ([flags, 0, 0, 0] ++ target.toList ++ opts.flatMap RawOption.bytes) := by
    simp [icmp, build, z, ht2, hd4]
  have h4_len : ([UInt8.ofNat 136, 0] ++ _root_.Link.u16 (checksumFor ip z)).length = 4 := by
    simp [u16_length]
  have hb4 : _root_.Link.byteAt icmp 4 = (if r then 128 else 0) + (if so then 64 else 0) + (if o then 32 else 0) := by
    rw [hicmp_eq, byteAt_append_right_ge (by omega), h4_len]
    simp only [Nat.sub_self, List.cons_append, _root_.Link.byteAt, List.getD_cons_zero, flags,
      UInt8.toNat_ofNat]
    cases r <;> cases so <;> cases o <;> decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, checksum_build ip (.na r so o target) opts⟩
  · rw [hicmp_eq]; simp [u16_length]; omega
  · rw [hicmp_eq, List.append_assoc, byteAt_append_left_lt (by decide)]; decide
  · rw [hicmp_eq, List.append_assoc, byteAt_append_left_lt (by decide)]; decide
  · simp only [bodyOf, Body.na.injEq, hb4]
    refine ⟨?_, ?_, ?_, ?_⟩
    · cases r <;> cases so <;> cases o <;> decide
    · cases r <;> cases so <;> cases o <;> decide
    · cases r <;> cases so <;> cases o <;> decide
    · rw [hicmp_eq]
      have h8 : ([UInt8.ofNat 136, 0] ++ _root_.Link.u16 (checksumFor ip z) ++ [flags, 0, 0, 0]).length = 8 := by
        simp [u16_length]
      have hrew : [UInt8.ofNat 136, 0] ++ _root_.Link.u16 (checksumFor ip z) ++
          ([flags, 0, 0, 0] ++ target.toList ++ opts.flatMap RawOption.bytes) =
          ([UInt8.ofNat 136, 0] ++ _root_.Link.u16 (checksumFor ip z) ++ [flags, 0, 0, 0]) ++
          (target.toList ++ opts.flatMap RawOption.bytes) := by
        simp [List.append_assoc]
      rw [hrew, ip6At_append_right_ge (by omega), h8, Nat.sub_self, ip6At_of_toList]
  · rw [hicmp_eq]
    have hrew : [UInt8.ofNat 136, 0] ++ _root_.Link.u16 (checksumFor ip z) ++
        ([flags, 0, 0, 0] ++ target.toList ++ opts.flatMap RawOption.bytes) =
        ([UInt8.ofNat 136, 0] ++ _root_.Link.u16 (checksumFor ip z) ++ [flags, 0, 0, 0] ++ target.toList) ++
        opts.flatMap RawOption.bytes := by
      simp [List.append_assoc]
    rw [hrew]
    exact List.drop_left' (by simp [u16_length])
  · refine ⟨?_, fun i hi5 hi8 => ?_⟩
    · rw [hb4]; cases r <;> cases so <;> cases o <;> decide
    · rw [hicmp_eq, byteAt_append_right_ge (by omega), h4_len]
      obtain rfl | rfl | rfl : i = 5 ∨ i = 6 ∨ i = 7 := by omega
      all_goals simp [_root_.Link.byteAt]

/-- What `build_dadNs_encodes` gives about `opts`, `ip`, `icmp`, `r`, `w`. -/
structure BuildDadNsEncodesPost (s : Sender) (target : Ip6) (opts : List _root_.Link.Nd.RawOption) (ip : _root_.Link.Nd.IpFields) (icmp : _root_.Link.Bytes) (r : _root_.Link.Eth.Request) (w : _root_.Link.Bytes) : Prop where
  src_eq : ip.src = unspecified
  dst_eq : ip.dst = solicitedNode target
  encodes : EncodesInEthernet s .none (.ns target) opts ip icmp r w

theorem build_dadNs_encodes {s : Sender} (hwf : s.WellFormed)
    {target : Ip6} (htent : s.dadInProgress target) :
    ∃ opts ip icmp r w, BuildDadNsEncodesPost s target opts ip icmp r w := by
  let ip : IpFields := ⟨unspecified, solicitedNode target, 255, [], 0, none⟩
  let icmp := build ip (.ns target) []
  obtain ⟨hlen, h0, h1, hbody, hdrop, hres, hcs⟩ := build_common_ns ip target []
  have htarget_ok := hwf.2.2.2.1 target (Or.inr (Or.inr htent))
  have hlen24 : icmp.length = 24 := by simpa [icmp] using hlen
  have henc : _root_.Link.Nd.Encodes s .none (.ns target) [] ip icmp := by
    refine ⟨hwf, by simp [Body.kind, Kind.fixedLen, hlen24], h0, h1, hbody, hdrop, hres, hcs,
      (by simp), rfl, solicitedNode_not_unspecified target, solicitedNode_not_loopback target,
      (by simp only [ip]; decide), ?_, ?_⟩
    · have := hwf.1
      simp only [IpFields.packetSize, ip, hlen24, List.length_nil, minLinkMtu] at this ⊢
      omega
    · refine ⟨Or.inr ⟨by simp only [ip]; decide, htent⟩, Or.inl rfl, htarget_ok.2.2, htarget_ok.1, htarget_ok.2.1,
        fun _ => ⟨by simp [hasOption], solicitedNode_is_solicitedNode target⟩,
        fun h => by
          have hu : isUnspecified unspecified = true := by decide
          simp [ip, hu] at h⟩
  obtain ⟨r, w, -, heie⟩ := encodes_in_eth_of_encodes (dstMac := multicastMac (solicitedNode target))
    henc rfl rfl rfl (fun _ => rfl)
  exact ⟨[], ip, icmp, r, w, { src_eq := rfl, dst_eq := rfl, encodes := heie }⟩

/-- What `build_ns_multicast_encodes` gives about `opts`, `ip`, `icmp`, `r`, `w`. -/
structure BuildNsMulticastEncodesPost (s : Sender) (src : Ip6) (target : Ip6) (opts : List _root_.Link.Nd.RawOption) (ip : _root_.Link.Nd.IpFields) (icmp : _root_.Link.Bytes) (r : _root_.Link.Eth.Request) (w : _root_.Link.Bytes) : Prop where
  src_eq : ip.src = src
  dst_eq : ip.dst = solicitedNode target
  encodes : EncodesInEthernet s .none (.ns target) opts ip icmp r w

theorem build_ns_multicast_encodes {s : Sender} (hwf : s.WellFormed)
    {src target : Ip6} (hsrc : s.assigned src)
    (ht_unspec : isUnspecified target = false)
    (ht_loop : isLoopback target = false)
    (ht_mcast : isMulticast target = false) :
    ∃ opts ip icmp r w, BuildNsMulticastEncodesPost s src target opts ip icmp r w := by
  let opt : RawOption := ⟨optSourceLinkAddr, 1, s.mac.toList⟩
  let ip : IpFields := ⟨src, solicitedNode target, 255, [], 0, none⟩
  let icmp := build ip (.ns target) [opt]
  obtain ⟨hlen, h0, h1, hbody, hdrop, hres, hcs⟩ := build_common_ns ip target [opt]
  have hsrc_ok := hwf.2.2.2.1 src (Or.inl hsrc)
  have hlen32 : icmp.length = 32 := by
    simpa [icmp, opt, RawOption.bytes] using hlen
  have henc : _root_.Link.Nd.Encodes s .none (.ns target) [opt] ip icmp := by
    refine ⟨hwf, by simp [Body.kind, Kind.fixedLen, hlen32], h0, h1, hbody, hdrop, hres, hcs,
      ?_, rfl, solicitedNode_not_unspecified target, solicitedNode_not_loopback target,
      hsrc_ok.2.1, ?_, ?_⟩
    · intro o ho
      simp only [List.mem_singleton] at ho; subst ho
      refine ⟨?_, ?_⟩
      · refine ⟨by simp [opt, optSourceLinkAddr], by simp [opt], by simp [opt], by simp [opt],
          fun _ => ⟨rfl, by simp [opt]⟩,
          fun h => by simp [opt, optSourceLinkAddr, optPrefixInfo] at h,
          fun h => by simp [opt, optSourceLinkAddr, optRedirectedHeader] at h,
          fun h => by simp [opt, optSourceLinkAddr, optMtu] at h⟩
      · exact ⟨fun _ => rfl, fun h => by simp [opt, optSourceLinkAddr, optTargetLinkAddr] at h⟩
    · have := hwf.1
      simp only [IpFields.packetSize, ip, hlen32, List.length_nil, minLinkMtu] at this ⊢
      omega
    · refine ⟨Or.inl hsrc, Or.inl rfl, ht_mcast, ht_unspec, ht_loop,
        fun h => by simp [ip, hsrc_ok.1] at h,
        fun _ _ => by simp [hasOption, opt]⟩
  obtain ⟨r, w, -, heie⟩ := encodes_in_eth_of_encodes (dstMac := multicastMac (solicitedNode target))
    henc rfl rfl rfl (fun _ => rfl)
  exact ⟨[opt], ip, icmp, r, w, { src_eq := rfl, dst_eq := rfl, encodes := heie }⟩

/-- What `build_ns_unicast_encodes` gives about `opts`, `ip`, `icmp`, `r`, `w`. -/
structure BuildNsUnicastEncodesPost (s : Sender) (src : Ip6) (target : Ip6) (dstMac : Mac) (opts : List _root_.Link.Nd.RawOption) (ip : _root_.Link.Nd.IpFields) (icmp : _root_.Link.Bytes) (r : _root_.Link.Eth.Request) (w : _root_.Link.Bytes) : Prop where
  src_eq : ip.src = src
  dst_eq : ip.dst = target
  mac_eq : r.dst = dstMac
  encodes : EncodesInEthernet s .none (.ns target) opts ip icmp r w

theorem build_ns_unicast_encodes {s : Sender} (hwf : s.WellFormed)
    {src target : Ip6} {dstMac : Mac} (hsrc : s.assigned src)
    (ht_unspec : isUnspecified target = false)
    (ht_loop : isLoopback target = false)
    (ht_mcast : isMulticast target = false) :
    ∃ opts ip icmp r w, BuildNsUnicastEncodesPost s src target dstMac opts ip icmp r w := by
  let ip : IpFields := ⟨src, target, 255, [], 0, none⟩
  let icmp := build ip (.ns target) []
  obtain ⟨hlen, h0, h1, hbody, hdrop, hres, hcs⟩ := build_common_ns ip target []
  have hsrc_ok := hwf.2.2.2.1 src (Or.inl hsrc)
  have hlen24 : icmp.length = 24 := by simpa [icmp] using hlen
  have henc : _root_.Link.Nd.Encodes s .none (.ns target) [] ip icmp := by
    refine ⟨hwf, by simp [Body.kind, Kind.fixedLen, hlen24], h0, h1, hbody, hdrop, hres, hcs,
      (by simp), rfl, ht_unspec, ht_loop, hsrc_ok.2.1, ?_, ?_⟩
    · have := hwf.1
      simp only [IpFields.packetSize, ip, hlen24, List.length_nil, minLinkMtu] at this ⊢
      omega
    · refine ⟨Or.inl hsrc, Or.inr rfl, ht_mcast, ht_unspec, ht_loop,
        fun h => by simp [ip, hsrc_ok.1] at h,
        fun _ hm => by simp [ip, ht_mcast] at hm⟩
  obtain ⟨r, w, hrdst, heie⟩ := encodes_in_eth_of_encodes (dstMac := dstMac)
    henc rfl rfl rfl (fun hm => by simp [ip, ht_mcast] at hm)
  exact ⟨[], ip, icmp, r, w, { src_eq := rfl, dst_eq := rfl, mac_eq := hrdst, encodes := heie }⟩

theorem isUnspecified_iff_eq (a : Ip6) : isUnspecified a = true ↔ a = unspecified := by
  constructor
  · intro h
    unfold isUnspecified at h
    rw [List.all_eq_true] at h
    apply Vector.ext
    intro j hj
    have hj' : a.toList[j]'(by simp [hj]) ∈ a.toList := List.getElem_mem _
    have h0 := beq_iff_eq.mp (h _ hj')
    simpa [unspecified] using h0
  · intro h; subst h; decide

end LinkLayerProgress
