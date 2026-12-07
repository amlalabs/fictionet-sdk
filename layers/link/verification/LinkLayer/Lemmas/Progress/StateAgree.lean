import LinkLayer.Lemmas.Progress.Deadline
import LinkLayer.Record.Clause.Calls
import LinkLayer.Record.Clause.Station

/-! # `StateAgree`: two host states that agree on everything a step reads

This file: `StateAgree`, its projections, `station_step_det`, the agreement lemmas for the neighbor cache updates, `ends_agree`, `step_agree_nd`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerProgress

/-! ### Log determinism (`StateAgree`, `runs_agree`) and full `not_recoverable` theorems -/

/-- Two `Link.Calls.State` values agree on everything observable in `Overdue`,
`missedDeadline`, `Done`, and `Step` transitions (everything except the randomly
sampled `vars.reachableTime` and list ordering of `owedNa`/`owedNs`/`owedUp`). -/
structure StateAgree (q₁ q₂ : _root_.Link.Calls.State) : Prop where
  arp_eq : q₁.arp = q₂.arp
  addrs4_eq : q₁.addrs4 = q₂.addrs4
  dups_eq : q₁.dups = q₂.dups
  cache_eq : q₁.nd.cache = q₂.nd.cache
  since_eq : q₁.nd.since = q₂.nd.since
  sent_eq : q₁.nd.sent = q₂.nd.sent
  own_eq : q₁.nd.own = q₂.nd.own
  started_eq : q₁.nd.started = q₂.nd.started
  dadTimes_eq : q₁.nd.dadTimes = q₂.nd.dadTimes
  routers_eq : q₁.nd.routers = q₂.nd.routers
  dest_eq : q₁.nd.dest = q₂.nd.dest
  linkMtu_eq : q₁.nd.vars.linkMtu = q₂.nd.vars.linkMtu
  curHopLimit_eq : q₁.nd.vars.curHopLimit = q₂.nd.vars.curHopLimit
  baseReachable_eq : q₁.nd.vars.baseReachableTime = q₂.nd.vars.baseReachableTime
  retransTimer_eq : q₁.nd.vars.retransTimer = q₂.nd.vars.retransTimer
  owedNa_perm : q₁.nd.owedNa.Perm q₂.nd.owedNa
  owedNs_perm : q₁.nd.owedNs.Perm q₂.nd.owedNs
  nsTimes_eq : q₁.nd.nsTimes = q₂.nd.nsTimes
  rs_eq : q₁.nd.rs = q₂.nd.rs
  ras_eq : q₁.nd.ras = q₂.nd.ras
  enabled_eq : q₁.nd.enabled = q₂.nd.enabled
  owedUp_perm : q₁.nd.owedUp.Perm q₂.nd.owedUp
  ipv6Disabled_eq : q₁.nd.ipv6Disabled = q₂.nd.ipv6Disabled
  retransChangedAt_eq : q₁.nd.retransChangedAt = q₂.nd.retransChangedAt
  dadFinished_eq : q₁.nd.dadFinished = q₂.nd.dadFinished
  missedDeadline_eq : q₁.nd.missedDeadline = q₂.nd.missedDeadline
  dadRefused_eq : q₁.nd.dadRefused = q₂.nd.dadRefused
  dadNonce_sent_eq : ∀ o ∈ q₁.nd.own, ∀ d, o.status = .tentative d → d.sent ≠ 0 →
    q₁.nd.dadNonce o.address = q₂.nd.dadNonce o.address

theorem StateAgree.refl (q : _root_.Link.Calls.State) : StateAgree q q :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    .refl _, .refl _, rfl, rfl, rfl, rfl, .refl _, rfl, rfl, rfl, rfl, rfl,
    fun _ _ _ _ _ => rfl⟩

theorem StateAgree.test_eq {q₁ q₂ : _root_.Link.Calls.State} (h : StateAgree q₁ q₂) :
    q₁.nd.test = q₂.nd.test := by
  funext a; simp [_root_.Link.Calls.NdState.test, h.own_eq]

theorem StateAgree.tentative_eq {q₁ q₂ : _root_.Link.Calls.State} (h : StateAgree q₁ q₂) :
    q₁.nd.tentative = q₂.nd.tentative := by
  funext a; simp [_root_.Link.Calls.NdState.tentative, h.test_eq]

theorem StateAgree.assigned_eq {q₁ q₂ : _root_.Link.Calls.State} (h : StateAgree q₁ q₂) :
    q₁.nd.assigned = q₂.nd.assigned := by
  funext a; simp [_root_.Link.Calls.NdState.assigned, h.own_eq]

theorem StateAgree.overdue_iff {c : _root_.Link.Calls.Config}
    {q₁ q₂ : _root_.Link.Calls.State} (h : StateAgree q₁ q₂) (t : Nat) :
    q₁.nd.Overdue c t ↔ q₂.nd.Overdue c t := by
  unfold _root_.Link.Calls.NdState.Overdue
  rw [h.ipv6Disabled_eq, h.test_eq, h.dadTimes_eq, h.started_eq, h.retransTimer_eq,
    h.retransChangedAt_eq, h.cache_eq, h.since_eq, h.nsTimes_eq, h.own_eq, h.routers_eq,
    show q₁.nd.dadRetryAt = q₂.nd.dadRetryAt by
      funext a; simp [_root_.Link.Calls.NdState.dadRetryAt, h.dadRefused_eq, h.retransTimer_eq]]
  simp only [h.owedNs_perm.mem_iff, h.owedNa_perm.mem_iff]

theorem StateAgree.missedAt_eq {c : _root_.Link.Calls.Config}
    {q₁ q₂ : _root_.Link.Calls.State} (h : StateAgree q₁ q₂) (t : Nat) {m₁ m₂ : Bool}
    (h1 : _root_.Link.Calls.missedAt c q₁.nd t m₁)
    (h2 : _root_.Link.Calls.missedAt c q₂.nd t m₂) : m₁ = m₂ := by
  unfold _root_.Link.Calls.missedAt at h1 h2
  apply Bool.eq_iff_iff.mpr
  rw [h1, h2, h.missedDeadline_eq, h.overdue_iff t]

theorem station_step_det {sc : _root_.Link.Station.Config} {arp arp₁ arp₂ : _root_.Link.Station.State}
    {se : _root_.Link.Station.Ev}
    (h1 : _root_.Link.Station.Step sc arp se arp₁)
    (h2 : _root_.Link.Station.Step sc arp se arp₂) : arp₁ = arp₂ := by
  cases se with
  | bad _ _ => rw [h1.2, h2.2]
  | ip _ _ _ => rw [h1.2.2.2, h2.2.2.2]
  | arp _ _ _ _ _ => rw [(LinkStationStep.arp_iff.mp h1).next, (LinkStationStep.arp_iff.mp h2).next]
  | arpBad _ _ _ => rw [h1.2.2.2, h2.2.2.2]
  | arpIgnored _ _ => rw [h1.2.2.2, h2.2.2.2]
  | reply _ _ =>
    replace h1 := LinkStationStep.reply_iff.mp h1
    obtain ⟨o₁, r₁, h1⟩ := h1
    have heq1 := h1.owed_eq
    obtain rfl := h1.next
    replace h2 := LinkStationStep.reply_iff.mp h2
    obtain ⟨o₂, r₂, h2⟩ := h2
    have heq2 := h2.owed_eq
    obtain rfl := h2.next
    rw [heq1] at heq2; cases heq2; rfl
  | request _ _ _ _ _ => rw [(LinkStationStep.request_iff.mp h1).next, (LinkStationStep.request_iff.mp h2).next]
  | send _ _ => rw [h1.2, h2.2]
  | flush _ _ _ => rw [h1.2.2.2, h2.2.2.2]
  | taken => rw [h1, h2]
  | forget _ _ =>
    obtain ⟨-, next1⟩ := h1
    obtain ⟨-, next2⟩ := h2
    rw [next1, next2]

theorem perm_remove_middle {α : Type} {l₁ l₂ pre₁ post₁ pre₂ post₂ : List α} {x : α}
    (hperm : l₁.Perm l₂) (h1 : l₁ = pre₁ ++ x :: post₁) (h2 : l₂ = pre₂ ++ x :: post₂) :
    (pre₁ ++ post₁).Perm (pre₂ ++ post₂) := by
  subst h1; subst h2
  exact ((List.perm_middle.symm.trans hperm).trans List.perm_middle).cons_inv

theorem StateAgree.setEntry_agree {q₁ q₂ : _root_.Link.Calls.State} (h : StateAgree q₁ q₂)
    (t : Nat) (a : Ip6) (e : Option Entry) (conf : Bool) :
    StateAgree { q₁ with nd := q₁.nd.setEntry t a e conf }
               { q₂ with nd := q₂.nd.setEntry t a e conf } := by
  have hm : decide ((q₁.nd.cache a).map (·.reach) ≠ e.map (·.reach)) =
            decide ((q₂.nd.cache a).map (·.reach) ≠ e.map (·.reach)) := by rw [h.cache_eq]
  refine
    { arp_eq := h.arp_eq, addrs4_eq := h.addrs4_eq, dups_eq := h.dups_eq
      cache_eq := by funext x; simp [_root_.Link.Calls.NdState.setEntry, h.cache_eq]
      since_eq := by funext x; simp [_root_.Link.Calls.NdState.setEntry, hm, h.since_eq]
      sent_eq := by funext x; simp [_root_.Link.Calls.NdState.setEntry, hm, h.sent_eq]
      own_eq := h.own_eq, started_eq := h.started_eq, dadTimes_eq := h.dadTimes_eq, dadRefused_eq := h.dadRefused_eq
      routers_eq := h.routers_eq, dest_eq := h.dest_eq
      linkMtu_eq := h.linkMtu_eq, curHopLimit_eq := h.curHopLimit_eq
      baseReachable_eq := h.baseReachable_eq, retransTimer_eq := h.retransTimer_eq
      owedNa_perm := h.owedNa_perm
      owedNs_perm := by
        simp only [_root_.Link.Calls.NdState.setEntry]
        exact h.owedNs_perm.filter _
      nsTimes_eq := h.nsTimes_eq, rs_eq := h.rs_eq, ras_eq := h.ras_eq
      enabled_eq := h.enabled_eq, owedUp_perm := h.owedUp_perm
      ipv6Disabled_eq := h.ipv6Disabled_eq, retransChangedAt_eq := h.retransChangedAt_eq
      dadFinished_eq := h.dadFinished_eq
      missedDeadline_eq := h.missedDeadline_eq
      dadNonce_sent_eq := h.dadNonce_sent_eq }

/-- A retained failure row is outside the agreement, so an observed entry
agrees exactly as `setEntry` does. -/
theorem StateAgree.setObservedEntry_agree {q₁ q₂ : _root_.Link.Calls.State} (h : StateAgree q₁ q₂)
    (t : Nat) (a : Ip6) (e : Option Entry) (conf : Bool) :
    StateAgree { q₁ with nd := q₁.nd.setObservedEntry t a e conf }
               { q₂ with nd := q₂.nd.setObservedEntry t a e conf } :=
  { h.setEntry_agree t a e conf with }

theorem StateAgree.act_agree {q₁ q₂ : _root_.Link.Calls.State} (h : StateAgree q₁ q₂)
    (a : Ip6) (acts : List Action) (cap : Option Nat := none) :
    StateAgree { q₁ with nd := q₁.nd.act a acts cap }
               { q₂ with nd := q₂.nd.act a acts cap } :=
  { arp_eq := h.arp_eq, addrs4_eq := h.addrs4_eq, dups_eq := h.dups_eq
    cache_eq := h.cache_eq, since_eq := h.since_eq, sent_eq := h.sent_eq
    own_eq := h.own_eq, started_eq := h.started_eq, dadTimes_eq := h.dadTimes_eq, dadRefused_eq := h.dadRefused_eq
    routers_eq := by
      simp only [_root_.Link.Calls.NdState.act]; split
      · funext x; simp [h.routers_eq]
      · exact h.routers_eq
    dest_eq := by
      simp only [_root_.Link.Calls.NdState.act]; split
      · rw [h.dest_eq]
      · exact h.dest_eq
    linkMtu_eq := h.linkMtu_eq, curHopLimit_eq := h.curHopLimit_eq
    baseReachable_eq := h.baseReachable_eq, retransTimer_eq := h.retransTimer_eq
    owedNa_perm := by
      simp only [_root_.Link.Calls.NdState.act]; split
      · exact h.owedNa_perm.filter _
      · exact h.owedNa_perm
    owedNs_perm := by
      simp only [_root_.Link.Calls.NdState.act]
      exact h.owedNs_perm.append_right _
    nsTimes_eq := h.nsTimes_eq, rs_eq := h.rs_eq, ras_eq := h.ras_eq
    enabled_eq := h.enabled_eq
    owedUp_perm := by
      simp only [_root_.Link.Calls.NdState.act]
      exact _root_.Link.Calls.pushOwedUp_perm h.owedUp_perm
    ipv6Disabled_eq := h.ipv6Disabled_eq, retransChangedAt_eq := h.retransChangedAt_eq
    dadFinished_eq := h.dadFinished_eq
    missedDeadline_eq := h.missedDeadline_eq
    dadNonce_sent_eq := h.dadNonce_sent_eq }

/-- A neighbor timer's result agrees whichever of two agreeing states it is
applied to: the terminal-completion guard reads the cache entry and the
length of `owedUp`, which agree, and the failure cooldown it may record is
outside the agreement. -/
theorem StateAgree.applyNud_agree {q₁ q₂ : _root_.Link.Calls.State} (h : StateAgree q₁ q₂)
    (cap : Option Nat) (hold : Nat) (t : Nat) (a : Ip6) (ev : Event) :
    StateAgree { q₁ with nd := q₁.nd.applyNud cap hold t a ev }
               { q₂ with nd := q₂.nd.applyNud cap hold t a ev } := by
  have hlen : q₁.nd.owedUp.length = q₂.nd.owedUp.length := h.owedUp_perm.length_eq
  have hact := (h.setEntry_agree t a (nudStep (q₂.nd.cache a) ev).1 false).act_agree a
    (nudStep (q₂.nd.cache a) ev).2 cap
  unfold _root_.Link.Calls.NdState.applyNud
  dsimp only
  rw [h.cache_eq, hlen]
  split
  · exact { h with }
  · cases ev with
    | retransTimeout _ =>
      dsimp only
      split
      · exact { hact with since_eq := by funext x; dsimp only; rw [hact.since_eq] }
      · exact { hact with since_eq := by funext x; dsimp only; rw [hact.since_eq] }
    | send _ | upperConfirm | reachableTimeout | delayTimeout | linkFailure =>
      dsimp only
      split
      · exact { hact with }
      · exact { hact with }

theorem ends_agree {c : _root_.Link.Calls.Config}
    {q₁ q₂ : _root_.Link.Calls.State} (h : StateAgree q₁ q₂)
    {a : Ip6} {v : DadVerdict} {n₁' n₂' : _root_.Link.Calls.NdState}
    (he1 : q₁.nd.Ends c a v n₁') (he2 : q₂.nd.Ends c a v n₂')
    (hdis_eq : n₁'.ipv6Disabled = n₂'.ipv6Disabled)
    (hbefore_false : v = .duplicate → q₁.nd.ipv6Disabled = false) :
    StateAgree { q₁ with nd := n₁' } { q₂ with nd := n₂' } := by
  obtain ⟨own₁', rep₁, ⟨d₁, -, hrep₁, hown₁⟩, hn₁'⟩ := he1
  obtain ⟨own₂', rep₂, ⟨d₂, -, hrep₂, hown₂⟩, hn₂'⟩ := he2
  have hrep_eq : rep₁ = rep₂ := by
    cases v with
    | pending => simp [DadVerdict.report] at hrep₁ hrep₂; rw [hrep₁, hrep₂]
    | unique => simp [DadVerdict.report] at hrep₁ hrep₂; rw [hrep₁, hrep₂]
    | duplicate =>
      have hbf1 := hbefore_false rfl
      have hbf2 : q₂.nd.ipv6Disabled = false := by rw [← h.ipv6Disabled_eq, hbf1]
      simp only [DadVerdict.report, Option.toList_some] at hrep₁ hrep₂
      rw [hn₁', hn₂'] at hdis_eq
      simp only [hrep₁, hrep₂, hbf1, hbf2, List.any_cons, List.any_nil, Bool.or_false,
        Bool.false_or] at hdis_eq
      rw [hrep₁, hrep₂, hdis_eq]
  have hown'_eq : own₁' = own₂' := by
    cases v <;> simp only [h.own_eq] at hown₁ hown₂ <;> rw [hown₁, hown₂]
  have hdis_val : (q₁.nd.ipv6Disabled || rep₁.any fun | .duplicate _ d => d | _ => false) =
                  (q₂.nd.ipv6Disabled || rep₂.any fun | .duplicate _ d => d | _ => false) := by
    rw [h.ipv6Disabled_eq, hrep_eq]
  rw [hn₁', hn₂']
  refine
    { arp_eq := h.arp_eq, addrs4_eq := h.addrs4_eq, dups_eq := h.dups_eq
      cache_eq := by
        dsimp only; rw [h.ipv6Disabled_eq, hrep_eq]; split
        · rfl
        · exact h.cache_eq
      since_eq := h.since_eq, sent_eq := h.sent_eq
      own_eq := by dsimp only; rw [h.ipv6Disabled_eq, hrep_eq, hown'_eq]
      started_eq := h.started_eq, dadTimes_eq := h.dadTimes_eq, dadRefused_eq := h.dadRefused_eq
      routers_eq := h.routers_eq, dest_eq := h.dest_eq
      linkMtu_eq := h.linkMtu_eq, curHopLimit_eq := h.curHopLimit_eq
      baseReachable_eq := h.baseReachable_eq, retransTimer_eq := h.retransTimer_eq
      owedNa_perm := by
        dsimp only; rw [h.ipv6Disabled_eq, hrep_eq]; split
        · exact .refl _
        · exact h.owedNa_perm
      owedNs_perm := by
        dsimp only; rw [h.ipv6Disabled_eq, hrep_eq]; split
        · exact .refl _
        · exact h.owedNs_perm
      nsTimes_eq := h.nsTimes_eq, rs_eq := h.rs_eq, ras_eq := h.ras_eq
      enabled_eq := h.enabled_eq
      owedUp_perm := by dsimp only; rw [hrep_eq]; exact _root_.Link.Calls.pushOwedUp_perm h.owedUp_perm
      ipv6Disabled_eq := hdis_val
      retransChangedAt_eq := h.retransChangedAt_eq
      dadFinished_eq := h.dadFinished_eq, missedDeadline_eq := h.missedDeadline_eq
      dadNonce_sent_eq := by
        intro o ho dx hst hsent
        dsimp only at ho
        split at ho
        · have hf := (List.mem_filter.mp ho).2
          rw [hst] at hf; cases hf
        · cases v with
          | pending => rw [hown₁] at ho; exact h.dadNonce_sent_eq o ho dx hst hsent
          | unique =>
            rw [hown₁, List.mem_map] at ho
            obtain ⟨o0, ho0, rfl⟩ := ho
            by_cases haddr : o0.address = a
            · simp only [haddr, ↓reduceIte] at hst; cases hst
            · simp only [haddr, ↓reduceIte] at hst ⊢
              exact h.dadNonce_sent_eq o0 ho0 dx hst hsent
          | duplicate =>
            rw [hown₁, without, List.mem_filter] at ho
            exact h.dadNonce_sent_eq o ho.1 dx hst hsent }

theorem step_agree_nd {c : _root_.Link.Calls.Config}
    {q₁ q₂ q₁' q₂' : _root_.Link.Calls.State}
    {b : _root_.Link.Bytes} {f : Frame} {t : Nat} {ip : IpFields} {icmp : _root_.Link.Bytes}
    {out : Outcome} {disableIpv6 declined : Bool}
    (h : StateAgree q₁ q₂)
    (h1 : _root_.Link.Calls.Step c q₁ (.nd b f t ip icmp out disableIpv6 declined) q₁')
    (h2 : _root_.Link.Calls.Step c q₂ (.nd b f t ip icmp out disableIpv6 declined) q₂') :
    StateAgree q₁' q₂' := by
  replace h1 := LinkStep.nd_iff.mp h1
  obtain ⟨m₁, h1⟩ := h1
  have hrx1 := h1.receives
  have hm1 := h1.missed
  have hrest1 := h1.outcome
  replace h2 := LinkStep.nd_iff.mp h2
  obtain ⟨m₂, h2⟩ := h2
  have hrx2 := h2.receives
  have hm2 := h2.missed
  have hrest2 := h2.outcome
  have hm := h.missedAt_eq t hm1 hm2
  cases out with
  | discard =>
    obtain rfl := h1.discard_next
    obtain rfl := h2.discard_next
    exact { h with arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq],
                   missedDeadline_eq := hm }
  | routerRedirect => cases hrest1
  | accept body os =>
    have hbf : q₁.nd.ipv6Disabled = false := by
      cases hd : q₁.nd.ipv6Disabled
      · rfl
      · simp [hd] at hrx1
    obtain ⟨n₁', hacc1, hdis1, rfl⟩ := hrest1
    obtain ⟨n₂', hacc2, hdis2, rfl⟩ := hrest2
    have hdis_eq : n₁'.ipv6Disabled = n₂'.ipv6Disabled := by
      rw [hdis1, hdis2, h.ipv6Disabled_eq]
    have observeAgree (addr : _root_.Link.Nd.Ip6) (entry : Option Entry) :
        StateAgree { q₁ with nd := q₁.nd.observe t addr entry declined }
          { q₂ with nd := q₂.nd.observe t addr entry declined } := by
      cases declined
      · exact h.setObservedEntry_agree t addr entry false
      · exact h
    have hnd_agree : StateAgree { q₁ with nd := n₁' } { q₂ with nd := n₂' } := by
      cases body with
      | ns target =>
        simp only [_root_.Link.Calls.Accepts] at hacc1 hacc2
        rw [h.test_eq] at hacc1
        cases ht : q₂.nd.test target with
        | some d =>
          rw [ht] at hacc1 hacc2
          have hd : declined = false := by cases declined <;> simp_all
          simp only [hd, Bool.false_eq_true, ↓reduceIte] at hacc1 hacc2
          by_cases hed : c.enhancedDad = true
          · simp only [hed, ↓reduceIte] at hacc1 hacc2
            have hnonce_verdict :
                dadOnNsNonce ip.src (firstNonceSix os) (q₁.nd.dadNonce target) d.sent =
                dadOnNsNonce ip.src (firstNonceSix os) (q₂.nd.dadNonce target) d.sent := by
              by_cases hs0 : d.sent = 0
              · rw [hs0]
                unfold dadOnNsNonce
                split
                · rfl
                · cases firstNonceSix os <;> cases q₁.nd.dadNonce target <;> cases q₂.nd.dadNonce target <;> simp
              · have ht1 : q₁.nd.test target = some d := by rw [h.test_eq, ht]
                obtain ⟨o, ho, hmo⟩ := List.exists_of_findSome?_eq_some ht1
                split at hmo
                · rename_i hoa
                  cases hst : o.status with
                  | assigned _ => rw [hst] at hmo; cases hmo
                  | tentative d' =>
                    rw [hst] at hmo; cases hmo
                    rw [← hoa, h.dadNonce_sent_eq o ho d hst hs0]
                · cases hmo
            rw [hnonce_verdict] at hacc1
            cases hv : dadOnNsNonce ip.src (firstNonceSix os) (q₂.nd.dadNonce target) d.sent with
            | pending =>
              simp only [hv] at hacc1 hacc2
              rw [hacc1, hacc2]; exact h
            | duplicate =>
              simp only [hv] at hacc1 hacc2
              exact ends_agree h hacc1 hacc2 hdis_eq (fun _ => hbf)
            | unique =>
              simp only [hv] at hacc1 hacc2
              exact ends_agree h hacc1 hacc2 hdis_eq (fun hc => by cases hc)
          · simp only [hed] at hacc1 hacc2
            have hset_agree : StateAgree { q₁ with nd := q₁.nd.setTest target (dadOnNs c.loopback ip.src d).1 }
                                         { q₂ with nd := q₂.nd.setTest target (dadOnNs c.loopback ip.src d).1 } :=
              { h with
                own_eq := by simp [_root_.Link.Calls.NdState.setTest, h.own_eq]
                dadNonce_sent_eq := by
                  intro o ho dx hst hsent
                  have hsent_eq : (dadOnNs c.loopback ip.src d).1.sent = d.sent := by
                    unfold dadOnNs; split
                    · rfl
                    · dsimp only; split <;> (split <;> rfl)
                  simp only [_root_.Link.Calls.NdState.setTest, List.mem_map] at ho
                  obtain ⟨o0, ho0, rfl⟩ := ho
                  by_cases hoa : o0.address = target
                  · simp only [hoa, ↓reduceIte] at hst ⊢
                    cases hst0 : o0.status with
                    | assigned _ => simp [hst0] at hst
                    | tentative d0 =>
                      simp only [hst0, OwnStatus.tentative.injEq] at hst
                      subst hst
                      have ht1 : q₁.nd.test target = some d := by rw [h.test_eq, ht]
                      obtain ⟨o1, ho1, hmo1⟩ := List.exists_of_findSome?_eq_some ht1
                      split at hmo1
                      · rename_i hoa1
                        cases hst1 : o1.status with
                        | assigned _ => rw [hst1] at hmo1; cases hmo1
                        | tentative d1 =>
                          rw [hst1] at hmo1; cases hmo1
                          rw [← hoa1]
                          exact h.dadNonce_sent_eq o1 ho1 d hst1 (hsent_eq ▸ hsent)
                      · cases hmo1
                  · simp only [hoa, ↓reduceIte] at hst ⊢
                    exact h.dadNonce_sent_eq o0 ho0 dx hst hsent }
            cases hv : (dadOnNs c.loopback ip.src d).2 with
            | pending =>
              simp only [hv] at hacc1 hacc2
              rw [hacc1, hacc2]
              exact hset_agree
            | duplicate =>
              simp only [hv] at hacc1 hacc2
              exact ends_agree hset_agree hacc1 hacc2 hdis_eq (fun _ => hbf)
            | unique =>
              simp only [hv] at hacc1 hacc2
              exact ends_agree hset_agree hacc1 hacc2 hdis_eq (fun hc => by cases hc)
        | none =>
          rw [ht] at hacc1 hacc2; dsimp only at hacc1 hacc2
          rw [h.assigned_eq] at hacc1
          by_cases ha : q₂.nd.assigned target = true
          · simp only [ha, ↓reduceIte] at hacc1 hacc2
            rw [h.cache_eq, _root_.Link.Calls.NdState.WithObservation] at hacc1
            rw [_root_.Link.Calls.NdState.WithObservation] at hacc2
            obtain ⟨_, hacc1⟩ := hacc1
            obtain ⟨_, hacc2⟩ := hacc2
            have hse := observeAgree ip.src (nsLearn ip.src (_root_.Link.Calls.slla os) (q₂.nd.cache ip.src))
            by_cases hkn : c.answerOnlyKnownNs = true
            · simp only [hkn, ↓reduceIte] at hacc1 hacc2
              by_cases hu : isUnspecified ip.src = true
              · simp only [hu, ↓reduceIte] at hacc1 hacc2
                rw [hacc1, hacc2]
                exact { hse with owedNa_perm := h.owedNa_perm.append_right _ }
              · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hacc1 hacc2
                cases hm : _root_.Link.Calls.nsReplyMac os (q₂.nd.cache ip.src) with
                | none =>
                  simp only [hm] at hacc1 hacc2
                  rw [hacc1, hacc2]
                  exact hse
                | some mac =>
                  simp only [hm] at hacc1 hacc2
                  rw [hacc1, hacc2]
                  exact { hse with owedNa_perm := h.owedNa_perm.append_right _ }
            · simp only [hkn, Bool.false_eq_true, ↓reduceIte] at hacc1 hacc2
              rw [hacc1, hacc2]
              exact { hse with owedNa_perm := h.owedNa_perm.append_right _ }
          · cases declined <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] at hacc1 hacc2
            rw [hacc1, hacc2]; exact h
      | na router sol ov target =>
        have hd : declined = false := by cases declined <;> simp_all [_root_.Link.Calls.Accepts]
        simp only [_root_.Link.Calls.Accepts, hd, Bool.false_eq_true, ↓reduceIte] at hacc1 hacc2
        rw [h.test_eq] at hacc1
        cases ht : q₂.nd.test target with
        | some d =>
          rw [ht] at hacc1 hacc2
          exact ends_agree h hacc1 hacc2 hdis_eq (fun _ => hbf)
        | none =>
          rw [ht] at hacc1 hacc2
          rw [h.assigned_eq] at hacc1
          by_cases ha : q₂.nd.assigned target = true
          · simp only [ha, ↓reduceIte] at hacc1 hacc2
            rw [hacc1, hacc2]; exact h
          · simp only [ha] at hacc1 hacc2
            rw [h.cache_eq] at hacc1
            rw [hacc1, hacc2]
            set r := naUpdate router sol ov (_root_.Link.Calls.tlla os) (q₂.nd.cache target)
            exact (h.setObservedEntry_agree t target r.1 (sol && r.1.any (·.reach == .reachable))).act_agree target r.2
      | ra hop _ _ lifetime reachable retrans =>
        obtain ⟨s₁, v₁, -, hv1, hbr1⟩ := hacc1
        obtain ⟨s₂, v₂, -, hv2, hbr2⟩ := hacc2
        rw [_root_.Link.Calls.NdState.WithObservation] at hbr1 hbr2
        obtain ⟨_, hbr1⟩ := hbr1
        obtain ⟨_, hbr2⟩ := hbr2
        have hse := observeAgree ip.src (raLearn (_root_.Link.Calls.slla os) (q₂.nd.cache ip.src))
        have hdl : routerUpdate t lifetime (q₁.nd.routers ip.src) =
                   routerUpdate t lifetime (q₂.nd.routers ip.src) := by rw [h.routers_eq]
        have hfull_iff : _root_.Link.Calls.routersFull c q₁.nd t ↔ _root_.Link.Calls.routersFull c q₂.nd t := by
          simp [_root_.Link.Calls.routersFull, h.routers_eq]
        have hmtu : v₁.linkMtu = v₂.linkMtu := by rw [hv1, hv2]; simp [raVariables, h.linkMtu_eq]
        have hhop : v₁.curHopLimit = v₂.curHopLimit := by rw [hv1, hv2]; simp [raVariables, h.curHopLimit_eq]
        have hbase : v₁.baseReachableTime = v₂.baseReachableTime := by rw [hv1, hv2]; simp [raVariables, raBaseReachableTime, h.baseReachable_eq]
        have hret : v₁.retransTimer = v₂.retransTimer := by rw [hv1, hv2]; simp [raVariables, h.retransTimer_eq]
        have hpar1 : v₁.parameters = v₂.parameters := by simp [Variables.parameters, hmtu, hhop]
        have hpar0 : q₁.nd.vars.parameters = q₂.nd.vars.parameters := by
          simp [Variables.parameters, h.linkMtu_eq, h.curHopLimit_eq]
        rcases hbr1 with ⟨hnone1, hpos1, hfull1, hn1'⟩ | ⟨hnot1, hn1'⟩ <;>
        rcases hbr2 with ⟨hnone2, hpos2, hfull2, hn2'⟩ | ⟨hnot2, hn2'⟩
        · rw [hn1', hn2', h.cache_eq]
          refine
            { hse with
              routers_eq := h.routers_eq
              dest_eq := h.dest_eq
              linkMtu_eq := hmtu, curHopLimit_eq := hhop
              baseReachable_eq := hbase, retransTimer_eq := hret
              ras_eq := by dsimp only; rw [h.ras_eq]
              owedUp_perm := by dsimp only; rw [hpar1, hpar0]; exact _root_.Link.Calls.pushOwedUp_perm h.owedUp_perm
              retransChangedAt_eq := by dsimp only; rw [h.retransChangedAt_eq, hret, h.retransTimer_eq] }
        · exact (hnot2 ⟨h.routers_eq ▸ hnone1, hpos1, hfull_iff.mp hfull1⟩).elim
        · exact (hnot1 ⟨h.routers_eq.symm ▸ hnone2, hpos2, hfull_iff.mpr hfull2⟩).elim
        · rw [hn1', hn2', h.cache_eq]
          refine
            { hse with
              routers_eq := by funext x; dsimp only; rw [hdl, h.routers_eq]
              dest_eq := by dsimp only; rw [h.routers_eq, h.dest_eq]
              linkMtu_eq := hmtu, curHopLimit_eq := hhop
              baseReachable_eq := hbase, retransTimer_eq := hret
              ras_eq := by dsimp only; rw [h.ras_eq]
              owedUp_perm := by dsimp only; rw [hpar1, hpar0]; exact _root_.Link.Calls.pushOwedUp_perm h.owedUp_perm
              retransChangedAt_eq := by dsimp only; rw [h.retransChangedAt_eq, hret, h.retransTimer_eq] }
      | redirect target dest =>
        simp only [_root_.Link.Calls.Accepts, _root_.Link.Calls.NdState.WithObservation] at hacc1 hacc2
        rw [hacc1.2, hacc2.2, h.cache_eq]
        have hse := observeAgree target (redirectLearn target dest (_root_.Link.Calls.tlla os) (q₂.nd.cache target))
        exact { hse with dest_eq := by dsimp only; rw [h.dest_eq] }
      | rs =>
        cases declined <;> simp only [_root_.Link.Calls.Accepts, Bool.false_eq_true, ↓reduceIte] at hacc1 hacc2
        rw [hacc1, hacc2]; exact h
    exact { hnd_agree with
            arp_eq := by simp [_root_.Link.Calls.State.at, h.arp_eq]
            dups_eq := by
              cases body <;> dsimp only
              · exact h.dups_eq
              · exact h.dups_eq
              · rw [h.tentative_eq, hnd_agree.tentative_eq, hnd_agree.assigned_eq,
                    hnd_agree.ipv6Disabled_eq, h.dups_eq]
              · rw [h.tentative_eq, hnd_agree.tentative_eq, hnd_agree.assigned_eq,
                    hnd_agree.ipv6Disabled_eq, h.dups_eq]
              · exact h.dups_eq
            missedDeadline_eq := by dsimp only; rw [hnd_agree.missedDeadline_eq, hm] }

end LinkLayerProgress
