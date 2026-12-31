import RfcFormLinkCalls.Routers
import Link.Facts.NdHost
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
  entered_eq : q₁.nd.entered = q₂.nd.entered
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
  lost_eq : q₁.nd.lost = q₂.nd.lost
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
  deferrals_eq : q₁.nd.deferrals = q₂.nd.deferrals
  routerTold_eq : q₁.nd.routerTold = q₂.nd.routerTold

theorem StateAgree.refl (q : _root_.Link.Calls.State) : StateAgree q q :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    .refl _, .refl _, rfl, rfl, rfl, rfl, rfl, .refl _, rfl, rfl, rfl, rfl, rfl,
    fun _ _ _ _ _ => rfl, rfl, rfl⟩

theorem StateAgree.test_eq {q₁ q₂ : _root_.Link.Calls.State} (h : StateAgree q₁ q₂) :
    q₁.nd.test = q₂.nd.test := by
  funext a; simp [_root_.Link.Calls.NdState.test, h.own_eq]

theorem StateAgree.nonce_eq_of_test {q₁ q₂ : _root_.Link.Calls.State} (h : StateAgree q₁ q₂)
    {a : Ip6} {d : Dad} (test : q₂.nd.test a = some d) (sent : d.sent ≠ 0) :
    q₁.nd.dadNonce a = q₂.nd.dadNonce a := by
  rw [← h.test_eq] at test
  obtain ⟨o, found, read⟩ := List.exists_of_findSome?_eq_some test
  split at read
  · rename_i address
    cases status : o.status with
    | assigned _ => rw [status] at read; cases read
    | tentative d' =>
      rw [status] at read
      cases read
      rw [← address]
      exact h.dadNonce_sent_eq o found d status sent
  · cases read

theorem StateAgree.setTest_agree {q₁ q₂ : _root_.Link.Calls.State} (h : StateAgree q₁ q₂)
    (a : Ip6) (d : Dad) (nonce : d.sent ≠ 0 → q₁.nd.dadNonce a = q₂.nd.dadNonce a) :
    StateAgree { q₁ with nd := q₁.nd.setTest a d } { q₂ with nd := q₂.nd.setTest a d } := by
  refine { h with
    own_eq := by simp [_root_.Link.Calls.NdState.setTest, h.own_eq]
    dadNonce_sent_eq := ?_ }
  intro o member d' status sent
  simp only [_root_.Link.Calls.NdState.setTest, List.mem_map] at member
  obtain ⟨old, found, rfl⟩ := member
  by_cases address : old.address = a
  · simp only [address, ↓reduceIte] at status ⊢
    cases oldStatus : old.status with
    | assigned _ => simp [oldStatus] at status
    | tentative _ =>
      simp only [oldStatus, OwnStatus.tentative.injEq] at status
      exact nonce (by rwa [status])
  · simp only [address, ↓reduceIte] at status ⊢
    exact h.dadNonce_sent_eq old found d' status sent

theorem StateAgree.tentative_eq {q₁ q₂ : _root_.Link.Calls.State} (h : StateAgree q₁ q₂) :
    q₁.nd.tentative = q₂.nd.tentative := by
  funext a; simp [_root_.Link.Calls.NdState.tentative, h.test_eq]

theorem StateAgree.assigned_eq {q₁ q₂ : _root_.Link.Calls.State} (h : StateAgree q₁ q₂) :
    q₁.nd.assigned = q₂.nd.assigned := by
  funext a; simp [_root_.Link.Calls.NdState.assigned, h.own_eq]

theorem StateAgree.assignedUnicast_eq {q₁ q₂ : _root_.Link.Calls.State} (h : StateAgree q₁ q₂) :
    q₁.nd.assignedUnicast = q₂.nd.assignedUnicast := by
  funext a; simp [_root_.Link.Calls.NdState.assignedUnicast, h.own_eq]

theorem StateAgree.overdue_iff {c : _root_.Link.Calls.Config}
    {q₁ q₂ : _root_.Link.Calls.State} (h : StateAgree q₁ q₂) (t : Nat) :
    q₁.nd.Overdue c t ↔ q₂.nd.Overdue c t := by
  unfold _root_.Link.Calls.NdState.Overdue _root_.Link.Calls.NdState.Moved _root_.Link.Calls.NdState.unsendableBase
  rw [h.deferrals_eq, h.ipv6Disabled_eq, h.test_eq, h.dadTimes_eq, h.started_eq, h.retransTimer_eq,
    h.retransChangedAt_eq, h.cache_eq, h.since_eq, h.entered_eq, h.sent_eq, h.nsTimes_eq, h.own_eq, h.routers_eq,
    show q₁.nd.dadRetryAt = q₂.nd.dadRetryAt by
      funext a; simp [_root_.Link.Calls.NdState.dadRetryAt, h.dadRefused_eq, h.retransTimer_eq]]
  simp only [h.owedNs_perm.mem_iff, h.owedNa_perm.mem_iff, _root_.Link.Calls.NdState.AwaitsTest, h.assignedUnicast_eq,
    h.tentative_eq]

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
    { h with
      cache_eq := by funext x; simp [_root_.Link.Calls.NdState.setEntry, h.cache_eq]
      since_eq := by funext x; simp [_root_.Link.Calls.NdState.setEntry, hm, h.since_eq]
      entered_eq := by funext x; simp [_root_.Link.Calls.NdState.setEntry, hm, h.entered_eq]
      sent_eq := by funext x; simp [_root_.Link.Calls.NdState.setEntry, hm, h.sent_eq]
      lost_eq := by simp [_root_.Link.Calls.NdState.setEntry, h.cache_eq, h.nsTimes_eq, h.lost_eq]
      owedNs_perm := by
        simp only [_root_.Link.Calls.NdState.setEntry]
        exact h.owedNs_perm.filter _ }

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
  { h with
    routers_eq := by
      simp only [_root_.Link.Calls.NdState.act]; split
      · funext x; simp [h.routers_eq]
      · exact h.routers_eq
    dest_eq := by
      simp only [_root_.Link.Calls.NdState.act]; split
      · rw [h.dest_eq]
      · exact h.dest_eq
    owedNa_perm := by
      simp only [_root_.Link.Calls.NdState.act]; split
      · exact h.owedNa_perm.filter _
      · exact h.owedNa_perm
    owedNs_perm := by
      simp only [_root_.Link.Calls.NdState.act]
      exact h.owedNs_perm.append_right _
    owedUp_perm := by
      simp only [_root_.Link.Calls.NdState.act]
      exact _root_.Link.Calls.pushOwedUp_perm h.owedUp_perm }

/-- Telling IP of a router agrees whichever of two agreeing states it is
applied to: the queue's length and the parameters agree. -/
theorem StateAgree.tell_agree {q₁ q₂ : _root_.Link.Calls.State} (h : StateAgree q₁ q₂)
    (cap : Option Nat) (d : Option Ip6) :
    StateAgree { q₁ with nd := q₁.nd.tell cap d } { q₂ with nd := q₂.nd.tell cap d } := by
  have hlen : q₁.nd.owedUp.length = q₂.nd.owedUp.length := h.owedUp_perm.length_eq
  have hpar : q₁.nd.vars.parameters d = q₂.nd.vars.parameters d := by
    simp only [Variables.parameters, h.linkMtu_eq, h.curHopLimit_eq]
  unfold _root_.Link.Calls.NdState.tell
  rw [hlen]
  split
  · exact { h with routerTold_eq := rfl }
  · exact { h with
      owedUp_perm := by dsimp only; rw [hpar]; exact h.owedUp_perm.append_right _
      routerTold_eq := rfl }

/-- A change of the router list naming the same router agrees whichever of
two agreeing states it is applied to. -/
theorem StateAgree.routersChanged_agree {q₁ q₂ : _root_.Link.Calls.State} (h : StateAgree q₁ q₂)
    {cap : Option Nat} {d : Option Ip6} {n₁ n₂ : _root_.Link.Calls.NdState}
    (h1 : q₁.nd.RoutersChanged cap d n₁) (h2 : q₂.nd.RoutersChanged cap d n₂) :
    StateAgree { q₁ with nd := n₁ } { q₂ with nd := n₂ } := by
  obtain ⟨-, rfl⟩ := h1
  obtain ⟨-, rfl⟩ := h2
  rw [h.routerTold_eq]
  by_cases hp : d = q₂.nd.routerTold
  · rw [ite_eq_left hp, ite_eq_left hp]
    exact h
  · rw [ite_eq_right hp, ite_eq_right hp]
    exact h.tell_agree cap d

/-- Telling IP under a condition that agrees. -/
theorem StateAgree.tellIf_agree {q₁ q₂ : _root_.Link.Calls.State} (h : StateAgree q₁ q₂)
    (p : Prop) [Decidable p] (cap : Option Nat) (d : Option Ip6) :
    StateAgree { q₁ with nd := if p then q₁.nd.tell cap d else q₁.nd }
      { q₂ with nd := if p then q₂.nd.tell cap d else q₂.nd } := by
  by_cases hp : p
  · rw [ite_eq_left hp, ite_eq_left hp]
    exact h.tell_agree cap d
  · rw [ite_eq_right hp, ite_eq_right hp]
    exact h

/-- States told of the same router under agreeing conditions agree. -/
theorem StateAgree.of_tellIf {q₁ q₂ : _root_.Link.Calls.State} {K₁ K₂ n₁ n₂ : _root_.Link.Calls.NdState}
    {p₁ p₂ : Prop} [Decidable p₁] [Decidable p₂] {cap : Option Nat} {d : Option Ip6}
    (hK : StateAgree { q₁ with nd := K₁ } { q₂ with nd := K₂ }) (hp : p₁ ↔ p₂)
    (h1 : n₁ = if p₁ then K₁.tell cap d else K₁) (h2 : n₂ = if p₂ then K₂.tell cap d else K₂) :
    StateAgree { q₁ with nd := n₁ } { q₂ with nd := n₂ } := by
  subst h1
  subst h2
  by_cases hp1 : p₁
  · rw [ite_eq_left hp1, ite_eq_left (hp.mp hp1)]
    exact hK.tell_agree cap d
  · rw [ite_eq_right hp1, ite_eq_right (fun h => hp1 (hp.mpr h))]
    exact hK

/-- A neighbor timer's result agrees whichever of two agreeing states it is
applied to: the terminal-completion guard reads the cache entry and the
length of `owedUp`, which agree, and the failure cooldown it may record is
outside the agreement. -/
theorem StateAgree.applyNud_agree {q₁ q₂ : _root_.Link.Calls.State} (h : StateAgree q₁ q₂)
    (cap : Option Nat) (t : Nat) (a : Ip6) (ev : Event) :
    StateAgree { q₁ with nd := q₁.nd.applyNud cap t a ev }
               { q₂ with nd := q₂.nd.applyNud cap t a ev } := by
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

/-- A neighbor timer from agreeing states, naming the same default router,
leads to agreeing states. -/
theorem StateAgree.afterNud_agree {q₁ q₂ : _root_.Link.Calls.State} (h : StateAgree q₁ q₂)
    (c : _root_.Link.Calls.Config) (t : Nat) (a : Ip6) (ev : Event) (router : Option Ip6) :
    StateAgree { q₁ with nd := q₁.nd.afterNud c t a ev router }
               { q₂ with nd := q₂.nd.afterNud c t a ev router } := by
  have hp : q₁.nd.passesRouter c.resolutionOwedUp a ev = q₂.nd.passesRouter c.resolutionOwedUp a ev := by
    unfold _root_.Link.Calls.NdState.passesRouter
    rw [h.cache_eq, h.owedUp_perm.length_eq, h.routers_eq]
  have hn := h.applyNud_agree c.resolutionOwedUp t a ev
  have hpassed : StateAgree { q₁ with nd := q₁.nd.passedNud c t a ev }
      { q₂ with nd := q₂.nd.passedNud c t a ev } := by
    unfold _root_.Link.Calls.NdState.passedNud
    dsimp only
    rw [hp]
    split
    · exact { hn with }
    · exact hn
  have htold : (q₁.nd.passedNud c t a ev).routerTold = (q₂.nd.passedNud c t a ev).routerTold :=
    hpassed.routerTold_eq
  unfold _root_.Link.Calls.NdState.afterNud
  dsimp only
  rw [hp, htold]
  exact hpassed.tellIf_agree _ c.maxOwedUp router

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
    { h with
      cache_eq := by
        dsimp only; rw [h.ipv6Disabled_eq, hrep_eq]; split
        · rfl
        · exact h.cache_eq
      own_eq := by dsimp only; rw [h.ipv6Disabled_eq, hrep_eq, hown'_eq]
      owedNa_perm := by
        dsimp only; rw [h.ipv6Disabled_eq, hrep_eq]; split
        · exact .refl _
        · exact h.owedNa_perm
      owedNs_perm := by
        dsimp only; rw [h.ipv6Disabled_eq, hrep_eq]; split
        · exact .refl _
        · exact h.owedNs_perm
      owedUp_perm := by dsimp only; rw [hrep_eq]; exact _root_.Link.Calls.pushOwedUp_perm h.owedUp_perm
      ipv6Disabled_eq := hdis_val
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
    {out : Outcome} {disableIpv6 declined : Bool} {sel : Option Ip6}
    (h : StateAgree q₁ q₂)
    (h1 : _root_.Link.Calls.Step c q₁ (.nd b f t ip icmp out disableIpv6 declined sel) q₁')
    (h2 : _root_.Link.Calls.Step c q₂ (.nd b f t ip icmp out disableIpv6 declined sel) q₂') :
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
              · rw [h.nonce_eq_of_test ht hs0]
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
            have hset_agree := h.setTest_agree target (dadOnNs c.loopback ip.src d).1 (fun sent =>
              h.nonce_eq_of_test ht (dadOnNs_sent_eq c.loopback ip.src d ▸ sent))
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
            set r := naUpdate router sol ov (_root_.Link.Calls.tlla os) (q₂.nd.cache target)
            have hA := (h.setObservedEntry_agree t target r.1 (sol && r.1.any (·.reach == .reachable))).act_agree
              target r.2
            by_cases hrm : r.2.contains .removeRouter = true
            · rw [ite_eq_left hrm] at hacc1 hacc2
              exact hA.routersChanged_agree hacc1 hacc2
            · rw [ite_eq_right hrm] at hacc1 hacc2
              rw [hacc1, hacc2]
              exact hA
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
        rcases hbr1 with ⟨hnone1, hpos1, hfull1, -, hn1'⟩ | ⟨hnot1, -, hn1'⟩ <;>
        rcases hbr2 with ⟨hnone2, hpos2, hfull2, -, hn2'⟩ | ⟨hnot2, -, hn2'⟩
        · refine StateAgree.of_tellIf ?_ (by rw [hmtu, hhop, h.linkMtu_eq, h.curHopLimit_eq]) hn1' hn2'
          rw [h.cache_eq]
          exact
            { hse with
              routers_eq := h.routers_eq
              dest_eq := h.dest_eq
              linkMtu_eq := hmtu, curHopLimit_eq := hhop
              baseReachable_eq := hbase, retransTimer_eq := hret
              ras_eq := by dsimp only; rw [h.ras_eq]
              retransChangedAt_eq := by dsimp only; rw [h.retransChangedAt_eq, hret, h.retransTimer_eq] }
        · exact (hnot2 ⟨h.routers_eq ▸ hnone1, hpos1, hfull_iff.mp hfull1⟩).elim
        · exact (hnot1 ⟨h.routers_eq.symm ▸ hnone2, hpos2, hfull_iff.mpr hfull2⟩).elim
        · refine StateAgree.of_tellIf ?_
            (by rw [hmtu, hhop, h.linkMtu_eq, h.curHopLimit_eq, hdl, h.routers_eq, h.routerTold_eq]) hn1' hn2'
          rw [h.cache_eq]
          exact
            { hse with
              routers_eq := by funext x; dsimp only; rw [hdl, h.routers_eq]
              dest_eq := by dsimp only; rw [h.routers_eq, h.dest_eq]
              linkMtu_eq := hmtu, curHopLimit_eq := hhop
              baseReachable_eq := hbase, retransTimer_eq := hret
              ras_eq := by dsimp only; rw [h.ras_eq]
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
  | deferred _ =>
    obtain ⟨_, _, _, _, _, rfl⟩ := hstep; exact hb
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
            rw [ht] at hacc
            dsimp only at hacc
            by_cases assigned : q.nd.assigned target = true
            · rw [ite_eq_left assigned] at hacc
              rw [hacc]
            · rw [ite_eq_right assigned] at hacc
              obtain ⟨_, _, hacc⟩ := _root_.Link.Calls.NdState.eq_of_ifRoutersChanged hacc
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
  | nsEnds _ _ =>
    replace hstep := LinkStep.nsEnds_iff.mp hstep; obtain ⟨_, _, hstep⟩ := hstep; obtain rfl := hstep.next; exact hb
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
    intro a v hv; exact hb a v (read.frame.2.2.1 ▸ hv)
  | retargetNa _ _ =>
    obtain ⟨_, _, read⟩ := LinkStep.retargetNa_iff.mp hstep
    obtain rfl := read.next; exact hb
  | collectDest _ =>
    subst hstep; exact hb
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
        dsimp only at hv
        split at hv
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
  | up _ _ =>
    obtain ⟨_, _, rfl⟩ := _root_.Link.Calls.step_up_frame hstep; exact hb
  | bareIpIn _ _ | bareIpOut _ =>
    obtain ⟨_, rfl, _⟩ := hstep; exact hb
termination_by match e with | .deviceRefusedOwn _ _ => 1 | _ => 0

theorem runs_dadNonce_bound {c : _root_.Link.Calls.Config} {l : List _root_.Link.Calls.Ev}
    {q : _root_.Link.Calls.State}
    (hrun : Machines.Rfc.Runs (fun x => x = _root_.Link.Calls.State.initial c) (_root_.Link.Calls.Step c) l q) :
    DadNonceBound c q := by
  induction hrun with
  | nil h0 => subst h0; intro a v hv; simp [_root_.Link.Calls.State.initial] at hv
  | snoc _ hstep ih => exact step_dadNonce_bound ih hstep

end LinkLayerProgress
