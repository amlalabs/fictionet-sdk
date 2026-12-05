import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.Nd.Core.Apply6Repair
import LinkLayer.Lemmas.Nd.Core.DadTimer
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.NextDue
import LinkLayer.Lemmas.Nd.Core.Query
import LinkLayer.Lemmas.Nd.Core.Router
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Lemmas.Nd.Core.WithDest
import LinkLayer.Lemmas.StationSend
import LinkLayer.Record.Clause.Calls

/-! # Neighbor Discovery core proofs for `Link<Arrays>`

This file: `readConfirmed`, `activeCount_set`, `apply6_spec`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerArp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerNdCore

attribute [local instance] LinkLayerNdCore.instDecidableEqOwnState_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqReach_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqSolicit_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqIsRouter_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqRouters_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqQueued_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqEnabled_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqTargetLink_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqConfirmed_linkLayer

/-- Read `discovery.Confirmed` to `Bool`. -/
def readConfirmed : discovery.Confirmed → Bool
  | .No => false
  | .Yes => true

theorem activeCount_set (l : List nd.Neighbour6) (i : Nat) (x : nd.Neighbour6) (hi : i < l.length) :
    let isAct (n : nd.Neighbour6) : Bool :=
      n.address != 0#u128 && !n.failed && match n.entry.reach with | .Incomplete | .Delay | .Probe => true | _ => false
    activeCount (l.set i x) + (if isAct l[i] then 1 else 0) = activeCount l + (if isAct x then 1 else 0) := by
  intro isAct
  have heq : ∀ y : nd.Neighbour6,
      (y.address != 0#u128 && !y.failed && match y.entry.reach with | .Incomplete | .Delay | .Probe => true | _ => false) = isAct y := fun _ => rfl
  have h1 : activeCount (l.set i x) = (l.set i x).countP isAct := by
    unfold activeCount; congr 1
  have h2 : activeCount l = l.countP isAct := by
    unfold activeCount; congr 1
  rw [h1, h2]
  exact countP_set isAct l i x hi

abbrev apply6QBase (s : ArrayLink) (q : _root_.Link.Calls.State) (address : U128)
    (after1 : Option nd.Entry) (actions : nd.Actions) (confirmed : discovery.Confirmed)
    (m : Bool) (observed : Bool := false) : _root_.Link.Calls.State :=
  let n1 := (q.nd.setEntry s.now.val (ip6Of address) (after1.map readEntry)
      (readConfirmed confirmed && (after1.map readEntry).any (·.reach == .reachable))).act
      (ip6Of address) (readActions actions) (if actions.queued = .Unreachable then some 32 else none)
  let hop := ip6Of address
  { q with nd := { n1 with
      since := fun x => if x = ip6Of address ∧ actions.solicit ≠ .Nothing then s.now.val else n1.since x
      missedDeadline := m
      failedUntil := if observed then (fun a => if a = hop then none else n1.failedUntil a) else n1.failedUntil } }

private theorem apply6QBase_failedUntil (s : ArrayLink) (q : _root_.Link.Calls.State)
    (address : U128) (after : Option nd.Entry) (actions : nd.Actions) (confirmed : discovery.Confirmed)
    (m observed : Bool) (a : U128) :
    (apply6QBase s q address after actions confirmed m observed).nd.failedUntil (ip6Of a) =
      if observed = true ∧ a = address then none else q.nd.failedUntil (ip6Of a) := by
  change (if observed = true then (fun hop => if hop = ip6Of address then none else q.nd.failedUntil hop)
    else q.nd.failedUntil) (ip6Of a) = _
  cases obs : observed
  · simp only [obs, Bool.false_eq_true, false_and, ↓reduceIte]
  · by_cases same : a = address
    · subst a
      simp only [obs, true_and, ↓reduceIte]
    · have hip : ip6Of a ≠ ip6Of address := fun h => same (ip6Of_inj h)
      simp only [obs, true_and, same, hip, ↓reduceIte]

private structure Apply6NoneKeep (s s2 : ArrayLink) : Prop where
  medium : s2.medium = s.medium
  address : s2.address = s.address
  addresses : s2.addresses = s.addresses
  addresses_len : s2.addresses_len = s.addresses_len
  neighbours : s2.neighbours = s.neighbours
  keep_ms : s2.keep_ms = s.keep_ms
  now : s2.now = s.now
  due : s2.due = s.due
  unheld_since : s2.unheld_since = s.unheld_since
  arp_due : s2.arp_due = s.arp_due
  owed_up_start : s2.owed_up_start = s.owed_up_start
  nd_eq : s2.nd = { s.nd with routers := s2.nd.routers, dests := s2.nd.dests, generation := s2.nd.generation }

private structure Apply6FinishKeep (s s2 s5 s' : ArrayLink) : Prop where
  medium : s'.medium = s.medium
  address : s'.address = s.address
  addresses : s'.addresses = s.addresses
  addresses_len : s'.addresses_len = s.addresses_len
  neighbours : s'.neighbours = s.neighbours
  keep_ms : s'.keep_ms = s.keep_ms
  owed_up : s'.owed_up = s2.owed_up
  owed_up_start : s'.owed_up_start = s2.owed_up_start
  owed_up_len : s'.owed_up_len = s2.owed_up_len
  now : s'.now = s.now
  due : s'.due = s5.due
  unheld_since : s'.unheld_since = s.unheld_since
  arp_due : s'.arp_due = s.arp_due

private structure Apply6Step12 (c : _root_.Link.Calls.Config) (s : ArrayLink)
    (q : _root_.Link.Calls.State) (address : U128) (after1 : Option nd.Entry)
    (actions : nd.Actions) (confirmed : discovery.Confirmed) (m : Bool) where
  s1 : ArrayLink
  s2 : ArrayLink
  hs1_eq : s1 = { s with nd := { s.nd with routers := s1.nd.routers, dests := s1.nd.dests, generation := s1.nd.generation } }
  hs2_eq : s2 = { s1 with
    owed := s2.owed, owed_start := s2.owed_start, owed_len := s2.owed_len,
    owed_up := s2.owed_up, owed_up_len := s2.owed_up_len }
  hs12_step : ∀ (K : ArrayLink → Result ArrayLink),
      (do
        let b ← match actions.routers with | .Keep => ok false | .Remove => ok true
        let self1 ← if b then discovery.Link.remove_router Mem s address else ok s
        let b1 ← match actions.queued with | .Keep => ok false | .Send => ok false | .Unreachable => ok true
        if b1 then discovery.Link.fail_resolution6 Mem self1 s.now address else K self1) = K s2
  hr_nodup1 : ∀ i j, i < 2 → j < 2 → i ≠ j → ∀ r1 r2, s1.nd.routers.val[i]? = some r1 → s1.nd.routers.val[j]? = some r2 →
    r1.address ≠ 0#u128 → r2.address ≠ 0#u128 → r1.address ≠ r2.address
  hr_eq1 : ∀ a, (if (readActions actions).contains .removeRouter then
      fun x => if x = ip6Of address then none else q.nd.routers x else q.nd.routers) a =
    (s1.nd.routers.val.find? (fun r => r.address != 0#u128 && decide (ip6Of r.address = a))).map
      (fun r => r.since.val + r.lifetime_ms.val)
  hr_f1 : ∀ r ∈ s1.nd.routers.val, r.address ≠ 0#u128 →
    r.since.val ≤ s.now.val ∧ r.until.val = activeAt (r.since.val + r.lifetime_ms.val)
  hr_due1 : ∀ r ∈ s1.nd.routers.val, r.address ≠ 0#u128 → s.due.val ≤ r.until.val
  hd_nodup1 : ∀ i j, i < 8 → j < 8 → i ≠ j → ∀ d1 d2, s1.nd.dests.val[i]? = some d1 → s1.nd.dests.val[j]? = some d2 →
    d1.destination ≠ 0#u128 → d2.destination ≠ 0#u128 → d1.destination ≠ d2.destination
  hd_nm1 : ∀ d ∈ s1.nd.dests.val, d.destination ≠ 0#u128 →
    d.destination.val / 2 ^ 120 ≠ 0xff ∧ d.hop ≠ 0#u128 ∧ d.hop.val / 2 ^ 120 ≠ 0xff
  hd_eq1 : ∀ a, (if (readActions actions).contains .removeRouter then
      q.nd.dest.dropRouter (ip6Of address) else q.nd.dest) a =
    (s1.nd.dests.val.find? (fun d => d.destination != 0#u128 && decide (ip6Of d.destination = a))).map
      (fun d => ip6Of d.hop)
  hs2_ost : s2.owed_start.val < 8
  hs2_olen : s2.owed_len.val ≤ 8 ∧ s2.owed_len.val ≤ s.owed_len.val
  hs2_arp : List.Forall₂ (ArpOwedRel (s.address.val.map _root_.Link.ofWire))
    (owedArps (ringElems s2.owed.val s2.owed_start.val s2.owed_len.val 8)) q.arp.owed
  hs2_ust : s2.owed_up_start.val < 32
  hs2_ulen : s2.owed_up_len.val ≤ 32
  hs2_upeq : (apply6QBase s q address after1 actions confirmed m).nd.owedUp =
    (ringElems s2.owed_up.val s2.owed_up_start.val s2.owed_up_len.val 32).map readOwedUp
  hs2_nd : ∃ dropped live,
    (apply6QBase s q address after1 actions confirmed m).nd.owedNa.Perm (dropped ++ live) ∧
    (∀ x ∈ dropped, m = true) ∧
    List.Forall₂ (NdNaRel c q s.address)
      (owedNds (ringElems s2.owed.val s2.owed_start.val s2.owed_len.val 8)) live
  hs2_keep : Apply6NoneKeep s s2
  hs2_no_unr :
    (actions.queued ≠ .Unreachable →
      s2.owed = s.owed ∧ s2.owed_start = s.owed_start ∧ s2.owed_len = s.owed_len) ∧
    (actions.routers = .Keep → actions.queued ≠ .Unreachable → s1 = s ∧ s2 = s)
  hs2_nd_fields : Apply6DiscoveryFields s s1 s2
  at0 : Usize
  hat0 : nd.Nd.place Mem s2.nd address = ok at0
  hat0_le : at0.val ≤ 8
  hat0_lt : at0.val < 8 → ∃ nb, s.nd.cache.val[at0.val]? = some nb ∧ nb.address = address
  hat0_ne : ∀ j < at0.val, ∀ nb, s.nd.cache.val[j]? = some nb → nb.address ≠ address
  hqb_keep :
    let q_base := apply6QBase s q address after1 actions confirmed m
    Apply6BaseStateFields q q_base m
  hqb_routers : ∀ a, (apply6QBase s q address after1 actions confirmed m).nd.routers a =
    (s2.nd.routers.val.find? (fun r => r.address != 0#u128 && decide (ip6Of r.address = a))).map
      (fun r => r.since.val + r.lifetime_ms.val)
  hqb_dests : ∀ a, (apply6QBase s q address after1 actions confirmed m).nd.dest a =
    (s2.nd.dests.val.find? (fun d => d.destination != 0#u128 && decide (ip6Of d.destination = a))).map
      (fun d => ip6Of d.hop)

private theorem apply6_step12 {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (address : U128) (after1 : Option nd.Entry)
    (actions : nd.Actions) (confirmed : discovery.Confirmed)
    (m : Bool) (hm : _root_.Link.Calls.missedAt c q.nd s.now.val m)
    (haddr_nz : address ≠ 0#u128) (haddr_nm : address.val / 2 ^ 120 ≠ 0xff)
    (hnu : actions.queued ≠ .Unreachable) :
    Nonempty (Apply6Step12 c s q address after1 actions confirmed m) := by
  let q_base := apply6QBase s q address after1 actions confirmed m
  -- Step 1: `actions.routers`
  have hstep1 : ∃ s1 : ArrayLink,
      (do let b ← match actions.routers with | .Keep => ok false | .Remove => ok true
          if b then discovery.Link.remove_router Mem s address else ok s) = ok s1 ∧
      s1 = { s with nd := { s.nd with routers := s1.nd.routers, dests := s1.nd.dests, generation := s1.nd.generation } } ∧
      (∀ i j, i < 2 → j < 2 → i ≠ j → ∀ r1 r2, s1.nd.routers.val[i]? = some r1 → s1.nd.routers.val[j]? = some r2 →
        r1.address ≠ 0#u128 → r2.address ≠ 0#u128 → r1.address ≠ r2.address) ∧
      (∀ a, (if (readActions actions).contains .removeRouter then
          fun x => if x = ip6Of address then none else q.nd.routers x else q.nd.routers) a =
        (s1.nd.routers.val.find? (fun r => r.address != 0#u128 && decide (ip6Of r.address = a))).map
          (fun r => r.since.val + r.lifetime_ms.val)) ∧
      (∀ r ∈ s1.nd.routers.val, r.address ≠ 0#u128 →
        r.since.val ≤ s.now.val ∧ r.until.val = activeAt (r.since.val + r.lifetime_ms.val)) ∧
      (∀ r ∈ s1.nd.routers.val, r.address ≠ 0#u128 → s.due.val ≤ r.until.val) ∧
      (∀ i j, i < 8 → j < 8 → i ≠ j → ∀ d1 d2, s1.nd.dests.val[i]? = some d1 → s1.nd.dests.val[j]? = some d2 →
        d1.destination ≠ 0#u128 → d2.destination ≠ 0#u128 → d1.destination ≠ d2.destination) ∧
      (∀ d ∈ s1.nd.dests.val, d.destination ≠ 0#u128 →
        d.destination.val / 2 ^ 120 ≠ 0xff ∧ d.hop ≠ 0#u128 ∧ d.hop.val / 2 ^ 120 ≠ 0xff) ∧
      (∀ a, (if (readActions actions).contains .removeRouter then
          q.nd.dest.dropRouter (ip6Of address) else q.nd.dest) a =
        (s1.nd.dests.val.find? (fun d => d.destination != 0#u128 && decide (ip6Of d.destination = a))).map
          (fun d => ip6Of d.hop)) ∧
      (actions.routers = .Keep → s1 = s) := by
    rw [readActions_contains_remove]
    cases hr : actions.routers with
    | Keep =>
      exact ⟨s, by simp, rfl, inv.routers_nodup, fun a => by simpa using inv.routers_eq a,
        inv.routers_fields, inv.due_bound.2.2.2, inv.dests_nodup, inv.dests_nonmcast,
        fun a => by simpa using inv.dests_eq a, fun _ => rfl⟩
    | Remove =>
      obtain ⟨s1, remove_router_post⟩ := remove_router_spec s address
      have hs1 := remove_router_post.run
      have hs1_eq := remove_router_post.frame
      have hrm_r := remove_router_post.routers
      have hrm_d := remove_router_post.dests
      have hr_gets : ∀ j < 2, s1.nd.routers.val[j]? =
          (s.nd.routers.val[j]?).map (fun r => if r.address = address then nd.NO_ROUTER6 else r) := by
        intro j hj; simpa [haddr_nz] using hrm_r j hj
      have hd_gets : ∀ j < 8, s1.nd.dests.val[j]? =
          (s.nd.dests.val[j]?).map (fun d => if d.hop = address then nd.NO_DEST6 else d) := by
        intro j hj; simpa [haddr_nz] using hrm_d j hj
      have hd_map : s1.nd.dests.val = s.nd.dests.val.map (fun d => if d.hop = address then nd.NO_DEST6 else d) := by
        apply List.ext_getElem?; intro j
        by_cases hj : j < 8
        · rw [hd_gets j hj, List.getElem?_map]
        · rw [List.getElem?_eq_none (by rw [dests_len_8]; omega), List.getElem?_eq_none (by simp [dests_len_8]; omega)]
      have hr_map : s1.nd.routers.val = s.nd.routers.val.map (fun r => if r.address = address then nd.NO_ROUTER6 else r) := by
        apply List.ext_getElem?; intro j
        by_cases hj : j < 2
        · rw [hr_gets j hj, List.getElem?_map]
        · rw [List.getElem?_eq_none (by rw [routers_len_2]; omega), List.getElem?_eq_none (by simp [routers_len_2]; omega)]
      refine ⟨s1, by simp [hs1], hs1_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun h => by cases h⟩
      · intro i j hi hj hij r1 r2 hr1 hr2 h1nz h2nz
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
      · intro a
        simp only [decide_true, ↓reduceIte]
        rw [routers_find?_remove s.nd.routers.val address s1.nd.routers.val (routers_len_2 s.nd) (routers_len_2 s1.nd) hr_gets a, inv.routers_eq a]
      · intro r hr hnz
        rw [hr_map] at hr; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
        split_ifs at hnz ⊢ with hxa
        · simp [nd.NO_ROUTER6] at hnz
        · exact inv.routers_fields x hx hnz
      · intro r hr hnz
        rw [hr_map] at hr; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
        split_ifs at hnz ⊢ with hxa
        · simp [nd.NO_ROUTER6] at hnz
        · exact inv.due_bound.2.2.2 x hx hnz
      · intro i j hi hj hij d1 d2 hd1 hd2 h1nz h2nz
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
      · intro d hd hnz
        rw [hd_map] at hd; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
        split_ifs at hnz ⊢ with hxa
        · simp [nd.NO_DEST6] at hnz
        · exact inv.dests_nonmcast x hx hnz
      · intro a
        simp only [decide_true, ↓reduceIte]
        rw [hd_map, dests_find?_drop_router s.nd.dests.val address haddr_nz
          (fun i j hi hj hij x y hx hy h1 h2 => inv.dests_nodup i j (by rw [dests_len_8] at hi; exact hi) (by rw [dests_len_8] at hj; exact hj) hij x y hx hy h1 h2) a]
        unfold _root_.Link.Nd.Host.DestinationCache.dropRouter
        rw [inv.dests_eq a]
  obtain ⟨s1, hs1_exec, hs1_eq, hr_nodup1, hr_eq1, hr_f1, hr_due1, hd_nodup1, hd_nm1, hd_eq1, hs1_keep_r⟩ := hstep1
  -- Step 2: `actions.queued` is not `Unreachable`, so the rest runs on `s1`
  have hstep2 : ∃ s2 : ArrayLink, s2 = s1 ∧
      s2 = { s1 with
        owed := s2.owed, owed_start := s2.owed_start, owed_len := s2.owed_len,
        owed_up := s2.owed_up, owed_up_len := s2.owed_up_len } ∧
      s2.owed_start.val < 8 ∧ (s2.owed_len.val ≤ 8 ∧ s2.owed_len.val ≤ s.owed_len.val) ∧
      List.Forall₂ (ArpOwedRel (s.address.val.map _root_.Link.ofWire))
        (owedArps (ringElems s2.owed.val s2.owed_start.val s2.owed_len.val 8)) q.arp.owed ∧
      s2.owed_up_start.val < 32 ∧ s2.owed_up_len.val ≤ 32 ∧
      q_base.nd.owedUp = (ringElems s2.owed_up.val s2.owed_up_start.val s2.owed_up_len.val 32).map readOwedUp ∧
      (∃ dropped live,
        q_base.nd.owedNa.Perm (dropped ++ live) ∧
        (∀ x ∈ dropped, m = true) ∧
        List.Forall₂ (NdNaRel c q s.address)
          (owedNds (ringElems s2.owed.val s2.owed_start.val s2.owed_len.val 8)) live) ∧
      ((actions.queued ≠ .Unreachable →
        s2.owed = s.owed ∧ s2.owed_start = s.owed_start ∧ s2.owed_len = s.owed_len) ∧
       (actions.routers = .Keep → actions.queued ≠ .Unreachable → s1 = s ∧ s2 = s)) := by
    have hs1_owed : s1.owed = s.owed ∧ s1.owed_start = s.owed_start ∧ s1.owed_len = s.owed_len ∧
        s1.owed_up = s.owed_up ∧ s1.owed_up_start = s.owed_up_start ∧ s1.owed_up_len = s.owed_up_len := by
      rw [hs1_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨dropped0, live0, hperm0, hdrop0, hlive0⟩ := inv.owed_nd_rel
    have hdrop0_m : ∀ x ∈ dropped0, m = true :=
      fun x hx => missedAt_of_dropped_mem inv hm hperm0 hdrop0 hx
    cases hq_act : actions.queued with
    | Keep | Send =>
      have hnu : (readActions actions).contains .addressUnreachable = false := by
        rw [readActions_contains_unreach, hq_act]; rfl
      have hup_eq : q_base.nd.owedUp = q.nd.owedUp := by
        simp only [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hnu, Bool.false_eq_true, ↓reduceIte, _root_.Link.Calls.pushOwedUp_nil]
      have hna_eq : q_base.nd.owedNa = q.nd.owedNa := by
        simp only [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hnu, Bool.false_eq_true, ↓reduceIte]
      refine ⟨s1, rfl, rfl, by rw [hs1_owed.2.1]; exact inv.owed_start_lt,
        ⟨by rw [hs1_owed.2.2.1]; exact inv.owed_len_le, by rw [hs1_owed.2.2.1]⟩,
        by rw [hs1_owed.1, hs1_owed.2.1, hs1_owed.2.2.1]; exact inv.owed_arp_rel,
        by rw [hs1_owed.2.2.2.2.1]; exact inv.owed_up_start_lt,
        by rw [hs1_owed.2.2.2.2.2]; exact inv.owed_up_len_le,
        by rw [hup_eq, hs1_owed.2.2.2.1, hs1_owed.2.2.2.2.1, hs1_owed.2.2.2.2.2]; exact inv.owed_up_eq,
        ⟨dropped0, live0, by rw [hna_eq]; exact hperm0, hdrop0_m,
          by rw [hs1_owed.1, hs1_owed.2.1, hs1_owed.2.2.1]; exact hlive0⟩,
        ⟨fun _ => ⟨hs1_owed.1, hs1_owed.2.1, hs1_owed.2.2.1⟩,
         fun hr _ => ⟨hs1_keep_r hr, hs1_keep_r hr⟩⟩⟩
    | Unreachable => exact absurd hq_act hnu
  obtain ⟨s2, hs2_exec, hs2_eq, hs2_ost, hs2_olen, hs2_arp, hs2_ust, hs2_ulen, hs2_upeq, hs2_nd, hs2_no_unr⟩ := hstep2
  have hs2_keep : Apply6NoneKeep s s2 := by
    rw [hs2_eq, hs1_eq]
    exact { medium := rfl, address := rfl, addresses := rfl, addresses_len := rfl, neighbours := rfl, keep_ms := rfl, now := rfl, due := rfl, unheld_since := rfl, arp_due := rfl, owed_up_start := rfl, nd_eq := rfl }
  have hs2_nd_fields : Apply6DiscoveryFields s s1 s2 := by
    rw [hs2_eq]; rw [hs1_eq]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hs12_step : ∀ (K : ArrayLink → Result ArrayLink),
      (do
        let b ← match actions.routers with | .Keep => ok false | .Remove => ok true
        let self1 ← if b then discovery.Link.remove_router Mem s address else ok s
        let b1 ← match actions.queued with | .Keep => ok false | .Send => ok false | .Unreachable => ok true
        if b1 then discovery.Link.fail_resolution6 Mem self1 s.now address else K self1) = K s2 := by
    intro K
    have h1 := hs1_exec
    rw [hs2_exec]
    cases hr : actions.routers <;> simp only [hr, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
    · rw [ok.injEq] at h1; subst h1
      cases hq' : actions.queued <;> simp only [hq', Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
      exact absurd hq' hnu
    · rw [h1, Std.bind_ok]
      cases hq' : actions.queued <;> simp only [hq', Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
      exact absurd hq' hnu
  -- Now run `nd.Nd.place s2.nd address`
  obtain ⟨at0, place_post⟩ := place_spec s2.nd address
  have hat0 := place_post.run
  have hat0_le := place_post.idx_le
  have hat0_lt_raw := place_post.found
  have hat0_ne_raw := place_post.no_dup
  have hat0_lt : at0.val < 8 → ∃ nb, s.nd.cache.val[at0.val]? = some nb ∧ nb.address = address := fun h => by
    rw [← hs2_nd_fields.cache]; exact (hat0_lt_raw h).2
  have hat0_ne : ∀ j < at0.val, ∀ nb, s.nd.cache.val[j]? = some nb → nb.address ≠ address := fun j hj nb hnb =>
    hat0_ne_raw haddr_nz j hj nb (by rw [hs2_nd_fields.cache]; exact hnb)
  -- Helper: `q_base` shares all non-cache/router/dest/owed fields with `q`
  have hqb_keep : Apply6BaseStateFields q q_base m := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, inv.ipv6_enabled, rfl, rfl, rfl⟩
  have hqb_routers : ∀ a, q_base.nd.routers a =
      (s2.nd.routers.val.find? (fun r => r.address != 0#u128 && decide (ip6Of r.address = a))).map
        (fun r => r.since.val + r.lifetime_ms.val) := by
    intro a; rw [hs2_nd_fields.routers]; exact hr_eq1 a
  have hqb_dests : ∀ a, q_base.nd.dest a =
      (s2.nd.dests.val.find? (fun d => d.destination != 0#u128 && decide (ip6Of d.destination = a))).map
        (fun d => ip6Of d.hop) := by
    intro a; rw [hs2_nd_fields.dests]; exact hd_eq1 a
  exact ⟨⟨s1, s2, hs1_eq, hs2_eq, hs12_step, hr_nodup1, hr_eq1, hr_f1, hr_due1, hd_nodup1, hd_nm1, hd_eq1,
    hs2_ost, hs2_olen, hs2_arp, hs2_ust, hs2_ulen, hs2_upeq, hs2_nd, hs2_keep, hs2_no_unr, hs2_nd_fields,
    at0, hat0, hat0_le, hat0_lt, hat0_ne, hqb_keep, hqb_routers, hqb_dests⟩⟩

private theorem apply6_none_branch {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (address : U128) (actions : nd.Actions) (confirmed : discovery.Confirmed)
    (m : Bool) (hm : _root_.Link.Calls.missedAt c q.nd s.now.val m)
    (haddr_nz : address ≠ 0#u128)
    (hsol_reach : (actions.solicit = .Multicast → ∃ en : nd.Entry, (none : Option nd.Entry) = some en ∧ en.reach = .Incomplete) ∧
      (actions.solicit = .Unicast → ∃ en : nd.Entry, (none : Option nd.Entry) = some en ∧ en.reach = .Probe))
    (h12 : Apply6Step12 c s q address none actions confirmed m)
    (observed : Bool)
    (hquiet : observed = false → ∀ row ∈ s.nd.cache.val, row.address = address →
      row.failed = true → row.deadline.val ≤ s.now.val) :
    let q_base := apply6QBase s q address none actions confirmed m observed
    ∃ s' es q',
      discovery.Link.apply6 Mem s s.now address none actions confirmed = ok s' ∧
      s' = { s with
        nd := { s.nd with
          cache := s'.nd.cache, routers := s'.nd.routers, dests := s'.nd.dests,
          generation := s'.nd.generation, ns_unheld := s'.nd.ns_unheld }
        owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len
        owed_up := s'.owed_up, owed_up_len := s'.owed_up_len
        due := s'.due } ∧
      Apply6Post s address none actions s' ∧
      Machines.Rfc.Runs (fun x => x = q_base) (_root_.Link.Calls.Step c) es q' ∧
      (∀ e ∈ es, SilentAt c s.now.val e ∧
        ((∃ a, e = .collect s.now.val a) ∨
         ((∃ act, e = .nsUnsendable s.now.val (ip6Of address) act) ∧
           ¬ ∃ a, q.nd.assigned a = true))) ∧
      StateInv c s' q' := by
    intro q_base
    unfold discovery.Link.apply6
    obtain ⟨s1, s2, hs1_eq, hs2_eq, hs12_step, hr_nodup1, hr_eq1, hr_f1, hr_due1, hd_nodup1, hd_nm1, hd_eq1,
      hs2_ost, hs2_olen, hs2_arp, hs2_ust, hs2_ulen, hs2_upeq, hs2_nd, hs2_keep, hs2_no_unr, hs2_nd_fields,
      at0, hat0, hat0_le, hat0_lt, hat0_ne, hqb_keep, hqb_routers, hqb_dests⟩ := h12
    have hsol_none : actions.solicit = .Nothing := by
      cases hs_act : actions.solicit with
      | Nothing => rfl
      | Multicast => obtain ⟨en, hen, _⟩ := hsol_reach.1 hs_act; cases hen
      | Unicast => obtain ⟨en, hen, _⟩ := hsol_reach.2 hs_act; cases hen
    have hact_sol_nil : ((readActions actions).filter fun x => x == .multicastNs || x == .unicastNs) = [] := by
      rw [readActions_filter_solicit, hsol_none]; rfl
    by_cases hlt : at0 < 8#usize
    · have hat0_8 : at0.val < 8 := hlt
      obtain ⟨evic, hevic_get, hevic_addr⟩ := hat0_lt hat0_8
      obtain ⟨evic0, hevic0, hevic0v⟩ := LinkStationSend.ok_of_spec
        (Slice.index_usize_spec s2.nd.cache.to_slice at0 (by simp [Slice.length, Array.val_to_slice, cache_len_8]; exact hat0_8))
      have hevic0_eq : evic0 = evic := by
        have h := List.getElem?_eq_getElem (by rw [cache_len_8]; exact hat0_8 : at0.val < s.nd.cache.val.length)
        rw [hevic_get] at h; simp only [Array.val_to_slice, hs2_nd_fields.cache] at hevic0v
        rw [hevic0v]; exact Option.some.inj h.symm
      rw [hevic0_eq] at hevic0
      let s3 : ArrayLink := { s2 with nd := { s2.nd with ns_unheld := whenMax s2.nd.ns_unheld evic.ns_spaced_from } }
      have hnote : discovery.Link.note_ns_evicted Mem s2 evic.ns_spaced_from = ok s3 := note_ns_evicted_spec s2 evic.ns_spaced_from
      obtain ⟨sl2, hsl2, hsl2v⟩ := LinkStationSend.ok_of_spec
        (Slice.update_spec s3.nd.cache.to_slice at0 nd.NO_NEIGHBOUR6 (by simp [Slice.length, Array.val_to_slice, cache_len_8]; exact hat0_8))
      let c_arr : Std.Array nd.Neighbour6 8#usize := arrayMutBack s3.nd.cache sl2
      let s' : ArrayLink := { s3 with nd := { s3.nd with cache := c_arr } }
      have hc_val : c_arr.val = s.nd.cache.val.set at0.val nd.NO_NEIGHBOUR6 := by
        have hb : sl2.val = s.nd.cache.val.set at0.val nd.NO_NEIGHBOUR6 := by
          rw [hsl2v, slice_set_val, Array.val_to_slice]; change _ = _; rw [hs2_nd_fields.cache]
        rw [arrayMutBack_val s3.nd.cache sl2 (by rw [hb, List.length_set, cache_len_8]; rfl), hb]
      have hs'_nd : s'.nd = { s.nd with
          cache := c_arr, routers := s2.nd.routers, dests := s2.nd.dests,
          generation := s2.nd.generation, ns_unheld := whenMax s.nd.ns_unheld evic.ns_spaced_from } := by
        dsimp only [s', s3]
        rw [hs2_keep.nd_eq]
      have hs'_exec : (do
          let b ← match actions.routers with | .Keep => ok false | .Remove => ok true
          let self1 ← if b then discovery.Link.remove_router Mem s address else ok s
          let b1 ← match actions.queued with | .Keep => ok false | .Send => ok false | .Unreachable => ok true
          if b1 then discovery.Link.fail_resolution6 Mem self1 s.now address else do
            let «at» ← nd.Nd.place Mem self1.nd address
            let i ← nd.Nd.cache_len Mem self1.nd
            if «at» < i then
              let s_ ← Mem.coreconvertAsRefSelf_Neighbours6SliceNeighbour6Inst.as_ref self1.nd.cache
              let evicted ← Slice.index_usize s_ «at»
              let self3 ← discovery.Link.note_ns_evicted Mem self1 evicted.ns_spaced_from
              let (s1_, as_mut_back) ← Mem.coreconvertAsMutSelf_Neighbours6SliceNeighbour6Inst.as_mut self3.nd.cache
              let s2_ ← Slice.update s1_ «at» nd.NO_NEIGHBOUR6
              ok { self3 with nd := { self3.nd with cache := as_mut_back s2_ } }
            else ok self1) = ok s' := by
        rw [hs12_step, hat0, Std.bind_ok, cache_len_eq, Std.bind_ok,
            ite_eq_left_of_eq_true _ _ (eq_true hlt), mem_cache_ref, Std.bind_ok, hevic0, Std.bind_ok,
            hnote, Std.bind_ok, mem_cache_mut, array_as_mut_eq, Std.bind_ok]
        change (do let s2_ ← Slice.update s3.nd.cache.to_slice at0 nd.NO_NEIGHBOUR6; ok { s3 with nd := { s3.nd with cache := arrayMutBack s3.nd.cache s2_ } }) = ok s'
        rw [hsl2, Std.bind_ok]
      -- Verify `StateInv c s' q_base`
      have hevic_el : s.nd.cache.val[at0.val]'(by rw [cache_len_8]; exact hat0_8) = evic := by
        have h := List.getElem?_eq_getElem (by rw [cache_len_8]; exact hat0_8 : at0.val < s.nd.cache.val.length)
        rw [hevic_get] at h; exact Option.some.inj h.symm
      have hevic_mem : evic ∈ s.nd.cache.val := List.mem_of_getElem? hevic_get
      have hcache_nodup' : ∀ i j, i < 8 → j < 8 → i ≠ j → ∀ n1 n2,
          s'.nd.cache.val[i]? = some n1 → s'.nd.cache.val[j]? = some n2 →
          n1.address ≠ 0#u128 → n2.address ≠ 0#u128 → n1.address ≠ n2.address := by
        intro i j hi hj hij n1 n2 hn1 hn2 h1nz h2nz
        have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
        rw [hcs, hc_val] at hn1 hn2
        by_cases hi0 : i = at0.val
        · subst hi0; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hat0_8)] at hn1; cases hn1; simp [nd.NO_NEIGHBOUR6] at h1nz
        · rw [List.getElem?_set_ne (Ne.symm hi0)] at hn1
          by_cases hj0 : j = at0.val
          · subst hj0; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hat0_8)] at hn2; cases hn2; simp [nd.NO_NEIGHBOUR6] at h2nz
          · rw [List.getElem?_set_ne (Ne.symm hj0)] at hn2
            exact inv.cache_nodup i j hi hj hij n1 n2 hn1 hn2 h1nz h2nz
      have hcache_eq' : ∀ a, q_base.nd.cache a =
          (s'.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = a))).bind (fun n => if n.failed then none else some (readEntry n.entry)) := by
        intro a
        have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
        rw [hcs, hc_val, cache_find?_set_other s.nd.cache.val at0.val nd.NO_NEIGHBOUR6 (by rw [cache_len_8]; exact hat0_8)
          (fun i j hi hj hij x y hx hy h1 h2 => inv.cache_nodup i j (by rw [cache_len_8] at hi; exact hi) (by rw [cache_len_8] at hj; exact hj) hij x y hx hy h1 h2)
          (fun h => by simp [nd.NO_NEIGHBOUR6] at h) a, hevic_el, hevic_addr]
        have hno0 : nd.NO_NEIGHBOUR6.address = 0#u128 := by simp [nd.NO_NEIGHBOUR6]
        rw [hno0]
        simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, haddr_nz, true_and]
        by_cases ha : a = ip6Of address
        · subst ha
          simp only [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
            Option.map_none, not_false_eq_true, and_self, ↓reduceIte]
        · simp only [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
            Option.map_none, ha, ↓reduceIte]
          exact inv.cache_eq a
      have howed_nd' : ∃ dropped live, q_base.nd.owedNa.Perm (dropped ++ live) ∧
          (∀ x ∈ dropped, q_base.nd.missedDeadline = true ∨
            ((q_base.nd.own.any fun o => o.address == x.target && o.anycast) = true ∧
              (_root_.Link.Nd.isUnspecified x.ip.src = true ∨
                (q_base.nd.cache x.ip.src).any (·.reach != .incomplete) = true) ∧
              x.received + 1000 < s'.now.val)) ∧
          List.Forall₂ (NdNaRel c q_base s'.address) (owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8)) live := by
        obtain ⟨dr, lv, hp, hd, hl⟩ := hs2_nd
        refine ⟨dr, lv, hp, fun x hx => Or.inl (by rw [hqb_keep.missed_deadline]; exact hd x hx), ?_⟩
        have hs'_ow : s'.owed = s2.owed ∧ s'.owed_start = s2.owed_start ∧ s'.owed_len = s2.owed_len ∧ s'.address = s.address :=
          ⟨rfl, rfl, rfl, hs2_keep.address⟩
        rw [hs'_ow.1, hs'_ow.2.1, hs'_ow.2.2.1, hs'_ow.2.2.2]
        refine hl.imp fun out sol hrel => ?_
        have hassign : q_base.nd.assigned sol.target = q.nd.assigned sol.target := by
          unfold _root_.Link.Calls.NdState.assigned; rw [hqb_keep.own]
        have hanyc_eq : ndNaAnycastOf q_base.nd.own sol = ndNaAnycastOf q.nd.own sol := by
          rw [hqb_keep.own]
        have hrep_eq : ndNaReplyOf q_base.nd.own s.address sol = ndNaReplyOf q.nd.own s.address sol := by
          simp only [ndNaReplyOf, hanyc_eq]
        refine {
          received_le := by rw [hqb_keep.arp]; exact hrel.received_le
          header_source := by rw [hrep_eq]; exact hrel.header_source
          destination_eq := by rw [hrep_eq]; exact hrel.destination_eq
          option_eq := by rw [hrep_eq]; exact hrel.option_eq
          target_link_ok := ?_
          anycast_at_ok := by rw [hanyc_eq]; exact hrel.anycast_at_ok
          target_assigned := by rw [hqb_keep.own]; exact hrel.target_assigned
          target_nonmcast := hrel.target_nonmcast
          target_nonzero := hrel.target_nonzero
          src_nonloopback := hrel.src_nonloopback
          src_nonmcast := hrel.src_nonmcast
          icmp_type := hrel.icmp_type
          icmp_valid := hrel.icmp_valid
          icmp_target := hrel.icmp_target }
        have r5 := hrel.target_link_ok
        rw [hrep_eq]
        cases htl : out.target_link with
        | Known =>
          rw [htl] at r5
          by_cases hmc : _root_.Link.Nd.isMulticast (ndNaReplyOf q.nd.own s.address sol).destination = true
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hmc)] at r5 ⊢; exact r5
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hmc)] at r5 ⊢
            intro en' hen' hne'
            dsimp only [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry] at hen'
            split_ifs at hen' with heq_d
            · cases hen'
            · exact r5 en' hen' hne'
        | Resolve =>
          rw [htl] at r5
          refine ⟨r5.1, ?_⟩
          dsimp only [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
          split_ifs with heq_d
          · rfl
          · exact r5.2
      have hact_lt' : activeCount s'.nd.cache.val < 8 := by
        have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
        rw [hcs, hc_val]
        have h := activeCount_set s.nd.cache.val at0.val nd.NO_NEIGHBOUR6 (by rw [cache_len_8]; exact hat0_8)
        dsimp only at h
        have hno_act : (nd.NO_NEIGHBOUR6.address != 0#u128 && !nd.NO_NEIGHBOUR6.failed && match nd.NO_NEIGHBOUR6.entry.reach with
            | .Incomplete | .Delay | .Probe => true | _ => false) = false := by simp [nd.NO_NEIGHBOUR6]
        simp only [hno_act, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
        have hinv_a := inv.active_count_lt
        split_ifs at h <;> omega
      have hns_perm' : q_base.nd.owedNs.Perm (s'.nd.cache.val.filterMap fun n =>
          if n.address == 0#u128 then none else (readSolicit n.want_ns).map (ip6Of n.address, ·)) := by
        have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
        rw [hcs, hc_val]
        let f : nd.Neighbour6 → Option (_root_.Link.Nd.Ip6 × _root_.Link.Nd.Host.Action) :=
          fun n => if n.address == 0#u128 then none else (readSolicit n.want_ns).map (ip6Of n.address, ·)
        have hfm := filterMap_set_perm f s.nd.cache.val at0.val nd.NO_NEIGHBOUR6 (by rw [cache_len_8]; exact hat0_8)
        have hfno : f nd.NO_NEIGHBOUR6 = none := by simp [f, nd.NO_NEIGHBOUR6]
        have hqb_ns : q_base.nd.owedNs = q.nd.owedNs.filter (fun p => if p.1 = ip6Of address then false else true) := by
          simp [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hact_sol_nil]
        rw [hqb_ns, hfm.1, hfno, Option.toList_none, List.append_nil]
        have hfilt_perm := List.Perm.filter (fun p : _root_.Link.Nd.Ip6 × _root_.Link.Nd.Host.Action => if p.1 = ip6Of address then false else true) inv.owedNs_perm
        refine hfilt_perm.trans ?_
        rw [hfm.2, List.filter_append, List.filter_append]
        have hmid : ((f (s.nd.cache.val[at0.val]'(by rw [cache_len_8]; exact hat0_8))).toList).filter (fun p => if p.1 = ip6Of address then false else true) = [] := by
          rw [hevic_el]; dsimp only [f]; rw [hevic_addr]
          cases hwn : evic.want_ns <;> simp [readSolicit, haddr_nz]
        have hkeep_list : ∀ l : List nd.Neighbour6, (∀ nb ∈ l, nb.address ≠ address) →
            (l.filterMap f).filter (fun p => if p.1 = ip6Of address then false else true) = l.filterMap f := by
          intro l hl
          rw [List.filter_eq_self]; intro p hp
          obtain ⟨nb, hnb, hfp⟩ := List.mem_filterMap.mp hp
          have hne_a := hl nb hnb
          dsimp only [f] at hfp
          by_cases hz : (nb.address == 0#u128) = true
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hz)] at hfp; cases hfp
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hz)] at hfp
            cases hwn : nb.want_ns <;> simp only [readSolicit, hwn, Option.map_none, Option.map_some] at hfp
            · cases hfp
            · cases hfp; have hne_ip : ip6Of nb.address ≠ ip6Of address := fun e => hne_a (ip6Of_inj e); simp [hne_ip]
            · cases hfp; have hne_ip : ip6Of nb.address ≠ ip6Of address := fun e => hne_a (ip6Of_inj e); simp [hne_ip]
        have hkeep_take : ((s.nd.cache.val.take at0.val).filterMap f).filter (fun p => if p.1 = ip6Of address then false else true) =
            (s.nd.cache.val.take at0.val).filterMap f := by
          refine hkeep_list _ fun nb hnb => ?_
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
          have hj_lt : j < at0.val := by rw [List.length_take] at hj; omega
          exact hat0_ne j hj_lt _ (by rw [← List.getElem?_take_of_lt hj_lt, List.getElem?_eq_getElem hj])
        have hkeep_drop : ((s.nd.cache.val.drop (at0.val + 1)).filterMap f).filter (fun p => if p.1 = ip6Of address then false else true) =
            (s.nd.cache.val.drop (at0.val + 1)).filterMap f := by
          refine hkeep_list _ fun nb hnb => ?_
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
          have hj8 : at0.val + 1 + j < 8 := by rw [List.length_drop, cache_len_8] at hj; omega
          have hget : s.nd.cache.val[at0.val + 1 + j]? = some ((s.nd.cache.val.drop (at0.val + 1))[j]'hj) := by
            rw [← List.getElem?_drop, List.getElem?_eq_getElem hj]
          by_cases hnz : ((s.nd.cache.val.drop (at0.val + 1))[j]'hj).address = 0#u128
          · rw [hnz]; exact Ne.symm haddr_nz
          · rw [← hevic_addr]
            exact inv.cache_nodup (at0.val + 1 + j) at0.val hj8 hat0_8 (by omega) _ _ hget hevic_get hnz (hevic_addr ▸ haddr_nz)
        rw [hmid, hkeep_take, hkeep_drop, List.append_nil]
      refine ⟨s', [], q_base, hs'_exec, ?_, ?_, .nil rfl, by simp, ?_⟩
      · dsimp only [s', s3]; rw [hs2_eq, hs1_eq]
      · refine ⟨by dsimp only [s', s3]; rw [hs2_keep.due],
          fun hnu _ => by dsimp only [s', s3]; exact hs2_no_unr.1 hnu, ?_, ?_, ?_, (fun _ h => by cases h),
          by dsimp only [s', s3]; exact hs2_olen.2,
          (fun hr hq => by
            obtain ⟨_, hs2_id⟩ := hs2_no_unr.2 hr hq
            dsimp only [s', s3]; rw [hs2_id]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩),
          fun _ h => by cases h⟩
        · intro nb' hnb' hnz _
          have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
          rw [hcs, hc_val] at hnb'
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb'
          by_cases hja : j = at0.val
          · subst hja; rw [List.getElem_set_self] at hnz; simp [nd.NO_NEIGHBOUR6] at hnz
          · rw [List.getElem_set_ne (Ne.symm hja)]; exact List.getElem_mem (by simpa using hj)
        · intro nb' hnb' hna
          have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
          rw [hcs, hc_val] at hnb'
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb'
          have hj8 : j < 8 := by rw [List.length_set, cache_len_8] at hj; exact hj
          by_cases hja : j = at0.val
          · subst hja; rw [List.getElem_set_self] at hna; exact absurd (by simpa [nd.NO_NEIGHBOUR6] using hna) haddr_nz.symm
          · rw [List.getElem_set_ne (Ne.symm hja)] at hna
            have hget : s.nd.cache.val[j]? = some (s.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)) :=
              List.getElem?_eq_getElem (by rw [cache_len_8]; exact hj8)
            exact absurd (hna.trans hevic_addr.symm)
              (inv.cache_nodup j at0.val hj8 hat0_8 hja _ _ hget hevic_get (hna ▸ haddr_nz) (hevic_addr ▸ haddr_nz))
        · intro r hr hrz
          rw [hs'_nd, hs2_nd_fields.routers] at hr
          exact routers_mem_of_find?_eq inv (routers_len_2 s1.nd) hr_nodup1 address actions hr_eq1 r hr hrz
      · have hinv_m := inv.with_missedDeadline m (by intro h; unfold _root_.Link.Calls.missedAt at hm; exact hm.mpr (Or.inl h))
        exact
          { hinv_m with
            medium := hs2_keep.medium.trans inv.medium
            station_hw := by rw [hs2_keep.address]; exact inv.station_hw
            station_mac := by rw [hs2_keep.address]; exact inv.station_mac
            station_timeout := by rw [hs2_keep.keep_ms]; exact inv.station_timeout
            station_broadcasts := by dsimp only [s', s3]; rw [hs2_eq, hs1_eq]; exact inv.station_broadcasts
            nb_arp_unresolved_wanted := by dsimp only [s', s3]; rw [hs2_eq, hs1_eq]; exact inv.nb_arp_unresolved_wanted
            nb_arp_attempts := by dsimp only [s', s3]; rw [hs2_eq, hs1_eq]; exact inv.nb_arp_attempts
            nb_arp_waiting := by dsimp only [s', s3]; rw [hs2_eq, hs1_eq]; exact inv.nb_arp_waiting
            nb_arp_cooldown := by dsimp only [s', s3]; rw [hs2_eq, hs1_eq]; exact inv.nb_arp_cooldown
            keep_ms_eq := by rw [hs2_keep.keep_ms]; exact inv.keep_ms_eq
            transmits_eq := by rw [hs'_nd]; exact inv.transmits_eq
            dad_one := by rw [hs'_nd]; exact inv.dad_one
            loopback_s := by rw [hs'_nd]; exact inv.loopback_s
            clock_eq := by rw [hqb_keep.arp, hs2_keep.now]; exact inv.clock_eq
            addrs4_len := by rw [hs2_keep.addresses_len]; exact inv.addrs4_len
            addrs4_nodup := by rw [hs2_keep.addresses, hs2_keep.addresses_len]; exact inv.addrs4_nodup
            addrs4_eq := by rw [hqb_keep.addrs4, hs2_keep.addresses, hs2_keep.addresses_len]; exact inv.addrs4_eq
            nb_nodup := by rw [hs2_keep.neighbours]; exact inv.nb_nodup
            nb_resolved_in_table := by rw [hqb_keep.arp, hs2_keep.neighbours, hs2_keep.keep_ms, hs2_keep.now]; exact inv.nb_resolved_in_table
            table_in_nb := by rw [hqb_keep.arp, hs2_keep.neighbours, hs2_keep.keep_ms, hs2_keep.now, hs2_keep.unheld_since]; exact inv.table_in_nb
            table_pro := by rw [hqb_keep.arp, hs2_keep.now]; exact inv.table_pro
            table_nodup := by rw [hqb_keep.arp]; exact inv.table_nodup
            asked_bound := by rw [hqb_keep.arp, hs2_keep.neighbours, hs2_keep.now]; exact inv.asked_bound
            asked_spacing := by rw [hqb_keep.arp]; exact inv.asked_spacing
            nb_asked_le := by rw [hs2_keep.neighbours, hs2_keep.now]; exact inv.nb_asked_le
            unheld_le := by rw [hs2_keep.now, hs2_keep.unheld_since]; exact inv.unheld_le
            arp_due_bound := by rw [hs2_keep.addresses_len, hs2_keep.neighbours, hs2_keep.keep_ms, hs2_keep.unheld_since, hs2_keep.arp_due]; exact inv.arp_due_bound
            nb_want_unicast := by rw [hs2_keep.neighbours]; exact inv.nb_want_unicast
            owed_start_lt := hs2_ost
            owed_len_le := hs2_olen.1
            owed_arp_rel := by rw [hqb_keep.arp, hs2_keep.address]; exact hs2_arp
            owed_nd_rel := howed_nd'
            owed_up_start_lt := hs2_ust
            owed_up_len_le := hs2_ulen
            owed_up_eq := hs2_upeq
            ipv6_enabled := hqb_keep.ipv6_enabled
            own_len_le := by rw [hs'_nd]; exact inv.own_len_le
            own_nonzero := by rw [hs'_nd]; exact inv.own_nonzero
            own_nodup := by rw [hs'_nd]; exact inv.own_nodup
            own_eq := by rw [hqb_keep.own, hs'_nd]; exact inv.own_eq
            dups_mem := by rw [hqb_keep.dups, hs'_nd]; exact inv.dups_mem
            dups_false := by rw [hqb_keep.dups]; exact inv.dups_false
            own_dad_inv := by rw [hqb_keep.started, hqb_keep.dad_times, hs'_nd, hs2_keep.now]; exact inv.own_dad_inv
            own_refused_inv := by (try rw [hqb_keep.started]); (try rw [hqb_keep.dad_times]); (try rw [hs'_nd]); (try rw [hs2_keep.now]); exact inv.own_refused_inv
            active_count_lt := hact_lt'
            cache_nodup := hcache_nodup'
            cache_failed := by
              have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
              rw [hcs, hc_val]
              exact cacheFailed_set _ _ _ inv.cache_failed (fun h => (h (by simp [nd.NO_NEIGHBOUR6])).elim)
            nd_cooldown := by
              have cache : s'.nd.cache = c_arr := by rw [hs'_nd]
              have clock : s'.now = s.now := by dsimp only [s', s3]; rw [hs2_eq, hs1_eq]
              rw [cache, hc_val, clock]
              have empty : nd.NO_NEIGHBOUR6.failed = false := by simp [nd.NO_NEIGHBOUR6]
              cases hobs : observed
              · refine inv.nd_cooldown.writeWithoutFailure hevic_get ?_ (by simp [empty]) ?_
                · intro _ failed
                  exact hquiet hobs _ (List.mem_of_getElem? hevic_get) hevic_addr failed
                · funext a
                  simp [q_base, apply6QBase, hobs, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
              · refine NdCooldownInv.update (key := address) (expiry := none) inv.nd_cooldown
                  hevic_get ?_ ?_ (by simp [empty]) ?_ (by simp [empty])
                · intro i row hrow addressEq
                  obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp hrow
                  by_contra distinct
                  exact inv.cache_nodup i at0.val (by simpa [cache_len_8] using hi) hat0_8 distinct
                    row _ hrow hevic_get (addressEq ▸ haddr_nz) (hevic_addr ▸ haddr_nz)
                    (addressEq.trans hevic_addr.symm)
                · intro _ distinct
                  exact (distinct hevic_addr).elim
                · intro a
                  simpa [q_base, hobs] using apply6QBase_failedUntil s q address none actions confirmed m observed a
            cache_nonmcast := by
              intro n hn hnz
              have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
              rw [hcs, hc_val] at hn
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
              by_cases hja : j = at0.val
              · subst hja; rw [List.getElem_set_self] at hnz; simp [nd.NO_NEIGHBOUR6] at hnz
              · rw [List.getElem_set_ne (Ne.symm hja)] at hnz ⊢
                exact inv.cache_nonmcast _ (List.getElem_mem (by simpa using hj)) hnz
            cache_eq := hcache_eq'
            cache_fields := by
              intro n hn hnz
              have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
              rw [hcs, hc_val] at hn
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
              have hj8 : j < 8 := by rw [List.length_set, cache_len_8] at hj; exact hj
              by_cases hja : j = at0.val
              · subst hja; rw [List.getElem_set_self] at hnz; simp [nd.NO_NEIGHBOUR6] at hnz
              · rw [List.getElem_set_ne (Ne.symm hja)] at hnz ⊢
                have hget : s.nd.cache.val[j]? = some (s.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)) :=
                  List.getElem?_eq_getElem (by rw [cache_len_8]; exact hj8)
                have hne_a : (s.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)).address ≠ address := by
                  rw [← hevic_addr]
                  exact inv.cache_nodup j at0.val hj8 hat0_8 hja _ _ hget hevic_get hnz (hevic_addr ▸ haddr_nz)
                have hne_ip : ip6Of (s.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)).address ≠ ip6Of address :=
                  fun e => hne_a (ip6Of_inj e)
                have hcf := inv.cache_fields _ (List.getElem_mem (by rw [cache_len_8]; exact hj8)) hnz
                have hdl_eq : cacheDeadline s'.nd (s.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)) =
                    cacheDeadline s.nd (s.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)) := by
                  unfold cacheDeadline; rw [hs'_nd]
                have hsince_q : q_base.nd.since (ip6Of (s.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)).address) =
                    q.nd.since (ip6Of (s.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)).address) := by
                  simp [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hne_ip]
                have hsent_q : q_base.nd.sent (ip6Of (s.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)).address) =
                    q.nd.sent (ip6Of (s.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)).address) := by
                  simp [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hne_ip]
                rw [hsince_q, hsent_q, hdl_eq, hs2_keep.now]; exact hcf
            owedNs_perm := hns_perm'
            nsTimes_bound := by
              intro a t ht
              rw [hqb_keep.ns_times] at ht
              have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
              have hnu : s'.nd.ns_unheld = whenMax s.nd.ns_unheld evic.ns_spaced_from := by rw [hs'_nd]
              rcases inv.nsTimes_bound a t ht with ⟨nb, hnb, hnbz, hnba, l, hnl, htl⟩ | ⟨hnc, u, hu, htu⟩
              · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
                by_cases hja : j = at0.val
                · subst hja; rw [hevic_el] at hnl hnba
                  obtain ⟨u', hu', hle'⟩ := whenMax_ge_right s.nd.ns_unheld evic.ns_spaced_from l hnl
                  refine Or.inr ⟨fun nb' hnb' => ?_, u', hnu.trans hu', by omega⟩
                  rw [hcs, hc_val] at hnb'
                  rw [← hnba]
                  exact uncached_of_replaced (cache_len_8 _) hevic_get (hevic_addr ▸ haddr_nz) inv.cache_nodup
                    (fun h => by simp [nd.NO_NEIGHBOUR6] at h) nb' hnb'
                · left
                  refine ⟨s.nd.cache.val[j]'hj, ?_, hnbz, hnba, l, hnl, htl⟩
                  rw [hcs, hc_val]
                  have hmem_s : (s.nd.cache.val.set at0.val nd.NO_NEIGHBOUR6)[j]'(by rw [List.length_set]; exact hj) = s.nd.cache.val[j]'hj :=
                    List.getElem_set_ne (Ne.symm hja) _
                  rw [← hmem_s]; exact List.getElem_mem _
              · obtain ⟨u', hu', hle'⟩ := whenMax_ge_left s.nd.ns_unheld evic.ns_spaced_from u hu
                refine Or.inr ⟨fun nb' hnb' => ?_, u', hnu.trans hu', by omega⟩
                rw [hcs, hc_val] at hnb'
                exact uncached_set hnc (fun h => by simp [nd.NO_NEIGHBOUR6] at h) nb' hnb'
            ns_unheld_le := by
              intro u hu
              have hnu : s'.nd.ns_unheld = whenMax s.nd.ns_unheld evic.ns_spaced_from := by rw [hs'_nd]
              rw [hnu] at hu; rw [hs2_keep.now]
              exact whenMax_le_bound s.nd.ns_unheld evic.ns_spaced_from s.now.val inv.ns_unheld_le
                (inv.cache_fields evic hevic_mem (hevic_addr ▸ haddr_nz)).2.2.2.2.2.2.2.2.2 u hu
            cache_spaced_le_since := by
              intro n hn hnz l hl
              have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
              rw [hcs, hc_val] at hn
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
              by_cases hja : j = at0.val
              · subst hja; rw [List.getElem_set_self] at hnz; simp [nd.NO_NEIGHBOUR6] at hnz
              · rw [List.getElem_set_ne (Ne.symm hja)] at hnz hl ⊢
                exact inv.cache_spaced_le_since _ (List.getElem_mem (by simpa using hj)) hnz l hl
            retransChangedAt_le := by rw [hqb_keep.retrans_changed_at, hs2_keep.now]; exact inv.retransChangedAt_le
            routers_nodup := by rw [hs'_nd, hs2_nd_fields.routers]; exact hr_nodup1
            routers_eq := by intro a; rw [hs'_nd]; exact hqb_routers a
            routers_fields := by rw [hs'_nd, hs2_nd_fields.routers, hs2_keep.now]; exact hr_f1
            dests_nodup := by rw [hs'_nd, hs2_nd_fields.dests]; exact hd_nodup1
            dests_nonmcast := by rw [hs'_nd, hs2_nd_fields.dests]; exact hd_nm1
            dest_next_lt := by rw [hs'_nd]; exact inv.dest_next_lt
            dests_eq := by intro a; rw [hs'_nd]; exact hqb_dests a
            vars_eq := by rw [hqb_keep.vars, hs'_nd]; exact inv.vars_eq
            mtu_bounds := by rw [hs'_nd]; exact inv.mtu_bounds
            retrans_bounds := by rw [hs'_nd]; exact inv.retrans_bounds
            reachable_bounds := by rw [hs'_nd]; exact inv.reachable_bounds
            enabled_eq := by rw [hqb_keep.enabled, hs'_nd]; exact inv.enabled_eq
            enabled_inv := by rw [hs'_nd, hs2_keep.now]; exact inv.enabled_inv
            rs_len := by rw [hqb_keep.rs, hqb_keep.ras, hs'_nd, hs2_keep.now]; exact inv.rs_len
            rs_last := by rw [hqb_keep.rs, hs'_nd, hs2_keep.now]; exact inv.rs_last
            rs_solicit_at := by rw [hqb_keep.rs, hqb_keep.ras, hs'_nd]; exact inv.rs_solicit_at
            due_bound := by
              obtain ⟨d1, d2, d3, d4⟩ := inv.due_bound
              refine ⟨by rw [hs'_nd, hs2_keep.due]; exact d1,
                by rw [hs'_nd, hs2_keep.due]; exact d2, ?_,
                by rw [hs'_nd, hs2_nd_fields.routers, hs2_keep.due]; exact hr_due1⟩
              intro n hn hnz
              have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
              have hrt : s'.nd.retrans_ms = s.nd.retrans_ms := by rw [hs'_nd]
              rw [hcs, hc_val] at hn
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
              by_cases hja : j = at0.val
              · subst hja; rw [List.getElem_set_self] at hnz; simp [nd.NO_NEIGHBOUR6] at hnz
              · rw [List.getElem_set_ne (Ne.symm hja)] at hnz ⊢
                obtain ⟨ha, hb⟩ := d3 _ (List.getElem_mem (by simpa using hj)) hnz
                refine ⟨by rw [hs2_keep.due]; exact ha, fun hwn => ?_⟩
                rw [hs2_keep.due, hrt]
                exact hb hwn }
    · -- `at0 = 8`: `address` not in cache, `after1 = none`, return `s2` unchanged!
      have hat0_8 : at0.val = 8 := by have : ¬ (at0.val < 8) := fun h => hlt h; omega
      have hnone_q : q.nd.cache (ip6Of address) = none := by
        refine cache_none_of_absent inv address fun nb hnb => ?_
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
        have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
        exact hat0_ne j (by omega) _ (List.getElem?_eq_getElem hj)
      have hqb_cache : q_base.nd.cache = q.nd.cache := by
        funext a; dsimp only [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
        split_ifs with ha
        · subst ha; exact hnone_q.symm
        · rfl
      have hqb_since : q_base.nd.since = q.nd.since := by
        have hsol_n : actions.solicit = .Nothing := by
          cases h : actions.solicit with
          | Nothing => rfl
          | Multicast => obtain ⟨_, ha, _⟩ := hsol_reach.1 h; cases ha
          | Unicast => obtain ⟨_, ha, _⟩ := hsol_reach.2 h; cases ha
        funext a; simp [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hnone_q, hsol_n]
      have hqb_sent : q_base.nd.sent = q.nd.sent := by
        funext a; simp [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hnone_q]
      have hqb_ns : q_base.nd.owedNs = q.nd.owedNs := by
        simp only [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hact_sol_nil, List.map_nil, List.append_nil]
        rw [List.filter_eq_self]
        intro p hp
        have hmem := inv.owedNs_perm.subset hp
        obtain ⟨nb, hnb, hfp⟩ := List.mem_filterMap.mp hmem
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
        have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
        have hne := hat0_ne j (by omega) _ (List.getElem?_eq_getElem hj)
        by_cases hz : ((s.nd.cache.val[j]'hj).address == 0#u128) = true
        · simp [hz] at hfp
        · simp only [hz, ↓reduceIte] at hfp
          cases hwn : (s.nd.cache.val[j]'hj).want_ns <;> simp [readSolicit, hwn] at hfp
          all_goals (subst hfp; have hne_ip : ip6Of (s.nd.cache.val[j]'hj).address ≠ ip6Of address := fun e => hne (ip6Of_inj e); simp [hne_ip])
      have hs2_exec' : discovery.Link.apply6 Mem s s.now address none actions confirmed = ok s2 := by
        unfold discovery.Link.apply6
        refine (hs12_step _).trans ?_
        dsimp only
        rw [hat0, Std.bind_ok, cache_len_eq, Std.bind_ok,
            ite_eq_right_of_eq_false _ _ (eq_false hlt)]
      refine ⟨s2, [], q_base, hs2_exec', by rw [hs2_eq, hs1_eq], ?_, .nil rfl, by simp, ?_⟩
      · refine ⟨by rw [hs2_keep.due], fun hnu _ => hs2_no_unr.1 hnu,
          fun nb' hnb' _ _ => by rw [hs2_nd_fields.cache] at hnb'; exact hnb', ?_, ?_, (fun _ h => by cases h),
          hs2_olen.2,
          (fun hr hq => by
            obtain ⟨hs1_id, hs2_id⟩ := hs2_no_unr.2 hr hq
            rw [hs2_id]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩),
          fun _ h => by cases h⟩
        · intro nb' hnb' hna
          rw [hs2_nd_fields.cache] at hnb'
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb'
          have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
          exact absurd hna (hat0_ne j (by omega) _ (List.getElem?_eq_getElem hj))
        · intro r hr hrz
          rw [hs2_nd_fields.routers] at hr
          exact routers_mem_of_find?_eq inv (routers_len_2 s1.nd) hr_nodup1 address actions hr_eq1 r hr hrz
      have hinv_m := inv.with_missedDeadline m (by intro h; unfold _root_.Link.Calls.missedAt at hm; exact hm.mpr (Or.inl h))
      obtain ⟨dr, lv, hp, hd, hl⟩ := hs2_nd
      exact
        { hinv_m with
          medium := hs2_keep.medium.trans inv.medium
          station_hw := by rw [hs2_keep.address]; exact inv.station_hw
          station_mac := by rw [hs2_keep.address]; exact inv.station_mac
          station_timeout := by rw [hs2_keep.keep_ms]; exact inv.station_timeout
          station_broadcasts := by rw [hs2_eq, hs1_eq]; exact inv.station_broadcasts
          nb_arp_unresolved_wanted := by rw [hs2_eq, hs1_eq]; exact inv.nb_arp_unresolved_wanted
          nb_arp_attempts := by rw [hs2_eq, hs1_eq]; exact inv.nb_arp_attempts
          nb_arp_waiting := by rw [hs2_eq, hs1_eq]; exact inv.nb_arp_waiting
          nb_arp_cooldown := by rw [hs2_eq, hs1_eq]; exact inv.nb_arp_cooldown
          keep_ms_eq := by rw [hs2_keep.keep_ms]; exact inv.keep_ms_eq
          transmits_eq := by rw [hs2_keep.nd_eq]; exact inv.transmits_eq
          dad_one := by rw [hs2_keep.nd_eq]; exact inv.dad_one
          loopback_s := by rw [hs2_keep.nd_eq]; exact inv.loopback_s
          clock_eq := by rw [hqb_keep.arp, hs2_keep.now]; exact inv.clock_eq
          addrs4_len := by rw [hs2_keep.addresses_len]; exact inv.addrs4_len
          addrs4_nodup := by rw [hs2_keep.addresses, hs2_keep.addresses_len]; exact inv.addrs4_nodup
          addrs4_eq := by rw [hqb_keep.addrs4, hs2_keep.addresses, hs2_keep.addresses_len]; exact inv.addrs4_eq
          nb_nodup := by rw [hs2_keep.neighbours]; exact inv.nb_nodup
          nb_resolved_in_table := by rw [hqb_keep.arp, hs2_keep.neighbours, hs2_keep.keep_ms, hs2_keep.now]; exact inv.nb_resolved_in_table
          table_in_nb := by rw [hqb_keep.arp, hs2_keep.neighbours, hs2_keep.keep_ms, hs2_keep.now, hs2_keep.unheld_since]; exact inv.table_in_nb
          table_pro := by rw [hqb_keep.arp, hs2_keep.now]; exact inv.table_pro
          table_nodup := by rw [hqb_keep.arp]; exact inv.table_nodup
          asked_bound := by rw [hqb_keep.arp, hs2_keep.neighbours, hs2_keep.now]; exact inv.asked_bound
          asked_spacing := by rw [hqb_keep.arp]; exact inv.asked_spacing
          nb_asked_le := by rw [hs2_keep.neighbours, hs2_keep.now]; exact inv.nb_asked_le
          unheld_le := by rw [hs2_keep.now, hs2_keep.unheld_since]; exact inv.unheld_le
          arp_due_bound := by rw [hs2_keep.addresses_len, hs2_keep.neighbours, hs2_keep.keep_ms, hs2_keep.unheld_since, hs2_keep.arp_due]; exact inv.arp_due_bound
          nb_want_unicast := by rw [hs2_keep.neighbours]; exact inv.nb_want_unicast
          owed_start_lt := hs2_ost
          owed_len_le := hs2_olen.1
          owed_arp_rel := by rw [hqb_keep.arp, hs2_keep.address]; exact hs2_arp
          owed_nd_rel := ⟨dr, lv, hp, fun x hx => Or.inl (by rw [hqb_keep.missed_deadline]; exact hd x hx), by
            rw [hs2_keep.address]
            have hqb_arp : q_base.arp = q.arp := hqb_keep.arp
            have hqb_own : q_base.nd.own = q.nd.own := hqb_keep.own
            exact hl.imp fun _ _ h => by simpa [NdNaRel, _root_.Link.Calls.NdState.assigned, hqb_arp, hqb_own, hqb_cache] using h⟩
          owed_up_start_lt := hs2_ust
          owed_up_len_le := hs2_ulen
          owed_up_eq := hs2_upeq
          ipv6_enabled := hqb_keep.ipv6_enabled
          own_len_le := by rw [hs2_keep.nd_eq]; exact inv.own_len_le
          own_nonzero := by rw [hs2_keep.nd_eq]; exact inv.own_nonzero
          own_nodup := by rw [hs2_keep.nd_eq]; exact inv.own_nodup
          own_eq := by rw [hqb_keep.own, hs2_keep.nd_eq]; exact inv.own_eq
          dups_mem := by rw [hqb_keep.dups, hs2_keep.nd_eq]; exact inv.dups_mem
          dups_false := by rw [hqb_keep.dups]; exact inv.dups_false
          own_dad_inv := by rw [hqb_keep.started, hqb_keep.dad_times, hs2_keep.nd_eq, hs2_keep.now]; exact inv.own_dad_inv
          own_refused_inv := by (try rw [hqb_keep.started]); (try rw [hqb_keep.dad_times]); (try rw [hs2_keep.nd_eq]); (try rw [hs2_keep.now]); exact inv.own_refused_inv
          active_count_lt := by rw [hs2_keep.nd_eq]; exact inv.active_count_lt
          cache_nodup := by rw [hs2_keep.nd_eq]; exact inv.cache_nodup
          cache_nonmcast := by rw [hs2_keep.nd_eq]; exact inv.cache_nonmcast
          cache_eq := by intro a; rw [hqb_cache, hs2_keep.nd_eq]; exact inv.cache_eq a
          cache_fields := by
            intro n hn hnz
            rw [hs2_keep.nd_eq] at hn ⊢; rw [hqb_since, hqb_sent, hs2_keep.now]
            have hdl : cacheDeadline { s.nd with routers := s2.nd.routers, dests := s2.nd.dests, generation := s2.nd.generation } n = cacheDeadline s.nd n := by
              unfold cacheDeadline; rfl
            rw [hdl]; exact inv.cache_fields n hn hnz
          cache_failed := by rw [hs2_keep.nd_eq]; exact inv.cache_failed
          nd_cooldown := by
            rw [hs2_keep.nd_eq, hs2_keep.now]
            cases hobs : observed
            · intro addr valid deadline live
              change q_base.nd.failedUntil (ip6Of addr) = some deadline ↔ _
              rw [show q_base.nd.failedUntil (ip6Of addr) = q.nd.failedUntil (ip6Of addr) by
                simpa [q_base, hobs] using
                  apply6QBase_failedUntil s q address none actions confirmed m observed addr]
              exact inv.nd_cooldown addr valid deadline live
            · refine NdCooldownInv.clearWithoutFailure (key := address) inv.nd_cooldown ?_ ?_
              · intro row member _ same
                obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem member
                exact (hat0_ne i (by rw [cache_len_8] at hi; omega) _ (List.getElem?_eq_getElem hi) same).elim
              · intro a
                simpa [q_base, hobs] using apply6QBase_failedUntil s q address none actions confirmed m observed a
          owedNs_perm := by rw [hqb_ns, hs2_keep.nd_eq]; exact inv.owedNs_perm
          nsTimes_bound := by rw [hqb_keep.ns_times, hs2_keep.nd_eq]; exact inv.nsTimes_bound
          ns_unheld_le := by rw [hs2_keep.nd_eq, hs2_keep.now]; exact inv.ns_unheld_le
          cache_spaced_le_since := by rw [hs2_keep.nd_eq]; exact inv.cache_spaced_le_since
          retransChangedAt_le := by rw [hqb_keep.retrans_changed_at, hs2_keep.now]; exact inv.retransChangedAt_le
          routers_nodup := by rw [hs2_nd_fields.routers]; exact hr_nodup1
          routers_eq := hqb_routers
          routers_fields := by rw [hs2_nd_fields.routers, hs2_keep.now]; exact hr_f1
          dests_nodup := by rw [hs2_nd_fields.dests]; exact hd_nodup1
          dests_nonmcast := by rw [hs2_nd_fields.dests]; exact hd_nm1
          dest_next_lt := by rw [hs2_keep.nd_eq]; exact inv.dest_next_lt
          dests_eq := hqb_dests
          vars_eq := by rw [hqb_keep.vars, hs2_keep.nd_eq]; exact inv.vars_eq
          mtu_bounds := by rw [hs2_keep.nd_eq]; exact inv.mtu_bounds
          retrans_bounds := by rw [hs2_keep.nd_eq]; exact inv.retrans_bounds
          reachable_bounds := by rw [hs2_keep.nd_eq]; exact inv.reachable_bounds
          enabled_eq := by rw [hqb_keep.enabled, hs2_keep.nd_eq]; exact inv.enabled_eq
          enabled_inv := by rw [hs2_keep.nd_eq, hs2_keep.now]; exact inv.enabled_inv
          rs_len := by rw [hqb_keep.rs, hqb_keep.ras, hs2_keep.nd_eq, hs2_keep.now]; exact inv.rs_len
          rs_last := by rw [hqb_keep.rs, hs2_keep.nd_eq, hs2_keep.now]; exact inv.rs_last
          rs_solicit_at := by rw [hqb_keep.rs, hqb_keep.ras, hs2_keep.nd_eq]; exact inv.rs_solicit_at
          due_bound := by
            obtain ⟨d1, d2, d3, d4⟩ := inv.due_bound
            exact ⟨by rw [hs2_keep.nd_eq, hs2_keep.due]; exact d1,
              by rw [hs2_keep.nd_eq, hs2_keep.due]; exact d2,
              by rw [hs2_keep.nd_eq, hs2_keep.due]; exact d3,
              by rw [hs2_nd_fields.routers, hs2_keep.due]; exact hr_due1⟩ }
structure Apply6Pre (c : _root_.Link.Calls.Config) (s : ArrayLink)
    (q : _root_.Link.Calls.State) (address : U128) (en : nd.Entry)
    (actions : nd.Actions) (confirmed : discovery.Confirmed) (m observed : Bool)
    (h12 : Apply6Step12 c s q address (some en) actions confirmed m) where
  at1 : Usize
  s3 : ArrayLink
  place : nd.Neighbour6
  es_col : List _root_.Link.Calls.Ev
  q_col : _root_.Link.Calls.State
  hpre_eq : (do
      let i ← nd.Nd.cache_len Mem h12.s2.nd
      if h12.at0 = i then
        let at1_ ← nd.Nd.victim Mem h12.s2.nd
        if at1_ = i then ok h12.s2
        else
          let s_ ← Mem.coreconvertAsRefSelf_Neighbours6SliceNeighbour6Inst.as_ref h12.s2.nd.cache
          let before ← Slice.index_usize s_ at1_
          let self3 ← if decide (h12.at0 = i) && (before.address != 0#u128) then discovery.Link.note_ns_evicted Mem h12.s2 before.ns_spaced_from else ok h12.s2
          let b2 ← discovery.same_reach before.entry.reach en.reach
          let ns_spaced_from ← if h12.at0 = i then ok self3.nd.ns_unheld else ok before.ns_spaced_from
          let (want_ns, b3) ← match actions.solicit with | .Nothing => ok (nd.Solicit.Nothing, true) | .Multicast => ok (nd.Solicit.Multicast, false) | .Unicast => ok (nd.Solicit.Unicast, false)
          let want_ns1 ← if b3 then if (decide (h12.at0 = i) || before.failed) || decide (¬ b2) then ok nd.Solicit.Nothing else ok before.want_ns else ok want_ns
          let b4 ← match confirmed with | .No => ok false | .Yes => ok true
          let (r, b5) ← match en.reach with | .Incomplete => ok (nd.Reach.Incomplete, false) | .Reachable => ok (nd.Reach.Reachable, true) | .Stale => ok (nd.Reach.Stale, false) | .Delay => ok (nd.Reach.Delay, false) | .Probe => ok (nd.Reach.Probe, false)
          let b6 ← match want_ns with | .Nothing => ok true | .Multicast => ok false | .Unicast => ok false
          let (i1, i2, i3) ← if (((decide (h12.at0 = i) || before.failed) || decide (¬ b2)) || (b4 && b5)) || (decide (¬ ((decide (h12.at0 = i) || before.failed) || decide (¬ b2))) && decide (¬ b6)) then do
              let i4 ← if (decide (h12.at0 = i) || before.failed) || decide (¬ b2) then ok 0#u8 else ok before.sent
              let i5 ← match r with
                | .Incomplete => ok core.num.U64.MAX
                | .Reachable => do let i6 ← lift (core.num.U64.saturating_add s.now self3.nd.reachable_ms); discovery.active_at i6
                | .Stale => ok core.num.U64.MAX
                | .Delay => do let i6 ← lift (core.num.U64.saturating_add s.now nd.DELAY_FIRST_PROBE_TIME_MS); discovery.active_at i6
                | .Probe => ok core.num.U64.MAX
              ok (s.now, i5, i4)
            else ok (before.since, before.deadline, before.sent)
          discovery.Link.finish_apply6 Mem self3 s.now at1_ { address, entry := en, since := i1, deadline := i2, sent := i3, failed := false, want_ns := want_ns1, ns_spaced_from }
      else
        let s_ ← Mem.coreconvertAsRefSelf_Neighbours6SliceNeighbour6Inst.as_ref h12.s2.nd.cache
        let before ← Slice.index_usize s_ h12.at0
        let self3 ← if decide (h12.at0 = i) && (before.address != 0#u128) then discovery.Link.note_ns_evicted Mem h12.s2 before.ns_spaced_from else ok h12.s2
        let b2 ← discovery.same_reach before.entry.reach en.reach
        let ns_spaced_from ← if h12.at0 = i then ok self3.nd.ns_unheld else ok before.ns_spaced_from
        let (want_ns, b3) ← match actions.solicit with | .Nothing => ok (nd.Solicit.Nothing, true) | .Multicast => ok (nd.Solicit.Multicast, false) | .Unicast => ok (nd.Solicit.Unicast, false)
        let want_ns1 ← if b3 then if (decide (h12.at0 = i) || before.failed) || decide (¬ b2) then ok nd.Solicit.Nothing else ok before.want_ns else ok want_ns
        let b4 ← match confirmed with | .No => ok false | .Yes => ok true
        let (r, b5) ← match en.reach with | .Incomplete => ok (nd.Reach.Incomplete, false) | .Reachable => ok (nd.Reach.Reachable, true) | .Stale => ok (nd.Reach.Stale, false) | .Delay => ok (nd.Reach.Delay, false) | .Probe => ok (nd.Reach.Probe, false)
        let b6 ← match want_ns with | .Nothing => ok true | .Multicast => ok false | .Unicast => ok false
        let (i1, i2, i3) ← if (((decide (h12.at0 = i) || before.failed) || decide (¬ b2)) || (b4 && b5)) || (decide (¬ ((decide (h12.at0 = i) || before.failed) || decide (¬ b2))) && decide (¬ b6)) then do
            let i4 ← if (decide (h12.at0 = i) || before.failed) || decide (¬ b2) then ok 0#u8 else ok before.sent
            let i5 ← match r with
              | .Incomplete => ok core.num.U64.MAX
              | .Reachable => do let i6 ← lift (core.num.U64.saturating_add s.now self3.nd.reachable_ms); discovery.active_at i6
              | .Stale => ok core.num.U64.MAX
              | .Delay => do let i6 ← lift (core.num.U64.saturating_add s.now nd.DELAY_FIRST_PROBE_TIME_MS); discovery.active_at i6
              | .Probe => ok core.num.U64.MAX
            ok (s.now, i5, i4)
          else ok (before.since, before.deadline, before.sent)
        discovery.Link.finish_apply6 Mem self3 s.now h12.at0 { address, entry := en, since := i1, deadline := i2, sent := i3, failed := false, want_ns := want_ns1, ns_spaced_from }) =
    discovery.Link.finish_apply6 Mem s3 s.now at1 place
  hat1_lt8 : at1.val < 8
  hs3_eq : s3 = { h12.s2 with nd := { h12.s2.nd with ns_unheld := s3.nd.ns_unheld } }
  hpl_addr : place.address = address
  hpl_entry : place.entry = en
  hruns_col : Machines.Rfc.Runs (fun x => x = apply6QBase s q address (some en) actions confirmed m observed) (_root_.Link.Calls.Step c) es_col q_col
  hsil_col : ∀ e ∈ es_col, ∃ a, e = .collect s.now.val a
  hqcol_f :
    let q_base := apply6QBase s q address (some en) actions confirmed m observed
    Apply6ProtocolFields q q_base q_col (m = true)
  hact_lt' : activeCount (s.nd.cache.val.set at1.val place) < 8
  hother_ne : ∀ j < 8, j ≠ at1.val → ∀ nb, s.nd.cache.val[j]? = some nb → nb.address ≠ address
  hcache_eq' : ∀ a, q_col.nd.cache a =
    ((s.nd.cache.val.set at1.val place).find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = a))).bind (fun n => if n.failed then none else some (readEntry n.entry))
  hfields' : ∀ n ∈ s.nd.cache.val.set at1.val place, n.address ≠ 0#u128 →
    (n.failed = false → n.since.val = q_col.nd.since (ip6Of n.address)) ∧
    n.since.val ≤ s.now.val ∧
    (n.failed = false → n.sent.val = q_col.nd.sent (ip6Of n.address)) ∧
    n.sent.val ≤ 3 ∧
    (n.want_ns = .Unicast → n.entry.reach ≠ .Incomplete) ∧
    (n.want_ns = .Multicast → n.entry.reach = .Incomplete) ∧
    (n.want_ns ≠ .Nothing → n.sent.val < 3 ∧ (n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe)) ∧
    ((n.entry.reach = .Incomplete ∨ n.entry.reach = .Delay ∨ n.entry.reach = .Probe) → n.address ≠ 1#u128) ∧
    (n.failed = false → n.deadline.val = cacheDeadline s.nd n) ∧
    (∀ t : U64, n.ns_spaced_from = .At t → t.val ≤ s.now.val)
  hns_perm' : q_col.nd.owedNs.Perm ((s.nd.cache.val.set at1.val place).filterMap fun n =>
    if n.address == 0#u128 then none else (readSolicit n.want_ns).map (ip6Of n.address, ·))
  hns_t : ∀ a t, t ∈ q.nd.nsTimes a →
    (∃ n ∈ s.nd.cache.val.set at1.val place, n.address ≠ 0#u128 ∧ ip6Of n.address = a ∧ ∃ l : U64, n.ns_spaced_from = .At l ∧ t ≤ l.val) ∨
    ((∀ n ∈ s.nd.cache.val.set at1.val place, n.address ≠ 0#u128 → ip6Of n.address ≠ a) ∧
      ∃ u : U64, s3.nd.ns_unheld = .At u ∧ t ≤ u.val)
  hnu_b : ∀ u : U64, s3.nd.ns_unheld = .At u → u.val ≤ s.now.val
  hpl_spaced : ∀ l : U64, place.ns_spaced_from = .At l → l.val ≤ place.since.val
  hpl_since : (∃ nb ∈ s.nd.cache.val, nb.address = address ∧ nb.entry.reach = en.reach ∧
      place.since = nb.since ∧ place.sent = nb.sent ∧ place.want_ns = nb.want_ns) ∨
    place.since = s.now
  hpl_want : actions.solicit ≠ .Nothing → place.want_ns = actions.solicit
  hpl_live : place.failed = false
  hprevious : ∃ row, s.nd.cache.val[at1.val]? = some row ∧
    (row.address ≠ 0#u128 → row.address ≠ address → row.failed = false)

private theorem apply6_dl_comp (s : ArrayLink) (en : nd.Entry) :
    ∃ dl_new : U64,
      (match en.reach with
       | .Incomplete => ok core.num.U64.MAX
       | .Reachable => do let i6 ← lift (core.num.U64.saturating_add s.now s.nd.reachable_ms); discovery.active_at i6
       | .Stale => ok core.num.U64.MAX
       | .Delay => do let i6 ← lift (core.num.U64.saturating_add s.now nd.DELAY_FIRST_PROBE_TIME_MS); discovery.active_at i6
       | .Probe => ok core.num.U64.MAX) = ok dl_new ∧
      dl_new.val = match en.reach with
        | .Reachable => activeAt (s.now.val + s.nd.reachable_ms.val)
        | .Delay => activeAt (s.now.val + 5000)
        | _ => U64.max := by
  cases hrc : en.reach with
  | Incomplete | Stale | Probe => exact ⟨core.num.U64.MAX, rfl, u64_max_val⟩
  | Reachable =>
    obtain ⟨dl, hdl, hdlv, _⟩ := active_at_val (core.num.U64.saturating_add s.now s.nd.reachable_ms)
    refine ⟨dl, by simp [lift, hdl], ?_⟩
    rw [hdlv, u64_saturating_add_val]; unfold activeAt; simp only [u64_max_nat]; omega
  | Delay =>
    obtain ⟨dl, hdl, hdlv, _⟩ := active_at_val (core.num.U64.saturating_add s.now nd.DELAY_FIRST_PROBE_TIME_MS)
    refine ⟨dl, by simp [lift, hdl], ?_⟩
    rw [hdlv, u64_saturating_add_val]; unfold activeAt
    have h5000 : nd.DELAY_FIRST_PROBE_TIME_MS.val = 5000 := by simp [nd.DELAY_FIRST_PROBE_TIME_MS]
    simp only [u64_max_nat]; omega

private theorem apply6_some_fresh_pre {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (address : U128) (en : nd.Entry)
    (actions : nd.Actions) (confirmed : discovery.Confirmed) (m observed : Bool)
    (haddr_nz : address ≠ 0#u128)
    (haddr_active : ∀ en', some en = some en' →
      (en'.reach = .Incomplete ∨ en'.reach = .Delay ∨ en'.reach = .Probe) → address ≠ 1#u128)
    (hsol_reach : (actions.solicit = .Multicast → ∃ en', some en = some en' ∧ en'.reach = .Incomplete) ∧
      (actions.solicit = .Unicast → ∃ en', some en = some en' ∧ en'.reach = .Probe))
    (hinc_sol : ∀ en', some en = some en' → (en'.reach = .Incomplete ∨ en'.reach = .Probe) →
      (∀ nb ∈ s.nd.cache.val, nb.address = address → nb.failed = true ∨ nb.entry.reach ≠ en'.reach) →
      actions.solicit ≠ .Nothing)
    (hactive_bound : ∀ en', some en = some en' →
      (en'.reach = .Incomplete ∨ en'.reach = .Delay ∨ en'.reach = .Probe) →
      (∀ nb ∈ s.nd.cache.val, nb.address = address →
        nb.failed = true ∨ nb.entry.reach = .Reachable ∨ nb.entry.reach = .Stale) →
      activeCount s.nd.cache.val + 1 < 8)
    (h12 : Apply6Step12 c s q address (some en) actions confirmed m)
    (hfresh : h12.at0 = 8#usize)
    (hvictim8 : ∀ v, nd.Nd.victim Mem s.nd = ok v → v.val < 8) :
    Nonempty (Apply6Pre c s q address en actions confirmed m observed h12) := by
        let q_base := apply6QBase s q address (some en) actions confirmed m observed
        let s2 := h12.s2
        let at0 := h12.at0
        have hs2_nd_fields := h12.hs2_nd_fields
        have hat0_ne : ∀ j < at0.val, ∀ nb, s.nd.cache.val[j]? = some nb → nb.address ≠ address := h12.hat0_ne
        have hqb_keep := h12.hqb_keep
        obtain ⟨dl_new, hdl_new_eq, hdl_new_val⟩ := apply6_dl_comp s en
        have hat0_8 : at0.val = 8 := by rw [show at0 = h12.at0 from rfl, hfresh]; rfl
        have hnot_in : ∀ j < 8, ∀ nb, s.nd.cache.val[j]? = some nb → nb.address ≠ address :=
          fun j hj nb hnb => hat0_ne j (by omega) nb hnb
        have hnot_mem : ∀ nb ∈ s.nd.cache.val, nb.address ≠ address := by
          intro nb hnb; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
          exact hnot_in j (by rw [cache_len_8] at hj; exact hj) _ (List.getElem?_eq_getElem hj)
        have hq_none : q.nd.cache (ip6Of address) = none := cache_none_of_absent inv address hnot_mem
        obtain ⟨at1, victim_post⟩ := victim_spec s2.nd
        have hat1 := victim_post.run
        have hat1_le := victim_post.idx_le
        have hat1_lt_spec := victim_post.found
        have hat1_full := victim_post.full
        have hat1_lt8 : at1.val < 8 := by
          have hveq : nd.Nd.victim Mem s2.nd = nd.Nd.victim Mem s.nd := by
            unfold nd.Nd.victim nd.Nd.first_empty nd.Nd.first_stale nd.Nd.earliest_inactive nd.Nd.cache_len
            rw [hs2_nd_fields.cache]
          rw [hveq] at hat1; exact hvictim8 at1 hat1
        have hat1_ne8 : at1 ≠ 8#usize := fun e => by
          have : at1.val = 8 := by rw [e]; rfl
          omega
        obtain ⟨before, hbef_get, hbef_kind⟩ := hat1_lt_spec hat1_lt8
        rw [hs2_nd_fields.cache] at hbef_get
        have hbef_el : s.nd.cache.val[at1.val]'(by rw [cache_len_8]; exact hat1_lt8) = before := by
          have h := List.getElem?_eq_getElem (by rw [cache_len_8]; exact hat1_lt8 : at1.val < s.nd.cache.val.length)
          rw [hbef_get] at h; exact Option.some.inj h.symm
        obtain ⟨before0, hbef0, hbef0v⟩ := LinkStationSend.ok_of_spec
          (Slice.index_usize_spec s2.nd.cache.to_slice at1 (by simp [Slice.length, Array.val_to_slice, cache_len_8]; exact hat1_lt8))
        have hbef0_eq : before0 = before := by
          have hc2 : s2.nd.cache = s.nd.cache := hs2_nd_fields.cache
          simp only [Array.val_to_slice, hc2] at hbef0v; rw [hbef0v, hbef_el]
        rw [hbef0_eq] at hbef0
        -- Sub-branch on `before.address ≠ 0` (eviction -> `Step.collect` + `note_ns_evicted`)
        have hcol : ∃ (s3 : ArrayLink) (es_col : List _root_.Link.Calls.Ev) (q_col : _root_.Link.Calls.State),
            (if decide (at0 = 8#usize) && (before.address != 0#u128) then discovery.Link.note_ns_evicted Mem s2 before.ns_spaced_from else ok s2) = ok s3 ∧
            s3 = { s2 with nd := { s2.nd with ns_unheld := s3.nd.ns_unheld } } ∧
            Machines.Rfc.Runs (fun x => x = q_base) (_root_.Link.Calls.Step c) es_col q_col ∧
            (∀ e ∈ es_col, ∃ a, e = .collect s.now.val a) ∧
            Apply6ProtocolFields q q_base q_col (m = true) ∧
            (∀ a, q_col.nd.cache a =
              if before.address ≠ 0#u128 ∧ a = ip6Of before.address then none else q_base.nd.cache a) ∧
            (∀ a, a ≠ ip6Of before.address ∨ before.address = 0#u128 →
              q_col.nd.since a = q_base.nd.since a ∧ q_col.nd.sent a = q_base.nd.sent a) ∧
            q_col.nd.owedNs = q_base.nd.owedNs ∧
            (∀ a t, t ∈ q.nd.nsTimes a →
              (∃ n ∈ s.nd.cache.val.set at1.val nd.NO_NEIGHBOUR6, n.address ≠ 0#u128 ∧ ip6Of n.address = a ∧
                ∃ l : U64, n.ns_spaced_from = .At l ∧ t ≤ l.val) ∨
              ((∀ n ∈ s.nd.cache.val.set at1.val nd.NO_NEIGHBOUR6, n.address ≠ 0#u128 → ip6Of n.address ≠ a) ∧
                ∃ u : U64, s3.nd.ns_unheld = .At u ∧ t ≤ u.val)) ∧
            (∀ u : U64, s3.nd.ns_unheld = .At u → u.val ≤ s.now.val) := by
          by_cases hbnz : before.address ≠ 0#u128
          · have hbef_ne_addr : before.address ≠ address := hnot_in at1.val hat1_lt8 before hbef_get
            have hbef_ne_ip : ip6Of before.address ≠ ip6Of address := fun e => hbef_ne_addr (ip6Of_inj e)
            have hbef_reach : before.entry.reach = .Stale ∨ before.entry.reach = .Reachable := by
              rcases hbef_kind with h0 | ⟨hr, _⟩
              · exact absurd h0 hbnz
              · exact hr
            have hbef_live : before.failed = false := by
              cases hf : before.failed
              · rfl
              · have := (inv.cache_failed before (List.mem_of_getElem? hbef_get) hbnz hf).1
                rcases hbef_reach with h | h <;> rw [h] at this <;> cases this
            have hbef_q : q_base.nd.cache (ip6Of before.address) = some (readEntry before.entry) := by
              dsimp only [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
              rw [ite_eq_right_of_eq_false _ _ (eq_false hbef_ne_ip), inv.cache_eq]
              have hfind : s.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = ip6Of before.address)) = some before := by
                obtain ⟨p, place_post⟩ := place_spec s.nd before.address
                have hp := place_post.run
                have hple := place_post.idx_le
                have hpz := place_post.zero_full
                have hplt := place_post.found
                have hpne := place_post.no_dup
                have hiff := cache_find_iff_place s.nd before.address p hple hpz hplt hpne
                have hp_eq : p.val = at1.val := by
                  by_contra hne
                  by_cases hlt : p.val < 8
                  · obtain ⟨_, nb, hnb_get, hnb_addr⟩ := hplt hlt
                    exact inv.cache_nodup p.val at1.val hlt hat1_lt8 hne nb before hnb_get hbef_get (hnb_addr ▸ hbnz) hbnz hnb_addr
                  · exact hpne hbnz at1.val (by omega) before hbef_get rfl
                rw [hiff, ite_eq_left_of_eq_true _ _ (eq_true (by omega)), hp_eq, hbef_get]
              rw [hfind]; simp [hbef_live]
            obtain ⟨m_col, hm_col⟩ := _root_.Link.Calls.exists_missedAt c q_base.nd s.now.val
            have hm_mono : m = true → m_col = true := by
              intro h; unfold _root_.Link.Calls.missedAt at hm_col; exact hm_col.mpr (Or.inl h)
            let q_col : _root_.Link.Calls.State :=
              { q_base.at s.now.val with nd := { q_base.nd.setEntry s.now.val (ip6Of before.address) none false with missedDeadline := m_col } }
            have hstep_col : _root_.Link.Calls.Step c q_base (.collect s.now.val (ip6Of before.address)) q_col := by
              refine LinkStep.collect_iff.mpr ⟨readEntry before.entry, m_col, { clock_le := by rw [hqb_keep.arp, inv.clock_eq], cache_eq := hbef_q, collectable := ?_, missed := hm_col, next := rfl }⟩
              rcases hbef_reach with hs_r | hr_r
              · left; simp [readEntry, readReach, hs_r]
              · right; simp [readEntry, readReach, hr_r]
            have hcol_at : q_base.at s.now.val = q_base := state_at_self q_base s.now.val inv.clock_eq
            have hqb_ns_col : q_col.nd.owedNs = q_base.nd.owedNs := by
              dsimp only [q_col, _root_.Link.Calls.NdState.setEntry]
              rw [List.filter_eq_self]
              intro p hp
              have hnot_b : p.1 ≠ ip6Of before.address := by
                dsimp only [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry] at hp
                rcases List.mem_append.mp hp with hp1 | hp2
                · have hmem := inv.owedNs_perm.subset (List.mem_of_mem_filter hp1)
                  obtain ⟨nb, hnb, hfp⟩ := List.mem_filterMap.mp hmem
                  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                  have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
                  by_cases hz : ((s.nd.cache.val[j]'hj).address == 0#u128) = true
                  · simp [hz] at hfp
                  · simp only [hz, ↓reduceIte] at hfp
                    have hnbz : (s.nd.cache.val[j]'hj).address ≠ 0#u128 := by simpa using hz
                    by_cases hja : j = at1.val
                    · subst hja; rw [hbef_el] at hfp
                      have hwn : before.want_ns = .Nothing := by
                        by_contra hne_w
                        have hcf := (inv.cache_fields before (List.mem_of_getElem? hbef_get) hbnz).2.2.2.2.2.2.1 hne_w
                        rcases hbef_reach with hs_r | hr_r
                        · simp [hs_r] at hcf
                        · simp [hr_r] at hcf
                      simp [hwn, readSolicit] at hfp
                    · have hne_b := inv.cache_nodup j at1.val hj8 hat1_lt8 hja _ _ (List.getElem?_eq_getElem hj) hbef_get hnbz hbnz
                      cases hwn : (s.nd.cache.val[j]'hj).want_ns <;> simp [readSolicit, hwn] at hfp
                      all_goals (subst hfp; exact fun e => hne_b (ip6Of_inj e))
                · obtain ⟨act, _, rfl⟩ := List.mem_map.mp hp2
                  exact Ne.symm hbef_ne_ip
              simp [hnot_b]
            let s3 : ArrayLink := { s2 with nd := { s2.nd with ns_unheld := whenMax s2.nd.ns_unheld before.ns_spaced_from } }
            have hnote : discovery.Link.note_ns_evicted Mem s2 before.ns_spaced_from = ok s3 := note_ns_evicted_spec s2 before.ns_spaced_from
            have hfresh' : at0 = 8#usize := hfresh
            have hcond : (decide (at0 = 8#usize) && (before.address != 0#u128)) = true := by simp [hfresh', hbnz]
            refine ⟨s3, [.collect s.now.val (ip6Of before.address)], q_col,
              by rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]; exact hnote, rfl,
              runs_single_step hstep_col, fun e he => by simp at he; subst he; exact ⟨_, rfl⟩,
              ⟨by dsimp only [q_col]; rw [hcol_at], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                inv.ipv6_enabled, rfl, rfl, hm_mono⟩,
              fun a => by dsimp only [q_col, _root_.Link.Calls.NdState.setEntry]; simp [hbnz],
              fun a ha => by
                have hne : a ≠ ip6Of before.address := ha.resolve_right hbnz
                simp [q_col, _root_.Link.Calls.NdState.setEntry, hne],
              hqb_ns_col, ?_, ?_⟩
            · intro a t ht
              have hnu : s3.nd.ns_unheld = whenMax s.nd.ns_unheld before.ns_spaced_from := by
                change whenMax s2.nd.ns_unheld before.ns_spaced_from = _; rw [hs2_nd_fields.ns_unheld]
              rcases inv.nsTimes_bound a t ht with ⟨nb, hnb, hnbz, hnba, l, hnl, htl⟩ | ⟨hnc, u, hu, htu⟩
              · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                by_cases hja : j = at1.val
                · subst hja; rw [hbef_el] at hnl hnba
                  obtain ⟨u', hu', hle'⟩ := whenMax_ge_right s.nd.ns_unheld before.ns_spaced_from l hnl
                  refine Or.inr ⟨?_, u', hnu.trans hu', by omega⟩
                  rw [← hnba]
                  exact uncached_of_replaced (cache_len_8 _) hbef_get hbnz inv.cache_nodup
                    (fun h => by simp [nd.NO_NEIGHBOUR6] at h)
                · left
                  refine ⟨s.nd.cache.val[j]'hj, ?_, hnbz, hnba, l, hnl, htl⟩
                  have hms : (s.nd.cache.val.set at1.val nd.NO_NEIGHBOUR6)[j]'(by rw [List.length_set]; exact hj) = s.nd.cache.val[j]'hj :=
                    List.getElem_set_ne (Ne.symm hja) _
                  exact hms ▸ List.getElem_mem (by rw [List.length_set]; exact hj)
              · obtain ⟨u', hu', hle'⟩ := whenMax_ge_left s.nd.ns_unheld before.ns_spaced_from u hu
                exact Or.inr ⟨uncached_set hnc (fun h => by simp [nd.NO_NEIGHBOUR6] at h), u', hnu.trans hu', by omega⟩
            · intro u hu
              have hnu : s3.nd.ns_unheld = whenMax s.nd.ns_unheld before.ns_spaced_from := by
                change whenMax s2.nd.ns_unheld before.ns_spaced_from = _; rw [hs2_nd_fields.ns_unheld]
              rw [hnu] at hu
              exact whenMax_le_bound _ _ s.now.val inv.ns_unheld_le
                (inv.cache_fields before (List.mem_of_getElem? hbef_get) hbnz).2.2.2.2.2.2.2.2.2 u hu
          · have hbz : before.address = 0#u128 := by by_contra h; exact hbnz h
            have hcond : ¬ ((decide (at0 = 8#usize) && (before.address != 0#u128)) = true) := by simp [hbz]
            refine ⟨s2, [], q_base, by rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)], rfl,
              .nil rfl, by simp,
              ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                inv.ipv6_enabled, rfl, rfl, id⟩,
              fun a => by simp [hbz], fun _ _ => ⟨rfl, rfl⟩, rfl, ?_, ?_⟩
            · intro a t ht
              rcases inv.nsTimes_bound a t ht with ⟨nb, hnb, hnbz, hnba, l, hnl, htl⟩ | ⟨hnc, u, hu, htu⟩
              · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                by_cases hja : j = at1.val
                · subst hja; rw [hbef_el, hbz] at hnbz; exact absurd rfl hnbz
                · left
                  refine ⟨s.nd.cache.val[j]'hj, ?_, hnbz, hnba, l, hnl, htl⟩
                  have hms : (s.nd.cache.val.set at1.val nd.NO_NEIGHBOUR6)[j]'(by rw [List.length_set]; exact hj) = s.nd.cache.val[j]'hj :=
                    List.getElem_set_ne (Ne.symm hja) _
                  exact hms ▸ List.getElem_mem (by rw [List.length_set]; exact hj)
              · exact Or.inr ⟨uncached_set hnc (fun h => by simp [nd.NO_NEIGHBOUR6] at h), u,
                  by rw [hs2_nd_fields.ns_unheld]; exact hu, htu⟩
            · intro u hu; rw [hs2_nd_fields.ns_unheld] at hu
              exact inv.ns_unheld_le u hu
        obtain ⟨s3, es_col, q_col, hs3_exec, hs3_eq, hruns_col, hsil_col, hqcol_f, hqcol_cache, hqcol_ss, hqcol_ns, hns_t0, hnu_b⟩ := hcol
        -- A new entry's solicitations are spaced from `ns_unheld` after any eviction.
        let place : nd.Neighbour6 :=
          { address, entry := en, since := s.now, deadline := dl_new, sent := 0#u8, failed := false,
            want_ns := actions.solicit, ns_spaced_from := s3.nd.ns_unheld }
        have hns_t : ∀ a t, t ∈ q.nd.nsTimes a →
            (∃ n ∈ s.nd.cache.val.set at1.val place, n.address ≠ 0#u128 ∧ ip6Of n.address = a ∧
              ∃ l : U64, n.ns_spaced_from = .At l ∧ t ≤ l.val) ∨
            ((∀ n ∈ s.nd.cache.val.set at1.val place, n.address ≠ 0#u128 → ip6Of n.address ≠ a) ∧
              ∃ u : U64, s3.nd.ns_unheld = .At u ∧ t ≤ u.val) := by
          intro a t ht
          rcases hns_t0 a t ht with ⟨n, hn, hnz, hna, hl⟩ | ⟨hnc, u, hu, htu⟩
          · left
            rcases mem_set_swap (y := place) hn with rfl | hn'
            · simp [nd.NO_NEIGHBOUR6] at hnz
            · exact ⟨n, hn', hnz, hna, hl⟩
          · by_cases ha : a = ip6Of address
            · subst ha; left
              have hmem := List.getElem_mem (l := s.nd.cache.val.set at1.val place) (n := at1.val)
                (by rw [List.length_set, cache_len_8]; exact hat1_lt8)
              rw [List.getElem_set_self] at hmem
              exact ⟨place, hmem, haddr_nz, rfl, u, hu, htu⟩
            · refine Or.inr ⟨fun n hn hnz => ?_, u, hu, htu⟩
              rcases mem_set_swap (y := nd.NO_NEIGHBOUR6) hn with rfl | hn'
              · exact fun e => ha e.symm
              · exact hnc n hn' hnz
        have hs3_reach : s3.nd.reachable_ms = s.nd.reachable_ms := by
          rw [hs3_eq]; exact hs2_nd_fields.reachable_ms
        have hact_lt' : activeCount (s.nd.cache.val.set at1.val place) < 8 := by
          have h := activeCount_set s.nd.cache.val at1.val place (by rw [cache_len_8]; exact hat1_lt8)
          dsimp only at h
          have hbef_nact : (before.address != 0#u128 && !before.failed && match before.entry.reach with | .Incomplete | .Delay | .Probe => true | _ => false) = false := by
            rcases hbef_kind with h0 | ⟨hs_r | hr_r, _⟩
            · simp [h0]
            · simp [hs_r]
            · simp [hr_r]
          rw [hbef_el] at h; simp only [hbef_nact, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
          cases hrc : en.reach with
          | Reachable | Stale =>
            simp only [place, hrc, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
            rw [h]; exact inv.active_count_lt
          | Incomplete | Delay | Probe =>
            have hab := hactive_bound en rfl (by simp [hrc]) (fun nb hnb hna => absurd hna (hnot_mem nb hnb))
            dsimp only [place] at h ⊢
            simp only [hrc, Bool.and_true, Bool.not_false, bne_iff_ne, haddr_nz, not_false_eq_true, decide_true, ↓reduceIte] at h
            rw [ite_eq_left haddr_nz] at h
            omega
        have hcache_eq' : ∀ a, q_col.nd.cache a =
            ((s.nd.cache.val.set at1.val place).find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = a))).bind (fun n => if n.failed then none else some (readEntry n.entry)) := by
          intro a
          rw [hqcol_cache a, cache_find?_set_other s.nd.cache.val at1.val place (by rw [cache_len_8]; exact hat1_lt8)
            (fun i j hi hj hij x y hx hy h1 h2 => inv.cache_nodup i j (by rw [cache_len_8] at hi; exact hi) (by rw [cache_len_8] at hj; exact hj) hij x y hx hy h1 h2)
            (fun _ j hj _ nb hnb => hnot_in j (by rw [cache_len_8] at hj; exact hj) nb hnb) a, hbef_el]
          dsimp only [place]
          dsimp only [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
          by_cases ha : a = ip6Of address
          · subst ha
            have hne_b : ¬ (before.address ≠ 0#u128 ∧ ip6Of address = ip6Of before.address) := by
              rintro ⟨_, heq⟩; exact hnot_in at1.val hat1_lt8 before hbef_get (ip6Of_inj heq.symm)
            simp only [Option.map_some, haddr_nz, hne_b, ne_eq, not_false_eq_true, and_self, Bool.false_eq_true, ↓reduceIte]
          · simp only [haddr_nz, ha, and_false, ↓reduceIte]
            split_ifs with hb
            · rfl
            · rw [inv.cache_eq a]
        have hfields' : ∀ n ∈ s.nd.cache.val.set at1.val place, n.address ≠ 0#u128 →
            (n.failed = false → n.since.val = q_col.nd.since (ip6Of n.address)) ∧ n.since.val ≤ s.now.val ∧
            (n.failed = false → n.sent.val = q_col.nd.sent (ip6Of n.address)) ∧ n.sent.val ≤ 3 ∧
            (n.want_ns = .Unicast → n.entry.reach ≠ .Incomplete) ∧
            (n.want_ns = .Multicast → n.entry.reach = .Incomplete) ∧
            (n.want_ns ≠ .Nothing → n.sent.val < 3 ∧ (n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe)) ∧
            ((n.entry.reach = .Incomplete ∨ n.entry.reach = .Delay ∨ n.entry.reach = .Probe) → n.address ≠ 1#u128) ∧
            (n.failed = false → n.deadline.val = cacheDeadline s.nd n) ∧
            (∀ t : U64, n.ns_spaced_from = .At t → t.val ≤ s.now.val) := by
          intro n hn hnz
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
          have hj8 : j < 8 := by rw [List.length_set, cache_len_8] at hj; exact hj
          by_cases hja : j = at1.val
          · subst hja; rw [List.getElem_set_self]
            have hne_b : ip6Of address ≠ ip6Of before.address ∨ before.address = 0#u128 :=
              Or.inl fun e => hnot_in at1.val hat1_lt8 before hbef_get (ip6Of_inj e.symm)
            have hss := hqcol_ss (ip6Of address) hne_b
            have hmoved : decide ((q.nd.cache (ip6Of address)).map (·.reach) ≠ (Option.map readEntry (some en)).map (·.reach)) = true := by
              rw [hq_none]; simp
            have hsince_p : q_col.nd.since (ip6Of address) = s.now.val := by
              rw [hss.1]; simp only [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hmoved, Bool.true_or, and_self, ↓reduceIte, ite_self]
            have hsent_p : q_col.nd.sent (ip6Of address) = 0 := by
              rw [hss.2]; simp only [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hmoved, and_self, ↓reduceIte]
            refine ⟨fun _ => by simp [place, hsince_p], by simp [place], fun _ => by simp [place, hsent_p], by simp [place],
              fun hw => by obtain ⟨en', heq, hrc⟩ := hsol_reach.2 hw; cases heq; simp [place, hrc],
              fun hw => by obtain ⟨en', heq, hrc⟩ := hsol_reach.1 hw; cases heq; simp [place, hrc],
              fun hw => ⟨by simp [place], by
                cases hws : actions.solicit with
                | Nothing => exact absurd hws hw
                | Multicast => obtain ⟨en', heq, hrc⟩ := hsol_reach.1 hws; cases heq; exact Or.inl hrc
                | Unicast => obtain ⟨en', heq, hrc⟩ := hsol_reach.2 hws; cases heq; exact Or.inr hrc⟩,
              fun hact => haddr_active en rfl hact, fun _ => ?_, fun t ht => hnu_b t ht⟩
            dsimp only [place, cacheDeadline]
            rw [hdl_new_val]
            cases hrc : en.reach with
            | Reachable | Delay | Stale => rfl
            | Incomplete | Probe =>
              have hne_sol := hinc_sol en rfl (by simp [hrc]) (fun nb hnb hna => absurd hna (hnot_mem nb hnb))
              cases hws : actions.solicit with
              | Nothing => exact absurd hws hne_sol
              | Multicast | Unicast => rfl
          · rw [List.getElem_set_ne (Ne.symm hja)] at hnz ⊢
            have hget_j : s.nd.cache.val[j]? = some (s.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)) :=
              List.getElem?_eq_getElem (by rw [cache_len_8]; exact hj8)
            have hne_a : (s.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)).address ≠ address :=
              hnot_in j hj8 _ hget_j
            have hne_ip : ip6Of (s.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)).address ≠ ip6Of address :=
              fun e => hne_a (ip6Of_inj e)
            have hne_b : ip6Of (s.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)).address ≠ ip6Of before.address ∨ before.address = 0#u128 := by
              by_cases hbnz : before.address = 0#u128
              · exact Or.inr hbnz
              · left; intro e
                exact inv.cache_nodup j at1.val hj8 hat1_lt8 hja _ _ hget_j hbef_get hnz hbnz (ip6Of_inj e)
            have hss := hqcol_ss _ hne_b
            have hsince_j : q_col.nd.since (ip6Of (s.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)).address) =
                q.nd.since (ip6Of (s.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)).address) := by
              rw [hss.1]; simp [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hne_ip]
            have hsent_j : q_col.nd.sent (ip6Of (s.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)).address) =
                q.nd.sent (ip6Of (s.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)).address) := by
              rw [hss.2]; simp [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hne_ip]
            rw [hsince_j, hsent_j]
            exact inv.cache_fields _ (List.getElem_mem (by rw [cache_len_8]; exact hj8)) hnz
        have hns_perm' : q_col.nd.owedNs.Perm ((s.nd.cache.val.set at1.val place).filterMap fun n =>
            if n.address == 0#u128 then none else (readSolicit n.want_ns).map (ip6Of n.address, ·)) := by
          let f : nd.Neighbour6 → Option (_root_.Link.Nd.Ip6 × _root_.Link.Nd.Host.Action) :=
            fun n => if n.address == 0#u128 then none else (readSolicit n.want_ns).map (ip6Of n.address, ·)
          have hfm := filterMap_set_perm f s.nd.cache.val at1.val place (by rw [cache_len_8]; exact hat1_lt8)
          have hfbef : f (s.nd.cache.val[at1.val]'(by rw [cache_len_8]; exact hat1_lt8)) = none := by
            rw [hbef_el]; dsimp only [f]
            by_cases hbnz : before.address = 0#u128
            · simp [hbnz]
            · have hwn : before.want_ns = .Nothing := by
                rcases hbef_kind with h0 | ⟨_, hwn⟩
                · exact absurd h0 hbnz
                · exact hwn
              simp [hbnz, hwn, readSolicit]
          have hfpl : (f place).toList = ((readActions actions).filter fun x => x == .multicastNs || x == .unicastNs).map (ip6Of address, ·) := by
            rw [readActions_filter_solicit]; dsimp only [f, place]; simp [haddr_nz]
            cases actions.solicit <;> rfl
          have hfilt_id : q.nd.owedNs.filter (fun p => if p.1 = ip6Of address then
              (p.2 == .multicastNs && (Option.map readEntry (some en)).any (·.reach == .incomplete)) ||
              (p.2 == .unicastNs && (Option.map readEntry (some en)).any (·.reach == .probe)) else true) = q.nd.owedNs := by
            rw [List.filter_eq_self]; intro p hp
            have hmem := inv.owedNs_perm.subset hp
            obtain ⟨nb, hnb, hfp⟩ := List.mem_filterMap.mp hmem
            have hne := hnot_mem nb hnb
            by_cases hz : (nb.address == 0#u128) = true
            · simp [hz] at hfp
            · simp only [hz, ↓reduceIte] at hfp
              cases hwn : nb.want_ns <;> simp [readSolicit, hwn] at hfp
              all_goals (subst hfp; have hne_ip : ip6Of nb.address ≠ ip6Of address := fun e => hne (ip6Of_inj e); simp [hne_ip])
          rw [hqcol_ns]; dsimp only [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
          rw [hfilt_id, hfm.1, ← hfpl]
          have h1 := inv.owedNs_perm.append_right (f place).toList
          rw [hfm.2, hfbef, Option.toList_none, List.append_nil] at h1
          refine h1.trans ?_
          have h2 : (((s.nd.cache.val.take at1.val).filterMap f ++ (s.nd.cache.val.drop (at1.val + 1)).filterMap f) ++ (f place).toList).Perm
              ((s.nd.cache.val.take at1.val).filterMap f ++ (f place).toList ++ (s.nd.cache.val.drop (at1.val + 1)).filterMap f) := by
            simp only [List.append_assoc]
            exact List.Perm.append_left _ List.perm_append_comm
          exact h2
        have hprevious : before.address ≠ 0#u128 → before.address ≠ address → before.failed = false := by
          intro valid _
          cases hf : before.failed
          · rfl
          · have reach := (inv.cache_failed before (List.mem_of_getElem? hbef_get) valid hf).1
            rcases hbef_kind with zero | ⟨active, _⟩
            · exact (valid zero).elim
            · rcases active with stale | reachable
              · rw [stale] at reach; cases reach
              · rw [reachable] at reach; cases reach
        refine ⟨⟨at1, s3, place, es_col, q_col, ?_, hat1_lt8, hs3_eq, rfl, rfl, hruns_col, hsil_col, hqcol_f,
          hact_lt', fun j hj _ nb hnb => hnot_in j hj nb hnb, hcache_eq', hfields', hns_perm',
          hns_t, hnu_b, (fun l hl => hnu_b l hl), Or.inr rfl, fun _ => rfl, rfl,
          ⟨before, hbef_get, hprevious⟩⟩⟩
        change _ = _
        have hfresh' : at0 = 8#usize := hfresh
        rw [cache_len_eq, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true hfresh'), hat1, Std.bind_ok,
            ite_eq_right_of_eq_false _ _ (eq_false hat1_ne8), mem_cache_ref, Std.bind_ok, hbef0, Std.bind_ok,
            hs3_exec, Std.bind_ok, same_reach_spec, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true hfresh'), Std.bind_ok]
        have hdl_step : (match en.reach with
            | .Incomplete => ok core.num.U64.MAX
            | .Reachable => do let i6 ← lift (core.num.U64.saturating_add s.now s3.nd.reachable_ms); discovery.active_at i6
            | .Stale => ok core.num.U64.MAX
            | .Delay => do let i6 ← lift (core.num.U64.saturating_add s.now nd.DELAY_FIRST_PROBE_TIME_MS); discovery.active_at i6
            | .Probe => ok core.num.U64.MAX) = ok dl_new := by
          rw [hs3_reach]; cases hrc : en.reach <;> simp [hrc] at hdl_new_eq ⊢
          · exact hdl_new_eq
          · obtain ⟨dl, hdl, _⟩ := active_at_val (core.num.U64.saturating_add s.now s.nd.reachable_ms)
            simp [lift, hdl] at hdl_new_eq ⊢; exact hdl_new_eq
          · exact hdl_new_eq
          · obtain ⟨dl, hdl, _⟩ := active_at_val (core.num.U64.saturating_add s.now nd.DELAY_FIRST_PROBE_TIME_MS)
            simp [lift, hdl] at hdl_new_eq ⊢; exact hdl_new_eq
          · exact hdl_new_eq
        have hd_fr : decide (h12.at0 = 8#usize) = true := decide_eq_true hfresh
        dsimp only [place]
        rcases en with ⟨erc, elk, ertr⟩
        dsimp only at hdl_step ⊢
        cases actions.solicit <;> cases confirmed <;> cases erc <;>
          (simp only [hd_fr, bind_tc_ok, Std.bind_ok, uncurry_apply_pair, ↓reduceIte, Bool.true_or, Bool.or_true, Bool.false_eq_true, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and] at hdl_step ⊢;
           try (rw [hdl_step, Std.bind_ok]; simp only [bind_tc_ok, Std.bind_ok, uncurry_apply_pair]);
           try (first | (rw [ok.injEq] at hdl_step; rw [hdl_step]) | rw [← hdl_step]))

private theorem apply6_some_update_ns_perm {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (address : U128) (en : nd.Entry) (actions : nd.Actions) (confirmed : discovery.Confirmed) (m : Bool)
    (at0 : Usize) (before place : nd.Neighbour6)
    (haddr_nz : address ≠ 0#u128) (hat0_lt8 : at0.val < 8)
    (hbef_get : s.nd.cache.val[at0.val]? = some before)
    (hbef_addr : before.address = address)
    (hbef_el : s.nd.cache.val[at0.val]'(by rw [cache_len_8]; exact hat0_lt8) = before)
    (hat0_ne : ∀ j < at0.val, ∀ nb, s.nd.cache.val[j]? = some nb → nb.address ≠ address)
    (hother_ne : ∀ j < 8, j ≠ at0.val → ∀ nb, s.nd.cache.val[j]? = some nb → nb.address ≠ address)
    (hresolicit_wn : (!decide (before.entry.reach = en.reach)) = false → actions.solicit ≠ .Nothing → before.want_ns = .Nothing)
    (hpl_a : place.address = address)
    (hpl_w : place.want_ns = match actions.solicit with
      | .Nothing => if !decide (before.entry.reach = en.reach) then .Nothing else before.want_ns
      | s_ => s_) :
    (apply6QBase s q address (some en) actions confirmed m).nd.owedNs.Perm
      ((s.nd.cache.val.set at0.val place).filterMap fun n =>
        if n.address == 0#u128 then none else (readSolicit n.want_ns).map (ip6Of n.address, ·)) := by
  let q_base := apply6QBase s q address (some en) actions confirmed m
  let moved : Bool := !decide (before.entry.reach = en.reach)
  let want_ns1 : nd.Solicit := match actions.solicit with
    | .Nothing => if moved then .Nothing else before.want_ns
    | s_ => s_
  have hbef_cf := inv.cache_fields before (List.mem_of_getElem? hbef_get) (hbef_addr ▸ haddr_nz)
  let f : nd.Neighbour6 → Option (_root_.Link.Nd.Ip6 × _root_.Link.Nd.Host.Action) :=
    fun n => if n.address == 0#u128 then none else (readSolicit n.want_ns).map (ip6Of n.address, ·)
  have hfm := filterMap_set_perm f s.nd.cache.val at0.val place (by rw [cache_len_8]; exact hat0_lt8)
  let p_ns : _root_.Link.Nd.Ip6 × _root_.Link.Nd.Host.Action → Bool := fun p =>
    if p.1 = ip6Of address then
      (p.2 == .multicastNs && (Option.map readEntry (some en)).any (·.reach == .incomplete)) ||
      (p.2 == .unicastNs && (Option.map readEntry (some en)).any (·.reach == .probe))
    else true
  have hqb_ns : q_base.nd.owedNs = q.nd.owedNs.filter p_ns ++ (readSolicit actions.solicit).toList.map (ip6Of address, ·) := by
    dsimp only [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
    rw [readActions_filter_solicit]
  change q_base.nd.owedNs.Perm _
  rw [hqb_ns, hfm.1]
  have h1 := (List.Perm.filter p_ns inv.owedNs_perm).append_right ((readSolicit actions.solicit).toList.map (ip6Of address, ·))
  rw [hfm.2, List.filter_append, List.filter_append] at h1
  have hkeep_list : ∀ l : List nd.Neighbour6, (∀ nb ∈ l, nb.address ≠ address) →
      (l.filterMap f).filter p_ns = l.filterMap f := by
    intro l hl
    rw [List.filter_eq_self]; intro p hp
    obtain ⟨nb, hnb, hfp⟩ := List.mem_filterMap.mp hp
    have hne_a := hl nb hnb
    dsimp only [f] at hfp
    by_cases hz : (nb.address == 0#u128) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hz)] at hfp; cases hfp
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hz)] at hfp
      cases hwn : nb.want_ns <;> simp only [readSolicit, hwn, Option.map_none, Option.map_some] at hfp
      · cases hfp
      · cases hfp; have hne_ip : ip6Of nb.address ≠ ip6Of address := fun e => hne_a (ip6Of_inj e); simp only [p_ns, hne_ip, ↓reduceIte]
      · cases hfp; have hne_ip : ip6Of nb.address ≠ ip6Of address := fun e => hne_a (ip6Of_inj e); simp only [p_ns, hne_ip, ↓reduceIte]
  have hkeep_take : ((s.nd.cache.val.take at0.val).filterMap f).filter p_ns = (s.nd.cache.val.take at0.val).filterMap f := by
    refine hkeep_list _ fun nb hnb => ?_
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
    have hj_lt : j < at0.val := by rw [List.length_take] at hj; omega
    exact hat0_ne j hj_lt _ (by rw [← List.getElem?_take_of_lt hj_lt, List.getElem?_eq_getElem hj])
  have hkeep_drop : ((s.nd.cache.val.drop (at0.val + 1)).filterMap f).filter p_ns = (s.nd.cache.val.drop (at0.val + 1)).filterMap f := by
    refine hkeep_list _ fun nb hnb => ?_
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
    have hj8 : at0.val + 1 + j < 8 := by rw [List.length_drop, cache_len_8] at hj; omega
    exact hother_ne (at0.val + 1 + j) hj8 (by omega) _ (by rw [← List.getElem?_drop, List.getElem?_eq_getElem hj])
  rw [hkeep_take, hkeep_drop] at h1
  have hmid_eq : (f (s.nd.cache.val[at0.val]'(by rw [cache_len_8]; exact hat0_lt8))).toList.filter p_ns ++ (readSolicit actions.solicit).toList.map (ip6Of address, ·) = (f place).toList := by
    rw [hbef_el]
    dsimp only [f]; rw [hbef_addr, hpl_a, hpl_w]; simp only [haddr_nz, beq_iff_eq, ↓reduceIte]
    cases hm_b : moved with
    | true =>
      have hne_r : before.entry.reach ≠ en.reach := by simp [moved] at hm_b; exact hm_b
      have hfb_nil : ((readSolicit before.want_ns).map (ip6Of address, ·)).toList.filter p_ns = [] := by
        cases hwn : before.want_ns with
        | Nothing => rfl
        | Multicast =>
          have hinc := hbef_cf.2.2.2.2.2.1 hwn
          have hne_inc : en.reach ≠ .Incomplete := fun e => hne_r (hinc.trans e.symm)
          cases hrc : en.reach <;> simp [hrc] at hne_inc ⊢ <;> simp [readSolicit, p_ns, readEntry, readReach, hrc]
        | Unicast =>
          have hpr : before.entry.reach = .Probe := by
            have h := (hbef_cf.2.2.2.2.2.2.1 (by simp [hwn])).2
            have hni := hbef_cf.2.2.2.2.1 hwn
            exact h.resolve_left hni
          have hne_pr : en.reach ≠ .Probe := fun e => hne_r (hpr.trans e.symm)
          cases hrc : en.reach <;> simp [hrc] at hne_pr ⊢ <;> simp [readSolicit, p_ns, readEntry, readReach, hrc]
      rw [hfb_nil, List.nil_append]
      dsimp only [moved] at hm_b; simp only [hm_b, ↓reduceIte]
      cases actions.solicit <;> rfl
    | false =>
      have hsame : before.entry.reach = en.reach := by simp [moved] at hm_b; exact hm_b
      cases hsn : actions.solicit with
      | Nothing =>
        dsimp only [moved] at hm_b
        simp only [hsn, hm_b, Bool.false_eq_true, ↓reduceIte, readSolicit, Option.toList_none, List.map_nil, List.append_nil]
        cases hwn : before.want_ns with
        | Nothing => rfl
        | Multicast =>
          have hinc : en.reach = .Incomplete := hsame.symm.trans (hbef_cf.2.2.2.2.2.1 hwn)
          dsimp only [p_ns]; simp [readSolicit, readEntry, readReach, hinc]
        | Unicast =>
          have hpr : en.reach = .Probe := by
            have h := (hbef_cf.2.2.2.2.2.2.1 (by simp [hwn])).2
            exact hsame.symm.trans (h.resolve_left (hbef_cf.2.2.2.2.1 hwn))
          dsimp only [p_ns]; simp [readSolicit, readEntry, readReach, hpr]
      | Multicast | Unicast =>
        have hwn0 : before.want_ns = .Nothing := hresolicit_wn hm_b (by simp [hsn])
        simp [hwn0, hsn, readSolicit]
  refine h1.trans ?_
  rw [← hmid_eq]
  simp only [List.append_assoc]
  exact List.Perm.append_left _ (List.Perm.append_left _ List.perm_append_comm)

private theorem apply6_some_update_pre {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (address : U128) (en : nd.Entry)
    (actions : nd.Actions) (confirmed : discovery.Confirmed) (m observed : Bool)
    (haddr_nz : address ≠ 0#u128)
    (haddr_active : ∀ en', some en = some en' →
      (en'.reach = .Incomplete ∨ en'.reach = .Delay ∨ en'.reach = .Probe) → address ≠ 1#u128)
    (hsol_reach : (actions.solicit = .Multicast → ∃ en', some en = some en' ∧ en'.reach = .Incomplete) ∧
      (actions.solicit = .Unicast → ∃ en', some en = some en' ∧ en'.reach = .Probe))
    (hinc_sol : ∀ en', some en = some en' → (en'.reach = .Incomplete ∨ en'.reach = .Probe) →
      (∀ nb ∈ s.nd.cache.val, nb.address = address → nb.failed = true ∨ nb.entry.reach ≠ en'.reach) →
      actions.solicit ≠ .Nothing)
    (hactive_bound : ∀ en', some en = some en' →
      (en'.reach = .Incomplete ∨ en'.reach = .Delay ∨ en'.reach = .Probe) →
      (∀ nb ∈ s.nd.cache.val, nb.address = address →
        nb.failed = true ∨ nb.entry.reach = .Reachable ∨ nb.entry.reach = .Stale) →
      activeCount s.nd.cache.val + 1 < 8)
    (hresolicit_ok : actions.solicit ≠ .Nothing →
      ∀ nb ∈ s.nd.cache.val, nb.address = address → (some en).any (fun e => decide (e.reach = nb.entry.reach)) = true →
        nb.want_ns = .Nothing ∧ nb.sent.val < 3)
    (h12 : Apply6Step12 c s q address (some en) actions confirmed m)
    (hfresh : h12.at0 ≠ 8#usize) :
    Nonempty (Apply6Pre c s q address en actions confirmed m observed h12) := by
        let q_base := apply6QBase s q address (some en) actions confirmed m observed
        let s2 := h12.s2
        let at0 := h12.at0
        have hs2_nd_fields := h12.hs2_nd_fields
        have hat0_le : at0.val ≤ 8 := h12.hat0_le
        have hat0_lt : at0.val < 8 → ∃ nb, s.nd.cache.val[at0.val]? = some nb ∧ nb.address = address := h12.hat0_lt
        have hat0_ne : ∀ j < at0.val, ∀ nb, s.nd.cache.val[j]? = some nb → nb.address ≠ address := h12.hat0_ne
        obtain ⟨dl_new, hdl_new_eq, hdl_new_val⟩ := apply6_dl_comp s en
        have hat0_lt8 : at0.val < 8 := by
          have hne : at0.val ≠ 8 := fun e => hfresh (UScalar.eq_of_val_eq e)
          omega
        obtain ⟨before, hbef_get, hbef_addr⟩ := hat0_lt hat0_lt8
        have hbef_el : s.nd.cache.val[at0.val]'(by rw [cache_len_8]; exact hat0_lt8) = before := by
          have h := List.getElem?_eq_getElem (by rw [cache_len_8]; exact hat0_lt8 : at0.val < s.nd.cache.val.length)
          rw [hbef_get] at h; exact Option.some.inj h.symm
        have hbef_mem : before ∈ s.nd.cache.val := List.mem_of_getElem? hbef_get
        have hbef_cf := inv.cache_fields before hbef_mem (hbef_addr ▸ haddr_nz)
        obtain ⟨before0, hbef0, hbef0v⟩ := LinkStationSend.ok_of_spec
          (Slice.index_usize_spec s2.nd.cache.to_slice at0 (by simp [Slice.length, Array.val_to_slice, cache_len_8]; exact hat0_lt8))
        have hbef0_eq : before0 = before := by
          have hc2 : s2.nd.cache = s.nd.cache := hs2_nd_fields.cache
          simp only [Array.val_to_slice, hc2] at hbef0v; rw [hbef0v, hbef_el]
        rw [hbef0_eq] at hbef0
        have hother_ne : ∀ j < 8, j ≠ at0.val → ∀ nb, s.nd.cache.val[j]? = some nb → nb.address ≠ address := by
          intro j hj hne nb hnb heq
          exact inv.cache_nodup j at0.val hj hat0_lt8 hne nb before hnb hbef_get (heq ▸ haddr_nz) (hbef_addr ▸ haddr_nz) (heq.trans hbef_addr.symm)
        have hq_view : q.nd.cache (ip6Of address) =
            if before.failed then none else some (readEntry before.entry) := by
          rw [← hbef_addr]; exact cache_of_mem inv hbef_mem (hbef_addr ▸ haddr_nz)
        let moved : Bool := before.failed || !decide (before.entry.reach = en.reach)
        have hnm : moved = false → before.failed = false ∧ before.entry.reach = en.reach := by
          intro h; simp only [moved, Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq] at h; exact h
        have hmv_t : moved = true → before.failed = true ∨ before.entry.reach ≠ en.reach := by
          intro h; simpa [moved] using h
        let confirms : Bool := readConfirmed confirmed && decide (en.reach = .Reachable)
        let re_solicit : Bool := !moved && (match actions.solicit with | .Nothing => false | _ => true)
        have hmoved_q : decide ((q.nd.cache (ip6Of address)).map (·.reach) ≠ (Option.map readEntry (some en)).map (·.reach)) = moved := by
          rw [hq_view]
          cases hbf : before.failed
          · simp only [hbf, Bool.false_eq_true, ↓reduceIte, Option.map_some, ne_eq, Option.some.injEq, moved,
              Bool.false_or]
            by_cases h : before.entry.reach = en.reach
            · simp [h, readEntry]
            · have hne : readReach before.entry.reach ≠ readReach en.reach := fun e => h (readReach_inj e)
              simp [h, hne, readEntry]
          · simp [moved, hbf]
        have hconf_q : (readConfirmed confirmed && (Option.map readEntry (some en)).any (·.reach == .reachable)) = confirms := by
          dsimp only [confirms]; cases confirmed <;> cases hrc : en.reach <;> simp [readConfirmed, readEntry, readReach, hrc]
        have hresolicit_bef : moved = false → actions.solicit ≠ .Nothing → before.want_ns = .Nothing ∧ before.sent.val < 3 := by
          intro hnm' hne_s
          have hsame : before.entry.reach = en.reach := (hnm hnm').2
          exact hresolicit_ok hne_s before hbef_mem hbef_addr (by simp [hsame])
        let want_ns1 : nd.Solicit := match actions.solicit with
          | .Nothing => if moved then .Nothing else before.want_ns
          | s_ => s_
        let place : nd.Neighbour6 :=
          if moved || confirms || re_solicit then
            { address, entry := en, since := s.now, deadline := dl_new,
              sent := if moved then 0#u8 else before.sent, failed := false, want_ns := want_ns1,
              ns_spaced_from := before.ns_spaced_from }
          else
            { address, entry := en, since := before.since, deadline := before.deadline,
              sent := before.sent, failed := false, want_ns := want_ns1, ns_spaced_from := before.ns_spaced_from }
        have hact_lt' : activeCount (s.nd.cache.val.set at0.val place) < 8 := by
          have h := activeCount_set s.nd.cache.val at0.val place (by rw [cache_len_8]; exact hat0_lt8)
          dsimp only at h; rw [hbef_el] at h
          have hpl_a : place.address = address := by dsimp only [place]; split_ifs <;> rfl
          have hpl_e : place.entry = en := by dsimp only [place]; split_ifs <;> rfl
          have hpl_f : place.failed = false := by dsimp only [place]; split_ifs <;> rfl
          simp only [hpl_a, hpl_e, hpl_f, Bool.not_false, Bool.and_true] at h
          have hinv_a := inv.active_count_lt
          cases hrc : en.reach with
          | Reachable | Stale =>
            simp only [hrc, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
            split_ifs at h <;> omega
          | Incomplete | Delay | Probe =>
            simp only [hrc, Bool.and_true, bne_iff_ne, ne_eq, haddr_nz, not_false_eq_true, decide_true, ↓reduceIte] at h
            split_ifs at h with hcount
            · omega
            · have hab := hactive_bound en rfl (by simp [hrc]) (fun nb hnb hna => by
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
                by_cases hja : j = at0.val
                · subst hja; rw [hbef_el]
                  cases hbf : before.failed
                  · cases hbrc : before.entry.reach
                    all_goals first
                      | exact Or.inr (Or.inl rfl)
                      | exact Or.inr (Or.inr rfl)
                      | exact absurd (by simp [hbf, hbrc, hbef_addr, haddr_nz]) hcount
                  · exact Or.inl rfl
                · exact absurd hna (hother_ne j hj8 hja _ (List.getElem?_eq_getElem hj)))
              omega
        have hcache_eq' : ∀ a, q_base.nd.cache a =
            ((s.nd.cache.val.set at0.val place).find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = a))).bind (fun n => if n.failed then none else some (readEntry n.entry)) := by
          intro a
          have hpl_a : place.address = address := by dsimp only [place]; split_ifs <;> rfl
          have hpl_e : place.entry = en := by dsimp only [place]; split_ifs <;> rfl
          rw [cache_find?_set_other s.nd.cache.val at0.val place (by rw [cache_len_8]; exact hat0_lt8)
            (fun i j hi hj hij x y hx hy h1 h2 => inv.cache_nodup i j (by rw [cache_len_8] at hi; exact hi) (by rw [cache_len_8] at hj; exact hj) hij x y hx hy h1 h2)
            (fun _ j hj hne nb hnb => hpl_a.symm ▸ hother_ne j (by rw [cache_len_8] at hj; exact hj) hne nb hnb) a, hbef_el, hbef_addr, hpl_a, hpl_e]
          dsimp only [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
          by_cases ha : a = ip6Of address
          · subst ha
            have hpl_f : place.failed = false := by dsimp only [place]; split_ifs <;> rfl
            simp [haddr_nz, hpl_f]
          · simp [ha, inv.cache_eq a]
        have hfields' : ∀ n ∈ s.nd.cache.val.set at0.val place, n.address ≠ 0#u128 →
            (n.failed = false → n.since.val = q_base.nd.since (ip6Of n.address)) ∧ n.since.val ≤ s.now.val ∧
            (n.failed = false → n.sent.val = q_base.nd.sent (ip6Of n.address)) ∧ n.sent.val ≤ 3 ∧
            (n.want_ns = .Unicast → n.entry.reach ≠ .Incomplete) ∧
            (n.want_ns = .Multicast → n.entry.reach = .Incomplete) ∧
            (n.want_ns ≠ .Nothing → n.sent.val < 3 ∧ (n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe)) ∧
            ((n.entry.reach = .Incomplete ∨ n.entry.reach = .Delay ∨ n.entry.reach = .Probe) → n.address ≠ 1#u128) ∧
            (n.failed = false → n.deadline.val = cacheDeadline s.nd n) ∧
            (∀ t : U64, n.ns_spaced_from = .At t → t.val ≤ s.now.val) := by
          intro n hn hnz
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
          have hj8 : j < 8 := by rw [List.length_set, cache_len_8] at hj; exact hj
          by_cases hja : j = at0.val
          · subst hja; rw [List.getElem_set_self]
            have hpl_a : place.address = address := by dsimp only [place]; split_ifs <;> rfl
            have hpl_e : place.entry = en := by dsimp only [place]; split_ifs <;> rfl
            have hpl_l : place.ns_spaced_from = before.ns_spaced_from := by dsimp only [place]; split_ifs <;> rfl
            have hpl_w : place.want_ns = want_ns1 := by dsimp only [place]; split_ifs <;> rfl
            have hsince_q : q_base.nd.since (ip6Of address) = if (moved || confirms || re_solicit) = true then s.now.val else q.nd.since (ip6Of address) := by
              dsimp only [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, re_solicit]
              rw [hmoved_q, hconf_q]
              have hsol_cases : actions.solicit = .Nothing ∨ actions.solicit = .Multicast ∨ actions.solicit = .Unicast := by
                cases actions.solicit <;> simp
              rcases hsol_cases with hws | hws | hws <;> simp only [hws] <;> cases moved <;> cases confirms <;> simp
            have hsent_q : q_base.nd.sent (ip6Of address) = if moved = true then 0 else q.nd.sent (ip6Of address) := by
              dsimp only [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
              rw [hmoved_q]; simp
            rw [hpl_a, hpl_e, hpl_l, hpl_w, hsince_q, hsent_q]
            have hsince_eq : place.since.val = if (moved || confirms || re_solicit) = true then s.now.val else q.nd.since (ip6Of address) := by
              by_cases hc : (moved || confirms || re_solicit) = true
              · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
                dsimp only [place]; rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
              · have hmf : moved = false := by
                  cases hm : moved
                  · rfl
                  · exact absurd (by simp [hm]) hc
                rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
                dsimp only [place]; rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
                exact (hbef_cf.1 (hnm hmf).1).trans (by rw [hbef_addr])
            have hsince_le : place.since.val ≤ s.now.val := by
              dsimp only [place]; split_ifs <;> first | exact le_refl _ | exact hbef_cf.2.1
            have hsent_eq : place.sent.val = if moved = true then 0 else q.nd.sent (ip6Of address) := by
              dsimp only [place]; cases hm_b : moved
              · have hl := (hnm hm_b).1
                cases hc_b : confirms <;> cases hr_b : re_solicit <;> simp [hm_b, hc_b, hr_b, hbef_cf.2.2.1 hl, hbef_addr]
              · cases hc_b : confirms <;> cases hr_b : re_solicit <;> simp [hm_b, hc_b, hr_b]
            have hsent_le : place.sent.val ≤ 3 := by
              dsimp only [place]; cases hm_b : moved <;> cases hc_b : confirms <;> cases hr_b : re_solicit <;> simp [hm_b, hc_b, hr_b, hbef_cf.2.2.2.1]
            have hw_u : want_ns1 = .Unicast → en.reach ≠ .Incomplete := by
              intro hw; dsimp only [want_ns1] at hw
              cases hws : actions.solicit with
              | Unicast => obtain ⟨en', heq, hrc⟩ := hsol_reach.2 hws; cases heq; simp [hrc]
              | Multicast => simp [hws] at hw
              | Nothing =>
                simp only [hws] at hw
                cases hm_b : moved with
                | true => simp [hm_b] at hw
                | false =>
                  simp only [hm_b, Bool.false_eq_true, ↓reduceIte] at hw
                  have hsame : before.entry.reach = en.reach := (hnm hm_b).2
                  rw [← hsame]; exact hbef_cf.2.2.2.2.1 hw
            have hw_m : want_ns1 = .Multicast → en.reach = .Incomplete := by
              intro hw; dsimp only [want_ns1] at hw
              cases hws : actions.solicit with
              | Multicast => obtain ⟨en', heq, hrc⟩ := hsol_reach.1 hws; cases heq; exact hrc
              | Unicast => simp [hws] at hw
              | Nothing =>
                simp only [hws] at hw
                cases hm_b : moved with
                | true => simp [hm_b] at hw
                | false =>
                  simp only [hm_b, Bool.false_eq_true, ↓reduceIte] at hw
                  have hsame : before.entry.reach = en.reach := (hnm hm_b).2
                  rw [← hsame]; exact hbef_cf.2.2.2.2.2.1 hw
            have hw_nz : want_ns1 ≠ .Nothing → place.sent.val < 3 ∧ (en.reach = .Incomplete ∨ en.reach = .Probe) := by
              intro hw
              cases hm_b : moved with
              | true =>
                have hs0 : place.sent.val = 0 := by dsimp only [place]; simp [hm_b]
                refine ⟨by omega, ?_⟩
                dsimp only [want_ns1] at hw; simp only [hm_b, ↓reduceIte] at hw
                cases hws : actions.solicit with
                | Nothing => simp [hws] at hw
                | Multicast => obtain ⟨en', heq, hrc⟩ := hsol_reach.1 hws; cases heq; exact Or.inl hrc
                | Unicast => obtain ⟨en', heq, hrc⟩ := hsol_reach.2 hws; cases heq; exact Or.inr hrc
              | false =>
                have hsame : before.entry.reach = en.reach := (hnm hm_b).2
                have hps : place.sent.val = before.sent.val := by
                  dsimp only [place]; cases confirms <;> cases re_solicit <;> simp [hm_b]
                cases hws : actions.solicit with
                | Nothing =>
                  have hw_eq : want_ns1 = before.want_ns := by simp [want_ns1, hws, hm_b]
                  rw [hw_eq] at hw
                  have hcfw := hbef_cf.2.2.2.2.2.2.1 hw
                  rw [hps, ← hsame]; exact hcfw
                | Multicast =>
                  have hlt3 := (hresolicit_bef hm_b (by simp [hws])).2
                  obtain ⟨en', heq, hrc⟩ := hsol_reach.1 hws; cases heq
                  rw [hps]; exact ⟨hlt3, Or.inl hrc⟩
                | Unicast =>
                  have hlt3 := (hresolicit_bef hm_b (by simp [hws])).2
                  obtain ⟨en', heq, hrc⟩ := hsol_reach.2 hws; cases heq
                  rw [hps]; exact ⟨hlt3, Or.inr hrc⟩
            have hdl_eq : place.deadline.val = cacheDeadline s.nd place := by
              unfold cacheDeadline; rw [hpl_e, hpl_w]
              cases hm_b : moved with
              | true =>
                have hpd : place.deadline = dl_new := by dsimp only [place]; simp [hm_b]
                have hps : place.since = s.now := by dsimp only [place]; simp [hm_b]
                rw [hpd, hps, hdl_new_val]
                cases hrc : en.reach with
                | Reachable | Delay | Stale => rfl
                | Incomplete | Probe =>
                  have hne_r := hmv_t hm_b
                  have hne_sol := hinc_sol en rfl (by simp [hrc]) (fun nb hnb hna => by
                    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hnb
                    have hi8 : i < 8 := by rw [cache_len_8] at hi; exact hi
                    by_cases hia : i = at0.val
                    · subst hia; rw [hbef_el]; exact hne_r
                    · exact absurd hna (hother_ne i hi8 hia _ (List.getElem?_eq_getElem hi)))
                  have hw_eq : want_ns1 = actions.solicit := by cases hws : actions.solicit <;> simp [want_ns1, hm_b, hws]
                  rw [hw_eq]; cases hws : actions.solicit with
                  | Nothing => exact absurd hws hne_sol
                  | Multicast | Unicast => rfl
              | false =>
                have hsame : before.entry.reach = en.reach := (hnm hm_b).2
                cases hws : actions.solicit with
                | Nothing =>
                  have hre_f : re_solicit = false := by simp [re_solicit, hws]
                  have hw_eq : want_ns1 = before.want_ns := by simp [want_ns1, hws, hm_b]
                  cases hc_b : confirms with
                  | true =>
                    have hrc : en.reach = .Reachable := by simp [confirms] at hc_b; exact hc_b.2
                    have hpd : place.deadline = dl_new := by dsimp only [place]; simp [hm_b, hc_b]
                    have hps : place.since = s.now := by dsimp only [place]; simp [hm_b, hc_b]
                    rw [hpd, hps, hdl_new_val, hrc]
                  | false =>
                    have hpd : place.deadline = before.deadline := by dsimp only [place]; simp [hm_b, hc_b, hre_f]
                    have hps : place.since = before.since := by dsimp only [place]; simp [hm_b, hc_b, hre_f]
                    rw [hpd, hps, hw_eq, ← hsame]; exact hbef_cf.2.2.2.2.2.2.2.2.1 (hnm hm_b).1
                | Multicast =>
                  have hre_t : re_solicit = true := by simp [re_solicit, hm_b, hws]
                  have hpd : place.deadline = dl_new := by dsimp only [place]; simp [hre_t]
                  have hw_eq : want_ns1 = .Multicast := by simp [want_ns1, hws]
                  obtain ⟨en', heq, hrc⟩ := hsol_reach.1 hws; cases heq
                  rw [hpd, hdl_new_val, hw_eq, hrc]
                | Unicast =>
                  have hre_t : re_solicit = true := by simp [re_solicit, hm_b, hws]
                  have hpd : place.deadline = dl_new := by dsimp only [place]; simp [hre_t]
                  have hw_eq : want_ns1 = .Unicast := by simp [want_ns1, hws]
                  obtain ⟨en', heq, hrc⟩ := hsol_reach.2 hws; cases heq
                  rw [hpd, hdl_new_val, hw_eq, hrc]
            exact ⟨fun _ => hsince_eq, hsince_le, fun _ => hsent_eq, hsent_le, hw_u, hw_m, hw_nz,
              fun h => haddr_active en rfl h, fun _ => hdl_eq, hbef_cf.2.2.2.2.2.2.2.2.2⟩
          · rw [List.getElem_set_ne (Ne.symm hja)] at hnz ⊢
            have hne_a : (s.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)).address ≠ address :=
              hother_ne j hj8 hja _ (List.getElem?_eq_getElem (by rw [cache_len_8]; exact hj8))
            have hne_ip : ip6Of (s.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)).address ≠ ip6Of address :=
              fun e => hne_a (ip6Of_inj e)
            have hsince_j : q_base.nd.since (ip6Of (s.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)).address) =
                q.nd.since (ip6Of (s.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)).address) := by
              simp [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hne_ip]
            have hsent_j : q_base.nd.sent (ip6Of (s.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)).address) =
                q.nd.sent (ip6Of (s.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)).address) := by
              simp [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hne_ip]
            rw [hsince_j, hsent_j]
            exact inv.cache_fields _ (List.getElem_mem (by rw [cache_len_8]; exact hj8)) hnz
        have hns_perm' : q_base.nd.owedNs.Perm ((s.nd.cache.val.set at0.val place).filterMap fun n =>
            if n.address == 0#u128 then none else (readSolicit n.want_ns).map (ip6Of n.address, ·)) :=
          apply6_some_update_ns_perm inv address en actions confirmed m at0 before place
            haddr_nz hat0_lt8 hbef_get hbef_addr hbef_el hat0_ne hother_ne
            (fun hnm' hne => by
              rcases Bool.eq_false_or_eq_true before.failed with hbf | hbf
              · exact (inv.cache_failed before hbef_mem (hbef_addr ▸ haddr_nz) hbf).2.1
              · exact (hresolicit_bef (by simpa [moved, hbf] using hnm') hne).1)
            (by dsimp only [place]; split_ifs <;> rfl)
            (by
              have hpw : place.want_ns = want_ns1 := by dsimp only [place]; split_ifs <;> rfl
              rw [hpw]; dsimp only [want_ns1, moved]
              rcases Bool.eq_false_or_eq_true before.failed with hbf | hbf
              · have hwn := (inv.cache_failed before hbef_mem (hbef_addr ▸ haddr_nz) hbf).2.1
                cases actions.solicit <;> simp [hbf, hwn]
              · simp [hbf])
        refine ⟨⟨at0, s2, place, [], q_base, ?_, hat0_lt8, rfl,
          by dsimp only [place]; split_ifs <;> rfl,
          by dsimp only [place]; split_ifs <;> rfl,
          .nil rfl, by simp,
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, inv.ipv6_enabled, rfl, rfl, id⟩,
          hact_lt', hother_ne, hcache_eq', hfields', hns_perm', ?_, ?_, ?_, ?_, ?_,
          (by dsimp only [place]; split_ifs <;> rfl),
          ⟨before, hbef_get, fun _ distinct => (distinct hbef_addr).elim⟩⟩⟩
        · change _ = _
          rw [cache_len_eq, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hfresh),
              mem_cache_ref, Std.bind_ok, hbef0, Std.bind_ok]
          have hfresh' : at0 ≠ 8#usize := hfresh
          have hcond : ¬ ((decide (at0 = 8#usize) && (before.address != 0#u128)) = true) := by simp [hfresh']
          rw [ite_eq_right_of_eq_false _ _ (eq_false hcond), Std.bind_ok,
              same_reach_spec, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hfresh'), Std.bind_ok]
          have hs2_reach : s2.nd.reachable_ms = s.nd.reachable_ms := hs2_nd_fields.reachable_ms
          have hdl_step : (match en.reach with
              | .Incomplete => ok core.num.U64.MAX
              | .Reachable => do let i6 ← lift (core.num.U64.saturating_add s.now s2.nd.reachable_ms); discovery.active_at i6
              | .Stale => ok core.num.U64.MAX
              | .Delay => do let i6 ← lift (core.num.U64.saturating_add s.now nd.DELAY_FIRST_PROBE_TIME_MS); discovery.active_at i6
              | .Probe => ok core.num.U64.MAX) = ok dl_new := by
            rw [hs2_reach]; cases hrc : en.reach <;> simp [hrc] at hdl_new_eq ⊢
            · exact hdl_new_eq
            · obtain ⟨dl, hdl, _⟩ := active_at_val (core.num.U64.saturating_add s.now s.nd.reachable_ms)
              simp [lift, hdl] at hdl_new_eq ⊢; exact hdl_new_eq
            · exact hdl_new_eq
            · obtain ⟨dl, hdl, _⟩ := active_at_val (core.num.U64.saturating_add s.now nd.DELAY_FIRST_PROBE_TIME_MS)
              simp [lift, hdl] at hdl_new_eq ⊢; exact hdl_new_eq
            · exact hdl_new_eq
          have hd_fr : decide (h12.at0 = 8#usize) = false := decide_eq_false hfresh
          dsimp only [place, want_ns1, moved, confirms, re_solicit]
          rcases en with ⟨erc, elk, ertr⟩
          dsimp only at hdl_step ⊢
          have hd_nt : decide (¬ true = true) = false := by decide
          have hd_nf : decide (¬ false = true) = true := by decide
          have hd_nT : decide (¬ True) = false := by decide
          have hd_nF : decide (¬ False) = true := by decide
          have hsol_cases : actions.solicit = .Nothing ∨ actions.solicit = .Multicast ∨ actions.solicit = .Unicast := by
            cases actions.solicit <;> simp
          rcases Bool.eq_false_or_eq_true before.failed with hbf | hbf
          all_goals
            by_cases hmv : before.entry.reach = erc
            · have hd_mv : decide (before.entry.reach = erc) = true := decide_eq_true hmv
              rcases hsol_cases with hws | hws | hws <;> simp only [hws] <;> cases confirmed <;> cases erc <;>
                (simp only [hbf, hd_fr, hd_mv, hd_nt, hd_nf, hd_nT, hd_nF, readConfirmed, bind_tc_ok, Std.bind_ok, uncurry_apply_pair,
                  ↓reduceIte, Bool.not_true, Bool.not_false, Bool.false_or, Bool.or_false, Bool.true_or, Bool.or_true,
                  Bool.false_eq_true, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and] at hdl_step ⊢;
                 try (rw [hdl_step, Std.bind_ok]; simp only [bind_tc_ok, Std.bind_ok, uncurry_apply_pair]);
                 try (first | (rw [ok.injEq] at hdl_step; rw [hdl_step]) | rw [← hdl_step]);
                 try rfl)
            · have hd_mv : decide (before.entry.reach = erc) = false := decide_eq_false hmv
              rcases hsol_cases with hws | hws | hws <;> simp only [hws] <;> cases confirmed <;> cases erc <;>
                (simp only [hbf, hd_fr, hd_mv, hd_nt, hd_nf, hd_nT, hd_nF, readConfirmed, bind_tc_ok, Std.bind_ok, uncurry_apply_pair,
                  ↓reduceIte, Bool.not_true, Bool.not_false, Bool.false_or, Bool.or_false, Bool.true_or, Bool.or_true,
                  Bool.false_eq_true, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and] at hdl_step ⊢;
                 try (rw [hdl_step, Std.bind_ok]; simp only [bind_tc_ok, Std.bind_ok, uncurry_apply_pair]);
                 try (first | (rw [ok.injEq] at hdl_step; rw [hdl_step]) | rw [← hdl_step]);
                 try rfl)
        · intro a t ht
          rcases inv.nsTimes_bound a t ht with ⟨nb, hnb, hnbz, hnba, l, hnl, htl⟩ | ⟨hnc, u, hu, htu⟩
          · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
            by_cases hja : j = at0.val
            · subst hja; rw [hbef_el] at hnba hnl
              have hpl_a : place.address = address := by dsimp only [place]; split_ifs <;> rfl
              have hpl_l : place.ns_spaced_from = before.ns_spaced_from := by dsimp only [place]; split_ifs <;> rfl
              left; refine ⟨place, ?_, hpl_a ▸ haddr_nz, by rw [hpl_a, ← hbef_addr]; exact hnba, l, hpl_l ▸ hnl, htl⟩
              have hms : (s.nd.cache.val.set at0.val place)[at0.val]'(by rw [List.length_set]; exact hj) = place :=
                List.getElem_set_self _
              have hmem : (s.nd.cache.val.set at0.val place)[at0.val]'(by rw [List.length_set]; exact hj) ∈ s.nd.cache.val.set at0.val place :=
                List.getElem_mem _
              rw [hms] at hmem; exact hmem
            · left; refine ⟨s.nd.cache.val[j]'hj, ?_, hnbz, hnba, l, hnl, htl⟩
              have hms : (s.nd.cache.val.set at0.val place)[j]'(by rw [List.length_set]; exact hj) = s.nd.cache.val[j]'hj :=
                List.getElem_set_ne (Ne.symm hja) _
              exact hms ▸ List.getElem_mem (by rw [List.length_set]; exact hj)
          · have hpl_a : place.address = address := by dsimp only [place]; split_ifs <;> rfl
            refine Or.inr ⟨uncached_set hnc (fun _ => ?_), u,
              by rw [hs2_nd_fields.ns_unheld]; exact hu, htu⟩
            rw [hpl_a, ← hbef_addr]; exact hnc before hbef_mem (hbef_addr ▸ haddr_nz)
        · intro u hu; rw [hs2_nd_fields.ns_unheld] at hu
          exact inv.ns_unheld_le u hu
        · intro l hl
          have hpl_l : place.ns_spaced_from = before.ns_spaced_from := by dsimp only [place]; split_ifs <;> rfl
          rw [hpl_l] at hl
          have h1 := inv.cache_spaced_le_since before hbef_mem (hbef_addr ▸ haddr_nz) l hl
          have h2 := (inv.cache_fields before hbef_mem (hbef_addr ▸ haddr_nz)).2.1
          dsimp only [place]; split_ifs <;> dsimp only <;> omega
        · dsimp only [place]
          by_cases hcond : (moved || confirms || re_solicit) = true
          · exact Or.inr (by simp only [hcond, ↓reduceIte])
          · have hmv_f : moved = false := by cases hm : moved; rfl; simp [hm] at hcond
            have hrc_eq : before.entry.reach = en.reach := (hnm hmv_f).2
            have hsol_n : actions.solicit = .Nothing := by
              cases hws : actions.solicit with
              | Nothing => rfl
              | Multicast | Unicast =>
                have hre_t : re_solicit = true := by simp [re_solicit, hmv_f, hws]
                simp [hre_t] at hcond
            have hwn_eq : want_ns1 = before.want_ns := by simp [want_ns1, hsol_n, hmv_f]
            have hcond_f : (moved || confirms || re_solicit) = false := Bool.eq_false_iff.mpr hcond
            simp only [hcond_f, Bool.false_eq_true, ↓reduceIte]
            exact Or.inl ⟨before, hbef_mem, hbef_addr, hrc_eq, rfl, rfl, hwn_eq⟩
        · intro hsol_nz
          have hpw : place.want_ns = want_ns1 := by dsimp only [place]; split_ifs <;> rfl
          rw [hpw]; cases h : actions.solicit <;> simp [want_ns1, h] at hsol_nz ⊢

private theorem apply6_finish {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (address : U128) (en : nd.Entry)
    (actions : nd.Actions) (confirmed : discovery.Confirmed)
    (m observed : Bool) (hm : _root_.Link.Calls.missedAt c q.nd s.now.val m)
    (haddr_nz : address ≠ 0#u128) (haddr_nm : address.val / 2 ^ 120 ≠ 0xff)
    (h12 : Apply6Step12 c s q address (some en) actions confirmed m)
    (hpre : Apply6Pre c s q address en actions confirmed m observed h12)
    (hquiet : observed = false → ∀ row ∈ s.nd.cache.val, row.address = address →
      row.failed = true → row.deadline.val ≤ s.now.val) :
    let q_base := apply6QBase s q address (some en) actions confirmed m observed
    ∃ s' es q',
      discovery.Link.apply6 Mem s s.now address (some en) actions confirmed = ok s' ∧
      s' = { s with
        nd := { s.nd with
          cache := s'.nd.cache, routers := s'.nd.routers, dests := s'.nd.dests,
          generation := s'.nd.generation, ns_unheld := s'.nd.ns_unheld }
        owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len
        owed_up := s'.owed_up, owed_up_len := s'.owed_up_len
        due := s'.due } ∧
      Apply6Post s address (some en) actions s' ∧
      Machines.Rfc.Runs (fun x => x = q_base) (_root_.Link.Calls.Step c) es q' ∧
      (∀ e ∈ es, SilentAt c s.now.val e ∧
        ((∃ a, e = .collect s.now.val a) ∨
         ((∃ act, e = .nsUnsendable s.now.val (ip6Of address) act) ∧
           ¬ ∃ a, q.nd.assigned a = true))) ∧
      StateInv c s' q' := by
    intro q_base
    unfold discovery.Link.apply6
    obtain ⟨s1, s2, hs1_eq, hs2_eq, hs12_step, hr_nodup1, hr_eq1, hr_f1, hr_due1, hd_nodup1, hd_nm1, hd_eq1,
      hs2_ost, hs2_olen, hs2_arp, hs2_ust, hs2_ulen, hs2_upeq, hs2_nd, hs2_keep, hs2_no_unr, hs2_nd_fields,
      at0, hat0, _, _, _, _, _, _⟩ := h12
    obtain ⟨at1, s3, place, es_col, q_col, hpre_eq, hat1_lt8, hs3_eq, hpl_addr, hpl_entry,
      hruns_col, hsil_col, hqcol_f, hact_lt', hother_ne, hcache_eq', hfields', hns_perm',
      hns_t, hnu_b, hpl_spaced, hpl_since, hpl_want, hpl_live, hprevious⟩ := hpre
    have hs3_eq' : s3 = { s2 with nd := { s2.nd with ns_unheld := s3.nd.ns_unheld } } := hs3_eq
    have hs3_nd_f : Apply6PlacementFields s s1 s2 s3 := by
      rw [hs3_eq']
      exact ⟨hs2_nd_fields.own, hs2_nd_fields.own_len, hs2_nd_fields.cache, hs2_nd_fields.retrans_ms,
        hs2_nd_fields.reachable_ms, hs2_nd_fields.routers,
        hs2_nd_fields.dests,
        hs2_keep.now, hs2_keep.due, hs2_keep.address, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hpl_mem : place ∈ s.nd.cache.val.set at1.val place := by
      have hms : (s.nd.cache.val.set at1.val place)[at1.val]'(by rw [List.length_set, cache_len_8]; exact hat1_lt8) = place :=
        List.getElem_set_self _
      have hmem := List.getElem_mem (l := s.nd.cache.val.set at1.val place) (n := at1.val) (by rw [List.length_set, cache_len_8]; exact hat1_lt8)
      rw [hms] at hmem; exact hmem
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := hfields' place hpl_mem (hpl_addr ▸ haddr_nz)
    have hpl_cf := And.intro (c1 hpl_live) (And.intro c2 (And.intro (c3 hpl_live) (And.intro c4
      (And.intro c5 (And.intro c6 (And.intro c7 (And.intro c8 (And.intro (c9 hpl_live) c10))))))))
    -- Analyze `finish_apply6`
    obtain ⟨asrc, hasrc, _, hasrc_z⟩ := assigned_source_spec s3.nd (by rw [hs3_nd_f.nd_own_len]; exact inv.own_len_le)
      (fun i hi o ho => (inv.own_nonzero i (by rw [← hs3_nd_f.nd_own_len]; exact hi) o (by rw [← hs3_nd_f.nd_own]; exact ho)).1)
    have hno_ass : asrc = 0#u128 → ¬ ∃ a, q_col.nd.assigned a = true := by
      intro haz; rintro ⟨a, ha⟩
      unfold _root_.Link.Calls.NdState.assigned at ha
      rw [hqcol_f.own, inv.own_eq, List.any_eq_true] at ha
      obtain ⟨x, hx, hxp⟩ := ha
      obtain ⟨o, ho, hfm⟩ := List.mem_filterMap.mp hx
      cases hst : o.state <;> simp [hst] at hfm
      · subst hfm; simp at hxp
      · exact hasrc_z haz o (by rw [hs3_nd_f.nd_own, hs3_nd_f.nd_own_len]; exact ho) hst
    -- Branch in `finish_apply6`: `want_ns ≠ Nothing ∧ asrc = 0` vs not
    have hns_branch : ∃ (place1 : nd.Neighbour6) (es_ns : List _root_.Link.Calls.Ev) (q_ns : _root_.Link.Calls.State),
        (∀ {α : Type} (K : ArrayNd × nd.Entry × U64 × U64 × U8 × nd.Solicit → Result α),
          (do
            let (s_, b) ← match place.want_ns with | .Nothing => ok (nd.Solicit.Nothing, true) | .Multicast => ok (nd.Solicit.Multicast, false) | .Unicast => ok (nd.Solicit.Unicast, false)
            let i ← nd.Nd.assigned_source Mem s3.nd
            let res ← if (¬ b) && (i = 0#u128) then do
                let i4 ← lift (core.num.U8.saturating_add place.sent 1#u8)
                let (r, b1) ← match place.entry.reach with
                  | .Incomplete => ok (nd.Reach.Incomplete, true) | .Reachable => ok (nd.Reach.Reachable, false)
                  | .Stale => ok (nd.Reach.Stale, false) | .Delay => ok (nd.Reach.Delay, false) | .Probe => ok (nd.Reach.Probe, true)
                let (n1, i5) ← if b1 then do let i6 ← lift (core.num.U64.saturating_add s.now s3.nd.retrans_ms); let i7 ← discovery.active_at i6; ok (s3.nd, i7)
                  else ok (s3.nd, place.deadline)
                ok (n1, { place.entry with reach := r }, s.now, i5, i4, nd.Solicit.Nothing)
              else ok (s3.nd, place.entry, place.since, place.deadline, place.sent, s_)
            K res) = K (s3.nd, place1.entry, place1.since, place1.deadline, place1.sent, place1.want_ns)) ∧
        place1 = { place with since := place1.since, deadline := place1.deadline, sent := place1.sent, want_ns := place1.want_ns } ∧
        Machines.Rfc.Runs (fun x => x = q_col) (_root_.Link.Calls.Step c) es_ns q_ns ∧
        (∀ e ∈ es_ns, (∃ act, e = .nsUnsendable s.now.val (ip6Of address) act) ∧
          ¬ ∃ a, q.nd.assigned a = true) ∧
        (Apply6ProtocolFields q q_base q_ns (q_col.nd.missedDeadline = true) ∧
          q_ns.nd.cache = q_col.nd.cache) ∧
        (∀ n ∈ s.nd.cache.val.set at1.val place1, n.address ≠ 0#u128 →
          (n.failed = false → n.since.val = q_ns.nd.since (ip6Of n.address)) ∧ n.since.val ≤ s.now.val ∧
          (n.failed = false → n.sent.val = q_ns.nd.sent (ip6Of n.address)) ∧ n.sent.val ≤ 3 ∧
          (n.want_ns = .Unicast → n.entry.reach ≠ .Incomplete) ∧
          (n.want_ns = .Multicast → n.entry.reach = .Incomplete) ∧
          (n.want_ns ≠ .Nothing → n.sent.val < 3 ∧ (n.entry.reach = .Incomplete ∨ n.entry.reach = .Probe)) ∧
          ((n.entry.reach = .Incomplete ∨ n.entry.reach = .Delay ∨ n.entry.reach = .Probe) → n.address ≠ 1#u128) ∧
          (n.failed = false → n.deadline.val = cacheDeadline s.nd n) ∧
          (∀ t : U64, n.ns_spaced_from = .At t → t.val ≤ s.now.val)) ∧
        q_ns.nd.owedNs.Perm ((s.nd.cache.val.set at1.val place1).filterMap fun n =>
          if n.address == 0#u128 then none else (readSolicit n.want_ns).map (ip6Of n.address, ·)) ∧
        (asrc ≠ 0#u128 → place1 = place) ∧
        (place1 = place ∨ place1.since = s.now) := by
      by_cases huns : place.want_ns ≠ .Nothing ∧ asrc = 0#u128
      · obtain ⟨hwn_nz, hasrc0⟩ := huns
        obtain ⟨hsent_lt3, hreach_ip⟩ := hpl_cf.2.2.2.2.2.2.1 hwn_nz
        obtain ⟨act, hact_eq⟩ : ∃ act, readSolicit place.want_ns = some act := by
          cases h : place.want_ns <;> simp [h, readSolicit] at hwn_nz ⊢
        obtain ⟨dl1, hdl1, hdl1v, _⟩ := active_at_val (core.num.U64.saturating_add s.now s3.nd.retrans_ms)
        have hdl1_val : dl1.val = activeAt (s.now.val + s.nd.retrans_ms.val) := by
          rw [hdl1v, u64_saturating_add_val, hs3_nd_f.nd_retrans_ms]; unfold activeAt; simp only [u64_max_nat]; omega
        let sent1 : U8 := core.num.U8.saturating_add place.sent 1#u8
        have hsent1_val : sent1.val = place.sent.val + 1 := by
          have h := UScalar.saturating_add_val_eq place.sent 1#u8
          change sent1.val = min (UScalar.max .U8) (place.sent.val + (1#u8).val) at h
          have hmax : (UScalar.max .U8 : Nat) = 255 := by simp [UScalar.max, U8.max, U8.numBits]
          have h1 : (1#u8).val = 1 := rfl
          omega
        let place1 : nd.Neighbour6 := { place with since := s.now, deadline := dl1, sent := sent1, want_ns := .Nothing }
        obtain ⟨m_ns, hm_ns⟩ := _root_.Link.Calls.exists_missedAt c q_col.nd s.now.val
        have hm_ns_mono : q_col.nd.missedDeadline = true → m_ns = true := by
          intro h; unfold _root_.Link.Calls.missedAt at hm_ns; exact hm_ns.mpr (Or.inl h)
        let q_ns : _root_.Link.Calls.State :=
          { q_col.at s.now.val with nd := { q_col.nd with
              owedNs := q_col.nd.owedNs.erase (ip6Of address, act),
              sent := fun x => if x = ip6Of address then q_col.nd.sent x + 1 else q_col.nd.sent x,
              since := fun x => if x = ip6Of address then s.now.val else q_col.nd.since x,
              missedDeadline := m_ns } }
        have hmem_ns : (ip6Of address, act) ∈ q_col.nd.owedNs := by
          apply hns_perm'.symm.subset
          apply List.mem_filterMap.mpr
          exact ⟨place, hpl_mem, by simp [hpl_addr, haddr_nz, hact_eq]⟩
        have hstep_ns : _root_.Link.Calls.Step c q_col (.nsUnsendable s.now.val (ip6Of address) act) q_ns :=
          LinkStep.nsUnsendable_iff.mpr ⟨m_ns, { clock_le := by rw [hqcol_f.arp, inv.clock_eq], ipv6_on := hqcol_f.ipv6_enabled, owed := hmem_ns, unassigned := hno_ass hasrc0, missed := hm_ns, next := rfl }⟩
        have hqcol_at : q_col.at s.now.val = q_col :=
          state_at_self q_col s.now.val (by rw [hqcol_f.arp]; exact inv.clock_eq)
        have hns_perm1 : q_ns.nd.owedNs.Perm ((s.nd.cache.val.set at1.val place1).filterMap fun n =>
            if n.address == 0#u128 then none else (readSolicit n.want_ns).map (ip6Of n.address, ·)) := by
          let f : nd.Neighbour6 → Option (_root_.Link.Nd.Ip6 × _root_.Link.Nd.Host.Action) :=
            fun n => if n.address == 0#u128 then none else (readSolicit n.want_ns).map (ip6Of n.address, ·)
          have hfm0 := filterMap_set_perm f s.nd.cache.val at1.val place (by rw [cache_len_8]; exact hat1_lt8)
          have hfm1 := filterMap_set_perm f s.nd.cache.val at1.val place1 (by rw [cache_len_8]; exact hat1_lt8)
          have hf0 : (f place).toList = [(ip6Of address, act)] := by simp [f, hpl_addr, haddr_nz, hact_eq]
          have hf1 : (f place1).toList = [] := by simp [f, place1, readSolicit]
          dsimp only [q_ns]
          have hper : q_col.nd.owedNs.Perm (((ip6Of address, act)) ::
              ((s.nd.cache.val.take at1.val).filterMap f ++ (s.nd.cache.val.drop (at1.val + 1)).filterMap f)) := by
            refine hns_perm'.trans ?_
            rw [hfm0.1, hf0]; simp only [List.append_assoc, List.singleton_append]
            exact List.perm_middle
          have her := hper.erase (ip6Of address, act)
          rw [List.erase_cons_head] at her
          rw [hfm1.1, hf1, List.append_nil]; exact her
        refine ⟨place1, [.nsUnsendable s.now.val (ip6Of address) act], q_ns, ?_, rfl,
          runs_single_step hstep_ns,
          fun e he => by
            simp at he; subst he
            exact ⟨⟨_, rfl⟩, fun ⟨a, ha⟩ => hno_ass hasrc0 ⟨a, by
              unfold _root_.Link.Calls.NdState.assigned at ha ⊢
              rw [hqcol_f.own]; exact ha⟩⟩,
          ⟨⟨by dsimp only [q_ns]; rw [hqcol_at]; exact hqcol_f.arp,
            hqcol_f.addrs4, hqcol_f.dups, hqcol_f.own, hqcol_f.started, hqcol_f.dad_times,
            hqcol_f.routers, hqcol_f.dest, hqcol_f.vars, hqcol_f.owed_na,
            hqcol_f.owed_up, hqcol_f.ns_times, hqcol_f.rs, hqcol_f.ras,
            hqcol_f.enabled, hqcol_f.ipv6_enabled, hqcol_f.retrans_changed_at, hqcol_f.dad_finished,
            hm_ns_mono⟩, rfl⟩, ?_, hns_perm1, fun h => absurd hasrc0 h, Or.inr rfl⟩
        · intro α K
          have hd_asrc : decide (asrc = 0#u128) = true := decide_eq_true hasrc0
          have hd_nf : decide (¬ false = true) = true := by decide
          cases hws : place.want_ns with
          | Nothing => exact absurd hws hwn_nz
          | Multicast | Unicast =>
            simp only [Std.bind_ok, uncurry_apply_pair, hasrc, hd_asrc, hd_nf, Bool.true_and, ↓reduceIte]
            rcases hreach_ip with hrc | hrc <;>
              (cases hpe : place.entry; rw [hpe] at hrc; dsimp only at hrc ⊢; subst hrc;
               simp only [lift, Std.bind_ok, uncurry_apply_pair, ↓reduceIte, hdl1]; rfl)
        · intro n hn hnz
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
          have hj8 : j < 8 := by rw [List.length_set, cache_len_8] at hj; exact hj
          by_cases hja : j = at1.val
          · subst hja; rw [List.getElem_set_self]
            refine ⟨fun _ => by simp [place1, q_ns, hpl_addr], by simp [place1],
              fun _ => by simp [place1, q_ns, hpl_addr, hsent1_val, hpl_cf.2.2.1], by simp [place1, hsent1_val]; omega,
              by simp [place1], by simp [place1], by simp [place1],
              fun h => hpl_cf.2.2.2.2.2.2.2.1 h,
              fun _ => by dsimp only [place1, cacheDeadline]; rcases hreach_ip with hrc | hrc <;> simp [hrc, hdl1_val],
              hpl_cf.2.2.2.2.2.2.2.2.2⟩
          · rw [List.getElem_set_ne (Ne.symm hja)] at hnz ⊢
            have hne_a := hother_ne j hj8 hja _ (List.getElem?_eq_getElem (by rw [cache_len_8]; exact hj8))
            have hne_ip : ip6Of (s.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)).address ≠ ip6Of address :=
              fun e => hne_a (ip6Of_inj e)
            have hms : (s.nd.cache.val.set at1.val place)[j]'(by rw [List.length_set, cache_len_8]; exact hj8) = s.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8) :=
              List.getElem_set_ne (Ne.symm hja) _
            have hcf := hfields' _ (hms ▸ List.getElem_mem (by rw [List.length_set, cache_len_8]; exact hj8)) hnz
            simpa [q_ns, hne_ip] using hcf
      · -- No `nsUnsendable`
        refine ⟨place, [], q_col, ?_, rfl, .nil rfl, by simp,
          ⟨⟨hqcol_f.arp,
            hqcol_f.addrs4, hqcol_f.dups, hqcol_f.own, hqcol_f.started, hqcol_f.dad_times,
            hqcol_f.routers, hqcol_f.dest, hqcol_f.vars, hqcol_f.owed_na,
            hqcol_f.owed_up, hqcol_f.ns_times, hqcol_f.rs, hqcol_f.ras,
            hqcol_f.enabled, hqcol_f.ipv6_enabled, hqcol_f.retrans_changed_at, hqcol_f.dad_finished,
            id⟩, rfl⟩, hfields', hns_perm', fun _ => rfl, Or.inl rfl⟩
        intro α K
        have hd_nt : decide (¬ true = true) = false := by decide
        have hd_nf : decide (¬ false = true) = true := by decide
        have hd_nT : decide (¬ True) = false := by decide
        have hd_nF : decide (¬ False) = true := by decide
        cases hws : place.want_ns with
        | Nothing =>
          simp only [Std.bind_ok, uncurry_apply_pair, hasrc, hd_nt, hd_nT, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        | Multicast | Unicast =>
          have hne0 : asrc ≠ 0#u128 := fun h => huns ⟨by simp [hws], h⟩
          have hd_asrc : decide (asrc = 0#u128) = false := decide_eq_false hne0
          simp only [Std.bind_ok, uncurry_apply_pair, hasrc, hd_asrc, hd_nf, hd_nF, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨place1, es_ns, q_ns, hns_exec, hpl1_eq, hruns_ns, hsil_ns,
      ⟨hqns_f, hqns_cache⟩, hfields1, hns_perm1, hpl1_asrc, hpl1_since⟩ := hns_branch
    have hpl1_addr : place1.address = address := by rw [hpl1_eq]; exact hpl_addr
    have hpl1_entry : place1.entry = en := by rw [hpl1_eq]; exact hpl_entry
    have hpl1_live : place1.failed = false := by rw [hpl1_eq]; exact hpl_live
    have hpl1_last : place1.ns_spaced_from = place.ns_spaced_from := by rw [hpl1_eq]
    obtain ⟨sl3, hsl3, hsl3v⟩ := LinkStationSend.ok_of_spec
      (Slice.update_spec s3.nd.cache.to_slice at1 place1 (by simp [Slice.length, Array.val_to_slice, cache_len_8]; exact hat1_lt8))
    let c_arr : Std.Array nd.Neighbour6 8#usize := arrayMutBack s3.nd.cache sl3
    have hc_val : c_arr.val = s.nd.cache.val.set at1.val place1 := by
      have hb : sl3.val = s.nd.cache.val.set at1.val place1 := by
        rw [hsl3v, slice_set_val, Array.val_to_slice, hs3_nd_f.nd_cache]
      rw [arrayMutBack_val s3.nd.cache sl3 (by rw [hb, List.length_set, cache_len_8]; rfl), hb]
    let s4_pre : ArrayLink := { s3 with nd := { s3.nd with cache := c_arr } }
    have hsch1 := schedule_spec s4_pre place1.deadline
    let s4 : ArrayLink := { s4_pre with due := if place1.deadline < s4_pre.due then place1.deadline else s4_pre.due }
    have hs4_due : s4.due.val = min s.due.val place1.deadline.val := by
      change (if place1.deadline < s3.due then place1.deadline else s3.due).val = _
      rw [hs3_nd_f.due]
      by_cases h : place1.deadline < s.due
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]; have : place1.deadline.val < s.due.val := h; omega
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]; have : s.due.val ≤ place1.deadline.val := Nat.not_lt.mp h; omega
    -- Second `schedule` when `place1.want_ns ≠ Nothing`
    have hsch2 : ∃ s5 : ArrayLink,
        (∀ {α : Type} (K : ArrayLink → Result α),
          (do let b1 ← match place1.want_ns with | .Nothing => ok true | .Multicast => ok false | .Unicast => ok false
              let self2 ← if b1 then ok s4 else do let i4 ← discovery.Link.ns_ready_at Mem s4 place.ns_spaced_from; let i5 ← discovery.active_at i4; Link.schedule Mem s4 i5
              K self2) = K s5) ∧
        s5 = { s4 with due := s5.due } ∧
        s5.due.val ≤ s.due.val ∧ s5.due.val ≤ place1.deadline.val ∧
        (place1.want_ns ≠ .Nothing → s5.due.val ≤ activeAt (whenReady place.ns_spaced_from s.nd.retrans_ms.val)) := by
      cases hwn : place1.want_ns with
      | Nothing =>
        exact ⟨s4, fun K => by simp [Std.bind_ok], rfl, by omega, by omega, fun h => absurd rfl h⟩
      | Multicast | Unicast =>
        obtain ⟨r, hr, hrv⟩ := ns_ready_at_spec s4 place.ns_spaced_from
        obtain ⟨ready, hready, hreadyv, _⟩ := active_at_val r
        have hs5_sch := schedule_spec s4 ready
        let s5 : ArrayLink := { s4 with due := if ready < s4.due then ready else s4.due }
        have hs5_due : s5.due.val = min s4.due.val ready.val := by
          change (if ready < s4.due then ready else s4.due).val = _
          by_cases h : ready < s4.due
          · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]; have : ready.val < s4.due.val := h; omega
          · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]; have : s4.due.val ≤ ready.val := Nat.not_lt.mp h; omega
        have hready_act : ready.val = activeAt (whenReady place.ns_spaced_from s.nd.retrans_ms.val) := by
          unfold activeAt; rw [hreadyv, hrv]
          have h2 : s4.nd.retrans_ms = s.nd.retrans_ms := hs3_nd_f.nd_retrans_ms
          rw [h2]
        refine ⟨s5, fun K => by simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte, hr, hready, hs5_sch]; rfl, rfl, by omega, by omega, fun _ => by omega⟩
    obtain ⟨s5, hs5_exec, hs5_eq, hs5_due_s, hs5_due_dl, hs5_due_ns⟩ := hsch2
    -- Repair `owed_nd_rel` via `resolve_owed_na_repair_spec`!
    have hs5_nd : s5.nd = { s.nd with
        cache := c_arr, routers := s1.nd.routers, dests := s1.nd.dests,
        generation := s1.nd.generation, ns_unheld := s3.nd.ns_unheld } := by
      rw [hs5_eq]; change { s3.nd with cache := c_arr } = _
      rw [hs3_eq', hs2_eq, hs1_eq]
    have hs5_owed : s5.owed = s2.owed ∧ s5.owed_start = s2.owed_start ∧ s5.owed_len = s2.owed_len ∧
        s5.owed_up = s2.owed_up ∧ s5.owed_up_start = s2.owed_up_start ∧ s5.owed_up_len = s2.owed_up_len ∧
        s5.now = s.now ∧ s5.address = s.address := by
      rw [hs5_eq]; exact ⟨hs3_nd_f.owed, hs3_nd_f.owed_start,
        hs3_nd_f.owed_len, hs3_nd_f.owed_up,
        hs3_nd_f.owed_up_start, hs3_nd_f.owed_up_len,
        hs3_nd_f.now, hs3_nd_f.address⟩
    have hqns_cache_addr : q_ns.nd.cache (ip6Of address) = some (readEntry en) := by
      rw [hqns_cache, hcache_eq']
      have hne_other : ∀ j < 8, j ≠ at1.val → ∀ nb, (s.nd.cache.val.set at1.val place)[j]? = some nb → nb.address ≠ address := by
        intro j hj hne nb hnb; rw [List.getElem?_set_ne (Ne.symm hne)] at hnb; exact hother_ne j hj hne nb hnb
      have hf : (s.nd.cache.val.set at1.val place).find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = ip6Of address)) = some place := by
        rw [find?_set_key nd.Neighbour6.address s.nd.cache.val at1.val place (by rw [cache_len_8]; exact hat1_lt8)
          (fun i j hi hj hij x y hx hy h1 h2 => inv.cache_nodup i j (by rw [cache_len_8] at hi; exact hi) (by rw [cache_len_8] at hj; exact hj) hij x y hx hy h1 h2)
          (fun _ j hj hne nb hnb => hpl_addr ▸ hother_ne j (by rw [cache_len_8] at hj; exact hj) hne nb hnb) (ip6Of address)]
        simp [hpl_addr, haddr_nz]
      rw [hf]; simp [hpl_entry, hpl_live]
    have hqns_cache_eq : ∀ a, q_ns.nd.cache a =
        (c_arr.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = a))).bind (fun n => if n.failed then none else some (readEntry n.entry)) := by
      intro a
      rw [hqns_cache, hcache_eq', hc_val]
      rw [cache_find?_set_other s.nd.cache.val at1.val place (by rw [cache_len_8]; exact hat1_lt8)
          (fun i j hi hj hij x y hx hy h1 h2 => inv.cache_nodup i j (by rw [cache_len_8] at hi; exact hi) (by rw [cache_len_8] at hj; exact hj) hij x y hx hy h1 h2)
          (fun _ j hj hne nb hnb => hpl_addr ▸ hother_ne j (by rw [cache_len_8] at hj; exact hj) hne nb hnb) a,
        cache_find?_set_other s.nd.cache.val at1.val place1 (by rw [cache_len_8]; exact hat1_lt8)
          (fun i j hi hj hij x y hx hy h1 h2 => inv.cache_nodup i j (by rw [cache_len_8] at hi; exact hi) (by rw [cache_len_8] at hj; exact hj) hij x y hx hy h1 h2)
          (fun _ j hj hne nb hnb => hpl1_addr ▸ hother_ne j (by rw [cache_len_8] at hj; exact hj) hne nb hnb) a]
      rw [hpl_addr, hpl_entry, hpl1_addr, hpl1_entry, hpl_live, hpl1_live]
    -- Build `NdNaRelExcept address` for `s5` and `q_ns` (and full `NdNaRel` if `en.reach = Incomplete`)
    have hqns_cache_other : ∀ a, a ≠ ip6Of address → q_ns.nd.cache a = none ∨ q_ns.nd.cache a = q.nd.cache a := by
      intro a hne
      rw [hqns_cache_eq a, hc_val, cache_find?_set_other s.nd.cache.val at1.val place1 (by rw [cache_len_8]; exact hat1_lt8)
        (fun i j hi hj hij x y hx hy h1 h2 => inv.cache_nodup i j (by rw [cache_len_8] at hi; exact hi) (by rw [cache_len_8] at hj; exact hj) hij x y hx hy h1 h2)
        (fun _ j hj hne' nb hnb => hpl1_addr ▸ hother_ne j (by rw [cache_len_8] at hj; exact hj) hne' nb hnb) a]
      rw [hpl1_addr]; simp only [hne, and_false, ↓reduceIte]
      split_ifs with hb
      · exact Or.inl rfl
      · exact Or.inr (inv.cache_eq a).symm
    obtain ⟨dr2, lv2, hp2, hd2, hl2⟩ := hs2_nd
    have hmd_ns : m = true → q_ns.nd.missedDeadline = true := fun h => hqns_f.missed_deadline (hqcol_f.missed_deadline h)
    have hnd_except : ∃ dropped live, q_ns.nd.owedNa.Perm (dropped ++ live) ∧
        (∀ x ∈ dropped, q_ns.nd.missedDeadline = true ∨
          ((q_ns.nd.own.any fun o => o.address == x.target && o.anycast) = true ∧
            (_root_.Link.Nd.isUnspecified x.ip.src = true ∨
              (q_ns.nd.cache x.ip.src).any (·.reach != .incomplete) = true) ∧
            x.received + 1000 < s5.now.val)) ∧
        List.Forall₂ (NdNaRelExcept address c q_ns s5.address)
          (owedNds (ringElems s5.owed.val s5.owed_start.val s5.owed_len.val 8)) live := by
      refine ⟨dr2, lv2, by rw [hqns_f.owed_na]; exact hp2,
        fun x hx => Or.inl (hmd_ns (hd2 x hx)), ?_⟩
      rw [hs5_owed.1, hs5_owed.2.1, hs5_owed.2.2.1, hs5_owed.2.2.2.2.2.2.2]
      refine hl2.imp fun out sol hrel => ?_
      have hanyc_eq : ndNaAnycastOf q_ns.nd.own sol = ndNaAnycastOf q.nd.own sol := by
        rw [hqns_f.own]
      have hrep_eq : ndNaReplyOf q_ns.nd.own s.address sol = ndNaReplyOf q.nd.own s.address sol := by
        simp only [ndNaReplyOf, hanyc_eq]
      refine {
        received_le := by rw [hqns_f.arp]; exact hrel.received_le
        header_source := by rw [ndNaReply, hrep_eq]; exact hrel.header_source
        destination_eq := by rw [ndNaReply, hrep_eq]; exact hrel.destination_eq
        option_eq := by rw [ndNaReply, hrep_eq]; exact hrel.option_eq
        target_link_ok := ?_
        anycast_at_ok := by rw [ndNaAnycast, hanyc_eq]; exact hrel.anycast_at_ok
        target_assigned := by
          have hass : q.nd.assigned sol.target = true := hrel.target_assigned
          unfold _root_.Link.Calls.NdState.assigned at hass ⊢
          rw [hqns_f.own]; exact hass
        target_nonmcast := hrel.target_nonmcast
        target_nonzero := hrel.target_nonzero
        src_nonloopback := hrel.src_nonloopback
        src_nonmcast := hrel.src_nonmcast
        icmp_type := hrel.icmp_type
        icmp_valid := hrel.icmp_valid
        icmp_target := hrel.icmp_target }
      intro hne_dst
      have r5 := hrel.target_link_ok
      have hne_ip : (ndNaReplyOf q.nd.own s.address sol).destination ≠ ip6Of address := by
        rw [← hrel.destination_eq]; exact fun e => hne_dst (ip6Of_inj e)
      rw [ndNaReply, hrep_eq]
      cases htl : out.target_link with
      | Known =>
        rw [htl] at r5
        split_ifs at r5 ⊢ with hmc
        · exact r5
        · intro en' hen' hne'
          rcases hqns_cache_other _ hne_ip with hnone | heq_c
          · rw [hnone] at hen'; cases hen'
          · rw [heq_c] at hen'; exact r5 en' hen' hne'
      | Resolve =>
        rw [htl] at r5
        refine ⟨r5.1, ?_⟩
        rcases hqns_cache_other _ hne_ip with hnone | heq_c
        · rw [hnone]; rfl
        · rw [heq_c]; exact r5.2
    have hnd_inc_full : place1.entry.reach = .Incomplete ∨ s5.owed_len = 0#usize ∨ address = nd.ALL_NODES →
        ∃ dropped live, q_ns.nd.owedNa.Perm (dropped ++ live) ∧
        (∀ x ∈ dropped, q_ns.nd.missedDeadline = true ∨
          ((q_ns.nd.own.any fun o => o.address == x.target && o.anycast) = true ∧
            (_root_.Link.Nd.isUnspecified x.ip.src = true ∨
              (q_ns.nd.cache x.ip.src).any (·.reach != .incomplete) = true) ∧
            x.received + 1000 < s5.now.val)) ∧
        List.Forall₂ (NdNaRel c q_ns s5.address)
          (owedNds (ringElems s5.owed.val s5.owed_start.val s5.owed_len.val 8)) live := by
      intro hcase
      obtain ⟨dr, lv, hp, hd, hl⟩ := hnd_except
      refine ⟨dr, lv, hp, hd, ?_⟩
      rcases hcase with hinc | h0 | hall
      · rw [hpl1_entry] at hinc
        refine hl.imp fun out sol hrel => ?_
        by_cases hdeq : out.destination = address
        · refine {
            received_le := hrel.received_le
            header_source := hrel.header_source
            destination_eq := hrel.destination_eq
            option_eq := hrel.option_eq
            target_link_ok := ?_
            anycast_at_ok := hrel.anycast_at_ok
            target_assigned := hrel.target_assigned
            target_nonmcast := hrel.target_nonmcast
            target_nonzero := hrel.target_nonzero
            src_nonloopback := hrel.src_nonloopback
            src_nonmcast := hrel.src_nonmcast
            icmp_type := hrel.icmp_type
            icmp_valid := hrel.icmp_valid
            icmp_target := hrel.icmp_target }
          have hdst_eq : (ndNaReplyOf q_ns.nd.own s5.address sol).destination = ip6Of address := by
            rw [← hrel.destination_eq, hdeq]
          have hmc_f := isMulticast_ip6Of_false address haddr_nm
          cases htl : out.target_link with
          | Known =>
            rw [hdst_eq, hmc_f]; simp only [Bool.false_eq_true, ↓reduceIte]
            intro en' hen' hne'; rw [hqns_cache_addr] at hen'; cases hen'
            exact absurd (by simp [readEntry, readReach, hinc]) hne'
          | Resolve =>
            rw [hdst_eq, hmc_f, hqns_cache_addr]; simp [readEntry, readReach, hinc]
        · exact ndNaRelExcept_to_full hrel hdeq
      · have he : ringElems s5.owed.val s5.owed_start.val s5.owed_len.val 8 = [] := by
          have : s5.owed_len.val = 0 := by rw [h0]; rfl
          simp [ringElems, this]
        rw [he] at hl ⊢; simp only [owedNds, List.filterMap_nil] at hl ⊢; cases hl; exact .nil
      · exfalso; apply haddr_nm; rw [hall]; simp [nd.ALL_NODES, fictionet_proto_link.ndp.ALL_NODES]
    obtain ⟨s', resolve_owed_na_repair_post⟩ :=
      resolve_owed_na_repair_spec address place1.entry
        (by rw [hqns_f.arp, hs5_owed.2.2.2.2.2.2.1]; exact inv.clock_eq)
        (by rw [hs5_owed.2.1]; exact hs2_ost) (by rw [hs5_owed.2.2.1]; exact hs2_olen.1)
        (by rw [hqns_f.arp, hs5_owed.1, hs5_owed.2.1, hs5_owed.2.2.1, hs5_owed.2.2.2.2.2.2.2]; exact hs2_arp)
        hnd_except (fun _ _ => by rw [hpl1_entry]; exact hqns_cache_addr) haddr_nm hnd_inc_full
    have hs'_res := resolve_owed_na_repair_post.run
    have hs'_eq := resolve_owed_na_repair_post.frame
    have hs'_ost := resolve_owed_na_repair_post.owed_start_lt
    have hs'_olen := resolve_owed_na_repair_post.owed_len_le
    have hs'_arp := resolve_owed_na_repair_post.arp_rel
    have hs'_nd_rel := resolve_owed_na_repair_post.nd_rel
    -- Stitch the full execution of `apply6`
    have hfin_exec : discovery.Link.finish_apply6 Mem s3 s.now at1 place = ok s' := by
      unfold discovery.Link.finish_apply6
      refine (hns_exec _).trans ?_
      simp only [uncurry_apply_pair]
      have hpl_rec : { place with entry := place1.entry, since := place1.since, deadline := place1.deadline, sent := place1.sent, want_ns := place1.want_ns } = place1 := by
        have hpe : place1.entry = place.entry := by rw [hpl1_eq]
        conv_rhs => rw [hpl1_eq]
        rw [hpe]
      rw [hpl_rec, array_as_mut_eq, Std.bind_ok]
      simp only [uncurry_apply_pair, hsl3, Std.bind_ok]
      change (do
        let self1 ← Link.schedule Mem s4_pre place1.deadline
        let b1 ← match place1.want_ns with | .Nothing => ok true | .Multicast => ok false | .Unicast => ok false
        let self2 ← if b1 then ok self1 else do let i4 ← discovery.Link.ns_ready_at Mem self1 place.ns_spaced_from; let i5 ← discovery.active_at i4; Link.schedule Mem self1 i5
        discovery.Link.resolve_owed_na Mem self2 s.now place.address place1.entry) = ok s'
      rw [hsch1, Std.bind_ok]
      refine (hs5_exec _).trans ?_
      rw [hpl_addr, ← hs5_owed.2.2.2.2.2.2.1]; exact hs'_res
    have happly_exec : discovery.Link.apply6 Mem s s.now address (some en) actions confirmed = ok s' := by
      unfold discovery.Link.apply6
      refine (hs12_step _).trans ?_
      dsimp only
      rw [hat0, Std.bind_ok]
      exact hpre_eq.trans hfin_exec
    have hs'_nd : s'.nd = { s.nd with
        cache := c_arr, routers := s1.nd.routers, dests := s1.nd.dests,
        generation := s1.nd.generation, ns_unheld := s3.nd.ns_unheld } := by
      rw [hs'_eq]; exact hs5_nd
    have hs'_keep : Apply6FinishKeep s s2 s5 s' := by
      rw [hs'_eq, hs5_eq]; dsimp only [s4, s4_pre]
      rw [hs3_eq', hs2_eq, hs1_eq]
      exact { medium := rfl, address := rfl, addresses := rfl, addresses_len := rfl, neighbours := rfl, keep_ms := rfl, owed_up := rfl, owed_up_start := rfl, owed_up_len := rfl, now := rfl, due := rfl, unheld_since := rfl, arp_due := rfl }
    refine ⟨s', es_col ++ es_ns, q_ns, happly_exec, ?_, ?_, runs_append hruns_col hruns_ns,
      fun e he => (List.mem_append.mp he).elim
        (fun h1 => let ⟨a, ha⟩ := hsil_col e h1; ⟨ha ▸ ⟨rfl, rfl, rfl, rfl, Or.inr rfl⟩, Or.inl ⟨a, ha⟩⟩)
        (fun h2 => let ⟨⟨act, ha⟩, hna⟩ := hsil_ns e h2; ⟨ha ▸ ⟨rfl, rfl, rfl, rfl, Or.inr rfl⟩, Or.inr ⟨⟨act, ha⟩, hna⟩⟩), ?_⟩
    · rw [hs'_eq, hs5_eq]; dsimp only [s4, s4_pre]; rw [hs3_eq', hs2_eq, hs1_eq]
    · refine ⟨by rw [hs'_keep.due]; exact hs5_due_s, ?_, ?_, ?_, ?_, ?_,
        by have h1 := hs'_olen.2; rw [hs5_owed.2.2.1] at h1; exact Nat.le_trans h1 hs2_olen.2,
        (fun hr hq => by
          obtain ⟨hs1_id, hs2_id⟩ := hs2_no_unr.2 hr hq
          refine ⟨by rw [hs'_nd, hs1_id], by rw [hs'_nd, hs1_id], by rw [hs'_nd, hs1_id],
            by rw [hs'_keep.owed_up, hs2_id], by rw [hs'_keep.owed_up_len, hs2_id]⟩),
        fun en' hen' => by
          have hen_eq : en = en' := Option.some.inj hen'
          subst hen_eq
          have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
          refine ⟨at1.val, hat1_lt8, place1, by rw [hcs, hc_val], hpl1_addr, hpl1_entry, hother_ne⟩⟩
      · intro hnu hinc
        have hrc_inc : place1.entry.reach = .Incomplete := by rw [hpl1_entry]; exact hinc en rfl
        have hres_id : discovery.Link.resolve_owed_na Mem s5 s5.now address place1.entry = ok s5 := by
          unfold discovery.Link.resolve_owed_na; simp [hrc_inc, Std.bind_ok]
        rw [hres_id, ok.injEq] at hs'_res; subst hs'_res
        obtain ⟨ho1, ho2, ho3⟩ := hs2_no_unr.1 hnu
        exact ⟨hs5_owed.1.trans ho1, hs5_owed.2.1.trans ho2, hs5_owed.2.2.1.trans ho3⟩
      · intro nb' hnb' _ hne_a
        have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
        rw [hcs, hc_val] at hnb'
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb'
        by_cases hja : j = at1.val
        · subst hja; rw [List.getElem_set_self] at hne_a; exact absurd hpl1_addr hne_a
        · rw [List.getElem_set_ne (Ne.symm hja)]; exact List.getElem_mem (by simpa using hj)
      · intro nb' hnb' hna
        have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
        rw [hcs, hc_val] at hnb'
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb'
        have hj8 : j < 8 := by rw [List.length_set, cache_len_8] at hj; exact hj
        by_cases hja : j = at1.val
        · subst hja; rw [List.getElem_set_self]
          refine ⟨en, rfl, hpl1_entry, ?_, ?_⟩
          · rcases hpl1_since with hpeq | hsn
            · rwa [hpeq]
            · exact Or.inr hsn
          · intro hass hsol_nz
            obtain ⟨i_a, hi_a, o_a, ho_a, hst_a⟩ := hass
            have hasrc_nz : asrc ≠ 0#u128 := by
              intro h0
              apply hno_ass h0
              refine ⟨ip6Of o_a.address, ?_⟩
              unfold _root_.Link.Calls.NdState.assigned
              rw [hqcol_f.own, inv.own_eq]
              exact List.any_eq_true.mpr ⟨⟨ip6Of o_a.address, o_a.anycast, .assigned false, none, none⟩,
                List.mem_filterMap.mpr ⟨o_a, List.mem_of_getElem? (by rw [List.getElem?_take_of_lt hi_a]; exact ho_a), by simp [hst_a]⟩,
                by simp⟩
            rw [hpl1_asrc hasrc_nz]
            exact hpl_want hsol_nz
        · rw [List.getElem_set_ne (Ne.symm hja)] at hna
          exact absurd hna (hother_ne j hj8 hja _ (List.getElem?_eq_getElem (by rw [cache_len_8]; exact hj8)))
      · intro r hr hrz
        rw [hs'_nd] at hr
        exact routers_mem_of_find?_eq inv (routers_len_2 s1.nd) hr_nodup1 address actions hr_eq1 r hr hrz
      · intro _ _
        have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
        rw [hcs, hc_val]
        refine ⟨place1, ?_, hpl1_addr⟩
        have hms : (s.nd.cache.val.set at1.val place1)[at1.val]'(by rw [List.length_set, cache_len_8]; exact hat1_lt8) = place1 :=
          List.getElem_set_self _
        have hmem := List.getElem_mem (l := s.nd.cache.val.set at1.val place1) (n := at1.val)
          (by rw [List.length_set, cache_len_8]; exact hat1_lt8)
        rw [hms] at hmem; exact hmem
    · have hact_lt1 : activeCount s'.nd.cache.val < 8 := by
        have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
        rw [hcs, hc_val]
        have h1 := activeCount_set s.nd.cache.val at1.val place (by rw [cache_len_8]; exact hat1_lt8)
        have h2 := activeCount_set s.nd.cache.val at1.val place1 (by rw [cache_len_8]; exact hat1_lt8)
        dsimp only at h1 h2; simp only [hpl_addr, hpl_entry, hpl_live] at h1
        simp only [hpl1_addr, hpl1_entry, hpl1_live] at h2
        omega
      have hcnodup1 : ∀ i j, i < 8 → j < 8 → i ≠ j → ∀ n1 n2,
          s'.nd.cache.val[i]? = some n1 → s'.nd.cache.val[j]? = some n2 →
          n1.address ≠ 0#u128 → n2.address ≠ 0#u128 → n1.address ≠ n2.address := by
        intro i j hi hj hij n1 n2 hn1 hn2 h1nz h2nz
        have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
        rw [hcs, hc_val] at hn1 hn2
        by_cases hi1 : i = at1.val
        · subst hi1; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hat1_lt8)] at hn1; cases hn1
          rw [List.getElem?_set_ne hij] at hn2
          exact Ne.symm (hpl1_addr ▸ hother_ne j hj (Ne.symm hij) n2 hn2)
        · rw [List.getElem?_set_ne (Ne.symm hi1)] at hn1
          by_cases hj1 : j = at1.val
          · subst hj1; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hat1_lt8)] at hn2; cases hn2
            exact hpl1_addr ▸ hother_ne i hi hi1 n1 hn1
          · rw [List.getElem?_set_ne (Ne.symm hj1)] at hn2
            exact inv.cache_nodup i j hi hj hij n1 n2 hn1 hn2 h1nz h2nz
      have hdue' : dueBound s' := by
        obtain ⟨d1, d2, d3, d4⟩ := inv.due_bound
        refine ⟨by rw [hs'_nd, hs'_keep.due]; exact Nat.le_trans hs5_due_s d1,
          fun i hi o ho ht => by rw [hs'_nd] at hi ho; rw [hs'_keep.due]; exact Nat.le_trans hs5_due_s (d2 i hi o ho ht),
          fun n hn hnz => ?_,
          fun r hr hnz => by rw [hs'_nd] at hr; rw [hs'_keep.due]; exact Nat.le_trans hs5_due_s (hr_due1 r hr hnz)⟩
        have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
        have hrt : s'.nd.retrans_ms = s.nd.retrans_ms := by rw [hs'_nd]
        rw [hcs, hc_val] at hn
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
        by_cases hja : j = at1.val
        · subst hja; rw [List.getElem_set_self]
          rw [hs'_keep.due, hrt, hpl1_last]
          exact ⟨hs5_due_dl, hs5_due_ns⟩
        · rw [List.getElem_set_ne (Ne.symm hja)] at hnz ⊢
          obtain ⟨ha, hb⟩ := d3 _ (List.getElem_mem (by simpa using hj)) hnz
          rw [hs'_keep.due, hrt]
          exact ⟨Nat.le_trans hs5_due_s ha, fun hwn => Nat.le_trans hs5_due_s (hb hwn)⟩
      have hinv_m := inv.with_missedDeadline q_ns.nd.missedDeadline (fun h => hmd_ns (by unfold _root_.Link.Calls.missedAt at hm; exact hm.mpr (Or.inl h)))
      have hq_f4 : q_ns.failed4 = q.failed4 :=
        (runs_preserve_failed4 hruns_ns (fun e he _ _ hs => by
          obtain ⟨⟨act, rfl⟩, -⟩ := hsil_ns e he; exact step_nsUnsendable_failed4 hs)).trans
        ((runs_preserve_failed4 hruns_col (fun e he _ _ hs => by
          obtain ⟨a, rfl⟩ := hsil_col e he; exact step_collect_failed4 hs)).trans rfl)
      have harpf := arp_fields_congr (q' := q_ns) inv
        (by rw [hs'_eq, hs5_eq]; dsimp only [s4, s4_pre]; rw [hs3_eq', hs2_eq, hs1_eq])
        hs'_keep.neighbours hs'_keep.now hs'_keep.keep_ms hq_f4 hqns_f.arp
      exact
        { hinv_m with
          medium := hs'_keep.medium.trans inv.medium
          station_hw := by rw [hs'_keep.address]; exact inv.station_hw
          station_mac := by rw [hs'_keep.address]; exact inv.station_mac
          station_timeout := by rw [hs'_keep.keep_ms]; exact inv.station_timeout
          station_broadcasts := by rw [hs'_eq, hs5_eq]; dsimp only [s4, s4_pre]; rw [hs3_eq', hs2_eq, hs1_eq]; exact inv.station_broadcasts
          nb_arp_unresolved_wanted := by rw [hs'_eq, hs5_eq]; dsimp only [s4, s4_pre]; rw [hs3_eq', hs2_eq, hs1_eq]; exact inv.nb_arp_unresolved_wanted
          nb_arp_attempts := harpf.attempts
          nb_arp_waiting := harpf.waiting
          nb_arp_cooldown := harpf.cooldown
          keep_ms_eq := by rw [hs'_keep.keep_ms]; exact inv.keep_ms_eq
          transmits_eq := by rw [hs'_nd]; exact inv.transmits_eq
          dad_one := by rw [hs'_nd]; exact inv.dad_one
          loopback_s := by rw [hs'_nd]; exact inv.loopback_s
          clock_eq := by rw [hqns_f.arp, hs'_keep.now]; exact inv.clock_eq
          addrs4_len := by rw [hs'_keep.addresses_len]; exact inv.addrs4_len
          addrs4_nodup := by rw [hs'_keep.addresses, hs'_keep.addresses_len]; exact inv.addrs4_nodup
          addrs4_eq := by rw [hqns_f.addrs4, hs'_keep.addresses, hs'_keep.addresses_len]; exact inv.addrs4_eq
          nb_nodup := by rw [hs'_keep.neighbours]; exact inv.nb_nodup
          nb_resolved_in_table := by rw [hqns_f.arp, hs'_keep.neighbours, hs'_keep.keep_ms, hs'_keep.now]; exact inv.nb_resolved_in_table
          table_in_nb := by rw [hqns_f.arp, hs'_keep.neighbours, hs'_keep.keep_ms, hs'_keep.now, hs'_keep.unheld_since]; exact inv.table_in_nb
          table_pro := by rw [hqns_f.arp, hs'_keep.now]; exact inv.table_pro
          table_nodup := by rw [hqns_f.arp]; exact inv.table_nodup
          asked_bound := by rw [hqns_f.arp, hs'_keep.neighbours, hs'_keep.now]; exact inv.asked_bound
          asked_spacing := by rw [hqns_f.arp]; exact inv.asked_spacing
          nb_asked_le := by rw [hs'_keep.neighbours, hs'_keep.now]; exact inv.nb_asked_le
          unheld_le := by rw [hqns_f.arp, hs'_keep.now, hs'_keep.unheld_since]; exact inv.unheld_le
          arp_due_bound := by rw [hs'_keep.addresses_len, hs'_keep.neighbours, hs'_keep.keep_ms, hs'_keep.unheld_since, hs'_keep.arp_due]; exact inv.arp_due_bound
          nb_want_unicast := by rw [hs'_keep.neighbours]; exact inv.nb_want_unicast
          owed_start_lt := hs'_ost
          owed_len_le := hs'_olen.1
          owed_arp_rel := hs'_arp
          owed_nd_rel := hs'_nd_rel
          owed_up_start_lt := by rw [hs'_keep.owed_up_start]; exact hs2_ust
          owed_up_len_le := by rw [hs'_keep.owed_up_len]; exact hs2_ulen
          owed_up_eq := by rw [hqns_f.owed_up, hs'_keep.owed_up, hs'_keep.owed_up_start, hs'_keep.owed_up_len]; exact hs2_upeq
          ipv6_enabled := hqns_f.ipv6_enabled
          own_len_le := by rw [hs'_nd]; exact inv.own_len_le
          own_nonzero := by rw [hs'_nd]; exact inv.own_nonzero
          own_nodup := by rw [hs'_nd]; exact inv.own_nodup
          own_eq := by rw [hqns_f.own, hs'_nd]; exact inv.own_eq
          dups_mem := by rw [hqns_f.dups, hs'_nd]; exact inv.dups_mem
          dups_false := by rw [hqns_f.dups]; exact inv.dups_false
          own_dad_inv := by rw [hqns_f.started, hqns_f.dad_times, hs'_nd, hs'_keep.now]; exact inv.own_dad_inv
          own_refused_inv := by
            have hdr : q_ns.nd.dadRefused = q.nd.dadRefused :=
              (runs_preserve_dadRefused hruns_ns (fun e he _ _ hs => by
                obtain ⟨⟨act, rfl⟩, -⟩ := hsil_ns e he; exact step_nsUnsendable_dadRefused hs)).trans
              ((runs_preserve_dadRefused hruns_col (fun e he _ _ hs => by
                obtain ⟨a, rfl⟩ := hsil_col e he; exact step_collect_dadRefused hs)).trans rfl)
            rw [hdr, hqns_f.started]; (try rw [hs'_nd]); (try rw [hs'_keep.now])
            exact inv.own_refused_inv
          active_count_lt := hact_lt1
          cache_nodup := hcnodup1
          cache_failed := by
            have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
            rw [hcs, hc_val]
            refine cacheFailed_set _ _ _ inv.cache_failed (fun _ hf => ?_)
            rw [hpl1_live] at hf; cases hf
          nd_cooldown := by
            have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
            have hclock : s'.now = s.now := hs'_keep.now
            rw [hcs, hc_val, hclock]
            have hmodel : q_ns.nd.failedUntil = q_base.nd.failedUntil :=
              (runs_preserve_field (fun state => state.nd.failedUntil) hruns_ns (fun e he _ _ hs => by
                obtain ⟨⟨act, rfl⟩, -⟩ := hsil_ns e he
                replace hs := LinkStep.nsUnsendable_iff.mp hs
                obtain ⟨m', hs⟩ := hs
                obtain rfl := hs.next
                rfl)).trans
              (runs_preserve_field (fun state => state.nd.failedUntil) hruns_col (fun e he _ _ hs => by
                obtain ⟨a, rfl⟩ := hsil_col e he
                replace hs := LinkStep.collect_iff.mp hs
                obtain ⟨en', m', hs⟩ := hs
                obtain rfl := hs.next
                rfl))
            obtain ⟨old, hold, hvictim⟩ := hprevious
            cases hobs : observed
            · refine inv.nd_cooldown.writeWithoutFailure hold ?_ (by simp [hpl1_live]) ?_
              · intro valid failed
                by_cases same : old.address = address
                · exact hquiet hobs old (List.mem_of_getElem? hold) same failed
                · rw [hvictim valid same] at failed
                  cases failed
              · rw [hmodel]
                funext a
                simp [q_base, apply6QBase, hobs, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
            · refine NdCooldownInv.update (key := address) (expiry := none) inv.nd_cooldown hold
                ?_ ?_ (by simp [hpl1_live]) ?_ (by simp [hpl1_live])
              · intro i row hrow same
                obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp hrow
                by_contra distinct
                exact hother_ne i (by simpa [cache_len_8] using hi) distinct row hrow same
              · intro valid distinct failed
                rw [hvictim valid distinct] at failed
                cases failed
              · intro a
                rw [hmodel]
                simpa [q_base, hobs] using apply6QBase_failedUntil s q address (some en) actions confirmed m observed a
          cache_nonmcast := by
            intro n hn hnz
            have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
            rw [hcs, hc_val] at hn
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
            by_cases hja : j = at1.val
            · subst hja; rw [List.getElem_set_self, hpl1_addr]; exact haddr_nm
            · rw [List.getElem_set_ne (Ne.symm hja)] at hnz ⊢
              exact inv.cache_nonmcast _ (List.getElem_mem (by simpa using hj)) hnz
          cache_eq := by intro a; rw [hs'_nd]; exact hqns_cache_eq a
          cache_fields := by
            intro n hn hnz
            have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
            rw [hcs, hc_val] at hn
            rw [hs'_keep.now]
            have hdl : cacheDeadline s'.nd n = cacheDeadline s.nd n := by unfold cacheDeadline; rw [hs'_nd]
            rw [hdl]; exact hfields1 n hn hnz
          owedNs_perm := by rw [hs'_nd]; dsimp only; rw [hc_val]; exact hns_perm1
          nsTimes_bound := by
            intro a t ht
            rw [hqns_f.ns_times] at ht
            have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
            have hnu : s'.nd.ns_unheld = s3.nd.ns_unheld := by rw [hs'_nd]
            rcases hns_t a t ht with ⟨nb, hnb, hnbz, hnba, l, hnl, htl⟩ | ⟨hnc, u, hu, htu⟩
            · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
              by_cases hja : j = at1.val
              · subst hja; rw [List.getElem_set_self] at hnbz hnba hnl
                left; refine ⟨place1, ?_, hpl1_addr ▸ haddr_nz, by rw [hpl1_addr, ← hpl_addr]; exact hnba, l, hpl1_last ▸ hnl, htl⟩
                rw [hcs, hc_val]
                have hms : (s.nd.cache.val.set at1.val place1)[at1.val]'(by rw [List.length_set, cache_len_8]; exact hat1_lt8) = place1 :=
                  List.getElem_set_self _
                have hmem : (s.nd.cache.val.set at1.val place1)[at1.val]'(by rw [List.length_set, cache_len_8]; exact hat1_lt8) ∈ s.nd.cache.val.set at1.val place1 :=
                  List.getElem_mem _
                rw [hms] at hmem; exact hmem
              · rw [List.getElem_set_ne (Ne.symm hja)] at hnbz hnba hnl
                left; refine ⟨s.nd.cache.val[j]'(by simpa using hj), ?_, hnbz, hnba, l, hnl, htl⟩
                rw [hcs, hc_val]
                have hms : (s.nd.cache.val.set at1.val place1)[j]'(by simpa using hj) = s.nd.cache.val[j]'(by simpa using hj) :=
                  List.getElem_set_ne (Ne.symm hja) _
                exact hms ▸ List.getElem_mem (by simpa using hj)
            · refine Or.inr ⟨fun n hn hnz => ?_, u, hnu.trans hu, htu⟩
              rw [hcs, hc_val] at hn
              rcases mem_set_swap (y := place) hn with rfl | hn'
              · rw [hpl1_addr, ← hpl_addr]; exact hnc place hpl_mem (hpl_addr ▸ haddr_nz)
              · exact hnc n hn' hnz
          ns_unheld_le := by intro u hu; rw [hs'_nd] at hu; rw [hs'_keep.now]; exact hnu_b u hu
          cache_spaced_le_since := by
            intro n hn hnz l hl
            have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
            rw [hcs, hc_val] at hn
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
            by_cases hja : j = at1.val
            · subst hja; rw [List.getElem_set_self, hpl1_last] at hl; rw [List.getElem_set_self]
              have h1 := hpl_spaced l hl
              rcases hpl1_since with hpeq | hsn
              · rw [hpeq]; exact h1
              · rw [hsn]; exact Nat.le_trans h1 hpl_cf.2.1
            · rw [List.getElem_set_ne (Ne.symm hja)] at hnz hl ⊢
              exact inv.cache_spaced_le_since _ (List.getElem_mem (by simpa using hj)) hnz l hl
          retransChangedAt_le := by rw [hqns_f.retrans_changed_at, hs'_keep.now]; exact inv.retransChangedAt_le
          routers_nodup := by rw [hs'_nd]; exact hr_nodup1
          routers_eq := by intro a; rw [hs'_nd, hqns_f.routers]; exact hr_eq1 a
          routers_fields := by rw [hs'_nd, hs'_keep.now]; exact hr_f1
          dests_nodup := by rw [hs'_nd]; exact hd_nodup1
          dests_nonmcast := by rw [hs'_nd]; exact hd_nm1
          dest_next_lt := by rw [hs'_nd]; exact inv.dest_next_lt
          dests_eq := by intro a; rw [hs'_nd, hqns_f.dest]; exact hd_eq1 a
          vars_eq := by rw [hqns_f.vars, hs'_nd]; exact inv.vars_eq
          mtu_bounds := by rw [hs'_nd]; exact inv.mtu_bounds
          retrans_bounds := by rw [hs'_nd]; exact inv.retrans_bounds
          reachable_bounds := by rw [hs'_nd]; exact inv.reachable_bounds
          enabled_eq := by rw [hqns_f.enabled, hs'_nd]; exact inv.enabled_eq
          enabled_inv := by rw [hs'_nd, hs'_keep.now]; exact inv.enabled_inv
          rs_len := by rw [hqns_f.rs, hqns_f.ras, hs'_nd, hs'_keep.now]; exact inv.rs_len
          rs_last := by rw [hqns_f.rs, hs'_nd, hs'_keep.now]; exact inv.rs_last
          rs_solicit_at := by rw [hqns_f.rs, hqns_f.ras, hs'_nd]; exact inv.rs_solicit_at
          due_bound := hdue' }

/-- Core spec for `discovery.Link.apply6` when no address resolution failed:
router removal, cache deletion or insertion/update (with optional `.collect`
eviction), optional `.nsUnsendable` when no assigned address exists, deadline
scheduling, and `resolve_owed_na`. -/
theorem apply6_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (address : U128) (after1 : Option nd.Entry)
    (actions : nd.Actions) (confirmed : discovery.Confirmed)
    (m : Bool) (hm : _root_.Link.Calls.missedAt c q.nd s.now.val m)
    (haddr_nz : address ≠ 0#u128)
    (haddr_nm : address.val / 2 ^ 120 ≠ 0xff)
    (haddr_active : ∀ en, after1 = some en →
      (en.reach = .Incomplete ∨ en.reach = .Delay ∨ en.reach = .Probe) → address ≠ 1#u128)
    (hsol_reach : (actions.solicit = .Multicast → ∃ en, after1 = some en ∧ en.reach = .Incomplete) ∧
      (actions.solicit = .Unicast → ∃ en, after1 = some en ∧ en.reach = .Probe))
    (hinc_sol : ∀ en, after1 = some en → (en.reach = .Incomplete ∨ en.reach = .Probe) →
      (∀ nb ∈ s.nd.cache.val, nb.address = address → nb.failed = true ∨ nb.entry.reach ≠ en.reach) →
      actions.solicit ≠ .Nothing)
    (hnu : actions.queued ≠ .Unreachable)
    (hactive_bound : ∀ en, after1 = some en →
      (en.reach = .Incomplete ∨ en.reach = .Delay ∨ en.reach = .Probe) →
      (∀ nb ∈ s.nd.cache.val, nb.address = address →
        nb.failed = true ∨ nb.entry.reach = .Reachable ∨ nb.entry.reach = .Stale) →
      activeCount s.nd.cache.val + 1 < 8)
    (hresolicit_ok : actions.solicit ≠ .Nothing →
      ∀ nb ∈ s.nd.cache.val, nb.address = address → after1.any (fun e => decide (e.reach = nb.entry.reach)) = true →
        nb.want_ns = .Nothing ∧ nb.sent.val < 3)
    (hvictim : ∀ en, after1 = some en →
      (∀ nb ∈ s.nd.cache.val, nb.address ≠ address) →
      ∃ nb ∈ s.nd.cache.val, nb.address = 0#u128 ∨
        ((nb.entry.reach = .Stale ∨ nb.entry.reach = .Reachable) ∧ nb.want_ns = .Nothing))
    (observed : Bool)
    (hquiet : observed = false → ∀ row ∈ s.nd.cache.val, row.address = address →
      row.failed = true → row.deadline.val ≤ s.now.val) :
    let q_base := apply6QBase s q address after1 actions confirmed m observed
    ∃ s' es q',
      discovery.Link.apply6 Mem s s.now address after1 actions confirmed = ok s' ∧
      s' = { s with
        nd := { s.nd with
          cache := s'.nd.cache, routers := s'.nd.routers, dests := s'.nd.dests,
          generation := s'.nd.generation, ns_unheld := s'.nd.ns_unheld }
        owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len
        owed_up := s'.owed_up, owed_up_len := s'.owed_up_len
        due := s'.due } ∧
      Apply6Post s address after1 actions s' ∧
      Machines.Rfc.Runs (fun x => x = q_base) (_root_.Link.Calls.Step c) es q' ∧
      (∀ e ∈ es, SilentAt c s.now.val e ∧
        ((∃ a, e = .collect s.now.val a) ∨
         ((∃ act, e = .nsUnsendable s.now.val (ip6Of address) act) ∧
           ¬ ∃ a, q.nd.assigned a = true))) ∧
      StateInv c s' q' := by
  obtain ⟨h12⟩ := apply6_step12 inv address after1 actions confirmed m hm haddr_nz haddr_nm hnu
  cases after1 with
  | none => exact apply6_none_branch inv address actions confirmed m hm haddr_nz hsol_reach h12 observed hquiet
  | some en =>
    by_cases hfresh : h12.at0 = 8#usize
    · obtain ⟨v, victim_post⟩ := victim_spec s.nd
      have hv := victim_post.run
      have hv_le := victim_post.idx_le
      have hv_lt := victim_post.found
      have hv_full := victim_post.full
      by_cases hv8 : v.val < 8
      · obtain ⟨hpre⟩ := apply6_some_fresh_pre inv address en actions confirmed m observed haddr_nz
          haddr_active hsol_reach hinc_sol hactive_bound h12 hfresh
          (fun v' hv' => by rw [hv, ok.injEq] at hv'; subst hv'; exact hv8)
        exact apply6_finish inv address en actions confirmed m observed hm haddr_nz haddr_nm h12 hpre hquiet
      · exfalso
        have h08 : h12.at0.val = 8 := by rw [hfresh]; rfl
        have hnot_mem : ∀ nb ∈ s.nd.cache.val, nb.address ≠ address := by
          intro nb hnb; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
          exact h12.hat0_ne j (by rw [cache_len_8] at hj; omega) _ (List.getElem?_eq_getElem hj)
        obtain ⟨nb, hnb, hfree⟩ := hvictim en rfl hnot_mem
        obtain ⟨hnz, hno⟩ := hv_full (by omega) nb hnb
        rcases hfree with h0 | h1
        · exact hnz h0
        · exact hno h1
    · obtain ⟨hpre⟩ := apply6_some_update_pre inv address en actions confirmed m observed haddr_nz
        haddr_active hsol_reach hinc_sol hactive_bound hresolicit_ok h12 hfresh
      exact apply6_finish inv address en actions confirmed m observed hm haddr_nz haddr_nm h12 hpre hquiet

/-! ## Part 4B: `resolve6_now`, `resolve6`, `pull_owed`, `pull`, and `prune_owed` -/

/-- Shared helper for the cache-miss insertion path of `discovery.Link.resolve6_now`. -/
private theorem resolve6_insert_helper {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (address : U128)
    (haddr_nz : address ≠ 0#u128) (haddr_ne1 : address ≠ 1#u128)
    (haddr_nm : address.val / 2 ^ 120 ≠ 0xff)
    (hno_cache_s : ∀ nb ∈ s.nd.cache.val, nb.address ≠ address)
    (hact : activeCount s.nd.cache.val + 1 < 8) :
    ∃ s' es q',
      (do
        let i4 ← nd.Nd.victim Mem s.nd
        if i4 = 8#usize then ok s
        else do
          let b1 ← nd.Nd.is_router Mem s.nd address
          let router ← if b1 then ok nd.IsRouter.Yes else ok nd.IsRouter.No
          let (after1, actions) ← nd.nud_step none (nd.Event.Send router)
          discovery.Link.apply6 Mem s s.now address after1 actions discovery.Confirmed.No) = ok s' ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      (∀ e ∈ es, SilentAt c s.now.val e) ∧
      s'.now = s.now ∧
      s'.nd.own = s.nd.own ∧ s'.nd.own_len = s.nd.own_len ∧
      s'.nd.retrans_ms = s.nd.retrans_ms ∧
      s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len ∧
      (∀ nb' ∈ s'.nd.cache.val, nb'.address ≠ 0#u128 → nb'.address ≠ address → nb' ∈ s.nd.cache.val) ∧
      (∀ nb' ∈ s'.nd.cache.val, nb'.address = address →
        nb'.entry.reach = .Incomplete ∧ nb'.since = s.now ∧
        ((∃ i < s.nd.own_len.val, ∃ o, s.nd.own.val[i]? = some o ∧ o.state = .Assigned) →
          nb'.want_ns = .Multicast)) ∧
      (∀ r ∈ s'.nd.routers.val, r.address ≠ 0#u128 →
        ∃ r0 ∈ s.nd.routers.val, r0.address ≠ 0#u128 ∧ r0.since.val + r0.lifetime_ms.val = r.since.val + r.lifetime_ms.val) ∧
      (s'.addresses_len = s.addresses_len ∧ s'.neighbours = s.neighbours ∧
       s'.unheld_since = s.unheld_since ∧ s'.keep_ms = s.keep_ms ∧ s'.arp_due = s.arp_due ∧
       s'.due.val ≤ s.due.val ∧ s'.due.val < U64.max ∧
       RsFieldsUnchangedOrCleared s s' ∧
       s' = { s with nd := { s.nd with cache := s'.nd.cache, ns_unheld := s'.nd.ns_unheld }, due := s'.due } ∧
       ((∃ a, q.nd.assigned a = true) → ∀ e ∈ es, (∃ a, e = .collect s.now.val a) ∨ e = .resolve s.now.val (ip6Of address))) ∧
      StateInv c s' q' := by
  obtain ⟨v, victim_post⟩ := victim_spec s.nd
  have hv_exec := victim_post.run
  have hv_le := victim_post.idx_le
  have hv_spec := victim_post.found
  have hv_full := victim_post.full
  let b1 : Bool := (q.nd.routers (ip6Of address)).isSome
  have hb1_exec : nd.Nd.is_router Mem s.nd address = ok b1 := is_router_iff inv address
  let router : nd.IsRouter := if b1 then .Yes else .No
  let after1 : Option nd.Entry := some { reach := .Incomplete, link := nd.NO_NEIGHBOUR6.entry.link, router := router }
  let acts : nd.Actions := { nd.NO_ACTIONS with solicit := .Multicast }
  have hnud : nd.nud_step none (nd.Event.Send router) = ok (after1, acts) := by
    dsimp only [after1, acts]
    unfold nd.nud_step nd.soliciting
    simp [nd.NO_NEIGHBOUR6, nd.NO_ACTIONS, Std.bind_ok]
  have hnone : q.nd.cache (ip6Of address) = none := cache_none_of_absent inv address hno_cache_s
  by_cases hv_lt : v.val < 8
  swap
  · -- Every place is taken by an active or failed row: the call keeps `s`.
    have hv8 : v = 8#usize := UScalar.eq_of_val_eq (by have := hv_le; simp; omega)
    have hdue : s.due.val < U64.max := by
      by_contra hge
      have hall : ∀ nb ∈ s.nd.cache.val, (nb.address != 0#u128 && !nb.failed && match nb.entry.reach with
          | .Incomplete | .Delay | .Probe => true | _ => false) = true := by
        intro nb hnb
        obtain ⟨hnz, hno⟩ := hv_full (by omega) nb hnb
        cases hfl : nb.failed
        · have hcf := inv.cache_fields nb hnb hnz
          cases hrc : nb.entry.reach <;> simp only [hnz, hfl, hrc, bne_iff_ne, ne_eq, not_false_eq_true,
            Bool.not_false, Bool.true_and, Bool.and_true, decide_true]
          all_goals first
            | rfl
            | (exfalso; apply hno; refine ⟨by simp [hrc], ?_⟩
               by_contra hw
               rcases (hcf.2.2.2.2.2.2.1 hw).2 with h | h <;> rw [hrc] at h <;> cases h)
        · have hdl := (inv.cache_failed nb hnb hnz hfl).2.2
          have hdb := (inv.due_bound.2.2.1 nb hnb hnz).1
          have := u64_max_nat
          omega
      have hcount : activeCount s.nd.cache.val = 8 := by
        have h8 : activeCount s.nd.cache.val = s.nd.cache.val.length := by
          unfold activeCount; exact List.countP_eq_length.mpr hall
        rw [h8, cache_len_8]
      omega
    refine ⟨s, [], q, by rw [hv_exec, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true hv8)], .nil rfl, by simp, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, fun nb hnb _ _ => hnb, fun nb hnb ha => absurd ha (hno_cache_s nb hnb),
      fun r hr hnz => ⟨r, hr, hnz, rfl⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, le_refl _, hdue, rsFieldsUnchangedOrCleared_refl s, rfl,
        fun _ e he => by cases he⟩, inv⟩
  have hv_ne8 : v ≠ 8#usize := fun h => by rw [h] at hv_lt; exact absurd hv_lt (by decide)
  obtain ⟨nbv, hnbv, hkind⟩ := hv_spec hv_lt
  obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
  have hstep_res : _root_.Link.Calls.Step c q (.resolve s.now.val (ip6Of address))
      (apply6QBase s q address after1 acts discovery.Confirmed.No m) := by
    refine LinkStep.resolve_iff.mpr ⟨m, { clock_le := by rw [inv.clock_eq], ethernet := inv.bareIp_false, ipv6_on := inv.ipv6_enabled, uncached := hnone, not_cooling := ?_, specified := Bool.eq_false_iff.mpr (fun h => haddr_nz ((isUnspecified_ip6Of_iff address).mp h)), not_loopback := Bool.eq_false_iff.mpr (fun h => haddr_ne1 ((isLoopback_ip6Of_iff address).mp h)), not_multicast := isMulticast_ip6Of_false address haddr_nm, missed := hm, next := ?_ }⟩
    · intro cooling
      obtain ⟨row, member, same, _, _⟩ := (inv.nd_coolingDown_iff address haddr_nz).mp cooling
      exact hno_cache_s row member same
    dsimp only [apply6QBase, readConfirmed]
    rw [state_at_self q s.now.val inv.clock_eq]
    have hnud_r : _root_.Link.Nd.Host.nudStep none (.send (q.nd.routers (ip6Of address)).isSome) =
        (after1.map readEntry, readActions acts) := by
      dsimp only [after1, acts, router]
      change _root_.Link.Nd.Host.nudStep none (.send b1) = _
      cases b1 <;> simp [readEntry, readReach, readActions, nd.NO_ACTIONS, _root_.Link.Nd.Host.nudStep]
    rw [hnud_r]; simp only [Bool.false_and]
    have hcap_none : (if acts.queued = .Unreachable then some 32 else none) = none := by
      simp [acts, nd.NO_ACTIONS]
    rw [hcap_none]
    have hsince_eq : (fun x => if x = ip6Of address ∧ acts.solicit ≠ .Nothing then s.now.val
        else ((q.nd.setEntry s.now.val (ip6Of address) (after1.map readEntry) false).act (ip6Of address) (readActions acts)).since x) =
        ((q.nd.setEntry s.now.val (ip6Of address) (after1.map readEntry) false).act (ip6Of address) (readActions acts)).since := by
      funext x; split_ifs with hx
      · rw [hx.1]; simp [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hnone, after1]
      · rfl
    simp only [hsince_eq, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨s', es, q', happly, hs'_eq, hpost, hruns, hsil, hinv'⟩ :=
    apply6_spec inv address after1 acts discovery.Confirmed.No m hm
      haddr_nz haddr_nm
      (fun _ _ _ => haddr_ne1)
      ⟨fun _ => ⟨_, rfl, rfl⟩, by simp [acts]⟩
      (fun _ _ _ _ => by simp [acts])
      (by simp [acts, nd.NO_ACTIONS])
      (fun _ _ _ _ => hact)
      (fun _ nb hnb hna _ => absurd hna (hno_cache_s nb hnb))
      (fun _ _ _ => ⟨nbv, List.mem_of_getElem? hnbv, hkind⟩) false
      (fun _ row member same => (hno_cache_s row member same).elim)
  have hexec : (do
      let i4 ← nd.Nd.victim Mem s.nd
      if i4 = 8#usize then ok s
      else do
        let b1_ ← nd.Nd.is_router Mem s.nd address
        let router_ ← if b1_ then ok nd.IsRouter.Yes else ok nd.IsRouter.No
        let (after1_, actions_) ← nd.nud_step none (nd.Event.Send router_)
        discovery.Link.apply6 Mem s s.now address after1_ actions_ discovery.Confirmed.No) = ok s' := by
    rw [hv_exec, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hv_ne8), hb1_exec, Std.bind_ok]
    have hr_bind : (if b1 then ok nd.IsRouter.Yes else ok nd.IsRouter.No) = ok router := by
      dsimp only [router]; cases b1 <;> rfl
    rw [hr_bind, Std.bind_ok, hnud, Std.bind_ok]; exact happly
  have howed := hpost.owed_unchanged (by simp [acts, nd.NO_ACTIONS]) (fun en ha => by simp [after1] at ha; subst ha; rfl)
  have hdue_lt_max : s'.due.val < U64.max := by
    obtain ⟨nb', hnb'_mem, hnb'_addr⟩ := hpost.target_cache_exists _ rfl
    have hnb'_nz : nb'.address ≠ 0#u128 := hnb'_addr ▸ haddr_nz
    obtain ⟨_, ha1, hnb'_en, _, _⟩ := hpost.target_cache_entry nb' hnb'_mem hnb'_addr
    simp only [after1, Option.some.injEq] at ha1; subst ha1
    have hnb'_cf := hinv'.cache_fields nb' hnb'_mem hnb'_nz
    have hdb := hinv'.due_bound.2.2.1 nb' hnb'_mem hnb'_nz
    by_cases hfl' : nb'.failed = true
    · have := (hinv'.cache_failed nb' hnb'_mem hnb'_nz hfl').2.2
      have := hdb.1; have := u64_max_nat; omega
    have hlive' : nb'.failed = false := by simpa using hfl'
    cases hwn : nb'.want_ns with
    | Nothing =>
      have hdl := hnb'_cf.2.2.2.2.2.2.2.2.1 hlive'
      unfold cacheDeadline at hdl
      rw [hnb'_en, hwn] at hdl; dsimp only at hdl
      have hact_le : activeAt (nb'.since.val + s'.nd.retrans_ms.val) ≤ U64.max - 1 := Nat.min_le_right _ _
      have := hdb.1; have := u64_max_nat; omega
    | Multicast | Unicast =>
      have hdb2 := hdb.2 (by simp [hwn])
      have hact_le : activeAt (whenReady nb'.ns_spaced_from s'.nd.retrans_ms.val) ≤ U64.max - 1 :=
        Nat.min_le_right _ _
      have := u64_max_nat; omega
  have hno_mut := hpost.routers_kept (by simp [acts, nd.NO_ACTIONS]) (by simp [acts, nd.NO_ACTIONS])
  have hs'_struct : s' = { s with nd := { s.nd with cache := s'.nd.cache, ns_unheld := s'.nd.ns_unheld }, due := s'.due } := by
    conv_lhs => rw [hs'_eq]
    rw [howed.1, howed.2.1, howed.2.2, hno_mut.1, hno_mut.2.1, hno_mut.2.2.1, hno_mut.2.2.2.1, hno_mut.2.2.2.2]
  refine ⟨s', .resolve s.now.val (ip6Of address) :: es, q', hexec,
    runs_append (runs_single_step hstep_res) hruns,
    fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ ⟨rfl, rfl, rfl, rfl, Or.inr rfl⟩) (fun h => (hsil e h).1),
    by rw [hs'_eq], by rw [hs'_eq], by rw [hs'_eq], by rw [hs'_eq],
    howed.1, howed.2.1, howed.2.2, hpost.other_cache_mem, ?_, hpost.routers_preserved,
    ⟨by rw [hs'_eq], by rw [hs'_eq], by rw [hs'_eq], by rw [hs'_eq], by rw [hs'_eq],
      hpost.due_le, hdue_lt_max,
      ⟨by rw [hs'_eq], by rw [hs'_eq], by rw [hs'_eq], by rw [hs'_eq], Or.inl (by rw [hs'_eq])⟩,
      hs'_struct,
      fun hass e he => (List.mem_cons.mp he).elim (fun h => Or.inr h) fun h =>
        (hsil e h).2.elim Or.inl (fun ⟨_, hna⟩ => absurd hass hna)⟩, hinv'⟩
  intro nb' hnb' hna
  obtain ⟨en, ha1, hen, hcases, hwant⟩ := hpost.target_cache_entry nb' hnb' hna
  simp only [after1, Option.some.injEq] at ha1; subst ha1
  have hsn : nb'.since = s.now := by
    rcases hcases with ⟨nb, hnb_s, hnb_a, _⟩ | hsn
    · exact absurd hnb_a (hno_cache_s nb hnb_s)
    · exact hsn
  exact ⟨by rw [hen], hsn, fun hass => hwant hass (by simp [acts])⟩

/-- What `resolve6_now_spec_full` gives about `s'`, `es`, `q'`. -/
structure Resolve6NowSpecFullPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (address : U128) (s' : ArrayLink) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  run : discovery.Link.resolve6_now Mem s s.now address = ok s'
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q'
  silent : (∀ e ∈ es, SilentAt c s.now.val e)
  now_eq : s'.now = s.now
  owed_eq : s'.owed = s.owed
  owed_start_eq : s'.owed_start = s.owed_start
  owed_len_eq : s'.owed_len = s.owed_len
  cache_incomplete : (q.nd.cache (ip6Of address) = none → (q'.nd.cache (ip6Of address)).all (·.reach == .incomplete) = true)
  fields_kept : (s'.addresses_len = s.addresses_len ∧ s'.neighbours = s.neighbours ∧
      s'.unheld_since = s.unheld_since ∧ s'.keep_ms = s.keep_ms ∧ s'.arp_due = s.arp_due ∧
      s'.nd.own = s.nd.own ∧ s'.nd.own_len = s.nd.own_len ∧
      RsFieldsUnchangedOrCleared s s' ∧
      s'.due.val ≤ s.due.val ∧
       (s'.due = core.num.U64.MAX →
         s' = s ∧
         (s'.owed_up_len = 0#usize →
           address ≠ 0#u128 → address ≠ 1#u128 → address.val / 2 ^ 120 ≠ 0xff →
           (∃ o ∈ s.nd.own.val.take s.nd.own_len.val, o.state = .Assigned) →
           ∃ n ∈ s.nd.cache.val, n.address ≠ 0#u128 ∧ n.address = address)) ∧
       s' = { s with nd := { s.nd with cache := s'.nd.cache, ns_unheld := s'.nd.ns_unheld }, due := s'.due } ∧
       ((∃ a, q.nd.assigned a = true) → ∀ e ∈ es, (∃ a, e = .collect s.now.val a) ∨ e = .resolve s.now.val (ip6Of address)))
  inv : StateInv c s' q'
  fresh : (∀ nb ∈ s'.nd.cache.val, nb.address ≠ 0#u128 → nb ∈ s.nd.cache.val ∨ nb.since = s.now)

/-- Full spec for `discovery.Link.resolve6_now`: resolves `address` at `s.now` without re-entering
`timers` (so `s.owed`, `s.owed_start`, `s.owed_len` are untouched), optionally collecting a stale
entry and starting resolution (`.collect` + `.resolve` + `apply6`), or starting resolution on a
cache miss when an assigned address and active slot exist. -/
theorem resolve6_now_spec_full {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (address : U128) :
    ∃ s' es q', Resolve6NowSpecFullPost c s q address s' es q' := by
  have hmcast := (is_multicast_spec address).1
  by_cases hskip : address = 0#u128 ∨ address = 1#u128 ∨ address.val / 2 ^ 120 = 0xff
  · have hcond : (((decide (address = 0#u128) || decide (address = 1#u128)) || decide (address.val / 2 ^ 120 = 0xff))) = true := by
      rcases hskip with h | h | h
      · simp only [h, decide_true, Bool.true_or]
      · simp only [h, decide_true, Bool.or_true, Bool.true_or]
      · have hd : decide (address.val / 2 ^ 120 = 0xff) = true := decide_eq_true h
        simp only [hd, Bool.or_true]
    refine ⟨s, [], q, { run := ?_,
                        runs := .nil rfl,
                        silent := by simp,
                        now_eq := rfl,
                        owed_eq := rfl,
                        owed_start_eq := rfl,
                        owed_len_eq := rfl,
                        cache_incomplete := fun h => by rw [h]; rfl,
                        fields_kept := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rsFieldsUnchangedOrCleared_refl s, le_refl _, fun _ => ⟨rfl, fun _ h0 h1 hm _ => by
                            rcases hskip with h | h | h
                            · exact absurd h h0
                            · exact absurd h h1
                            · exact absurd h hm⟩, rfl, by simp⟩,
                        inv := inv,
                        fresh := fun _ h _ => Or.inl h }⟩
    unfold discovery.Link.resolve6_now; rw [hmcast, Std.bind_ok]; simp only [hcond, ↓reduceIte]
  · push Not at hskip
    obtain ⟨haddr_nz, haddr_ne1, haddr_nm⟩ := hskip
    have hcond_f : (((decide (address = 0#u128) || decide (address = 1#u128)) || decide (address.val / 2 ^ 120 = 0xff))) = false := by
      have hd0 : decide (address = 0#u128) = false := decide_eq_false haddr_nz
      have hd1 : decide (address = 1#u128) = false := decide_eq_false haddr_ne1
      have hdm : decide (address.val / 2 ^ 120 = 0xff) = false := decide_eq_false haddr_nm
      simp only [hd0, hd1, hdm, Bool.or_self]
    let s1 : ArrayLink := s
    let q1 : _root_.Link.Calls.State := q
    have hinv1 : StateInv c s1 q1 := inv
    have hs1_now : s1.now = s.now := rfl
    obtain ⟨pl, place_post⟩ := place_spec s1.nd address
    have hpl := place_post.run
    have hpl_le := place_post.idx_le
    have hpl_lt := place_post.found
    have hpl_ne := place_post.no_dup
    by_cases hpl8 : pl < 8#usize
    · have hpl8_nat : pl.val < 8 := hpl8
      obtain ⟨en0, hen0, hen0v⟩ := LinkStationSend.ok_of_spec
        (Slice.index_usize_spec s1.nd.cache.to_slice pl (by simp [Slice.length, Array.val_to_slice, cache_len_8]; omega))
      obtain ⟨_, nb_p, hnb_p_get, hnb_p_addr⟩ := hpl_lt hpl8_nat
      have hen0_eq : en0 = nb_p := by
        have h := List.getElem?_eq_getElem (by rw [cache_len_8]; exact hpl8_nat : pl.val < s1.nd.cache.val.length)
        rw [hnb_p_get] at h; simp only [Array.val_to_slice] at hen0v; rw [hen0v]; exact Option.some.inj h.symm
      rw [hen0_eq] at hen0
      obtain ⟨ac, hac, hac_v⟩ := active_count_spec s1.nd
      have hac_lt8 : ac.val < 8 := by rw [hac_v.1]; exact hinv1.active_count_lt
      obtain ⟨ac1, hac1, hac1_v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := ac) (y := 1#usize) (usize_add1_bound (by omega)))
      have hac1_val : ac1.val = ac.val + 1 := by simpa using hac1_v
      by_cases hcol_cond : nb_p.entry.reach = .Stale ∧ s1.due = core.num.U64.MAX ∧ s1.owed_up_len = 0#usize ∧ ac1 < 8#usize
      · obtain ⟨hrc_st, hdue_max, hup0, hac1_lt8⟩ := hcol_cond
        have hac1_lt8_nat : ac1.val < 8 := hac1_lt8
        have hnb_mem : nb_p ∈ s1.nd.cache.val := List.mem_of_getElem? hnb_p_get
        have credit : Link.has_resolution_credit Mem s1 true = ok true := by
          have available := pending_nd_count_lt_of_available_slot hnb_mem
            (by simp [isPendingNd, hrc_st])
          have arp := pending_arp_count_le s1
          rw [has_resolution_credit_spec s1 true hinv1.owed_up_len_le, ok.injEq, decide_eq_true_eq]
          refine ⟨Or.inl rfl, by omega, ?_⟩
          rw [hup0]
          change 0 + pendingArpCount s1 + pendingNdCount s1 < 32
          omega
        have hnb_nz : nb_p.address ≠ 0#u128 := hnb_p_addr ▸ haddr_nz
        have hnb_cf := hinv1.cache_fields nb_p hnb_mem hnb_nz
        have hnb_wn : nb_p.want_ns = .Nothing := by
          by_contra hne; have h := (hnb_cf.2.2.2.2.2.2.1 hne).2; rw [hrc_st] at h; rcases h with h | h <;> cases h
        have hnb_el : s1.nd.cache.val[pl.val]'(by rw [cache_len_8]; exact hpl8_nat) = nb_p := by
          have h := List.getElem?_eq_getElem (by rw [cache_len_8]; exact hpl8_nat : pl.val < s1.nd.cache.val.length)
          rw [hnb_p_get] at h; exact Option.some.inj h.symm
        let s2 : ArrayLink := { s1 with nd := { s1.nd with ns_unheld := whenMax s1.nd.ns_unheld nb_p.ns_spaced_from } }
        have hs2_note : discovery.Link.note_ns_evicted Mem s1 nb_p.ns_spaced_from = ok s2 := note_ns_evicted_spec s1 nb_p.ns_spaced_from
        have hs2_eq : s2 = { s1 with nd := { s1.nd with ns_unheld := whenMax s1.nd.ns_unheld nb_p.ns_spaced_from } } := rfl
        obtain ⟨sl2, hsl2, hsl2v⟩ := LinkStationSend.ok_of_spec
          (Slice.update_spec s2.nd.cache.to_slice pl nd.NO_NEIGHBOUR6 (by simp [Slice.length, Array.val_to_slice, cache_len_8]; omega))
        let c_arr : Std.Array nd.Neighbour6 8#usize := arrayMutBack s2.nd.cache sl2
        have hc_val : c_arr.val = s1.nd.cache.val.set pl.val nd.NO_NEIGHBOUR6 := by
          have hb : sl2.val = s1.nd.cache.val.set pl.val nd.NO_NEIGHBOUR6 := by
            rw [hsl2v, slice_set_val, Array.val_to_slice]
          exact (arrayMutBack_val s2.nd.cache sl2 (by rw [hb, List.length_set, cache_len_8]; rfl)).trans hb
        let s_col : ArrayLink := { s2 with nd := { s2.nd with cache := c_arr } }
        have hscol_eq : s_col = { s1 with nd := { s1.nd with cache := c_arr, ns_unheld := whenMax s1.nd.ns_unheld nb_p.ns_spaced_from } } := rfl
        -- Emit silent `Step.collect` for `nb_p`
        obtain ⟨m_c, hm_c⟩ := _root_.Link.Calls.exists_missedAt c q1.nd s1.now.val
        let q_col : _root_.Link.Calls.State :=
          { q1 with nd := { q1.nd.setEntry s1.now.val (ip6Of address) none false with missedDeadline := m_c } }
        have hq1_cache_a : q1.nd.cache (ip6Of address) = some (readEntry nb_p.entry) := by
          rw [hinv1.cache_eq]
          have hcf := cache_find_iff_place s1.nd address pl hpl_le (fun h => absurd h haddr_nz) hpl_lt hpl_ne
          rw [ite_eq_left hpl8_nat, hnb_p_get] at hcf; rw [hcf]
          simp [live_of_not_incomplete hinv1 (List.mem_of_getElem? hnb_p_get) (hnb_p_addr ▸ haddr_nz)
            (by rw [hrc_st]; decide)]
        have hstep_col : _root_.Link.Calls.Step c q1 (.collect s1.now.val (ip6Of address)) q_col := by
          refine LinkStep.collect_iff.mpr ⟨readEntry nb_p.entry, m_c, { clock_le := by rw [hinv1.clock_eq], cache_eq := hq1_cache_a, collectable := Or.inl (by simp [readEntry, readReach, hrc_st]), missed := hm_c, next := ?_ }⟩
          dsimp only [q_col]; rw [state_at_self q1 s1.now.val hinv1.clock_eq]
        have hact_col : activeCount c_arr.val = activeCount s1.nd.cache.val := by
          rw [hc_val]
          have h1 := activeCount_set s1.nd.cache.val pl.val nd.NO_NEIGHBOUR6 (by rw [cache_len_8]; exact hpl8_nat)
          rw [hnb_el] at h1
          have hno : (nd.NO_NEIGHBOUR6.address != 0#u128 && !nd.NO_NEIGHBOUR6.failed && match nd.NO_NEIGHBOUR6.entry.reach with
              | .Incomplete | .Delay | .Probe => true | _ => false) = false := by simp [nd.NO_NEIGHBOUR6]
          have hnb_inact : (nb_p.address != 0#u128 && !nb_p.failed && match nb_p.entry.reach with
              | .Incomplete | .Delay | .Probe => true | _ => false) = false := by simp [hrc_st]
          simp only [hno, hnb_inact, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h1
          exact h1
        have hcol_cache_eq : ∀ a, q_col.nd.cache a =
            (c_arr.val.find? (fun x => x.address != 0#u128 && decide (ip6Of x.address = a))).bind (fun x => if x.failed then none else some (readEntry x.entry)) := by
          intro a; rw [hc_val]
          rw [cache_find?_set_other s1.nd.cache.val pl.val nd.NO_NEIGHBOUR6 (by rw [cache_len_8]; exact hpl8_nat)
            (fun i j hi hj hij x y hx hy h1 h2 => hinv1.cache_nodup i j (by rw [cache_len_8] at hi; exact hi) (by rw [cache_len_8] at hj; exact hj) hij x y hx hy h1 h2)
            (fun h => by simp [nd.NO_NEIGHBOUR6] at h) a, hnb_el, hnb_p_addr]
          have hno0 : nd.NO_NEIGHBOUR6.address = 0#u128 := by simp [nd.NO_NEIGHBOUR6]
          rw [hno0]; simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, haddr_nz, true_and]
          by_cases ha : a = ip6Of address
          · subst ha; simp [q_col, _root_.Link.Calls.NdState.setEntry]
          · simp [q_col, _root_.Link.Calls.NdState.setEntry, ha, hinv1.cache_eq a]
        have hinv_col : StateInv c s_col q_col := by
          have hinv_m := hinv1.with_missedDeadline m_c (fun h => hm_c.mpr (Or.inl h))
          exact
            { hinv_m with
              medium := by rw [hscol_eq]; exact hinv1.medium
              station_hw := by rw [hscol_eq]; exact hinv1.station_hw
              station_mac := by rw [hscol_eq]; exact hinv1.station_mac
              station_timeout := by rw [hscol_eq]; exact hinv1.station_timeout
              station_broadcasts := by rw [hscol_eq]; exact hinv1.station_broadcasts
              nb_arp_unresolved_wanted := by rw [hscol_eq]; exact hinv1.nb_arp_unresolved_wanted
              nb_arp_attempts := by rw [hscol_eq]; exact hinv1.nb_arp_attempts
              nb_arp_waiting := by rw [hscol_eq]; exact hinv1.nb_arp_waiting
              nb_arp_cooldown := by rw [hscol_eq]; exact hinv1.nb_arp_cooldown
              keep_ms_eq := by rw [hscol_eq]; exact hinv1.keep_ms_eq
              transmits_eq := by rw [hscol_eq]; exact hinv1.transmits_eq
              dad_one := by rw [hscol_eq]; exact hinv1.dad_one
              loopback_s := by rw [hscol_eq]; exact hinv1.loopback_s
              clock_eq := by rw [hscol_eq]; exact hinv1.clock_eq
              addrs4_len := by rw [hscol_eq]; exact hinv1.addrs4_len
              addrs4_nodup := by rw [hscol_eq]; exact hinv1.addrs4_nodup
              addrs4_eq := by rw [hscol_eq]; exact hinv1.addrs4_eq
              nb_nodup := by rw [hscol_eq]; exact hinv1.nb_nodup
              nb_resolved_in_table := by rw [hscol_eq]; exact hinv1.nb_resolved_in_table
              table_in_nb := by rw [hscol_eq]; exact hinv1.table_in_nb
              table_pro := by rw [hscol_eq]; exact hinv1.table_pro
              asked_bound := by rw [hscol_eq]; exact hinv1.asked_bound
              nb_asked_le := by rw [hscol_eq]; exact hinv1.nb_asked_le
              unheld_le := by rw [hscol_eq]; exact hinv1.unheld_le
              arp_due_bound := by rw [hscol_eq]; exact hinv1.arp_due_bound
              nb_want_unicast := by rw [hscol_eq]; exact hinv1.nb_want_unicast
              owed_start_lt := by rw [hscol_eq]; exact hinv1.owed_start_lt
              owed_len_le := by rw [hscol_eq]; exact hinv1.owed_len_le
              owed_arp_rel := by rw [hscol_eq]; exact hinv1.owed_arp_rel
              owed_nd_rel := by
                obtain ⟨dr, lv, hp, hd, hl⟩ := hinv1.owed_nd_rel
                refine ⟨dr, lv, hp, fun x hx => Or.inl (missedAt_of_dropped_mem hinv1 hm_c hp hd hx), ?_⟩
                rw [hscol_eq]; dsimp only
                refine hl.imp fun out sol hrel => ?_
                refine { hrel with target_link_ok := ?_ }
                have r5 := hrel.target_link_ok
                cases htl : out.target_link with
                | Known =>
                  rw [htl] at r5
                  dsimp only [q_col, _root_.Link.Calls.NdState.setEntry] at r5 ⊢
                  by_cases hm : _root_.Link.Nd.isMulticast (ndNaReplyOf q1.nd.own s1.address sol).destination = true
                  · simp only [hm, ↓reduceIte] at r5 ⊢; exact r5
                  · have hmf : _root_.Link.Nd.isMulticast (ndNaReplyOf q1.nd.own s1.address sol).destination = false :=
                      Bool.eq_false_iff.mpr hm
                    simp only [hmf, Bool.false_eq_true, ↓reduceIte] at r5 ⊢
                    intro en hen hne
                    split_ifs at hen with heq
                    exact r5 en hen hne
                | Resolve =>
                  rw [htl] at r5
                  refine ⟨r5.1, ?_⟩
                  dsimp only [q_col, _root_.Link.Calls.NdState.setEntry]
                  split_ifs with heq
                  · rfl
                  · exact r5.2
              owed_up_start_lt := by rw [hscol_eq]; exact hinv1.owed_up_start_lt
              owed_up_len_le := by rw [hscol_eq]; exact hinv1.owed_up_len_le
              owed_up_eq := by rw [hscol_eq]; exact hinv1.owed_up_eq
              own_len_le := by rw [hscol_eq]; exact hinv1.own_len_le
              own_nonzero := by rw [hscol_eq]; exact hinv1.own_nonzero
              own_nodup := by rw [hscol_eq]; exact hinv1.own_nodup
              own_eq := by rw [hscol_eq]; exact hinv1.own_eq
              dups_mem := by rw [hscol_eq]; exact hinv1.dups_mem
              own_dad_inv := by rw [hscol_eq]; exact hinv1.own_dad_inv
              own_refused_inv := by (try rw [hscol_eq]); exact hinv1.own_refused_inv
              active_count_lt := by rw [hscol_eq]; dsimp only; rw [hact_col]; exact hinv1.active_count_lt
              cache_failed := by
                rw [hscol_eq]; dsimp only; rw [hc_val]
                exact cacheFailed_set _ _ _ hinv1.cache_failed (fun h => (h (by simp [nd.NO_NEIGHBOUR6])).elim)
              nd_cooldown := by
                rw [hscol_eq]
                change NdCooldownInv c_arr.val s1.now.val q_col.nd
                rw [hc_val]
                have live := live_of_not_incomplete hinv1 hnb_mem hnb_nz (by rw [hrc_st]; decide)
                exact hinv1.nd_cooldown.writeWithoutFailure hnb_p_get (by simp [live])
                  (by simp [nd.NO_NEIGHBOUR6]) rfl
              cache_nodup := by
                intro i j hi hj hij x y hx hy h1nz h2nz
                rw [hscol_eq] at hx hy; dsimp only at hx hy; rw [hc_val] at hx hy
                by_cases hi0 : i = pl.val
                · subst hi0; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hpl8_nat)] at hx; cases hx; simp [nd.NO_NEIGHBOUR6] at h1nz
                · rw [List.getElem?_set_ne (Ne.symm hi0)] at hx
                  by_cases hj0 : j = pl.val
                  · subst hj0; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hpl8_nat)] at hy; cases hy; simp [nd.NO_NEIGHBOUR6] at h2nz
                  · rw [List.getElem?_set_ne (Ne.symm hj0)] at hy
                    exact hinv1.cache_nodup i j hi hj hij x y hx hy h1nz h2nz
              cache_nonmcast := by
                intro nb hnb hnbz; rw [hscol_eq] at hnb; dsimp only at hnb; rw [hc_val] at hnb
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                by_cases hjp : j = pl.val
                · subst hjp; rw [List.getElem_set_self] at hnbz; simp [nd.NO_NEIGHBOUR6] at hnbz
                · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz ⊢
                  exact hinv1.cache_nonmcast _ (List.getElem_mem (by simpa using hj)) hnbz
              cache_eq := by intro a; rw [hscol_eq]; exact hcol_cache_eq a
              cache_fields := by
                intro nb hnb hnbz; rw [hscol_eq] at hnb; dsimp only at hnb; rw [hc_val] at hnb
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                have hj8 : j < 8 := by rw [List.length_set, cache_len_8] at hj; exact hj
                by_cases hjp : j = pl.val
                · subst hjp; rw [List.getElem_set_self] at hnbz; simp [nd.NO_NEIGHBOUR6] at hnbz
                · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz ⊢
                  have hne_a : (s1.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)).address ≠ address := by
                    rw [← hnb_p_addr]
                    exact hinv1.cache_nodup j pl.val hj8 hpl8_nat hjp _ _ (List.getElem?_eq_getElem (by rw [cache_len_8]; exact hj8)) hnb_p_get hnbz hnb_nz
                  have hne_ip : ip6Of (s1.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)).address ≠ ip6Of address :=
                    fun e => hne_a (ip6Of_inj e)
                  have hdl : cacheDeadline s_col.nd (s1.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)) =
                      cacheDeadline s1.nd (s1.nd.cache.val[j]'(by rw [cache_len_8]; exact hj8)) := by
                    unfold cacheDeadline; rw [hscol_eq]
                  have hnow_c : s_col.now = s1.now := by rw [hscol_eq]
                  simpa [q_col, _root_.Link.Calls.NdState.setEntry, hne_ip, hdl, hnow_c] using
                    hinv1.cache_fields _ (List.getElem_mem (by rw [cache_len_8]; exact hj8)) hnbz
              owedNs_perm := by
                rw [hscol_eq]; dsimp only; rw [hc_val]
                let f : nd.Neighbour6 → Option (_root_.Link.Nd.Ip6 × _root_.Link.Nd.Host.Action) :=
                  fun x => if x.address == 0#u128 then none else (readSolicit x.want_ns).map (ip6Of x.address, ·)
                have hfm := filterMap_set_perm f s1.nd.cache.val pl.val nd.NO_NEIGHBOUR6 (by rw [cache_len_8]; exact hpl8_nat)
                have hf0 : f (s1.nd.cache.val[pl.val]'(by rw [cache_len_8]; exact hpl8_nat)) = none := by
                  rw [hnb_el]; simp [f, hnb_wn, readSolicit]
                have hf1 : f nd.NO_NEIGHBOUR6 = none := by simp [f, nd.NO_NEIGHBOUR6]
                have heq : (s1.nd.cache.val.set pl.val nd.NO_NEIGHBOUR6).filterMap f = s1.nd.cache.val.filterMap f := by
                  rw [hfm.1, hfm.2, hf0, hf1]
                have hq_ns : q_col.nd.owedNs = q1.nd.owedNs := by
                  dsimp only [q_col, _root_.Link.Calls.NdState.setEntry]
                  have hfilt : q1.nd.owedNs.filter (fun p => if p.1 = ip6Of address then false else true) = q1.nd.owedNs := by
                    rw [List.filter_eq_self]; intro p hp
                    have hmem := hinv1.owedNs_perm.subset hp
                    obtain ⟨nb0, hnb0_m, hnb0_f⟩ := List.mem_filterMap.mp hmem
                    obtain ⟨j0, hj0, rfl⟩ := List.getElem_of_mem hnb0_m
                    have hj08 : j0 < 8 := by rw [cache_len_8] at hj0; exact hj0
                    by_cases hj0p : j0 = pl.val
                    · subst hj0p; rw [hnb_el] at hnb0_f; simp [hnb_wn, readSolicit] at hnb0_f
                    · by_cases hz0 : ((s1.nd.cache.val[j0]'(by rw [cache_len_8]; exact hj08)).address == 0#u128) = true
                      · simp [hz0] at hnb0_f
                      · simp only [hz0, Bool.false_eq_true, ↓reduceIte] at hnb0_f
                        rw [Option.map_eq_some_iff] at hnb0_f
                        obtain ⟨_, _, hpair⟩ := hnb0_f
                        have hne_a : (s1.nd.cache.val[j0]'(by rw [cache_len_8]; exact hj08)).address ≠ address := by
                          rw [← hnb_p_addr]
                          exact hinv1.cache_nodup j0 pl.val hj08 hpl8_nat hj0p _ _ (List.getElem?_eq_getElem (by rw [cache_len_8]; exact hj08)) hnb_p_get (by simpa using hz0) hnb_nz
                        have hne_ip : ip6Of (s1.nd.cache.val[j0]'(by rw [cache_len_8]; exact hj08)).address ≠ ip6Of address :=
                          fun e => hne_a (ip6Of_inj e)
                        rw [← hpair]; simp [hne_ip]
                  simp only [Option.any_none, Bool.and_false, Bool.or_self]; exact hfilt
                have hop : q1.nd.owedNs.Perm (s1.nd.cache.val.filterMap f) := hinv1.owedNs_perm
                change q_col.nd.owedNs.Perm ((s1.nd.cache.val.set pl.val nd.NO_NEIGHBOUR6).filterMap f)
                rw [hq_ns, heq]; exact hop
              nsTimes_bound := by
                intro a t ht; rw [hscol_eq]; dsimp only; rw [hc_val]
                rcases hinv1.nsTimes_bound a t ht with ⟨nb, hnb, hnbz, hnba, l, hnl, htl⟩ | ⟨hnc, u, hu, htu⟩
                · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                  by_cases hjp : j = pl.val
                  · subst hjp; rw [hnb_el] at hnl hnba
                    obtain ⟨u', hu', hle'⟩ := whenMax_ge_right s1.nd.ns_unheld nb_p.ns_spaced_from l hnl
                    refine Or.inr ⟨?_, u', hu', by omega⟩
                    rw [← hnba]
                    exact uncached_of_replaced (cache_len_8 _) hnb_p_get hnb_nz hinv1.cache_nodup
                      (fun h => by simp [nd.NO_NEIGHBOUR6] at h)
                  · left; refine ⟨s1.nd.cache.val[j]'hj, ?_, hnbz, hnba, l, hnl, htl⟩
                    have hms : (s1.nd.cache.val.set pl.val nd.NO_NEIGHBOUR6)[j]'(by rw [List.length_set]; exact hj) = s1.nd.cache.val[j]'hj :=
                      List.getElem_set_ne (Ne.symm hjp) _
                    exact hms ▸ List.getElem_mem (by rw [List.length_set]; exact hj)
                · obtain ⟨u', hu', hle'⟩ := whenMax_ge_left s1.nd.ns_unheld nb_p.ns_spaced_from u hu
                  exact Or.inr ⟨uncached_set hnc (fun h => by simp [nd.NO_NEIGHBOUR6] at h), u', hu', by omega⟩
              ns_unheld_le := by
                intro u hu; rw [hscol_eq] at hu ⊢; dsimp only at hu ⊢
                exact whenMax_le_bound s1.nd.ns_unheld nb_p.ns_spaced_from s1.now.val hinv1.ns_unheld_le
                  hnb_cf.2.2.2.2.2.2.2.2.2 u hu
              cache_spaced_le_since := by
                intro nb hnb hnbz l hl; rw [hscol_eq] at hnb; dsimp only at hnb; rw [hc_val] at hnb
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                by_cases hjp : j = pl.val
                · subst hjp; rw [List.getElem_set_self] at hnbz; simp [nd.NO_NEIGHBOUR6] at hnbz
                · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz hl ⊢
                  exact hinv1.cache_spaced_le_since _ (List.getElem_mem (by simpa using hj)) hnbz l hl
              retransChangedAt_le := by rw [hscol_eq]; exact hinv1.retransChangedAt_le
              routers_nodup := by rw [hscol_eq]; exact hinv1.routers_nodup
              routers_eq := by rw [hscol_eq]; exact hinv1.routers_eq
              routers_fields := by rw [hscol_eq]; exact hinv1.routers_fields
              dests_nodup := by rw [hscol_eq]; exact hinv1.dests_nodup
              dests_nonmcast := by rw [hscol_eq]; exact hinv1.dests_nonmcast
              dest_next_lt := by rw [hscol_eq]; exact hinv1.dest_next_lt
              dests_eq := by rw [hscol_eq]; exact hinv1.dests_eq
              vars_eq := by rw [hscol_eq]; exact hinv1.vars_eq
              mtu_bounds := by rw [hscol_eq]; exact hinv1.mtu_bounds
              retrans_bounds := by rw [hscol_eq]; exact hinv1.retrans_bounds
              reachable_bounds := by rw [hscol_eq]; exact hinv1.reachable_bounds
              enabled_eq := by rw [hscol_eq]; exact hinv1.enabled_eq
              enabled_inv := by rw [hscol_eq]; exact hinv1.enabled_inv
              rs_len := by rw [hscol_eq]; exact hinv1.rs_len
              rs_last := by rw [hscol_eq]; exact hinv1.rs_last
              rs_solicit_at := by rw [hscol_eq]; exact hinv1.rs_solicit_at
              due_bound := by
                obtain ⟨d1, d2, d3, d4⟩ := hinv1.due_bound
                refine ⟨by rw [hscol_eq]; exact d1, by rw [hscol_eq]; exact d2, ?_, by rw [hscol_eq]; exact d4⟩
                intro nb hnb hnbz; rw [hscol_eq] at hnb ⊢; dsimp only at hnb ⊢; rw [hc_val] at hnb
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                by_cases hjp : j = pl.val
                · subst hjp; rw [List.getElem_set_self] at hnbz; simp [nd.NO_NEIGHBOUR6] at hnbz
                · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz ⊢
                  obtain ⟨da, db⟩ := d3 _ (List.getElem_mem (by simpa using hj)) hnbz
                  exact ⟨da, db⟩ }
        have hq_col_none : q_col.nd.cache (ip6Of address) = none := by
          simp [q_col, _root_.Link.Calls.NdState.setEntry]
        have hact_col_lt : activeCount s_col.nd.cache.val + 1 < 8 := by
          rw [hscol_eq]; dsimp only; rw [hact_col]; omega
        have hno_col : ∀ nb ∈ s_col.nd.cache.val, nb.address ≠ address := by
          intro nb hnb ha
          rw [hscol_eq] at hnb; dsimp only at hnb; rw [hc_val] at hnb
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
          have hj8 : j < 8 := by rw [List.length_set, cache_len_8] at hj; exact hj
          by_cases hjp : j = pl.val
          · subst hjp; rw [List.getElem_set_self] at ha
            exact haddr_nz (by rw [← ha]; simp [nd.NO_NEIGHBOUR6])
          · rw [List.getElem_set_ne (Ne.symm hjp)] at ha
            exact hinv1.cache_nodup j pl.val hj8 hpl8_nat hjp _ nb_p
              (List.getElem?_eq_getElem (by rw [cache_len_8]; exact hj8)) hnb_p_get
              (by rw [ha]; exact haddr_nz) hnb_nz (ha.trans hnb_p_addr.symm)
        obtain ⟨s', es_ins, q', hins_exec, hruns_ins, hsil_ins, hs'_now, hs'_own, hs'_own_len, _, hs'_ow, hs'_ost, hs'_olen, hcache_other, hcache_a, _, hfields_ins, hinv'⟩ :=
          resolve6_insert_helper hinv_col address haddr_nz haddr_ne1 haddr_nm hno_col hact_col_lt
        have hscol_now : s_col.now = s.now := by rw [hscol_eq]
        have hscol_ow : s_col.owed = s.owed ∧ s_col.owed_start = s.owed_start ∧ s_col.owed_len = s.owed_len := by
          rw [hscol_eq]; exact ⟨rfl, rfl, rfl⟩
        have hscol_f : s_col.addresses_len = s.addresses_len ∧ s_col.neighbours = s.neighbours ∧
            s_col.unheld_since = s.unheld_since ∧ s_col.keep_ms = s.keep_ms ∧ s_col.arp_due = s.arp_due ∧
            s_col.nd.own = s.nd.own ∧ s_col.nd.own_len = s.nd.own_len ∧ s_col.due = s.due := by
          rw [hscol_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        obtain ⟨ac_c, hac_c, hac_c_v⟩ := active_count_spec s_col.nd
        have hac_c_eq : ac_c = ac := UScalar.eq_of_val_eq (by rw [hac_c_v.1, hac_v.1, hscol_eq]; dsimp only; exact hact_col)
        rw [hac_c_eq] at hac_c
        have hnot_ge : ¬ (ac1 ≥ 8#usize) := fun h => by have : ac1.val ≥ 8 := h; omega
        have hscol_rs : RsFieldsUnchangedOrCleared s s_col := {
          solicitations := by rw [hscol_eq]
          enabled_at := by rw [hscol_eq]
          rs_delay := by rw [hscol_eq]
          last_rs := by rw [hscol_eq]
          solicit_at := Or.inl (by rw [hscol_eq]) }
        refine ⟨s', .collect s1.now.val (ip6Of address) :: es_ins, q', { run := ?_,
                                                                         runs := runs_append (runs_single_step hstep_col) hruns_ins,
                                                                         silent := fun e he => (List.mem_cons.mp he).elim
                                                                             (fun h1 => h1 ▸ hs1_now ▸ ⟨rfl, rfl, rfl, rfl, Or.inr rfl⟩) (fun h2 => hscol_now ▸ hsil_ins e h2),
                                                                         now_eq := hs'_now.trans hscol_now,
                                                                         owed_eq := hs'_ow.trans hscol_ow.1,
                                                                         owed_start_eq := hs'_ost.trans hscol_ow.2.1,
                                                                         owed_len_eq := hs'_olen.trans hscol_ow.2.2,
                                                                         cache_incomplete := fun (h : q.nd.cache (ip6Of address) = none) => absurd (hq1_cache_a.symm.trans h) (Option.some_ne_none _),
                                                                         fields_kept := ⟨hfields_ins.1.trans hscol_f.1, hfields_ins.2.1.trans hscol_f.2.1,
                                                                             hfields_ins.2.2.1.trans hscol_f.2.2.1, hfields_ins.2.2.2.1.trans hscol_f.2.2.2.1,
                                                                             hfields_ins.2.2.2.2.1.trans hscol_f.2.2.2.2.1,
                                                                             hs'_own.trans hscol_f.2.2.2.2.2.1, hs'_own_len.trans hscol_f.2.2.2.2.2.2.1,
                                                                             rsFieldsUnchangedOrCleared_trans hscol_rs hfields_ins.2.2.2.2.2.2.2.1,
                                                                             by have hle := hfields_ins.2.2.2.2.2.1; rw [hscol_f.2.2.2.2.2.2.2] at hle; exact hle,
                                                                             fun hmax => by
                                                                               exfalso
                                                                               have hlt := hfields_ins.2.2.2.2.2.2.1
                                                                               rw [hmax, u64_max_val] at hlt; exact Nat.lt_irrefl _ hlt,
                                                                             by rw [hfields_ins.2.2.2.2.2.2.2.2.1, hscol_eq],
                                                                             fun hass e he => (List.mem_cons.mp he).elim (fun h => Or.inl ⟨ip6Of address, h⟩) fun h =>
                                                                               hfields_ins.2.2.2.2.2.2.2.2.2 (by simpa [q_col, q1, _root_.Link.Calls.NdState.assigned, _root_.Link.Calls.NdState.setEntry] using hass) e h⟩,
                                                                         inv := hinv',
                                                                         fresh := ?_ }⟩
        · change discovery.Link.resolve6_now Mem s1 s1.now address = ok s'
          unfold discovery.Link.resolve6_now
          rw [hmcast, Std.bind_ok]; simp only [hcond_f, Bool.false_eq_true, ↓reduceIte,
            hpl, cache_len_eq, ite_eq_left hpl8, mem_cache_ref, array_as_ref_eq, hen0, hrc_st, hac, hac1, Std.bind_ok]
          have hd_due : decide (s1.due = core.num.U64.MAX) = true := decide_eq_true hdue_max
          have hd_up : decide (s1.owed_up_len = 0#usize) = true := decide_eq_true hup0
          have hd_ac : decide (ac1 < 8#usize) = true := decide_eq_true hac1_lt8
          simp only [hd_due, hd_up, hd_ac, Bool.true_and, ↓reduceIte, credit, hs2_note, Std.bind_ok,
            mem_cache_mut, array_as_mut_eq, uncurry_apply_pair, hsl2]
          change (do
            let i4 ← nd.Nd.active_count Mem s_col.nd
            let i5 ← i4 + 1#usize
            if i5 >= 8#usize then ok s_col
            else do
              let i7 ← nd.Nd.victim Mem s_col.nd
              if i7 = 8#usize then ok s_col
              else do
                let b2 ← nd.Nd.is_router Mem s_col.nd address
                let router ← if b2 then ok nd.IsRouter.Yes else ok nd.IsRouter.No
                let (after1, actions) ← nd.nud_step none (nd.Event.Send router)
                discovery.Link.apply6 Mem s_col s1.now address after1 actions discovery.Confirmed.No) = ok s'
          rw [hac_c, Std.bind_ok, hac1, Std.bind_ok,
            ite_eq_right_of_eq_false _ _ (eq_false hnot_ge), ← hs1_now, ← hscol_now]
          exact hins_exec
        · intro nb hnb hnbz
          by_cases hna : nb.address = address
          · exact Or.inr ((hcache_a nb hnb hna).2.1.trans hscol_now)
          · have hmem_col := hcache_other nb hnb hnbz hna
            rw [hscol_eq] at hmem_col; dsimp only at hmem_col; rw [hc_val] at hmem_col
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmem_col
            by_cases hjp : j = pl.val
            · subst hjp; rw [List.getElem_set_self] at hnbz; simp [nd.NO_NEIGHBOUR6] at hnbz
            · rw [List.getElem_set_ne (Ne.symm hjp)]
              exact Or.inl (List.getElem_mem (by simpa using hj))
      · -- `place < 8`, not eligible for stale eviction: return `s`
        have hcond_col_f : ((((match nb_p.entry.reach with | .Stale => true | _ => false) &&
            decide (s1.due = core.num.U64.MAX)) && decide (s1.owed_up_len = 0#usize)) && decide (ac1 < 8#usize)) = false := by
          cases hrc : nb_p.entry.reach with
          | Incomplete | Reachable | Delay | Probe => simp
          | Stale =>
            by_cases h1 : s1.due = core.num.U64.MAX
            · by_cases h2 : s1.owed_up_len = 0#usize
              · have h3 : ¬ (ac1 < 8#usize) := fun h => hcol_cond ⟨hrc, h1, h2, h⟩
                have hd3 : decide (ac1 < 8#usize) = false := decide_eq_false h3
                simp only [h1, h2, decide_true, Bool.true_and, hd3, Bool.and_false]
              · have hd2 : decide (s1.owed_up_len = 0#usize) = false := decide_eq_false h2
                simp only [h1, decide_true, Bool.true_and, hd2, Bool.and_false, Bool.false_and]
            · have hd1 : decide (s1.due = core.num.U64.MAX) = false := decide_eq_false h1
              simp only [hd1, Bool.true_and, Bool.false_and]
        refine ⟨s, [], q, { run := ?_,
                            runs := .nil rfl,
                            silent := by simp,
                            now_eq := rfl,
                            owed_eq := rfl,
                            owed_start_eq := rfl,
                            owed_len_eq := rfl,
                            cache_incomplete := fun h => by rw [h]; rfl,
                            fields_kept := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rsFieldsUnchangedOrCleared_refl s, le_refl _, fun _ => ⟨rfl, fun _ _ _ _ _ =>
                                ⟨nb_p, List.mem_of_getElem? hnb_p_get, hnb_p_addr ▸ haddr_nz, hnb_p_addr⟩⟩, rfl, by simp⟩,
                            inv := inv,
                            fresh := fun _ h _ => Or.inl h }⟩
        change discovery.Link.resolve6_now Mem s1 s1.now address = ok s1
        unfold discovery.Link.resolve6_now
        rw [hmcast, Std.bind_ok]; simp only [hcond_f, Bool.false_eq_true, ↓reduceIte,
          hpl, cache_len_eq, ite_eq_left hpl8, mem_cache_ref, array_as_ref_eq, hen0, hac, hac1, Std.bind_ok]
        cases hrc : nb_p.entry.reach <;> simp only [hrc, Std.bind_ok] at hcond_col_f ⊢ <;>
          simp only [hcond_col_f, Bool.false_eq_true, ↓reduceIte]
    · -- `¬ (pl < 8)`: cache miss (`q.nd.cache (ip6Of address) = none`)
      have hpl_eq8 : pl.val = 8 := by have : ¬ (pl.val < 8) := hpl8; omega
      have hno1 : ∀ nb ∈ s1.nd.cache.val, nb.address ≠ address := by
        intro nb hnb ha
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
        exact hpl_ne haddr_nz j (by rw [cache_len_8] at hj; omega) _ (List.getElem?_eq_getElem hj) ha
      have hq1_none : q1.nd.cache (ip6Of address) = none := cache_none_of_absent hinv1 address hno1
      obtain ⟨asrc, hasrc, _, hasrc_z⟩ := assigned_source_spec s1.nd hinv1.own_len_le (fun i hi o ho => (hinv1.own_nonzero i hi o ho).1)
      by_cases has0 : asrc = 0#u128
      · refine ⟨s, [], q, { run := ?_,
                            runs := .nil rfl,
                            silent := by simp,
                            now_eq := rfl,
                            owed_eq := rfl,
                            owed_start_eq := rfl,
                            owed_len_eq := rfl,
                            cache_incomplete := fun h => by rw [h]; rfl,
                            fields_kept := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rsFieldsUnchangedOrCleared_refl s, le_refl _, fun _ => ⟨rfl, fun _ _ _ _ ⟨o, ho, hasg⟩ =>
                                absurd hasg (hasrc_z has0 o ho)⟩, rfl, by simp⟩,
                            inv := inv,
                            fresh := fun _ h _ => Or.inl h }⟩
        change discovery.Link.resolve6_now Mem s1 s1.now address = ok s1
        unfold discovery.Link.resolve6_now
        rw [hmcast, Std.bind_ok]; simp only [hcond_f, Bool.false_eq_true, ↓reduceIte,
          hpl, cache_len_eq, ite_eq_right hpl8, hasrc, ite_eq_left has0, Std.bind_ok]
      · obtain ⟨ac, hac, hac_v⟩ := active_count_spec s1.nd
        have hac_lt8 : ac.val < 8 := by rw [hac_v.1]; exact hinv1.active_count_lt
        obtain ⟨ac1, hac1, hac1_v⟩ := LinkStationSend.ok_of_spec
          (Usize.add_spec (x := ac) (y := 1#usize) (usize_add1_bound (by omega)))
        have hac1_val : ac1.val = ac.val + 1 := by simpa using hac1_v
        obtain ⟨granted, credit⟩ : ∃ granted, Link.has_resolution_credit Mem s1 true = ok granted :=
          ⟨_, has_resolution_credit_spec s1 true hinv1.owed_up_len_le⟩
        cases granted
        case' false =>
          refine ⟨s, [], q, { run := ?_,
                              runs := .nil rfl,
                              silent := by simp,
                              now_eq := rfl,
                              owed_eq := rfl,
                              owed_start_eq := rfl,
                              owed_len_eq := rfl,
                              cache_incomplete := fun h => by rw [h]; rfl,
                              fields_kept := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rsFieldsUnchangedOrCleared_refl s, le_refl _,
                                  fun max => ⟨rfl, fun quiet _ _ _ _ => ?_⟩, rfl, by simp⟩,
                              inv := inv,
                              fresh := fun _ h _ => Or.inl h }⟩
          · change discovery.Link.resolve6_now Mem s1 s1.now address = ok s1
            unfold discovery.Link.resolve6_now
            rw [hmcast, Std.bind_ok]
            simp only [hcond_f, Bool.false_eq_true, ↓reduceIte, hpl, cache_len_eq, ite_eq_right hpl8,
              hasrc, ite_eq_right has0, Std.bind_ok, credit]
          · have active := activeCount_zero_of_due_max inv max
            have pending : pendingNdCount s = 0 := by
              have le : pendingNdCount s ≤ activeCount s.nd.cache.val := by
                apply List.countP_mono_left
                intro n _ hn
                cases hfailed : n.failed <;> cases hreach : n.entry.reach <;>
                  simp_all [isPendingNd]
              omega
            have arp := pending_arp_count_le s
            have granted : Link.has_resolution_credit Mem s1 true = ok true := by
              rw [has_resolution_credit_spec s1 true hinv1.owed_up_len_le, ok.injEq, decide_eq_true_eq]
              change (true = true ∨ pendingArpCount s < 15) ∧ pendingArpCount s + pendingNdCount s < 16 ∧
                s.owed_up_len.val + pendingArpCount s + pendingNdCount s < 32
              rw [pending, quiet]
              exact ⟨Or.inl rfl, by omega, by change 0 + pendingArpCount s + 0 < 32; omega⟩
            rw [granted, ok.injEq] at credit
            contradiction
        by_cases hge : ac1 ≥ 8#usize
        · refine ⟨s, [], q, { run := ?_,
                              runs := .nil rfl,
                              silent := by simp,
                              now_eq := rfl,
                              owed_eq := rfl,
                              owed_start_eq := rfl,
                              owed_len_eq := rfl,
                              cache_incomplete := fun h => by rw [h]; rfl,
                              fields_kept := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rsFieldsUnchangedOrCleared_refl s, le_refl _, fun hmax => by
                                  exfalso
                                  have hz := activeCount_zero_of_due_max inv hmax
                                  have : ac1.val ≥ 8 := hge
                                  have : ac.val = 0 := by rw [hac_v.1]; exact hz
                                  omega, rfl, by simp⟩,
                              inv := inv,
                              fresh := fun _ h _ => Or.inl h }⟩
          change discovery.Link.resolve6_now Mem s1 s1.now address = ok s1
          unfold discovery.Link.resolve6_now
          rw [hmcast, Std.bind_ok]; simp only [hcond_f, Bool.false_eq_true, ↓reduceIte,
            hpl, cache_len_eq, ite_eq_right hpl8, hasrc, ite_eq_right has0, credit, hac, hac1, ite_eq_left hge, Std.bind_ok]
        · have hact_lt : activeCount s1.nd.cache.val + 1 < 8 := by
            have : ¬ (ac1.val ≥ 8) := hge; omega
          obtain ⟨s', es_ins, q', hins_exec, hruns_ins, hsil_ins, hs'_now, hs'_own, hs'_own_len, _, hs'_ow, hs'_ost, hs'_olen, hcache_other, hcache_a, _, hfields_ins, hinv'⟩ :=
            resolve6_insert_helper hinv1 address haddr_nz haddr_ne1 haddr_nm hno1 hact_lt
          have hinc_q' : (q'.nd.cache (ip6Of address)).all (·.reach == .incomplete) = true := by
            rw [hinv'.cache_eq]
            cases hfd : s'.nd.cache.val.find? (fun x => x.address != 0#u128 && decide (ip6Of x.address = ip6Of address)) with
            | none => rfl
            | some nb' =>
              have hp := List.find?_some hfd
              simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hp
              have hrc := (hcache_a nb' (List.mem_of_find?_eq_some hfd) (ip6Of_inj hp.2)).1
              simp only [Option.bind_some]
              split
              · rfl
              · simp [readEntry, readReach, hrc]
          refine ⟨s', es_ins, q', { run := ?_,
                                    runs := hruns_ins,
                                    silent := hsil_ins,
                                    now_eq := hs'_now,
                                    owed_eq := hs'_ow,
                                    owed_start_eq := hs'_ost,
                                    owed_len_eq := hs'_olen,
                                    cache_incomplete := fun _ => hinc_q',
                                    fields_kept := ⟨hfields_ins.1, hfields_ins.2.1, hfields_ins.2.2.1, hfields_ins.2.2.2.1, hfields_ins.2.2.2.2.1,
                                        hs'_own, hs'_own_len, hfields_ins.2.2.2.2.2.2.2.1, hfields_ins.2.2.2.2.2.1,
                                        fun hmax => by
                                          exfalso
                                          have hlt := hfields_ins.2.2.2.2.2.2.1
                                          rw [hmax, u64_max_val] at hlt; exact Nat.lt_irrefl _ hlt,
                                        hfields_ins.2.2.2.2.2.2.2.2.1, hfields_ins.2.2.2.2.2.2.2.2.2⟩,
                                    inv := hinv',
                                    fresh := ?_ }⟩
          · change discovery.Link.resolve6_now Mem s1 s1.now address = ok s'
            unfold discovery.Link.resolve6_now
            rw [hmcast, Std.bind_ok]; simp only [hcond_f, Bool.false_eq_true, ↓reduceIte,
              hpl, cache_len_eq, ite_eq_right hpl8, hasrc, ite_eq_right has0, credit, hac, hac1, ite_eq_right hge, Std.bind_ok]
            exact hins_exec
          · intro nb hnb hnbz
            by_cases hna : nb.address = address
            · exact Or.inr (hcache_a nb hnb hna).2.1
            · exact Or.inl (hcache_other nb hnb hnbz hna)

end LinkLayerNdCore
