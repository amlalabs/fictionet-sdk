import LinkLayer.Effect.Discovery.Apply6
import LinkLayer.Effect.Discovery.ResolutionSerial
import LinkLayer.Inv.State.DeferredNowFresh
import LinkLayer.Effect.Discovery.ClaimOf
import LinkLayer.Effect.Discovery.Confirmed
import LinkLayer.Effect.Discovery.GiveUpPlace
import LinkLayer.Effect.Nd.ClaimMost
import LinkLayer.Effect.Nd.PlaceRank
import LinkLayer.Inv.State.FrameTactic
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
import LinkLayer.Lemmas.Nd.Core.Results
import LinkLayer.Lemmas.Nd.Core.Router
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Lemmas.Nd.Core.WithDest
import LinkLayer.Lemmas.StationSend
import LinkLayer.Record.Clause.Calls
import LinkLayer.Effect.Nd.NoActions
import LinkLayer.Effect.Nd.NudStep
import Library
import LinkLayer.Lemmas.U64

/-! # Neighbor Discovery core proofs for `Link<Arrays>`

This file: `activeCount_set`, `apply6_spec`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkLayerNdCore

attribute [local instance] LinkLayerNdCore.instDecidableEqOwnState_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqReach_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqSolicit_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqIsRouter_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqRouters_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqQueued_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqEnabled_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqConfirmed_linkLayer

/-- Silent events that `apply6` may emit after its base transition. -/
def Apply6SilentEvent (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State)
    (address : U128) (e : _root_.Link.Calls.Ev) : Prop :=
  SilentAt c s.now.val e ∧
  ((∃ cl a, a ≠ ip6Of address ∧ e = .evict s.now.val cl a) ∨
   (∃ sol mac, e = .retargetNa sol mac) ∨
   ((∃ act, e = .nsUnsendable s.now.val (ip6Of address) act) ∧
     ¬ ∃ a, q.nd.assigned a = true))

theorem claim_of_spec (s : ArrayLink) (address : U128) (solicit : nd.Solicit) :
    discovery.Link.claim_of Mem s address solicit = ok (apply6ClaimVal s address solicit) := by
  rw [LinkEffect.claim_of_effect]
  have hr := is_router_spec s.nd address
  unfold apply6ClaimVal
  by_cases h : decide (address ≠ 0#u128 ∧ ∃ r ∈ s.nd.routers.val, r.address = address) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
    exact .router (by rwa [h] at hr)
  · have hf : decide (address ≠ 0#u128 ∧ ∃ r ∈ s.nd.routers.val, r.address = address) = false :=
      Bool.eq_false_iff.mpr h
    rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    have hrf : nd.Nd.is_router Mem s.nd address = ok false := by rwa [hf] at hr
    cases solicit with
    | Nothing => exact .peer hrf rfl
    | Multicast => exact .send hrf (by intro hc; cases hc)
    | Unicast => exact .send hrf (by intro hc; cases hc)

theorem activeCount_le_eight (l : List nd.Neighbour6) (hlen : l.length = 8) :
    activeCount l ≤ 8 := by
  unfold activeCount
  exact (List.countP_le_length).trans (Nat.le_of_eq hlen)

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

/-- Eviction, unsendable solicitation and retargeting leave the allocated
serial unchanged after the base cache step. -/
theorem apply6_runs_keep_serial {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q base final : _root_.Link.Calls.State} {address : U128}
    {es : List _root_.Link.Calls.Ev}
    (runs : Machines.Rfc.Runs (fun state => state = base) (_root_.Link.Calls.Step c) es final)
    (silent : ∀ e ∈ es, Apply6SilentEvent c s q address e) :
    final.nd.resolutionSerial = base.nd.resolutionSerial := by
  apply runs_preserve_field (fun state => state.nd.resolutionSerial) runs
  intro e member _ _ step
  rcases (silent e member).2 with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨⟨_, rfl⟩, _⟩
  · obtain ⟨_, facts⟩ := LinkStep.evict_iff.mp step
    exact facts.keeps_resolution_serial
  · obtain ⟨_, _, facts⟩ := LinkStep.retargetNa_iff.mp step
    rw [facts.next]
  · obtain ⟨_, facts⟩ := LinkStep.nsUnsendable_iff.mp step
    rw [facts.next]

private theorem apply6QBase_failedUntil (s : ArrayLink) (q : _root_.Link.Calls.State)
    (address : U128) (after : Option nd.Entry) (actions : nd.Actions) (confirmed : discovery.Confirmed)
    (m observed : Bool) (a : U128) :
    (apply6QBase s q address after actions confirmed m observed).nd.failedUntil (ip6Of a) =
      if observed = true ∧ a = address then none else q.nd.failedUntil (ip6Of a) := by
  change (if observed = true then (fun hop => if hop = ip6Of address then none else q.nd.failedUntil hop)
    else q.nd.failedUntil) (ip6Of a) = _
  cases observed
  · simp only [Bool.false_eq_true, false_and, ↓reduceIte]
  · by_cases same : a = address
    · subst a
      simp only [true_and, ↓reduceIte]
    · have hip : ip6Of a ≠ ip6Of address := fun h => same (ip6Of_inj h)
      simp only [true_and, same, hip, ↓reduceIte]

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
  hs2_dnf : DeferredNowFresh s2
  hs2_keep : LinkRecord.Keeps [.owed, .owedStart, .owedLen, .owedUp, .owedUpLen, .ndRouters, .ndDests, .ndGeneration] s s2
  hs2_no_unr :
    (actions.queued ≠ .Unreachable →
      s2.owed = s.owed ∧ s2.owed_start = s.owed_start ∧ s2.owed_len = s.owed_len) ∧
    (actions.routers = .Keep → actions.queued ≠ .Unreachable → s1 = s ∧ s2 = s)
  hs12_keep : LinkRecord.Keeps [.owed, .owedStart, .owedLen, .owedUp, .owedUpLen] s1 s2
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
  hsettle : LinkEffect.Apply6Settle Mem s address actions s2 at0 8#usize
  hqb_places : (apply6QBase s q address after1 actions confirmed m).nd.routerPlaces =
    s2.nd.routers.val.map (fun r => routerOf r.address)

private theorem Apply6Step12.keeps_serial
    {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    {address : U128} {after : Option nd.Entry} {actions : nd.Actions}
    {confirmed : discovery.Confirmed} {m : Bool}
    (steps : Apply6Step12 c s q address after actions confirmed m) :
    steps.s2.resolution_serial = s.resolution_serial := by
  have afterQueue := congrArg (fun link : ArrayLink => link.resolution_serial) steps.hs2_eq
  have afterRouters := congrArg (fun link : ArrayLink => link.resolution_serial) steps.hs1_eq
  exact afterQueue.trans afterRouters

private theorem apply6_step12 {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (address : U128) (after1 : Option nd.Entry)
    (actions : nd.Actions) (confirmed : discovery.Confirmed)
    (m : Bool) (hm : _root_.Link.Calls.missedAt c q.nd s.now.val m)
    (haddr_nz : address ≠ 0#u128)
    (hnu : actions.queued ≠ .Unreachable) (hkeep : actions.routers = .Keep) :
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
    | Remove => rw [hr] at hkeep; cases hkeep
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
  have hs2_keep : LinkRecord.Keeps [.owed, .owedStart, .owedLen, .owedUp, .owedUpLen, .ndRouters, .ndDests, .ndGeneration] s s2 := by
    frame_same [hs2_eq, hs1_eq]
  have hs12_keep : LinkRecord.Keeps [.owed, .owedStart, .owedLen, .owedUp, .owedUpLen] s1 s2 := by frame_same [hs2_eq]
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
      cases hq' : actions.queued <;> simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
      exact absurd hq' hnu
    · rw [h1, Std.bind_ok]
      cases hq' : actions.queued <;> simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
      exact absurd hq' hnu
  -- Now run `nd.Nd.place s2.nd address`
  obtain ⟨at0, place_post⟩ := place_spec s2.nd address
  have hat0 := place_post.run
  have hat0_le := place_post.idx_le
  have hat0_lt_raw := place_post.found
  have hat0_ne_raw := place_post.no_dup
  have hat0_lt : at0.val < 8 → ∃ nb, s.nd.cache.val[at0.val]? = some nb ∧ nb.address = address := fun h => by
    rw [← hs2_keep.nd_cache]; exact (hat0_lt_raw h).2
  have hat0_ne : ∀ j < at0.val, ∀ nb, s.nd.cache.val[j]? = some nb → nb.address ≠ address := fun j hj nb hnb =>
    hat0_ne_raw haddr_nz j hj nb (by rw [hs2_keep.nd_cache]; exact hnb)
  -- Helper: `q_base` shares all non-cache/router/dest/owed fields with `q`
  have hqb_keep : Apply6BaseStateFields q q_base m := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, inv.ipv6_enabled, rfl, rfl, rfl, rfl⟩
  have hqb_routers : ∀ a, q_base.nd.routers a =
      (s2.nd.routers.val.find? (fun r => r.address != 0#u128 && decide (ip6Of r.address = a))).map
        (fun r => r.since.val + r.lifetime_ms.val) := by
    intro a; rw [hs12_keep.nd_routers]; exact hr_eq1 a
  have hqb_dests : ∀ a, q_base.nd.dest a =
      (s2.nd.dests.val.find? (fun d => d.destination != 0#u128 && decide (ip6Of d.destination = a))).map
        (fun d => ip6Of d.hop) := by
    intro a; rw [hs12_keep.nd_dests]; exact hd_eq1 a
  have hrouters_eff : LinkEffect.Apply6Routers Mem s address actions.routers s2 := by
    rw [hs2_exec]
    have h1 := hs1_exec
    cases hr : actions.routers with
    | Keep =>
      simp only [hr, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, ok.injEq] at h1
      subst h1; exact .keep rfl
    | Remove =>
      simp only [hr, Std.bind_ok, ↓reduceIte] at h1
      exact .remove rfl h1
  have hsettle : LinkEffect.Apply6Settle Mem s address actions s2 at0 8#usize :=
    ⟨hrouters_eff, hnu, hat0, cache_len_eq s2.nd⟩
  have hs2_dnf : DeferredNowFresh s2 := by
    rw [hs2_exec, hs1_eq]; exact inv.deferred_now_fresh
  have hqb_places : q_base.nd.routerPlaces = s2.nd.routers.val.map (fun r => routerOf r.address) := by
    rw [hs12_keep.nd_routers, hs1_keep_r hkeep]
    have noRemove : (readActions actions).contains .removeRouter = false := by
      unfold readActions
      rw [hkeep]
      cases actions.solicit <;> cases actions.queued <;> rfl
    simp only [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, noRemove]
    exact inv.router_places
  exact ⟨⟨s1, s2, hs1_eq, hs2_eq, hs12_step, hr_nodup1, hr_eq1, hr_f1, hr_due1, hd_nodup1, hd_nm1, hd_eq1,
    hs2_ost, hs2_olen, hs2_arp, hs2_ust, hs2_ulen, hs2_upeq, hs2_nd, hs2_dnf, hs2_keep, hs2_no_unr, hs12_keep,
    at0, hat0, hat0_le, hat0_lt, hat0_ne, hqb_keep, hqb_routers, hqb_dests, hsettle, hqb_places⟩⟩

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
      es = [] ∧
      StateInv c s' q' := by
    intro q_base
    unfold discovery.Link.apply6
    obtain ⟨s1, s2, hs1_eq, hs2_eq, hs12_step, hr_nodup1, hr_eq1, hr_f1, hr_due1, hd_nodup1, hd_nm1, hd_eq1,
      hs2_ost, hs2_olen, hs2_arp, hs2_ust, hs2_ulen, hs2_upeq, hs2_nd, hs2_dnf, hs2_keep, hs2_no_unr, hs12_keep,
      at0, hat0, hat0_le, hat0_lt, hat0_ne, hqb_keep, hqb_routers, hqb_dests, _, hqb_places⟩ := h12
    have hs2_nd_eq : s2.nd = { s.nd with routers := s2.nd.routers, dests := s2.nd.dests, generation := s2.nd.generation } := by
      rw [hs2_eq, hs1_eq]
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
        (Slice.index_usize_spec s2.nd.cache.to_slice at0 (by simp [Slice.length, Array.val_to_slice]; exact hat0_8))
      have hevic0_eq : evic0 = evic := by
        have h := List.getElem?_eq_getElem (by rw [cache_len_8]; exact hat0_8 : at0.val < s.nd.cache.val.length)
        rw [hevic_get] at h; simp only [Array.val_to_slice, hs2_keep.nd_cache] at hevic0v
        rw [hevic0v]; exact Option.some.inj h.symm
      rw [hevic0_eq] at hevic0
      let s3 : ArrayLink := { s2 with nd := { s2.nd with ns_unheld := whenMax s2.nd.ns_unheld evic.ns_spaced_from } }
      have hnote : discovery.Link.note_ns_evicted Mem s2 evic.ns_spaced_from = ok s3 := note_ns_evicted_spec s2 evic.ns_spaced_from
      obtain ⟨sl2, hsl2, hsl2v⟩ := LinkStationSend.ok_of_spec
        (Slice.update_spec s3.nd.cache.to_slice at0 nd.NO_NEIGHBOUR6 (by simp [Slice.length, Array.val_to_slice]; exact hat0_8))
      let c_arr : Std.Array nd.Neighbour6 8#usize := arrayMutBack s3.nd.cache sl2
      let s' : ArrayLink := { s3 with nd := { s3.nd with cache := c_arr } }
      have hc_val : c_arr.val = s.nd.cache.val.set at0.val nd.NO_NEIGHBOUR6 := by
        have hb : sl2.val = s.nd.cache.val.set at0.val nd.NO_NEIGHBOUR6 := by
          rw [hsl2v, slice_set_val, Array.val_to_slice]; rw [hs2_keep.nd_cache]
        rw [arrayMutBack_val s3.nd.cache sl2 (by rw [hb, List.length_set, cache_len_8]; rfl), hb]
      have hs'_nd : s'.nd = { s.nd with
          cache := c_arr, routers := s2.nd.routers, dests := s2.nd.dests,
          generation := s2.nd.generation, ns_unheld := whenMax s.nd.ns_unheld evic.ns_spaced_from } := by
        dsimp only [s', s3]
        rw [hs2_nd_eq]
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
        simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, haddr_nz]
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
              x.received + 1000 < s'.now.val ∧
          ∀ t, s'.now.val ≤ t + 1 → q_base.nd.deferrals t = none)) ∧
          List.Forall₂ (NdNaRel c q_base s'.address) (owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8)) live := by
        obtain ⟨dr, lv, hp, hd, hl⟩ := hs2_nd
        refine ⟨dr, lv, hp, fun x hx => Or.inl (by rw [hqb_keep.missed_deadline]; exact hd x hx), ?_⟩
        have hs'_ow : s'.owed = s2.owed ∧ s'.owed_start = s2.owed_start ∧ s'.owed_len = s2.owed_len ∧ s'.address = s.address :=
          ⟨rfl, rfl, rfl, hs2_keep.address⟩
        rw [hs'_ow.1, hs'_ow.2.1, hs'_ow.2.2.1, hs'_ow.2.2.2]
        refine hl.imp fun out sol hrel => ?_
        refine ndNaRel_congr hrel hqb_keep.arp hqb_keep.own fun a => ?_
        by_cases same : a = ip6Of address
        · left
          simp [q_base, _root_.Link.Calls.NdState.act,
            _root_.Link.Calls.NdState.setEntry, same]
        · right
          simp [q_base, _root_.Link.Calls.NdState.act,
            _root_.Link.Calls.NdState.setEntry, same]
      have hact_le' : activeCount s'.nd.cache.val ≤ 8 :=
        activeCount_le_eight _ (cache_len_8 _)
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
          fun hnu _ => by dsimp only [s', s3]; exact hs2_no_unr.1 hnu, ?_, ?_, ?_, (fun _ h _ => by cases h),
          by dsimp only [s', s3]; exact hs2_olen.2,
          (fun hr hq => by
            obtain ⟨_, hs2_id⟩ := hs2_no_unr.2 hr hq
            dsimp only [s', s3]; rw [hs2_id]; exact ⟨rfl, rfl, rfl, le_refl _, Or.inl ⟨rfl, rfl⟩⟩),
          (fun _ h _ => by cases h),
          fun nb' hnb' hna => by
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
                (inv.cache_nodup j at0.val hj8 hat0_8 hja _ _ hget hevic_get (hna ▸ haddr_nz) (hevic_addr ▸ haddr_nz))⟩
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
          rw [hs'_nd, hs12_keep.nd_routers] at hr
          exact routers_mem_of_find?_eq inv (routers_len_2 s1.nd) hr_nodup1 address actions hr_eq1 r hr hrz
      · have hinv_m := inv.with_missedDeadline m (by intro h; unfold _root_.Link.Calls.missedAt at hm; exact hm.mpr (Or.inl h))
        exact
          (LinkStateFrame.inv_frame hinv_m [.medium, .ipv4Broadcasts, .owed, .owedStart, .owedLen, .owedUp, .owedUpStart, .owedUpLen, .ndCache, .ndRouters, .ndGeneration, .ndDests, .ndNsUnheld] [.ndCache, .ndFailedUntil, .ndSince, .ndSent, .ndRouters, .ndRouterPlaces, .ndDest, .ndOwedNa, .ndOwedNs, .ndOwedUp]
            (by frame_same using hs2_keep)
            (by
              have serial : q_base.nd.resolutionSerial = q.nd.resolutionSerial := by
                simp [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
              frame_same [serial, hqb_keep.arp, hqb_keep.addrs4, hqb_keep.own, hqb_keep.dups, hqb_keep.started, hqb_keep.dad_times, hqb_keep.ns_times, hqb_keep.retrans_changed_at, hqb_keep.vars, hqb_keep.enabled, hqb_keep.rs, hqb_keep.ras])
            (by
              state_frame_rest
              case medium =>
                exact hs2_keep.medium.trans inv.medium
              case stationBroadcasts =>
                dsimp only [s', s3]; rw [hs2_eq, hs1_eq]; exact inv.station_broadcasts
              case owedStartLt =>
                exact hs2_ost
              case owedLenLe =>
                exact hs2_olen.1
              case owedArpRel =>
                rw [hqb_keep.arp, hs2_keep.address]; exact hs2_arp
              case deferredNowFresh =>
                exact deferredNowFresh_of_sublist hs2_dnf rfl rfl rfl (fun o ho => ho)
              case owedNdRel =>
                exact howed_nd'
              case owedUpStartLt =>
                exact hs2_ust
              case owedUpLenLe =>
                exact hs2_ulen
              case owedUpEq =>
                exact hs2_upeq
              case activeCountLt =>
                exact hact_le'
              case cacheNodup =>
                exact hcache_nodup'
              case cacheNonmcast =>
                intro n hn hnz
                have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
                rw [hcs, hc_val] at hn
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
                by_cases hja : j = at0.val
                · subst hja; rw [List.getElem_set_self] at hnz; simp [nd.NO_NEIGHBOUR6] at hnz
                · rw [List.getElem_set_ne (Ne.symm hja)] at hnz ⊢
                  exact inv.cache_nonmcast _ (List.getElem_mem (by simpa using hj)) hnz
              case cacheEq =>
                exact hcache_eq'
              case cacheFields =>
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
              case cacheTokens =>
                have cache : s'.nd.cache = c_arr := by rw [hs'_nd]
                rw [cache, hc_val]
                exact cacheTokens_set _ _ _ inv.cache_tokens (fun nz _ _ => by
                  exact (nz (by simp [nd.NO_NEIGHBOUR6])).elim)
              case cacheFailed =>
                have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
                rw [hcs, hc_val]
                exact cacheFailed_set _ _ _ inv.cache_failed (fun h => (h (by simp [nd.NO_NEIGHBOUR6])).elim)
              case ndCooldown =>
                have cache : s'.nd.cache = c_arr := by rw [hs'_nd]
                have clock : s'.now = s.now := by dsimp only [s', s3]; rw [hs2_eq, hs1_eq]
                rw [cache, hc_val, clock]
                have empty : nd.NO_NEIGHBOUR6.failed = false := by simp [nd.NO_NEIGHBOUR6]
                cases hobs : observed
                · refine inv.nd_cooldown.writeWithoutFailure hevic_get ?_ (by simp [empty]) ?_
                  · intro _ failed
                    exact hquiet hobs _ (List.mem_of_getElem? hevic_get) hevic_addr failed
                  · funext a
                    simp [q_base, hobs, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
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
              case owedNsPerm =>
                exact hns_perm'
              case nsTimesBound =>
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
              case nsUnheldLe =>
                intro u hu
                have hnu : s'.nd.ns_unheld = whenMax s.nd.ns_unheld evic.ns_spaced_from := by rw [hs'_nd]
                rw [hnu] at hu; rw [hs2_keep.now]
                exact whenMax_le_bound s.nd.ns_unheld evic.ns_spaced_from s.now.val inv.ns_unheld_le
                  (inv.cache_fields evic hevic_mem (hevic_addr ▸ haddr_nz)).spaced_le u hu
              case cacheSpacedLeSince =>
                intro n hn hnz l hl
                have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
                rw [hcs, hc_val] at hn
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
                by_cases hja : j = at0.val
                · subst hja; rw [List.getElem_set_self] at hnz; simp [nd.NO_NEIGHBOUR6] at hnz
                · rw [List.getElem_set_ne (Ne.symm hja)] at hnz hl ⊢
                  exact inv.cache_spaced_le_since _ (List.getElem_mem (by simpa using hj)) hnz l hl
              case routersNodup =>
                rw [hs'_nd, hs12_keep.nd_routers]; exact hr_nodup1
              case routersEq =>
                intro a; rw [hs'_nd]; exact hqb_routers a
              case routerPlaces =>
                rw [hs'_nd]; exact hqb_places
              case routersFields =>
                rw [hs'_nd, hs12_keep.nd_routers, hs2_keep.now]; exact hr_f1
              case destsNodup =>
                rw [hs'_nd, hs12_keep.nd_dests]; exact hd_nodup1
              case destsNonmcast =>
                rw [hs'_nd, hs12_keep.nd_dests]; exact hd_nm1
              case destsEq =>
                intro a; rw [hs'_nd]; exact hqb_dests a
              case dueBoundFld =>
                obtain ⟨d1, d2, d3, d4⟩ := inv.due_bound
                refine ⟨by rw [hs'_nd, hs2_keep.due]; exact d1,
                  by rw [hs'_nd, hs2_keep.due]; exact d2, ?_,
                  by rw [hs'_nd, hs12_keep.nd_routers, hs2_keep.due]; exact hr_due1⟩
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
                  exact hb hwn))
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
        · simp only [hz] at hfp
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
          fun nb' hnb' _ _ => by rw [hs2_keep.nd_cache] at hnb'; exact hnb', ?_, ?_, (fun _ h _ => by cases h),
          hs2_olen.2,
          (fun hr hq => by
            obtain ⟨hs1_id, hs2_id⟩ := hs2_no_unr.2 hr hq
            rw [hs2_id]; exact ⟨rfl, rfl, rfl, le_refl _, Or.inl ⟨rfl, rfl⟩⟩),
          (fun _ h _ => by cases h),
          fun nb' hnb' hna => by
            rw [hs2_keep.nd_cache] at hnb'
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb'
            have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
            exact absurd hna (hat0_ne j (by omega) _ (List.getElem?_eq_getElem hj))⟩
        · intro nb' hnb' hna
          rw [hs2_keep.nd_cache] at hnb'
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb'
          have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
          exact absurd hna (hat0_ne j (by omega) _ (List.getElem?_eq_getElem hj))
        · intro r hr hrz
          rw [hs12_keep.nd_routers] at hr
          exact routers_mem_of_find?_eq inv (routers_len_2 s1.nd) hr_nodup1 address actions hr_eq1 r hr hrz
      have hinv_m := inv.with_missedDeadline m (by intro h; unfold _root_.Link.Calls.missedAt at hm; exact hm.mpr (Or.inl h))
      obtain ⟨dr, lv, hp, hd, hl⟩ := hs2_nd
      exact
        (LinkStateFrame.inv_frame hinv_m [.owed, .owedStart, .owedLen, .owedUp, .owedUpLen, .ndRouters, .ndGeneration, .ndDests] [.ndFailedUntil, .ndRouters, .ndRouterPlaces, .ndDest, .ndOwedNa, .ndOwedUp]
          (by frame_same using hs2_keep)
          (by
            have serial : q_base.nd.resolutionSerial = q.nd.resolutionSerial := by
              simp [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
            frame_same [serial, hqb_keep.arp, hqb_keep.addrs4, hqb_keep.missed_deadline, hqb_arp, hqb_own, hqb_cache, hqb_keep.own, hqb_keep.dups, hqb_keep.started, hqb_keep.dad_times, hqb_since, hqb_sent, hqb_ns, hqb_keep.ns_times, hqb_keep.retrans_changed_at, hqb_keep.vars, hqb_keep.enabled, hqb_keep.rs, hqb_keep.ras])
          (by
            state_frame_rest
            case owedStartLt =>
              exact hs2_ost
            case owedLenLe =>
              exact hs2_olen.1
            case owedArpRel =>
              rw [hqb_keep.arp, hs2_keep.address]; exact hs2_arp
            case deferredNowFresh =>
              exact hs2_dnf
            case owedNdRel =>
              exact ⟨dr, lv, hp, fun x hx => Or.inl (by rw [hqb_keep.missed_deadline]; exact hd x hx), by
                  rw [hs2_keep.address]
                  have hqb_arp : q_base.arp = q.arp := hqb_keep.arp
                  have hqb_own : q_base.nd.own = q.nd.own := hqb_keep.own
                  exact hl.imp fun _ _ h => by simpa [NdNaRel, _root_.Link.Calls.NdState.assigned, hqb_arp, hqb_own, hqb_cache] using h⟩
            case owedUpLenLe =>
              exact hs2_ulen
            case owedUpEq =>
              exact hs2_upeq
            case ndCooldown =>
              rw [hs2_nd_eq, hs2_keep.now]
              cases hobs : observed
              · intro addr valid deadline live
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
            case routersNodup =>
              rw [hs12_keep.nd_routers]; exact hr_nodup1
            case routersEq =>
              exact hqb_routers
            case routerPlaces =>
              exact hqb_places
            case routersFields =>
              rw [hs12_keep.nd_routers, hs2_keep.now]; exact hr_f1
            case destsNodup =>
              rw [hs12_keep.nd_dests]; exact hd_nodup1
            case destsNonmcast =>
              rw [hs12_keep.nd_dests]; exact hd_nm1
            case destsEq =>
              exact hqb_dests
            case dueBoundFld =>
              obtain ⟨d1, d2, d3, d4⟩ := inv.due_bound
              exact ⟨by rw [hs2_nd_eq, hs2_keep.due]; exact d1,
                by rw [hs2_nd_eq, hs2_keep.due]; exact d2,
                by rw [hs2_nd_eq, hs2_keep.due]; exact d3,
                by rw [hs12_keep.nd_routers, hs2_keep.due]; exact hr_due1⟩))
structure Apply6Pre (c : _root_.Link.Calls.Config) (s : ArrayLink)
    (q : _root_.Link.Calls.State) (address : U128) (en : nd.Entry)
    (actions : nd.Actions) (confirmed : discovery.Confirmed) (m observed : Bool)
    (h12 : Apply6Step12 c s q address (some en) actions confirmed m) where
  at1 : Usize
  s3 : ArrayLink
  place : nd.Neighbour6
  serial : U64
  es_col : List _root_.Link.Calls.Ev
  q_col : _root_.Link.Calls.State
  hpre_run : ∀ s', discovery.Link.finish_apply6 Mem
    { s3 with resolution_serial := serial } s.now at1 place = ok s' →
    discovery.Link.apply6 Mem s s.now address (some en) actions confirmed = ok s'
  hat1_lt8 : at1.val < 8
  hs3_eq : s3 = { h12.s2 with owed_up := s3.owed_up, owed_up_len := s3.owed_up_len, nd := { h12.s2.nd with ns_unheld := s3.nd.ns_unheld } }
  hs3_ulen : s3.owed_up_len.val ≤ 32
  hs3_up_le : h12.s2.owed_up_len.val ≤ s3.owed_up_len.val
  hs3_up_step :
    (s3.owed_up = h12.s2.owed_up ∧ s3.owed_up_len = h12.s2.owed_up_len) ∨
    (s3.owed_up_len.val = h12.s2.owed_up_len.val + 1 ∧
      ∃ nb ∈ s.nd.cache.val, isPendingNd nb = true ∧ s.nd.cache.val[at1.val]? = some nb ∧
        nb.address ≠ address)
  hs3_upeq : q_col.nd.owedUp = (ringElems s3.owed_up.val s3.owed_up_start.val s3.owed_up_len.val 32).map readOwedUp
  hpl_addr : place.address = address
  hpl_entry : place.entry = en
  hruns_col : Machines.Rfc.Runs (fun x => x = apply6QBase s q address (some en) actions confirmed m observed) (_root_.Link.Calls.Step c) es_col q_col
  hsil_col : ∀ e ∈ es_col, ∃ cl a, a ≠ ip6Of address ∧ e = .evict s.now.val cl a
  hes_col_le : es_col.length ≤ 1
  hqcol_f :
    let q_base := apply6QBase s q address (some en) actions confirmed m observed
    Apply6ProtocolFields q q_base q_col (m = true)
  hact_le' : activeCount (s.nd.cache.val.set at1.val place) ≤ 8
  hother_ne : ∀ j < 8, j ≠ at1.val → ∀ nb, s.nd.cache.val[j]? = some nb → nb.address ≠ address
  hcache_eq' : ∀ a, q_col.nd.cache a =
    ((s.nd.cache.val.set at1.val place).find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = a))).bind (fun n => if n.failed then none else some (readEntry n.entry))
  hfields' : ∀ n ∈ s.nd.cache.val.set at1.val place, n.address ≠ 0#u128 →
    CacheFields s.now.val (cacheDeadline s.nd n) (q_col.nd.since (ip6Of n.address)) (q_col.nd.sent (ip6Of n.address)) n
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
  serial_matches : (apply6QBase s q address (some en) actions confirmed m observed).nd.resolutionSerial =
    serial.val
  serial_nonzero : serial ≠ 0#u64
  token_nonzero : en.reach = .Incomplete → place.resolution ≠ 0#u64
  hcooldown_col : NdCooldownInv (s.nd.cache.val.set at1.val place) s.now.val q_col.nd

/-- Removing a neighbour without adding an entry leaves the resolution
serial unchanged. -/
theorem apply6_remove_keeps_resolution_serial
    {c : _root_.Link.Calls.Config} {s s' : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (address : U128) (nonzero : address ≠ 0#u128)
    (m : Bool) (missed : _root_.Link.Calls.missedAt c q.nd s.now.val m)
    (due : ∀ row ∈ s.nd.cache.val, row.address = address → row.failed = true → row.deadline.val ≤ s.now.val)
    (run : discovery.Link.apply6 Mem s s.now address none nd.NO_ACTIONS discovery.Confirmed.No = ok s') :
    s'.resolution_serial = s.resolution_serial := by
  obtain ⟨setup⟩ := apply6_step12 inv address none nd.NO_ACTIONS discovery.Confirmed.No m missed nonzero
    (by simp [LinkEffect.no_actions_eq]) (by simp [LinkEffect.no_actions_eq])
  obtain ⟨next, _, _, returned, shape, _⟩ :=
    apply6_none_branch inv address nd.NO_ACTIONS discovery.Confirmed.No m missed nonzero
      ⟨by simp [LinkEffect.no_actions_eq], by simp [LinkEffect.no_actions_eq]⟩ setup false (fun _ => due)
  have nextEq := Library.ok_inj (returned.symm.trans run)
  subst s'
  have serial := congrArg (fun link : ArrayLink => link.resolution_serial) shape
  exact serial

private theorem apply6_dl_comp (s : ArrayLink) (en : nd.Entry) :
    ∃ dl_new : U64,
      LinkEffect.Apply6Deadline s.now s.nd.reachable_ms en.reach dl_new ∧
      dl_new.val = match en.reach with
        | .Reachable => activeAt (s.now.val + s.nd.reachable_ms.val)
        | .Delay => activeAt (s.now.val + 5000)
        | _ => U64.max := by
  cases hrc : en.reach with
  | Incomplete => exact ⟨core.num.U64.MAX, .incomplete rfl, u64_max_val⟩
  | Stale => exact ⟨core.num.U64.MAX, .stale rfl, u64_max_val⟩
  | Probe => exact ⟨core.num.U64.MAX, .probe rfl, u64_max_val⟩
  | Reachable =>
    obtain ⟨dl, hdl, hdlv, _⟩ := active_at_val (core.num.U64.saturating_add s.now s.nd.reachable_ms)
    refine ⟨dl, .reachable rfl hdl, ?_⟩
    rw [hdlv, Library.u64_saturating_add_val]; unfold activeAt; simp only [u64_max_nat]; omega
  | Delay =>
    obtain ⟨dl, hdl, hdlv, _⟩ := active_at_val (core.num.U64.saturating_add s.now nd.DELAY_FIRST_PROBE_TIME_MS)
    refine ⟨dl, .delay rfl hdl, ?_⟩
    rw [hdlv, Library.u64_saturating_add_val]; unfold activeAt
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
    (h12 : Apply6Step12 c s q address (some en) actions confirmed m)
    (hfresh : h12.at0 = 8#usize)
    (room : en.reach = .Incomplete → s.resolution_serial ≠ core.num.U64.MAX)
    (hvictim8 : ∀ v, nd.Nd.victim Mem h12.s2.nd (apply6ClaimVal h12.s2 address actions.solicit) = ok v → v.val < 8)
    (hgiveup_room : ∀ v, nd.Nd.victim Mem h12.s2.nd (apply6ClaimVal h12.s2 address actions.solicit) = ok v →
      ∀ nb, h12.s2.nd.cache.val[v.val]? = some nb → nb.address ≠ 0#u128 →
      nb.entry.reach = .Incomplete → nb.failed = false → h12.s2.owed_up_len.val < 32) :
    Nonempty (Apply6Pre c s q address en actions confirmed m observed h12) := by
        let q_base := apply6QBase s q address (some en) actions confirmed m observed
        let s2 := h12.s2
        let at0 := h12.at0
        have hs2_keep := h12.hs2_keep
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
        let claim := apply6ClaimVal s2 address actions.solicit
        have hclaim_run : discovery.Link.claim_of Mem s2 address actions.solicit = ok claim :=
          claim_of_spec s2 address actions.solicit
        obtain ⟨at1, victim_post⟩ := victim_spec s2.nd claim
        have hat1 := victim_post.run
        have hat1_lt_spec := victim_post.found
        have hat1_lt8 : at1.val < 8 := hvictim8 at1 hat1
        have hat1_ne8 : at1 ≠ 8#usize := fun e => by
          have : at1.val = 8 := by rw [e]; rfl
          omega
        obtain ⟨before, hbef_get2, hbef_kind⟩ := hat1_lt_spec hat1_lt8
        have hbef_get : s.nd.cache.val[at1.val]? = some before := by
          rwa [hs2_keep.nd_cache] at hbef_get2
        have hbef_el : s.nd.cache.val[at1.val]'(by rw [cache_len_8]; exact hat1_lt8) = before := by
          have h := List.getElem?_eq_getElem (by rw [cache_len_8]; exact hat1_lt8 : at1.val < s.nd.cache.val.length)
          rw [hbef_get] at h; exact Option.some.inj h.symm
        obtain ⟨before0, hbef0, hbef0v⟩ := LinkStationSend.ok_of_spec
          (Slice.index_usize_spec s2.nd.cache.to_slice at1 (by simp [Slice.length, Array.val_to_slice]; exact hat1_lt8))
        have hbef0_eq : before0 = before := by
          have hc2 : s2.nd.cache = s.nd.cache := hs2_keep.nd_cache
          simp only [Array.val_to_slice, hc2] at hbef0v; rw [hbef0v, hbef_el]
        rw [hbef0_eq] at hbef0
        -- Sub-branch on `before.address ≠ 0` (claim-based eviction -> `Step.evict` + `give_up_place` + `note_ns_evicted`)
        have hcol : ∃ (s3 : ArrayLink) (es_col : List _root_.Link.Calls.Ev) (q_col : _root_.Link.Calls.State),
            LinkEffect.Apply6Evict Mem s2 true before s3 ∧
            s3 = { s2 with owed_up := s3.owed_up, owed_up_len := s3.owed_up_len, nd := { s2.nd with ns_unheld := s3.nd.ns_unheld } } ∧
            s3.owed_up_len.val ≤ 32 ∧
            s2.owed_up_len.val ≤ s3.owed_up_len.val ∧
            ((s3.owed_up = s2.owed_up ∧ s3.owed_up_len = s2.owed_up_len) ∨
              (s3.owed_up_len.val = s2.owed_up_len.val + 1 ∧
                ∃ nb ∈ s.nd.cache.val, isPendingNd nb = true ∧ s.nd.cache.val[at1.val]? = some nb ∧
                  nb.address ≠ address)) ∧
            q_col.nd.owedUp = (ringElems s3.owed_up.val s3.owed_up_start.val s3.owed_up_len.val 32).map readOwedUp ∧
            Machines.Rfc.Runs (fun x => x = q_base) (_root_.Link.Calls.Step c) es_col q_col ∧
            (∀ e ∈ es_col, ∃ cl a, a ≠ ip6Of address ∧ e = .evict s.now.val cl a) ∧
            es_col.length ≤ 1 ∧
            Apply6ProtocolFields q q_base q_col (m = true) ∧
            (∀ a, q_col.nd.cache a =
              if before.address ≠ 0#u128 ∧ a = ip6Of before.address then none else q_base.nd.cache a) ∧
            (∀ a, a ≠ ip6Of before.address ∨ before.address = 0#u128 →
              q_col.nd.since a = q_base.nd.since a ∧ q_col.nd.sent a = q_base.nd.sent a) ∧
            q_col.nd.owedNs = (if before.address ≠ 0#u128 then
              q_base.nd.owedNs.filter (fun p => if p.1 = ip6Of before.address then false else true)
              else q_base.nd.owedNs) ∧
            (∀ a, q_col.nd.failedUntil (ip6Of a) =
              if before.address ≠ 0#u128 ∧ before.failed = true ∧ s.now.val < before.deadline.val ∧ a = before.address
              then none else q_base.nd.failedUntil (ip6Of a)) ∧
            (∀ a t, t ∈ q.nd.nsTimes a →
              (∃ n ∈ s.nd.cache.val.set at1.val nd.NO_NEIGHBOUR6, n.address ≠ 0#u128 ∧ ip6Of n.address = a ∧
                ∃ l : U64, n.ns_spaced_from = .At l ∧ t ≤ l.val) ∨
              ((∀ n ∈ s.nd.cache.val.set at1.val nd.NO_NEIGHBOUR6, n.address ≠ 0#u128 → ip6Of n.address ≠ a) ∧
                ∃ u : U64, s3.nd.ns_unheld = .At u ∧ t ≤ u.val)) ∧
            (∀ u : U64, s3.nd.ns_unheld = .At u → u.val ≤ s.now.val) := by
          by_cases hbnz : before.address ≠ 0#u128
          · have hbef_ne_addr : before.address ≠ address := hnot_in at1.val hat1_lt8 before hbef_get
            have hbef_ne_ip : ip6Of before.address ≠ ip6Of address := fun e => hbef_ne_addr (ip6Of_inj e)
            obtain ⟨hnr_run, hrank_le⟩ : nd.Nd.is_router Mem s2.nd before.address = ok false ∧
                (LinkEffect.placeRankValue before).val ≤ (LinkEffect.claimMostValue claim).val := by
              rcases hbef_kind with h0 | hok
              · exact absurd h0 hbnz
              · exact hok
            have listed (target : U128) :
                (q_base.nd.routers (ip6Of target)).isSome =
                  decide (target ≠ 0#u128 ∧ ∃ r ∈ s2.nd.routers.val, r.address = target) := by
              apply Bool.eq_iff_iff.mpr
              rw [h12.hqb_routers, Option.isSome_map]
              simp only [List.find?_isSome, Bool.and_eq_true, bne_iff_ne,
                decide_eq_true_eq, ne_eq]
              constructor
              · rintro ⟨r, member, nonzero, same⟩
                have addr := ip6Of_inj same
                exact ⟨addr ▸ nonzero, r, member, addr⟩
              · rintro ⟨nonzero, r, member, rfl⟩
                exact ⟨r, member, nonzero, rfl⟩
            have hnot_router : (q_base.nd.routers (ip6Of before.address)).isNone = true := by
              rw [is_router_spec, ok.injEq] at hnr_run
              exact Option.isSome_eq_false_iff.mp ((listed before.address).trans hnr_run)
            have claimAllowed :
                (readEvictClaim (ip6Of address) claim).Allowed q_base.nd (ip6Of before.address) := by
              dsimp only [claim, apply6ClaimVal]
              by_cases router : address ≠ 0#u128 ∧ ∃ r ∈ s2.nd.routers.val, r.address = address
              · rw [ite_eq_left (decide_eq_true router)]
                exact ⟨hbef_ne_ip.symm, (listed address).trans (decide_eq_true router)⟩
              · rw [ite_eq_right (fun listed => Bool.false_ne_true ((decide_eq_false router).symm.trans listed))]
                have absent : (q_base.nd.routers (ip6Of address)).isNone = true := by
                  exact Option.isSome_eq_false_iff.mp ((listed address).trans (decide_eq_false router))
                cases hs : actions.solicit with
                | Nothing =>
                  exact ⟨hbef_ne_ip.symm, absent⟩
                | Multicast =>
                  exact ⟨hbef_ne_ip.symm, absent, Or.inl (by
                    simp [q_base, _root_.Link.Calls.NdState.act, readActions_filter_solicit, hs, readSolicit])⟩
                | Unicast =>
                  exact ⟨hbef_ne_ip.symm, absent, Or.inr (by
                    simp [q_base, _root_.Link.Calls.NdState.act, readActions_filter_solicit, hs, readSolicit])⟩
            have hbef_mem : before ∈ s.nd.cache.val := List.mem_of_getElem? hbef_get
            have hbef_find : s.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = ip6Of before.address)) = some before := by
              obtain ⟨p, place_post⟩ := place_spec s.nd before.address
              have hiff := cache_find_iff_place s.nd before.address p place_post.idx_le place_post.zero_full place_post.found place_post.no_dup
              have hp_eq : p.val = at1.val := by
                by_contra hne
                by_cases hlt : p.val < 8
                · obtain ⟨_, nb, hnb_get, hnb_addr⟩ := place_post.found hlt
                  exact inv.cache_nodup p.val at1.val hlt hat1_lt8 hne nb before hnb_get hbef_get (hnb_addr ▸ hbnz) hbnz hnb_addr
                · exact place_post.no_dup hbnz at1.val (by omega) before hbef_get rfl
              rw [hiff, ite_eq_left_of_eq_true _ _ (eq_true (by omega)), hp_eq, hbef_get]
            have hcol_at : q_base.at s.now.val = q_base := state_at_self q_base s.now.val inv.clock_eq
            have hns_bound_note : ∀ (s3 : ArrayLink),
                s3.nd.ns_unheld = whenMax s2.nd.ns_unheld before.ns_spaced_from →
                (∀ a t, t ∈ q.nd.nsTimes a →
                  (∃ n ∈ s.nd.cache.val.set at1.val nd.NO_NEIGHBOUR6, n.address ≠ 0#u128 ∧ ip6Of n.address = a ∧
                    ∃ l : U64, n.ns_spaced_from = .At l ∧ t ≤ l.val) ∨
                  ((∀ n ∈ s.nd.cache.val.set at1.val nd.NO_NEIGHBOUR6, n.address ≠ 0#u128 → ip6Of n.address ≠ a) ∧
                    ∃ u : U64, s3.nd.ns_unheld = .At u ∧ t ≤ u.val)) ∧
                (∀ u : U64, s3.nd.ns_unheld = .At u → u.val ≤ s.now.val) := by
              intro s3 hnu_s3
              have hnu : s3.nd.ns_unheld = whenMax s.nd.ns_unheld before.ns_spaced_from := by
                rw [hnu_s3, hs2_keep.nd_ns_unheld]
              refine ⟨fun a t ht => ?_, fun u hu => ?_⟩
              · rcases inv.nsTimes_bound a t ht with ⟨nb, hnb, hnbz, hnba, l, hnl, htl⟩ | ⟨hnc, u, hu, htu⟩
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
              · rw [hnu] at hu
                exact whenMax_le_bound _ _ s.now.val inv.ns_unheld_le
                  (inv.cache_fields before hbef_mem hbnz).spaced_le u hu
            have hqb_ns_no_before : before.want_ns = .Nothing →
                ∀ act, (ip6Of before.address, act) ∉ q_base.nd.owedNs := by
              intro hwn act hp
              dsimp only [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry] at hp
              rcases List.mem_append.mp hp with hp1 | hp2
              · have hmem := inv.owedNs_perm.subset (List.mem_of_mem_filter hp1)
                obtain ⟨nb, hnb, hfp⟩ := List.mem_filterMap.mp hmem
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
                by_cases hz : ((s.nd.cache.val[j]'hj).address == 0#u128) = true
                · simp [hz] at hfp
                · simp only [hz] at hfp
                  have hnbz : (s.nd.cache.val[j]'hj).address ≠ 0#u128 := by simpa using hz
                  by_cases hja : j = at1.val
                  · subst hja; rw [hbef_el] at hfp; simp [hwn, readSolicit] at hfp
                  · have hne_b := inv.cache_nodup j at1.val hj8 hat1_lt8 hja _ _ (List.getElem?_eq_getElem hj) hbef_get hnbz hbnz
                    cases hwn' : (s.nd.cache.val[j]'hj).want_ns <;> simp [readSolicit, hwn'] at hfp
                    all_goals exact hne_b (ip6Of_inj hfp.1)
              · obtain ⟨_, _, hpair⟩ := List.mem_map.mp hp2
                exact hbef_ne_ip (congrArg Prod.fst hpair).symm
            cases hbf : before.failed with
            | true =>
              -- Failed row: rank 5 forces `claim = .Router`; `give_up_place` is idle.
              have hcl_r : claim = .Router := by
                cases hcl : claim with
                | Router => rfl
                | Peer | Send =>
                  simp [hcl, hbf, LinkEffect.placeRankValue, LinkEffect.claimMostValue] at hrank_le
              have hgive : discovery.Link.give_up_place Mem s2 before = ok (true, s2) :=
                (LinkEffect.give_up_place_effect Mem s2 before true s2).mpr (.idle (by simp [hbf]))
              let s3 : ArrayLink := { s2 with nd := { s2.nd with ns_unheld := whenMax s2.nd.ns_unheld before.ns_spaced_from } }
              have hnote : discovery.Link.note_ns_evicted Mem s2 before.ns_spaced_from = ok s3 :=
                note_ns_evicted_spec s2 before.ns_spaced_from
              have hbef_q_none : q_base.nd.cache (ip6Of before.address) = none := by
                dsimp only [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
                rw [ite_eq_right_of_eq_false _ _ (eq_false hbef_ne_ip), inv.cache_eq, hbef_find]
                simp [hbf]
              have hbef_wn : before.want_ns = .Nothing := (inv.cache_failed before hbef_mem hbnz hbf).2.1
              have hfilt_id : q_base.nd.owedNs.filter (fun p => if p.1 = ip6Of before.address then false else true) = q_base.nd.owedNs := by
                rw [List.filter_eq_self]; intro p hp
                by_cases he : p.1 = ip6Of before.address
                · exfalso; exact hqb_ns_no_before hbef_wn p.2 (by rw [← he]; exact hp)
                · simp [he]
              by_cases hlive_cd : s.now.val < before.deadline.val
              · -- Live cooldown: emit `.evict s.now.val (.router (ip6Of address)) (ip6Of before.address)` (cooldown branch)
                have hcd_some : q_base.nd.failedUntil (ip6Of before.address) = some before.deadline.val := by
                  rw [apply6QBase_failedUntil]
                  simp only [hbef_ne_addr, and_false, ↓reduceIte]
                  exact (inv.nd_cooldown before.address hbnz before.deadline.val hlive_cd).mpr
                    ⟨before, hbef_mem, rfl, hbf, rfl⟩
                obtain ⟨m_ev, hm_ev⟩ := _root_.Link.Calls.exists_missedAt c q_base.nd s.now.val
                have hm_mono : m = true → m_ev = true := fun h => hm_ev.mpr (Or.inl h)
                let q_col : _root_.Link.Calls.State :=
                  { q_base.at s.now.val with nd := { q_base.nd with
                      failedUntil := fun x => if x = ip6Of before.address then none else q_base.nd.failedUntil x
                      missedDeadline := m_ev } }
                have hstep_ev : _root_.Link.Calls.Step c q_base (.evict s.now.val (.router (ip6Of address)) (ip6Of before.address)) q_col :=
                  LinkStep.evict_iff.mpr ⟨m_ev, {
                    clock_le := by rw [hqb_keep.arp, inv.clock_eq]
                    enabled := inv.allowClaimEviction_eq
                    not_router := hnot_router
                    claim_allowed := by simpa only [hcl_r, readEvictClaim] using claimAllowed
                    missed := hm_ev
                    body := Or.inr (Or.inr ⟨hbef_q_none, by rw [hcd_some]; rfl, rfl⟩) }⟩
                have hns_b := hns_bound_note s3 rfl
                refine ⟨s3, [.evict s.now.val (.router (ip6Of address)) (ip6Of before.address)], q_col,
                  .note rfl hbnz hgive hnote, rfl, h12.hs2_ulen, le_refl _, Or.inl ⟨rfl, rfl⟩,
                  h12.hs2_upeq, runs_single_step hstep_ev,
                  fun e he => by simp at he; subst he; exact ⟨.router (ip6Of address), ip6Of before.address, fun h => hbef_ne_addr (ip6Of_inj h), rfl⟩,
                  by simp,
                  ⟨by dsimp only [q_col]; rw [hcol_at], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                    rfl, rfl, rfl, rfl, inv.ipv6_enabled, rfl, rfl, hm_mono, rfl, rfl, rfl⟩,
                  fun a => by
                    dsimp only [q_col]
                    by_cases ha : a = ip6Of before.address
                    · subst ha; simp [hbnz, hbef_q_none]
                    · simp [ha],
                  fun _ _ => ⟨rfl, rfl⟩,
                  by dsimp only [q_col]; rw [ite_eq_left hbnz, hfilt_id],
                  fun a => by
                    dsimp only [q_col]
                    by_cases ha : a = before.address
                    · subst ha; simp [hbnz, hlive_cd]
                    · have hip : ip6Of a ≠ ip6Of before.address := fun e => ha (ip6Of_inj e)
                      simp [ha, hip],
                  hns_b.1, hns_b.2⟩
              · -- Elapsed cooldown: no model step needed
                have hns_b := hns_bound_note s3 rfl
                refine ⟨s3, [], q_base, .note rfl hbnz hgive hnote, rfl, h12.hs2_ulen, le_refl _, Or.inl ⟨rfl, rfl⟩,
                  h12.hs2_upeq, .nil rfl, by simp, by simp,
                  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, inv.ipv6_enabled, rfl, rfl, id, rfl, rfl, rfl⟩,
                  fun a => by
                    by_cases ha : a = ip6Of before.address
                    · subst ha; simp [hbnz, hbef_q_none]
                    · simp [ha],
                  fun _ _ => ⟨rfl, rfl⟩,
                  by rw [ite_eq_left hbnz, hfilt_id],
                  fun a => by simp [hlive_cd],
                  hns_b.1, hns_b.2⟩
            | false =>
              -- Live row (`before.failed = false`): `q_base.nd.cache (ip6Of before.address) = some (readEntry before.entry)`
              have hbef_q : q_base.nd.cache (ip6Of before.address) = some (readEntry before.entry) := by
                dsimp only [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
                rw [ite_eq_right_of_eq_false _ _ (eq_false hbef_ne_ip), inv.cache_eq, hbef_find]
                simp [hbf]
              obtain ⟨m_ev, hm_ev⟩ := _root_.Link.Calls.exists_missedAt c q_base.nd s.now.val
              have hm_mono : m = true → m_ev = true := fun h => hm_ev.mpr (Or.inl h)
              cases hbr : before.entry.reach with
              | Incomplete =>
                -- Resolving row: rank 1 forces `claim = .Send ∨ claim = .Router`; `give_up_place` queues `Unreachable`
                have hcl_sr : claim = .Send ∨ claim = .Router := by
                  cases hcl : claim with
                  | Send => exact Or.inl rfl
                  | Router => exact Or.inr rfl
                  | Peer =>
                    simp [hcl, hbf, hbr, LinkEffect.placeRankValue, LinkEffect.claimMostValue] at hrank_le
                have hroom : s2.owed_up_len.val < 32 := hgiveup_room at1 hat1 before hbef_get2 hbnz hbr hbf
                obtain ⟨s2', qpost⟩ := queue_up_spec s2 (.Unreachable before.address before.resolution) 32#usize
                  h12.hs2_ust (by decide) hroom
                have hgive : discovery.Link.give_up_place Mem s2 before = ok (true, s2') :=
                  (LinkEffect.give_up_place_effect Mem s2 before true s2').mpr
                    (.resolving hbr hbf (up_capacity_spec s2) qpost.run)
                let s3 : ArrayLink := { s2' with nd := { s2'.nd with ns_unheld := whenMax s2'.nd.ns_unheld before.ns_spaced_from } }
                have hnote : discovery.Link.note_ns_evicted Mem s2' before.ns_spaced_from = ok s3 :=
                  note_ns_evicted_spec s2' before.ns_spaced_from
                have hs3_eq_s2 : s3 = { s2 with owed_up := s3.owed_up, owed_up_len := s3.owed_up_len, nd := { s2.nd with ns_unheld := s3.nd.ns_unheld } } := by
                  dsimp only [s3]; rw [qpost.frame]
                have hroom_q : !(c.resolutionOwedUp.any (· ≤ q_base.nd.owedUp.length)) = true := by
                  rw [inv.maxResolutionOwedUp_eq, h12.hs2_upeq]
                  simp only [List.length_map, ringElems, List.length_range, Option.any_some]
                  change !(decide (32 ≤ s2.owed_up_len.val)) = true
                  rw [decide_eq_false (Nat.not_le.mpr hroom)]; rfl
                let n1 := q_base.nd.setEntry s.now.val (ip6Of before.address) none false
                let q_col : _root_.Link.Calls.State :=
                  { q_base.at s.now.val with nd := { n1 with
                      owedUp := n1.owedUp ++ [_root_.Link.Calls.Up.unreachable (ip6Of before.address).toList]
                      missedDeadline := m_ev } }
                have hstep_ev : _root_.Link.Calls.Step c q_base (.evict s.now.val (readEvictClaim (ip6Of address) claim) (ip6Of before.address)) q_col := by
                  refine LinkStep.evict_iff.mpr ⟨m_ev, {
                    clock_le := by rw [hqb_keep.arp, inv.clock_eq]
                    enabled := inv.allowClaimEviction_eq
                    not_router := hnot_router
                    claim_allowed := claimAllowed
                    missed := hm_ev
                    body := ?_ }⟩
                  rcases hcl_sr with hcl | hcl <;> rw [hcl]
                  · exact Or.inr ⟨readEntry before.entry, hbef_q, by simp [readEntry, readReach, hbr], hroom_q, rfl⟩
                  · exact Or.inl ⟨readEntry before.entry, hbef_q, by simp [readEntry, readReach, hbr], hroom_q, rfl⟩
                have hs3_upeq : q_col.nd.owedUp = (ringElems s3.owed_up.val s3.owed_up_start.val s3.owed_up_len.val 32).map readOwedUp := by
                  change q_base.nd.owedUp ++ [_root_.Link.Calls.Up.unreachable (ip6Of before.address).toList] = _
                  rw [h12.hs2_upeq]
                  have hs3_ring : (ringElems s3.owed_up.val s3.owed_up_start.val s3.owed_up_len.val 32).map readOwedUp =
                      (ringElems s2'.owed_up.val s2'.owed_up_start.val s2'.owed_up_len.val 32).map readOwedUp := rfl
                  rw [hs3_ring, qpost.ring, List.map_append, List.map_singleton]; rfl
                have hpend_bef : isPendingNd before = true := by
                  simp [isPendingNd, hbnz, hbf, hbr]
                have hns_b := hns_bound_note s3 (by dsimp only [s3]; rw [qpost.frame])
                refine ⟨s3, [.evict s.now.val (readEvictClaim (ip6Of address) claim) (ip6Of before.address)], q_col,
                  .note rfl hbnz hgive hnote, hs3_eq_s2, by change s2'.owed_up_len.val ≤ 32; have := qpost.len_eq; omega,
                  by change s2.owed_up_len.val ≤ s2'.owed_up_len.val; have := qpost.len_eq; omega,
                  Or.inr ⟨by change s2'.owed_up_len.val = s2.owed_up_len.val + 1; exact qpost.len_eq,
                    before, hbef_mem, hpend_bef, hbef_get, hbef_ne_addr⟩,
                  hs3_upeq, runs_single_step hstep_ev,
                  fun e he => by simp at he; subst he; exact ⟨readEvictClaim (ip6Of address) claim, ip6Of before.address, fun h => hbef_ne_addr (ip6Of_inj h), rfl⟩,
                  by simp,
                  ⟨by dsimp only [q_col]; rw [hcol_at], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                    rfl, rfl, rfl, rfl, inv.ipv6_enabled, rfl, rfl, hm_mono, rfl, rfl, rfl⟩,
                  fun a => by dsimp only [q_col, n1, _root_.Link.Calls.NdState.setEntry]; simp [hbnz],
                  fun a ha => by
                    have hne : a ≠ ip6Of before.address := ha.resolve_right hbnz
                    simp [q_col, n1, _root_.Link.Calls.NdState.setEntry, hne],
                  by simp [q_col, n1, _root_.Link.Calls.NdState.setEntry, hbnz],
                  fun a => by simp [q_col, n1, _root_.Link.Calls.NdState.setEntry],
                  hns_b.1, hns_b.2⟩
              | Stale | Reachable | Delay | Probe =>
                -- Non-incomplete live row: `give_up_place` is idle; emit `.evict` with `setEntry none`
                have hgive : discovery.Link.give_up_place Mem s2 before = ok (true, s2) :=
                  (LinkEffect.give_up_place_effect Mem s2 before true s2).mpr (.idle (by simp [hbr]))
                let s3 : ArrayLink := { s2 with nd := { s2.nd with ns_unheld := whenMax s2.nd.ns_unheld before.ns_spaced_from } }
                have hnote : discovery.Link.note_ns_evicted Mem s2 before.ns_spaced_from = ok s3 :=
                  note_ns_evicted_spec s2 before.ns_spaced_from
                let q_col : _root_.Link.Calls.State :=
                  { q_base.at s.now.val with nd := { q_base.nd.setEntry s.now.val (ip6Of before.address) none false with
                      missedDeadline := m_ev } }
                have hstep_ev : _root_.Link.Calls.Step c q_base (.evict s.now.val (readEvictClaim (ip6Of address) claim) (ip6Of before.address)) q_col := by
                  refine LinkStep.evict_iff.mpr ⟨m_ev, {
                    clock_le := by rw [hqb_keep.arp, inv.clock_eq]
                    enabled := inv.allowClaimEviction_eq
                    not_router := hnot_router
                    claim_allowed := claimAllowed
                    missed := hm_ev
                    body := ?_ }⟩
                  have hmk_stale : claim = .Peer ∨ claim = .Send →
                      ∃ en0, q_base.nd.cache (ip6Of before.address) = some en0 ∧ en0.reach = .stale ∧
                        (ip6Of before.address, .multicastNs) ∉ q_base.nd.owedNs ∧
                        (ip6Of before.address, .unicastNs) ∉ q_base.nd.owedNs ∧
                        q_col = { q_base.at s.now.val with nd := { q_base.nd.setEntry s.now.val (ip6Of before.address) none false with missedDeadline := m_ev } } := by
                    intro hps
                    have hst : before.entry.reach = .Stale := by
                      first
                      | exact hbr
                      | (rcases hps with hcl | hcl <;> simp [hcl, hbf, hbr, LinkEffect.placeRankValue, LinkEffect.claimMostValue] at hrank_le)
                    have hwn : before.want_ns = .Nothing := by
                      by_contra hw
                      rcases (inv.cache_fields before hbef_mem hbnz).want_ns_sent hw with ⟨_, h | h⟩ <;>
                        rw [hst] at h <;> cases h
                    exact ⟨readEntry before.entry, hbef_q, by simp [readEntry, readReach, hst],
                      hqb_ns_no_before hwn .multicastNs, hqb_ns_no_before hwn .unicastNs, rfl⟩
                  cases hcl : claim with
                  | Router =>
                    exact Or.inr (Or.inl ⟨readEntry before.entry, hbef_q, by simp [readEntry, readReach, hbr], rfl⟩)
                  | Peer =>
                    exact hmk_stale (Or.inl hcl)
                  | Send =>
                    exact Or.inl (hmk_stale (Or.inr hcl))
                have hns_b := hns_bound_note s3 rfl
                refine ⟨s3, [.evict s.now.val (readEvictClaim (ip6Of address) claim) (ip6Of before.address)], q_col,
                  .note rfl hbnz hgive hnote, rfl, h12.hs2_ulen, le_refl _, Or.inl ⟨rfl, rfl⟩,
                  h12.hs2_upeq, runs_single_step hstep_ev,
                  fun e he => by simp at he; subst he; exact ⟨readEvictClaim (ip6Of address) claim, ip6Of before.address, fun h => hbef_ne_addr (ip6Of_inj h), rfl⟩,
                  by simp,
                  ⟨by dsimp only [q_col]; rw [hcol_at], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                    rfl, rfl, rfl, rfl, inv.ipv6_enabled, rfl, rfl, hm_mono, rfl, rfl, rfl⟩,
                  fun a => by dsimp only [q_col, _root_.Link.Calls.NdState.setEntry]; simp [hbnz],
                  fun a ha => by
                    have hne : a ≠ ip6Of before.address := ha.resolve_right hbnz
                    simp [q_col, _root_.Link.Calls.NdState.setEntry, hne],
                  by simp [q_col, _root_.Link.Calls.NdState.setEntry, hbnz],
                  fun a => by simp [q_col, _root_.Link.Calls.NdState.setEntry],
                  hns_b.1, hns_b.2⟩
          · have hbz : before.address = 0#u128 := by by_contra h; exact hbnz h
            refine ⟨s2, [], q_base, .keep (by simp [hbz]), rfl, h12.hs2_ulen, le_refl _, Or.inl ⟨rfl, rfl⟩,
              h12.hs2_upeq, .nil rfl, by simp, by simp,
              ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, inv.ipv6_enabled, rfl, rfl, id, rfl, rfl, rfl⟩,
              fun a => by simp [hbz], fun _ _ => ⟨rfl, rfl⟩, by simp [hbz], fun a => by simp [hbz], ?_, ?_⟩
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
                  by rw [hs2_keep.nd_ns_unheld]; exact hu, htu⟩
            · intro u hu; rw [hs2_keep.nd_ns_unheld] at hu
              exact inv.ns_unheld_le u hu
        obtain ⟨s3, es_col, q_col, hevict_eff, hs3_eq, hs3_ulen, hs3_up_le, hs3_up_step, hs3_upeq,
          hruns_col, hsil_col, hes_col_le, hqcol_f, hqcol_cache, hqcol_ss, hqcol_ns, hqcol_cd, hns_t0, hnu_b⟩ := hcol
        let serial := LinkEffect.resolutionAfter s3.resolution_serial en.reach true
        -- A new entry's solicitations are spaced from `ns_unheld` after any eviction.
        let place : nd.Neighbour6 :=
          { address, entry := en, since := s.now, deadline := dl_new, sent := 0#u8, failed := false,
            resolution := LinkEffect.rowResolution s3.resolution_serial en.reach true before.resolution,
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
          rw [hs3_eq]; exact hs2_keep.nd_reachable_ms
        have hact_le' : activeCount (s.nd.cache.val.set at1.val place) ≤ 8 :=
          activeCount_le_eight _ (by rw [List.length_set, cache_len_8])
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
          · simp only [ha, and_false, ↓reduceIte]
            split_ifs with hb
            · rfl
            · rw [inv.cache_eq a]
        have hfields' : ∀ n ∈ s.nd.cache.val.set at1.val place, n.address ≠ 0#u128 →
            CacheFields s.now.val (cacheDeadline s.nd n) (q_col.nd.since (ip6Of n.address)) (q_col.nd.sent (ip6Of n.address)) n := by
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
            refine { since_eq := fun _ => by simp [place, hsince_p]
                     since_le := by simp [place]
                     sent_eq := fun _ => by simp [place, hsent_p]
                     sent_le := by simp [place]
                     unicast_resolved := fun hw => by obtain ⟨en', heq, hrc⟩ := hsol_reach.2 hw; cases heq; simp [place, hrc]
                     multicast_incomplete := fun hw => by obtain ⟨en', heq, hrc⟩ := hsol_reach.1 hw; cases heq; simp [place, hrc]
                     want_ns_sent := fun hw => ⟨by simp [place], by
                cases hws : actions.solicit with
                | Nothing => exact absurd hws hw
                | Multicast => obtain ⟨en', heq, hrc⟩ := hsol_reach.1 hws; cases heq; exact Or.inl hrc
                | Unicast => obtain ⟨en', heq, hrc⟩ := hsol_reach.2 hws; cases heq; exact Or.inr hrc⟩
                     not_loopback := fun hact => haddr_active en rfl hact
                     deadline_eq := fun _ => ?_
                     spaced_le := fun t ht => hnu_b t ht }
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
            · simp only [hz] at hfp
              cases hwn : nb.want_ns <;> simp [readSolicit, hwn] at hfp
              all_goals (subst hfp; have hne_ip : ip6Of nb.address ≠ ip6Of address := fun e => hne (ip6Of_inj e); simp [hne_ip])
          have hqb_ns_eq : q_base.nd.owedNs = q.nd.owedNs ++ (f place).toList := by
            dsimp only [q_base, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
            rw [hfilt_id, ← hfpl]
          rw [hqcol_ns, hqb_ns_eq, hfm.1]
          by_cases hbnz : before.address ≠ 0#u128
          · rw [ite_eq_left hbnz]
            let p_bef : _root_.Link.Nd.Ip6 × _root_.Link.Nd.Host.Action → Bool :=
              fun p => if p.1 = ip6Of before.address then false else true
            have hbef_ne_ip : ip6Of address ≠ ip6Of before.address :=
              fun e => hnot_in at1.val hat1_lt8 before hbef_get (ip6Of_inj e.symm)
            have hkeep_pl : ((f place).toList).filter p_bef = (f place).toList := by
              rw [List.filter_eq_self]; intro p hp
              dsimp only [f, place] at hp
              simp only [haddr_nz, beq_iff_eq, ↓reduceIte] at hp
              cases hws : actions.solicit <;> simp [hws, readSolicit] at hp
              all_goals (subst hp; simp [p_bef, hbef_ne_ip])
            have hkeep_other : ∀ l : List nd.Neighbour6, (∀ nb ∈ l, nb.address ≠ before.address) →
                (l.filterMap f).filter p_bef = l.filterMap f := by
              intro l hl
              rw [List.filter_eq_self]; intro p hp
              obtain ⟨nb, hnb, hfp⟩ := List.mem_filterMap.mp hp
              have hne_a := hl nb hnb
              dsimp only [f] at hfp
              by_cases hz : (nb.address == 0#u128) = true
              · simp [hz] at hfp
              · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hfp
                cases hwn : nb.want_ns <;> simp [readSolicit, hwn] at hfp
                all_goals (subst hfp; have hne_ip : ip6Of nb.address ≠ ip6Of before.address := fun e => hne_a (ip6Of_inj e); simp [p_bef, hne_ip])
            have hkeep_take : ((s.nd.cache.val.take at1.val).filterMap f).filter p_bef = (s.nd.cache.val.take at1.val).filterMap f := by
              refine hkeep_other _ fun nb hnb => ?_
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
              have hj_lt : j < at1.val := by rw [List.length_take] at hj; omega
              have hget : s.nd.cache.val[j]? = some ((s.nd.cache.val.take at1.val)[j]'hj) := by
                rw [← List.getElem?_take_of_lt hj_lt, List.getElem?_eq_getElem hj]
              by_cases hz : ((s.nd.cache.val.take at1.val)[j]'hj).address = 0#u128
              · rw [hz]; exact Ne.symm hbnz
              · exact inv.cache_nodup j at1.val (by omega) hat1_lt8 (by omega) _ _ hget hbef_get hz hbnz
            have hkeep_drop : ((s.nd.cache.val.drop (at1.val + 1)).filterMap f).filter p_bef = (s.nd.cache.val.drop (at1.val + 1)).filterMap f := by
              refine hkeep_other _ fun nb hnb => ?_
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
              have hj8 : at1.val + 1 + j < 8 := by rw [List.length_drop, cache_len_8] at hj; omega
              have hget : s.nd.cache.val[at1.val + 1 + j]? = some ((s.nd.cache.val.drop (at1.val + 1))[j]'hj) := by
                rw [← List.getElem?_drop, List.getElem?_eq_getElem hj]
              by_cases hz : ((s.nd.cache.val.drop (at1.val + 1))[j]'hj).address = 0#u128
              · rw [hz]; exact Ne.symm hbnz
              · exact inv.cache_nodup (at1.val + 1 + j) at1.val hj8 hat1_lt8 (by omega) _ _ hget hbef_get hz hbnz
            have hmid_nil : ((f (s.nd.cache.val[at1.val]'(by rw [cache_len_8]; exact hat1_lt8))).toList).filter p_bef = [] := by
              rw [hbef_el]; dsimp only [f]; simp only [hbnz, beq_iff_eq, ↓reduceIte]
              cases hwn : before.want_ns <;> simp [readSolicit, p_bef]
            rw [List.filter_append, hkeep_pl]
            have h1 := (List.Perm.filter p_bef inv.owedNs_perm).append_right (f place).toList
            rw [hfm.2, List.filter_append, List.filter_append, hkeep_take, hmid_nil, hkeep_drop, List.append_nil] at h1
            refine h1.trans ?_
            simp only [List.append_assoc]
            exact List.Perm.append_left _ List.perm_append_comm
          · have hbz : before.address = 0#u128 := by by_contra h; exact hbnz h
            rw [ite_eq_right hbnz]
            have hfbef : f (s.nd.cache.val[at1.val]'(by rw [cache_len_8]; exact hat1_lt8)) = none := by
              rw [hbef_el]; simp [f, hbz]
            have h1 := inv.owedNs_perm.append_right (f place).toList
            rw [hfm.2, hfbef, Option.toList_none, List.append_nil] at h1
            refine h1.trans ?_
            simp only [List.append_assoc]
            exact List.Perm.append_left _ List.perm_append_comm
        have hcooldown_col : NdCooldownInv (s.nd.cache.val.set at1.val place) s.now.val q_col.nd := by
          intro a hanz dl hdl
          rw [hqcol_cd a]
          have hqb_a := apply6QBase_failedUntil s q address (some en) actions confirmed m observed a
          by_cases hab : a = before.address
          · subst hab
            have hne_addr : before.address ≠ address := hnot_in at1.val hat1_lt8 before hbef_get
            by_cases hbf : before.failed = true
            · by_cases hlive : s.now.val < before.deadline.val
              · simp only [hbf, hlive, and_true]
                rw [ite_eq_left hanz]
                constructor
                · intro h; cases h
                · rintro ⟨row, hrow, haddr, hrf, _⟩
                  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hrow
                  have hj8 : j < 8 := by rw [List.length_set, cache_len_8] at hj; exact hj
                  by_cases hja : j = at1.val
                  · subst hja; rw [List.getElem_set_self] at hrf; simp [place] at hrf
                  · rw [List.getElem_set_ne (Ne.symm hja)] at haddr
                    exact absurd haddr (inv.cache_nodup j at1.val hj8 hat1_lt8 hja _ _
                      (List.getElem?_eq_getElem (by rw [cache_len_8]; exact hj8)) hbef_get (haddr ▸ hanz) hanz)
              · simp only [hbf, hlive, and_false, false_and, ↓reduceIte]
                rw [hqb_a]; simp only [hne_addr, and_false, ↓reduceIte]
                rw [inv.nd_cooldown before.address hanz dl hdl]
                constructor
                · rintro ⟨row, hrow, haddr, hrf, hrdl⟩
                  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hrow
                  have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
                  by_cases hja : j = at1.val
                  · subst hja; rw [hbef_el] at hrdl; omega
                  · exact absurd haddr (inv.cache_nodup j at1.val hj8 hat1_lt8 hja _ _
                      (List.getElem?_eq_getElem hj) hbef_get (haddr ▸ hanz) hanz)
                · rintro ⟨row, hrow, haddr, hrf, _⟩
                  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hrow
                  have hj8 : j < 8 := by rw [List.length_set, cache_len_8] at hj; exact hj
                  by_cases hja : j = at1.val
                  · subst hja; rw [List.getElem_set_self] at hrf; simp [place] at hrf
                  · rw [List.getElem_set_ne (Ne.symm hja)] at haddr
                    exact absurd haddr (inv.cache_nodup j at1.val hj8 hat1_lt8 hja _ _
                      (List.getElem?_eq_getElem (by rw [cache_len_8]; exact hj8)) hbef_get (haddr ▸ hanz) hanz)
            · have hbf' : before.failed = false := Bool.eq_false_iff.mpr hbf
              simp only [hbf', Bool.false_eq_true, false_and, and_false, ↓reduceIte]
              rw [hqb_a]; simp only [hne_addr, and_false, ↓reduceIte]
              rw [inv.nd_cooldown before.address hanz dl hdl]
              constructor
              · rintro ⟨row, hrow, haddr, hrf, _⟩
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hrow
                have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
                by_cases hja : j = at1.val
                · subst hja; rw [hbef_el] at hrf; exact absurd hrf hbf
                · exact absurd haddr (inv.cache_nodup j at1.val hj8 hat1_lt8 hja _ _
                    (List.getElem?_eq_getElem hj) hbef_get (haddr ▸ hanz) hanz)
              · rintro ⟨row, hrow, haddr, hrf, _⟩
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hrow
                have hj8 : j < 8 := by rw [List.length_set, cache_len_8] at hj; exact hj
                by_cases hja : j = at1.val
                · subst hja; rw [List.getElem_set_self] at hrf; simp [place] at hrf
                · rw [List.getElem_set_ne (Ne.symm hja)] at haddr
                  exact absurd haddr (inv.cache_nodup j at1.val hj8 hat1_lt8 hja _ _
                    (List.getElem?_eq_getElem (by rw [cache_len_8]; exact hj8)) hbef_get (haddr ▸ hanz) hanz)
          · simp only [hab, and_false, ↓reduceIte]
            rw [hqb_a]
            by_cases haa : a = address
            · subst haa
              cases hobs : observed
              · simp only [Bool.false_eq_true, false_and, ↓reduceIte]
                rw [inv.nd_cooldown a hanz dl hdl]
                constructor
                · rintro ⟨row, hrow, haddr, _, _⟩; exact absurd haddr (hnot_mem row hrow)
                · rintro ⟨row, hrow, haddr, hrf, _⟩
                  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hrow
                  by_cases hja : j = at1.val
                  · subst hja; rw [List.getElem_set_self] at hrf; simp [place] at hrf
                  · rw [List.getElem_set_ne (Ne.symm hja)] at haddr
                    exact absurd haddr (hnot_mem _ (List.getElem_mem (by simpa using hj)))
              · simp only [and_self, ↓reduceIte]
                constructor
                · intro h; cases h
                · rintro ⟨row, hrow, haddr, hrf, _⟩
                  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hrow
                  by_cases hja : j = at1.val
                  · subst hja; rw [List.getElem_set_self] at hrf; simp [place] at hrf
                  · rw [List.getElem_set_ne (Ne.symm hja)] at haddr
                    exact absurd haddr (hnot_mem _ (List.getElem_mem (by simpa using hj)))
            · simp only [haa, and_false, ↓reduceIte]
              rw [inv.nd_cooldown a hanz dl hdl]
              constructor
              · rintro ⟨row, hrow, haddr, hrf, hrdl⟩
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hrow
                by_cases hja : j = at1.val
                · subst hja; rw [hbef_el] at haddr; exact absurd haddr.symm hab
                · refine ⟨s.nd.cache.val[j]'hj, ?_, haddr, hrf, hrdl⟩
                  have hms : (s.nd.cache.val.set at1.val place)[j]'(by rw [List.length_set]; exact hj) = s.nd.cache.val[j]'hj :=
                    List.getElem_set_ne (Ne.symm hja) _
                  exact hms ▸ List.getElem_mem (by rw [List.length_set]; exact hj)
              · rintro ⟨row, hrow, haddr, hrf, hrdl⟩
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hrow
                by_cases hja : j = at1.val
                · subst hja; rw [List.getElem_set_self] at hrf; simp [place] at hrf
                · rw [List.getElem_set_ne (Ne.symm hja)] at haddr hrf hrdl
                  exact ⟨_, List.getElem_mem (by simpa using hj), haddr, hrf, hrdl⟩
        have serialBefore : s3.resolution_serial = s.resolution_serial :=
          (congrArg (fun link : ArrayLink => link.resolution_serial) hs3_eq).trans h12.keeps_serial
        have serialMatches : q_base.nd.resolutionSerial = serial.val := by
          rw [show serial = LinkEffect.resolutionAfter s3.resolution_serial en.reach true from rfl,
            LinkEffect.resolutionAfter_val, serialBefore, ← inv.resolution_serial_eq]
          cases kind : en.reach <;>
            simp [q_base, Link.Calls.NdState.act, Link.Calls.NdState.setEntry, hq_none, readEntry, readReach, kind]
        have serialNonzero : serial ≠ 0#u64 :=
          LinkEffect.resolutionAfter_nonzero _ _ _ (serialBefore.symm ▸ inv.resolution_serial_nonzero)
        have tokenNonzero (incomplete : en.reach = .Incomplete) : place.resolution ≠ 0#u64 := by
          change LinkEffect.rowResolution s3.resolution_serial en.reach true before.resolution ≠ 0#u64
          rw [incomplete, serialBefore]
          exact inv.resolution_serial_nonzero
        have hpre_run : ∀ s', discovery.Link.finish_apply6 Mem
            { s3 with resolution_serial := serial } s.now at1 place = ok s' →
            discovery.Link.apply6 Mem s s.now address (some en) actions confirmed = ok s' := by
          intro s' hfin
          exact LinkEffect.apply6_of_run Mem s s.now address (some en) actions confirmed s'
            (.kept h12.hsettle (.fresh (token := place.resolution)
              (resolved := { s3 with resolution_serial := serial }) hfresh hclaim_run hat1 hat1_ne8
              { slice := mem_cache_ref s2.nd.cache
                row := hbef0
                evict := hevict_eff
                sameReach := same_reach_spec before.entry.reach en.reach
                room := (LinkEffect.apply6Exhausted_eq_false _ _ _).2 (fun incomplete _ => by
                  rw [h12.keeps_serial]
                  exact room incomplete)
                allocation := by
                  simpa only [place, serial, LinkEffect.apply6Moved, Bool.true_or] using
                    LinkEffect.resolution_for_eq Mem s3 en.reach true before.resolution
                stamp := .stamp rfl (by rw [hs3_reach]; exact hdl_new_eq)
                finish := by
                  have hw : LinkEffect.apply6WantNs actions.solicit true before.want_ns = actions.solicit := by
                    cases actions.solicit <;> rfl
                  simpa [place, serial, LinkEffect.apply6Moved, LinkEffect.apply6NsFrom, hw] using hfin }))
        exact ⟨⟨at1, s3, place, serial, es_col, q_col, hpre_run, hat1_lt8, hs3_eq, hs3_ulen, hs3_up_le,
          hs3_up_step, hs3_upeq, rfl, rfl, hruns_col, hsil_col, hes_col_le, hqcol_f,
          hact_le', fun j hj _ nb hnb => hnot_in j hj nb hnb, hcache_eq', hfields', hns_perm',
          hns_t, hnu_b, (fun l hl => hnu_b l hl), Or.inr rfl, fun _ => rfl, rfl, serialMatches, serialNonzero, tokenNonzero, hcooldown_col⟩⟩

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
          have hinc := hbef_cf.multicast_incomplete hwn
          have hne_inc : en.reach ≠ .Incomplete := fun e => hne_r (hinc.trans e.symm)
          cases hrc : en.reach <;> simp [hrc] at hne_inc ⊢ <;> simp [readSolicit, p_ns, readEntry, readReach, hrc]
        | Unicast =>
          have hpr : before.entry.reach = .Probe := by
            have h := (hbef_cf.want_ns_sent (by simp [hwn])).2
            have hni := hbef_cf.unicast_resolved hwn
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
        simp only [hm_b, Bool.false_eq_true, ↓reduceIte, readSolicit, Option.toList_none, List.map_nil, List.append_nil]
        cases hwn : before.want_ns with
        | Nothing => rfl
        | Multicast =>
          have hinc : en.reach = .Incomplete := hsame.symm.trans (hbef_cf.multicast_incomplete hwn)
          dsimp only [p_ns]; simp [readEntry, readReach, hinc]
        | Unicast =>
          have hpr : en.reach = .Probe := by
            have h := (hbef_cf.want_ns_sent (by simp [hwn])).2
            exact hsame.symm.trans (h.resolve_left (hbef_cf.unicast_resolved hwn))
          dsimp only [p_ns]; simp [readEntry, readReach, hpr]
      | Multicast | Unicast =>
        have hwn0 : before.want_ns = .Nothing := hresolicit_wn hm_b (by simp [hsn])
        simp [hwn0, readSolicit]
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
    (hresolicit_ok : actions.solicit ≠ .Nothing →
      ∀ nb ∈ s.nd.cache.val, nb.address = address → (some en).any (fun e => decide (e.reach = nb.entry.reach)) = true →
        nb.want_ns = .Nothing ∧ nb.sent.val < 3)
    (h12 : Apply6Step12 c s q address (some en) actions confirmed m)
    (hfresh : h12.at0 ≠ 8#usize)
    (room : en.reach = .Incomplete → s.resolution_serial ≠ core.num.U64.MAX ∨
      ∃ row ∈ s.nd.cache.val, row.address = address ∧ row.failed = false ∧ row.entry.reach = .Incomplete)
    (hquiet : observed = false → ∀ row ∈ s.nd.cache.val, row.address = address →
      row.failed = true → row.deadline.val ≤ s.now.val) :
    Nonempty (Apply6Pre c s q address en actions confirmed m observed h12) := by
        let q_base := apply6QBase s q address (some en) actions confirmed m observed
        let s2 := h12.s2
        let at0 := h12.at0
        have hs2_keep := h12.hs2_keep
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
          (Slice.index_usize_spec s2.nd.cache.to_slice at0 (by simp [Slice.length, Array.val_to_slice]; exact hat0_lt8))
        have hbef0_eq : before0 = before := by
          have hc2 : s2.nd.cache = s.nd.cache := hs2_keep.nd_cache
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
        let serial := LinkEffect.resolutionAfter s2.resolution_serial en.reach moved
        let resolution := LinkEffect.rowResolution s2.resolution_serial en.reach moved before.resolution
        let place : nd.Neighbour6 :=
          if moved || confirms || re_solicit then
            { address, entry := en, since := s.now, deadline := dl_new,
              sent := if moved then 0#u8 else before.sent, failed := false, resolution, want_ns := want_ns1,
              ns_spaced_from := before.ns_spaced_from }
          else
            { address, entry := en, since := before.since, deadline := before.deadline,
              sent := before.sent, failed := false, resolution, want_ns := want_ns1, ns_spaced_from := before.ns_spaced_from }
        have hact_le' : activeCount (s.nd.cache.val.set at0.val place) ≤ 8 :=
          activeCount_le_eight _ (by rw [List.length_set, cache_len_8])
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
            CacheFields s.now.val (cacheDeadline s.nd n) (q_base.nd.since (ip6Of n.address)) (q_base.nd.sent (ip6Of n.address)) n := by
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
            rw [hpl_a, hsince_q, hsent_q]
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
                exact (hbef_cf.since_eq (hnm hmf).1).trans (by rw [hbef_addr])
            have hsince_le : place.since.val ≤ s.now.val := by
              dsimp only [place]; split_ifs <;> first | exact le_refl _ | exact hbef_cf.since_le
            have hsent_eq : place.sent.val = if moved = true then 0 else q.nd.sent (ip6Of address) := by
              dsimp only [place]; cases hm_b : moved
              · have hl := (hnm hm_b).1
                cases confirms <;> cases re_solicit <;> simp [hbef_cf.sent_eq hl, hbef_addr]
              · cases confirms <;> cases re_solicit <;> simp
            have hsent_le : place.sent.val ≤ 3 := by
              dsimp only [place]; cases moved <;> cases confirms <;> cases re_solicit <;> simp [hbef_cf.sent_le]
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
                  rw [← hsame]; exact hbef_cf.unicast_resolved hw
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
                  rw [← hsame]; exact hbef_cf.multicast_incomplete hw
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
                  have hcfw := hbef_cf.want_ns_sent hw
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
                    rw [hpd, hps, hw_eq, ← hsame]; exact hbef_cf.deadline_eq (hnm hm_b).1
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
            exact { since_eq := fun _ => hsince_eq
                    since_le := hsince_le
                    sent_eq := fun _ => hsent_eq
                    sent_le := hsent_le
                    unicast_resolved := by rw [hpl_w, hpl_e]; exact hw_u
                    multicast_incomplete := by rw [hpl_w, hpl_e]; exact hw_m
                    want_ns_sent := by rw [hpl_w, hpl_e]; exact hw_nz
                    not_loopback := by rw [hpl_e, hpl_a]; exact fun h => haddr_active en rfl h
                    deadline_eq := fun _ => hdl_eq
                    spaced_le := by rw [hpl_l]; exact hbef_cf.spaced_le }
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
        have hpl_live : place.failed = false := by dsimp only [place]; split_ifs <;> rfl
        have hcooldown_col : NdCooldownInv (s.nd.cache.val.set at0.val place) s.now.val q_base.nd := by
          cases hobs : observed
          · refine inv.nd_cooldown.writeWithoutFailure hbef_get ?_ (by simp [hpl_live]) ?_
            · intro valid failed
              exact hquiet hobs before hbef_mem hbef_addr failed
            · funext a
              simp [q_base, hobs, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
          · refine NdCooldownInv.update (key := address) (expiry := none) inv.nd_cooldown hbef_get
              ?_ ?_ (by simp [hpl_live]) ?_ (by simp [hpl_live])
            · intro i row hrow same
              obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp hrow
              by_contra distinct
              exact hother_ne i (by simpa [cache_len_8] using hi) distinct row hrow same
            · intro _ distinct _; exact (distinct hbef_addr).elim
            · intro a
              simpa [q_base, hobs] using apply6QBase_failedUntil s q address (some en) actions confirmed m observed a
        have serialBefore : s2.resolution_serial = s.resolution_serial := h12.keeps_serial
        have serialMatches : q_base.nd.resolutionSerial = serial.val := by
          rw [show serial = LinkEffect.resolutionAfter s2.resolution_serial en.reach moved from rfl,
            LinkEffect.resolutionAfter_val, serialBefore, ← inv.resolution_serial_eq]
          change (if (decide ((q.nd.cache (ip6Of address)).map (·.reach) ≠
              ((some en).map readEntry).map (·.reach)) &&
              ((some en).map readEntry).any (·.reach == .incomplete)) then
            min (2 ^ 64 - 1) (q.nd.resolutionSerial + 1) else q.nd.resolutionSerial) = _
          rw [hmoved_q]
          cases kind : en.reach <;> simp [readEntry, readReach, kind]
        have serialNonzero : serial ≠ 0#u64 :=
          LinkEffect.resolutionAfter_nonzero _ _ _ (serialBefore.symm ▸ inv.resolution_serial_nonzero)
        have tokenNonzero (incomplete : en.reach = .Incomplete) : place.resolution ≠ 0#u64 := by
          have token : place.resolution = resolution := by
            dsimp only [place]; split_ifs <;> rfl
          rw [token]
          change LinkEffect.rowResolution s2.resolution_serial en.reach moved before.resolution ≠ 0#u64
          rw [incomplete]
          cases advance : moved
          · obtain ⟨live, same⟩ := hnm advance
            simpa [LinkEffect.rowResolution, advance] using
              inv.cache_tokens before hbef_mem (hbef_addr ▸ haddr_nz) live (same.trans incomplete)
          · simpa [LinkEffect.rowResolution, advance, serialBefore] using inv.resolution_serial_nonzero
        have hpre_run : ∀ s', discovery.Link.finish_apply6 Mem
            { s2 with resolution_serial := serial } s.now at0 place = ok s' →
            discovery.Link.apply6 Mem s s.now address (some en) actions confirmed = ok s' := by
          intro s' hfin
          have hmv_eq : LinkEffect.apply6Moved false before (decide (before.entry.reach = en.reach)) = moved := by
            simp [LinkEffect.apply6Moved, moved]
          have hrs_eq : LinkEffect.apply6Restamp moved confirmed en.reach actions.solicit = (moved || confirms || re_solicit) := by
            dsimp only [LinkEffect.apply6Restamp, LinkEffect.apply6IsReachable, LinkEffect.apply6Solicits,
              readConfirmed, confirms, re_solicit]
            generalize moved = mv
            cases mv <;> cases confirmed <;> cases en.reach <;> cases actions.solicit <;> rfl
          have hwn_eq : LinkEffect.apply6WantNs actions.solicit moved before.want_ns = want_ns1 := by
            dsimp only [LinkEffect.apply6WantNs, LinkEffect.apply6Solicits, want_ns1]
            generalize moved = mv
            cases actions.solicit <;> cases mv <;> rfl
          have hstamp : LinkEffect.Apply6Stamp s.now s2.nd.reachable_ms en.reach before moved
              (moved || confirms || re_solicit) place.since place.deadline place.sent := by
            by_cases hcond : (moved || confirms || re_solicit) = true
            · have hps : place.since = s.now := by dsimp only [place]; simp [hcond]
              have hpd : place.deadline = dl_new := by dsimp only [place]; simp [hcond]
              have hpse : place.sent = if moved = true then 0#u8 else before.sent := by dsimp only [place]; simp [hcond]
              rw [hps, hpd, hpse]
              exact .stamp hcond (by rw [hs2_keep.nd_reachable_ms]; exact hdl_new_eq)
            · have hcf : (moved || confirms || re_solicit) = false := Bool.eq_false_iff.mpr hcond
              have hps : place.since = before.since := by dsimp only [place]; simp [hcf]
              have hpd : place.deadline = before.deadline := by dsimp only [place]; simp [hcf]
              have hpse : place.sent = before.sent := by dsimp only [place]; simp [hcf]
              rw [hps, hpd, hpse]
              exact .keep hcf
          have hpl_rec : { address := address, entry := en, since := place.since, deadline := place.deadline, sent := place.sent, failed := false, resolution := resolution, want_ns := want_ns1, ns_spaced_from := before.ns_spaced_from } = place := by
            dsimp only [place]; split_ifs <;> rfl
          exact LinkEffect.apply6_of_run Mem s s.now address (some en) actions confirmed s'
            (.kept h12.hsettle (.update (token := resolution)
              (resolved := { s2 with resolution_serial := serial }) hfresh
              { slice := mem_cache_ref s2.nd.cache
                row := hbef0
                evict := .keep (by simp)
                sameReach := same_reach_spec before.entry.reach en.reach
                room := by
                  rw [hmv_eq]
                  refine (LinkEffect.apply6Exhausted_eq_false _ _ _).2 fun incomplete advance => ?_
                  rcases room incomplete with free | ⟨row, member, rowAddr, live, reach⟩
                  · exact serialBefore.symm ▸ free
                  · obtain ⟨j, hj, found⟩ := List.getElem_of_mem member
                    have hj8 : j < 8 := by rwa [cache_len_8] at hj
                    have read : s.nd.cache.val[j]? = some row := by
                      rw [List.getElem?_eq_getElem hj, found]
                    have same : j = at0.val := by
                      by_contra distinct
                      exact hother_ne j hj8 distinct row read rowAddr
                    have eq : row = before := by
                      rw [same, hbef_get] at read
                      exact (Option.some.inj read).symm
                    rcases hmv_t advance with failed | changed
                    · rw [← eq, live] at failed
                      cases failed
                    · exact (changed (eq ▸ reach.trans incomplete.symm)).elim
                allocation := by
                  rw [hmv_eq]
                  exact LinkEffect.resolution_for_eq Mem s2 en.reach moved before.resolution
                stamp := by rw [hmv_eq, hrs_eq]; exact hstamp
                finish := by
                  rw [hmv_eq, hwn_eq]
                  change discovery.Link.finish_apply6 Mem { s2 with resolution_serial := serial }
                    s.now at0
                    { address, entry := en, since := place.since, deadline := place.deadline,
                      sent := place.sent, failed := false, resolution, want_ns := want_ns1,
                      ns_spaced_from := before.ns_spaced_from } = ok s'
                  rw [hpl_rec]
                  exact hfin }))
        refine ⟨⟨at0, s2, place, serial, [], q_base, hpre_run, hat0_lt8, rfl, h12.hs2_ulen, le_refl _,
          Or.inl ⟨rfl, rfl⟩, h12.hs2_upeq,
          by dsimp only [place]; split_ifs <;> rfl,
          by dsimp only [place]; split_ifs <;> rfl,
          .nil rfl, by simp, by simp,
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, inv.ipv6_enabled, rfl, rfl, id, rfl, rfl, rfl⟩,
          hact_le', hother_ne, hcache_eq', hfields', hns_perm', ?_, ?_, ?_, ?_, ?_,
          hpl_live, serialMatches, serialNonzero, tokenNonzero, hcooldown_col⟩⟩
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
              by rw [hs2_keep.nd_ns_unheld]; exact hu, htu⟩
            rw [hpl_a, ← hbef_addr]; exact hnc before hbef_mem (hbef_addr ▸ haddr_nz)
        · intro u hu; rw [hs2_keep.nd_ns_unheld] at hu
          exact inv.ns_unheld_le u hu
        · intro l hl
          have hpl_l : place.ns_spaced_from = before.ns_spaced_from := by dsimp only [place]; split_ifs <;> rfl
          rw [hpl_l] at hl
          have h1 := inv.cache_spaced_le_since before hbef_mem (hbef_addr ▸ haddr_nz) l hl
          have h2 := (inv.cache_fields before hbef_mem (hbef_addr ▸ haddr_nz)).since_le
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
    (hpre : Apply6Pre c s q address en actions confirmed m observed h12) :
    let q_base := apply6QBase s q address (some en) actions confirmed m observed
    ∃ s' es q',
      discovery.Link.apply6 Mem s s.now address (some en) actions confirmed = ok s' ∧
      s' = { s with
        resolution_serial := s'.resolution_serial
        nd := { s.nd with
          cache := s'.nd.cache, routers := s'.nd.routers, dests := s'.nd.dests,
          generation := s'.nd.generation, ns_unheld := s'.nd.ns_unheld }
        owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len
        owed_up := s'.owed_up, owed_up_len := s'.owed_up_len
        due := s'.due } ∧
      Apply6Post s address (some en) actions s' ∧
      Machines.Rfc.Runs (fun x => x = q_base) (_root_.Link.Calls.Step c) es q' ∧
      (∀ e ∈ es, Apply6SilentEvent c s q address e) ∧
      ((en.reach = .Incomplete → ∀ e ∈ es, (∃ a, e = .collect s.now.val a) ∨
        (∃ cl a, e = .evict s.now.val cl a) ∨
        ((∃ act, e = .nsUnsendable s.now.val (ip6Of address) act) ∧ ¬ ∃ a, q.nd.assigned a = true)) ∧
       (∀ e ∈ es.tail, ¬ ∃ cl a, e = .evict s.now.val cl a)) ∧
      StateInv c s' q' := by
    intro q_base
    obtain ⟨s1, s2, hs1_eq, hs2_eq, _, hr_nodup1, hr_eq1, hr_f1, hr_due1, hd_nodup1, hd_nm1, hd_eq1,
      hs2_ost, hs2_olen, hs2_arp, hs2_ust, hs2_ulen, hs2_upeq, hs2_nd, hs2_dnf, hs2_keep, hs2_no_unr, hs12_keep,
      at0, _, _, _, _, _, _, _, _, hqb_places⟩ := h12
    obtain ⟨at1, s3, place, serial, es_col, q_col, hpre_run, hat1_lt8, hs3_eq, hs3_ulen, hs3_up_le,
      hs3_up_step, hs3_upeq, hpl_addr, hpl_entry,
      hruns_col, hsil_col, hes_col_le, hqcol_f, hact_le', hother_ne, hcache_eq', hfields', hns_perm',
      hns_t, hnu_b, hpl_spaced, hpl_since, hpl_want, hpl_live, serialMatches, serialNonzero, tokenNonzero, hcooldown_col⟩ := hpre
    have hs3_eq' : s3 = { s2 with owed_up := s3.owed_up, owed_up_len := s3.owed_up_len, nd := { s2.nd with ns_unheld := s3.nd.ns_unheld } } := hs3_eq
    have hs3_nd_f : Apply6PlacementFields s s1 s3 s3 := by
      rw [hs3_eq']
      exact ⟨hs2_keep.nd_own, hs2_keep.nd_own_len, hs2_keep.nd_cache, hs2_keep.nd_retrans_ms,
        hs2_keep.nd_reachable_ms, hs12_keep.nd_routers,
        hs12_keep.nd_dests,
        hs2_keep.now, hs2_keep.due, hs2_keep.address, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hs3_owed_s2 : s3.owed = s2.owed ∧ s3.owed_start = s2.owed_start ∧ s3.owed_len = s2.owed_len ∧
        s3.owed_up_start = s2.owed_up_start := by
      rw [hs3_eq']; exact ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨owedBeforeWrite, owedStartBeforeWrite, owedLenBeforeWrite, upStartBeforeWrite⟩ := hs3_owed_s2
    have hpl_mem : place ∈ s.nd.cache.val.set at1.val place := by
      have hms : (s.nd.cache.val.set at1.val place)[at1.val]'(by rw [List.length_set, cache_len_8]; exact hat1_lt8) = place :=
        List.getElem_set_self _
      have hmem := List.getElem_mem (l := s.nd.cache.val.set at1.val place) (n := at1.val) (by rw [List.length_set, cache_len_8]; exact hat1_lt8)
      rw [hms] at hmem; exact hmem
    have hpl_cf := hfields' place hpl_mem (hpl_addr ▸ haddr_nz)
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
          q_ns.nd.cache = q_col.nd.cache ∧ q_ns.nd.owedUp = q_col.nd.owedUp ∧
          q_ns.nd.failedUntil = q_col.nd.failedUntil) ∧
        (∀ n ∈ s.nd.cache.val.set at1.val place1, n.address ≠ 0#u128 →
          CacheFields s.now.val (cacheDeadline s.nd n) (q_ns.nd.since (ip6Of n.address)) (q_ns.nd.sent (ip6Of n.address)) n) ∧
        q_ns.nd.owedNs.Perm ((s.nd.cache.val.set at1.val place1).filterMap fun n =>
          if n.address == 0#u128 then none else (readSolicit n.want_ns).map (ip6Of n.address, ·)) ∧
        (asrc ≠ 0#u128 → place1 = place) ∧
        (place1 = place ∨ place1.since = s.now) := by
      by_cases huns : place.want_ns ≠ .Nothing ∧ asrc = 0#u128
      · obtain ⟨hwn_nz, hasrc0⟩ := huns
        obtain ⟨hsent_lt3, hreach_ip⟩ := hpl_cf.want_ns_sent hwn_nz
        obtain ⟨act, hact_eq⟩ : ∃ act, readSolicit place.want_ns = some act := by
          cases h : place.want_ns <;> simp [h, readSolicit] at hwn_nz ⊢
        obtain ⟨dl1, hdl1, hdl1v, _⟩ := active_at_val (core.num.U64.saturating_add s.now s3.nd.retrans_ms)
        have hdl1_val : dl1.val = activeAt (s.now.val + s.nd.retrans_ms.val) := by
          rw [hdl1v, Library.u64_saturating_add_val, hs3_nd_f.nd_retrans_ms]; unfold activeAt; simp only [u64_max_nat]; omega
        let sent1 : U8 := core.num.U8.saturating_add place.sent 1#u8
        have hsent1_val : sent1.val = place.sent.val + 1 := by
          have h := UScalar.saturating_add_val_eq place.sent 1#u8
          change sent1.val = min (UScalar.max .U8) (place.sent.val + (1#u8).val) at h
          have hmax : (UScalar.max .U8 : Nat) = 255 := by simp [U8.max, U8.numBits]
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
            hqcol_f.ns_times, hqcol_f.rs, hqcol_f.ras,
            hqcol_f.enabled, hqcol_f.ipv6_enabled, hqcol_f.retrans_changed_at, hqcol_f.dad_finished,
            hm_ns_mono, hqcol_f.router_told, hqcol_f.router_places, hqcol_f.router_next⟩, rfl, rfl, rfl⟩, ?_, hns_perm1, fun h => absurd hasrc0 h, Or.inr rfl⟩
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
            refine { since_eq := fun _ => by simp [place1, q_ns, hpl_addr]
                     since_le := by simp [place1]
                     sent_eq := fun _ => by simp [place1, q_ns, hpl_addr, hsent1_val, hpl_cf.sent_eq hpl_live]
                     sent_le := by simp [place1, hsent1_val]; omega
                     unicast_resolved := by simp [place1]
                     multicast_incomplete := by simp [place1]
                     want_ns_sent := by simp [place1]
                     not_loopback := fun h => hpl_cf.not_loopback h
                     deadline_eq := fun _ => by dsimp only [place1, cacheDeadline]; rcases hreach_ip with hrc | hrc <;> simp [hrc, hdl1_val]
                     spaced_le := hpl_cf.spaced_le }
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
            hqcol_f.ns_times, hqcol_f.rs, hqcol_f.ras,
            hqcol_f.enabled, hqcol_f.ipv6_enabled, hqcol_f.retrans_changed_at, hqcol_f.dad_finished,
            id, hqcol_f.router_told, hqcol_f.router_places, hqcol_f.router_next⟩, rfl, rfl, rfl⟩, hfields', hns_perm', fun _ => rfl, Or.inl rfl⟩
        intro α K
        have hd_nT : decide (¬ True) = false := by decide
        have hd_nF : decide (¬ False) = true := by decide
        cases hws : place.want_ns with
        | Nothing =>
          simp only [Std.bind_ok, uncurry_apply_pair, hasrc, hd_nT, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        | Multicast | Unicast =>
          have hne0 : asrc ≠ 0#u128 := fun h => huns ⟨by simp [hws], h⟩
          have hd_asrc : decide (asrc = 0#u128) = false := decide_eq_false hne0
          simp only [Std.bind_ok, uncurry_apply_pair, hasrc, hd_asrc, hd_nF, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨place1, es_ns, q_ns, hns_exec, hpl1_eq, hruns_ns, hsil_ns,
      ⟨hqns_f, hqns_cache, hqns_up, hqns_cd⟩, hfields1, hns_perm1, hpl1_asrc, hpl1_since⟩ := hns_branch
    have hpl1_addr : place1.address = address := by rw [hpl1_eq]; exact hpl_addr
    have hpl1_entry : place1.entry = en := by rw [hpl1_eq]; exact hpl_entry
    have hpl1_live : place1.failed = false := by rw [hpl1_eq]; exact hpl_live
    have hpl1_last : place1.ns_spaced_from = place.ns_spaced_from := by rw [hpl1_eq]
    obtain ⟨sl3, hsl3, hsl3v⟩ := LinkStationSend.ok_of_spec
      (Slice.update_spec s3.nd.cache.to_slice at1 place1 (by simp [Slice.length, Array.val_to_slice]; exact hat1_lt8))
    let c_arr : Std.Array nd.Neighbour6 8#usize := arrayMutBack s3.nd.cache sl3
    have hc_val : c_arr.val = s.nd.cache.val.set at1.val place1 := by
      have hb : sl3.val = s.nd.cache.val.set at1.val place1 := by
        rw [hsl3v, slice_set_val, Array.val_to_slice, hs3_nd_f.nd_cache]
      rw [arrayMutBack_val s3.nd.cache sl3 (by rw [hb, List.length_set, cache_len_8]; rfl), hb]
    let s4_pre : ArrayLink := { s3 with nd := { s3.nd with cache := c_arr }, resolution_serial := serial }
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
        s5.owed_up = s3.owed_up ∧ s5.owed_up_start = s2.owed_up_start ∧ s5.owed_up_len = s3.owed_up_len ∧
        s5.now = s.now ∧ s5.address = s.address := by
      rw [hs5_eq]; exact ⟨hs3_nd_f.owed.trans owedBeforeWrite, hs3_nd_f.owed_start.trans owedStartBeforeWrite,
        hs3_nd_f.owed_len.trans owedLenBeforeWrite, hs3_nd_f.owed_up,
        hs3_nd_f.owed_up_start.trans upStartBeforeWrite, hs3_nd_f.owed_up_len,
        hs3_nd_f.now, hs3_nd_f.address⟩
    obtain ⟨owedAfterWrite, owedStartAfterWrite, owedLenAfterWrite, _, _, _, nowAfterWrite, addressAfterWrite⟩ :=
      hs5_owed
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
    obtain ⟨dr2, lv2, hp2, hd2, hl2⟩ := hs2_nd
    have hmd_ns : m = true → q_ns.nd.missedDeadline = true := fun h => hqns_f.missed_deadline (hqcol_f.missed_deadline h)
    have cache_away (a : _root_.Link.Nd.Ip6) (other : a ≠ ip6Of address) :
        q_ns.nd.cache a = none ∨ q_ns.nd.cache a = q.nd.cache a := by
      rw [hqns_cache, hcache_eq',
        cache_find?_set_other s.nd.cache.val at1.val place (by rw [cache_len_8]; exact hat1_lt8)
          (fun i j hi hj hij x y hx hy h1 h2 => inv.cache_nodup i j
            (by rw [cache_len_8] at hi; exact hi) (by rw [cache_len_8] at hj; exact hj) hij x y hx hy h1 h2)
          (fun _ j hj hne nb hnb => hpl_addr ▸ hother_ne j (by rw [cache_len_8] at hj; exact hj) hne nb hnb) a]
      simp only [hpl_addr, other, and_false, ↓reduceIte]
      split
      · exact Or.inl rfl
      · exact Or.inr (inv.cache_eq a).symm
    have hnd_full : ∃ dropped live, q_ns.nd.owedNa.Perm (dropped ++ live) ∧
        (∀ x ∈ dropped, q_ns.nd.missedDeadline = true ∨
          ((q_ns.nd.own.any fun o => o.address == x.target && o.anycast) = true ∧
            (_root_.Link.Nd.isUnspecified x.ip.src = true ∨
              (q_ns.nd.cache x.ip.src).any (·.reach != .incomplete) = true) ∧
            x.received + 1000 < s5.now.val ∧
          ∀ t, s5.now.val ≤ t + 1 → q_ns.nd.deferrals t = none)) ∧
        List.Forall₂ (NdNaRelPending q_ns (ip6Of address) s5.address)
          (owedNds (ringElems s5.owed.val s5.owed_start.val s5.owed_len.val 8)) live := by
      refine ⟨dr2, lv2, by rw [hqns_f.owed_na]; exact hp2,
        fun x hx => Or.inl (hmd_ns (hd2 x hx)), ?_⟩
      rw [owedAfterWrite, owedStartAfterWrite, owedLenAfterWrite, addressAfterWrite]
      refine hl2.imp fun out _ hrel => ?_
      refine (hrel.with_frame (congrArg (·.clock) hqns_f.arp) hqns_f.own rfl).with_cache ?_
      intro entry link found reach macEq
      by_cases same : ip6Of out.destination = ip6Of address
      · simp [same] at found
      · simp only [same, ↓reduceIte] at found
        rcases cache_away (ip6Of out.destination) same with missing | sameCache
        · rw [missing] at found
          cases found
        · exact ⟨entry, sameCache ▸ found, reach, macEq⟩
    have hqns_def : q_ns.nd.deferrals = q.nd.deferrals :=
      (runs_preserve_field (fun q => q.nd.deferrals) hruns_ns (fun e he _ _ hs => by
        obtain ⟨⟨act, rfl⟩, -⟩ := hsil_ns e he
        replace hs := LinkStep.nsUnsendable_iff.mp hs; obtain ⟨_, hs⟩ := hs; obtain rfl := hs.next; rfl)).trans
      ((runs_preserve_field (fun q => q.nd.deferrals) hruns_col (fun e he _ _ hs => by
        obtain ⟨cl, a, _, rfl⟩ := hsil_col e he
        obtain ⟨_, read⟩ := LinkStep.evict_iff.mp hs; exact read.frame.2.2.2)).trans
        (by simp [_root_.Link.Calls.NdState.setEntry, _root_.Link.Calls.NdState.act]))
    have hs5_l : s5.last_deferral = s2.last_deferral := by
      rw [hs5_eq]; show s3.last_deferral = s2.last_deferral; rw [hs3_eq']
    have hs5_p : s5.prior_deferral = s2.prior_deferral := by
      rw [hs5_eq]; show s3.prior_deferral = s2.prior_deferral; rw [hs3_eq']
    have hs5_n : s5.now = s2.now := by
      rw [hs5_eq]; show s3.now = s2.now; rw [hs3_eq']
    have hs5_dnf : DeferredNowFresh s5 :=
      deferredNowFresh_of_sublist hs2_dnf hs5_n hs5_l hs5_p (fun o ho => by
        rwa [owedAfterWrite, owedStartAfterWrite, owedLenAfterWrite] at ho)
    obtain ⟨s', es_ret, q_fin, resolve_owed_na_repair_post⟩ :=
      resolve_owed_na_repair_spec address place1.entry
        inv.answerOnlyKnownNs_eq hqns_f.ipv6_enabled
        (by rw [hqns_f.arp, nowAfterWrite]; exact inv.clock_eq)
        (by rw [owedStartAfterWrite]; exact hs2_ost) (by rw [owedLenAfterWrite]; exact hs2_olen.1)
        (by rw [hqns_f.arp, owedAfterWrite, owedStartAfterWrite, owedLenAfterWrite, addressAfterWrite]; exact hs2_arp)
        hnd_full (by rw [hpl1_entry]; exact hqns_cache_addr) haddr_nm
        hs5_dnf
        (by rw [hqns_def, hs5_n, hs5_l, hs5_p, hs2_keep.now, hs2_keep.last_deferral, hs2_keep.prior_deferral]
            exact inv.deferrals_rel)
        (by rw [hs5_n, hs5_l, hs2_keep.now, hs2_keep.last_deferral]; exact inv.last_deferral_le)
        (by rw [hs5_l, hs5_p, hs2_keep.last_deferral, hs2_keep.prior_deferral]; exact inv.prior_deferral_lt)
    have hs'_res := resolve_owed_na_repair_post.run
    have hruns_ret := resolve_owed_na_repair_post.runs
    have hsil_ret := resolve_owed_na_repair_post.silent
    have hinc_ret := resolve_owed_na_repair_post.incomplete_nil
    have hs'_eq := resolve_owed_na_repair_post.frame
    have hqfin_eq := resolve_owed_na_repair_post.model_frame
    have hmd_ret := resolve_owed_na_repair_post.missed_mono
    have hs'_ost := resolve_owed_na_repair_post.owed_start_lt
    have hs'_olen := resolve_owed_na_repair_post.owed_len_le
    have hs'_arp := resolve_owed_na_repair_post.arp_rel
    have hs'_nd_rel := resolve_owed_na_repair_post.nd_rel
    -- Stitch the full execution of `apply6`
    have hfin_exec : discovery.Link.finish_apply6 Mem
        { s3 with resolution_serial := serial } s.now at1 place = ok s' := by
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
      rw [hpl_addr, ← nowAfterWrite]; exact hs'_res
    have happly_exec : discovery.Link.apply6 Mem s s.now address (some en) actions confirmed = ok s' :=
      hpre_run s' hfin_exec
    have hs'_nd : s'.nd = { s.nd with
        cache := c_arr, routers := s1.nd.routers, dests := s1.nd.dests,
        generation := s1.nd.generation, ns_unheld := s3.nd.ns_unheld } := by
      rw [hs'_eq]; exact hs5_nd
    have hs'_keep : LinkRecord.Keeps [.resolutionSerial, .owed, .owedStart, .owedLen, .owedUp, .owedUpLen, .due, .ndCache, .ndRouters, .ndDests, .ndGeneration, .ndNsUnheld] s s' := by
      rw [hs'_eq, hs5_eq]; dsimp only [s4, s4_pre]
      rw [hs3_eq', hs2_eq, hs1_eq]; frame_same
    have hs'_keep3 : LinkRecord.Keeps [.resolutionSerial, .owed, .owedStart, .owedLen, .due, .ndCache] s3 s' := by
      rw [hs'_eq, hs5_eq]; dsimp only [s4, s4_pre]; frame_same
    have hs'_keep5 : LinkRecord.Keeps [.owed, .owedStart, .owedLen] s5 s' := by frame_same [hs'_eq]
    have hsil_all : ∀ e ∈ es_col ++ (es_ns ++ es_ret), Apply6SilentEvent c s q address e := by
      intro e he
      rcases List.mem_append.mp he with h1 | h23
      · obtain ⟨cl, a, hne, rfl⟩ := hsil_col e h1
        exact ⟨⟨rfl, rfl, rfl, rfl, Or.inr rfl⟩, Or.inl ⟨cl, a, hne, rfl⟩⟩
      · rcases List.mem_append.mp h23 with h2 | h3
        · obtain ⟨⟨act, rfl⟩, hna⟩ := hsil_ns e h2
          exact ⟨⟨rfl, rfl, rfl, rfl, Or.inr rfl⟩, Or.inr (Or.inr ⟨⟨act, rfl⟩, hna⟩)⟩
        · have hs5n : s5.now = s.now := nowAfterWrite
          obtain ⟨hsil_e, sol, mac, he_eq⟩ := hsil_ret e h3
          rw [hs5n] at hsil_e
          exact ⟨hsil_e, Or.inr (Or.inl ⟨sol, mac, he_eq⟩)⟩
    have hinc_ev : en.reach = .Incomplete → ∀ e ∈ es_col ++ (es_ns ++ es_ret),
        (∃ a, e = .collect s.now.val a) ∨ (∃ cl a, e = .evict s.now.val cl a) ∨
        ((∃ act, e = .nsUnsendable s.now.val (ip6Of address) act) ∧ ¬ ∃ a, q.nd.assigned a = true) := by
      intro hinc e he
      have hret_nil : es_ret = [] := hinc_ret (by rw [hpl1_entry]; exact hinc)
      rw [hret_nil, List.append_nil] at he
      rcases List.mem_append.mp he with h1 | h2
      · obtain ⟨cl, a, _, h⟩ := hsil_col e h1
        exact Or.inr (Or.inl ⟨cl, a, h⟩)
      · exact Or.inr (Or.inr (hsil_ns e h2))
    have htail_no_ev : ∀ e ∈ (es_col ++ (es_ns ++ es_ret)).tail, ¬ ∃ cl a, e = .evict s.now.val cl a := by
      intro e he
      have hmem : e ∈ es_ns ++ es_ret := by
        cases hes_c : es_col with
        | nil => rw [hes_c] at he; exact List.mem_of_mem_tail he
        | cons _ tl =>
          rw [hes_c] at hes_col_le he
          have htl : tl = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hes_col_le; omega)
          subst htl; simpa using he
      rcases List.mem_append.mp hmem with h2 | h3
      · obtain ⟨⟨_, rfl⟩, -⟩ := hsil_ns e h2; rintro ⟨_, _, h⟩; cases h
      · obtain ⟨-, _, _, he_eq⟩ := hsil_ret e h3; rw [he_eq]; rintro ⟨_, _, h⟩; cases h
    refine ⟨s', es_col ++ (es_ns ++ es_ret), q_fin, happly_exec, ?_, ?_,
      runs_append hruns_col (runs_append hruns_ns hruns_ret), hsil_all, ⟨hinc_ev, htail_no_ev⟩, ?_⟩
    · rw [hs'_eq, hs5_eq]; dsimp only [s4, s4_pre]; rw [hs3_eq', hs2_eq, hs1_eq]
    · refine ⟨by rw [hs'_keep5.due]; exact hs5_due_s, ?_, ?_, ?_, ?_, ?_,
        by have h1 := hs'_olen.2; rw [owedLenAfterWrite] at h1; exact Nat.le_trans h1 hs2_olen.2,
        (fun hr hq => by
          obtain ⟨hs1_id, hs2_id⟩ := hs2_no_unr.2 hr hq
          refine ⟨by rw [hs'_nd, hs1_id], by rw [hs'_nd, hs1_id], by rw [hs'_nd, hs1_id],
            by rw [hs'_keep3.owed_up_len, ← hs2_id]; exact hs3_up_le, ?_⟩
          rcases hs3_up_step with ⟨hu1, hu2⟩ | ⟨hu_len, nb, hnb_mem, hnb_pend, hnb_get, hnb_ne⟩
          · exact Or.inl ⟨(hs'_keep3.owed_up.trans hu1).trans (congrArg Link.owed_up hs2_id),
              (hs'_keep3.owed_up_len.trans hu2).trans (congrArg Link.owed_up_len hs2_id)⟩
          · right
            refine ⟨by rw [hs'_keep3.owed_up_len, hu_len, congrArg Link.owed_up_len hs2_id], nb, hnb_mem, hnb_pend, ?_⟩
            intro nb' hnb' heq
            have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
            rw [hcs, hc_val] at hnb'
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb'
            have hj8 : j < 8 := by rw [List.length_set, cache_len_8] at hj; exact hj
            by_cases hja : j = at1.val
            · subst hja; rw [List.getElem_set_self, hpl1_addr] at heq; exact hnb_ne heq.symm
            · rw [List.getElem_set_ne (Ne.symm hja)] at heq
              have hnb_nz : nb.address ≠ 0#u128 := ((pending_nd_fields nb).mp hnb_pend).1
              exact inv.cache_nodup j at1.val hj8 hat1_lt8 hja _ nb
                (List.getElem?_eq_getElem (by rw [cache_len_8]; exact hj8)) hnb_get (heq ▸ hnb_nz) hnb_nz heq),
        (fun en' hen' _ => by
          have hen_eq : en = en' := Option.some.inj hen'
          subst hen_eq
          have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
          refine ⟨at1.val, hat1_lt8, place1, by rw [hcs, hc_val], hpl1_addr, hpl1_entry, hother_ne⟩),
        fun nb' hnb' hna => by
          have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
          rw [hcs, hc_val] at hnb'
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb'
          have hj8 : j < 8 := by rw [List.length_set, cache_len_8] at hj; exact hj
          by_cases hja : j = at1.val
          · subst hja; rw [List.getElem_set_self]; exact hpl1_live
          · rw [List.getElem_set_ne (Ne.symm hja)] at hna
            exact absurd hna (hother_ne j hj8 hja _ (List.getElem?_eq_getElem (by rw [cache_len_8]; exact hj8)))⟩
      · intro hnu hinc
        have hrc_inc : place1.entry.reach = .Incomplete := by rw [hpl1_entry]; exact hinc en rfl
        have hres_id : discovery.Link.resolve_owed_na Mem s5 s5.now address place1.entry = ok s5 := by
          unfold discovery.Link.resolve_owed_na; simp [hrc_inc, Std.bind_ok]
        rw [hres_id, ok.injEq] at hs'_res; subst hs'_res
        obtain ⟨ho1, ho2, ho3⟩ := hs2_no_unr.1 hnu
        exact ⟨owedAfterWrite.trans ho1, owedStartAfterWrite.trans ho2, owedLenAfterWrite.trans ho3⟩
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
      · intro _ _ _
        have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
        rw [hcs, hc_val]
        refine ⟨place1, ?_, hpl1_addr⟩
        have hms : (s.nd.cache.val.set at1.val place1)[at1.val]'(by rw [List.length_set, cache_len_8]; exact hat1_lt8) = place1 :=
          List.getElem_set_self _
        have hmem := List.getElem_mem (l := s.nd.cache.val.set at1.val place1) (n := at1.val)
          (by rw [List.length_set, cache_len_8]; exact hat1_lt8)
        rw [hms] at hmem; exact hmem
    · have hact_le1 : activeCount s'.nd.cache.val ≤ 8 :=
        activeCount_le_eight _ (cache_len_8 _)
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
        refine ⟨by rw [hs'_nd, hs'_keep5.due]; exact Nat.le_trans hs5_due_s d1,
          fun i hi o ho ht => by rw [hs'_nd] at hi ho; rw [hs'_keep5.due]; exact Nat.le_trans hs5_due_s (d2 i hi o ho ht),
          fun n hn hnz => ?_,
          fun r hr hnz => by rw [hs'_nd] at hr; rw [hs'_keep5.due]; exact Nat.le_trans hs5_due_s (hr_due1 r hr hnz)⟩
        have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
        have hrt : s'.nd.retrans_ms = s.nd.retrans_ms := by rw [hs'_nd]
        rw [hcs, hc_val] at hn
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
        by_cases hja : j = at1.val
        · subst hja; rw [List.getElem_set_self]
          rw [hs'_keep5.due, hrt, hpl1_last]
          exact ⟨hs5_due_dl, hs5_due_ns⟩
        · rw [List.getElem_set_ne (Ne.symm hja)] at hnz ⊢
          obtain ⟨ha, hb⟩ := d3 _ (List.getElem_mem (by simpa using hj)) hnz
          rw [hs'_keep5.due, hrt]
          exact ⟨Nat.le_trans hs5_due_s ha, fun hwn => Nat.le_trans hs5_due_s (hb hwn)⟩
      have hinv_m := inv.with_missedDeadline q_fin.nd.missedDeadline (fun h => hmd_ret (hmd_ns (by unfold _root_.Link.Calls.missedAt at hm; exact hm.mpr (Or.inl h))))
      have hq_f4 : q_fin.failed4 = q.failed4 := by
        rw [hqfin_eq]
        exact
          (runs_preserve_failed4 hruns_ns (fun e he _ _ hs => by
            obtain ⟨⟨act, rfl⟩, -⟩ := hsil_ns e he; exact step_nsUnsendable_failed4 hs)).trans
          ((runs_preserve_failed4 hruns_col (fun e he _ _ hs => by
            obtain ⟨cl, a, _, rfl⟩ := hsil_col e he
            exact step_evict_failed4 hs)).trans rfl)
      have hqfin_arp : q_fin.arp = q.arp := by rw [hqfin_eq]; exact hqns_f.arp
      have hqfin_rt : q_fin.nd.routerTold = q.nd.routerTold := by rw [hqfin_eq]; exact hqns_f.router_told
      have hqfin_addrs4 : q_fin.addrs4 = q.addrs4 := by rw [hqfin_eq]; exact hqns_f.addrs4
      have hqfin_dups : q_fin.dups = q.dups := by rw [hqfin_eq]; exact hqns_f.dups
      have hqfin_own : q_fin.nd.own = q.nd.own := by rw [hqfin_eq]; exact hqns_f.own
      have hqfin_started : q_fin.nd.started = q.nd.started := by rw [hqfin_eq]; exact hqns_f.started
      have hqfin_dad : q_fin.nd.dadTimes = q.nd.dadTimes := by rw [hqfin_eq]; exact hqns_f.dad_times
      have hqfin_nst : q_fin.nd.nsTimes = q.nd.nsTimes := by rw [hqfin_eq]; exact hqns_f.ns_times
      have hqfin_ret : q_fin.nd.retransChangedAt = q.nd.retransChangedAt := by rw [hqfin_eq]; exact hqns_f.retrans_changed_at
      have hqfin_routers : q_fin.nd.routers = q_base.nd.routers := by rw [hqfin_eq]; exact hqns_f.routers
      have hqfin_places : q_fin.nd.routerPlaces = q_base.nd.routerPlaces := by
        rw [hqfin_eq]; exact hqns_f.router_places
      have hqfin_next : q_fin.nd.routerNext = q.nd.routerNext := by
        rw [hqfin_eq]; exact hqns_f.router_next
      have hqfin_dest : q_fin.nd.dest = q_base.nd.dest := by rw [hqfin_eq]; exact hqns_f.dest
      have hqfin_vars : q_fin.nd.vars = q.nd.vars := by rw [hqfin_eq]; exact hqns_f.vars
      have hqfin_enabled : q_fin.nd.enabled = q.nd.enabled := by rw [hqfin_eq]; exact hqns_f.enabled
      have hqfin_rs : q_fin.nd.rs = q.nd.rs := by rw [hqfin_eq]; exact hqns_f.rs
      have hqfin_ras : q_fin.nd.ras = q.nd.ras := by rw [hqfin_eq]; exact hqns_f.ras
      have hqfin_up : q_fin.nd.owedUp = q_col.nd.owedUp := by rw [hqfin_eq]; exact hqns_up
      have hq_dn : q_fin.nd.dadNonce = q.nd.dadNonce := by
        rw [hqfin_eq]
        exact
          (runs_preserve_field (fun q => q.nd.dadNonce) hruns_ns (fun e he _ _ hs => by
          obtain ⟨⟨act, rfl⟩, -⟩ := hsil_ns e he
          replace hs := LinkStep.nsUnsendable_iff.mp hs; obtain ⟨_, hs⟩ := hs; obtain rfl := hs.next; rfl)).trans
          ((runs_preserve_field (fun q => q.nd.dadNonce) hruns_col (fun e he _ _ hs => by
          obtain ⟨cl, a, _, rfl⟩ := hsil_col e he
          obtain ⟨_, read⟩ := LinkStep.evict_iff.mp hs; exact read.frame.2.2.1)).trans
          (by simp [_root_.Link.Calls.NdState.setEntry, _root_.Link.Calls.NdState.act]))
      have hq_def : q_fin.nd.deferrals = q.nd.deferrals := by
        rw [hqfin_eq]; exact hqns_def
      have harpf := arp_fields_congr (q' := q_fin) inv
        (by rw [hs'_eq, hs5_eq]; dsimp only [s4, s4_pre]; rw [hs3_eq', hs2_eq, hs1_eq])
        (by rw [hs'_eq, hs5_eq]; dsimp only [s4, s4_pre]; rw [hs3_eq', hs2_eq, hs1_eq])
        hs'_keep.neighbours hs'_keep.now hs'_keep.keep_ms hq_f4 hqfin_arp
      have serialOut : s'.resolution_serial = serial := by rw [hs'_eq, hs5_eq]
      have modelSerial : q_fin.nd.resolutionSerial = serial.val := by
        have collect := runs_preserve_field (fun state => state.nd.resolutionSerial) hruns_col
          (fun e he _ _ step => by
            obtain ⟨_, _, _, rfl⟩ := hsil_col e he
            obtain ⟨_, facts⟩ := LinkStep.evict_iff.mp step
            exact facts.keeps_resolution_serial)
        have unsendable := runs_preserve_field (fun state => state.nd.resolutionSerial) hruns_ns
          (fun e he _ _ step => by
            obtain ⟨⟨_, rfl⟩, _⟩ := hsil_ns e he
            obtain ⟨_, facts⟩ := LinkStep.nsUnsendable_iff.mp step
            rw [facts.next])
        rw [hqfin_eq]
        exact unsendable.trans (collect.trans serialMatches)
      exact
        (LinkStateFrame.inv_frame hinv_m [.resolutionSerial, .medium, .addresses, .addressesLen, .ipv4Broadcasts, .neighbours, .owed, .owedStart, .owedLen, .owedUp, .owedUpStart, .owedUpLen, .now, .due, .arpDue, .ndOwn, .ndOwnLen, .ndCache, .ndRouters, .ndBaseReachableMs, .ndReachableMs, .ndRetransMs, .ndCurHopLimit, .ndLinkMtu, .ndDadTransmits, .ndSolicitations, .ndSolicitAt, .ndRandom, .ndGeneration, .ndDests, .ndEnabled, .ndEnabledAt, .ndRsDelay, .ndLastRs, .ndNsUnheld, .ndDestNext] [.ndResolutionSerial, .failed4, .ndCache, .ndFailedUntil, .ndSince, .ndSent, .ndOwn, .ndRouters, .ndRouterPlaces, .ndDest, .ndOwedNa, .ndOwedNs, .ndEnabled, .ndOwedUp, .ndIpv6Disabled, .ndDadFinished, .ndDadRefused]
          (by frame_same using hs'_keep)
          (by frame_same [hqfin_arp, hqfin_addrs4, hqfin_own, hqfin_dups, hqfin_started, hqfin_dad, hqfin_nst, hqfin_ret, hqfin_routers, hqfin_dest, hqfin_vars, hqfin_enabled, hqfin_rs, hqfin_ras, hq_dn, hq_def, hqfin_rt, hqfin_next])
          (by
            state_frame_rest
            case resolutionSerialEq => rw [serialOut]; exact modelSerial
            case resolutionSerialNonzero => rw [serialOut]; exact serialNonzero
            case cacheTokens =>
              have cache : s'.nd.cache = c_arr := by rw [hs'_nd]
              rw [cache, hc_val]
              refine cacheTokens_set _ _ _ inv.cache_tokens (fun _ _ incomplete => ?_)
              have entryIncomplete : en.reach = .Incomplete := by rw [hpl1_entry] at incomplete; exact incomplete
              rw [hpl1_eq]
              exact tokenNonzero entryIncomplete
            case ownNonceInv =>
              rw [hs'_nd, hq_dn]; exact inv.own_nonce_inv
            case medium =>
              exact hs'_keep.medium.trans inv.medium
            case stationBroadcasts =>
              rw [hs'_eq, hs5_eq]; dsimp only [s4, s4_pre]; rw [hs3_eq', hs2_eq, hs1_eq]; exact inv.station_broadcasts
            case transmitsEq =>
              rw [hs'_nd]; exact inv.transmits_eq
            case dadOne =>
              rw [hs'_nd]; exact inv.dad_one
            case clockEq =>
              rw [hqfin_arp, hs'_keep.now]; exact inv.clock_eq
            case deferredLe =>
              rw [hs'_keep.deferred, hs'_keep.now]; exact inv.deferred_le
            case lastDeferralLe =>
              rw [hs'_keep.last_deferral, hs'_keep.now]; exact inv.last_deferral_le
            case deferralsRel =>
              rw [hs'_keep.last_deferral, hs'_keep.prior_deferral, hs'_keep.now, hq_def]
              exact inv.deferrals_rel
            case addrs4Len =>
              rw [hs'_keep.addresses_len]; exact inv.addrs4_len
            case addrs4Nodup =>
              rw [hs'_keep.addresses, hs'_keep.addresses_len]; exact inv.addrs4_nodup
            case addrs4Eq =>
              rw [hqfin_addrs4, hs'_keep.addresses, hs'_keep.addresses_len]; exact inv.addrs4_eq
            case nbNodup =>
              rw [hs'_keep.neighbours]; exact inv.nb_nodup
            case nbResolvedInTable =>
              rw [hqfin_arp, hs'_keep.neighbours, hs'_keep.keep_ms, hs'_keep.now]; exact inv.nb_resolved_in_table
            case tablePro =>
              rw [hqfin_arp, hs'_keep.now]; exact inv.table_pro
            case askedBound =>
              rw [hqfin_arp, hs'_keep.neighbours, hs'_keep.now]; exact inv.asked_bound
            case nbAskedLe =>
              rw [hs'_keep.neighbours, hs'_keep.now]; exact inv.nb_asked_le
            case arpDueBound =>
              rw [hs'_keep.addresses_len, hs'_keep.neighbours, hs'_keep.arp_due]; exact inv.arp_due_bound
            case nbWantUnicast =>
              rw [hs'_keep.neighbours]; exact inv.nb_want_unicast
            case nbArpUnresolvedWanted =>
              rw [hs'_eq, hs5_eq]; dsimp only [s4, s4_pre]; rw [hs3_eq', hs2_eq, hs1_eq]; exact inv.nb_arp_unresolved_wanted
            case nbArpAttempts =>
              exact harpf.attempts
            case nbArpWaiting =>
              exact harpf.waiting
            case nbArpCooldown =>
              exact harpf.cooldown
            case nbUsedBound =>
              rw [hs'_keep.neighbours, hs'_keep.neighbours_used]; exact inv.nb_used_bound
            case nbHintValid =>
              rw [hs'_keep.neighbours, hs'_keep.neighbours_used, hs'_keep.neighbour_hint]; exact inv.nb_hint_valid
            case owedStartLt =>
              exact hs'_ost
            case owedLenLe =>
              exact hs'_olen.1
            case owedArpRel =>
              exact hs'_arp
            case deferredNowFresh =>
              exact resolve_owed_na_repair_post.dnf
            case owedNdRel =>
              exact hs'_nd_rel
            case owedUpStartLt =>
              rw [hs'_keep3.owed_up_start, upStartBeforeWrite]; exact hs2_ust
            case owedUpLenLe =>
              rw [hs'_keep3.owed_up_len]; exact hs3_ulen
            case owedUpEq =>
              rw [hqfin_up, hs'_keep3.owed_up, hs'_keep3.owed_up_start, hs'_keep3.owed_up_len]; exact hs3_upeq
            case ipv6Enabled =>
              rw [hqfin_eq]; exact hqns_f.ipv6_enabled
            case random =>
              rw [hs'_nd]; exact inv.random
            case ownLenLe =>
              rw [hs'_nd]; exact inv.own_len_le
            case ownNonzero =>
              rw [hs'_nd]; exact inv.own_nonzero
            case ownNodup =>
              rw [hs'_nd]; exact inv.own_nodup
            case ownEq =>
              rw [hqfin_own, hs'_nd]; exact inv.own_eq
            case dupsMem =>
              rw [hqfin_dups, hs'_nd]; exact inv.dups_mem
            case ownDadInv =>
              rw [hqfin_started, hqfin_dad, hs'_nd, hs'_keep.now]; exact inv.own_dad_inv
            case ownRefusedInv =>
              have hdr : q_fin.nd.dadRefused = q.nd.dadRefused := by
                rw [hqfin_eq]
                exact
                  (runs_preserve_dadRefused hruns_ns (fun e he _ _ hs => by
                    obtain ⟨⟨act, rfl⟩, -⟩ := hsil_ns e he; exact step_nsUnsendable_dadRefused hs)).trans
                  ((runs_preserve_dadRefused hruns_col (fun e he _ _ hs => by
                    obtain ⟨cl, a, _, rfl⟩ := hsil_col e he
                    exact step_evict_dadRefused hs)).trans rfl)
              rw [hdr, hqfin_started]; (try rw [hs'_nd]); (try rw [hs'_keep.now])
              exact inv.own_refused_inv
            case activeCountLt =>
              exact hact_le1
            case cacheNodup =>
              exact hcnodup1
            case cacheNonmcast =>
              intro n hn hnz
              have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
              rw [hcs, hc_val] at hn
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
              by_cases hja : j = at1.val
              · subst hja; rw [List.getElem_set_self, hpl1_addr]; exact haddr_nm
              · rw [List.getElem_set_ne (Ne.symm hja)] at hnz ⊢
                exact inv.cache_nonmcast _ (List.getElem_mem (by simpa using hj)) hnz
            case cacheEq =>
              intro a; rw [hqfin_eq, hs'_nd]; exact hqns_cache_eq a
            case cacheFields =>
              intro n hn hnz
              have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
              rw [hcs, hc_val] at hn
              rw [hqfin_eq, hs'_keep.now]
              have hdl : cacheDeadline s'.nd n = cacheDeadline s.nd n := by unfold cacheDeadline; rw [hs'_nd]
              rw [hdl]; exact hfields1 n hn hnz
            case cacheFailed =>
              have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
              rw [hcs, hc_val]
              refine cacheFailed_set _ _ _ inv.cache_failed (fun _ hf => ?_)
              rw [hpl1_live] at hf; cases hf
            case ndCooldown =>
              have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
              have hclock : s'.now = s.now := hs'_keep.now
              rw [hcs, hc_val, hclock]
              intro a hanz dl hdl
              have hfu : q_fin.nd.failedUntil (ip6Of a) = q_col.nd.failedUntil (ip6Of a) := by
                rw [hqfin_eq]; exact congrFun hqns_cd (ip6Of a)
              rw [hfu, hcooldown_col a hanz dl hdl]
              constructor
              · rintro ⟨row, hrow, haddr, hrf, hrdl⟩
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hrow
                by_cases hja : j = at1.val
                · subst hja; rw [List.getElem_set_self] at hrf; rw [hpl_live] at hrf; cases hrf
                · rw [List.getElem_set_ne (Ne.symm hja)] at haddr hrf hrdl
                  have hms : (s.nd.cache.val.set at1.val place1)[j]'(by simpa using hj) = s.nd.cache.val[j]'(by simpa using hj) :=
                    List.getElem_set_ne (Ne.symm hja) _
                  exact ⟨_, hms ▸ List.getElem_mem (by simpa using hj), haddr, hrf, hrdl⟩
              · rintro ⟨row, hrow, haddr, hrf, hrdl⟩
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hrow
                by_cases hja : j = at1.val
                · subst hja; rw [List.getElem_set_self] at hrf; rw [hpl1_live] at hrf; cases hrf
                · rw [List.getElem_set_ne (Ne.symm hja)] at haddr hrf hrdl
                  have hms : (s.nd.cache.val.set at1.val place)[j]'(by simpa using hj) = s.nd.cache.val[j]'(by simpa using hj) :=
                    List.getElem_set_ne (Ne.symm hja) _
                  exact ⟨_, hms ▸ List.getElem_mem (by simpa using hj), haddr, hrf, hrdl⟩
            case owedNsPerm =>
              rw [hqfin_eq, hs'_nd]; dsimp only; rw [hc_val]; exact hns_perm1
            case nsTimesBound =>
              intro a t ht
              rw [hqfin_nst] at ht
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
            case nsUnheldLe =>
              intro u hu; rw [hs'_nd] at hu; rw [hs'_keep.now]; exact hnu_b u hu
            case cacheSpacedLeSince =>
              intro n hn hnz l hl
              have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
              rw [hcs, hc_val] at hn
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
              by_cases hja : j = at1.val
              · subst hja; rw [List.getElem_set_self, hpl1_last] at hl; rw [List.getElem_set_self]
                have h1 := hpl_spaced l hl
                rcases hpl1_since with hpeq | hsn
                · rw [hpeq]; exact h1
                · rw [hsn]; exact Nat.le_trans h1 hpl_cf.since_le
              · rw [List.getElem_set_ne (Ne.symm hja)] at hnz hl ⊢
                exact inv.cache_spaced_le_since _ (List.getElem_mem (by simpa using hj)) hnz l hl
            case retransChangedAtLe =>
              rw [hqfin_ret, hs'_keep.now]; exact inv.retransChangedAt_le
            case routersNodup =>
              rw [hs'_nd]; exact hr_nodup1
            case routersEq =>
              intro a; rw [hs'_nd, hqfin_routers]; exact hr_eq1 a
            case routerPlaces =>
              rw [hs'_nd, hqfin_places, hqb_places, hs12_keep.nd_routers]
            case routersFields =>
              rw [hs'_nd, hs'_keep.now]; exact hr_f1
            case destsNodup =>
              rw [hs'_nd]; exact hd_nodup1
            case destsNonmcast =>
              rw [hs'_nd]; exact hd_nm1
            case destNextLt =>
              rw [hs'_nd]; exact inv.dest_next_lt
            case destsEq =>
              intro a; rw [hs'_nd, hqfin_dest]; exact hd_eq1 a
            case varsEq =>
              rw [hqfin_vars, hs'_nd]; exact inv.vars_eq
            case mtuBounds =>
              rw [hs'_nd, hs'_keep.device_mtu]; exact inv.mtu_bounds
            case retransBounds =>
              rw [hs'_nd]; exact inv.retrans_bounds
            case reachableBounds =>
              rw [hs'_nd]; exact inv.reachable_bounds
            case enabledEq =>
              rw [hqfin_enabled, hs'_nd]; exact inv.enabled_eq
            case enabledInv =>
              rw [hs'_nd, hs'_keep.now]; exact inv.enabled_inv
            case rsLen =>
              rw [hqfin_rs, hqfin_ras, hs'_nd, hs'_keep.now]; exact inv.rs_len
            case rsLast =>
              rw [hqfin_rs, hs'_nd, hs'_keep.now]; exact inv.rs_last
            case rsSolicitAt =>
              rw [hqfin_rs, hqfin_ras, hs'_nd]; exact inv.rs_solicit_at
            case dueBoundFld =>
              exact hdue'))

/-- Core spec for `discovery.Link.apply6` when no address resolution failed:
router removal, cache deletion or insertion/update (with optional `.collect` /
`.evict` eviction), optional `.nsUnsendable` when no assigned address exists,
deadline scheduling, and `resolve_owed_na` (with optional `.retargetNa`). -/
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
    (hresolicit_ok : actions.solicit ≠ .Nothing →
      ∀ nb ∈ s.nd.cache.val, nb.address = address → after1.any (fun e => decide (e.reach = nb.entry.reach)) = true →
        nb.want_ns = .Nothing ∧ nb.sent.val < 3)
    (hfresh_keep_routers : ∀ en, after1 = some en →
      (∀ nb ∈ s.nd.cache.val, nb.address ≠ address) → actions.routers = .Keep)
    (hfull_or_refused : ∀ en, after1 = some en →
      (∀ nb ∈ s.nd.cache.val, nb.address ≠ address) →
      (en.reach = .Stale ∨ en.reach = .Reachable) ∨
      ((∃ v, nd.Nd.victim Mem s.nd (apply6ClaimVal s address actions.solicit) = ok v ∧ v.val < 8) ∧
        s.owed_up_len.val < 32))
    (observed : Bool)
    (hquiet : observed = false → ∀ row ∈ s.nd.cache.val, row.address = address →
      row.failed = true → row.deadline.val ≤ s.now.val)
    (resolution : ∀ en, after1 = some en → en.reach = .Incomplete →
      s.resolution_serial ≠ core.num.U64.MAX ∨
        ∃ row ∈ s.nd.cache.val, row.address = address ∧ row.failed = false ∧ row.entry.reach = .Incomplete)
    (hkeep : actions.routers = .Keep := by first | rfl | simp [LinkEffect.no_actions_eq] | simp_all) :
    let q_base := apply6QBase s q address after1 actions confirmed m observed
    ∃ s' es q',
      discovery.Link.apply6 Mem s s.now address after1 actions confirmed = ok s' ∧
      s' = { s with
        resolution_serial := s'.resolution_serial
        nd := { s.nd with
          cache := s'.nd.cache, routers := s'.nd.routers, dests := s'.nd.dests,
          generation := s'.nd.generation, ns_unheld := s'.nd.ns_unheld }
        owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len
        owed_up := s'.owed_up, owed_up_len := s'.owed_up_len
        due := s'.due } ∧
      Apply6Post s address after1 actions s' ∧
      (Machines.Rfc.Runs (fun x => x = q_base) (_root_.Link.Calls.Step c) es q' ∨
        Apply6Refusal c s q address after1 m s' es q') ∧
      (∀ e ∈ es, Apply6SilentEvent c s q address e) ∧
      ((∀ en, after1 = some en → en.reach = .Incomplete → ∀ e ∈ es, (∃ a, e = .collect s.now.val a) ∨
        (∃ cl a, e = .evict s.now.val cl a) ∨
        ((∃ act, e = .nsUnsendable s.now.val (ip6Of address) act) ∧ ¬ ∃ a, q.nd.assigned a = true)) ∧
       (∀ e ∈ es.tail, ¬ ∃ cl a, e = .evict s.now.val cl a)) ∧
      StateInv c s' q' := by
  obtain ⟨h12⟩ := apply6_step12 inv address after1 actions confirmed m hm haddr_nz hnu hkeep
  cases after1 with
  | none =>
    obtain ⟨s', es, q', hrun, hshape, hpost, hruns, rfl, hinv'⟩ :=
      apply6_none_branch inv address actions confirmed m hm haddr_nz hsol_reach h12 observed hquiet
    have serialFrame : s'.resolution_serial = s.resolution_serial :=
      by conv_lhs => rw [hshape]
    exact ⟨s', [], q', hrun, by rw [serialFrame]; exact hshape, hpost, Or.inl hruns, by simp, ⟨(fun _ h => by cases h), by simp⟩, hinv'⟩
  | some en =>
    by_cases hfresh : h12.at0 = 8#usize
    · have h08 : h12.at0.val = 8 := by rw [hfresh]; rfl
      have hnot_mem : ∀ nb ∈ s.nd.cache.val, nb.address ≠ address := by
        intro nb hnb; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
        exact h12.hat0_ne j (by rw [cache_len_8] at hj; omega) _ (List.getElem?_eq_getElem hj)
      have hkeep_r : actions.routers = .Keep := hfresh_keep_routers en rfl hnot_mem
      have hs2_eq_s : h12.s2 = s := (h12.hs2_no_unr.2 hkeep_r hnu).2
      let claim := apply6ClaimVal h12.s2 address actions.solicit
      have hclaim_run : discovery.Link.claim_of Mem h12.s2 address actions.solicit = ok claim :=
        claim_of_spec h12.s2 address actions.solicit
      obtain ⟨v, victim_post⟩ := victim_spec h12.s2.nd claim
      have hv := victim_post.run
      have hv_le := victim_post.idx_le
      have hv_lt := victim_post.found
      have refusedApply6 (hreach : en.reach = .Stale ∨ en.reach = .Reachable)
          (hrefused : (∀ v', nd.Nd.victim Mem s.nd (apply6ClaimVal s address actions.solicit) = ok v' → ¬ v'.val < 8) ∨
            ¬ s.owed_up_len.val < 32)
          (hcapacity : (q.nd.routers (ip6Of address)).isNone = true ∨
            c.resolutionOwedUp.any (· ≤ q.nd.owedUp.length) = true) :
          let q' : _root_.Link.Calls.State := { q with nd := { q.nd with missedDeadline := m } }
          Apply6Post s address (some en) actions s ∧
            Apply6Refusal c s q address (some en) m s [] q' ∧ StateInv c s q' := by
        intro q'
        have noTarget (hcond : (∃ nb ∈ s.nd.cache.val, nb.address = address) ∨
            ((∃ v', nd.Nd.victim Mem s.nd (apply6ClaimVal s address actions.solicit) = ok v' ∧ v'.val < 8) ∧
              s.owed_up_len.val < 32)) : False := by
          rcases hcond with ⟨nb, hnb, ha⟩ | ⟨⟨v', hv', hv'lt⟩, hup⟩
          · exact hnot_mem nb hnb ha
          · rcases hrefused with hno_v | hno_up
            · exact hno_v v' hv' hv'lt
            · exact hno_up hup
        have hpost_s : Apply6Post s address (some en) actions s := {
          due_le := le_refl _
          owed_unchanged := fun _ _ => ⟨rfl, rfl, rfl⟩
          other_cache_mem := fun _ h _ _ => h
          target_cache_entry := fun nb hnb ha => absurd ha (hnot_mem nb hnb)
          routers_preserved := fun r hr hnz => ⟨r, hr, hnz, rfl⟩
          target_cache_exists := fun _ _ hcond => (noTarget hcond).elim,
          owed_len_le := le_refl _
          routers_kept := fun _ _ => ⟨rfl, rfl, rfl, le_refl _, Or.inl ⟨rfl, rfl⟩⟩
          target_cache_set := fun _ _ hcond => (noTarget hcond).elim,
          target_cache_live := fun nb hnb ha => absurd ha (hnot_mem nb hnb) }
        refine ⟨hpost_s, ⟨hnot_mem, ?_, rfl, rfl, rfl⟩, ?_⟩
        · refine ⟨inv.allowClaimEviction_eq, cache_none_of_absent inv address hnot_mem,
            ⟨readEntry en, rfl, ?_⟩, hcapacity⟩
          rcases hreach with h | h
          · exact Or.inl (by simp [readEntry, readReach, h])
          · exact Or.inr (by simp [readEntry, readReach, h])
        · exact inv.with_missedDeadline m (fun h => hm.mpr (Or.inl h))
      by_cases hv8 : v.val < 8
      · obtain ⟨before, hbef_get2, _⟩ := hv_lt hv8
        by_cases href : before.address ≠ 0#u128 ∧ before.entry.reach = .Incomplete ∧
            before.failed = false ∧ ¬ h12.s2.owed_up_len.val < 32
        · -- `give_up_place` refused because `owed_up` is full!
          obtain ⟨hbef_nz, hbef_inc, hbef_live, hup_full⟩ := href
          have hup_full_s : ¬ s.owed_up_len.val < 32 := by rwa [hs2_eq_s] at hup_full
          have hreach : en.reach = .Stale ∨ en.reach = .Reachable := by
            rcases hfull_or_refused en rfl hnot_mem with h | ⟨_, hup⟩
            · exact h
            · exact absurd hup hup_full_s
          have hv_ne8 : v ≠ 8#usize := fun e => by rw [e] at hv8; exact absurd hv8 (by decide)
          obtain ⟨before0, hbef0, hbef0v⟩ := LinkStationSend.ok_of_spec
            (Slice.index_usize_spec h12.s2.nd.cache.to_slice v (by simp [Slice.length, Array.val_to_slice]; exact hv8))
          have hbef0_eq : before0 = before := by
            have h := List.getElem?_eq_getElem (by rw [cache_len_8]; exact hv8 : v.val < h12.s2.nd.cache.val.length)
            rw [hbef_get2] at h; simp only [Array.val_to_slice] at hbef0v; rw [hbef0v]; exact Option.some.inj h.symm
          rw [hbef0_eq] at hbef0
          have hup_nlt : ¬ (h12.s2.owed_up_len < 32#usize) := by scalar_tac
          have hq_ref : Link.queue_up Mem h12.s2 (.Unreachable before.address before.resolution) 32#usize = ok (false, h12.s2) := by
            unfold Link.queue_up
            rw [ite_eq_right_of_eq_false _ _ (eq_false hup_nlt)]
          have hgive_ref : discovery.Link.give_up_place Mem h12.s2 before = ok (false, h12.s2) :=
            (LinkEffect.give_up_place_effect Mem h12.s2 before false h12.s2).mpr
              (.resolving hbef_inc hbef_live (up_capacity_spec h12.s2) hq_ref)
          have hrun_s : discovery.Link.apply6 Mem s s.now address (some en) actions confirmed = ok s := by
            have h := LinkEffect.apply6_of_run Mem s s.now address (some en) actions confirmed h12.s2
              (.kept h12.hsettle (.evictRefused hfresh hclaim_run hv hv_ne8 (mem_cache_ref h12.s2.nd.cache)
                hbef0 (same_reach_spec before.entry.reach en.reach)
                ((LinkEffect.apply6Exhausted_eq_false _ _ _).2 (fun incomplete _ => by
                  rcases hreach with stale | reachable
                  · cases incomplete.symm.trans stale
                  · cases incomplete.symm.trans reachable))
                hbef_nz hgive_ref))
            rwa [hs2_eq_s] at h
          have hcapacity : c.resolutionOwedUp.any (· ≤ q.nd.owedUp.length) = true := by
            rw [inv.maxResolutionOwedUp_eq, inv.owed_up_eq]
            simp only [List.length_map, ringElems, List.length_range, Option.any_some, decide_eq_true_eq]
            exact Nat.le_of_not_gt hup_full_s
          obtain ⟨hpost, refusal, finalInv⟩ := refusedApply6 hreach (Or.inr hup_full_s) (Or.inr hcapacity)
          exact ⟨s, [], _, hrun_s, rfl, hpost, Or.inr refusal, by simp, by simp, finalInv⟩
        · -- `v.val < 8` and `give_up_place` succeeds!
          obtain ⟨hpre⟩ := apply6_some_fresh_pre inv address en actions confirmed m observed haddr_nz
            haddr_active hsol_reach hinc_sol h12 hfresh
            (fun incomplete => (resolution en rfl incomplete).resolve_right (by
              rintro ⟨row, member, same, _, _⟩
              exact hnot_mem row member same))
            (fun v' hv' => by rw [hv, ok.injEq] at hv'; subst hv'; exact hv8)
            (fun v' hv' nb hnb hnz hinc hlive => by
              rw [hv, ok.injEq] at hv'; subst hv'
              rw [hbef_get2, Option.some.injEq] at hnb; subst hnb
              by_contra hge
              exact href ⟨hnz, hinc, hlive, hge⟩)
          obtain ⟨s', es, q', hrun, hshape, hpost, hruns, hsil, ⟨hinc_ev, htail⟩, hinv'⟩ :=
            apply6_finish inv address en actions confirmed m observed hm haddr_nz haddr_nm h12 hpre
          exact ⟨s', es, q', hrun, hshape, hpost, Or.inl hruns, hsil,
            ⟨fun en' heq hrc => by cases heq; exact hinc_ev hrc, htail⟩, hinv'⟩
      · -- `v.val = 8`: cache full for this claim!
        have hv_eq8 : v = 8#usize := UScalar.eq_of_val_eq (by have : (8#usize).val = 8 := rfl; omega)
        rw [hv_eq8] at hv
        have hv_s : nd.Nd.victim Mem s.nd (apply6ClaimVal s address actions.solicit) = ok 8#usize := by
          simpa only [hs2_eq_s, claim] using hv
        have hno_v : ∀ v', nd.Nd.victim Mem s.nd (apply6ClaimVal s address actions.solicit) = ok v' → ¬ v'.val < 8 := by
          intro v' hv' hlt; rw [hv_s, ok.injEq] at hv'; subst hv'; exact absurd hlt (by decide)
        have hreach : en.reach = .Stale ∨ en.reach = .Reachable := by
          rcases hfull_or_refused en rfl hnot_mem with h | ⟨⟨v', hv', hv'lt⟩, _⟩
          · exact h
          · exact absurd hv'lt (hno_v v' hv')
        have hrun_s : discovery.Link.apply6 Mem s s.now address (some en) actions confirmed = ok s := by
          have h := LinkEffect.apply6_of_run Mem s s.now address (some en) actions confirmed h12.s2
            (.kept h12.hsettle (.full hfresh hclaim_run hv))
          rwa [hs2_eq_s] at h
        have hnotRouter : (q.nd.routers (ip6Of address)).isNone = true := by
          cases hrouter : q.nd.routers (ip6Of address) with
          | none => rfl
          | some expiry =>
            have hlisted := is_router_iff inv address
            rw [hrouter] at hlisted
            simp only [is_router_spec, ok.injEq, Option.isSome_some] at hlisted
            have routerClaim : claim = .Router := by
              unfold claim apply6ClaimVal
              rw [hs2_eq_s, ite_eq_left hlisted]
            have fullRouter : VictimSpecPost s.nd .Router v := by
              simpa [hs2_eq_s, routerClaim] using victim_post
            exact False.elim (hv8 (victim_router_has_place inv fullRouter))
        obtain ⟨hpost, refusal, finalInv⟩ := refusedApply6 hreach (Or.inl hno_v) (Or.inl hnotRouter)
        exact ⟨s, [], _, hrun_s, rfl, hpost, Or.inr refusal, by simp, by simp, finalInv⟩
    · obtain ⟨hpre⟩ := apply6_some_update_pre inv address en actions confirmed m observed haddr_nz
        haddr_active hsol_reach hinc_sol hresolicit_ok h12 hfresh (resolution en rfl) hquiet
      obtain ⟨s', es, q', hrun, hshape, hpost, hruns, hsil, ⟨hinc_ev, htail⟩, hinv'⟩ :=
        apply6_finish inv address en actions confirmed m observed hm haddr_nz haddr_nm h12 hpre
      exact ⟨s', es, q', hrun, hshape, hpost, Or.inl hruns, hsil,
        ⟨fun en' heq hrc => by cases heq; exact hinc_ev hrc, htail⟩, hinv'⟩

/-! ## Part 4B: `resolve6_now`, `resolve6`, `pull_owed`, `pull`, and `prune_owed` -/

/-- Shared helper for the cache-miss insertion path of `discovery.Link.resolve6_now`. -/
private theorem resolve6_insert_helper {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (address : U128)
    (haddr_nz : address ≠ 0#u128) (haddr_ne1 : address ≠ 1#u128)
    (haddr_nm : address.val / 2 ^ 120 ≠ 0xff)
    (hno_cache_s : ∀ nb ∈ s.nd.cache.val, nb.address ≠ address)
    (hcredit : s.owed_up_len.val < 32)
    (room : s.resolution_serial ≠ core.num.U64.MAX) :
    let listed : Bool := (q.nd.routers (ip6Of address)).isSome
    ∃ s' es q',
      (do
        let claim ← discovery.Link.claim_of Mem s address nd.Solicit.Multicast
        let i4 ← nd.Nd.victim Mem s.nd claim
        if i4 = 8#usize then ok s
        else do
          let router ← if listed then ok nd.IsRouter.Yes else ok nd.IsRouter.No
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
       s'.keep_ms = s.keep_ms ∧ s'.arp_due = s.arp_due ∧
       s'.due.val ≤ s.due.val ∧ s'.due.val < U64.max ∧
       RsFieldsUnchangedOrCleared s s' ∧
       s' = { s with resolution_serial := s'.resolution_serial,
                     nd := { s.nd with cache := s'.nd.cache, ns_unheld := s'.nd.ns_unheld },
                     owed_up := s'.owed_up, owed_up_len := s'.owed_up_len, due := s'.due } ∧
       ((∃ a, q.nd.assigned a = true) → ∀ e ∈ es, (∃ a, e = .collect s.now.val a) ∨
         (∃ cl a, e = .evict s.now.val cl a) ∨ e = .resolve s.now.val (ip6Of address))) ∧
      StateInv c s' q' := by
  intro listed
  let claim := apply6ClaimVal s address nd.Solicit.Multicast
  have hclaim_exec : discovery.Link.claim_of Mem s address nd.Solicit.Multicast = ok claim :=
    claim_of_spec s address nd.Solicit.Multicast
  obtain ⟨v, victim_post⟩ := victim_spec s.nd claim
  have hv_exec := victim_post.run
  have hv_le := victim_post.idx_le
  have hv_full := victim_post.full
  let router : nd.IsRouter := if listed then .Yes else .No
  let after1 : Option nd.Entry := some { reach := .Incomplete, link := nd.NO_NEIGHBOUR6.entry.link, router := router }
  let acts : nd.Actions := { nd.NO_ACTIONS with solicit := .Multicast }
  have hnud : nd.nud_step none (nd.Event.Send router) = ok (after1, acts) := by
    dsimp only [after1, acts]
    rw [LinkEffect.nud_step_none_send]
    simp [nd.NO_NEIGHBOUR6]
  have hnone : q.nd.cache (ip6Of address) = none := cache_none_of_absent inv address hno_cache_s
  by_cases hv_lt : v.val < 8
  swap
  · -- No evictable place for this claim: the call keeps `s`.
    have hv8 : v = 8#usize := UScalar.eq_of_val_eq (by have := hv_le; simp; omega)
    have hdue : s.due.val < U64.max := by
      by_contra hge
      have hmax : s.due = core.num.U64.MAX := UScalar.eq_of_val_eq (by
        have hle := s.due.hBounds; rw [u64_max_val]; have := u64_max_nat; simp [UScalarTy.numBits] at hle; omega)
      have hnb0_lt : 0 < s.nd.cache.val.length := by rw [cache_len_8]; omega
      let nb0 := s.nd.cache.val[0]'hnb0_lt
      have hnb0_mem : nb0 ∈ s.nd.cache.val := List.getElem_mem hnb0_lt
      obtain ⟨hnz, hno⟩ := hv_full (by omega) nb0 hnb0_mem
      have hfl : nb0.failed = false := by
        cases hf : nb0.failed with
        | false => rfl
        | true =>
          have hdl := (inv.cache_failed nb0 hnb0_mem hnz hf).2.2
          have hdb := (inv.due_bound.2.2.1 nb0 hnb0_mem hnz).1
          have := u64_max_nat
          omega
      have hrc : nb0.entry.reach = .Stale := by
        have hact0 := activeCount_zero_of_due_max inv hmax
        have hnot_act : (nb0.address != 0#u128 && !nb0.failed && match nb0.entry.reach with
            | .Incomplete | .Delay | .Probe => true | _ => false) = false := by
          unfold activeCount at hact0
          have h0 := List.countP_eq_zero.mp hact0 nb0 hnb0_mem
          exact Bool.eq_false_iff.mpr h0
        cases hrc' : nb0.entry.reach with
        | Stale => rfl
        | Incomplete | Delay | Probe =>
          simp [hnz, hfl, hrc'] at hnot_act
        | Reachable =>
          have hcf := inv.cache_fields nb0 hnb0_mem hnz
          have hdl := hcf.deadline_eq hfl
          unfold cacheDeadline at hdl
          rw [hrc'] at hdl; dsimp only at hdl
          have hact_le : activeAt (nb0.since.val + s.nd.reachable_ms.val) ≤ U64.max - 1 := Nat.min_le_right _ _
          have hdb := (inv.due_bound.2.2.1 nb0 hnb0_mem hnz).1
          have := u64_max_nat; omega
      rcases hno with hrt | hrank
      · have hrt_eq := is_router_iff inv nb0.address
        rw [hrt, router_none_of_due_max inv hmax, ok.injEq] at hrt_eq
        cases hrt_eq
      · have hwn : nb0.want_ns = .Nothing := by
          by_contra hwn
          have hdb := (inv.due_bound.2.2.1 nb0 hnb0_mem hnz).2 hwn
          have hact_le : activeAt (whenReady nb0.ns_spaced_from s.nd.retrans_ms.val) ≤ U64.max - 1 :=
            Nat.min_le_right _ _
          have := u64_max_nat; omega
        have hpr1 : (LinkEffect.placeRankValue nb0).val = 1 := by
          simp [LinkEffect.placeRankValue, hfl, hrc, hwn]
        have hcm_ge1 : 1 ≤ (LinkEffect.claimMostValue claim).val := by
          cases claim <;> decide
        omega
    refine ⟨s, [], q, by rw [hclaim_exec, Std.bind_ok, hv_exec, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true hv8)],
      .nil rfl, by simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun nb hnb _ _ => hnb, fun nb hnb ha => absurd ha (hno_cache_s nb hnb),
      fun r hr hnz => ⟨r, hr, hnz, rfl⟩,
      ⟨rfl, rfl, rfl, rfl, le_refl _, hdue, rsFieldsUnchangedOrCleared_refl s, rfl,
        fun _ e he => by cases he⟩, inv⟩
  have hv_ne8 : v ≠ 8#usize := fun h => by rw [h] at hv_lt; exact absurd hv_lt (by decide)
  obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
  have rfcRoom : q.nd.resolutionSerial < 2 ^ 64 - 1 := by
    rw [inv.resolution_serial_eq, ← u64_max_nat, ← u64_max_val]
    have bounded : s.resolution_serial.val ≤ core.num.U64.MAX.val := by
      rw [u64_max_val]
      have h := s.resolution_serial.hBounds
      have maxVal := u64_max_nat
      simp [UScalarTy.numBits] at h
      omega
    exact Nat.lt_of_le_of_ne bounded (fun eq => room (UScalar.eq_of_val_eq eq))
  have hstep_res : _root_.Link.Calls.Step c q (.resolve s.now.val (ip6Of address))
      (apply6QBase s q address after1 acts discovery.Confirmed.No m) := by
    refine LinkStep.resolve_iff.mpr ⟨m, { clock_le := by rw [inv.clock_eq], ethernet := inv.bareIp_false, ipv6_on := inv.ipv6_enabled, uncached := hnone, not_cooling := ?_, resolution_room := rfcRoom, specified := Bool.eq_false_iff.mpr (fun h => haddr_nz ((isUnspecified_ip6Of_iff address).mp h)), not_loopback := Bool.eq_false_iff.mpr (fun h => haddr_ne1 ((isLoopback_ip6Of_iff address).mp h)), not_multicast := isMulticast_ip6Of_false address haddr_nm, missed := hm, next := ?_ }⟩
    · intro cooling
      obtain ⟨row, member, same, _, _⟩ := (inv.nd_coolingDown_iff address haddr_nz).mp cooling
      exact hno_cache_s row member same
    dsimp only [apply6QBase, readConfirmed]
    rw [state_at_self q s.now.val inv.clock_eq]
    have hnud_r : _root_.Link.Nd.Host.nudStep none (.send (q.nd.routers (ip6Of address)).isSome) =
        (after1.map readEntry, readActions acts) := by
      dsimp only [after1, acts, router]
      change _root_.Link.Nd.Host.nudStep none (.send listed) = _
      cases listed <;> simp [readEntry, readReach, readActions, LinkEffect.no_actions_eq, _root_.Link.Nd.Host.nudStep]
    rw [hnud_r]; simp only [Bool.false_and]
    have hcap_none : (if acts.queued = .Unreachable then some 32 else none) = none := by
      simp [acts, LinkEffect.no_actions_eq]
    rw [hcap_none]
    have hsince_eq : (fun x => if x = ip6Of address ∧ acts.solicit ≠ .Nothing then s.now.val
        else ((q.nd.setEntry s.now.val (ip6Of address) (after1.map readEntry) false).act (ip6Of address) (readActions acts)).since x) =
        ((q.nd.setEntry s.now.val (ip6Of address) (after1.map readEntry) false).act (ip6Of address) (readActions acts)).since := by
      funext x; split_ifs with hx
      · rw [hx.1]; simp [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hnone, after1]
      · rfl
    simp only [hsince_eq, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨s', es, q', happly, hs'_eq, hpost, hruns, hsil, ⟨hinc_ev, _⟩, hinv'⟩ :=
    apply6_spec inv address after1 acts discovery.Confirmed.No m hm
      haddr_nz haddr_nm
      (fun _ _ _ => haddr_ne1)
      ⟨fun _ => ⟨_, rfl, rfl⟩, by simp [acts]⟩
      (fun _ _ _ _ => by simp [acts])
      (by simp [acts, LinkEffect.no_actions_eq])
      (fun _ nb hnb hna _ => absurd hna (hno_cache_s nb hnb))
      (fun _ _ _ => by simp [acts, LinkEffect.no_actions_eq])
      (fun _ _ _ => Or.inr ⟨⟨v, hv_exec, hv_lt⟩, hcredit⟩) false
      (fun _ row member same => (hno_cache_s row member same).elim)
      (fun _ _ _ => Or.inl room) (by simp [acts, LinkEffect.no_actions_eq])
  have hruns := hruns.resolve_right (fun refused => by
    obtain ⟨nb, present, addressEq⟩ := hpost.target_cache_exists _ rfl
      (Or.inr ⟨⟨v, hv_exec, hv_lt⟩, hcredit⟩)
    rw [refused.nativeEq] at present
    exact refused.fresh nb present addressEq)
  have hexec : (do
      let claim_ ← discovery.Link.claim_of Mem s address nd.Solicit.Multicast
      let i4 ← nd.Nd.victim Mem s.nd claim_
      if i4 = 8#usize then ok s
      else do
        let router_ ← if listed then ok nd.IsRouter.Yes else ok nd.IsRouter.No
        let (after1_, actions_) ← nd.nud_step none (nd.Event.Send router_)
        discovery.Link.apply6 Mem s s.now address after1_ actions_ discovery.Confirmed.No) = ok s' := by
    rw [hclaim_exec, Std.bind_ok, hv_exec, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hv_ne8)]
    have hr_bind : (if listed then ok nd.IsRouter.Yes else ok nd.IsRouter.No) = ok router := by
      dsimp only [router]; cases listed <;> rfl
    rw [hr_bind, Std.bind_ok, hnud, Std.bind_ok]; exact happly
  have howed := hpost.owed_unchanged (by simp [acts, LinkEffect.no_actions_eq]) (fun en ha => by simp [after1] at ha; subst ha; rfl)
  have hdue_lt_max : s'.due.val < U64.max := by
    obtain ⟨nb', hnb'_mem, hnb'_addr⟩ := hpost.target_cache_exists _ rfl (Or.inr ⟨⟨v, hv_exec, hv_lt⟩, hcredit⟩)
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
      have hdl := hnb'_cf.deadline_eq hlive'
      unfold cacheDeadline at hdl
      rw [hnb'_en, hwn] at hdl; dsimp only at hdl
      have hact_le : activeAt (nb'.since.val + s'.nd.retrans_ms.val) ≤ U64.max - 1 := Nat.min_le_right _ _
      have := hdb.1; have := u64_max_nat; omega
    | Multicast | Unicast =>
      have hdb2 := hdb.2 (by simp [hwn])
      have hact_le : activeAt (whenReady nb'.ns_spaced_from s'.nd.retrans_ms.val) ≤ U64.max - 1 :=
        Nat.min_le_right _ _
      have := u64_max_nat; omega
  have hno_mut := hpost.routers_kept (by simp [acts, LinkEffect.no_actions_eq]) (by simp [acts, LinkEffect.no_actions_eq])
  have hs'_struct : s' = { s with
      resolution_serial := s'.resolution_serial
      nd := { s.nd with cache := s'.nd.cache, ns_unheld := s'.nd.ns_unheld }
      owed_up := s'.owed_up, owed_up_len := s'.owed_up_len, due := s'.due } := by
    conv_lhs => rw [hs'_eq]
    rw [howed.1, howed.2.1, howed.2.2, hno_mut.routers, hno_mut.dests, hno_mut.generation]
  refine ⟨s', .resolve s.now.val (ip6Of address) :: es, q', hexec,
    runs_append (runs_single_step hstep_res) hruns,
    fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ ⟨rfl, rfl, rfl, rfl, Or.inr rfl⟩) (fun h => (hsil e h).1),
    by rw [hs'_eq], by rw [hs'_eq], by rw [hs'_eq], by rw [hs'_eq],
    howed.1, howed.2.1, howed.2.2, hpost.other_cache_mem, ?_, hpost.routers_preserved,
    ⟨by rw [hs'_eq], by rw [hs'_eq], by rw [hs'_eq], by rw [hs'_eq],
      hpost.due_le, hdue_lt_max,
      ⟨by rw [hs'_eq], by rw [hs'_eq], by rw [hs'_eq], by rw [hs'_eq], Or.inl (by rw [hs'_eq])⟩,
      hs'_struct,
      fun hass e he => (List.mem_cons.mp he).elim (fun h => Or.inr (Or.inr h)) fun h =>
        (hinc_ev _ rfl rfl e h).elim Or.inl (fun h2 => h2.elim (Or.inr ∘ Or.inl) (fun ⟨_, hna⟩ => absurd hass hna))⟩, hinv'⟩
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
      s'.keep_ms = s.keep_ms ∧ s'.arp_due = s.arp_due ∧
      s'.nd.own = s.nd.own ∧ s'.nd.own_len = s.nd.own_len ∧
      RsFieldsUnchangedOrCleared s s' ∧
      s'.due.val ≤ s.due.val ∧
       (s'.due = core.num.U64.MAX →
         s' = s ∧
         (s'.owed_up_len = 0#usize →
           s.resolution_serial ≠ core.num.U64.MAX →
           address ≠ 0#u128 → address ≠ 1#u128 → address.val / 2 ^ 120 ≠ 0xff →
           (∃ o ∈ s.nd.own.val.take s.nd.own_len.val, o.state = .Assigned) →
           ∃ n ∈ s.nd.cache.val, n.address ≠ 0#u128 ∧ n.address = address)) ∧
       s' = { s with resolution_serial := s'.resolution_serial,
                     nd := { s.nd with cache := s'.nd.cache, ns_unheld := s'.nd.ns_unheld },
                     owed_up := s'.owed_up, owed_up_len := s'.owed_up_len, due := s'.due } ∧
       ((∃ a, q.nd.assigned a = true) → ∀ e ∈ es, (∃ a, e = .collect s.now.val a) ∨
         (∃ cl a, e = .evict s.now.val cl a) ∨ e = .resolve s.now.val (ip6Of address)))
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
  by_cases exhausted : s.resolution_serial = core.num.U64.MAX
  · refine ⟨s, [], q, {
      run := LinkEffect.resolve6_now_exhausted s s.now address exhausted
      runs := .nil rfl
      silent := by simp
      now_eq := rfl
      owed_eq := rfl
      owed_start_eq := rfl
      owed_len_eq := rfl
      cache_incomplete := fun h => by rw [h]; rfl
      fields_kept := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rsFieldsUnchangedOrCleared_refl s,
        le_refl _, fun _ => ⟨rfl, fun _ room => (room exhausted).elim⟩, rfl, by simp⟩
      inv := inv
      fresh := fun _ h _ => Or.inl h }⟩
  have serialRead : decide (s.resolution_serial = core.num.U64.MAX) = false :=
    decide_eq_false exhausted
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
                        fields_kept := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rsFieldsUnchangedOrCleared_refl s, le_refl _, fun _ => ⟨rfl, fun _ _ h0 h1 hm _ => by
                            rcases hskip with h | h | h
                            · exact absurd h h0
                            · exact absurd h h1
                            · exact absurd h hm⟩, rfl, by simp⟩,
                        inv := inv,
                        fresh := fun _ h _ => Or.inl h }⟩
    unfold discovery.Link.resolve6_now; rw [hmcast, Std.bind_ok]; simp only [serialRead, Bool.false_or, hcond, ↓reduceIte]
  · push Not at hskip
    obtain ⟨haddr_nz, haddr_ne1, haddr_nm⟩ := hskip
    have hcond_f : (((decide (address = 0#u128) || decide (address = 1#u128)) || decide (address.val / 2 ^ 120 = 0xff))) = false := by
      have hd0 : decide (address = 0#u128) = false := decide_eq_false haddr_nz
      have hd1 : decide (address = 1#u128) = false := decide_eq_false haddr_ne1
      have hdm : decide (address.val / 2 ^ 120 = 0xff) = false := decide_eq_false haddr_nm
      simp only [hd0, hd1, hdm, Bool.or_self]
    let s1 : ArrayLink := s
    have serialRead1 : decide (s1.resolution_serial = core.num.U64.MAX) = false := serialRead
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
        (Slice.index_usize_spec s1.nd.cache.to_slice pl (by simp [Slice.length, Array.val_to_slice]; omega))
      obtain ⟨_, nb_p, hnb_p_get, hnb_p_addr⟩ := hpl_lt hpl8_nat
      have hen0_eq : en0 = nb_p := by
        have h := List.getElem?_eq_getElem (by rw [cache_len_8]; exact hpl8_nat : pl.val < s1.nd.cache.val.length)
        rw [hnb_p_get] at h; simp only [Array.val_to_slice] at hen0v; rw [hen0v]; exact Option.some.inj h.symm
      rw [hen0_eq] at hen0
      obtain ⟨ac, hac, hac_v⟩ := active_count_spec s1.nd
      have hac_le8 : ac.val ≤ 8 := by rw [hac_v.1]; exact hinv1.active_count_le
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
          refine ⟨by simp; omega, ?_⟩
          rw [hup0]
          change 0 + pendingArpCount s1 + pendingNdCount s1 + _ < 32
          simp; omega
        have hnb_nz : nb_p.address ≠ 0#u128 := hnb_p_addr ▸ haddr_nz
        have hnb_cf := hinv1.cache_fields nb_p hnb_mem hnb_nz
        have hnb_wn : nb_p.want_ns = .Nothing := by
          by_contra hne; have h := (hnb_cf.want_ns_sent hne).2; rw [hrc_st] at h; rcases h with h | h <;> cases h
        have hnb_el : s1.nd.cache.val[pl.val]'(by rw [cache_len_8]; exact hpl8_nat) = nb_p := by
          have h := List.getElem?_eq_getElem (by rw [cache_len_8]; exact hpl8_nat : pl.val < s1.nd.cache.val.length)
          rw [hnb_p_get] at h; exact Option.some.inj h.symm
        let s2 : ArrayLink := { s1 with nd := { s1.nd with ns_unheld := whenMax s1.nd.ns_unheld nb_p.ns_spaced_from } }
        have hs2_note : discovery.Link.note_ns_evicted Mem s1 nb_p.ns_spaced_from = ok s2 := note_ns_evicted_spec s1 nb_p.ns_spaced_from
        have hs2_eq : s2 = { s1 with nd := { s1.nd with ns_unheld := whenMax s1.nd.ns_unheld nb_p.ns_spaced_from } } := rfl
        obtain ⟨sl2, hsl2, hsl2v⟩ := LinkStationSend.ok_of_spec
          (Slice.update_spec s2.nd.cache.to_slice pl nd.NO_NEIGHBOUR6 (by simp [Slice.length, Array.val_to_slice]; omega))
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
          refine LinkStep.collect_iff.mpr ⟨readEntry nb_p.entry, m_c,
            { clock_le := by rw [hinv1.clock_eq]
              not_router := by rw [router_none_of_due_max hinv1 hdue_max (ip6Of address)]; rfl
              cache_eq := hq1_cache_a
              collectable := Or.inl (by simp [readEntry, readReach, hrc_st])
              missed := hm_c
              next := ?_ }⟩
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
          rw [hno0]; simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, haddr_nz]
          by_cases ha : a = ip6Of address
          · subst ha; simp [q_col, _root_.Link.Calls.NdState.setEntry]
          · simp [q_col, _root_.Link.Calls.NdState.setEntry, ha, hinv1.cache_eq a]
        have hinv_col : StateInv c s_col q_col := by
          have hinv_m := hinv1.with_missedDeadline m_c (fun h => hm_c.mpr (Or.inl h))
          exact
            (LinkStateFrame.inv_frame hinv_m [.ndCache, .ndNsUnheld] [.ndCache, .ndSince, .ndSent, .ndOwedNs]
              (by frame_same [hscol_eq])
              (by
                have serial : q_col.nd.resolutionSerial = q1.nd.resolutionSerial := by
                  simp [q_col, _root_.Link.Calls.NdState.setEntry]
                frame_same [serial])
              (by
                state_frame_rest
                case owedNdRel =>
                  obtain ⟨dr, lv, hp, hd, hl⟩ := hinv1.owed_nd_rel
                  refine ⟨dr, lv, hp, fun x hx => Or.inl (missedAt_of_dropped_mem hinv1 hm_c hp hd hx), ?_⟩
                  rw [hscol_eq]
                  refine hl.imp fun _ _ hr => ndNaRel_congr (q := q1) (q' := q_col) hr rfl rfl ?_
                  intro a
                  by_cases same : a = ip6Of address
                  · left; simp [q_col, _root_.Link.Calls.NdState.setEntry, same]
                  · right; simp [q_col, _root_.Link.Calls.NdState.setEntry, same]
                case activeCountLt =>
                  rw [hscol_eq]; dsimp only; rw [hact_col]; exact hinv1.active_count_le
                case cacheNodup =>
                  intro i j hi hj hij x y hx hy h1nz h2nz
                  rw [hscol_eq] at hx hy; dsimp only at hx hy; rw [hc_val] at hx hy
                  by_cases hi0 : i = pl.val
                  · subst hi0; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hpl8_nat)] at hx; cases hx; simp [nd.NO_NEIGHBOUR6] at h1nz
                  · rw [List.getElem?_set_ne (Ne.symm hi0)] at hx
                    by_cases hj0 : j = pl.val
                    · subst hj0; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hpl8_nat)] at hy; cases hy; simp [nd.NO_NEIGHBOUR6] at h2nz
                    · rw [List.getElem?_set_ne (Ne.symm hj0)] at hy
                      exact hinv1.cache_nodup i j hi hj hij x y hx hy h1nz h2nz
                case cacheNonmcast =>
                  intro nb hnb hnbz; rw [hscol_eq] at hnb; dsimp only at hnb; rw [hc_val] at hnb
                  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                  by_cases hjp : j = pl.val
                  · subst hjp; rw [List.getElem_set_self] at hnbz; simp [nd.NO_NEIGHBOUR6] at hnbz
                  · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz ⊢
                    exact hinv1.cache_nonmcast _ (List.getElem_mem (by simpa using hj)) hnbz
                case cacheEq =>
                  intro a; rw [hscol_eq]; exact hcol_cache_eq a
                case cacheFields =>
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
                case cacheTokens =>
                  rw [hscol_eq]; dsimp only; rw [hc_val]
                  exact cacheTokens_set _ _ _ hinv1.cache_tokens (fun nz _ _ => by
                    exact (nz (by simp [nd.NO_NEIGHBOUR6])).elim)
                case cacheFailed =>
                  rw [hscol_eq]; dsimp only; rw [hc_val]
                  exact cacheFailed_set _ _ _ hinv1.cache_failed (fun h => (h (by simp [nd.NO_NEIGHBOUR6])).elim)
                case ndCooldown =>
                  rw [hscol_eq]
                  change NdCooldownInv c_arr.val s1.now.val q_col.nd
                  rw [hc_val]
                  have live := live_of_not_incomplete hinv1 hnb_mem hnb_nz (by rw [hrc_st]; decide)
                  exact hinv1.nd_cooldown.writeWithoutFailure hnb_p_get (by simp [live])
                    (by simp [nd.NO_NEIGHBOUR6]) rfl
                case owedNsPerm =>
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
                case nsTimesBound =>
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
                case nsUnheldLe =>
                  intro u hu; rw [hscol_eq] at hu ⊢; dsimp only at hu ⊢
                  exact whenMax_le_bound s1.nd.ns_unheld nb_p.ns_spaced_from s1.now.val hinv1.ns_unheld_le
                    hnb_cf.spaced_le u hu
                case cacheSpacedLeSince =>
                  intro nb hnb hnbz l hl; rw [hscol_eq] at hnb; dsimp only at hnb; rw [hc_val] at hnb
                  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                  by_cases hjp : j = pl.val
                  · subst hjp; rw [List.getElem_set_self] at hnbz; simp [nd.NO_NEIGHBOUR6] at hnbz
                  · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz hl ⊢
                    exact hinv1.cache_spaced_le_since _ (List.getElem_mem (by simpa using hj)) hnbz l hl
                case dueBoundFld =>
                  obtain ⟨d1, d2, d3, d4⟩ := hinv1.due_bound
                  refine ⟨by rw [hscol_eq]; exact d1, by rw [hscol_eq]; exact d2, ?_, by rw [hscol_eq]; exact d4⟩
                  intro nb hnb hnbz; rw [hscol_eq] at hnb ⊢; dsimp only at hnb ⊢; rw [hc_val] at hnb
                  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                  by_cases hjp : j = pl.val
                  · subst hjp; rw [List.getElem_set_self] at hnbz; simp [nd.NO_NEIGHBOUR6] at hnbz
                  · rw [List.getElem_set_ne (Ne.symm hjp)] at hnbz ⊢
                    obtain ⟨da, db⟩ := d3 _ (List.getElem_mem (by simpa using hj)) hnbz
                    exact ⟨da, db⟩))
        have hcol_credit : s_col.owed_up_len.val < 32 := by rw [hscol_eq]; dsimp only; rw [hup0]; simp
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
        obtain ⟨s', es_ins, q', hins_exec, hruns_ins, hsil_ins, hs'_now, hs'_own, hs'_own_len, _, hs'_ow, hs'_ost, hs'_olen, hcache_other, hcache_a, _, ⟨insAddresses, insNeighbours, insKeep, insArpDue, insDueLe, insDueLt, insRs, insShape, insEvents⟩, hinv'⟩ :=
          resolve6_insert_helper hinv_col address haddr_nz haddr_ne1 haddr_nm hno_col hcol_credit (by rw [hscol_eq]; exact exhausted)
        have hscol_now : s_col.now = s.now := by rw [hscol_eq]
        have hscol_ow : s_col.owed = s.owed ∧ s_col.owed_start = s.owed_start ∧ s_col.owed_len = s.owed_len := by
          rw [hscol_eq]; exact ⟨rfl, rfl, rfl⟩
        obtain ⟨colAddresses, colNeighbours, colKeep, colArpDue, colOwn, colOwnLen, colDue⟩ : s_col.addresses_len = s.addresses_len ∧ s_col.neighbours = s.neighbours ∧
            s_col.keep_ms = s.keep_ms ∧ s_col.arp_due = s.arp_due ∧
            s_col.nd.own = s.nd.own ∧ s_col.nd.own_len = s.nd.own_len ∧ s_col.due = s.due := by
          rw [hscol_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        have hlisted_c : nd.Nd.is_router Mem s_col.nd address = ok (q_col.nd.routers (ip6Of address)).isSome :=
          is_router_iff hinv_col address
        obtain ⟨ac_c, hac_c, hac_c_v⟩ := active_count_spec s_col.nd
        have hac_c_eq : ac_c = ac := UScalar.eq_of_val_eq (by rw [hac_c_v.1, hac_v.1, hscol_eq]; dsimp only; exact hact_col)
        rw [hac_c_eq] at hac_c
        have hnot_ge : ¬ (ac1 ≥ 8#usize) := fun h => by have : ac1.val ≥ 8 := h; omega
        have unlisted : q_col.nd.routers (ip6Of address) = none :=
          router_none_of_due_max hinv1 hdue_max (ip6Of address)
        have hguard_f : (decide (¬ (q_col.nd.routers (ip6Of address)).isSome = true) && decide (ac1 ≥ 8#usize)) = false := by
          simp [unlisted, hnot_ge]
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
                                                                         fields_kept := ⟨insAddresses.trans colAddresses, insNeighbours.trans colNeighbours,
                                                                             insKeep.trans colKeep,
                                                                             insArpDue.trans colArpDue,
                                                                             hs'_own.trans colOwn, hs'_own_len.trans colOwnLen,
                                                                             rsFieldsUnchangedOrCleared_trans hscol_rs insRs,
                                                                             by have hle := insDueLe; rw [colDue] at hle; exact hle,
                                                                             fun hmax => by
                                                                               exfalso
                                                                               have hlt := insDueLt
                                                                               rw [hmax, u64_max_val] at hlt; exact Nat.lt_irrefl _ hlt,
                                                                             by rw [insShape, hscol_eq],
                                                                             fun hass e he => (List.mem_cons.mp he).elim (fun h => Or.inl ⟨ip6Of address, h⟩) fun h =>
                                                                               insEvents (by simpa [q_col, q1, _root_.Link.Calls.NdState.assigned, _root_.Link.Calls.NdState.setEntry] using hass) e h⟩,
                                                                         inv := hinv',
                                                                         fresh := ?_ }⟩
        · change discovery.Link.resolve6_now Mem s1 s1.now address = ok s'
          unfold discovery.Link.resolve6_now
          rw [hmcast, Std.bind_ok]; simp only [serialRead1, Bool.false_or, hcond_f, Bool.false_eq_true, ↓reduceIte,
            hpl, cache_len_eq, ite_eq_left hpl8, array_as_ref_eq, hen0, hrc_st, hac, hac1, Std.bind_ok]
          have hd_due : decide (s1.due = core.num.U64.MAX) = true := decide_eq_true hdue_max
          have hd_up : decide (s1.owed_up_len = 0#usize) = true := decide_eq_true hup0
          have hd_ac : decide (ac1 < 8#usize) = true := decide_eq_true hac1_lt8
          simp only [hd_due, hd_up, hd_ac, Bool.true_and, ↓reduceIte, credit, hs2_note, Std.bind_ok,
            array_as_mut_eq, uncurry_apply_pair, hsl2]
          change (do
            let listed ← nd.Nd.is_router Mem s_col.nd address
            let i4 ← nd.Nd.active_count Mem s_col.nd
            let i5 ← i4 + 1#usize
            if (¬ listed) && (i5 >= 8#usize) then ok s_col
            else do
              let claim ← discovery.Link.claim_of Mem s_col address nd.Solicit.Multicast
              let i7 ← nd.Nd.victim Mem s_col.nd claim
              if i7 = 8#usize then ok s_col
              else do
                let router ← if listed then ok nd.IsRouter.Yes else ok nd.IsRouter.No
                let (after1, actions) ← nd.nud_step none (nd.Event.Send router)
                discovery.Link.apply6 Mem s_col s1.now address after1 actions discovery.Confirmed.No) = ok s'
          rw [hlisted_c, Std.bind_ok, hac_c, Std.bind_ok, hac1, Std.bind_ok]
          rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [hguard_f]; decide)), ← hs1_now, ← hscol_now]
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
                            fields_kept := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rsFieldsUnchangedOrCleared_refl s, le_refl _, fun _ => ⟨rfl, fun _ _ _ _ _ _ =>
                                ⟨nb_p, List.mem_of_getElem? hnb_p_get, hnb_p_addr ▸ haddr_nz, hnb_p_addr⟩⟩, rfl, by simp⟩,
                            inv := inv,
                            fresh := fun _ h _ => Or.inl h }⟩
        change discovery.Link.resolve6_now Mem s1 s1.now address = ok s1
        unfold discovery.Link.resolve6_now
        rw [hmcast, Std.bind_ok]; simp only [serialRead1, Bool.false_or, hcond_f, Bool.false_eq_true, ↓reduceIte,
          hpl, cache_len_eq, ite_eq_left hpl8, array_as_ref_eq, hen0, hac, hac1, Std.bind_ok]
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
                            fields_kept := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rsFieldsUnchangedOrCleared_refl s, le_refl _, fun _ => ⟨rfl, fun _ _ _ _ _ ⟨o, ho, hasg⟩ =>
                                absurd hasg (hasrc_z has0 o ho)⟩, rfl, by simp⟩,
                            inv := inv,
                            fresh := fun _ h _ => Or.inl h }⟩
        change discovery.Link.resolve6_now Mem s1 s1.now address = ok s1
        unfold discovery.Link.resolve6_now
        rw [hmcast, Std.bind_ok]; simp only [serialRead1, Bool.false_or, hcond_f, Bool.false_eq_true, ↓reduceIte,
          hpl, cache_len_eq, ite_eq_right hpl8, hasrc, ite_eq_left has0, Std.bind_ok]
      · obtain ⟨granted, credit⟩ : ∃ granted, Link.has_resolution_credit Mem s1 true = ok granted :=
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
                              fields_kept := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rsFieldsUnchangedOrCleared_refl s, le_refl _,
                                  fun max => ⟨rfl, fun quiet _ _ _ _ _ => ?_⟩, rfl, by simp⟩,
                              inv := inv,
                              fresh := fun _ h _ => Or.inl h }⟩
          · change discovery.Link.resolve6_now Mem s1 s1.now address = ok s1
            unfold discovery.Link.resolve6_now
            rw [hmcast, Std.bind_ok]
            simp only [serialRead1, Bool.false_or, hcond_f, Bool.false_eq_true, ↓reduceIte, hpl, cache_len_eq, ite_eq_right hpl8,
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
              dsimp only [s1]
              rw [has_resolution_credit_spec s true hinv1.owed_up_len_le, ok.injEq, decide_eq_true_eq]
              rw [pending, quiet]
              exact ⟨by simp; omega, by simp; omega⟩
            rw [granted, ok.injEq] at credit
            contradiction
        have hcredit_lt32 : s1.owed_up_len.val < 32 := by
          have h := credit
          rw [has_resolution_credit_spec s1 true hinv1.owed_up_len_le, ok.injEq, decide_eq_true_eq] at h
          have := h.2
          omega
        have hlisted : nd.Nd.is_router Mem s1.nd address = ok (q1.nd.routers (ip6Of address)).isSome :=
          is_router_iff hinv1 address
        obtain ⟨ac, hac, hac_v⟩ := active_count_spec s1.nd
        have hac_le8 : ac.val ≤ 8 := by rw [hac_v.1]; exact hinv1.active_count_le
        obtain ⟨ac1, hac1, hac1_v⟩ := LinkStationSend.ok_of_spec
          (Usize.add_spec (x := ac) (y := 1#usize) (usize_add1_bound (by omega)))
        have hac1_val : ac1.val = ac.val + 1 := by simpa using hac1_v
        by_cases hguard : (decide (¬ (q1.nd.routers (ip6Of address)).isSome = true) && decide (ac1 ≥ 8#usize)) = true
        · have hge : ac1 ≥ 8#usize := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
            exact hguard.2
          refine ⟨s, [], q, { run := ?_,
                              runs := .nil rfl,
                              silent := by simp,
                              now_eq := rfl,
                              owed_eq := rfl,
                              owed_start_eq := rfl,
                              owed_len_eq := rfl,
                              cache_incomplete := fun h => by rw [h]; rfl,
                              fields_kept := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rsFieldsUnchangedOrCleared_refl s, le_refl _, fun hmax => by
                                  exfalso
                                  have hz := activeCount_zero_of_due_max inv hmax
                                  have : ac1.val ≥ 8 := hge
                                  have : ac.val = 0 := by rw [hac_v.1]; exact hz
                                  omega, rfl, by simp⟩,
                              inv := inv,
                              fresh := fun _ h _ => Or.inl h }⟩
          change discovery.Link.resolve6_now Mem s1 s1.now address = ok s1
          unfold discovery.Link.resolve6_now
          rw [hmcast, Std.bind_ok]; simp only [serialRead1, Bool.false_or, hcond_f, Bool.false_eq_true, ↓reduceIte,
            hpl, cache_len_eq, ite_eq_right hpl8, hasrc, ite_eq_right has0, credit, hlisted, hac, hac1, Std.bind_ok]
          rw [ite_eq_left_of_eq_true _ _ (eq_true hguard)]
        · obtain ⟨s', es_ins, q', hins_exec, hruns_ins, hsil_ins, hs'_now, hs'_own, hs'_own_len, _, hs'_ow, hs'_ost, hs'_olen, hcache_other, hcache_a, _, ⟨insAddresses, insNeighbours, insKeep, insArpDue, insDueLe, insDueLt, insRs, insShape, insEvents⟩, hinv'⟩ :=
            resolve6_insert_helper hinv1 address haddr_nz haddr_ne1 haddr_nm hno1 hcredit_lt32 exhausted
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
                                    fields_kept := ⟨insAddresses, insNeighbours, insKeep, insArpDue,
                                        hs'_own, hs'_own_len, insRs, insDueLe,
                                        fun hmax => by
                                          exfalso
                                          have hlt := insDueLt
                                          rw [hmax, u64_max_val] at hlt; exact Nat.lt_irrefl _ hlt,
                                        insShape, insEvents⟩,
                                    inv := hinv',
                                    fresh := ?_ }⟩
          · change discovery.Link.resolve6_now Mem s1 s1.now address = ok s'
            unfold discovery.Link.resolve6_now
            rw [hmcast, Std.bind_ok]; simp only [serialRead1, Bool.false_or, hcond_f, Bool.false_eq_true, ↓reduceIte,
              hpl, cache_len_eq, ite_eq_right hpl8, hasrc, ite_eq_right has0, credit, hlisted, hac, hac1, Std.bind_ok]
            rw [ite_eq_right_of_eq_false _ _ (eq_false hguard)]
            exact hins_exec
          · intro nb hnb hnbz
            by_cases hna : nb.address = address
            · exact Or.inr (hcache_a nb hnb hna).2.1
            · exact Or.inl (hcache_other nb hnb hnbz hna)

end LinkLayerNdCore
