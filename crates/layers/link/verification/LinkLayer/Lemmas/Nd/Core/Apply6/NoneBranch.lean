import LinkLayer.Effect.Discovery.Apply6
import LinkLayer.Effect.Discovery.GiveUpPlace
import FictionetLayerLink.Groups.Link_has_resolution_credit_loop0
import LinkLayer.Lemmas.U64
import LinkLayer.Lemmas.Nd.HostRfc
import LinkLayer.Effect.QueueUp
import LinkLayer.Effect.Discovery.ClaimOf
import LinkLayer.Lemmas.Nd.Core.DadTimer
import LinkLayer.Effect.Constants

/-! # Neighbor Discovery `apply6` base definitions and steps 1–2 -/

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

/-- The claim for a peer's message names the peer, as itself or as a router. -/
theorem claim_names (s : ArrayLink) (address : U128) {solicit : nd.Solicit} (asks : solicit = .Nothing) :
    readEvictClaim (ip6Of address) (apply6ClaimVal s address solicit) = .peer (ip6Of address) ∨
      readEvictClaim (ip6Of address) (apply6ClaimVal s address solicit) = .router (ip6Of address) := by
  subst asks
  unfold apply6ClaimVal
  split
  · exact .inr rfl
  · exact .inl rfl

/-- The step that takes the place of another neighbour for `address`: a
claim (`.evict`), which names `address` when nothing is to be sent, or, for a packet
of this host to send, the collection of a neighbour whose link address is known
(`.collect`). `address` has no row then. -/
def MakesRoom (s : ArrayLink) (address : U128) (solicit : nd.Solicit) (e : _root_.Link.Calls.Ev) : Prop :=
  (∀ nb ∈ s.nd.cache.val, nb.address ≠ address) ∧ ∃ a, a ≠ ip6Of address ∧
    ((∃ cl, (solicit = .Nothing → cl = .peer (ip6Of address) ∨ cl = .router (ip6Of address)) ∧
      e = .evict s.now.val cl a) ∨
      (solicit ≠ .Nothing ∧ e = .collect s.now.val a))

/-- A peer's message takes a place only by a claim. -/
theorem MakesRoom.evicts {s : ArrayLink} {address : U128} {solicit : nd.Solicit}
    {e : _root_.Link.Calls.Ev} (room : MakesRoom s address solicit e) (asks : solicit = .Nothing) :
    ∃ cl a, a ≠ ip6Of address ∧ (cl = .peer (ip6Of address) ∨ cl = .router (ip6Of address)) ∧
      e = .evict s.now.val cl a := by
  obtain ⟨_, a, other, ⟨cl, named, rfl⟩ | ⟨solicits, _⟩⟩ := room
  · exact ⟨cl, a, other, named asks, rfl⟩
  · exact absurd asks solicits

theorem MakesRoom.silentAt {c : _root_.Link.Calls.Config} {s : ArrayLink} {address : U128}
    {solicit : nd.Solicit} {e : _root_.Link.Calls.Ev} (room : MakesRoom s address solicit e) :
    SilentAt c s.now.val e := by
  obtain ⟨_, _, _, ⟨_, _, rfl⟩ | ⟨_, rfl⟩⟩ := room <;> exact ⟨rfl, rfl, rfl, rfl, Or.inr rfl⟩

theorem evict_failures4 {c : _root_.Link.Calls.Config} {q q' : _root_.Link.Calls.State} {t : Nat}
    {claim : _root_.Link.Calls.EvictClaim} {a : _root_.Link.Nd.Ip6} {m : Bool} (removes : claim.Removes c q t a m q') :
    failures4 q'.nd.owedUp = failures4 q.nd.owedUp := by
  cases claim with
  | peer | send => rcases removes with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  | router =>
    rcases removes with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact (failures4_append ..).trans (by rw [failures4_unreachable6, List.append_nil]; rfl)
    all_goals rfl

/-- What a step that takes another neighbour's place leaves as it was. -/
structure RoomKeeps (q q' : _root_.Link.Calls.State) : Prop where
  failed4 : q'.failed4 = q.failed4
  dadNonce : q'.nd.dadNonce = q.nd.dadNonce
  deferrals : q'.nd.deferrals = q.nd.deferrals
  dadRefused : q'.nd.dadRefused = q.nd.dadRefused
  failures4 : failures4 q'.nd.owedUp = failures4 q.nd.owedUp

theorem MakesRoom.keeps {c : _root_.Link.Calls.Config} {s : ArrayLink} {address : U128}
    {solicit : nd.Solicit} {e : _root_.Link.Calls.Ev} {q q' : _root_.Link.Calls.State}
    (room : MakesRoom s address solicit e) (step : _root_.Link.Calls.Step c q e q') : RoomKeeps q q' := by
  obtain ⟨_, _, _, ⟨_, _, rfl⟩ | ⟨_, rfl⟩⟩ := room
  · have refused := step_evict_dadRefused step
    obtain ⟨_, read⟩ := LinkStep.evict_iff.mp step
    obtain ⟨_, failed4, nonce, deferrals⟩ := read.frame
    exact ⟨failed4, nonce, deferrals, refused, evict_failures4 read.body⟩
  · obtain ⟨_, _, read⟩ := LinkStep.collect_iff.mp step
    rw [read.next]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Silent events that `apply6` may emit after its base transition. -/
def Apply6SilentEvent (c : _root_.Link.Calls.Config) (s : ArrayLink)
    (address : U128) (solicit : nd.Solicit) (e : _root_.Link.Calls.Ev) : Prop :=
  SilentAt c s.now.val e ∧
  (MakesRoom s address solicit e ∨
   ∃ sol mac, e = .retargetNa sol mac)

/-- For an address that has a row no place is given up. -/
theorem Apply6SilentEvent.quiet {c : _root_.Link.Calls.Config} {s : ArrayLink} {address : U128}
    {solicit : nd.Solicit} {e : _root_.Link.Calls.Ev} (event : Apply6SilentEvent c s address solicit e)
    {row : nd.Neighbour6} (held : row ∈ s.nd.cache.val) (same : row.address = address) :
    QuietAt c s.now.val e := by
  refine ⟨event.1, ?_⟩
  rcases event.2 with room | ⟨_, _, rfl⟩
  · exact absurd same (room.1 row held)
  · trivial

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

theorem apply6QBase_failedUntil (s : ArrayLink) (q : _root_.Link.Calls.State)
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

structure Apply6Step12 (c : _root_.Link.Calls.Config) (s : ArrayLink)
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
    (∀ x ∈ dropped, (q.nd.assigned x.target = true ∧
      (q.nd.own.any fun o => o.address == x.target && o.anycast) = true) ∧
      m = true) ∧
    List.Forall₂ (NdNaRel c q s.address)
      (owedNds (ringElems s2.owed.val s2.owed_start.val s2.owed_len.val 8)) live
  hs2_dnf : DeferredNowFresh q.nd.deferrals s2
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

theorem apply6_step12 {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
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
        (∀ x ∈ dropped, (q.nd.assigned x.target = true ∧
      (q.nd.own.any fun o => o.address == x.target && o.anycast) = true) ∧
      m = true) ∧
        List.Forall₂ (NdNaRel c q s.address)
          (owedNds (ringElems s2.owed.val s2.owed_start.val s2.owed_len.val 8)) live) ∧
      ((actions.queued ≠ .Unreachable →
        s2.owed = s.owed ∧ s2.owed_start = s.owed_start ∧ s2.owed_len = s.owed_len) ∧
       (actions.routers = .Keep → actions.queued ≠ .Unreachable → s1 = s ∧ s2 = s)) := by
    have hs1_owed : s1.owed = s.owed ∧ s1.owed_start = s.owed_start ∧ s1.owed_len = s.owed_len ∧
        s1.owed_up = s.owed_up ∧ s1.owed_up_start = s.owed_up_start ∧ s1.owed_up_len = s.owed_up_len := by
      rw [hs1_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨dropped0, live0, hperm0, hdrop0, hlive0⟩ := inv.owed_nd_rel
    have hdrop0_m : ∀ x ∈ dropped0, (q.nd.assigned x.target = true ∧
        (q.nd.own.any fun o => o.address == x.target && o.anycast) = true) ∧ m = true :=
      fun x hx => ⟨(hdrop0 x hx).1, missedAt_of_dropped_mem inv hm hperm0 hdrop0 hx⟩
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
  have hs2_dnf : DeferredNowFresh q.nd.deferrals s2 := by
    rw [hs2_exec, hs1_eq]; exact deferredNowFresh_of_sublist inv.deferred_now_fresh rfl rfl rfl fun _ h => h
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



theorem apply6_none_branch {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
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
      let s3 : ArrayLink := { s2 with nd := { s2.nd with ns_unheld := noted s2.nd.ns_unheld evic } }
      have hnote : discovery.Link.note_ns_evicted Mem s2 evic = ok s3 := note_ns_evicted_spec s2 evic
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
          generation := s2.nd.generation, ns_unheld := noted s.nd.ns_unheld evic } := by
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
              let self3 ← discovery.Link.note_ns_evicted Mem self1 evicted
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
        · subst hi0; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hat0_8)] at hn1; cases hn1; simp [LinkEffect.no_neighbour6_eq] at h1nz
        · rw [List.getElem?_set_ne (Ne.symm hi0)] at hn1
          by_cases hj0 : j = at0.val
          · subst hj0; rw [List.getElem?_set_self (by rw [cache_len_8]; exact hat0_8)] at hn2; cases hn2; simp [LinkEffect.no_neighbour6_eq] at h2nz
          · rw [List.getElem?_set_ne (Ne.symm hj0)] at hn2
            exact inv.cache_nodup i j hi hj hij n1 n2 hn1 hn2 h1nz h2nz
      have hcache_eq' : ∀ a, q_base.nd.cache a =
          (s'.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = a))).bind (fun n => if n.failed then none else some (readEntry n.entry)) := by
        intro a
        have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
        rw [hcs, hc_val, cache_find?_set_other s.nd.cache.val at0.val nd.NO_NEIGHBOUR6 (by rw [cache_len_8]; exact hat0_8)
          (fun i j hi hj hij x y hx hy h1 h2 => inv.cache_nodup i j (by rw [cache_len_8] at hi; exact hi) (by rw [cache_len_8] at hj; exact hj) hij x y hx hy h1 h2)
          (fun h => by simp [LinkEffect.no_neighbour6_eq] at h) a, hevic_el, hevic_addr]
        have hno0 : nd.NO_NEIGHBOUR6.address = 0#u128 := by simp [LinkEffect.no_neighbour6_eq]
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
          (∀ x ∈ dropped, (q_base.nd.assigned x.target = true ∧
              (q_base.nd.own.any fun o => o.address == x.target && o.anycast) = true) ∧
            (q_base.nd.missedDeadline = true ∨
              (_root_.Link.Nd.isUnspecified x.ip.src = true ∨
                (q_base.nd.cache x.ip.src).any (·.reach != .incomplete) = true) ∧
              x.received + 1000 < s'.now.val ∧
          ∀ t, s'.now.val ≤ t + 1 → q_base.nd.deferrals t = none)) ∧
          List.Forall₂ (NdNaRel c q_base s'.address) (owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8)) live := by
        obtain ⟨dr, lv, hp, hd, hl⟩ := hs2_nd
        refine ⟨dr, lv, hp, fun x hx => ⟨by unfold _root_.Link.Calls.NdState.assigned; rw [hqb_keep.own]; exact (hd x hx).1,
              Or.inl (by rw [hqb_keep.missed_deadline]; exact (hd x hx).2)⟩, ?_⟩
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
      have hns_perm' : q_base.nd.owedNs.Perm (s'.nd.cache.val.filterMap fun n =>
          if n.address == 0#u128 then none else (readSolicit n.want_ns).map (ip6Of n.address, ·)) := by
        have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
        rw [hcs, hc_val]
        let f : nd.Neighbour6 → Option (_root_.Link.Nd.Ip6 × _root_.Link.Nd.Host.Action) :=
          fun n => if n.address == 0#u128 then none else (readSolicit n.want_ns).map (ip6Of n.address, ·)
        have hfm := filterMap_set_perm f s.nd.cache.val at0.val nd.NO_NEIGHBOUR6 (by rw [cache_len_8]; exact hat0_8)
        have hfno : f nd.NO_NEIGHBOUR6 = none := by simp [f, LinkEffect.no_neighbour6_eq]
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
            · subst hja; rw [List.getElem_set_self] at hna; exact absurd (by simpa [LinkEffect.no_neighbour6_eq] using hna) haddr_nz.symm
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
          · subst hja; rw [List.getElem_set_self] at hnz; simp [LinkEffect.no_neighbour6_eq] at hnz
          · rw [List.getElem_set_ne (Ne.symm hja)]; exact List.getElem_mem (by simpa using hj)
        · intro nb' hnb' hna
          have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
          rw [hcs, hc_val] at hnb'
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb'
          have hj8 : j < 8 := by rw [List.length_set, cache_len_8] at hj; exact hj
          by_cases hja : j = at0.val
          · subst hja; rw [List.getElem_set_self] at hna; exact absurd (by simpa [LinkEffect.no_neighbour6_eq] using hna) haddr_nz.symm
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
          (LinkStateFrame.inv_frame hinv_m [.medium, .ipv4Broadcasts, .owed, .owedStart, .owedLen, .owedUp, .owedUpStart, .owedUpLen, .ndCache, .ndRouters, .ndGeneration, .ndDests, .ndNsUnheld] [.ndCache, .ndLost, .ndFailedUntil, .ndSince, .ndSent, .ndRouters, .ndRouterPlaces, .ndDest, .ndOwedNa, .ndOwedNs, .ndOwedUp]
            (by frame_same using hs2_keep)
            (by
              frame_same [hqb_keep.arp, hqb_keep.addrs4, hqb_keep.own, hqb_keep.dups, hqb_keep.started, hqb_keep.dad_times, hqb_keep.ns_times, hqb_keep.retrans_changed_at, hqb_keep.vars, hqb_keep.enabled, hqb_keep.rs, hqb_keep.ras])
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
              case nbTold =>
                rw [hs2_keep.neighbours]
                exact inv.nb_told.of_failures4 (failures4_act ..)
              case owedUpLenLe =>
                exact hs2_ulen
              case owedUpEq =>
                exact hs2_upeq
              case cacheNodup =>
                exact hcache_nodup'
              case cacheNonmcast =>
                intro n hn hnz
                have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
                rw [hcs, hc_val] at hn
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
                by_cases hja : j = at0.val
                · subst hja; rw [List.getElem_set_self] at hnz; simp [LinkEffect.no_neighbour6_eq] at hnz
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
                · subst hja; rw [List.getElem_set_self] at hnz; simp [LinkEffect.no_neighbour6_eq] at hnz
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
              case cacheFailed =>
                have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
                rw [hcs, hc_val]
                exact cacheFailed_set _ _ _ inv.cache_failed (fun h => (h (by simp [LinkEffect.no_neighbour6_eq])).elim)
              case ndCooldown =>
                have cache : s'.nd.cache = c_arr := by rw [hs'_nd]
                have clock : s'.now = s.now := by dsimp only [s', s3]; rw [hs2_eq, hs1_eq]
                rw [cache, hc_val, clock]
                have empty : nd.NO_NEIGHBOUR6.failed = false := by simp [LinkEffect.no_neighbour6_eq]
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
                have hnu : s'.nd.ns_unheld = noted s.nd.ns_unheld evic := by rw [hs'_nd]
                rcases inv.nsTimes_bound a t ht with ⟨nb, hnb, hnbz, hnba, l, hnl, htl⟩ | ⟨hnc, u, hu, htu⟩
                · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
                  have hj8 : j < 8 := by rw [cache_len_8] at hj; exact hj
                  by_cases hja : j = at0.val
                  · subst hja; rw [hevic_el] at hnl hnba
                    subst hnba
                    obtain ⟨u', hu', hle'⟩ := lastAsked_noted_own s.nd.ns_unheld hnl
                    refine Or.inr ⟨fun nb' hnb' => ?_, u', hnu ▸ hu', by omega⟩
                    rw [hcs, hc_val] at hnb'
                    exact uncached_of_replaced (cache_len_8 _) hevic_get (hevic_addr ▸ haddr_nz) inv.cache_nodup
                      (fun h => by simp [LinkEffect.no_neighbour6_eq] at h) nb' hnb'
                  · left
                    refine ⟨s.nd.cache.val[j]'hj, ?_, hnbz, hnba, l, hnl, htl⟩
                    rw [hcs, hc_val]
                    have hmem_s : (s.nd.cache.val.set at0.val nd.NO_NEIGHBOUR6)[j]'(by rw [List.length_set]; exact hj) = s.nd.cache.val[j]'hj :=
                      List.getElem_set_ne (Ne.symm hja) _
                    rw [← hmem_s]; exact List.getElem_mem _
                · obtain ⟨u', hu', hle'⟩ := lastAsked_noted_other (hnc evic hevic_mem (hevic_addr ▸ haddr_nz)).symm hu
                  refine Or.inr ⟨fun nb' hnb' => ?_, u', hnu ▸ hu', by omega⟩
                  rw [hcs, hc_val] at hnb'
                  exact uncached_set hnc (fun h => by simp [LinkEffect.no_neighbour6_eq] at h) nb' hnb'
              case nsSourced =>
                rw [hs'_nd]
                dsimp only
                rw [hc_val]
                exact (inv.ns_sourced.entry s.now.val _ _ false).lose _ hevic_mem (hevic_addr ▸ haddr_nz)
                  (by simp [_root_.Link.Calls.NdState.setEntry, hevic_addr])
              case nsUnheldLe =>
                rw [hs'_nd, hs2_keep.now]
                exact inv.ns_unheld_le.noted (inv.cache_fields evic hevic_mem (hevic_addr ▸ haddr_nz)).spaced_le
              case cacheSpacedLeSince =>
                intro n hn hnz l hl
                have hcs : s'.nd.cache = c_arr := by rw [hs'_nd]
                rw [hcs, hc_val] at hn
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
                by_cases hja : j = at0.val
                · subst hja; rw [List.getElem_set_self] at hnz; simp [LinkEffect.no_neighbour6_eq] at hnz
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
                · subst hja; rw [List.getElem_set_self] at hnz; simp [LinkEffect.no_neighbour6_eq] at hnz
                · rw [List.getElem_set_ne (Ne.symm hja)] at hnz ⊢
                  obtain ⟨ha, hb⟩ := d3 _ (List.getElem_mem (by simpa using hj)) hnz
                  refine ⟨by rw [hs2_keep.due]; exact ha, fun hwn => ?_⟩
                  rw [hs2_keep.due, nsDueAt_congr (by rw [hs'_nd]) (by rw [hs'_nd]) hrt]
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
      have hqb_lost : q_base.nd.lost = q.nd.lost := by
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
            frame_same [hqb_keep.arp, hqb_keep.addrs4, hqb_keep.missed_deadline, hqb_arp, hqb_own, hqb_cache, hqb_keep.own, hqb_keep.dups, hqb_keep.started, hqb_keep.dad_times, hqb_since, hqb_sent, hqb_lost, hqb_ns, hqb_keep.ns_times, hqb_keep.retrans_changed_at, hqb_keep.vars, hqb_keep.enabled, hqb_keep.rs, hqb_keep.ras])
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
              exact ⟨dr, lv, hp, fun x hx => ⟨by unfold _root_.Link.Calls.NdState.assigned; rw [hqb_keep.own]; exact (hd x hx).1,
              Or.inl (by rw [hqb_keep.missed_deadline]; exact (hd x hx).2)⟩, by
                  rw [hs2_keep.address]
                  have hqb_arp : q_base.arp = q.arp := hqb_keep.arp
                  have hqb_own : q_base.nd.own = q.nd.own := hqb_keep.own
                  exact hl.imp fun _ _ h => by simpa [NdNaRel, _root_.Link.Calls.NdState.assigned, hqb_arp, hqb_own, hqb_cache] using h⟩
            case nbTold =>
              rw [hs2_keep.neighbours]
              exact inv.nb_told.of_failures4 (failures4_act ..)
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

end LinkLayerNdCore
