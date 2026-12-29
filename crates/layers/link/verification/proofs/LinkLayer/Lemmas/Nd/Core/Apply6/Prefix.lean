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

variable {lm : _root_.Link.Calls.LinkMemory}

attribute [local instance] LinkLayerNdCore.instDecidableEqOwnState_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqReach_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqSolicit_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqIsRouter_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqRouters_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqQueued_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqEnabled_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqConfirmed_linkLayer

/-- The claim for a peer's message names the peer, as itself or as a router. -/
theorem claim_names (s : lm.State) (address : U128) {solicit : nd.Solicit} (asks : solicit = .Nothing) :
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
def MakesRoom (s : lm.State) (address : U128) (solicit : nd.Solicit) (e : _root_.Link.Calls.Ev) : Prop :=
  (∀ nb ∈ s.nd.cache.val, nb.address ≠ address) ∧ ∃ a, a ≠ ip6Of address ∧
    ((∃ cl, (solicit = .Nothing → cl = .peer (ip6Of address) ∨ cl = .router (ip6Of address)) ∧
      e = .evict s.now.val cl a) ∨
      (solicit ≠ .Nothing ∧ e = .collect s.now.val a))

/-- A peer's message takes a place only by a claim. -/
theorem MakesRoom.evicts {s : lm.State} {address : U128} {solicit : nd.Solicit}
    {e : _root_.Link.Calls.Ev} (room : MakesRoom s address solicit e) (asks : solicit = .Nothing) :
    ∃ cl a, a ≠ ip6Of address ∧ (cl = .peer (ip6Of address) ∨ cl = .router (ip6Of address)) ∧
      e = .evict s.now.val cl a := by
  obtain ⟨_, a, other, ⟨cl, named, rfl⟩ | ⟨solicits, _⟩⟩ := room
  · exact ⟨cl, a, other, named asks, rfl⟩
  · exact absurd asks solicits

theorem MakesRoom.silentAt {c : _root_.Link.Calls.Config} {s : lm.State} {address : U128}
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

theorem MakesRoom.keeps {c : _root_.Link.Calls.Config} {s : lm.State} {address : U128}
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
def Apply6SilentEvent (c : _root_.Link.Calls.Config) (s : lm.State)
    (address : U128) (solicit : nd.Solicit) (e : _root_.Link.Calls.Ev) : Prop :=
  SilentAt c s.now.val e ∧
  (MakesRoom s address solicit e ∨
   ∃ sol mac, e = .retargetNa sol mac)

/-- For an address that has a row no place is given up. -/
theorem Apply6SilentEvent.quiet {c : _root_.Link.Calls.Config} {s : lm.State} {address : U128}
    {solicit : nd.Solicit} {e : _root_.Link.Calls.Ev} (event : Apply6SilentEvent c s address solicit e)
    {row : nd.Neighbour6} (held : row ∈ s.nd.cache.val) (same : row.address = address) :
    QuietAt c s.now.val e := by
  refine ⟨event.1, ?_⟩
  rcases event.2 with room | ⟨_, _, rfl⟩
  · exact absurd same (room.1 row held)
  · trivial

theorem claim_of_spec (s : lm.State) (address : U128) (solicit : nd.Solicit) :
    discovery.Link.claim_of lm.mem s address solicit = ok (apply6ClaimVal s address solicit) := by
  rw [LinkEffect.claim_of_effect]
  have hr := is_router_spec s.nd address
  unfold apply6ClaimVal
  by_cases h : decide (address ≠ 0#u128 ∧ ∃ r ∈ s.nd.routers.val, r.address = address) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
    exact .router (by rwa [h] at hr)
  · have hf : decide (address ≠ 0#u128 ∧ ∃ r ∈ s.nd.routers.val, r.address = address) = false :=
      Bool.eq_false_iff.mpr h
    rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    have hrf : nd.Nd.is_router lm.mem s.nd address = ok false := by rwa [hf] at hr
    cases solicit with
    | Nothing => exact .peer hrf rfl
    | Multicast => exact .send hrf (by intro hc; cases hc)
    | Unicast => exact .send hrf (by intro hc; cases hc)

abbrev apply6QBase (s : lm.State) (q : _root_.Link.Calls.State) (address : U128)
    (after1 : Option nd.Entry) (actions : nd.Actions) (confirmed : discovery.Confirmed)
    (m : Bool) (observed : Bool := false) : _root_.Link.Calls.State :=
  let n1 := (q.nd.setEntry s.now.val (ip6Of address) (after1.map readEntry)
      (readConfirmed confirmed && (after1.map readEntry).any (·.reach == .reachable))).act
      (ip6Of address) (readActions actions) (if actions.queued = .Unreachable then some s.owed_up.val.length else none)
  let hop := ip6Of address
  { q with nd := { n1 with
      since := fun x => if x = ip6Of address ∧ actions.solicit ≠ .Nothing then s.now.val else n1.since x
      missedDeadline := m
      failedUntil := if observed then
          (fun a => if a = hop ∧ (after1.map readEntry).isSome = true then none else n1.failedUntil a)
        else n1.failedUntil } }

theorem apply6QBase_failedUntil (s : lm.State) (q : _root_.Link.Calls.State)
    (address : U128) (after : Option nd.Entry) (actions : nd.Actions) (confirmed : discovery.Confirmed)
    (m observed : Bool) (a : U128) :
    (apply6QBase s q address after actions confirmed m observed).nd.failedUntil (ip6Of a) =
      if (observed && after.isSome) = true ∧ a = address then none else q.nd.failedUntil (ip6Of a) := by
  change (if observed = true then
      (fun hop => if hop = ip6Of address ∧ (after.map readEntry).isSome = true then none else q.nd.failedUntil hop)
    else q.nd.failedUntil) (ip6Of a) = _
  have same : ip6Of a = ip6Of address ↔ a = address := ⟨ip6Of_inj, congrArg _⟩
  cases observed
  · simp only [Bool.false_eq_true, Bool.false_and, false_and, ↓reduceIte]
  · simp only [Bool.true_and, Option.isSome_map, same, and_comm, ↓reduceIte]

structure Apply6Step12 (c : _root_.Link.Calls.Config) (s : lm.State)
    (q : _root_.Link.Calls.State) (address : U128) (after1 : Option nd.Entry)
    (actions : nd.Actions) (confirmed : discovery.Confirmed) (m : Bool) where
  s1 : lm.State
  s2 : lm.State
  hs1_eq : s1 = { s with nd := { s.nd with routers := s1.nd.routers, dests := s1.nd.dests, generation := s1.nd.generation } }
  hs2_eq : s2 = { s1 with
    owed := s2.owed, owed_start := s2.owed_start, owed_len := s2.owed_len,
    owed_up := s2.owed_up, owed_up_len := s2.owed_up_len }
  hs12_step : ∀ (K : lm.State → Result lm.State),
      (do
        let b ← match actions.routers with | .Keep => ok false | .Remove => ok true
        let self1 ← if b then discovery.Link.remove_router lm.mem s address else ok s
        let b1 ← match actions.queued with | .Keep => ok false | .Send => ok false | .Unreachable => ok true
        if b1 then discovery.Link.fail_resolution6 lm.mem self1 s.now address else K self1) = K s2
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
  hs2_ust : s2.owed_up_start.val < s2.owed_up.val.length
  hs2_ulen : s2.owed_up_len.val ≤ s2.owed_up.val.length
  hs2_upeq : (apply6QBase s q address after1 actions confirmed m).nd.owedUp =
    (ringElems s2.owed_up.val s2.owed_up_start.val s2.owed_up_len.val s2.owed_up.val.length).map readOwedUp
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
  hat0 : nd.Nd.place lm.mem s2.nd address = ok at0
  hat0_le : at0.val ≤ s.nd.cache.val.length
  hat0_lt : at0.val < s.nd.cache.val.length → ∃ nb, s.nd.cache.val[at0.val]? = some nb ∧ nb.address = address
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
  hsettle : LinkEffect.Apply6Settle lm.mem s address actions s2 at0 s.nd.cache.to_slice.len
  hqb_places : (apply6QBase s q address after1 actions confirmed m).nd.routerPlaces =
    s2.nd.routers.val.map (fun r => routerOf r.address)
  hs2_places : tablePlaces s2 = tablePlaces s

theorem apply6_step12 {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (address : U128) (after1 : Option nd.Entry)
    (actions : nd.Actions) (confirmed : discovery.Confirmed)
    (m : Bool) (hm : _root_.Link.Calls.missedAt c q.nd s.now.val m)
    (haddr_nz : address ≠ 0#u128)
    (hnu : actions.queued ≠ .Unreachable) (hkeep : actions.routers = .Keep) :
    Nonempty (Apply6Step12 c s q address after1 actions confirmed m) := by
  let q_base := apply6QBase s q address after1 actions confirmed m
  -- Step 1: `actions.routers`
  have hstep1 : ∃ s1 : lm.State,
      (do let b ← match actions.routers with | .Keep => ok false | .Remove => ok true
          if b then discovery.Link.remove_router lm.mem s address else ok s) = ok s1 ∧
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
  have hstep2 : ∃ s2 : lm.State, s2 = s1 ∧
      s2 = { s1 with
        owed := s2.owed, owed_start := s2.owed_start, owed_len := s2.owed_len,
        owed_up := s2.owed_up, owed_up_len := s2.owed_up_len } ∧
      s2.owed_start.val < 8 ∧ (s2.owed_len.val ≤ 8 ∧ s2.owed_len.val ≤ s.owed_len.val) ∧
      List.Forall₂ (ArpOwedRel (s.address.val.map _root_.Link.ofWire))
        (owedArps (ringElems s2.owed.val s2.owed_start.val s2.owed_len.val 8)) q.arp.owed ∧
      s2.owed_up_start.val < s2.owed_up.val.length ∧ s2.owed_up_len.val ≤ s2.owed_up.val.length ∧
      q_base.nd.owedUp = (ringElems s2.owed_up.val s2.owed_up_start.val s2.owed_up_len.val s2.owed_up.val.length).map readOwedUp ∧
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
        by rw [hs1_owed.2.2.2.2.1, hs1_owed.2.2.2.1]; exact inv.owed_up_start_lt,
        by rw [hs1_owed.2.2.2.2.2, hs1_owed.2.2.2.1]; exact inv.owed_up_len_le,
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
  have hs12_step : ∀ (K : lm.State → Result lm.State),
      (do
        let b ← match actions.routers with | .Keep => ok false | .Remove => ok true
        let self1 ← if b then discovery.Link.remove_router lm.mem s address else ok s
        let b1 ← match actions.queued with | .Keep => ok false | .Send => ok false | .Unreachable => ok true
        if b1 then discovery.Link.fail_resolution6 lm.mem self1 s.now address else K self1) = K s2 := by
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
  have hat0_lt : at0.val < s.nd.cache.val.length → ∃ nb, s.nd.cache.val[at0.val]? = some nb ∧ nb.address = address := fun h => by
    rw [← hs2_keep.nd_cache]; exact (hat0_lt_raw (hs2_keep.nd_cache ▸ h)).2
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
  have hrouters_eff : LinkEffect.Apply6Routers lm.mem s address actions.routers s2 := by
    rw [hs2_exec]
    have h1 := hs1_exec
    cases hr : actions.routers with
    | Keep =>
      simp only [hr, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, ok.injEq] at h1
      subst h1; exact .keep rfl
    | Remove =>
      simp only [hr, Std.bind_ok, ↓reduceIte] at h1
      exact .remove rfl h1
  have hsettle : LinkEffect.Apply6Settle lm.mem s address actions s2 at0 s.nd.cache.to_slice.len :=
    ⟨hrouters_eff, hnu, hat0, by rw [← hs2_keep.nd_cache]; exact cache_len_eq s2.nd⟩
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
    at0, hat0, by rw [← hs2_keep.nd_cache]; exact hat0_le, hat0_lt, hat0_ne, hqb_keep, hqb_routers, hqb_dests, hsettle, hqb_places,
    by rw [hs2_exec, hs1_keep_r hkeep]⟩⟩

end LinkLayerNdCore
