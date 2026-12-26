import RfcFormLinkCalls.Routers
import RfcTags

/-! # Bounded Default Router List, known-only NS, eviction, and Enhanced DAD witnesses -/

open Machines Aeneas.Std

namespace Link
namespace Calls
namespace ClassWitnesses

open Link.Eth Link.Nd Link.Nd.Host Link.HostModel

/-! ## Bounded Default Router List (RFC 4861 section 6.3.4) -/

private def r3Mac : Mac := #v[0x02, 0, 0, 0, 0, 3]
private def r3Ll : Ip6 := linkLocalOf (interfaceIdentifier r3Mac)
private def destD : Ip6 := #v[0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private def raIp (src : Ip6) : IpFields := { src := src, dst := allNodes, hopLimit := 255 }
private def xRouters2 : Config := { Checks.x with maxRouters := some 2 }
private def xRouters3 : Config := { Checks.x with maxRouters := some 3 }

private def twoLiveRouters : NdState :=
  { (State.initial xRouters2).nd with
    routers := fun a => if a = xLl then some 5000 else if a = yLl then some 6000 else none
    routerPlaces := [some xLl, some yLl]
    dest := fun d => if d = destD then some r3Ll else none }

private def oneExpiredRouter : NdState :=
  { (State.initial xRouters2).nd with
    cache := fun a => if a = yLl then some ⟨.reachable, some yMac, true⟩ else none
    routers := fun a => if a = xLl then some 5000 else if a = yLl then some 1000 else none
    routerPlaces := [some xLl, some yLl]
    dest := fun d => if d = destD then some yLl else none }

private theorem rok30000 : ReachableTimeOk (raBaseReachableTime (State.initial xRouters2).nd.vars 0) 30000 := by
  simp [State.initial, xRouters2, Checks.x, ReachableTimeOk, raBaseReachableTime, advertisedTime]

private theorem twoLiveRouters_agree : twoLiveRouters.PlacesAgree := by
  intro x
  by_cases hx : x = xLl
  · subst hx
    simp [twoLiveRouters]
  · by_cases hy : x = yLl
    · subst hy
      simp [twoLiveRouters, show yLl ≠ xLl by decide]
    · simp [twoLiveRouters, hx, hy]

private theorem oneExpiredRouter_agree : oneExpiredRouter.PlacesAgree := by
  intro x
  by_cases hx : x = xLl
  · subst hx
    simp [oneExpiredRouter]
  · by_cases hy : x = yLl
    · subst hy
      simp [oneExpiredRouter, show yLl ≠ xLl by decide]
    · simp [oneExpiredRouter, hx, hy]

private theorem twoLiveRouters_full2 : routersFull xRouters2 twoLiveRouters 1000 :=
  ⟨2, rfl, Nat.le_refl _, [xLl, yLl], by decide, rfl, fun r hr => by
    rcases List.mem_cons.mp hr with rfl | hr
    · simp [twoLiveRouters]
    · rcases List.mem_singleton.mp hr with rfl; simp [twoLiveRouters, show yLl ≠ xLl by decide]⟩

private theorem twoLiveRouters_not_full3 : ¬ routersFull xRouters3 twoLiveRouters 1000 := by
  rintro ⟨_, hlim, -, rs, hnd, hlen, hlive⟩; cases hlim
  match rs, hnd, hlen with
  | [a, b, c], hnd, _ =>
    have hmem : ∀ r ∈ [a, b, c], r = xLl ∨ r = yLl := fun r hr => by
      have h := hlive r hr; simp only [twoLiveRouters] at h
      by_cases h1 : r = xLl
      · exact Or.inl h1
      · by_cases h2 : r = yLl
        · exact Or.inr h2
        · simp [h1, h2] at h
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    rcases hmem a (by simp) with rfl | rfl <;> rcases hmem b (by simp) with rfl | rfl <;>
      rcases hmem c (by simp) with rfl | rfl <;>
      first | exact hnd.1.1 rfl | exact hnd.1.2 rfl | exact hnd.2.1 rfl

private theorem oneExpiredRouter_not_full2 : ¬ routersFull xRouters2 oneExpiredRouter 1000 := by
  rintro ⟨_, hlim, -, rs, hnd, hlen, hlive⟩; cases hlim
  match rs, hnd, hlen with
  | [a, b], hnd, _ =>
    have hmem : ∀ r ∈ [a, b], r = xLl := fun r hr => by
      have h := hlive r hr; simp only [oneExpiredRouter] at h
      by_cases h1 : r = xLl
      · exact h1
      · by_cases h2 : r = yLl
        · simp [h2, show yLl ≠ xLl by decide] at h
        · simp [h1, h2] at h
    have ha := hmem a (by simp); have hb := hmem b (by simp); subst ha; subst hb; simp at hnd

/-- Full two-place list: a positive RA from an unlisted third router omits it,
keeps cache and parameter updates, and retains its Redirect next hop. -/
theorem ra_full_two_omits_and_keeps_redirect :
    ∃ d n', Accepts xRouters2 twoLiveRouters 1000 (raIp r3Ll) []
      (.ra (some 64) false false 1800 none none) [.sourceLinkAddr r3Mac.toList] n' false d ∧
      n'.routers r3Ll = none ∧ n'.routers xLl = some 5000 ∧ n'.routers yLl = some 6000 ∧
      n'.dest destD = some r3Ll ∧ n'.cache r3Ll = some ⟨.stale, some r3Mac, true⟩ ∧
      n'.vars.curHopLimit = 64 ∧ n'.ras = [1000] := by
  refine ⟨_, _, ⟨30000, _, rok30000, rfl, ⟨by simp, Or.inl ⟨by simp [twoLiveRouters, raIp, show r3Ll ≠ xLl by decide,
    show r3Ll ≠ yLl by decide], by decide, twoLiveRouters_full2, (NdState.exists_defaultRouter _ (by exact NdState.placesAgree_of_eq twoLiveRouters_agree rfl rfl)).choose_spec, rfl⟩⟩⟩, ?_⟩
  simp [NdState.observe, twoLiveRouters, raIp, State.initial, NdState.setObservedEntry, NdState.setEntry,
    raLearn, slla, ethLinkAddr, raVariables, r3Mac, show r3Ll ≠ xLl by decide,
    show r3Ll ≠ yLl by decide, show yLl ≠ xLl by decide]
  decide

/-- Larger three-place arena with two live routers: adds a third and cannot omit it. -/
theorem ra_three_places_adds_and_cannot_omit :
    (∃ d n', Accepts xRouters3 twoLiveRouters 1000 (raIp r3Ll) []
      (.ra none false false 1800 none none) [] n' false d ∧ n'.routers r3Ll = some (1000 + 1000 * 1800)) ∧
    (∀ d n', Accepts xRouters3 twoLiveRouters 1000 (raIp r3Ll) []
      (.ra none false false 1800 none none) [] n' false d → n'.routers r3Ll ≠ none) := by
  refine ⟨⟨_, _, ⟨30000, _, rok30000, rfl, ⟨by simp, Or.inr ⟨fun ⟨_, _, hf⟩ => twoLiveRouters_not_full3 hf,
      (NdState.exists_defaultRouter _ (by
        exact (NdState.placesAgree_list twoLiveRouters_agree r3Ll (1000 + 1000 * 1800)
          (by funext x; simp [twoLiveRouters, raIp, routerUpdate, show r3Ll ≠ xLl by decide,
            show r3Ll ≠ yLl by decide])
          (by simp [twoLiveRouters, raIp, routerUpdate, show r3Ll ≠ xLl by decide,
            show r3Ll ≠ yLl by decide])))).choose_spec, rfl⟩⟩⟩,
    by simp [twoLiveRouters, raIp, routerUpdate, show r3Ll ≠ xLl by decide, show r3Ll ≠ yLl by decide]⟩, ?_⟩
  rintro d n' ⟨_, _, -, rfl, -, ⟨-, -, hf, -⟩ | ⟨-, -, rfl⟩⟩
  · exact (twoLiveRouters_not_full3 hf).elim
  · simp [twoLiveRouters, raIp, routerUpdate, show r3Ll ≠ xLl by decide, show r3Ll ≠ yLl by decide]

/-- Full two-place list: refreshing a listed router still updates its deadline. -/
theorem ra_full_two_refreshes_listed :
    ∀ d n', Accepts xRouters2 twoLiveRouters 1000 (raIp xLl) []
      (.ra none false false 9 none none) [] n' false d → n'.routers xLl = some (1000 + 1000 * 9) := by
  rintro d n' ⟨_, _, -, rfl, -, ⟨hnone, -⟩ | ⟨-, -, rfl⟩⟩
  · simp [twoLiveRouters, raIp] at hnone
  · simp [twoLiveRouters, raIp, routerUpdate]

/-- An expired router leaves space in a two-place list; genuine expiry drops `dest`. -/
theorem ra_expired_slot_adds_and_expiry_drops_dest :
    (∀ d n', Accepts xRouters2 oneExpiredRouter 1000 (raIp r3Ll) []
      (.ra none false false 1800 none none) [] n' false d → n'.routers r3Ll = some (1000 + 1000 * 1800)) ∧
    (∃ d q', Step xRouters2 { State.initial xRouters2 with nd := oneExpiredRouter }
      (.routerExpires 1000 yLl d) q' ∧ q'.nd.routers yLl = none ∧ q'.nd.dest destD = none) := by
  refine ⟨?_, ?_⟩
  · rintro d n' ⟨_, _, -, rfl, -, ⟨-, -, hf, -⟩ | ⟨-, -, rfl⟩⟩
    · exact (oneExpiredRouter_not_full2 hf).elim
    · simp [oneExpiredRouter, raIp, routerUpdate, show r3Ll ≠ xLl by decide, show r3Ll ≠ yLl by decide]
  · obtain ⟨m, hm⟩ := exists_missedAt xRouters2 oneExpiredRouter 1000
    obtain ⟨d, n', hn'⟩ := NdState.exists_routersChanged
      { oneExpiredRouter with
        routers := fun x => if x = yLl then none else oneExpiredRouter.routers x
        routerPlaces := unlistRouter oneExpiredRouter.routerPlaces yLl
        dest := oneExpiredRouter.dest.dropRouter yLl
        missedDeadline := m } (NdState.placesAgree_unlist oneExpiredRouter_agree yLl rfl rfl) xRouters2.maxOwedUp
    obtain ⟨o, r, he⟩ := hn'.eq
    exact ⟨d, _, ⟨Nat.zero_le _, 1000, by simp [oneExpiredRouter, show yLl ≠ xLl by decide],
      Nat.le_refl _, m, hm, n', hn', rfl⟩, by simp [he], by simp [he, oneExpiredRouter, DestinationCache.dropRouter]⟩

/-- Zero-lifetime RA and NA router-flag withdrawal still remove the router and drop `dest`. -/
theorem genuine_router_removal_drops_dest :
    (∃ d n', Accepts xRouters2 oneExpiredRouter 1000 (raIp yLl) []
      (.ra none false false 0 none none) [] n' false d ∧ n'.routers yLl = none ∧ n'.dest destD = none) ∧
    (∃ d n', Accepts xRouters2 oneExpiredRouter 1000 (raIp yLl) []
      (.na false true true yLl) [] n' false d ∧ n'.routers yLl = none ∧ n'.dest destD = none) := by
  let r := naUpdate false true true (tlla []) (oneExpiredRouter.cache yLl)
  let nNa := (oneExpiredRouter.setObservedEntry 1000 yLl r.1 (r.1.any (·.reach == .reachable))).act yLl r.2
  obtain ⟨dC, nC, hC⟩ := nNa.exists_routersChanged (NdState.placesAgree_unlist oneExpiredRouter_agree yLl
    (by simp [nNa, r, NdState.act, NdState.setObservedEntry, NdState.setEntry, naUpdate, tlla, oneExpiredRouter])
    (by simp [nNa, r, NdState.act, NdState.setObservedEntry, NdState.setEntry, naUpdate, tlla, oneExpiredRouter])) xRouters2.maxOwedUp
  obtain ⟨o, rt, he⟩ := hC.eq
  refine ⟨⟨_, _, ⟨30000, _, rok30000, rfl, ⟨by simp, Or.inr ⟨fun ⟨_, hpos, _⟩ => Nat.lt_irrefl 0 hpos,
      (NdState.exists_defaultRouter _ (by
        exact (NdState.placesAgree_unlist oneExpiredRouter_agree yLl
          (by funext x; simp [raIp, routerUpdate, oneExpiredRouter, show yLl ≠ xLl by decide])
          (by simp [raIp, routerUpdate, oneExpiredRouter, show yLl ≠ xLl by decide])))).choose_spec, rfl⟩⟩⟩,
    by simp [oneExpiredRouter, raIp, routerUpdate, show yLl ≠ xLl by decide],
    by simp [oneExpiredRouter, raIp, routerUpdate, DestinationCache.dropRouter, show yLl ≠ xLl by decide]⟩,
    ⟨dC, nC, ?_, ?_, ?_⟩⟩
  · have ht : oneExpiredRouter.test yLl = none := by simp [oneExpiredRouter, State.initial, NdState.test]
    have ha : oneExpiredRouter.assigned yLl = false := by
      simp [oneExpiredRouter, State.initial, NdState.assigned]
    simp only [Accepts, ht, ha, Bool.false_eq_true, ↓reduceIte]
    exact hC
  · rw [he]
    simp [nNa, r, oneExpiredRouter, NdState.act, NdState.setObservedEntry, NdState.setEntry, naUpdate, tlla]
  · rw [he]
    simp [nNa, r, oneExpiredRouter, NdState.act, NdState.setObservedEntry, NdState.setEntry, naUpdate, tlla,
      DestinationCache.dropRouter]

/-! ## Known-only solicited replies and claim-governed cache eviction -/

private def knownOnlyConfig : Config :=
  { Checks.x with answerOnlyKnownNs := true, allowClaimEviction := true }

private def otherMac : Mac := #v[0x02, 0x00, 0x00, 0x00, 0x00, 0x09]

private def assignedWithCache (cache : Ip6 → Option Entry) : NdState :=
  { (State.initial knownOnlyConfig).nd with
    own := [⟨xLl, false, .assigned true, none, none⟩]
    cache := cache }

/-- Positive: under `answerOnlyKnownNs`, a unicast NS without SLLA from an
uncached source queues no Neighbor Advertisement. -/
theorem ns_unknown_without_slla_owes_nothing {n' : NdState} {icmp : Bytes}
    (h : Accepts knownOnlyConfig (assignedWithCache fun _ => none) 10
      ⟨yLl, xLl, 255, [], 0, none⟩ icmp (.ns xLl) [] n') :
    n'.owedNa = [] := by
  have hunspec : isUnspecified yLl = false := by decide
  simp [Accepts, NdState.WithObservation, NdState.observe, knownOnlyConfig, hunspec, nsReplyMac, slla, assignedWithCache, NdState.test,
    NdState.assigned] at h
  subst h
  rfl

/-- Positive: when the received SLLA differs from the cached MAC, the SLLA
takes precedence as the queued reply MAC. -/
theorem ns_known_slla_overrides_cached_mac {n' : NdState} {icmp : Bytes}
    (h : Accepts knownOnlyConfig
      (assignedWithCache fun a => if a = yLl then some ⟨.stale, some Link.HostModel.yMac, false⟩ else none)
      10 ⟨yLl, xLl, 255, [], 0, none⟩ icmp (.ns xLl) [.sourceLinkAddr otherMac.toList] n') :
    n'.owedNa = [⟨10, ⟨yLl, xLl, 255, [], 0, none⟩, icmp, xLl, some otherMac⟩] := by
  have hunspec : isUnspecified yLl = false := by decide
  have hslla : slla [.sourceLinkAddr otherMac.toList] = some otherMac := by decide
  simp [Accepts, NdState.WithObservation, NdState.observe, knownOnlyConfig, hunspec, nsReplyMac, hslla, assignedWithCache, NdState.test,
    NdState.assigned, State.initial] at h
  subst h
  rfl

/-- Positive & negative: a cache-only unicast solicitation retains its stored
reply MAC even after the peer's cache entry is evicted, accepting emission to
that MAC and refusing any other MAC. -/
theorem pending_reply_mac_survives_cache_eviction {n1 : NdState} {icmp : Bytes}
    (hacc : Accepts knownOnlyConfig
      (assignedWithCache fun a => if a = yLl then some ⟨.stale, some Link.HostModel.yMac, false⟩ else none)
      10 ⟨yLl, xLl, 255, [], 0, none⟩ icmp (.ns xLl) [] n1) :
    ∃ s ∈ n1.owedNa,
      let nEvicted := n1.setEntry 20 yLl none false
      nEvicted.cache yLl = none ∧
      NaUnicastDstOk knownOnlyConfig nEvicted s ⟨xLl, yLl, 255, [], 0, none⟩
        ⟨Link.HostModel.yMac, Link.HostModel.xMac, none, .typed etherTypeIPv6 []⟩ ∧
      ¬ NaUnicastDstOk knownOnlyConfig nEvicted s ⟨xLl, yLl, 255, [], 0, none⟩
        ⟨otherMac, Link.HostModel.xMac, none, .typed etherTypeIPv6 []⟩ := by
  have hunspec : isUnspecified yLl = false := by decide
  simp [Accepts, NdState.WithObservation, NdState.observe, knownOnlyConfig, hunspec, nsReplyMac, slla, assignedWithCache, NdState.test,
    NdState.assigned, State.initial] at hacc
  subst hacc
  refine ⟨⟨10, ⟨yLl, xLl, 255, [], 0, none⟩, icmp, xLl, some Link.HostModel.yMac⟩,
    by simp, by simp [NdState.setEntry], ?_, ?_⟩
  · intro _
    simp [knownOnlyConfig, NdState.setEntry]
  · intro hbad
    have hnmc : isMulticast yLl = false := by decide
    have h := hbad hnmc
    simp [knownOnlyConfig] at h
    exact (by decide : Link.HostModel.yMac ≠ otherMac) h.1

/-- Negative: no claim may evict the entry of an address on the Default Router List. -/
theorem evict_protects_listed_router (claim : EvictClaim) (q q' : State) (t : Nat) {en}
    (hlisted : (q.nd.routers yLl).isSome = true) (held : q.nd.cache yLl = some en) :
    ¬ Step knownOnlyConfig q (.evict t claim yLl) q' := by
  rintro ⟨-, -, hnone, -⟩
  cases hr : q.nd.routers yLl <;> simp [hr, held] at hlisted hnone

/-- Positive: a peer's message, a send and a listed router's claim may each evict a
cooling-down failed entry (`cache = none`, `failedUntil = some _`), also when it is a listed router's. -/
theorem evict_cooldown_any_claim :
    let qCool (listed : Bool) : State :=
      { State.initial knownOnlyConfig with
        nd := { (State.initial knownOnlyConfig).nd with
          failedUntil := fun a => if a = yLl then some 5000 else none
          routers := fun a => if a = yLl ∨ listed = true ∧ a = xLl then some 5000 else none
          owedNs := [(xLl, .multicastNs)] } }
    (∃ q1, Step knownOnlyConfig (qCool true) (.evict 100 (.router xLl) yLl) q1 ∧ q1.nd.failedUntil yLl = none) ∧
    (∃ q1, Step knownOnlyConfig (qCool false) (.evict 100 (.send xLl) yLl) q1 ∧ q1.nd.failedUntil yLl = none) ∧
    (∃ q1, Step knownOnlyConfig (qCool false) (.evict 100 (.peer xLl) yLl) q1 ∧ q1.nd.failedUntil yLl = none) := by
  intro qCool
  have evicted (listed : Bool) (claim : EvictClaim) (allowed : claim.Allowed (qCool listed).nd yLl)
      (removes : ∀ m, claim.Removes knownOnlyConfig (qCool listed) 100 yLl m
        { (qCool listed).at 100 with nd := { (qCool listed).nd with
            failedUntil := fun x => if x = yLl then none else (qCool listed).nd.failedUntil x
            missedDeadline := m } }) :
      ∃ q1, Step knownOnlyConfig (qCool listed) (.evict 100 claim yLl) q1 ∧ q1.nd.failedUntil yLl = none := by
    obtain ⟨m, missed⟩ := exists_missedAt knownOnlyConfig (qCool listed).nd 100
    exact ⟨_, ⟨by simp [qCool, State.initial], rfl, .inr rfl, allowed, m, missed,
      removes m⟩, by simp⟩
  have differ : xLl ≠ yLl := by decide
  exact ⟨evicted true (.router xLl) ⟨differ, by simp [qCool]⟩
      fun _ => Or.inr (Or.inr ⟨rfl, by simp [qCool], rfl⟩),
    evicted false (.send xLl) ⟨differ, by simp [qCool, differ], by simp [qCool]⟩
      fun _ => Or.inr ⟨rfl, by simp [qCool], rfl⟩,
    evicted false (.peer xLl) ⟨differ, by simp [qCool, differ]⟩ fun _ => Or.inr ⟨rfl, by simp [qCool], rfl⟩⟩

/-- Negative: no claim evicts an address that has neither an entry nor a cooldown. -/
theorem evict_needs_entry_or_cooldown (claim : EvictClaim) (q q' : State) (t : Nat)
    (gone : q.nd.cache yLl = none) (over : q.nd.failedUntil yLl = none) :
    ¬ Step knownOnlyConfig q (.evict t claim yLl) q' := by
  rintro ⟨-, -, -, -, m, -, removed⟩
  cases claim <;> simp [EvictClaim.Removes, gone, over] at removed

/-- Negative: a send ends no lookup for its own, however many wait ("If no Neighbor Advertisement is received after
MAX_MULTICAST_SOLICIT solicitations, address resolution has failed", RFC 4861 7.2.2). -/
theorem send_evicts_no_lookup (q q' : State) (t : Nat) (requester : Ip6) {e} (is : q.nd.cache yLl = some e)
    (open_ : e.reach = .incomplete) : ¬ Step knownOnlyConfig q (.evict t (.send requester) yLl) q' := by
  rintro ⟨-, -, -, -, m, -, removed⟩
  simp [EvictClaim.Removes, is, open_] at removed

/-- A claim naming an unlisted router cannot evict a cache entry. -/
theorem evict_refuses_unlisted_requester (q q' : State) (t : Nat) (requester victim : Ip6)
    (unlisted : q.nd.routers requester = none) :
    ¬ Step knownOnlyConfig q (.evict t (.router requester) victim) q' := by
  rintro ⟨-, -, -, ⟨-, listed⟩, -⟩
  simp [unlisted] at listed

/-! ## Enhanced Duplicate Address Detection with six-octet nonces -/

private def xEnhanced : Config := { Checks.x with enhancedDad := true }

private def enhancedDadIp : IpFields :=
  ⟨unspecified, solicitedNode xLl, 255, [], 0, none⟩

private def tentativeEnhanced (sent : Nat) (nonce : Option Nat) : NdState :=
  { (State.initial xEnhanced).nd with
    own := [⟨xLl, false, .tentative ⟨sent, 0⟩, none, none⟩]
    dadNonce := fun a => if a = xLl then nonce else none }

private def twoTentativeEnhanced : NdState :=
  { (State.initial xEnhanced).nd with
    own := [⟨xLl, false, .tentative ⟨1, 0⟩, none, none⟩,
            ⟨yLl, false, .tentative ⟨1, 0⟩, none, none⟩]
    dadNonce := fun a => if a = xLl then some 0x112233445566 else if a = yLl then some 0x665544332211 else none }

private def nonceOpt (n : Nat) : Option' :=
  .unrecognized optNonce (nonceRawOption n).body

private theorem ends_duplicate_ne_self {c : Config} {n : NdState} {a : Ip6}
    (h : n.Ends c a .duplicate n) (hin : ∃ o ∈ n.own, o.address = a) : False := by
  obtain ⟨own', reports, ⟨_, _, _, hrem⟩, hst⟩ := h
  obtain ⟨o, ho, hoa⟩ := hin
  have hown := congrArg NdState.own hst
  dsimp only at hown
  rw [hown] at ho
  have ho' : o ∈ own' := by
    split at ho
    · exact List.mem_of_mem_filter ho
    · exact ho
  rw [hrem] at ho'
  simp only [without, List.mem_filter, bne_iff_ne, ne_eq] at ho'
  exact ho'.2 hoa

/-- Negative: with enhanced DAD enabled and a nonce drawn, a DAD solicitation
cannot omit the six-octet Nonce option. -/
theorem enhanced_dad_send_refuses_missing_nonce (ip : IpFields) (icmp : Bytes) (r : Request)
    (w : Bytes) (q' : State) :
    ¬ Step xEnhanced { State.initial xEnhanced with nd := tentativeEnhanced 0 (some 0x112233445566) }
      (.dadNs 0 xLl [] ip icmp r w) q' := by
  rintro ⟨-, -, -, -, -, -, -, -, -, hopt, -⟩
  have h := hopt rfl
  simp [tentativeEnhanced, dadNonceOptions] at h

/-- Negative: when the nonce stream is exhausted (`dadNonce = none`), a DAD
solicitation cannot invent a wire nonce. -/
theorem enhanced_dad_send_refuses_invented_nonce (n : Nat) (ip : IpFields) (icmp : Bytes)
    (r : Request) (w : Bytes) (q' : State) :
    ¬ Step xEnhanced { State.initial xEnhanced with nd := tentativeEnhanced 0 none }
      (.dadNs 0 xLl [nonceRawOption n] ip icmp r w) q' := by
  rintro ⟨-, -, -, -, -, -, -, -, -, hopt, -⟩
  have h := hopt rfl
  simp [tentativeEnhanced, dadNonceOptions] at h

/-- Positive: after a probe has been sent, an incoming solicitation carrying
the matching six-octet nonce is treated as loopback and leaves the state pending. -/
theorem enhanced_dad_loopback_after_send_pending :
    Accepts xEnhanced (tentativeEnhanced 1 (some 0x112233445566)) 10 enhancedDadIp []
      (.ns xLl) [nonceOpt 0x112233445566] (tentativeEnhanced 1 (some 0x112233445566)) := by
  have ht : (tentativeEnhanced 1 (some 0x112233445566)).test xLl = some ⟨1, 0⟩ := by
    simp [tentativeEnhanced, NdState.test]
  have hf : firstNonceSix [nonceOpt 0x112233445566] = some 0x112233445566 := by
    decide +kernel
  have hdn : (tentativeEnhanced 1 (some 0x112233445566)).dadNonce xLl = some 0x112233445566 := by
    simp [tentativeEnhanced]
  have hns : dadOnNsNonce enhancedDadIp.src (some 0x112233445566) (some 0x112233445566) 1 = .pending := by
    decide +kernel
  unfold Accepts
  dsimp only
  rw [ht]
  simp only [xEnhanced, Bool.false_eq_true, ↓reduceIte, hf, hdn, hns]

/-- Negative: a matching nonce before any probe was sent cannot justify loopback. -/
theorem enhanced_dad_presend_match_not_pending :
    ¬ Accepts xEnhanced (tentativeEnhanced 0 (some 0x112233445566)) 10 enhancedDadIp []
      (.ns xLl) [nonceOpt 0x112233445566] (tentativeEnhanced 0 (some 0x112233445566)) := by
  intro h
  have ht : (tentativeEnhanced 0 (some 0x112233445566)).test xLl = some ⟨0, 0⟩ := by
    simp [tentativeEnhanced, NdState.test]
  have hf : firstNonceSix [nonceOpt 0x112233445566] = some 0x112233445566 := by
    decide +kernel
  have hdn : (tentativeEnhanced 0 (some 0x112233445566)).dadNonce xLl = some 0x112233445566 := by
    simp [tentativeEnhanced]
  have hns : dadOnNsNonce enhancedDadIp.src (some 0x112233445566) (some 0x112233445566) 0 = .duplicate := by
    decide +kernel
  unfold Accepts at h
  dsimp only at h
  rw [ht] at h
  simp only [xEnhanced, Bool.false_eq_true, ↓reduceIte, hf, hdn, hns] at h
  exact ends_duplicate_ne_self h ⟨⟨xLl, false, .tentative ⟨0, 0⟩, none, none⟩, by simp [tentativeEnhanced], rfl⟩

/-- Negative: a different nonce after sending cannot justify loopback. -/
theorem enhanced_dad_different_nonce_not_pending :
    ¬ Accepts xEnhanced (tentativeEnhanced 1 (some 0x112233445566)) 10 enhancedDadIp []
      (.ns xLl) [nonceOpt 0x112233445567] (tentativeEnhanced 1 (some 0x112233445566)) := by
  intro h
  have ht : (tentativeEnhanced 1 (some 0x112233445566)).test xLl = some ⟨1, 0⟩ := by
    simp [tentativeEnhanced, NdState.test]
  have hf : firstNonceSix [nonceOpt 0x112233445567] = some 0x112233445567 := by
    decide +kernel
  have hdn : (tentativeEnhanced 1 (some 0x112233445566)).dadNonce xLl = some 0x112233445566 := by
    simp [tentativeEnhanced]
  have hns : dadOnNsNonce enhancedDadIp.src (some 0x112233445567) (some 0x112233445566) 1 = .duplicate := by
    decide +kernel
  unfold Accepts at h
  dsimp only at h
  rw [ht] at h
  simp only [xEnhanced, Bool.false_eq_true, ↓reduceIte, hf, hdn, hns] at h
  exact ends_duplicate_ne_self h ⟨⟨xLl, false, .tentative ⟨1, 0⟩, none, none⟩, by simp [tentativeEnhanced], rfl⟩

/-- Negative: an absent Nonce option after sending cannot justify loopback. -/
theorem enhanced_dad_absent_nonce_not_pending :
    ¬ Accepts xEnhanced (tentativeEnhanced 1 (some 0x112233445566)) 10 enhancedDadIp []
      (.ns xLl) [] (tentativeEnhanced 1 (some 0x112233445566)) := by
  intro h
  have ht : (tentativeEnhanced 1 (some 0x112233445566)).test xLl = some ⟨1, 0⟩ := by
    simp [tentativeEnhanced, NdState.test]
  have hdn : (tentativeEnhanced 1 (some 0x112233445566)).dadNonce xLl = some 0x112233445566 := by
    simp [tentativeEnhanced]
  have hns : dadOnNsNonce enhancedDadIp.src none (some 0x112233445566) 1 = .duplicate := by
    decide +kernel
  unfold Accepts at h
  dsimp only at h
  rw [ht] at h
  simp only [xEnhanced, ↓reduceIte, firstNonceSix, List.find?, hdn, hns] at h
  exact ends_duplicate_ne_self h ⟨⟨xLl, false, .tentative ⟨1, 0⟩, none, none⟩, by simp [tentativeEnhanced], rfl⟩

/-- Negative: an absent (exhausted) local nonce cannot justify loopback even when
the received probe carries a nonzero nonce. -/
theorem enhanced_dad_exhausted_local_nonce_not_pending :
    ¬ Accepts xEnhanced (tentativeEnhanced 1 none) 10 enhancedDadIp []
      (.ns xLl) [nonceOpt 0x112233445566] (tentativeEnhanced 1 none) := by
  intro h
  have ht : (tentativeEnhanced 1 none).test xLl = some ⟨1, 0⟩ := by
    simp [tentativeEnhanced, NdState.test]
  have hf : firstNonceSix [nonceOpt 0x112233445566] = some 0x112233445566 := by
    decide +kernel
  have hdn : (tentativeEnhanced 1 none).dadNonce xLl = none := by
    simp [tentativeEnhanced]
  have hns : dadOnNsNonce enhancedDadIp.src (some 0x112233445566) none 1 = .duplicate := by
    decide +kernel
  unfold Accepts at h
  dsimp only at h
  rw [ht] at h
  simp only [xEnhanced, Bool.false_eq_true, ↓reduceIte, hf, hdn, hns] at h
  exact ends_duplicate_ne_self h ⟨⟨xLl, false, .tentative ⟨1, 0⟩, none, none⟩, by simp [tentativeEnhanced], rfl⟩

/-- Negative: another tentative address's nonce cannot justify loopback for `xLl`. -/
theorem enhanced_dad_other_address_nonce_not_pending :
    ¬ Accepts xEnhanced twoTentativeEnhanced 10 enhancedDadIp []
      (.ns xLl) [nonceOpt 0x665544332211] twoTentativeEnhanced := by
  intro h
  have ht : twoTentativeEnhanced.test xLl = some ⟨1, 0⟩ := by
    simp [twoTentativeEnhanced, NdState.test]
  have hf : firstNonceSix [nonceOpt 0x665544332211] = some 0x665544332211 := by
    decide +kernel
  have hdn : twoTentativeEnhanced.dadNonce xLl = some 0x112233445566 := by
    simp [twoTentativeEnhanced]
  have hns : dadOnNsNonce enhancedDadIp.src (some 0x665544332211) (some 0x112233445566) 1 = .duplicate := by
    decide +kernel
  unfold Accepts at h
  dsimp only at h
  rw [ht] at h
  simp only [xEnhanced, Bool.false_eq_true, ↓reduceIte, hf, hdn, hns] at h
  exact ends_duplicate_ne_self h ⟨⟨xLl, false, .tentative ⟨1, 0⟩, none, none⟩, by simp [twoTentativeEnhanced], rfl⟩

/-- Negative: a Neighbor Advertisement for a tentative address still marks it
duplicate even when enhanced DAD is enabled and a matching nonce is present. -/
theorem enhanced_dad_na_still_not_pending :
    ¬ Accepts xEnhanced (tentativeEnhanced 1 (some 0x112233445566)) 10 enhancedDadIp []
      (.na false false false xLl) [nonceOpt 0x112233445566]
      (tentativeEnhanced 1 (some 0x112233445566)) := by
  intro h
  have ht : (tentativeEnhanced 1 (some 0x112233445566)).test xLl = some ⟨1, 0⟩ := by
    simp [tentativeEnhanced, NdState.test]
  unfold Accepts at h
  dsimp only at h
  rw [ht] at h
  simp only [dadOnNa] at h
  exact ends_duplicate_ne_self h ⟨⟨xLl, false, .tentative ⟨1, 0⟩, none, none⟩, by simp [tentativeEnhanced], rfl⟩

end ClassWitnesses
end Calls

end Link
