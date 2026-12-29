import LinkLayer.Lemmas.Nd.Core.Query.Routers
import LinkLayer.Effect.Advance
import LinkLayer.Inv.Ready
import LinkLayer.Record.Keeps
import LinkLayer.Lemmas.ResCap.Helpers

/-! # The notices a link may still hand up at one time

`pullsLeft now s` counts the notices the link holds and those it can still queue before its clock
passes `now`, whatever calls the sending side makes. A test of an address may end and an ARP lookup may
fail: one notice each. A default router's lifetime may end: the router is told, and its place in the
Neighbor Cache may now be taken. Each place of the cache counts what its entry can still cause
(`placeLeft`): a timer that ran out or a wanted solicitation with no assigned address counts four, an entry that is no listed router's, whose place another
may take, one, and a known link-layer address, which may be looked up anew, one. An empty place counts two. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerNdCore

set_option autoImplicit false

namespace LinkDriven

variable {lm : _root_.Link.Calls.LinkMemory}

/-- How long an entry stays in `reach` when nothing happens; without end for STALE. -/
def lasts (n : lm.NdState) : nd.Reach → Option Nat
  | .Reachable => some n.reachable_ms.val
  | .Delay => some nd.DELAY_FIRST_PROBE_TIME_MS.val
  | .Incomplete | .Probe => some n.retrans_ms.val
  | .Stale => none

/-- The timer of `row` ran out at `now`. -/
def ranOut (n : lm.NdState) (now : U64) (row : nd.Neighbour6) : Bool :=
  (lasts n row.entry.reach).any fun time => decide (row.since.val + time ≤ now.val)

/-- `address` is on the Default Router List. -/
def Listed (n : lm.NdState) (address : U128) : Prop :=
  address ≠ 0#u128 ∧ ∃ router ∈ n.routers.val, router.address = address

instance (n : lm.NdState) (address : U128) : Decidable (Listed n address) :=
  inferInstanceAs (Decidable (_ ∧ _))

attribute [local instance] LinkLayerNdCore.instDecidableEqReach_linkLayer in
/-- What an entry counts because it may be looked up anew, or another may take its place. -/
def takenLeft (n : lm.NdState) (row : nd.Neighbour6) : Nat :=
  (if row.entry.reach = .Incomplete then 0 else 1) + if Listed n row.address then 0 else 1

/-- `row` wants a Neighbor Solicitation. -/
def wantsNs (row : nd.Neighbour6) : Bool :=
  match row.want_ns with
  | .Nothing => false
  | _ => true

/-- The host has no assigned IPv6 address to send a Neighbor Solicitation from. -/
def noSource (n : lm.NdState) : Bool :=
  decide (sourceIn (n.own.val.take n.own_len.val) = 0#u128)

/-- What a place of the Neighbor Cache counts. -/
def placeLeft (n : lm.NdState) (now : U64) (row : nd.Neighbour6) : Nat :=
  if row.address = 0#u128 ∨ row.failed = true then 2
  else (if ranOut n now row || (wantsNs row && noSource n) then 4 else 0) + takenLeft n row

def isTentative (own : nd.Own) : Bool :=
  match own.state with
  | .Tentative => true
  | _ => false

/-- The lifetime of `router` ended at `now`. -/
def lifetimeOver (now : U64) (router : nd.Router6) : Bool :=
  router.address != 0#u128 && decide (router.since.val + router.lifetime_ms.val ≤ now.val)

/-- The own addresses whose test still runs. -/
def testsRunning (s : lm.State) : Nat := (s.nd.own.val.take s.nd.own_len.val).countP isTentative

open Classical in
/-- The ARP lookups spent whose notice is due. -/
noncomputable def lookupsSpent (s : lm.State) : Nat :=
  s.neighbours.val.countP fun row => decide (ArpFailureDue row s.now)

/-- The notices the link holds at its clock, and those it can still queue then. -/
noncomputable def noticesDue (s : lm.State) : Nat :=
  noticesLeft s + testsRunning s + lookupsSpent s + 3 * s.nd.routers.val.countP (lifetimeOver s.now) +
    (s.nd.cache.val.map (placeLeft s.nd s.now)).sum

/-- The notices left to hand up before the link's clock passes `now`. -/
noncomputable def pullsLeft (now : U64) (s : lm.State) : Nat :=
  noticesDue (LinkEffect.advancedLink s now)

/-- What a place counts reads the routers, the times entries last, and whether a source address is assigned. -/
theorem placeLeft_congr {a b : lm.NdState} (routers : b.routers = a.routers) (retrans : b.retrans_ms = a.retrans_ms)
    (reachable : b.reachable_ms = a.reachable_ms) (source : noSource b = noSource a) (now : U64) :
    placeLeft b now = placeLeft a now := by
  funext row
  have out : ranOut b now row = ranOut a now row := by unfold ranOut lasts; rw [retrans, reachable]
  have listed : Listed b row.address ↔ Listed a row.address := by unfold Listed; rw [routers]
  simp only [placeLeft, takenLeft, out, listed, source]

/-- Gaining an assigned source address never raises what a place counts. -/
theorem placeLeft_le_of_source {a b : lm.NdState} (routers : b.routers = a.routers)
    (retrans : b.retrans_ms = a.retrans_ms) (reachable : b.reachable_ms = a.reachable_ms)
    (source : noSource b = true → noSource a = true) (now : U64) (row : nd.Neighbour6) :
    placeLeft b now row ≤ placeLeft a now row := by
  have out : ranOut b now row = ranOut a now row := by unfold ranOut lasts; rw [retrans, reachable]
  have listed : Listed b row.address ↔ Listed a row.address := by unfold Listed; rw [routers]
  unfold placeLeft takenLeft
  rw [out]
  simp only [listed]
  cases hb : noSource b <;> cases ha : noSource a
  · simp
  · by_cases h : row.address = 0#u128 ∨ row.failed = true
    · simp [h]
    · simp only [h, ↓reduceIte, Bool.and_false, Bool.or_false, Bool.and_true]
      cases ranOut a now row <;> cases wantsNs row <;> simp
  · exact absurd (source hb) (by simp [ha])
  · simp

/-- The parts of the link the count does not read. -/
def uncounted : List LinkRecord.Part :=
  [.medium, .receiveLimit, .addresses, .addressesLen, .neighboursUsed, .neighbourHint, .owed, .owedStart, .owedLen,
    .owedUp, .owedUpStart, .due, .arpDue, .deferred, .lastDeferral, .priorDeferral, .ndSolicitations,
    .ndSolicitAt, .ndGeneration, .ndDests, .ndLastRs, .ndNsUnheld, .ndDestNext]

/-- The parts of the link the count does not read for the routers and the cache. -/
def beside : List LinkRecord.Part :=
  .owedUpLen :: .ndRouterTold :: .ndRouterNext :: .ndOwn :: .neighbours :: uncounted

/-- A step that keeps the routers, the cache, and whether a source address is assigned. -/
theorem noticesDue_beside {a b : lm.State} (kept : LinkRecord.Keeps beside a b)
    (source : noSource b.nd = noSource a.nd) :
    noticesDue b + (noticesLeft a + testsRunning a + lookupsSpent a) =
      noticesDue a + (noticesLeft b + testsRunning b + lookupsSpent b) := by
  have places : placeLeft b.nd a.now = placeLeft a.nd a.now :=
    placeLeft_congr kept.nd_routers kept.nd_retrans_ms kept.nd_reachable_ms source a.now
  unfold noticesDue
  rw [kept.nd_routers, kept.now, kept.nd_cache, places]
  omega

/-- A step that keeps the routers and the cache and does not lose an assigned source address. -/
theorem noticesDue_beside_le {a b : lm.State} (kept : LinkRecord.Keeps beside a b)
    (source : noSource b.nd = true → noSource a.nd = true) :
    noticesDue b + (noticesLeft a + testsRunning a + lookupsSpent a) ≤
      noticesDue a + (noticesLeft b + testsRunning b + lookupsSpent b) := by
  have places : (a.nd.cache.val.map (placeLeft b.nd a.now)).sum ≤
      (a.nd.cache.val.map (placeLeft a.nd a.now)).sum :=
    List.sum_le_sum fun row _ =>
      placeLeft_le_of_source kept.nd_routers kept.nd_retrans_ms kept.nd_reachable_ms source a.now row
  unfold noticesDue
  rw [kept.nd_routers, kept.now, kept.nd_cache]
  omega

/-- A step that queues a notice, or changes which router IP was told of or which is tried next. -/
theorem noticesDue_told {a b : lm.State}
    (kept : LinkRecord.Keeps (.owedUpLen :: .ndRouterTold :: .ndRouterNext :: uncounted) a b) :
    noticesDue b + noticesLeft a = noticesDue a + noticesLeft b := by
  have due := noticesDue_beside (kept.mono (cs₂ := beside)) (by unfold noSource; rw [kept.nd_own, kept.nd_own_len])
  have tests : testsRunning b = testsRunning a := by unfold testsRunning; rw [kept.nd_own, kept.nd_own_len]
  have spent : lookupsSpent b = lookupsSpent a := by unfold lookupsSpent; rw [kept.neighbours, kept.now]
  omega

/-- The router selected is the same, so only the notices queued since count more. -/
theorem noticesLeft_le {a b : lm.State} {more : Nat} (routers : b.nd.routers = a.nd.routers)
    (cache : b.nd.cache = a.nd.cache) (next : b.nd.router_next = a.nd.router_next)
    (told : b.nd.router_told = a.nd.router_told) (queued : b.owed_up_len.val ≤ a.owed_up_len.val + more) :
    noticesLeft b ≤ noticesLeft a + more := by
  unfold noticesLeft selectedRouter routerResolved
  rw [routers, cache, next, told]
  omega

/-- A step that changes none of the parts the count reads. -/
theorem noticesDue_unread {a b : lm.State} (kept : LinkRecord.Keeps uncounted a b) :
    noticesDue b = noticesDue a := by
  have told := noticesDue_told (kept.mono fun _ part => by simp [part])
  have left : noticesLeft b = noticesLeft a := by
    unfold noticesLeft selectedRouter routerResolved
    rw [kept.owed_up_len, kept.nd_routers, kept.nd_cache, kept.nd_router_next, kept.nd_router_told]
  omega

/-- What the count needs of the cache: an address has one entry, a failed entry was INCOMPLETE,
the host's own addresses are nonzero, and the times entries last are not zero. -/
structure CacheCounted (s : lm.State) : Prop where
  ready : LinkLayerReady.LinkReady s
  next : s.nd.router_next.val < 2
  distinct : LinkLayerResCap.CacheNodup s
  failed : ∀ row ∈ s.nd.cache.val, row.address ≠ 0#u128 → row.failed = true → row.entry.reach = .Incomplete
  ownNonzero : ∀ i < s.nd.own_len.val, ∀ o, s.nd.own.val[i]? = some o → o.address ≠ 0#u128
  reachable : 0 < s.nd.reachable_ms.val

end LinkDriven
