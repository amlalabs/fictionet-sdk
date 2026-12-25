import StackProofs.Top.Glue.PollNativeLowerQuietCache
import StackProofs.Top.Glue.PollEntryIpNativeMinMtuInv
import IpLayer.Effect.Host.Route6For
import IpLayer.Effect.Host.HeaderFor
import IpLayer.Top.NotOwnAnswer6

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip fictionet_interface_datagrams
open IpLayerHost Machines FictionetSpec.Ip FictionetSpec.Ip.Host
open StackEffect.Tx (ipMem)
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- Every IPv6 row has the same match result before the cache deadline, so
the ordered native scan returns the same gateway, including prefix ties. -/
theorem selectRoute6_eq_before_deadline
    (rows : List routes.Route6) (dst : U128) {filled now deadline : U64}
    (hMonotone : filled.val ≤ now.val) (hFresh : now.val < deadline.val)
    (hDeadline : ∀ row ∈ rows, filled.val < row.expires_at.val →
      deadline.val ≤ row.expires_at.val) :
    selectRoute6 rows dst now = selectRoute6 rows dst filled := by
  have sameMatch (row : routes.Route6) (hRow : row ∈ rows) :
      route6MatchesAt now dst row = route6MatchesAt filled dst row := by
    have sameExpiry : now.val < row.expires_at.val ↔ filled.val < row.expires_at.val :=
      ⟨Nat.lt_of_le_of_lt hMonotone, fun hLive => hFresh.trans_le (hDeadline row hRow hLive)⟩
    unfold route6MatchesAt
    simp only [sameExpiry]
  have sameFold (rs : List routes.Route6) (inside : ∀ row ∈ rs, row ∈ rows)
      (acc : Option (U8 × U128)) :
      rs.foldl (selectRoute6Step now dst) acc = rs.foldl (selectRoute6Step filled dst) acc := by
    induction rs generalizing acc with
    | nil => rfl
    | cons row rest ih =>
        have stepEq : selectRoute6Step now dst acc row = selectRoute6Step filled dst acc row := by
          simp only [selectRoute6Step, sameMatch row (inside row List.mem_cons_self)]
        simp only [List.foldl_cons, stepEq]
        exact ih (fun row hRow => inside row (List.mem_cons_of_mem _ hRow)) _
  exact congrArg (Option.map Prod.snd) (sameFold rows (fun _ h => h) none)

/-- A hit in the fresh native IPv6 cache has the exact route-table answer
at the current clock, including the deterministic static-gateway choice. -/
theorem IpConfiguredRouteCache.last6_selectRoute6_of_fresh
    {c : Config} {e6 : Addresses6} {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB}
    (cache : IpConfiguredRouteCache c e6 r4 r6 s) (fresh : IpSendLast6Fresh r6 s)
    {src dst hop : U128} (hHit : s.host.last6 = (src, dst, some hop)) :
    e6.held.any (fun addr => decide (addr.address = src)) = true ∧
      hop6Of ((selectRoute6 r6 dst s.host.now).getD c.gateway6) e6 dst = some hop := by
  obtain ⟨hHeld, filled, hMonotone, hHop, hDeadline⟩ := cache.last6_valid src dst hop hHit
  refine ⟨hHeld, ?_⟩
  by_cases hEmpty : r6 = []
  · simpa only [hEmpty, selectRoute6_nil] using hHop
  · have hFreshAtNow : s.host.now.val < s.host.last6_until.val := by
      rcases fresh hEmpty with hNone | hValid
      · rw [hHit] at hNone
        cases hNone
      · exact hValid
    rw [selectRoute6_eq_before_deadline r6 dst hMonotone hFreshAtNow (hDeadline hEmpty).2]
    exact hHop

private theorem cachedHop6_hit {host : StackIpHost R MB}
    {src dst hop : U128} (hHit : IpEffect.cachedHop6 host src dst = some hop) :
    host.last6 = (src, dst, some hop) := by
  rcases entry : host.last6 with ⟨foundSrc, foundDst, foundHop⟩
  cases foundHop with
  | none => simp [IpEffect.cachedHop6, entry] at hHit
  | some gateway =>
      simp only [IpEffect.cachedHop6, entry] at hHit
      split at hHit
      · next same =>
        obtain ⟨⟨rfl, rfl⟩, _⟩ := same
        obtain rfl := Option.some.inj hHit
        rfl
      · cases hHit

/-- A successful native IPv6 route lookup at the public transport handoff
agrees with the ordered current route table. This covers both cached and
fresh lookup results, including a successful lookup with no next hop. -/
theorem ipNative_route6_for_at_poll_clock
    {s : Stack R MB} {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {q : FictionetSpec.Ip.Host.Whole.State} {request : IpSend U32 Unit}
    {dst : U128} {hop : Option addresses.Address}
    (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s.ip q)
    (ready : IpLast6FreshAtPollClock s)
    (hRoute : Host.route6_for (ipMem R MB) s.ip.host request dst = ok (.Ok hop)) :
    hop = (hop6Of ((selectRoute6 r6 dst (callNow s.last_now)).getD c.gateway6) e6 dst).map
      (fun gateway => .V6 (core.num.U128.to_be_bytes gateway)) := by
  have hTick : selectRoute6 r6 dst s.ip.host.now = selectRoute6 r6 dst (callNow s.last_now) := by
    by_cases hEmpty : r6 = []
    · simp only [hEmpty, selectRoute6_nil]
    · have hLive : liveRoutes6 s.ip ≠ [] := by rwa [inv.routes6Take]
      have hNow : s.ip.host.now = callNow s.last_now :=
        UScalar.eq_of_val_eq ((ready.1 (.of_routes6 hLive)).trans (callNow_val _).symm)
      rw [hNow]
  have hFresh : IpSendLast6Fresh r6 s.ip := inv.routes6Take ▸ ready.2
  obtain ⟨addrs, hRead, hBound, hAddrs⟩ := inv.addr6
  have hTable : Host.next_hop6 (ipMem R MB) s.ip.host dst =
      ok ((hop6Of ((selectRoute6 r6 dst (callNow s.last_now)).getD c.gateway6) e6 dst).map
        (fun gateway => .V6 (core.num.U128.to_be_bytes gateway))) := by
    unfold Host.next_hop6
    rw [next_hop6_at_static_exact (ipMem R MB) s.ip.host addrs s.ip.host.routes6.to_slice
      hRead hBound rfl]
    rw [hAddrs, inv.cfgEq, ← inv.six.networks, Array.val_to_slice]
    change ok ((hop6Of ((selectRoute6 (liveRoutes6 s.ip) dst s.ip.host.now).getD c.gateway6) e6 dst).map _) = _
    rw [inv.routes6Take, hTick]
  have hActual := (IpEffect.route6_for_effect (ipMem R MB) s.ip.host request dst _).mp hRoute
  cases hActual with
  | checked _ _ _ _ _ _ _ pick =>
      cases pick with
      | unspecified _ _ lookup => exact Library.ok_inj (lookup.symm.trans hTable)
      | lookup _ _ lookup =>
          cases lookup with
          | held _ native => exact Library.ok_inj (native.symm.trans hTable)
          | anyIp _ _ native => exact Library.ok_inj (native.symm.trans hTable)
      | cached _ cached made =>
          have hExact := (inv.routeCache.last6_selectRoute6_of_fresh hFresh (cachedHop6_hit cached)).2
          rw [hTick] at hExact
          rw [hExact]
          simp only [addresses.Address.v6, lift, bind_ok] at made
          rw [← Library.ok_inj made]
          rfl

/-- The native IPv6 header decision uses the poll-clock route and both
native payload checks. Route-level refusals carry through directly. -/
theorem ipNative_header6_at_poll_clock
    {s : Stack R MB} {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {q : Whole.State} {request : IpSend U32 Unit} {dest : Array U8 16#usize}
    {answer : layer.Sending (fictionet_interface_packets.Frame U32) SendRefusal}
    (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s.ip q)
    (ready : IpLast6FreshAtPollClock s)
    (hDestination : request.destination = .V6 dest)
    (hHeader : Host.header_for (ipMem R MB) s.ip.host request = ok answer) :
    let dst := core.num.U128.from_be_bytes dest
    let hop := (hop6Of ((selectRoute6 r6 dst (callNow s.last_now)).getD c.gateway6) e6 dst).map
      (fun gateway => addresses.Address.V6 (core.num.U128.to_be_bytes gateway))
    Host.route6_for (ipMem R MB) s.ip.host request dst = ok (.Err answer) ∨
      (∃ nextHop limit, hop = some nextHop ∧
        Host.payload_max6 (ipMem R MB) s.ip.host dst = ok limit ∧
        request.payload > limit ∧ answer = .Never (.TooLarge limit)) ∨
      (∃ limit, Host.payload_max6 (ipMem R MB) s.ip.host dst = ok limit ∧
        (∀ nextHop, hop = some nextHop → request.payload ≤ limit) ∧
        IpEffect.HeaderToRun request v6.HEADER s.ip.host.payload_max.2 hop answer) := by
  dsimp only
  have run := (IpEffect.header_for_effect (ipMem R MB) s.ip.host request answer).mp hHeader
  cases run with
  | mixed destination _ => cases hDestination.symm.trans destination
  | zeroTtl destination _ _ => cases hDestination.symm.trans destination
  | unspecifiedRefused destination _ _ _ _ _ => cases hDestination.symm.trans destination
  | unspecified destination _ _ _ _ _ _ => cases hDestination.symm.trans destination
  | held destination _ _ _ _ _ _ => cases hDestination.symm.trans destination
  | anyIp destination _ _ _ _ _ _ _ => cases hDestination.symm.trans destination
  | unowned destination _ _ _ _ _ _ => cases hDestination.symm.trans destination
  | v6 destination found header =>
      obtain rfl := addresses.Address.V6.inj (hDestination.symm.trans destination)
      have built := (IpEffect.header_to_effect _ _ _ _ _).mp header
      have via := (IpEffect.hop6_for_effect (ipMem R MB) s.ip.host request _ _).mp found
      cases via with
      | noHop hRoute hLimit =>
          have hHop := ipNative_route6_for_at_poll_clock inv ready hRoute
          rw [← hHop]
          exact Or.inr (Or.inr ⟨_, hLimit, (fun _ impossible => by cases impossible), built⟩)
      | fits hRoute hLimit hWithin =>
          have hHop := ipNative_route6_for_at_poll_clock inv ready hRoute
          rw [← hHop]
          exact Or.inr (Or.inr ⟨_, hLimit, fun _ _ => le_of_not_gt hWithin, built⟩)
  | v6Refused destination found =>
      obtain rfl := addresses.Address.V6.inj (hDestination.symm.trans destination)
      have via := (IpEffect.hop6_for_effect (ipMem R MB) s.ip.host request _ _).mp found
      cases via with
      | refused hRoute => exact Or.inl hRoute
      | tooLarge hRoute hLimit hOver =>
          exact Or.inr (Or.inl ⟨_, _, (ipNative_route6_for_at_poll_clock inv ready hRoute).symm,
            hLimit, hOver, rfl⟩)

/-- A native IPv6 header offered to the next lower layer carries the exact
poll-clock next hop and fits both the path and link payload limits. -/
theorem ipNative_header6_now_at_poll_clock
    {s : Stack R MB} {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {q : Whole.State} {request : IpSend U32 Unit} {dest : Array U8 16#usize}
    {hd : layer.Header (fictionet_interface_packets.Frame U32)}
    (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s.ip q)
    (ready : IpLast6FreshAtPollClock s)
    (hDestination : request.destination = .V6 dest)
    (hHeader : Host.header_for (ipMem R MB) s.ip.host request = ok (.Now hd)) :
    let dst := core.num.U128.from_be_bytes dest
    ∃ gateway limit,
      hop6Of ((selectRoute6 r6 dst (callNow s.last_now)).getD c.gateway6) e6 dst = some gateway ∧
      hd.requested.next_hop = .V6 (core.num.U128.to_be_bytes gateway) ∧
      Host.payload_max6 (ipMem R MB) s.ip.host dst = ok limit ∧
      request.payload ≤ limit ∧ request.payload ≤ s.ip.host.payload_max.2 ∧
      hd.len = v6.HEADER ∧ hd.least = 0#usize ∧ hd.requested.tos = request.tos := by
  dsimp only
  rcases ipNative_header6_at_poll_clock inv ready hDestination hHeader with
    hRefused | ⟨_, _, _, _, _, hImpossible⟩ | ⟨limit, hLimit, hWithinPath, hBuild⟩
  · have route := (IpEffect.route6_for_effect (ipMem R MB) s.ip.host request _ _).mp hRefused
    cases route with
    | checked _ _ _ _ _ _ _ pick =>
        cases pick with
        | lookup _ _ lookup => cases lookup with | later _ _ turned => exact absurd turned IpLayerTop.notOwnAnswer6_ne_now
  · cases hImpossible
  · cases hGateway : hop6Of
        ((selectRoute6 r6 (core.num.U128.from_be_bytes dest) (callNow s.last_now)).getD c.gateway6)
        e6 (core.num.U128.from_be_bytes dest) with
    | none =>
        rw [hGateway] at hBuild
        cases hBuild
    | some gateway =>
        rw [hGateway] at hBuild hWithinPath
        cases hBuild with
        | now hWithinLink _ _ =>
            exact ⟨gateway, limit, rfl, rfl, hLimit, hWithinPath _ rfl, le_of_not_gt hWithinLink,
              rfl, rfl, rfl⟩

#print axioms selectRoute6_eq_before_deadline
#print axioms IpConfiguredRouteCache.last6_selectRoute6_of_fresh
#print axioms ipNative_route6_for_at_poll_clock
#print axioms ipNative_header6_at_poll_clock
#print axioms ipNative_header6_now_at_poll_clock

end StackGlue.Poll
