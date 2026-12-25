import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedSpec
import IpLayer.Lemmas.SpecFields.StepSend

open Aeneas Aeneas.Std
open fictionet_layer_ip IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

/-- For an off-link IPv6 send, the current route-cache update preserves
`RoutedPaths` exactly when it stores the configured nonzero default gateway. -/
theorem ipv6_cacheAfterSend_preserves_paths_iff
    {c : Config} {cfg : HostConfig} {st : HostPaths} {k : PathKey} {hop : List UInt8}
    {redir : Option (U32 × U32 × U8 × U32)}
    (hPaths : RoutedPaths c redir st)
    (hIpv6 : k.ipv6 = true)
    (hRemote : direct cfg k.ipv6 k.source k.destination = false) :
    (∃ after, CacheAfterSend cfg st k hop after ∧ RoutedPaths c redir after) ↔
      c.gateway6 ≠ 0#u128 ∧ hop = natBytes 16 c.gateway6.val := by
  constructor
  · rintro ⟨after, hCache, hAfter⟩
    have hFound := hCache.2.2.2.2 hRemote
    have hMember : (⟨k, hop⟩ : RouteEntry) ∈ after.routes := List.mem_of_find?_eq_some hFound
    exact (hAfter.entries6 _ hMember) hIpv6
  · intro hGateway
    let after : HostPaths := { st with routes := ⟨k, hop⟩ :: st.routes }
    refine ⟨after, ⟨rfl, rfl, rfl, ?_, fun _ => ?_⟩, hPaths.failed, hPaths.learned, ?_, ?_, ?_⟩
    · intro entry hEntry
      exact (List.mem_cons.mp hEntry).symm
    · simp [after, HostPaths.route]
    · intro entry hEntry v6
      rcases List.mem_cons.mp hEntry with rfl | before
      · exact hGateway
      · exact hPaths.entries6 entry before v6
    · intro entry hEntry v4
      rcases List.mem_cons.mp hEntry with rfl | before
      · rw [hIpv6] at v4; cases v4
      · exact hPaths.entries4 entry before v4
    · intro rs rd rt rg hRedirect
      have hFound := hPaths.inForce rs rd rt rg hRedirect
      have distinct : k ≠ ⟨false, natBytes 4 rs.val, natBytes 4 rd.val, rt.val⟩ := by
        intro hSame
        have sameFamily := congrArg PathKey.ipv6 hSame
        rw [hIpv6] at sameFamily
        cases sameFamily
      simpa [after, HostPaths.route, distinct] using hFound

/-- A matching IPv6 cache entry takes priority over the default-router list,
including a list temporarily overridden by a static route. -/
theorem ipv6_firstHop_eq_configured_gateway_of_cached
    {c : Config} {cfg : HostConfig} {st : HostPaths} {k : PathKey} {hop : List UInt8}
    {redir : Option (U32 × U32 × U8 × U32)} {entry : RouteEntry}
    (hPaths : RoutedPaths c redir st)
    (hIpv6 : k.ipv6 = true)
    (hRemote : direct cfg k.ipv6 k.source k.destination = false)
    (hFound : st.route k = some entry)
    (hHop : FirstHop cfg st k hop) :
    hop = natBytes 16 c.gateway6.val := by
  cases hHop with
  | onLink hDirect => rw [hRemote] at hDirect; cases hDirect
  | cached chosen _ hChosen _ _ =>
      have hSame := Option.some.inj (hChosen.symm.trans hFound)
      subst chosen
      have hKey : entry.key = k :=
        of_decide_eq_true (List.find?_some (p := fun row : RouteEntry => decide (row.key = k)) hFound)
      have hFamily : entry.key.ipv6 = true := by rwa [hKey]
      exact ((hPaths.entries6 entry (List.mem_of_find?_eq_some hFound)) hFamily).2
  | byDefault _ _ hNoEntry _ _ _ =>
      have replaceable := hNoEntry entry hFound
      rw [hIpv6] at replaceable
      cases replaceable.1

private theorem routed_send6_handsLink
    {c₀ : Config}
    {before after : IpEvolvedState} {now lookupNow : Nat}
    {request : Send} {frame : StackBoundary.Frame} {result : StackBoundary.SendResult}
    {sg4 : Option U32} {sg6 : Option U128}
    (hUnfragmented : request.dontFragment = true)
    (hStep : IpEvolvedStep c₀ before
      (.routed (.send6 now request [frame] result) lookupNow sg4 sg6) after) :
    HandsLink6 (before.q.cfg6 (hostConfigWithStatic (before.hostConfig c₀) sg4 sg6))
      before.q.paths now frame after.q.paths := by
  obtain ⟨_, _, _, _, _, _, ⟨⟨afterState, step, rfl⟩, -⟩, rfl⟩ := hStep
  obtain ⟨paths, _, facts⟩ := Whole.step_send6_facts step
  rcases facts.frames_sent with ⟨empty, _⟩ | ⟨sent, hFrame, _, handed, _⟩ | ⟨fragmented, _⟩
  · cases empty
  · obtain rfl := List.cons.inj hFrame |>.1
    have hAfter : afterState.paths = paths := by rw [facts.state_eq]
    show HandsLink6 _ _ _ _ afterState.paths
    rw [hAfter]; exact handed
  · rw [hUnfragmented] at fragmented
    cases fragmented

/-- The unchanged routed IPv6 send relation requires the transmitted
off-link hop to become a cache entry. Any valid resulting native path
relation therefore requires that hop to be the configured nonzero default. -/
theorem routed_send6_paths_require_configured_gateway
    {c₀ c : Config}
    {before after : IpEvolvedState} {now lookupNow : Nat}
    {request : Send} {frame : StackBoundary.Frame} {result : StackBoundary.SendResult}
    {sg4 : Option U32} {sg6 : Option U128} {redir : Option (U32 × U32 × U8 × U32)}
    (hUnfragmented : request.dontFragment = true)
    (hRemote : direct (before.q.cfg6 (hostConfigWithStatic (before.hostConfig c₀) sg4 sg6))
      true (source6 frame.bytes) (destination6 frame.bytes) = false)
    (hStep : IpEvolvedStep c₀ before
      (.routed (.send6 now request [frame] result) lookupNow sg4 sg6) after)
    (hPaths : RoutedPaths c redir after.q.paths) :
    c.gateway6 ≠ 0#u128 ∧ frame.nextHop = natBytes 16 c.gateway6.val := by
  have handed := routed_send6_handsLink hUnfragmented hStep
  have found := handed.2.1.2.2.2.2 hRemote
  exact (hPaths.entries6 _ (List.mem_of_find?_eq_some found)) rfl

/-- An existing IPv6 path-cache entry forces the configured default gateway
in a routed IPv6 send, even under a temporary static-router override. -/
theorem routed_send6_cached_requires_configured_gateway
    {c₀ c : Config}
    {before after : IpEvolvedState} {now lookupNow : Nat}
    {request : Send} {frame : StackBoundary.Frame} {result : StackBoundary.SendResult}
    {sg4 : Option U32} {sg6 : Option U128} {redir : Option (U32 × U32 × U8 × U32)}
    {entry : RouteEntry}
    (hPaths : RoutedPaths c redir before.q.paths)
    (hUnfragmented : request.dontFragment = true)
    (hRemote : direct (before.q.cfg6 (hostConfigWithStatic (before.hostConfig c₀) sg4 sg6))
      true (source6 frame.bytes) (destination6 frame.bytes) = false)
    (hFound : before.q.paths.route ⟨true, source6 frame.bytes, destination6 frame.bytes,
      trafficClass6 frame.bytes⟩ = some entry)
    (hStep : IpEvolvedStep c₀ before
      (.routed (.send6 now request [frame] result) lookupNow sg4 sg6) after) :
    frame.nextHop = natBytes 16 c.gateway6.val :=
  ipv6_firstHop_eq_configured_gateway_of_cached hPaths rfl hRemote hFound
    (routed_send6_handsLink hUnfragmented hStep).1

#print axioms ipv6_cacheAfterSend_preserves_paths_iff
#print axioms ipv6_firstHop_eq_configured_gateway_of_cached
#print axioms routed_send6_paths_require_configured_gateway
#print axioms routed_send6_cached_requires_configured_gateway

end StackGlue.Poll
