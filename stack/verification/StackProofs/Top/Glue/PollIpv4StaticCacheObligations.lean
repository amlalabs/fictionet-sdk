import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedSpec
import IpLayer.Lemmas.SpecFields.StepSend

open Aeneas Aeneas.Std
open fictionet_layer_ip IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

/-- An IPv4 cache entry may name the active Redirect or the configured
default. If its key is the active Redirect key, that Redirect must remain
the first matching entry. -/
def Ipv4CacheEntryAllowed (c : Config) (redir : Option (U32 × U32 × U8 × U32))
    (k : PathKey) (hop : List UInt8) : Prop :=
  (Nonempty (RedirectRoute redir ⟨k, hop⟩) ∨
    (c.gateway4 ≠ 0#u32 ∧ hop = natBytes 4 c.gateway4.val)) ∧
  ∀ rs rd rt rg, redir = some (rs, rd, rt, rg) →
    k = ⟨false, natBytes 4 rs.val, natBytes 4 rd.val, rt.val⟩ →
    hop = natBytes 4 rg.val

private theorem pathsInv_ipv4_cache_entry {c : Config} {st : HostPaths}
    {redir : Option (U32 × U32 × U8 × U32)} {k : PathKey} {hop : List UInt8}
    (hPaths : PathsInv c redir st)
    (hIpv4 : k.ipv6 = false)
    (hFound : st.route k = some ⟨k, hop⟩) :
    Ipv4CacheEntryAllowed c redir k hop := by
  have hMember : (⟨k, hop⟩ : RouteEntry) ∈ st.routes := List.mem_of_find?_eq_some hFound
  refine ⟨?_, ?_⟩
  · rcases (hPaths.2.2.1 _ hMember).2 hIpv4 with hRedirect | hDefault
    · exact Or.inl (redirect_route hRedirect)
    · exact Or.inr hDefault
  · intro rs rd rt rg hRedirect hKey
    obtain ⟨_, hActive⟩ := hPaths.2.2.2 rs rd rt rg hRedirect
    rw [← hKey] at hActive
    exact congrArg RouteEntry.gateway (Option.some.inj (hFound.symm.trans hActive))

/-- The current cache rule preserves the IPv4 path invariant after an
off-link send exactly when the new first entry is permitted. -/
theorem ipv4_cacheAfterSend_preserves_paths_iff
    {c : Config} {cfg : HostConfig} {st : HostPaths} {k : PathKey} {hop : List UInt8}
    {redir : Option (U32 × U32 × U8 × U32)}
    (hPaths : PathsInv c redir st)
    (hIpv4 : k.ipv6 = false)
    (hRemote : direct cfg k.ipv6 k.source k.destination = false) :
    (∃ after, CacheAfterSend cfg st k hop after ∧ PathsInv c redir after) ↔
      Ipv4CacheEntryAllowed c redir k hop := by
  constructor
  · rintro ⟨_, hCache, hAfter⟩
    exact pathsInv_ipv4_cache_entry hAfter hIpv4 (hCache.2.2.2.2 hRemote)
  · intro allowed
    let after : HostPaths := { st with routes := ⟨k, hop⟩ :: st.routes }
    refine ⟨after, ⟨rfl, rfl, rfl, ?_, fun _ => ?_⟩, hPaths.1, hPaths.2.1, ?_, ?_⟩
    · intro entry hEntry
      exact (List.mem_cons.mp hEntry).symm
    · simp [after, HostPaths.route]
    · intro entry hEntry
      rcases List.mem_cons.mp hEntry with rfl | before
      · refine ⟨(fun v6 => by rw [hIpv4] at v6; cases v6), fun _ => ?_⟩
        rcases allowed.1 with ⟨⟨redirect⟩⟩ | hDefault
        · exact Or.inl redirect.spec
        · exact Or.inr hDefault
      · exact hPaths.2.2.1 entry before
    · intro rs rd rt rg hRedirect
      obtain ⟨hDefault, hActive⟩ := hPaths.2.2.2 rs rd rt rg hRedirect
      by_cases same : k = ⟨false, natBytes 4 rs.val, natBytes 4 rd.val, rt.val⟩
      · have hGateway := allowed.2 rs rd rt rg hRedirect same
        exact ⟨hDefault, by simp [after, HostPaths.route, same, hGateway]⟩
      · exact ⟨hDefault, by simpa [after, HostPaths.route, same] using hActive⟩

/-- A usable cached IPv4 first hop takes priority over the router list.
`PathsInv` excludes failed gateways, so a matching entry is usable even
when a static-route event overrides that list. -/
theorem ipv4_firstHop_eq_cached_of_paths
    {c : Config} {cfg : HostConfig} {st : HostPaths} {k : PathKey} {hop : List UInt8}
    {redir : Option (U32 × U32 × U8 × U32)} {entry : RouteEntry}
    (hPaths : PathsInv c redir st)
    (hRemote : direct cfg k.ipv6 k.source k.destination = false)
    (hFound : st.route k = some entry)
    (hHop : FirstHop cfg st k hop) :
    hop = entry.gateway := by
  cases hHop with
  | onLink hDirect => rw [hRemote] at hDirect; cases hDirect
  | cached chosen _ hChosen _ _ =>
      have hSame := Option.some.inj (hChosen.symm.trans hFound)
      rw [hSame]
  | byDefault _ _ hNoEntry _ _ _ =>
      have hFailed := (hNoEntry entry hFound).2.1
      rw [hPaths.1] at hFailed
      exact (List.not_mem_nil hFailed).elim

private theorem routed_send4_firstHop_and_cache
    {c₀ : Config} {g4 : List U32} {g6 : List U128}
    {before after : IpEvolvedState} {now clock lookupNow : Nat}
    {request : Send} {hop : List UInt8} {wire : List Ipv4Datagram}
    {frames : List StackBoundary.Frame} {result : StackBoundary.SendResult}
    {sg4 : Option U32} {sg6 : Option U128}
    (hStep : IpEvolvedStep c₀ g4 g6 before
      (.routed (.send4 now clock request (.sent hop wire) frames result) lookupNow sg4 sg6) after) :
    let cfg := hostConfigWithStatic (before.hostConfig c₀ g4 g6) sg4 sg6
    FirstHop cfg before.q.paths (sendKey request) hop ∧
      CacheAfterSend cfg before.q.paths (sendKey request) hop after.q.paths := by
  obtain ⟨_, _, _, _, afterState, step, rfl⟩ := hStep
  obtain ⟨paths, facts⟩ := Whole.step_send4_facts step
  obtain ⟨_, _, datagram, sent, _⟩ := facts.send
  have hAfter : afterState.paths = paths := by rw [facts.state_eq]
  exact ⟨sent.2.1, hAfter ▸ sent.2.2.1⟩

/-- The outgoing IPv4 path of a routed send must satisfy both the cache entry
policy and any existing active Redirect for that key. -/
theorem routed_send4_paths_require_allowed_cache
    {c₀ c : Config} {g4 : List U32} {g6 : List U128}
    {before after : IpEvolvedState} {now clock lookupNow : Nat}
    {request : Send} {hop : List UInt8} {wire : List Ipv4Datagram}
    {frames : List StackBoundary.Frame} {result : StackBoundary.SendResult}
    {sg4 : Option U32} {sg6 : Option U128} {redir : Option (U32 × U32 × U8 × U32)}
    (hIpv4 : request.ipv6 = false)
    (hRemote : direct (hostConfigWithStatic (before.hostConfig c₀ g4 g6) sg4 sg6)
      request.ipv6 request.source request.destination = false)
    (hStep : IpEvolvedStep c₀ g4 g6 before
      (.routed (.send4 now clock request (.sent hop wire) frames result) lookupNow sg4 sg6) after)
    (hPaths : PathsInv c redir after.q.paths) :
    Ipv4CacheEntryAllowed c redir (sendKey request) hop :=
  pathsInv_ipv4_cache_entry hPaths hIpv4 ((routed_send4_firstHop_and_cache hStep).2.2.2.2.2 hRemote)

/-- An existing IPv4 cache entry fixes the first hop used by the current
routed send rule, even when the step uses a different router list. -/
theorem routed_send4_cached_requires_cached_gateway
    {c₀ c : Config} {g4 : List U32} {g6 : List U128}
    {before after : IpEvolvedState} {now clock lookupNow : Nat}
    {request : Send} {hop : List UInt8} {wire : List Ipv4Datagram}
    {frames : List StackBoundary.Frame} {result : StackBoundary.SendResult}
    {sg4 : Option U32} {sg6 : Option U128} {redir : Option (U32 × U32 × U8 × U32)}
    {entry : RouteEntry}
    (hPaths : PathsInv c redir before.q.paths)
    (hRemote : direct (hostConfigWithStatic (before.hostConfig c₀ g4 g6) sg4 sg6)
      request.ipv6 request.source request.destination = false)
    (hFound : before.q.paths.route (sendKey request) = some entry)
    (hStep : IpEvolvedStep c₀ g4 g6 before
      (.routed (.send4 now clock request (.sent hop wire) frames result) lookupNow sg4 sg6) after) :
    hop = entry.gateway :=
  ipv4_firstHop_eq_cached_of_paths hPaths hRemote hFound (routed_send4_firstHop_and_cache hStep).1

#print axioms Ipv4CacheEntryAllowed
#print axioms ipv4_cacheAfterSend_preserves_paths_iff
#print axioms ipv4_firstHop_eq_cached_of_paths
#print axioms routed_send4_paths_require_allowed_cache
#print axioms routed_send4_cached_requires_cached_gateway

end StackGlue.Poll
