import StackProofs.Top.Glue.PollEntryIpNativeHeaderRedirectEvict

/-! The step of `.routedWrap4`: its constructors from a static-route send replay, with the source
of the send among the host's own when it is only taken in, and what it keeps. It keeps the route
of the send's own path and every path field but the routes, and clears the Redirect it evicts. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams
open IpLayerWire IpLayerHost IpLayerSend IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host Machines

set_option autoImplicit false

namespace StackGlue.Poll

theorem routedWrap4PathView_eq_staticRoutePathView
    (st : HostPaths) (redir : Option (U32 × U32 × U8 × U32)) :
    routedWrap4PathView st redir = staticRoutePathView st redir false := rfl

theorem routedWrap4EvictedRoutes_eq_redirectEvictedPaths
    (st : HostPaths) (rs rd : U32) (rt : U8) :
    routedWrap4EvictedRoutes st rs rd rt = (redirectEvictedPaths st rs rd rt).routes := rfl

/-- Construct `IpNativeEvolvedStep` on `.routedWrap4` (unchanged Redirect branch)
directly from `StaticRouteSendReplay` and the pre-state Redirect binding. -/
theorem ipNativeEvolvedStep_routedWrap4_of_replay
    {c₀ : Config}
    {st : IpEvolvedState} {now clock : Nat} {req : Send}
    {hop : List UInt8} {dg : Ipv4Datagram} {fr : StackBoundary.Frame}
    {address : TakenAddress} {sg4 : Option U32} {redirBefore : Option (U32 × U32 × U8 × U32)}
    {q' : Whole.State}
    (taking : ∃ at_ : U64, at_.val = st.q.aged ∧ st.Taking c₀ at_ address none)
    (longest : LongestPrefixRoute4 (st.routes4.map toSpecRoute4) (addr4 req.destination)
      st.q.aged (sg4.map UScalar.bv))
    (redirBound : ∀ rs rd rt rg, redirBefore = some (rs, rd, rt, rg) →
      st.q.paths.route (redirectPathKey rs rd rt) =
        some ⟨redirectPathKey rs rd rt, natBytes 4 rg.val⟩)
    (replay : StaticRouteSendReplay
      (hostConfigTaking (hostConfigWithStatic (st.hostConfig c₀) sg4 none) address)
      st.q redirBefore false (.send4 now clock req (.sent hop [dg]) [fr] .sent) q') :
    IpNativeEvolvedStep c₀ st
      (.routedWrap4 (.send4 now clock req (.sent hop [dg]) [fr] .sent) st.q.aged address sg4 redirBefore false)
      { st with q := q' } :=
  ⟨now, clock, req, hop, dg, fr, q', rfl, rfl, taking, longest, redirBound, Or.inl ⟨rfl, replay, rfl⟩⟩

/-- Construct `IpNativeEvolvedStep` on `.routedWrap4` (Redirect-eviction branch)
directly from `StaticRouteSendReplayEvict` and the pre-state Redirect binding. -/
theorem ipNativeEvolvedStep_routedWrap4_of_replay_evict
    {c₀ : Config}
    {st : IpEvolvedState} {now clock : Nat} {req : Send}
    {hop : List UInt8} {dg : Ipv4Datagram} {fr : StackBoundary.Frame}
    {address : TakenAddress} {sg4 : Option U32} {rs rd : U32} {rt : U8} {rg : U32}
    {q' : Whole.State}
    (taking : ∃ at_ : U64, at_.val = st.q.aged ∧ st.Taking c₀ at_ address none)
    (longest : LongestPrefixRoute4 (st.routes4.map toSpecRoute4) (addr4 req.destination)
      st.q.aged (sg4.map UScalar.bv))
    (redirBound : st.q.paths.route (redirectPathKey rs rd rt) =
      some ⟨redirectPathKey rs rd rt, natBytes 4 rg.val⟩)
    (quiet : st.q.owed = [])
    (replay : StaticRouteSendReplayEvict
      (hostConfigTaking (hostConfigWithStatic (st.hostConfig c₀) sg4 none) address)
      st.q rs rd rt rg (.send4 now clock req (.sent hop [dg]) [fr] .sent) q')
    (evicted : q'.paths.route (redirectPathKey rs rd rt) = none)
    (sendKept : q'.paths.route (sendKey req) = st.q.paths.route (sendKey req)) :
    IpNativeEvolvedStep c₀ st
      (.routedWrap4 (.send4 now clock req (.sent hop [dg]) [fr] .sent) st.q.aged address sg4
        (some (rs, rd, rt, rg)) true)
      { st with q := q' } := by
  refine ⟨now, clock, req, hop, dg, fr, q', rfl, rfl, taking, longest, ?_,
    Or.inr ⟨rfl, rs, rd, rt, rg, rfl, quiet, replay, evicted, sendKept, rfl⟩⟩
  intro rs' rd' rt' rg' hsome
  have heq := Option.some.inj hsome
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
  exact redirBound

/-- Every `.routedWrap4` step preserves the persistent route lookup at `sendKey req`:
if no persistent entry existed before `wrap`, none exists afterward. -/
theorem ipNativeEvolvedStep_routedWrap4_preserves_sendKey
    {c₀ : Config}
    {st st' : IpEvolvedState} {now clock : Nat} {req : Send}
    {hop : List UInt8} {dg : Ipv4Datagram} {fr : StackBoundary.Frame}
    {lookupNow : Nat} {address : TakenAddress} {sg4 : Option U32}
    {redirBefore : Option (U32 × U32 × U8 × U32)} {evicted : Bool}
    (step : IpNativeEvolvedStep c₀ st
      (.routedWrap4 (.send4 now clock req (.sent hop [dg]) [fr] .sent) lookupNow address sg4 redirBefore evicted)
      st') :
    st'.q.paths.route (sendKey req) = st.q.paths.route (sendKey req) := by
  obtain ⟨_, _, req', _, _, _, _, hev, _, _, _, _, branch⟩ := step
  injection hev with _ _ hreq _ _ _
  subst hreq
  rcases branch with ⟨_, ⟨_, _, rfl⟩, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, hkept, rfl⟩
  · rfl
  · exact hkept

/-- Every Redirect-evicting `.routedWrap4` step clears the full-key Redirect entry
from the persistent route list. -/
theorem ipNativeEvolvedStep_routedWrap4_evict_clears_redirect
    {c₀ : Config}
    {st st' : IpEvolvedState} {ev : Whole.Ev} {lookupNow : Nat} {address : TakenAddress} {sg4 : Option U32}
    {redirBefore : Option (U32 × U32 × U8 × U32)}
    (step : IpNativeEvolvedStep c₀ st
      (.routedWrap4 ev lookupNow address sg4 redirBefore true) st') :
    ∃ rs rd rt rg,
      redirBefore = some (rs, rd, rt, rg) ∧
      st.q.paths.route (redirectPathKey rs rd rt) =
        some ⟨redirectPathKey rs rd rt, natBytes 4 rg.val⟩ ∧
      st'.q.paths.route (redirectPathKey rs rd rt) = none := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hbound, branch⟩ := step
  rcases branch with ⟨bad, _⟩ | ⟨_, rs, rd, rt, rg, hred, _, _, hgone, _, rfl⟩
  · cases bad
  · exact ⟨rs, rd, rt, rg, hred, hbound rs rd rt rg hred, hgone⟩

/-- Every `.routedWrap4` step preserves all non-route path fields (`paths`, `failed`, `positive`). -/
theorem ipNativeEvolvedStep_routedWrap4_preserves_non_route_paths
    {c₀ : Config}
    {st st' : IpEvolvedState} {ev : Whole.Ev} {lookupNow : Nat} {address : TakenAddress} {sg4 : Option U32}
    {redirBefore : Option (U32 × U32 × U8 × U32)} {evicted : Bool}
    (step : IpNativeEvolvedStep c₀ st
      (.routedWrap4 ev lookupNow address sg4 redirBefore evicted) st') :
    st'.q.paths.paths = st.q.paths.paths ∧
    st'.q.paths.failed = st.q.paths.failed ∧
    st'.q.paths.positive = st.q.paths.positive := by
  obtain ⟨_, _, _, _, _, _, _, rfl, _, _, _, _, branch⟩ := step
  rcases branch with ⟨_, ⟨transient, hst, rfl⟩, rfl⟩ | ⟨_, _, _, _, _, _, _, ⟨transient, hst, rfl⟩, _, _, rfl⟩
  all_goals
    obtain ⟨paths, facts⟩ := Whole.step_send4_facts hst
    obtain ⟨_, _, _, valid, _⟩ := facts.send
    have hcache := valid.2.2.1
    have htp : transient.paths = paths := congrArg Whole.State.paths facts.state_eq
    refine ⟨?_, ?_, ?_⟩
    · show transient.paths.paths = st.q.paths.paths
      rw [htp]; exact hcache.2.2.1
    · show transient.paths.failed = st.q.paths.failed
      rw [htp]; exact hcache.1
    · show transient.paths.positive = st.q.paths.positive
      rw [htp]; exact hcache.2.1

#print axioms routedWrap4PathView_eq_staticRoutePathView
#print axioms routedWrap4EvictedRoutes_eq_redirectEvictedPaths
#print axioms ipNativeEvolvedStep_routedWrap4_of_replay
#print axioms ipNativeEvolvedStep_routedWrap4_of_replay_evict
#print axioms ipNativeEvolvedStep_routedWrap4_preserves_sendKey
#print axioms ipNativeEvolvedStep_routedWrap4_evict_clears_redirect
#print axioms ipNativeEvolvedStep_routedWrap4_preserves_non_route_paths

end StackGlue.Poll
