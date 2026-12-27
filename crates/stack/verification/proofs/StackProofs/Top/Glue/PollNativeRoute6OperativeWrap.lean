import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedSpec
import IpLayer.Lemmas.SpecFields.StepSend
import StackProofs.Top.Glue.PollAnyIpSend6Header
import StackProofs.Top.Glue.PollNativeStaticRoutes6Clean
import StackProofs.Top.Glue.PollNativeStaticRoute6Replay
import StackProofs.Top.Glue.PollStaticRouteUnsentReplay

/-! The step `IpEvolvedEv.routedWrap6`, an IPv6 datagram sent by a static route, and that it changes no cached route. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

section NativeRoute6OperativeWrap

variable {R MB : Usize}

/-! ### Step constructors and persistence laws for `.routedWrap6` -/

/-- Construct `IpEvolvedStep` on `.routedWrap6` directly from
`StaticRouteSendReplay` and the longest-prefix IPv6 static-route witness. -/
theorem ipEvolvedStep_routedWrap6_of_replay
    {c₀ : Config}
    {st : IpEvolvedState} {now : Nat} {req : Send} {fr : StackBoundary.Frame}
    {address : TakenAddress} {sg6 : Option U128} {redir : Option (U32 × U32 × U8 × U32)} {q' : Whole.State}
    (taking : ∃ at_ : U64, at_.val = st.q.aged ∧ st.Taking c₀ at_ address none)
    (longest : LongestPrefixRoute6 (st.routes6.map toSpecRoute6) (addr6 req.destination)
      st.q.aged (sg6.map UScalar.bv))
    (replay : StaticRouteSendReplay (hostConfigTaking (hostConfigWithStatic (st.hostConfig c₀) none sg6) address)
      st.q redir true (.send6 now req [fr] .sent) q') :
    IpEvolvedStep c₀ st
      (.routedWrap6 (.send6 now req [fr] .sent) st.q.aged address sg6)
      { st with q := q' } := by
  refine ⟨now, req, fr, q', rfl, rfl, taking, longest, ?_, rfl⟩
  rw [routedWrap6PathView_eq_staticRoutePathView st.q.paths redir]
  exact replay

/-- Every `.routedWrap6` step restores the persistent route list verbatim. -/
theorem ipEvolvedStep_routedWrap6_preserves_routes
    {c₀ : Config}
    {st st' : IpEvolvedState} {ev : Whole.Ev} {lookupNow : Nat} {address : TakenAddress} {sg6 : Option U128}
    (step : IpEvolvedStep c₀ st (.routedWrap6 ev lookupNow address sg6) st') :
    st'.q.paths.routes = st.q.paths.routes := by
  obtain ⟨_, _, _, _, _, _, _, _, ⟨_, _, rfl⟩, rfl⟩ := step
  rfl

/-- Every `.routedWrap6` step preserves persistent route lookup at every key:
if no persistent entry existed before `wrap`, none exists afterward. -/
theorem ipEvolvedStep_routedWrap6_preserves_route_lookup
    {c₀ : Config}
    {st st' : IpEvolvedState} {ev : Whole.Ev} {lookupNow : Nat} {address : TakenAddress} {sg6 : Option U128}
    (step : IpEvolvedStep c₀ st (.routedWrap6 ev lookupNow address sg6) st')
    (k : PathKey) :
    st'.q.paths.route k = st.q.paths.route k := by
  unfold HostPaths.route
  rw [ipEvolvedStep_routedWrap6_preserves_routes step]

/-! ### Operative IPv6 static-route wrap on `IpNativeEvolvedAt` -/

/-! ### Off-link static IPv6 witness separating `.routedWrap6` from `.routed` -/

/-! ### Operative IPv6 `headerRefusal` under `IpNativeStaticRoutes6Clean` -/

end NativeRoute6OperativeWrap

#print axioms ipEvolvedStep_routedWrap6_of_replay
#print axioms ipEvolvedStep_routedWrap6_preserves_routes
#print axioms ipEvolvedStep_routedWrap6_preserves_route_lookup
end StackGlue.Poll
