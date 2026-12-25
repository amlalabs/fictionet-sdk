import StackProofs.Top.Glue.PollEntryIpNativeHeader
import StackProofs.Top.Glue.PollStaticRouteSendReplay

/-! The step of `.routedWrap4`, made from a static-route send replay with the source of the send
among the host's own when it is only taken in. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams
open IpLayerWire IpLayerHost IpLayerSend IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host Machines

set_option autoImplicit false

namespace StackGlue.Poll

theorem routedWrap4PathView_eq_staticRoutePathView
    (st : HostPaths) (redir : Option (U32 × U32 × U8 × U32)) :
    routedWrap4PathView st redir = staticRoutePathView st redir false := rfl

/-- Construct `IpEvolvedStep` on `.routedWrap4`
directly from `StaticRouteSendReplay` and the pre-state Redirect binding. -/
theorem ipEvolvedStep_routedWrap4_of_replay
    {c₀ : Config}
    {st : IpEvolvedState} {now clock : Nat} {req : Send}
    {hop : List UInt8} {dg : Ipv4Datagram} {fr : StackBoundary.Frame}
    {address : TakenAddress} {sg4 : Option U32} {redir : Option (U32 × U32 × U8 × U32)}
    {q' : Whole.State}
    (taking : ∃ at_ : U64, at_.val = st.q.aged ∧ st.Taking c₀ at_ address none)
    (longest : LongestPrefixRoute4 (st.routes4.map toSpecRoute4) (addr4 req.destination)
      st.q.aged (sg4.map UScalar.bv))
    (redirBound : ∀ rs rd rt rg, redir = some (rs, rd, rt, rg) →
      st.q.paths.route (redirectPathKey rs rd rt) =
        some ⟨redirectPathKey rs rd rt, natBytes 4 rg.val⟩)
    (replay : StaticRouteSendReplay4
      (hostConfigTaking (hostConfigWithStatic (st.hostConfig c₀) sg4 none) address)
      st.q redir (.send4 now clock req (.sent hop [dg]) [fr] .sent) q')
    (counted : SentCounted4 (EndpointsProofs.foldKey c₀.ipv4_id_key) q'.sent4) :
    IpEvolvedStep c₀ st
      (.routedWrap4 (.send4 now clock req (.sent hop [dg]) [fr] .sent) st.q.aged address sg4 redir)
      { st with q := q' } :=
  ⟨now, clock, req, hop, dg, fr, q', rfl, rfl, taking, longest, redirBound, by
    obtain ⟨transient, step, rfl⟩ := replay
    exact ⟨transient, .of_any step fun _ => counted, rfl⟩, rfl⟩

#print axioms routedWrap4PathView_eq_staticRoutePathView
#print axioms ipEvolvedStep_routedWrap4_of_replay

end StackGlue.Poll
