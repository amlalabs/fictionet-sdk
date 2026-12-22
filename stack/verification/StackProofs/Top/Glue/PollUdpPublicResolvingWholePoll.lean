import StackProofs.Top.Glue.PollUdpPublicResolvingWholePollEntry
import StackProofs.Top.Glue.PollUdpPublicResolvingWholePollEgress

/-! # One whole public poll from any reached lookups to the next stage -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open FictionetSpec.Ip.Host IpLayerTop
open LinkLayerForm

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Trace" => PublicResolvingPollTrace R MB D TM UM TE UE B G C O U P Rows Addr LinkConfigEv
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {tcp : sockets.TcpMemory TM TE B G C O} {driver : device.Device D}

/-- One native public `poll` from a stage with any lookups: its prefix, its
egress loop and sweep, its return, and the stage it leaves.

`configured` is asked only of the `routes_due` this poll entered. `rounds` gives
the laws of the egress loop from the turn laws, which this theorem supplies for
the medium the interface was made with. -/
theorem public_resolving_whole_poll_of_rounds
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (addresses : UdpAddressesLawful udp)
    {linkBase : StackDriven.LinkState} {mtu : U32}
    {ipCfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
    {g4 : List U32} {g6 : List U128} {six : StartSix} {ctor : Whole.State → Prop}
    (pack : LinkBundlePack linkBase mtu LinkConfigEv) (laws : LinkStagedClockLaws R MB pack.Rel₁)
    {linkCfg : _root_.Link.Calls.Config} {medium : fictionet_layer_link.Medium}
    (rel : pack.Rel₁ = configuredLinkRelForMedium linkCfg mtu medium)
    (hands : HandsOff (fun link h => ∃ l, pack.Rel₁ link l h)
      (evidenceOk (some (linkSixNoticeMtuOk mtu))))
    (ipMtu : ipCfg.mtu.val = mtu.val)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} (layerFacts : LayerFactsOf c₀ facts₀)
    {Round : EgressRoundKind R MB D TM UM TE UE B G C O U P Rows Addr}
    {Pull : EgressPullKind R MB D TM UM TE UE B G C O U P Rows Addr}
    (rounds : TwoConditionEgressLaws driver tcp udp c₀ facts₀ n Round Pull)
    {start finish : State} {history : ColdWildcardResolvingHistory} {target : U64}
    {ll : List LinkConfigEv} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    {timestamp : time.Instant} {answer : iface.PollResult}
    (stage : PublicResolvingStage udp pack laws ipCfg e4 g4 g6 six ctor c₀ facts₀ n history target ll lh il ih start)
    (configured : ∀ {eff : time.Instant} {timed cfg : iface.InterfaceOf R MB},
      iface.InterfaceOf.advance_time start.ifaceState timestamp = ok (eff, timed) → timed.changed = true →
      iface.InterfaceOf.routes_due timed = ok cfg →
      ColdWildcardLowerAt pack laws ipCfg e4 g4 g6 six ctor timed.stack target ll lh il ih →
      StackUdpSourcesValid timed.stack → LowerStackReady timed.stack →
      ColdWildcardConfigured pack laws ipCfg e4 g4 g6 six ctor timed cfg ll lh il ih)
    (poll : iface.InterfaceOf.poll driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, finish.toTuple)) :
    ∃ t : Trace, PublicResolvingWholePoll driver tcp udp pack laws ipCfg e4 g4 g6 six ctor c₀ facts₀ n Round Pull start
      timestamp answer finish history ll lh il ih t := by
  obtain ⟨input, run, finished⟩ : ∃ input, pollBeforeEgress driver tcp udp start timestamp = ok input ∧
      finishPoll driver tcp udp input = ok (answer, finish.toTuple) := by
    obtain ⟨input, mid, changed, swept, before, rest⟩ :=
      (public_poll_run_iff driver tcp udp start finish timestamp answer).mp poll
    exact ⟨input, before, finish_frame_cycle_iff.mpr ⟨mid, changed, swept, rest⟩⟩
  obtain ⟨t, rfl, entered⟩ :=
    public_resolving_poll_entered storage entries addresses pack laws hands ipMtu layerFacts stage configured run
  obtain ⟨mid, last, tcpIdle, calls, changed, swept, sent, endTarget, linkLog, linkEvents, ipLog, ipEvents, done⟩ :=
    public_resolving_poll_sent storage pack laws rel layerFacts rounds entered.medium entered.stage finished
  exact ⟨{ t with
      mid, last, tcpIdle, calls, changed, swept, sent, endTarget
      sentLinkLog := linkLog, sentLinkEvents := linkEvents, sentIpLog := ipLog, sentIpEvents := ipEvents },
    poll, { entered with }, done⟩

#print axioms public_resolving_whole_poll_of_rounds

end StackGlue.Poll
