import StackProofs.Top.Glue.PollUdpPublicResolvingWholePoll
import StackProofs.Top.Glue.PollUdpColdWildcardGuardedRoundReadinessLaws

/-! # One whole public poll with its egress rounds read call by call

The rounds are the ones of `ColdWildcardGuardedRoundReadiness`: each has the turn,
the lower step, the drain and the pull it made, with its reports, its Link events
and its device writes. -/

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

/-- The native round with its two conditions. -/
abbrev guardedEgressRound (driver : device.Device D) (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) :
    EgressRoundKind R MB D TM UM TE UE B G C O U P Rows Addr :=
  fun now isIp udpEmpty live turnReady origin links =>
    ColdWildcardGuardedRoundFrom driver now tcp udp isIp udpEmpty c₀ facts₀ n live turnReady origin links

/-- The native pull before a resume, with the weak condition after it. -/
abbrev guardedEgressPull (driver : device.Device D) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) :
    EgressPullKind R MB D TM UM TE UE B G C O U P Rows Addr :=
  fun now _ _ live _ origin links =>
    ColdWildcardResolvingGuardedReports udp c₀ facts₀ n fun s => EgressLinkDeviceReached driver now live origin s links

variable {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {tcp : sockets.TcpMemory TM TE B G C O} {driver : device.Device D}

theorem twoConditionEgressLaws_guarded {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (sendFacts : facts₀.sendFacts = sendFactsOf c₀) :
    TwoConditionEgressLaws (R := R) (MB := MB) driver tcp udp c₀ facts₀ n
      (guardedEgressRound driver tcp udp c₀ facts₀ n) (guardedEgressPull driver udp c₀ facts₀ n) := by
  intro _ _ _ _ _ turns origin links
  exact .of_turn_laws turns storage sendFacts origin links

/-- One native public `poll` from a stage with any lookups to the next stage. The
only open premise about a call is `configured`, for the `routes_due` this poll
entered. -/
theorem public_resolving_whole_poll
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
    ∃ t : Trace, PublicResolvingWholePoll driver tcp udp pack laws ipCfg e4 g4 g6 six ctor c₀ facts₀ n
      (guardedEgressRound driver tcp udp c₀ facts₀ n) (guardedEgressPull driver udp c₀ facts₀ n) start timestamp answer
      finish history ll lh il ih t := by
  exact public_resolving_whole_poll_of_rounds storage entries addresses pack laws rel hands ipMtu layerFacts
    (twoConditionEgressLaws_guarded storage layerFacts.send_facts) stage configured poll

#print axioms twoConditionEgressLaws_guarded
#print axioms public_resolving_whole_poll

end StackGlue.Poll
