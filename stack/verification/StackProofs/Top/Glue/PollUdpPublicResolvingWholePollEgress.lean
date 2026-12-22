import StackProofs.Top.Glue.PollUdpPublicResolvingWholePollTrace
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingResumeDevice
import StackProofs.Top.Glue.PollUdpPublicResolvingTurn

/-! # The egress of a public poll, from the stage before it to the public return -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls
open FictionetSpec.Ip.Host IpLayerTop StackEffect.StorageSliceVec
open LinkLayerForm

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Trace" => PublicResolvingPollTrace R MB D TM UM TE UE B G C O U P Rows Addr LinkConfigEv
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {tcp : sockets.TcpMemory TM TE B G C O} {driver : device.Device D}

/-- The laws of the resolving egress loop from the physical turn laws, for the
same weak condition `live`, the same `turnReady`, and the same native calls. A
round starts from both and gives `turnReady` back only when the scheduler goes on. -/
def TwoConditionEgressLaws (driver : device.Device D) (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize)
    (Round : EgressRoundKind R MB D TM UM TE UE B G C O U P Rows Addr)
    (Pull : EgressPullKind R MB D TM UM TE UE B G C O U P Rows Addr) : Prop :=
  ∀ {now : time.Instant} {isIp udpEmpty : Bool} {live : State → List PollLinkEv → Prop}
    {turnReady : Stack R MB → List PollLinkEv → Prop},
    EgressNativeLinkDeviceTurnLaws driver now tcp udp isIp live turnReady →
    ∀ (origin : State) (links : List PollLinkEv),
      ColdWildcardResolvingResumeLaws driver now tcp udp isIp udpEmpty c₀ facts₀ n
        (fun s => EgressLinkDeviceReached driver now live origin s links)
        (fun s => EgressLinkDeviceReached driver now (fun s h => live s h ∧ turnReady s.ifaceState.stack h) origin s
          links)
        (Round now isIp udpEmpty live turnReady origin links) (Pull now isIp udpEmpty live turnReady origin links)

/-- The medium of the Link relation is the one of the stack, staged or not. -/
theorem ColdWildcardLowerAt.configured_medium {linkBase : StackDriven.LinkState} {mtu : U32}
    {pack : LinkBundlePack linkBase mtu LinkConfigEv} {laws : LinkStagedClockLaws R MB pack.Rel₁}
    {linkCfg : _root_.Link.Calls.Config} {medium : fictionet_layer_link.Medium}
    (rel : pack.Rel₁ = configuredLinkRelForMedium linkCfg mtu medium)
    {ipCfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
    {g4 : List U32} {g6 : List U128} {six : StartSix} {ctor : Whole.State → Prop}
    {stack : Stack R MB} {target : U64} {ll : List LinkConfigEv} {lh : List PollLinkEv}
    {il : List IpNativeRoutedEv} {ih : List IpEv}
    (lower : ColdWildcardLowerAt pack laws ipCfg e4 g4 g6 six ctor stack target ll lh il ih) :
    stack.link.medium = medium := by
  rcases lower with staged | aligned
  · have media {link log history} (related : pack.Rel₁ link log history) : link.medium = medium := by
      rw [rel] at related
      exact (configuredLinkRelForMedium_media related).1
    exact (laws.atTarget_fields staged.link).1.symm.trans (media (laws.at_target staged.link))
  · have link := aligned.link
    rw [rel] at link
    exact (configuredLinkRelForMedium_media link).1

/-- The literal `finishPoll` at the input of a poll that reached egress. `t` keeps
every field of the calls before egress. -/
theorem public_resolving_poll_sent
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    {linkBase : StackDriven.LinkState} {mtu : U32}
    {ipCfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
    {g4 : List U32} {g6 : List U128} {six : StartSix} {ctor : Whole.State → Prop}
    (pack : LinkBundlePack linkBase mtu LinkConfigEv) (laws : LinkStagedClockLaws R MB pack.Rel₁)
    {linkCfg : _root_.Link.Calls.Config} {medium : fictionet_layer_link.Medium}
    (rel : pack.Rel₁ = configuredLinkRelForMedium linkCfg mtu medium)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} (layerFacts : LayerFactsOf c₀ facts₀)
    {Round : EgressRoundKind R MB D TM UM TE UE B G C O U P Rows Addr}
    {Pull : EgressPullKind R MB D TM UM TE UE B G C O U P Rows Addr}
    (rounds : TwoConditionEgressLaws driver tcp udp c₀ facts₀ n Round Pull)
    {finish : State} {answer : iface.PollResult}
    {ll : List LinkConfigEv} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv} {entered : Trace}
    (selected : entered.input.isIp = isIpMediumBool entered.input.state.ifaceState.stack.link.medium)
    (stage : PublicResolvingStage udp pack laws ipCfg e4 g4 g6 six ctor c₀ facts₀ n entered.entry entered.target
      (ll ++ entered.linkLog) (lh ++ entered.linkEvents) (il ++ entered.ipLog) (ih ++ entered.ipEvents)
      entered.input.state)
    (returned : finishPoll driver tcp udp entered.input = ok (answer, finish.toTuple)) :
    ∃ mid last tcpIdle calls changed swept sent endTarget linkLog linkEvents ipLog ipEvents,
      PublicResolvingPollSent driver tcp udp pack laws ipCfg e4 g4 g6 six ctor c₀ facts₀ n Round Pull answer finish
        ll lh il ih
        { entered with
          mid, last, tcpIdle, calls, changed, swept, sent, endTarget
          sentLinkLog := linkLog, sentLinkEvents := linkEvents, sentIpLog := ipLog, sentIpEvents := ipEvents } := by
  have physical := rounds (udpEmpty := entered.input.udpEmpty)
    (public_resolving_native_link_device_calls_of_configured_link (driver := driver) (now := entered.input.now)
      (tcp := tcp) (n := n) (ipCfg := ipCfg) (e4 := e4) (g4 := g4) (g6 := g6) (six := six) (ctor := ctor)
      (history := entered.entry) (il := il ++ entered.ipLog) (ih := ih ++ entered.ipEvents)
      (linkLog := ll ++ entered.linkLog) pack laws rel
      (selected.trans (congrArg isIpMediumBool (stage.lower.configured_medium rel))) storage layerFacts)
    entered.input.state (lh ++ entered.linkEvents)
  have startLive : entered.Live udp pack laws ipCfg e4 g4 g6 six ctor c₀ facts₀ n ll il ih entered.input.state
      (lh ++ entered.linkEvents) :=
    ⟨⟨entered.target, [], [], [], by simpa only [List.append_nil] using stage.lower⟩, stage.ready, stage.sources,
      ColdWildcardResolvingHistory.reaches_self stage.sockets⟩
  obtain ⟨mid, changed, swept, tcpIdle, calls, last, linkEvents, sent, loop, queues, callsRan, sweep, sweptTcp,
    answered, back, outLive, device, atOut, _⟩ :=
    coldWildcardResolving_finish_frame_cycle_link_device_calls physical returned startLive stage.sockets
  obtain ⟨endTarget, linkLog, ipLog, ipEvents, lower⟩ := outLive.lower
  exact ⟨mid, last, tcpIdle, calls, changed, swept, sent, endTarget, linkLog, linkEvents, ipLog, ipEvents, {
    loop, queues, calls := callsRan, sweep, sweptTcp, answered, returned := back, device
    stage := ⟨atOut, lower, outLive.sources, outLive.ready⟩ }⟩

#print axioms ColdWildcardLowerAt.configured_medium
#print axioms public_resolving_poll_sent

end StackGlue.Poll
