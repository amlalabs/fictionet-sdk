import StackProofs.Top.Glue.PollUdpColdWildcardManyPublicIngress
import StackProofs.Top.Glue.PollUdpColdWildcardPublicIngressFrame
import StackProofs.Top.Glue.PollUdpColdWildcardPublicIngressIp
import StackProofs.Top.Glue.PollReceiveUpperEffects
import StackProofs.Top.Glue.PollUdpColdWildcardManyIngressLowerFrame
import StackProofs.Top.Glue.PollUdpColdWildcardManyOwingIngress
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressLoop
import StackProofs.Top.Glue.PollPublicEmptyRoutesClosedUdpCount

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open fictionet_interface_datagrams
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open FictionetSpec.Ip.Host IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {E : Type} {linkBase : StackDriven.LinkState} {mtu : U32}
variable {ipCfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
variable {g4 : List U32} {g6 : List U128} {six : Whole.Six} {ctor : Whole.State → Prop}

/-- The reached lower-layer state, including the clock admission for the
next frame of this exact native receive loop. -/
structure ColdWildcardIngressLower (pack : LinkBundlePack linkBase mtu E)
    (ipCfg : fictionet_layer_ip.Config) (e4 : List fictionet_layer_ip.Cidr4)
    (g4 : List U32) (g6 : List U128) (six : Whole.Six) (ctor : Whole.State → Prop)
    (stack : Stack R MB) (linkLog : List E) (linkHistory : List PollLinkEv)
    (ipLog : List IpNativeRoutedEv) (ipHistory : List IpEv) : Prop where
  link : pack.Rel₁ stack.link linkLog linkHistory
  ip : IpNativeUnifiedRel ipCfg e4 g4 g6 six ctor stack.ip ipLog ipHistory
  clock : stack.ip.host.now.val ≤ callTime stack.last_now

/-- Fold the exact native receive loop over a per-frame lower and socket step. -/
theorem indexed_receive_frames_of_deliver
    {Rel : Socks → List RetainedUdpEvent → List UdpPullHistoryItem → Prop}
    {Lower : Stack R MB → List E → List PollLinkEv → List IpNativeRoutedEv → List IpEv → Prop}
    (deliver : ∀ {start final : Stack R MB} {before after : Socks} {frame : Slice U8}
      {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
      {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem},
      Lower start ll lh il ih → Rel before l h →
      Stack.deliver_frame (socketUpper tcp udp) start before frame = ok (final, after) →
      ∃ le lhe ie ihe es hs, Lower final (ll ++ le) (lh ++ lhe) (il ++ ie) (ih ++ ihe) ∧
        Rel after (l ++ es) (h ++ hs))
    {isIp acquiring : Bool} {driver : device.Device D}
    {start final : iface.InterfaceOf R MB} {tick : time.Instant} {d d' : D}
    {before after : Socks} {received : Bool}
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    (medium : acquiring = false → (isIp = true → start.stack.link.medium = .Ip) ∧
      (isIp = false → start.stack.link.medium = .Ethernet))
    (lower : Lower start.stack ll lh il ih)
    (udpLive : Rel before l h)
    (run : iface.ingress.InterfaceOf.receive_frames isIp acquiring driver tcp udp start tick d before =
      ok (received, final, d', after)) :
    ∃ frames le lhe ie ihe es hs, RxDeviceTrace driver tick d frames d' ∧ received = !frames.isEmpty ∧
      Lower final.stack
        (ll ++ le) (lh ++ lhe) (il ++ ie) (ih ++ ihe) ∧
      Rel after (l ++ es) (h ++ hs) := by
  have native := (receive_frames_loop_iff isIp acquiring driver tcp udp tick start d before false _).mp run
  obtain ⟨frames, trace, flag⟩ := receive_loop_run_rx_trace native
  have fold : ∀ {s : iface.InterfaceOf R MB} {dev : D} {ss : Socks} {seen : Bool}
      {result : Bool × iface.InterfaceOf R MB × D × Socks}
      {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
      {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem},
      ReceiveLoopRun isIp acquiring driver tcp udp tick s dev ss seen result →
      (acquiring = false → (isIp = true → s.stack.link.medium = .Ip) ∧
        (isIp = false → s.stack.link.medium = .Ethernet)) →
      Lower s.stack ll lh il ih →
      Rel ss l h →
      ∃ le lhe ie ihe es hs, Lower result.2.1.stack
          (ll ++ le) (lh ++ lhe) (il ++ ie) (ih ++ ihe) ∧
        Rel result.2.2.2 (l ++ es) (h ++ hs) := by
    intro s dev ss seen result ll lh il ih l h native
    induction native generalizing ll lh il ih l h with
    | stop _ =>
      intro _ lower udpLive
      exact ⟨[], [], [], [], [], [], by simpa using lower, by simpa using udpLive⟩
    | @step state reached _ _ _ socks _ _ frame _ _ delivered _ _ next =>
      intro medium lower udpLive
      rw [deliver_branch_eq isIp acquiring tcp udp state.stack socks frame medium] at delivered
      have sameMedium := (deliver_frame_keeps_fields (socketUpper tcp udp) delivered).2.2
      obtain ⟨le, lhe, ie, ihe, es, hs, advanced, handled⟩ :=
        deliver lower udpLive delivered
      obtain ⟨le', lhe', ie', ihe', es', hs', lower', udpLive'⟩ := next
        (fun inactive => ⟨fun bare => sameMedium.trans ((medium inactive).1 bare),
          fun eth => sameMedium.trans ((medium inactive).2 eth)⟩) advanced handled
      refine ⟨le ++ le', lhe ++ lhe', ie ++ ie', ihe ++ ihe', es ++ es', hs ++ hs', ?_, ?_⟩
      · simpa only [List.append_assoc] using lower'
      · simpa only [List.append_assoc] using udpLive'
  obtain ⟨le, lhe, ie, ihe, es, hs, lower', udpLive'⟩ := fold native medium lower udpLive
  exact ⟨frames, le, lhe, ie, ihe, es, hs, trace, by simpa using flag, lower', udpLive'⟩

private theorem udp_ingress_receive_frames
    {Rel : Socks → List RetainedUdpEvent → List UdpPullHistoryItem → Prop}
    (actions : SocketUdpIngress tcp udp Rel)
    (pack : LinkBundlePack linkBase mtu E)
    (hands : HandsOff (fun link h => ∃ l, pack.Rel₁ link l h)
      (evidenceOk (some (linkSixNoticeMtuOk mtu))))
    (ipMtu : ipCfg.mtu.val = mtu.val)
    (followLower : ∀ {start final : Stack R MB} {before after : Socks} {frame : Slice U8}
      {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv},
      ColdWildcardIngressLower pack ipCfg e4 g4 g6 six ctor start ll lh il ih →
      Stack.deliver_frame (socketUpper tcp udp) start before frame = ok (final, after) →
      ∃ le lhe ie ihe, ColdWildcardIngressLower pack ipCfg e4 g4 g6 six ctor
        final (ll ++ le) (lh ++ lhe) (il ++ ie) (ih ++ ihe))
    {isIp acquiring : Bool} {driver : device.Device D}
    {start final : iface.InterfaceOf R MB} {tick : time.Instant} {d d' : D}
    {before after : Socks} {received : Bool}
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    (medium : acquiring = false → (isIp = true → start.stack.link.medium = .Ip) ∧
      (isIp = false → start.stack.link.medium = .Ethernet))
    (lower : ColdWildcardIngressLower pack ipCfg e4 g4 g6 six ctor start.stack ll lh il ih)
    (udpLive : Rel before l h)
    (run : iface.ingress.InterfaceOf.receive_frames isIp acquiring driver tcp udp start tick d before =
      ok (received, final, d', after)) :
    ∃ frames le lhe ie ihe es hs, RxDeviceTrace driver tick d frames d' ∧ received = !frames.isEmpty ∧
      ColdWildcardIngressLower pack ipCfg e4 g4 g6 six ctor final.stack
        (ll ++ le) (lh ++ lhe) (il ++ ie) (ih ++ ihe) ∧
      Rel after (l ++ es) (h ++ hs) :=
  indexed_receive_frames_of_deliver (fun lower udpLive delivered => by
    obtain ⟨le, lhe, ie, ihe, advanced⟩ := followLower lower delivered
    obtain ⟨es, hs, handled⟩ := udp_ingress_deliver_configured_frame tcp udp actions
      pack hands lower.link lower.ip ipMtu lower.clock udpLive delivered
    exact ⟨le, lhe, ie, ihe, es, hs, advanced, handled⟩) medium lower udpLive run

/-- Follow the literal finite public receive call. The per-frame lower
simulation feeds the next frame, and the indexed UDP arrival theorem reads
the actual packet and transport callbacks from that same native delivery. -/
theorem coldWildcardMany_receive_frames_of_run
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {cfg : Cfg} {facts : Udp.Host.Facts} {n : Usize}
    (layerFacts : LayerFactsOf cfg facts)
    (pack : LinkBundlePack linkBase mtu E)
    (hands : HandsOff (fun link h => ∃ l, pack.Rel₁ link l h)
      (evidenceOk (some (linkSixNoticeMtuOk mtu))))
    (ipMtu : ipCfg.mtu.val = mtu.val)
    (followLower : ∀ {start final : Stack R MB} {before after : Socks} {frame : Slice U8}
      {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv},
      ColdWildcardIngressLower pack ipCfg e4 g4 g6 six ctor start ll lh il ih →
      Stack.deliver_frame (socketUpper tcp udp) start before frame = ok (final, after) →
      ∃ le lhe ie ihe, ColdWildcardIngressLower pack ipCfg e4 g4 g6 six ctor
        final (ll ++ le) (lh ++ lhe) (il ++ ie) (ih ++ ihe))
    {isIp acquiring : Bool} {driver : device.Device D}
    {start final : iface.InterfaceOf R MB} {tick : time.Instant} {d d' : D}
    {before after : Socks} {received : Bool}
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {tracked : List ColdWildcardTracked} {wcLog : List ColdWildcardEvent}
    {refusal : Option (ColdWildcardOccurrence × SendRefusal)}
    (medium : acquiring = false → (isIp = true → start.stack.link.medium = .Ip) ∧
      (isIp = false → start.stack.link.medium = .Ethernet))
    (lower : ColdWildcardIngressLower pack ipCfg e4 g4 g6 six ctor start.stack ll lh il ih)
    (udpLive : ColdWildcardManyRel udp.fictionet_layer_udpmemoryMemoryInst cfg facts n
      before.udp.udp l h tracked refusal wcLog)
    (run : iface.ingress.InterfaceOf.receive_frames isIp acquiring driver tcp udp start tick d before =
      ok (received, final, d', after)) :
    ∃ frames le lhe ie ihe es hs, RxDeviceTrace driver tick d frames d' ∧ received = !frames.isEmpty ∧
      ColdWildcardIngressLower pack ipCfg e4 g4 g6 six ctor final.stack
        (ll ++ le) (lh ++ lhe) (il ++ ie) (ih ++ ihe) ∧
      ColdWildcardManyRel udp.fictionet_layer_udpmemoryMemoryInst cfg facts n after.udp.udp
        (l ++ es) (h ++ hs) tracked refusal wcLog :=
  udp_ingress_receive_frames (coldWildcardMany_socketUdpIngress tcp udp storage entries layerFacts)
    pack hands ipMtu followLower medium lower udpLive run

/-- Exact paired Link, IP and UDP histories of the native receive call.
The same actual delivered frames supply the next lower-layer relations and
socket callbacks. Both indexed UDP stages retain their original trackers. -/
theorem coldWildcardMany_public_receive_of_run
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {cfg : Cfg} {facts : Udp.Host.Facts} {n : Usize}
    (layerFacts : LayerFactsOf cfg facts)
    (pack : LinkBundlePack linkBase mtu E)
    (hands : HandsOff (fun link h => ∃ l, pack.Rel₁ link l h)
      (evidenceOk (some (linkSixNoticeMtuOk mtu))))
    (ipMtu : ipCfg.mtu.val = mtu.val)
    {isIp acquiring : Bool} {driver : device.Device D}
    {start final : iface.InterfaceOf R MB} {tick : time.Instant} {d d' : D}
    {before after : Socks} {received : Bool}
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    {history : ColdWildcardEgressHistory}
    (medium : acquiring = false → (isIp = true → start.stack.link.medium = .Ip) ∧
      (isIp = false → start.stack.link.medium = .Ethernet))
    (lower : ColdWildcardIngressLower pack ipCfg e4 g4 g6 six ctor start.stack ll lh il ih)
    (udpLive : history.At udp cfg facts n before)
    (run : iface.ingress.InterfaceOf.receive_frames isIp acquiring driver tcp udp start tick d before =
      ok (received, final, d', after)) :
    ∃ frames le lhe ie ihe es hs, RxDeviceTrace driver tick d frames d' ∧ received = !frames.isEmpty ∧
      ColdWildcardIngressLower pack ipCfg e4 g4 g6 six ctor final.stack
        (ll ++ le) (lh ++ lhe) (il ++ ie) (ih ++ ihe) ∧
      ({history with events := history.events.append ⟨es, hs, []⟩} : ColdWildcardEgressHistory).At
        udp cfg facts n after := by
  have ready :
      ∀ {s s' : Stack R MB} {ss ss' : Socks} {frame : Slice U8}
        {ll' : List E} {lh' : List PollLinkEv} {il' : List IpNativeRoutedEv} {ih' : List IpEv},
      ColdWildcardIngressLower pack ipCfg e4 g4 g6 six ctor s ll' lh' il' ih' →
      Stack.deliver_frame (socketUpper tcp udp) s ss frame = ok (s', ss') →
      ∃ le lhe ie ihe, ColdWildcardIngressLower pack ipCfg e4 g4 g6 six ctor
        s' (ll' ++ le) (lh' ++ lhe) (il' ++ ie) (ih' ++ ihe) := by
    intro _ _ _ _ _ _ _ _ _ lower run
    obtain ⟨le, lhe, ie, ihe, actual⟩ :=
      coldWildcardMany_ingress_lower_of_run tcp udp pack hands lower.link lower.ip ipMtu lower.clock run
    exact ⟨le, lhe, ie, ihe, actual.link, actual.ip, actual.clock⟩
  obtain ⟨count, stage⟩ := udpLive
  have named := (receive_frames_keeps_udp_count entries medium run).trans count
  rcases stage with normal | owing
  · obtain ⟨frames, le, lhe, ie, ihe, es, hs, trace, flag, stack, result⟩ :=
      udp_ingress_receive_frames (coldWildcardMany_socketUdpIngress tcp udp storage entries layerFacts)
        pack hands ipMtu ready medium lower normal run
    refine ⟨frames, le, lhe, ie, ihe, es, hs, trace, flag, stack, named, Or.inl ?_⟩
    simpa only [ColdWildcardEgressEvents.append, List.append_nil] using result
  · obtain ⟨frames, le, lhe, ie, ihe, es, hs, trace, flag, stack, result⟩ :=
      udp_ingress_receive_frames (coldWildcardManyOwing_socketUdpIngress tcp udp storage entries layerFacts)
        pack hands ipMtu ready medium lower owing run
    exact ⟨frames, le, lhe, ie, ihe, es, hs, trace, flag, stack, named, Or.inr result⟩

#print axioms coldWildcardMany_receive_frames_of_run
#print axioms coldWildcardMany_public_receive_of_run

end StackGlue.Poll
