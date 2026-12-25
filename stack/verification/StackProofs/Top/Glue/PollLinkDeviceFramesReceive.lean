import StackProofs.Top.Glue.PollNativeOwedOutputPrefix
import StackProofs.Top.Glue.PollUdpColdWildcardManyStagedReceive

/-! # Exact device RX frames in the reached Link history

A Link frame entry is taken or explicitly offered. In either case the
receive loop releases the actual device frame and appends its entry before
the next reception. Link never returns a held device input.
-/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open fictionet_interface_datagrams
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open FictionetSpec.Ip.Host IpLayerTop
open StackDriven.Prepare (linkTakes)

set_option autoImplicit false

namespace StackGlue.Poll

/-- The frame boundary of Link, in native order: the frames, and each time Link was told
that the device refused one. Internal events and notices carry no device frame. -/
inductive LinkDeviceFrame where
  | received (bytes : List U8)
  | transmitted (bytes : List U8)
  | refused

def linkDeviceFrame (event : PollLinkEv) : Option LinkDeviceFrame :=
  match event with
  | .below frame | .offered frame => some (.received frame.bytes.val)
  | .down (.unit _ frame) => some (.transmitted frame)
  | .unsent _ => some .refused
  | _ => none

def linkDeviceFrames (history : List PollLinkEv) : List LinkDeviceFrame :=
  history.filterMap linkDeviceFrame

@[simp] theorem linkDeviceFrames_append (first next : List PollLinkEv) :
    linkDeviceFrames (first ++ next) = linkDeviceFrames first ++ linkDeviceFrames next :=
  List.filterMap_append

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

theorem LinkFrameCrossed.device_frame {S : Type} {upper : Upper S}
    {start : Stack R MB} {before : S} {frame : Slice U8}
    {linkEvents : List PollLinkEv} {ipEvents : List IpEv}
    (crossed : LinkFrameCrossed upper start before frame linkEvents ipEvents) :
    linkDeviceFrames linkEvents = [.received frame.val] := by
  cases crossed with
  | taken | untaken | refused => rfl
  | @up _ _ refusal _ _ _ =>
    cases refusal <;> rfl

variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {E : Type} {linkBase : StackDriven.LinkState} {mtu : U32}
variable {ipCfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
variable {g4 : List U32} {g6 : List U128} {six : StartSix} {ctor : Whole.State → Prop}

/-- The same finite native receive run both takes/releases the device slices
and appends their exact Link entries. Its frame names and Link suffix are
shared by the conclusion. -/
theorem indexed_receive_link_device_frames_with_ip_delta
    {Rel : Socks → List RetainedUdpEvent → List UdpPullHistoryItem → Prop}
    {Lower : Stack R MB → List E → List PollLinkEv → List IpNativeRoutedEv → List IpEv → Prop}
    {Delta : List IpEv → Prop}
    (emptyDelta : Delta [])
    (appendDelta : ∀ {first next}, Delta first → Delta next → Delta (first ++ next))
    (deliver : ∀ {start final : Stack R MB} {before after : Socks} {frame : Slice U8}
      {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
      {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem},
      Lower start ll lh il ih → Rel before l h →
      Stack.deliver_frame (socketUpper tcp udp) start before frame = ok (final, after) →
      ∃ le lhe ie ihe es hs, Lower final (ll ++ le) (lh ++ lhe) (il ++ ie) (ih ++ ihe) ∧
        Rel after (l ++ es) (h ++ hs) ∧ linkDeviceFrames lhe = [.received frame.val] ∧ Delta ihe)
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
      Lower final.stack (ll ++ le) (lh ++ lhe) (il ++ ie) (ih ++ ihe) ∧
      Rel after (l ++ es) (h ++ hs) ∧
      linkDeviceFrames lhe = frames.map (fun frame => .received frame.val) ∧ Delta ihe := by
  have native := (receive_frames_loop_iff isIp acquiring driver tcp udp tick start d before false _).mp run
  have fold : ∀ {s : iface.InterfaceOf R MB} {dev : D} {ss : Socks} {seen : Bool}
      {result : Bool × iface.InterfaceOf R MB × D × Socks}
      {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
      {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem},
      ReceiveLoopRun isIp acquiring driver tcp udp tick s dev ss seen result →
      (acquiring = false → (isIp = true → s.stack.link.medium = .Ip) ∧
        (isIp = false → s.stack.link.medium = .Ethernet)) →
      Lower s.stack ll lh il ih → Rel ss l h →
      ∃ frames le lhe ie ihe es hs, RxDeviceTrace driver tick dev frames result.2.2.1 ∧
        result.1 = (seen || !frames.isEmpty) ∧
        Lower result.2.1.stack (ll ++ le) (lh ++ lhe) (il ++ ie) (ih ++ ihe) ∧
        Rel result.2.2.2 (l ++ es) (h ++ hs) ∧
        linkDeviceFrames lhe = frames.map (fun frame => .received frame.val) ∧ Delta ihe := by
    intro s dev ss seen result ll lh il ih l h native
    induction native generalizing ll lh il ih l h with
    | stop empty =>
      intro _ lower udpLive
      exact ⟨[], [], [], [], [], [], [], .none empty, by simp, by simpa using lower,
        by simpa using udpLive, rfl, emptyDelta⟩
    | @step state reached _ _ _ socks _ _ frame _ receive delivered release _ next =>
      intro medium lower udpLive
      rw [deliver_branch_eq isIp acquiring tcp udp state.stack socks frame medium] at delivered
      have sameMedium := (deliver_frame_keeps_fields (socketUpper tcp udp) delivered).2.2
      obtain ⟨le, lhe, ie, ihe, es, hs, advanced, handled, ownFrame, addedIp⟩ :=
        deliver lower udpLive delivered
      obtain ⟨frames, le', lhe', ie', ihe', es', hs', trace, flag, lower', udpLive', ownFrames, tailIp⟩ := next
        (fun inactive => ⟨fun bare => sameMedium.trans ((medium inactive).1 bare),
          fun eth => sameMedium.trans ((medium inactive).2 eth)⟩) advanced handled
      refine ⟨frame :: frames, le ++ le', lhe ++ lhe', ie ++ ie', ihe ++ ihe', es ++ es', hs ++ hs',
        .frame receive release trace, ?_, ?_, ?_, ?_, appendDelta addedIp tailIp⟩
      · simpa using flag
      · simpa only [List.append_assoc] using lower'
      · simpa only [List.append_assoc] using udpLive'
      · rw [linkDeviceFrames_append, ownFrame, ownFrames]
        rfl
  obtain ⟨frames, le, lhe, ie, ihe, es, hs, trace, flag, lower', udpLive', ownFrames, tailIp⟩ :=
    fold native medium lower udpLive
  exact ⟨frames, le, lhe, ie, ihe, es, hs, trace, by simpa using flag, lower', udpLive', ownFrames, tailIp⟩

theorem indexed_receive_link_device_frames_of_deliver
    {Rel : Socks → List RetainedUdpEvent → List UdpPullHistoryItem → Prop}
    {Lower : Stack R MB → List E → List PollLinkEv → List IpNativeRoutedEv → List IpEv → Prop}
    (deliver : ∀ {start final : Stack R MB} {before after : Socks} {frame : Slice U8}
      {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
      {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem},
      Lower start ll lh il ih → Rel before l h →
      Stack.deliver_frame (socketUpper tcp udp) start before frame = ok (final, after) →
      ∃ le lhe ie ihe es hs, Lower final (ll ++ le) (lh ++ lhe) (il ++ ie) (ih ++ ihe) ∧
        Rel after (l ++ es) (h ++ hs) ∧ linkDeviceFrames lhe = [.received frame.val])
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
      Lower final.stack (ll ++ le) (lh ++ lhe) (il ++ ie) (ih ++ ihe) ∧
      Rel after (l ++ es) (h ++ hs) ∧
      linkDeviceFrames lhe = frames.map (fun frame => .received frame.val) := by
  obtain ⟨frames, le, lhe, ie, ihe, es, hs, trace, flag, reached, udp', device, _⟩ :=
    indexed_receive_link_device_frames_with_ip_delta (Delta := fun _ => True) trivial
      (fun _ _ => trivial) (fun live udp' actual => by
        obtain ⟨le, lhe, ie, ihe, es, hs, reached, udp'', device⟩ := deliver live udp' actual
        exact ⟨le, lhe, ie, ihe, es, hs, reached, udp'', device, trivial⟩) medium lower udpLive run
  exact ⟨frames, le, lhe, ie, ihe, es, hs, trace, flag, reached, udp', device⟩

private theorem staged_receive_frame_with_device
    (pack : LinkBundlePack linkBase mtu E) (laws : LinkStagedClockLaws R MB pack.Rel₁)
    (hands : HandsOff (fun link h => ∃ l, pack.Rel₁ link l h)
      (evidenceOk (some (linkSixNoticeMtuOk mtu))))
    (ipMtu : ipCfg.mtu.val = mtu.val)
    {Rel : Socks → List RetainedUdpEvent → List UdpPullHistoryItem → Prop}
    (actions : SocketUdpIngress tcp udp Rel)
    {start final : Stack R MB} {before after : Socks} {frame : Slice U8} {target : U64}
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    (lower : ColdWildcardStagedLower pack laws ipCfg e4 g4 g6 six ctor start target ll lh il ih ∨
      ColdWildcardIngressLower pack ipCfg e4 g4 g6 six ctor start ll lh il ih)
    (udpLive : Rel before l h)
    (run : Stack.deliver_frame (socketUpper tcp udp) start before frame = ok (final, after)) :
    ∃ le lhe ie ihe es hs,
      (ColdWildcardStagedLower pack laws ipCfg e4 g4 g6 six ctor final target
        (ll ++ le) (lh ++ lhe) (il ++ ie) (ih ++ ihe) ∨
        ColdWildcardIngressLower pack ipCfg e4 g4 g6 six ctor final
          (ll ++ le) (lh ++ lhe) (il ++ ie) (ih ++ ihe)) ∧
      Rel after (l ++ es) (h ++ hs) ∧ linkDeviceFrames lhe = [.received frame.val] ∧ IpEvDeltaNoUnit ihe := by
  have deliverAligned : ∀ {input : Stack R MB},
      ColdWildcardIngressLower pack ipCfg e4 g4 g6 six ctor input ll lh il ih →
      Stack.deliver_frame (socketUpper tcp udp) input before frame = ok (final, after) →
      ∃ le lhe ie ihe es hs,
        (ColdWildcardStagedLower pack laws ipCfg e4 g4 g6 six ctor final target
          (ll ++ le) (lh ++ lhe) (il ++ ie) (ih ++ ihe) ∨
          ColdWildcardIngressLower pack ipCfg e4 g4 g6 six ctor final
            (ll ++ le) (lh ++ lhe) (il ++ ie) (ih ++ ihe)) ∧
        Rel after (l ++ es) (h ++ hs) ∧ linkDeviceFrames lhe = [.received frame.val] ∧ IpEvDeltaNoUnit ihe := by
    intro input aligned delivered
    obtain ⟨le, lhe, ie, ihe, advanced⟩ := coldWildcardMany_ingress_lower_of_run tcp udp pack hands
      aligned.link aligned.ip ipMtu aligned.clock delivered
    obtain ⟨es, hs, udp'⟩ := udp_ingress_deliver_configured_frame tcp udp actions
      pack hands aligned.link aligned.ip ipMtu aligned.clock udpLive delivered
    exact ⟨le, lhe, ie, ihe, es, hs, Or.inr ⟨advanced.link, advanced.ip, advanced.clock⟩,
      udp', advanced.crossed.device_frame, advanced.crossed.ip_no_unit⟩
  rcases lower with staged | aligned
  · have arrival := laws.arrive_bridge {bytes := frame} staged.link staged.targetTime
    rw [deliver_frame_eq_of_link_arrive_eq arrival] at run
    exact deliverAligned (input := {start with link := laws.atTarget start.link target})
      ⟨laws.at_target staged.link, staged.ip, staged.clock⟩ run
  · exact deliverAligned aligned run

/-- Public native receive preserves the same exact Link frame correspondence
when the first arrival must normalize the staged Link clock. -/
theorem coldWildcardMany_public_receive_device_frames_ip_delta
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {cfg : Cfg} {facts : Udp.Host.Facts} {n : Usize}
    (layerFacts : LayerFactsOf cfg facts)
    (pack : LinkBundlePack linkBase mtu E) (laws : LinkStagedClockLaws R MB pack.Rel₁)
    (hands : HandsOff (fun link h => ∃ l, pack.Rel₁ link l h)
      (evidenceOk (some (linkSixNoticeMtuOk mtu))))
    (ipMtu : ipCfg.mtu.val = mtu.val)
    {isIp acquiring : Bool} {driver : device.Device D}
    {start final : iface.InterfaceOf R MB} {tick : time.Instant} {d d' : D}
    {before after : Socks} {received : Bool} {target : U64}
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    {history : ColdWildcardEgressHistory}
    (medium : acquiring = false → (isIp = true → start.stack.link.medium = .Ip) ∧
      (isIp = false → start.stack.link.medium = .Ethernet))
    (lower : ColdWildcardStagedLower pack laws ipCfg e4 g4 g6 six ctor start.stack target ll lh il ih ∨
      ColdWildcardIngressLower pack ipCfg e4 g4 g6 six ctor start.stack ll lh il ih)
    (udpLive : history.At udp cfg facts n before)
    (run : iface.ingress.InterfaceOf.receive_frames isIp acquiring driver tcp udp start tick d before =
      ok (received, final, d', after)) :
    ∃ frames le lhe ie ihe es hs, RxDeviceTrace driver tick d frames d' ∧ received = !frames.isEmpty ∧
      (ColdWildcardStagedLower pack laws ipCfg e4 g4 g6 six ctor final.stack target
        (ll ++ le) (lh ++ lhe) (il ++ ie) (ih ++ ihe) ∨
        ColdWildcardIngressLower pack ipCfg e4 g4 g6 six ctor final.stack
          (ll ++ le) (lh ++ lhe) (il ++ ie) (ih ++ ihe)) ∧
      ({history with events := history.events.append ⟨es, hs, []⟩} : ColdWildcardEgressHistory).At
        udp cfg facts n after ∧ linkDeviceFrames lhe = frames.map (fun frame => .received frame.val) ∧ IpEvDeltaNoUnit ihe := by
  let Lower : Stack R MB → List E → List PollLinkEv → List IpNativeRoutedEv → List IpEv → Prop :=
    fun stack ll lh il ih =>
      ColdWildcardStagedLower pack laws ipCfg e4 g4 g6 six ctor stack target ll lh il ih ∨
      ColdWildcardIngressLower pack ipCfg e4 g4 g6 six ctor stack ll lh il ih
  obtain ⟨count, state⟩ := udpLive
  have named := (receive_frames_keeps_udp_count entries medium run).trans count
  rcases state with normal | owing
  · obtain ⟨frames, le, lhe, ie, ihe, es, hs, trace, flag, lower', socket', ownFrames, ipDelta⟩ :=
      indexed_receive_link_device_frames_with_ip_delta (Lower := Lower)
        (Rel := fun ss l h => ColdWildcardManyRel udp.fictionet_layer_udpmemoryMemoryInst
          cfg facts n ss.udp.udp l h history.tracked history.refusal history.events.wildcards)
        (Delta := IpEvDeltaNoUnit) (by simp [IpEvDeltaNoUnit]) IpEvDeltaNoUnit.append
        (staged_receive_frame_with_device (target := target) pack laws hands ipMtu
          (coldWildcardMany_socketUdpIngress tcp udp storage entries layerFacts))
        medium lower normal run
    refine ⟨frames, le, lhe, ie, ihe, es, hs, trace, flag, lower', ⟨named, Or.inl ?_⟩, ownFrames, ipDelta⟩
    simpa only [ColdWildcardEgressEvents.append, List.append_nil] using socket'
  · obtain ⟨frames, le, lhe, ie, ihe, es, hs, trace, flag, lower', socket', ownFrames, ipDelta⟩ :=
      indexed_receive_link_device_frames_with_ip_delta (Lower := Lower)
        (Rel := fun ss l h => ∃ q tagged, ColdWildcardManyOwingState udp.fictionet_layer_udpmemoryMemoryInst
          cfg facts n ss.udp.udp l h q tagged history.tracked history.refusal)
        (Delta := IpEvDeltaNoUnit) (by simp [IpEvDeltaNoUnit]) IpEvDeltaNoUnit.append
        (staged_receive_frame_with_device (target := target) pack laws hands ipMtu
          (coldWildcardManyOwing_socketUdpIngress tcp udp storage entries layerFacts))
        medium lower owing run
    exact ⟨frames, le, lhe, ie, ihe, es, hs, trace, flag, lower', ⟨named, Or.inr socket'⟩, ownFrames, ipDelta⟩

theorem coldWildcardMany_public_receive_device_frames
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {cfg : Cfg} {facts : Udp.Host.Facts} {n : Usize}
    (layerFacts : LayerFactsOf cfg facts)
    (pack : LinkBundlePack linkBase mtu E) (laws : LinkStagedClockLaws R MB pack.Rel₁)
    (hands : HandsOff (fun link h => ∃ l, pack.Rel₁ link l h)
      (evidenceOk (some (linkSixNoticeMtuOk mtu))))
    (ipMtu : ipCfg.mtu.val = mtu.val)
    {isIp acquiring : Bool} {driver : device.Device D}
    {start final : iface.InterfaceOf R MB} {tick : time.Instant} {d d' : D}
    {before after : Socks} {received : Bool} {target : U64}
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    {history : ColdWildcardEgressHistory}
    (medium : acquiring = false → (isIp = true → start.stack.link.medium = .Ip) ∧
      (isIp = false → start.stack.link.medium = .Ethernet))
    (lower : ColdWildcardStagedLower pack laws ipCfg e4 g4 g6 six ctor start.stack target ll lh il ih ∨
      ColdWildcardIngressLower pack ipCfg e4 g4 g6 six ctor start.stack ll lh il ih)
    (udpLive : history.At udp cfg facts n before)
    (run : iface.ingress.InterfaceOf.receive_frames isIp acquiring driver tcp udp start tick d before =
      ok (received, final, d', after)) :
    ∃ frames le lhe ie ihe es hs, RxDeviceTrace driver tick d frames d' ∧ received = !frames.isEmpty ∧
      (ColdWildcardStagedLower pack laws ipCfg e4 g4 g6 six ctor final.stack target
        (ll ++ le) (lh ++ lhe) (il ++ ie) (ih ++ ihe) ∨
        ColdWildcardIngressLower pack ipCfg e4 g4 g6 six ctor final.stack
          (ll ++ le) (lh ++ lhe) (il ++ ie) (ih ++ ihe)) ∧
      ({history with events := history.events.append ⟨es, hs, []⟩} : ColdWildcardEgressHistory).At
        udp cfg facts n after ∧ linkDeviceFrames lhe = frames.map (fun frame => .received frame.val) := by
  obtain ⟨frames, le, lhe, ie, ihe, es, hs, trace, flag, reached, udp', device, _⟩ :=
    coldWildcardMany_public_receive_device_frames_ip_delta storage entries layerFacts pack laws hands ipMtu medium lower udpLive run
  exact ⟨frames, le, lhe, ie, ihe, es, hs, trace, flag, reached, udp', device⟩

/-- Public native receive preserves the same exact Link frame correspondence
when the first arrival must normalize the staged Link clock. -/
theorem coldWildcardMany_staged_public_receive_device_frames
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {cfg : Cfg} {facts : Udp.Host.Facts} {n : Usize}
    (layerFacts : LayerFactsOf cfg facts)
    (pack : LinkBundlePack linkBase mtu E) (laws : LinkStagedClockLaws R MB pack.Rel₁)
    (hands : HandsOff (fun link h => ∃ l, pack.Rel₁ link l h)
      (evidenceOk (some (linkSixNoticeMtuOk mtu))))
    (ipMtu : ipCfg.mtu.val = mtu.val)
    {isIp acquiring : Bool} {driver : device.Device D}
    {start final : iface.InterfaceOf R MB} {tick : time.Instant} {d d' : D}
    {before after : Socks} {received : Bool} {target : U64}
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    {history : ColdWildcardEgressHistory}
    (medium : acquiring = false → (isIp = true → start.stack.link.medium = .Ip) ∧
      (isIp = false → start.stack.link.medium = .Ethernet))
    (lower : ColdWildcardStagedLower pack laws ipCfg e4 g4 g6 six ctor start.stack target ll lh il ih)
    (udpLive : history.At udp cfg facts n before)
    (run : iface.ingress.InterfaceOf.receive_frames isIp acquiring driver tcp udp start tick d before =
      ok (received, final, d', after)) :
    ∃ frames le lhe ie ihe es hs, RxDeviceTrace driver tick d frames d' ∧ received = !frames.isEmpty ∧
      (ColdWildcardStagedLower pack laws ipCfg e4 g4 g6 six ctor final.stack target
        (ll ++ le) (lh ++ lhe) (il ++ ie) (ih ++ ihe) ∨
        ColdWildcardIngressLower pack ipCfg e4 g4 g6 six ctor final.stack
          (ll ++ le) (lh ++ lhe) (il ++ ie) (ih ++ ihe)) ∧
      ({history with events := history.events.append ⟨es, hs, []⟩} : ColdWildcardEgressHistory).At
        udp cfg facts n after ∧ linkDeviceFrames lhe = frames.map (fun frame => .received frame.val) :=
  coldWildcardMany_public_receive_device_frames storage entries layerFacts pack laws hands ipMtu
    medium (Or.inl lower) udpLive run

#print axioms coldWildcardMany_public_receive_device_frames_ip_delta
#print axioms linkDeviceFrames_append
#print axioms LinkFrameCrossed.device_frame
#print axioms indexed_receive_link_device_frames_of_deliver
#print axioms coldWildcardMany_staged_public_receive_device_frames

end StackGlue.Poll
