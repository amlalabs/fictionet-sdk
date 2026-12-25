import StackProofs.Top.Glue.PollPublicRoutedMixedRecorded

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_ip fictionet_layer_udp
open Machines Machines.Calls Machines.Storage
open FictionetSpec.Ip.Host
open StackEffect.StorageSliceVec
open UdpLayerTop UdpLayerSim
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer tcpHostApiWithSettleOn)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr

/-- The recorded trace consists of polls and immediate configurations,
with the original empty-route condition on accepted configurations. -/
def NativeMixedDeferredCalls.IsEmptyRouteSequence {deviceMtu : U32} {before after : State}
    (calls : NativeMixedDeferredCalls driver tcp udp deviceMtu before after) : Prop :=
  match calls with
  | .nil _ => True
  | .mixed (.configure addressing applied _ _ _) tail =>
    (applied = true → EmptyRouting addressing.routing) ∧ tail.IsEmptyRouteSequence
  | .mixed (.poll ..) tail => tail.IsEmptyRouteSequence
  | _ => False

theorem NativeMixedDeferredCalls.toEmptyRoutePublicSequence {deviceMtu : U32} {before after : State}
    (calls : NativeMixedDeferredCalls driver tcp udp deviceMtu before after)
    (restricted : calls.IsEmptyRouteSequence) :
    EmptyRoutePublicSequence driver tcp udp before after := by
  induction calls with
  | nil state => exact .nil state
  | mixed call _ ih =>
    cases call <;> try exact False.elim restricted
    case configure addr applied ran devEq sockEq =>
      exact .cons (.configure addr applied restricted.1 ran devEq sockEq) (ih restricted.2)
    case poll timestamp answer ran =>
      exact .cons (.poll timestamp answer ran) (ih restricted)
  | tcpRead _ _ _ => exact False.elim restricted
  | setAddressing _ _ _ _ _ _ => exact False.elim restricted

theorem EmptyRoutePublicSequence.recorded_empty_route_calls {deviceMtu : U32} {start finish : State}
    (sequence : EmptyRoutePublicSequence driver tcp udp start finish) :
    ∃ calls : NativeMixedDeferredCalls driver tcp udp deviceMtu start finish, calls.IsEmptyRouteSequence := by
  induction sequence with
  | nil state => exact ⟨.nil state, trivial⟩
  | cons step _ tail =>
    obtain ⟨recordedTail, hTail⟩ := tail
    cases step with
    | configure addressing applied empty ran devEq socketsEq =>
      exact ⟨.mixed (.configure addressing applied ran devEq socketsEq) recordedTail, empty, hTail⟩
    | poll timestamp answer ran =>
      exact ⟨.mixed (.poll timestamp answer ran) recordedTail, hTail⟩

/-- The original empty-route sequence has a recording of the same native
configure and poll calls at the original endpoints. -/
theorem EmptyRoutePublicSequence.recorded_calls {deviceMtu : U32} {start finish : State}
    (sequence : EmptyRoutePublicSequence driver tcp udp start finish) :
    Nonempty (NativeMixedDeferredCalls driver tcp udp deviceMtu start finish) := by
  obtain ⟨calls, _⟩ := sequence.recorded_empty_route_calls
  exact ⟨calls⟩

section OriginalEmptyRouteConstructor

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

variable {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ : Type}
variable {r₁ : Rfc E₁ B₁ U₁ W₁ D₁} {rd₁ : PollLinkReading B₁ U₁ W₁ D₁} {b₁ : Nat}
variable {bk₁ : fictionet_interface_packets.Taken → fictionet_interface_packets.ToIp (Slice U8) → Prop}
variable {Rel₁ : StackDriven.LinkState → List E₁ → List PollLinkEv → Prop}
variable {sz₁ : fictionet_interface_packets.Frame U32 → Nat → Prop}
variable {sz₁d : fictionet_interface_frames.Device → Nat → Prop}
variable {r₂ : Rfc E₂ B₂ U₂ W₂ D₂} {rd₂ : PollIpReading B₂ U₂ W₂ D₂} {b₂ : Nat}
variable {bk₂ : fictionet_interface_datagrams.PortUnreachable
  (fictionet_interface_datagrams.Datagram (Slice U8)) → PollIpUp → Prop}
variable {Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop}
variable {sz₂ : fictionet_interface_datagrams.IpSend U32 Unit → Nat → Prop}
variable {al₂ : Bool} {ev₂ : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
variable {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
variable {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ TcpSettleCall TcpSettleAnswer} {b₃ : Nat}
variable {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ →
  List (PollTcpEv TcpSettleCall TcpSettleAnswer) → Prop}
variable {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
variable {E₄ B₄ U₄ W₄ D₄ : Type}
variable {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
variable {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer}
variable {b₄ : Nat}
variable {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ → List UdpPullHistoryItem → Prop}
variable {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}

local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "UdpMem" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- The original empty-route public domain replays from the actual interface
and socket constructors at the native reached poll clock. -/
theorem admitted_original_empty_routes_from_new_at_reached_clock
    {address : Option (Std.Array U8 6#usize)} {linkSources : fictionet_layer_link.Sources}
    {ports : fictionet_core.entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D} {now : time.Instant}
    {s : iface.InterfaceOf R MB} {id : U32} {tcpCfg : fictionet_layer_tcp.memory.Config}
    {tcpArenas : fictionet_layer_tcp.memory.Arenas TM B G C O} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {tcp₀ tcp₁ tcpHost : fictionet_layer_tcp.Tcp TM B G C O}
    {tcpEntries : TE} {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {caps : sockets.Capacities} {ss : Socks} {out : State} {bundleInitial : Layers}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn TcpMem s.cx.device_ip_mtu)
      (UdpLayerTop.udpApiWithPull UdpMem (StackDriven.udpApi UdpMem))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (tcpRows : RowsLawful TcpRows) (udpLaws : UdpStorageLaws UdpMem)
    (tcpEntriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (tcpBufLw : PoolProofs.Lawful
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst)
    (tcpBufInj : BufferAsRefInjective
      tcp.fictionet_layer_tcpmemoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst)
    (tcpRingWf : ∀ {t g₃ h₃ at_ row}, Rel₃ t g₃ h₃ →
      layer.Rows.row TcpRows t.rows at_ = ok (some row) →
      TcpLayerTopInv.RingWf tcpBufLw row.send_buffer ∧
        TcpLayerTopInv.RingWf tcpBufLw row.recv_buffer)
    (laws : RouteLifecycleBatchLaws R MB tcp udp s.cx.device_ip_mtu false Rel₁ Rel₂ Rel₃ Rel₄
      (fun sk => UdpSocketTableInv udp sk.udp))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      Rel₂ source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    (sizeBound : fictionet_layer_link.HEADER.val + b₂ ≤ Usize.max)
    (ipHeaderBound : b₂ ≤ U32.max)
    (linkMediumStable : ∀ {before after log₁ hist₁ log₂ hist₂},
      Rel₁ before log₁ hist₁ → Rel₁ after log₂ hist₂ → after.medium = before.medium)
    (ipPayloadFits : ∀ {ip log history}, Rel₂ ip log history → IpPayloadFitsMtu ip)
    (bareIpMtus : ∀ {link ip l₁ h₁ l₂ h₂}, link.medium = .Ip →
      Rel₁ link l₁ h₁ → Rel₂ ip l₂ h₂ →
      link.device_mtu.val = ip.host.config.mtu.val ∧ link.nd.link_mtu.val = ip.host.config.mtu.val)
    (ethCoherent : ∀ {link : StackDriven.LinkState} {log : List E₁} {history : List PollLinkEv},
      link.medium = fictionet_layer_link.Medium.Ethernet →
      Rel₁ link log history → LinkLayerArp.LinkCoherent link)
    (ifaceNew : iface.InterfaceOf.new R MB driver address linkSources ports ipv4Ids dev now = ok (some s, dev'))
    (startTcp : fictionet_layer_tcp.Tcp.new TcpMem tcpCfg tcpArenas tcpKey = ok (some tcp₀))
    (installed : TcpLayerTopStart.InstallsCookieKey TcpMem tcp₀ tcp₁ cookieKey)
    (onDevice : fictionet_layer_tcp.Tcp.set_device_mtu TcpMem tcp₁ s.cx.device_ip_mtu = ok tcpHost)
    (startUdp : fictionet_layer_udp.Udp.new UdpMem udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) caps = ok (.Ok ss))
    (seed : AdmittedLayerStatesLive bundle (joinedView s ss initControl))
    (seq : EmptyRoutePublicSequence driver tcp udp ⟨s, dev', ss⟩ out) :
    ∃ (calls : NativeMixedDeferredCalls driver tcp udp s.cx.device_ip_mtu ⟨s, dev', ss⟩ out)
      (ctrlOut : Control) (final : Layers) (appliedAfter : iface.Addressing),
      dev' = dev ∧ calls.IsEmptyRouteSequence ∧ calls.Observations ∧
      AppliedRoutesHistory (driver := driver) (tcp := tcp) (udp := udp) ⟨s, dev', ss⟩ s.cx.addressing out appliedAfter ∧
      InstalledRoutesFrom out.ifaceState appliedAfter ∧
      EmptyContextRoutes out.ifaceState.cx ∧ out.ifaceState.changed = false ∧
      UdpSocketTableInv udp out.sockets.udp ∧
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (AdmittedNativeEmptyRoutesStagedLive bundle laws.linkLaws)
        (joinedView s ss initControl) out.ifaceState out.sockets ctrlOut final ∧
      RelatedByRows TcpRows out.ifaceState out.sockets ctrlOut final ∧
      PollReach tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
        (joinedView s ss initControl) final ∧
      (∃ l h, Rel₂ out.ifaceState.stack.ip l h) := by
  have table := (udpSocketTableInv_of_new udpLaws.rows entries startUdp sockNew).1
  obtain ⟨sameDev, _, live, _, _, _⟩ := pollLiveState_of_new
    (api := openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
    (live := AdmittedRouteLifecycleStagedLive bundle laws.linkLaws (fun sk => UdpSocketTableInv udp sk.udp))
    tcpRows udpLaws.rows ifaceNew startTcp installed onDevice startUdp sockNew
    ⟨admittedNativePollReady_of_new ifaceNew (table.toSocketReady (_tcp := tcp)), rfl, table, Or.inl seed.outerInv⟩
  obtain ⟨calls, restricted⟩ := EmptyRoutePublicSequence.recorded_empty_route_calls
    (deviceMtu := s.cx.device_ip_mtu) seq
  have initialRoutes : InstalledRoutesFrom s s.cx.addressing :=
    InstalledRoutesFrom.of_context (installedContextRoutes_of_iface_new ifaceNew)
  obtain ⟨ctrlOut, final, appliedAfter, obs, history, installedOut, liveOut⟩ :=
    admitted_recorded_mixed_deferred_calls_at_reached_clock tcpRows udpLaws tcpEntriesLaw
      tcpBufLw tcpBufInj tcpRingWf laws entries copyValid sizeBound ipHeaderBound linkMediumStable ipPayloadFits
      bareIpMtus ethCoherent live initialRoutes calls
  have changed : s.changed = false :=
    (iface_new_initial_facts driver address linkSources ports ipv4Ids dev dev' now s ifaceNew).changedFalse
  obtain ⟨emptyOut, changedOut⟩ :=
    seq.keepsEmptyContext (emptyContextRoutes_of_iface_new ifaceNew) changed
  have ipEq : final.lower.upper = out.ifaceState.stack.ip := by rw [liveOut.related.2]; rfl
  have ipLive := emptyRoutes_staged_outer_ip_live liveOut.startLive.2.2.2 ipEq
  have nativeLive : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp s.cx.device_ip_mtu false)
      (AdmittedNativeEmptyRoutesStagedLive bundle laws.linkLaws)
      (joinedView s ss initControl) out.ifaceState out.sockets ctrlOut final :=
    PollLiveStateByRows.of_parts liveOut.related liveOut.prior liveOut.ifaceInvariants liveOut.quiet
      ⟨liveOut.startLive.1, liveOut.startLive.2.1, emptyOut, liveOut.startLive.2.2.2⟩
  exact ⟨calls, ctrlOut, final, appliedAfter, sameDev, restricted, obs, history, installedOut, emptyOut, changedOut,
    liveOut.startLive.2.2.1, nativeLive, liveOut.related, liveOut.prior, ipLive⟩

end OriginalEmptyRouteConstructor

#print axioms NativeMixedDeferredCalls.toEmptyRoutePublicSequence
#print axioms EmptyRoutePublicSequence.recorded_empty_route_calls
#print axioms EmptyRoutePublicSequence.recorded_calls
#print axioms admitted_original_empty_routes_from_new_at_reached_clock

end StackGlue.Poll
