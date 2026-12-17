import StackProofs.Top.Glue.PollPublicTcpSplitSendHistory

/-! # Split sends among the recorded calls and the selected binds

The history of split sends, over the selected-bind calls, with the TCP relation of the
public theorems. The ring facts and the write in a room are that relation's own. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_udp Machines Machines.Calls Machines.Storage UdpLayerTop UdpLayerSim UdpLayerRfc
open FictionetSpec.Ip.Host StackEffect.StorageSliceVec
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer tcpHostApiWithSettleOn OpenResolutionRelWithSettle)
open TcpLayerTopInv (TcpStorageLaws)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ B₃ U₃ W₃ D₃ : Type}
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
variable {tcpLaws : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst}
variable {tcpConfig : fictionet_layer_tcp.memory.Config} {tcpKey : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey}
variable {r₃ : Rfc TcpLayerTopJoin.TcpSettleEv B₃ U₃ W₃ D₃}
variable {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ TcpSettleCall TcpSettleAnswer} {b₃ : Nat}
variable {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
variable {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst

variable {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
variable {headerGuard : Option (StackDriven.IpState R MB → Prop)}
variable {bundleInitial : Joined R MB TM UM B G C O U P Rows Addr} {deviceMtu : U32}
variable {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu)
      (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
        (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃
      (OpenResolutionRelWithSettle tcp.fictionet_layer_tcpmemoryMemoryInst tcpLaws tcpConfig tcpKey cookieKey deviceMtu)
      al₃ ev₃
      (udpConfiguredForm facts₀ c₀) UdpLayerTop.udpPullReading _root_.Udp.maxLength
      (UdpConfiguredStableRel udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n) al₄ ev₄ bundleInitial headerGuard}
variable {linkLaws : LinkStagedClockLaws R MB Rel₁}


variable {allowTcp : Bool} {driver : device.Device D}
local notation "ApiSelected" =>
  pollApiWithSelectedUdpBind Udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp)
local notation "PollLive" =>
  AdmittedRouteLifecycleStagedLive bundle linkLaws (fun sk => UdpSocketTableInv udp (sockets.SocketSet.udp sk))

/-- Any order of the recorded calls, typed binds, report reads, `send_room` and
`send_written`, from a reached state to the state the last one returned. `segmentReplay`
is the premise of `native_selected_mixed_calls_at_reached_state`. -/
theorem native_split_sends_over_selected_binds
    (entries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (buffers : BufferAsRefInjective (Tcp).coreconvertAsRefSelf_BufferSliceU8Inst)
    (storage : UdpStorageLaws Udp) (facts : LayerFactsOf c₀ facts₀)
    (segmentReplay : ∀ {before middle : State} {control : Control} {joined : Layers}
      {applied : iface.Addressing},
      (head : NativeMixedDeferredCalls driver tcp udp deviceMtu before middle) →
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) PollLive
        joined before.ifaceState before.sockets control joined →
      InstalledRoutesFrom before.ifaceState applied →
      ∃ controlOut reached appliedOut, head.Observations ∧
        AppliedRoutesHistory (driver := driver) (tcp := tcp) (udp := udp) before applied middle appliedOut ∧
        PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) PollLive
          joined middle.ifaceState middle.sockets controlOut reached)
    {before after : State} {initial joined : Layers} {control : Control} {applied : iface.Addressing}
    (calls : NativeSplitSendCalls driver tcp udp deviceMtu before after)
    (live : PollLiveStateByRows tcp udp (pollApiWithTcpRoomWrite Tcp ApiSelected) PollLive initial
      before.ifaceState before.sockets control joined)
    (installed : InstalledRoutesFrom before.ifaceState applied) :
    ∃ controlOut reached appliedOut, calls.Observations ∧
      AppliedRoutesHistory (driver := driver) (tcp := tcp) (udp := udp) before applied after appliedOut ∧
      InstalledRoutesFrom after.ifaceState appliedOut ∧
      PollLiveStateByRows tcp udp (pollApiWithTcpRoomWrite Tcp ApiSelected) PollLive initial
        after.ifaceState after.sockets controlOut reached :=
  native_split_send_calls_at_reached_state (bundle := bundle) (allowTcp := allowTcp) tcpLaws entries buffers
    (fun related read => (open_resolution_rows_ringWf related read).1)
    openResolution_roomWriteKept pollReach_with_selected_udp_bind
    (fun head live installed => native_selected_mixed_calls_at_reached_state (bundle := bundle) storage facts
      segmentReplay head live installed)
    calls live installed

end StackGlue.Poll
