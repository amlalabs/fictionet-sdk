import StackProofs.Top.Glue.PollPublicTcpSplitSendLive
import StackProofs.Top.Glue.PollPublicSelectedBindHistory

/-! # Split sends among the other public calls

`send_room` and `send_written` are two calls of the history. Any recorded call may
come between them, or none, and a history may end with a room never said written. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open Machines Machines.Calls Machines.Storage
open UdpLayerTop (UdpPullHistoryItem)
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer tcpHostApiWithSettleOn)
open TcpLayerTopInv (TcpStorageLaws RingWf bufLaw)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ : Type}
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
variable {r₃ : Rfc E₃ B₃ U₃ W₃ D₃} {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ TcpSettleCall TcpSettleAnswer} {b₃ : Nat}
variable {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ →
  List (PollTcpEv TcpSettleCall TcpSettleAnswer) → Prop}
variable {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
variable {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
variable {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer} {b₄ : Nat}
variable {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ → List UdpPullHistoryItem → Prop}
variable {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}
variable {headerGuard : Option (StackDriven.IpState R MB → Prop)}
variable {bundleInitial : Joined R MB TM UM B G C O U P Rows Addr} {deviceMtu : U32}
variable {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu)
      (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
        (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial headerGuard}
variable {linkLaws : LinkStagedClockLaws R MB Rel₁}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "PollLive" =>
  AdmittedRouteLifecycleStagedLive bundle linkLaws (fun sk => UdpSocketTableInv udp (sockets.SocketSet.udp sk))

variable {driver : device.Device D}

/-- The recorded public calls with `send_room` and `send_written` among them, each at
its own endpoints. -/
inductive NativeSplitSendCalls
    (driver : device.Device D) (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (deviceMtu : U32) : State → State → Type where
  | nil (state : State) : NativeSplitSendCalls driver tcp udp deviceMtu state state
  | segment {before middle after : State}
      (head : NativeSelectedMixedCalls driver tcp udp deviceMtu before middle)
      (rest : NativeSplitSendCalls driver tcp udp deviceMtu middle after) :
      NativeSplitSendCalls driver tcp udp deviceMtu before after
  | splitSend {before middle after : State} (call : NativeTcpSplitSend tcp before middle)
      (rest : NativeSplitSendCalls driver tcp udp deviceMtu middle after) :
      NativeSplitSendCalls driver tcp udp deviceMtu before after

/-- What every call of the history did. -/
inductive NativeSplitSendCalls.Observations :
    {before after : State} → NativeSplitSendCalls driver tcp udp deviceMtu before after → Prop where
  | nil (state : State) : Observations (.nil state)
  | segment {before middle after : State}
      {head : NativeSelectedMixedCalls driver tcp udp deviceMtu before middle}
      {rest : NativeSplitSendCalls driver tcp udp deviceMtu middle after}
      (observed : head.Observations) (tail : Observations rest) : Observations (.segment head rest)
  | splitSend {before middle after : State} {call : NativeTcpSplitSend tcp before middle}
      {rest : NativeSplitSendCalls driver tcp udp deviceMtu middle after}
      (observed : call.Observation) (keeps : TcpSplitSendKeeps tcp before middle)
      (tail : Observations rest) : Observations (.splitSend call rest)

/-- The whole history at a reached state. `segmentReplay` is what
`native_selected_mixed_calls_at_reached_state` gives for the calls between. -/
theorem native_split_send_calls_at_reached_state
    (laws : TcpStorageLaws TcpMem)
    (entries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (buffers : BufferAsRefInjective (TcpMem).coreconvertAsRefSelf_BufferSliceU8Inst)
    (rings : ∀ {host log events slot conn}, Rel₃ host log events →
      (TcpRows).row host.rows slot = ok (some conn) → RingWf (bufLaw laws) conn.send_buffer)
    (kept : TcpRoomWriteKept laws Rel₃) {allowTcp : Bool} {Q A : Type} {api : Api Layers Q A}
    (lift : ∀ {initial current : Layers},
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial current →
      PollReach tcp udp api initial current)
    (segmentReplay : ∀ {before middle : State} {control : Control} {joined : Layers}
      {applied : iface.Addressing},
      (head : NativeSelectedMixedCalls driver tcp udp deviceMtu before middle) →
      PollLiveStateByRows tcp udp api PollLive joined before.ifaceState before.sockets control joined →
      InstalledRoutesFrom before.ifaceState applied →
      ∃ controlOut reached appliedOut, head.Observations ∧
        AppliedRoutesHistory (driver := driver) (tcp := tcp) (udp := udp) before applied middle appliedOut ∧
        InstalledRoutesFrom middle.ifaceState appliedOut ∧
        PollLiveStateByRows tcp udp api PollLive joined middle.ifaceState middle.sockets controlOut reached)
    {before after : State} {initial joined : Layers} {control : Control} {applied : iface.Addressing}
    (calls : NativeSplitSendCalls driver tcp udp deviceMtu before after)
    (live : PollLiveStateByRows tcp udp (pollApiWithTcpRoomWrite TcpMem api) PollLive initial
      before.ifaceState before.sockets control joined)
    (installed : InstalledRoutesFrom before.ifaceState applied) :
    ∃ controlOut reached appliedOut, calls.Observations ∧
      AppliedRoutesHistory (driver := driver) (tcp := tcp) (udp := udp) before applied after appliedOut ∧
      InstalledRoutesFrom after.ifaceState appliedOut ∧
      PollLiveStateByRows tcp udp (pollApiWithTcpRoomWrite TcpMem api) PollLive initial
        after.ifaceState after.sockets controlOut reached := by
  induction calls generalizing control joined applied with
  | nil state => exact ⟨control, joined, applied, .nil state, .nil state applied, installed, live⟩
  | segment head _ ih =>
    obtain ⟨_, _, _, observed, routes, installedAfter, stepped⟩ :=
      segmentReplay head live.replay_from_tcp_room installed
    obtain ⟨controlOut, reached, appliedOut, tail, routeTail, installedOut, endLive⟩ :=
      ih (PollLiveStateByRows.append_after_tcp_room live.prior stepped) installedAfter
    exact ⟨controlOut, reached, appliedOut, .segment observed tail, routes.append routeTail, installedOut, endLive⟩
  | splitSend call _ ih =>
    have keeps := call.keeps entries
    obtain ⟨_, _, stepped⟩ := public_tcp_split_send_preserves_live (bundle := bundle)
      (linkLaws := linkLaws) (socketPred := fun sk => UdpSocketTableInv udp (sockets.SocketSet.udp sk))
      laws entries buffers rings kept
      (fun udpEq table => by
        rw [udpEq]
        exact table) lift call live
    have step : AppliedRoutesStep (driver := driver) (tcp := tcp) (udp := udp) _ applied _ applied :=
      .socket (congrArg (·.stack) keeps.ifaceState) (congrArg (·.cx.addressing) keeps.ifaceState)
        (congrArg (·.changed) keeps.ifaceState)
    obtain ⟨controlOut, reached, appliedOut, tail, routes, installedOut, endLive⟩ :=
      ih stepped (step.keeps_routes_from installed)
    exact ⟨controlOut, reached, appliedOut, .splitSend (call.observe entries) keeps tail, .cons step routes,
      installedOut, endLive⟩

end StackGlue.Poll
