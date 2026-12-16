import StackProofs.Top.Glue.PollPublicTcpSplitSendInterleavingsLedger
import StackProofs.Top.Glue.PollPublicTcpSplitSendSelected

/-! # The ledger at the reached state

The recorded history of `native_split_sends_over_selected_binds`, with the ledger of one
handle from its start to its end, and any `send_written` made there. The ring facts the
ledger asks for come from the reached TCP relation. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_udp Machines Machines.Calls Machines.Storage UdpLayerTop UdpLayerSim UdpLayerRfc
open FictionetSpec.Ip.Host StackEffect.StorageSliceVec
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer tcpHostApiWithSettleOn OpenResolutionRelWithSettle)
open TcpLayerTopInv (TcpStorageLaws bufLaw)
open TcpLayerTopDataRing (ringBytes)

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
local notation "TcpRows" => tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- What a `send_written` made at `state` answers after a history whose ledger ended with
`last`: it returns, and an accepted count adds the octets in the free room, which are the
caller's own when `last` is a room. -/
def SplitSendCommits (laws : TcpStorageLaws Tcp) (handle : sockets.TcpHandle) (state : State)
    (last : Option TcpRoomLoan) : Prop :=
  ∀ count : Usize, ∃ answer table,
    sockets.tcp_data.TcpSockets.send_written tcp state.sockets.tcp handle count = ok (answer, table) ∧
    TcpSendWrittenCall tcp state.sockets.tcp handle count answer table ∧
    (∀ loan, last = some loan → count ≠ 0#usize → count.val ≤ loan.written.length →
      answer = .Ok () ∨ answer = .Err .InvalidState) ∧
    (answer = .Ok () → count ≠ 0#usize → ∃ slot conn conn', slot.val = handle.row.val ∧
      (TcpRows).row state.sockets.tcp.host.rows slot = ok (some conn) ∧
      (TcpRows).row table.host.rows slot = ok (some conn') ∧
      ringBytes (bufLaw laws) conn'.send_buffer =
        ringBytes (bufLaw laws) conn.send_buffer ++ tcpTail (bufLaw laws) conn.send_buffer count.val ∧
      ∀ loan, last = some loan → count.val ≤ loan.written.length ∧
        tcpTail (bufLaw laws) conn.send_buffer count.val = loan.written.val.take count.val)

/-- Any order of the recorded calls from a reached state, with the ledger of `handle` and
every `send_written` the caller may make at the end. No room is taken over from before. -/
theorem native_split_send_ledger_at_reached_state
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
    (installed : InstalledRoutesFrom before.ifaceState applied) (handle : sockets.TcpHandle) :
    ∃ last, TcpRoomLedger tcpLaws handle none calls.roomCalls last ∧
      (∀ loan, last = some loan → loan.handle = handle ∧ TcpRoomStands tcp tcpLaws loan after.sockets.tcp) ∧
      SplitSendCommits tcpLaws handle after last := by
  have rings : ∀ {host log events slot conn},
      OpenResolutionRelWithSettle tcp.fictionet_layer_tcpmemoryMemoryInst tcpLaws tcpConfig tcpKey cookieKey deviceMtu
        host log events → (TcpRows).row host.rows slot = ok (some conn) →
      TcpLayerTopInv.RingWf (bufLaw tcpLaws) conn.send_buffer :=
    fun related read => (open_resolution_rows_ringWf related read).1
  have walk : calls.roomCalls.GivesFrom handle (fun state => TcpSendRingsWf tcpLaws state.sockets.tcp) ∧
      TcpSendRingsWf tcpLaws after.sockets.tcp := by
    induction calls generalizing control joined applied with
    | nil state => exact ⟨trivial, tcpSendRingsWf_of_live (bundle := bundle) (linkLaws := linkLaws) tcpLaws rings live⟩
    | segment head _ ih =>
      obtain ⟨_, _, _, _, _, installedAfter, stepped⟩ :=
        native_selected_mixed_calls_at_reached_state (bundle := bundle) storage facts segmentReplay head
          live.replay_from_tcp_room installed
      obtain ⟨gives, last⟩ := ih (PollLiveStateByRows.append_after_tcp_room live.prior stepped) installedAfter
      exact ⟨(head.gives_none _ _).append gives, last⟩
    | splitSend call _ ih =>
      have keeps := call.keeps entries
      have here := tcpSendRingsWf_of_live (bundle := bundle) (linkLaws := linkLaws) tcpLaws rings live
      obtain ⟨_, _, stepped⟩ := public_tcp_split_send_preserves_live (bundle := bundle)
        (linkLaws := linkLaws) (socketPred := fun sk => UdpSocketTableInv udp (sockets.SocketSet.udp sk))
        tcpLaws entries buffers rings openResolution_roomWriteKept
        (fun udpEq table => by rw [udpEq]; exact table) pollReach_with_selected_udp_bind call live
      have step : AppliedRoutesStep (driver := driver) (tcp := tcp) (udp := udp) _ applied _ applied :=
        .socket (congrArg (·.stack) keeps.ifaceState) (congrArg (·.cx.addressing) keeps.ifaceState)
          (congrArg (·.changed) keeps.ifaceState)
      obtain ⟨gives, last⟩ := ih stepped (step.keeps_routes_from installed)
      exact ⟨⟨fun _ => here, gives⟩, last⟩
  obtain ⟨gives, wfAfter⟩ := walk
  obtain ⟨last, ledger, stands⟩ := tcp_room_ledger tcpLaws entries calls.roomCalls gives (room := none) (by simp)
  refine ⟨last, ledger, stands, fun count => ?_⟩
  obtain ⟨answer, table, ran, call⟩ := tcpSockets_send_written_returns tcpLaws entries wfAfter handle count
  refine ⟨answer, table, ran, call, fun loan given positive fits => ?_, ?_⟩
  · obtain ⟨rfl, stood⟩ := stands loan given
    obtain ⟨_, _, _, _, ran', _, _, _, _, past, never, _⟩ := stood.commit tcpLaws entries wfAfter count
    obtain ⟨rfl, _⟩ := Library.ok_pair_inj (ran.symm.trans ran')
    cases answer with
    | Ok _ => exact .inl rfl
    | Err e =>
      cases e with
      | InvalidState => exact .inr rfl
      | InvalidCount => exact absurd (past.mp rfl) (Nat.not_lt.mpr fits)
      | InvalidHandle => exact (never.1 rfl).elim
      | WouldBlock => exact (never.2 rfl).elim
  · rintro rfl positive
    exact ledger.commit entries (by simp) wfAfter positive ran

end StackGlue.Poll
