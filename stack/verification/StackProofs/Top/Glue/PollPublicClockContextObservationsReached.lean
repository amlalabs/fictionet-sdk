import StackProofs.Top.Glue.PollPublicClockContextObservationsTcpRest
import StackProofs.Top.Glue.PollPublicClockContextObservationsWake
import StackProofs.Top.Glue.PollEntryAdmittedClockBundle
import StackProofs.Top.Glue.PollConfiguredNativeAdmissionCore
import StackProofs.Top.Glue.PollCachedGuardsCache
import StackProofs.Top.Glue.PollPublicTcpLifecycleRingBridge
import StackProofs.Top.Glue.PollPublicUdpLifecycleHandlesCore
import TcpLayer.Top.Calls.HalfOpenArmed
import TcpLayer.Top.Wake.ReachedRow

/-! # What a reached state gives the wake reads

`tcp_host_sound_of_open_resolution` reads the facts the TCP deadline needs from
the reached TCP relation. `AdmittedStagedOuter.layer_wakes` gives the deadlines
of all four layers at a reached state, also while a Link clock step is staged. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_link fictionet_layer_ip fictionet_layer_udp
open Machines Machines.Calls Machines.Storage
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer)

set_option autoImplicit false

namespace StackGlue.Poll

/-- The reached TCP relation gives the facts the TCP deadline needs. -/
theorem tcp_host_sound_of_open_resolution
    {TM B G C O : Type} {mem : fictionet_layer_tcp.memory.Memory TM B G C O}
    {tcpLaws : TcpLayerTopInv.TcpStorageLaws mem}
    {tcpCfg : fictionet_layer_tcp.memory.Config} {tcpKey : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {t : fictionet_layer_tcp.Tcp TM B G C O} {g₃ h₃}
    (rel : TcpLayerTopJoin.OpenResolutionRelWithSettle mem tcpLaws tcpCfg tcpKey cookieKey deviceMtu t g₃ h₃) :
    TcpHostSound mem t := by
  have armed := fun count i row counted inside read =>
    TcpTop.half_open_armed (count := count) (at_ := i) (row := row) rel counted inside read
  obtain ⟨_, _, top, _, _, _, _⟩ := rel
  obtain ⟨_, _, hRowsPlus, _, _⟩ := top.witness
  obtain ⟨n, hCnt, _⟩ := hRowsPlus.1.count_ok
  refine ⟨⟨n, hCnt⟩, top.clock_inv.clock_lt_far, ?_, fun i row hRow => ?_, armed⟩
  · exact ⟨_, (TcpLayerTopInv.owedLaw tcpLaws).as_ref t.owed, top.clock_inv.owed_cap_pos⟩
  · have hLt : i.val < n.val := by
      by_contra hGe
      have hNone := tcpLaws.rows.2.2.1 t.rows n i hCnt (by omega)
      rw [hRow] at hNone
      cases Library.ok_inj hNone
    exact TcpTop.row_sound top.toRel ⟨n, hCnt, hLt, hRow⟩

/-- The same facts for a host whose rows read the same. -/
theorem TcpHostSound.of_rowsAgree {TM B G C O : Type} {mem : fictionet_layer_tcp.memory.Memory TM B G C O}
    {host : fictionet_layer_tcp.Tcp TM B G C O} {other : C}
    (same : RowsAgree mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst host.rows other)
    (sound : TcpHostSound mem { host with rows := other }) : TcpHostSound mem host := by
  obtain ⟨⟨n, count⟩, clock, ring, rows, armed⟩ := sound
  exact ⟨⟨n, same.count.trans count⟩, clock, ring, fun i row read => rows i row ((same.row i).symm.trans read),
    fun n i row counted inside read => armed n i row (same.count.symm.trans counted) inside ((same.row i).symm.trans read)⟩

/-- Link always answers a deadline. -/
theorem link_wake_ok (link : StackDriven.LinkState) :
    ∃ wake, fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake
      fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
      link = ok wake := by
  obtain ⟨far1, farRun, farVal⟩ := Library.ok_of_spec
    (U64.sub_spec (x := core.num.U64.MAX) (y := 1#u64) (by decide))
  have settled : ∃ wake, fictionet_layer_link.Link.wake_deferred
      fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
      link = ok wake := by
    unfold fictionet_layer_link.Link.wake_deferred
    repeat' split
    all_goals first | exact ⟨_, rfl⟩ | rw [farRun, Std.bind_ok]
    split
    · rename_i low
      have low : link.now.val < far1.val := low
      have top : far1.val ≤ U64.max := by scalar_tac
      have one : (1#u64 : U64).val = 1 := rfl
      obtain ⟨next, run, _⟩ := Library.ok_of_spec
        (U64.add_spec (x := link.now) (y := 1#u64) (by omega))
      exact ⟨next, run⟩
    · exact ⟨_, rfl⟩
  have now : ∃ b, fictionet_layer_link.Link.deferred_now
      fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
      link = ok b := by
    unfold fictionet_layer_link.Link.deferred_now
    split <;> exact ⟨_, rfl⟩
  obtain ⟨b, now⟩ := now
  unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake
  simp only [now, Std.bind_ok]
  repeat' split
  all_goals first | exact settled | exact ⟨_, rfl⟩ | (simp only [Std.bind_ok]; repeat' split)
  all_goals first | exact settled | exact ⟨_, rfl⟩

section Staged

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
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
variable {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ → List UdpLayerTop.UdpPullHistoryItem → Prop}
variable {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "UdpMem" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- The IP, TCP and UDP relations of a reached state, staged or not. -/
theorem AdmittedStagedOuter.upper_relations
    {bundleInitial : Layers} {deviceMtu : U32}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn TcpMem deviceMtu)
      (UdpLayerTop.udpApiWithPull UdpMem (StackDriven.udpApi UdpMem))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    {linkLaws : LinkStagedClockLaws R MB Rel₁} {stack : Stack R MB} {j : Layers}
    (staged : AdmittedStagedOuter bundle linkLaws stack j) :
    (∃ g₂ h₂, Rel₂ j.lower.upper g₂ h₂) ∧ (∃ g₃ h₃, Rel₃ j.upper.first g₃ h₃) ∧
      ∃ g₄ h₄, Rel₄ j.upper.second g₄ h₄ := by
  rcases staged with stable | ⟨_, _, stable⟩ <;>
  · obtain ⟨_, _, _, ⟨_, ⟨_, _, _, ⟨_, atIp⟩, _⟩, _⟩, ⟨_, _, ⟨_, atTcp⟩, ⟨_, atUdp⟩, _⟩, _⟩ := stable
    exact ⟨⟨_, _, atIp⟩, ⟨_, _, atTcp⟩, ⟨_, _, atUdp⟩⟩

/-- At a reached state every layer answers a deadline. -/
theorem AdmittedStagedOuter.layer_wakes
    {bundleInitial : Layers} {deviceMtu : U32}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn TcpMem deviceMtu)
      (UdpLayerTop.udpApiWithPull UdpMem (StackDriven.udpApi UdpMem))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    {linkLaws : LinkStagedClockLaws R MB Rel₁} {s : iface.InterfaceOf R MB} {ss : Socks} {control : Control}
    {j : Layers} (related : RelatedByRows TcpRows s ss control j)
    (staged : AdmittedStagedOuter bundle linkLaws s.stack j) :
    ∃ lower tcpWake udpWake, Stack.lower_wake s.stack = ok lower ∧ tcpHostWake tcp ss = ok tcpWake ∧
      udpLayerWake udp ss = ok udpWake := by
  obtain ⟨⟨_, _, atIp⟩, ⟨_, _, atTcp⟩, _, _, atUdp⟩ := staged.upper_relations
  obtain ⟨ipWake, ipRead, _⟩ := bundle.m₂.wake atIp
  obtain ⟨tcpWake, tcpRead, _⟩ := bundle.m₃.wake atTcp
  obtain ⟨udpWake, udpRead, _⟩ := bundle.m₄.wake atUdp
  obtain ⟨linkWake, linkRead⟩ := link_wake_ok s.stack.link
  rw [related.2] at ipRead tcpRead udpRead
  have ipRead : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake
      (IpArena.Insts.Fictionet_layer_ipMemoryMemoryArrayCidr44ArrayCidr64ArrayRoute48ArrayRoute68ArraySlot4ArrayU8RArrayMessage4ArrayU8MBArrayPathMtu461ArrayPmtu661 R MB)
      s.stack.ip = ok ipWake := ipRead
  refine ⟨if linkWake < ipWake then linkWake else ipWake, tcpWake, udpWake, ?_, ?_, udpRead⟩
  · rw [StackEffect.lower_wake_eq, linkRead, Std.bind_ok, ipRead, Std.bind_ok]; split <;> rfl
  · exact (TcpLayerTop.wake_rows related.1).trans tcpRead

/-- While no UDP socket is named, the UDP layer has no deadline. -/
theorem udp_idle_of_table {ss : Socks}
    (udpRows : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (table : UdpSocketTableInv udp ss.udp) (none : ss.udp.count = 0#usize) :
    udpLayerWake udp ss = ok core.num.U64.MAX := by
  obtain ⟨_, read, _⟩ := table.count
  exact udp_idle_wake_of_no_named_empty udp udpRows read table.toUdpNoNamedEmpty none

end Staged

#print axioms tcp_host_sound_of_open_resolution
#print axioms AdmittedStagedOuter.layer_wakes
#print axioms udp_idle_of_table

end StackGlue.Poll
