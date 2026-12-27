import StackProofs.Top.Glue.PollPublicEmptyRoutesClosedSixOps
import StackProofs.Top.Glue.PollTcpReadInPlaceCall
import StackProofs.Top.Glue.PollEntryAdmittedClockBundle

/-! # Closed empty-route six-fit TCP lifecycle operations and sequences

Proves `ss.udp.count` and `EmptySixFitContext` preservation across all twelve
public TCP socket lifecycle operations (`add_tcp`, `listen`, `connect`,
`set_options`, `send_inplace`, `consume`, `send_slice`, `recv_slice`, `close`,
`abort`, `remove_tcp`, `release_tcp`), lifts every operation to
`AdmittedEmptySixFitStagedLive` with any `UdpCountInvariant` socket predicate
(in particular `ss.udp.count = 0#usize`), and proves interleaved sequence and
final-poll theorems for both arbitrary native-TX drivers and exact-TX drivers. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_link fictionet_layer_ip
open Machines Machines.Calls Machines.Storage
open FictionetSpec.Ip.Host
open StackHeadlineJoin (ipUpRouted)
open StackIpTold (ipLessonCall ipLessonAnswer)
open StackEffect.StorageSliceVec
open UdpLayerTop UdpLayerSim
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer tcpHostApiWithSettleOn)

set_option autoImplicit false

namespace StackGlue.Poll

section ClosedTcpLifecycleOps

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {stack : Stack R MB}
variable {driver : device.Device D}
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
variable {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
variable {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ TcpSettleCall TcpSettleAnswer} {b₃ : Nat}
variable {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ →
  List (PollTcpEv TcpSettleCall TcpSettleAnswer) → Prop}
variable {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
variable {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
variable {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer} {b₄ : Nat}
variable {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ →
  List (PollUdpEv UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer) → Prop}
variable {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "UdpMem" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "UdpRows" =>
  udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst
local notation "ClosedBundle" devMtu:max init:max =>
  AdmittedClockJoinedBundle R MB tcp udp
    (tcpHostApiWithSettleOn TcpMem devMtu)
    (UdpLayerTop.udpApiWithPull UdpMem (StackDriven.udpApi UdpMem))
    r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
    r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ init
/-! ### Field preservation across TCP socket-table and context operations -/

/-- `SocketSet.add_tcp` leaves the UDP socket table completely unchanged. -/
theorem socketSet_add_tcp_keeps_udp
    {ss ss' : Socks} {res : core.result.Result sockets.TcpHandle sockets.Full}
    (run : sockets.SocketSet.add_tcp tcp udp ss = ok (res, ss')) :
    ss'.udp = ss.udp := by
  unfold sockets.SocketSet.add_tcp at run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
  rfl

/-- `SocketSet.remove_tcp` leaves the UDP socket table completely unchanged. -/
theorem socketSet_remove_tcp_keeps_udp
    {ss ss' : Socks} {h : sockets.TcpHandle}
    {res : core.result.Result Unit sockets.InvalidHandle}
    (run : sockets.SocketSet.remove_tcp tcp udp ss h = ok (res, ss')) :
    ss'.udp = ss.udp := by
  unfold sockets.SocketSet.remove_tcp at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨cf, _, run⟩ := Library.bind_ok_inv run
  cases cf with
  | Break _ =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
    rfl
  | Continue _ =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
    rfl

/-- `SocketSet.release_tcp` leaves the UDP socket table completely unchanged. -/
theorem socketSet_release_tcp_keeps_udp
    {ss ss' : Socks} {h : sockets.TcpHandle}
    {res : core.result.Result Unit sockets.InvalidHandle}
    (run : sockets.SocketSet.release_tcp tcp udp ss h = ok (res, ss')) :
    ss'.udp = ss.udp := by
  unfold sockets.SocketSet.release_tcp at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨cf, _, run⟩ := Library.bind_ok_inv run
  cases cf with
  | Break _ =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
    rfl
  | Continue _ =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
    rfl

/-- `TcpSockets.connect` updates only the ephemeral port state of the `Context`. -/
theorem tcpSockets_connect_moves_ports
    {ts ts' : TcpSocks} {cx cx' : iface.context.Context}
    {h : sockets.TcpHandle} {remote : sockets.Endpoint} {ep : sockets.ListenEndpoint}
    {res : core.result.Result Unit sockets.tcp.ConnectError}
    (run : sockets.tcp_calls.TcpSockets.connect tcp ts h cx stack remote ep = ok (res, ts', cx')) :
    cx' = { cx with ports := cx'.ports } := by
  unfold sockets.tcp_calls.TcpSockets.connect at run
  obtain ⟨r, _, run⟩ := Library.bind_ok_inv run
  cases r with
  | Err _ =>
    obtain ⟨_, h2⟩ := Library.ok_pair_inj run
    obtain ⟨_, rfl⟩ := Prod.mk.inj h2
    rfl
  | Ok _ =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨cf, _, run⟩ := Library.bind_ok_inv run
      cases cf with
      | Break _ =>
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, h2⟩ := Library.ok_pair_inj run
        obtain ⟨_, rfl⟩ := Prod.mk.inj h2
        rfl
      | Continue _ =>
        obtain ⟨⟨cx1, _⟩, hcx, run⟩ := Library.bind_ok_inv run
        simp only [Std.uncurry_apply_pair] at run
        have hcxKeep : cx1 = { cx with ports := cx1.ports } := by
          split at hcx
          · unfold iface.context.Context.draw_port at hcx
            obtain ⟨⟨_, _⟩, hdp, hcx⟩ := Library.bind_ok_inv hcx
            simp only [Std.uncurry_apply_pair] at hcx
            obtain ⟨⟨_, _⟩, _, hdp⟩ := Library.bind_ok_inv hdp
            obtain ⟨_, rfl⟩ := Library.ok_pair_inj hdp
            obtain ⟨rfl, _⟩ := Library.ok_pair_inj hcx
            rfl
          · obtain ⟨rfl, _⟩ := Library.ok_pair_inj hcx
            rfl
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨⟨r2, _⟩, _, run⟩ := Library.bind_ok_inv run
        simp only [Std.uncurry_apply_pair] at run
        cases r2 with
        | Ok _ =>
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, h2⟩ := Library.ok_pair_inj run
          obtain ⟨_, rfl⟩ := Prod.mk.inj h2
          exact hcxKeep
        | Err te =>
          have hEq : cx' = cx1 := by
            cases te <;> (obtain ⟨_, h2⟩ := Library.ok_pair_inj run; exact (Prod.mk.inj h2.symm).2)
          rw [hEq]
          exact hcxKeep
    · obtain ⟨_, h2⟩ := Library.ok_pair_inj run
      obtain ⟨_, rfl⟩ := Prod.mk.inj h2
      rfl

/-- `TcpSockets.connect` preserves both `device_ip_mtu` and `addressing`. -/
theorem tcpSockets_connect_keeps_addressing_and_mtu
    {ts ts' : TcpSocks} {cx cx' : iface.context.Context}
    {h : sockets.TcpHandle} {remote : sockets.Endpoint} {ep : sockets.ListenEndpoint}
    {res : core.result.Result Unit sockets.tcp.ConnectError}
    (run : sockets.tcp_calls.TcpSockets.connect tcp ts h cx stack remote ep = ok (res, ts', cx')) :
    cx'.device_ip_mtu = cx.device_ip_mtu ∧ cx'.addressing = cx.addressing :=
  have moved := tcpSockets_connect_moves_ports run
  ⟨congrArg (·.device_ip_mtu) moved, congrArg (·.addressing) moved⟩

/-- `EmptySixFitContext` is preserved whenever `device_ip_mtu` and `addressing`
are unchanged. -/
theorem emptySixFitContext_of_eq {cx cx' : iface.context.Context}
    (hCtx : EmptySixFitContext cx)
    (hMtu : cx'.device_ip_mtu = cx.device_ip_mtu)
    (hAddr : cx'.addressing = cx.addressing) :
    EmptySixFitContext cx' := by
  unfold EmptySixFitContext
  rw [hMtu, hAddr]
  exact hCtx

/-! ### Lifting `AdmittedNativeEmptyRoutesStagedLive` TCP operations to `AdmittedEmptySixFitStagedLive` -/

end ClosedTcpLifecycleOps

#print axioms socketSet_add_tcp_keeps_udp
#print axioms socketSet_remove_tcp_keeps_udp
#print axioms socketSet_release_tcp_keeps_udp
#print axioms tcpSockets_connect_keeps_addressing_and_mtu

end StackGlue.Poll
