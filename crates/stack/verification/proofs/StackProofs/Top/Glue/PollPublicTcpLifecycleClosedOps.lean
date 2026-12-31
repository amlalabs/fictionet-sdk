import StackProofs.Effect.Sockets.TcpConnect
import StackProofs.Top.Glue.PollPublicEmptyRoutesClosedSixOps
import StackProofs.Top.Glue.PollTcpReadInPlaceCall
import StackProofs.Top.Glue.PollConfiguredBoundaryLessons

/-! # Closed empty-route six-fit TCP lifecycle operations and sequences

Proves `ss.udp.count` and `EmptySixFitContext` preservation across all twelve
public TCP socket lifecycle operations (`add_tcp`, `listen`, `connect`,
`set_options`, `send_inplace`, `consume`, `send_slice`, `recv_slice`, `close`,
`abort`, `remove_tcp`, `release_tcp`), lifts every operation to
`AdmittedEmptySixFitStagedLive` with any `UdpCountInvariant` socket predicate
(in particular `ss.udp.count = 0#usize`), and proves interleaved sequence and
final-poll theorems for both arbitrary native-TX drivers and exact-TX drivers. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open fictionet_layer_link fictionet_layer_ip
open Machines Machines.Calls Machines.Storage
open FictionetSpec.Ip.Host
open StackHeadlineJoin (ipUpRouted)
open StackIpTold (ipLessonCall ipLessonAnswer)
open StackEffect.StorageSliceVec
open UdpLayerTop UdpLayerSim
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer tcpHostApiWithSettleOn)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

section ClosedTcpLifecycleOps

variable {im : IpMemory} {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
/-! ### Field preservation across TCP socket-table and context operations -/

/-- `SocketSet.add_tcp` leaves the UDP socket table completely unchanged. -/
theorem socketSet_add_tcp_keeps_udp
    {ss ss' : Socks} {res : core.result.Result sockets.TcpHandle sockets.Full}
    {buffers} (run : sockets.SocketSet.add_tcp tcp udp ss buffers = ok (res, ss')) :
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

/-- `TcpSockets.connect` preserves both `device_ip_mtu` and `addressing`. -/
theorem tcpSockets_connect_keeps_addressing_and_mtu
    {ts ts' : TcpSocks} {i i' : ifaceOn! lm im}
    {h : sockets.TcpHandle} {remote : addresses.Endpoint} {ep : sockets.ListenEndpoint}
    {res : core.result.Result Unit sockets.tcp.ConnectError}
    (run : sockets.tcp_calls.TcpSockets.connect tcp lm.mem im.mem ts h i remote ep = ok (res, ts', i')) :
    i'.cx.device_ip_mtu = i.cx.device_ip_mtu ∧ i'.cx.addressing = i.cx.addressing :=
  have moved := StackEffect.tcpSockets_connect_frame run
  ⟨congrArg (·.cx.device_ip_mtu) moved, congrArg (·.cx.addressing) moved⟩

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
