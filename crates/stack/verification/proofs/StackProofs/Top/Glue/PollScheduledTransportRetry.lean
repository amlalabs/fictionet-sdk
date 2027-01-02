import StackProofs.Top.Glue.PollTransportChoice
import StackProofs.Top.Glue.PollUdpRetryOperations
import StackProofs.Top.Glue.PollTcpRetryOperations
import StackProofs.Top.Glue.PollTransportRetryPair
import StackProofs.Top.Glue.PollUpperRetry

/-! Replay native retry operations in the joined scheduler. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open Machines.Calls
open StackDriven.Prepare (networkTakes transportsTakes ipLayer)
open fictionet_interface_packets (Frame)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : fictionet_core.Time}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState lm im D TM UM TE UE B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst

/-- The request is for the link: its destination is not the host itself. -/
def ForLink (s : stackOn! lm im) (rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) : Prop :=
  tx.Stack.turns_back lm.mem im.mem s rq.destination = ok false

private theorem scheduled_tcp_retry_of_network_operations
    {before after : State} (control : Control)
    (ops : TcpRetryNetworkOps tcp before.ifaceState after.ifaceState before.sockets after.sockets
      control.networkPending) :
    ∃ turn, UpperRetry (networkTakes lm im).LayerInst (transportsTakes Tcp Udp).LayerInst (ForLink before.ifaceState.stack)
      (joinedView before.ifaceState before.sockets (control.choose .First)) before.ifaceState.stack.last_now
      (joinedView after.ifaceState after.sockets { control with turn, chosen := .First, transportPending := .Nothing }) := by
  cases ops with
  | @deferred _ _ _ _ token prepare header want resolve wait defer sockets =>
    obtain ⟨pairPrepare, pairWait, pairDefer⟩ :=
      preferred_tcp_retry_deferral_pair (tcp := tcp) (udp := udp) control.holder token prepare wait defer
    have ran := UpperRetry.waited (goes := ForLink before.ifaceState.stack)
      (s := joinedView before.ifaceState before.sockets (control.choose .First))
      pairPrepare header want resolve pairWait pairDefer
    exact ⟨.First, by simpa only [joinedView, Control.choose, socketPair, sockets] using ran⟩
  | refused prepare header unsent link ip sockets away =>
    obtain ⟨pairPrepare, pairUnsent⟩ :=
      preferred_tcp_retry_refusal_pair (tcp := tcp) (udp := udp) control.holder prepare unsent
    have ran := UpperRetry.refused (goes := ForLink before.ifaceState.stack)
      (s := joinedView before.ifaceState before.sockets (control.choose .First))
      pairPrepare header pairUnsent away
    exact ⟨.Second, by simpa only [joinedView, Control.choose, socketPair, link, ip, sockets] using ran⟩

private theorem scheduled_udp_retry_of_network_operations
    {before after : State} (control : Control)
    (ops : UdpRetryNetworkOps udp before.ifaceState after.ifaceState before.sockets after.sockets
      control.networkPending) :
    ∃ turn, UpperRetry (networkTakes lm im).LayerInst (transportsTakes Tcp Udp).LayerInst (ForLink before.ifaceState.stack)
      (joinedView before.ifaceState before.sockets (control.choose .Second)) before.ifaceState.stack.last_now
      (joinedView after.ifaceState after.sockets { control with turn, chosen := .Second, transportPending := .Nothing }) := by
  cases ops with
  | @deferred _ _ _ _ token prepare header want resolve wait defer sockets =>
    obtain ⟨pairPrepare, pairWait, pairDefer⟩ :=
      preferred_udp_retry_deferral_pair (tcp := tcp) (udp := udp) control.holder token prepare wait defer
    have ran := UpperRetry.waited (goes := ForLink before.ifaceState.stack)
      (s := joinedView before.ifaceState before.sockets (control.choose .Second))
      pairPrepare header (.inl want) resolve pairWait pairDefer
    exact ⟨.Second, by simpa only [joinedView, Control.choose, socketPair, sockets] using ran⟩
  | @putOff _ _ _ _ token prepare header resolve wait defer link ip _ sockets =>
    obtain ⟨pairPrepare, pairWait, pairDefer⟩ :=
      preferred_udp_retry_deferral_pair (tcp := tcp) (udp := udp) control.holder token prepare wait defer
    have ran := UpperRetry.waited (goes := ForLink before.ifaceState.stack)
      (s := joinedView before.ifaceState before.sockets (control.choose .Second))
      pairPrepare header (.inr rfl) resolve pairWait pairDefer
    exact ⟨.Second, by simpa only [joinedView, Control.choose, socketPair, link, ip, sockets] using ran⟩
  | refused prepare header unsent link ip sockets away =>
    obtain ⟨pairPrepare, pairUnsent⟩ :=
      preferred_udp_retry_refusal_pair (tcp := tcp) (udp := udp) control.holder prepare unsent
    have ran := UpperRetry.refused (goes := ForLink before.ifaceState.stack)
      (s := joinedView before.ifaceState before.sockets (control.choose .Second))
      pairPrepare header pairUnsent away
    exact ⟨.First, by simpa only [joinedView, Control.choose, socketPair, link, ip, sockets] using ran⟩

/-- The packet of the transport whose turn it is, is for the host itself, and IP refuses it. -/
def TurnRefusedInside (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr) (turn : layer.Turn)
    (before after : State) : Prop :=
  match turn with
  | .First => TcpRefusedInside tcp before.ifaceState before.sockets after.ifaceState after.sockets
  | .Second => UdpRefusedInside udp before.ifaceState before.sockets after.ifaceState after.sockets

/-- The selected native retry writes the exact joined transport and network
states, preserves any network reservation, and leaves the device unchanged. Only a packet for the host itself that IP
refuses is no retry of the joined layers. -/
theorem scheduled_upper_retry_of_native_step
    {isIp : Bool} {before after : State} {turn : layer.Turn} (control : Control)
    (step : (match turn with
      | .First => iface.egress.InterfaceOf.tcp_step isIp lm.mem im.mem driver tcp udp before.ifaceState now before.dev before.sockets
      | .Second => iface.egress.InterfaceOf.udp_step isIp lm.mem im.mem driver tcp udp before.ifaceState now before.dev before.sockets) =
        ok (.Retry, after.toTuple))
    (headerBound : isIp = false → ∀ req (header : layer.Header (Frame U32)),
      (ipLayer im).header before.ifaceState.stack.ip req =
        ok (.Now header, before.ifaceState.stack.ip) → header.len.val ≤ U32.max)
    (outside : ∀ {rq},
      fictionet_layer_ip.Ip.header_inside (StackEffect.Tx.ipMem im) before.ifaceState.stack.ip rq = ok .Later →
      (ipLayer im).header before.ifaceState.stack.ip rq = ok (.Later, before.ifaceState.stack.ip)) :
    after.dev = before.dev ∧
      (TurnRefusedInside tcp udp turn before after ∨
        ∃ next, UpperRetry (networkTakes lm im).LayerInst (transportsTakes Tcp Udp).LayerInst (ForLink before.ifaceState.stack)
        (joinedView before.ifaceState before.sockets (control.choose turn)) before.ifaceState.stack.last_now
        (joinedView after.ifaceState after.sockets { control with turn := next, chosen := turn, transportPending := .Nothing })) := by
  cases turn with
  | First =>
    exact ⟨(tcp_step_retry_frame_and_handoff_state step).2.1,
      ((tcp_retry_network_operations (tcp_step_retry_operations step) control.networkPending headerBound).elim
        (TcpUnheaded.network · outside _) .inr).imp_right (scheduled_tcp_retry_of_network_operations control)⟩
  | Second =>
    exact ⟨(udp_step_retry_frame_and_handoff_state isIp driver tcp udp step).2.1,
      ((udp_retry_network_operations (udp_step_retry_operations isIp driver tcp udp step) control.networkPending
        headerBound).elim (UdpUnheaded.network · outside _) .inr).imp_right
        (scheduled_udp_retry_of_network_operations control)⟩

end StackGlue.Poll
