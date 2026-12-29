import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollTransportChoice
import StackProofs.Top.Glue.PollUdpRetryOperations
import StackProofs.Top.Glue.PollTcpRetryOperations
import StackProofs.Top.Glue.PollTransportRetryPair
import StackProofs.Top.Glue.PollUpperRetry

/-! Replay native retry operations in the joined scheduler. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Calls
open StackDriven.Prepare (networkTakes transportsTakes ipLayer)
open fictionet_interface_packets (Frame)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState lm R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst

private theorem scheduled_tcp_retry_of_network_operations
    {before after : State} (control : Control)
    (ops : TcpRetryNetworkOps tcp before.ifaceState after.ifaceState before.sockets after.sockets
      control.networkPending) :
    UpperRetry (networkTakes lm R MB).LayerInst (transportsTakes Tcp Udp).LayerInst
      (joinedView (before.chooseTransport .First).ifaceState before.sockets control) before.ifaceState.stack.last_now
      (joinedView after.ifaceState after.sockets { control with transportPending := .Nothing }) := by
  cases ops with
  | @deferred _ _ _ _ token prepare header want resolve wait defer turn sockets =>
    obtain ⟨pairPrepare, pairWait, pairDefer⟩ :=
      preferred_tcp_retry_deferral_pair (tcp := tcp) (udp := udp) control.holder token prepare wait defer
    have ran := UpperRetry.waited
      (s := joinedView (before.chooseTransport .First).ifaceState before.sockets control)
      pairPrepare header want resolve pairWait pairDefer
    simpa only [joinedView, socketPair, turn, sockets] using ran
  | refused prepare header unsent link ip turn sockets =>
    obtain ⟨pairPrepare, pairUnsent⟩ :=
      preferred_tcp_retry_refusal_pair (tcp := tcp) (udp := udp) control.holder prepare unsent
    have ran := UpperRetry.refused
      (s := joinedView (before.chooseTransport .First).ifaceState before.sockets control)
      pairPrepare header pairUnsent
    simpa only [joinedView, socketPair, link, ip, turn, sockets] using ran

private theorem scheduled_udp_retry_of_network_operations
    {before after : State} (control : Control)
    (ops : UdpRetryNetworkOps udp before.ifaceState after.ifaceState before.sockets after.sockets
      control.networkPending) :
    UpperRetry (networkTakes lm R MB).LayerInst (transportsTakes Tcp Udp).LayerInst
      (joinedView (before.chooseTransport .Second).ifaceState before.sockets control) before.ifaceState.stack.last_now
      (joinedView after.ifaceState after.sockets { control with transportPending := .Nothing }) := by
  cases ops with
  | @deferred _ _ _ _ token prepare header want resolve wait defer turn sockets =>
    obtain ⟨pairPrepare, pairWait, pairDefer⟩ :=
      preferred_udp_retry_deferral_pair (tcp := tcp) (udp := udp) control.holder token prepare wait defer
    have ran := UpperRetry.waited
      (s := joinedView (before.chooseTransport .Second).ifaceState before.sockets control)
      pairPrepare header (.inl want) resolve pairWait pairDefer
    simpa only [joinedView, socketPair, turn, sockets] using ran
  | @putOff _ _ _ _ token prepare header resolve wait defer link ip turn _ sockets =>
    obtain ⟨pairPrepare, pairWait, pairDefer⟩ :=
      preferred_udp_retry_deferral_pair (tcp := tcp) (udp := udp) control.holder token prepare wait defer
    have ran := UpperRetry.waited
      (s := joinedView (before.chooseTransport .Second).ifaceState before.sockets control)
      pairPrepare header (.inr rfl) resolve pairWait pairDefer
    simpa only [joinedView, socketPair, link, ip, turn, sockets] using ran
  | refused prepare header unsent link ip turn sockets =>
    obtain ⟨pairPrepare, pairUnsent⟩ :=
      preferred_udp_retry_refusal_pair (tcp := tcp) (udp := udp) control.holder prepare unsent
    have ran := UpperRetry.refused
      (s := joinedView (before.chooseTransport .Second).ifaceState before.sockets control)
      pairPrepare header pairUnsent
    simpa only [joinedView, socketPair, link, ip, turn, sockets] using ran

/-- The selected native retry writes the exact joined transport and network
states, preserves any network reservation, and leaves the device unchanged. -/
theorem scheduled_upper_retry_of_native_step
    {isIp : Bool} {before after : State} {turn : layer.Turn} (control : Control)
    (step : (match turn with
      | .First => iface.egress.InterfaceOf.tcp_step isIp lm.mem driver tcp udp before.ifaceState now before.dev before.sockets
      | .Second => iface.egress.InterfaceOf.udp_step isIp lm.mem driver tcp udp before.ifaceState now before.dev before.sockets) =
        ok (.Retry, after.toTuple))
    (headerBound : isIp = false → ∀ req (header : layer.Header (Frame U32)),
      (ipLayer R MB).header before.ifaceState.stack.ip req =
        ok (.Now header, before.ifaceState.stack.ip) → header.len.val ≤ U32.max) :
    after.dev = before.dev ∧
      UpperRetry (networkTakes lm R MB).LayerInst (transportsTakes Tcp Udp).LayerInst
        (joinedView (before.chooseTransport turn).ifaceState before.sockets control) before.ifaceState.stack.last_now
        (joinedView after.ifaceState after.sockets { control with transportPending := .Nothing }) := by
  cases turn with
  | First =>
    exact ⟨(tcp_step_retry_frame_and_handoff_state step).2.1,
      scheduled_tcp_retry_of_network_operations control
        (tcp_retry_network_operations (tcp_step_retry_operations step) control.networkPending headerBound)⟩
  | Second =>
    exact ⟨(udp_step_retry_frame_and_handoff_state isIp driver tcp udp step).2.1,
      scheduled_udp_retry_of_network_operations control
        (udp_retry_network_operations (udp_step_retry_operations isIp driver tcp udp step)
          control.networkPending headerBound)⟩

end StackGlue.Poll
