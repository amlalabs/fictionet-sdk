import StackProofs.Top.Glue.PollPublicRun
import StackProofs.Top.Glue.PollReceivePrep
import StackProofs.Top.Glue.PollReceivePrepBootstrap
import StackProofs.Top.Glue.PollReceivePrepPull
import StackProofs.Top.Glue.PollEntryPrefixArrive
import StackProofs.Top.Glue.PollEntryPrefixPull
import StackProofs.Top.Glue.PollEntryMedium
import StackProofs.Effect.Stack.ConfigGen
import StackProofs.Effect.Stack.IsIpMedium
import StackProofs.Top.Glue.ClockedSockets

/-! # What the steps before the egress need of the joined layers, and the state they leave -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B Runs Rows Owed Meta Payload UdpRows Addresses : Type}

private abbrev tcpRows (tcp : sockets.TcpMemory TM TE B Runs Rows Owed) :=
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "EInput" => PollEgressInput R MB D TM UM TE UE B Runs Rows Owed Meta Payload UdpRows Addresses
local notation "Layers" => Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses
local notation "Socks" => sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses

/-- All egress-entry invariants established by `pollBeforeEgress`. -/
structure EgressEntryInv
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    (Live : iface.InterfaceOf R MB → Socks → Control → Layers → Prop)
    (controlStart : Control) (input : EInput) (control : Control) (joined : Layers) : Prop where
  related : Related input.state.ifaceState input.state.sockets control joined
  relatedByRows : RelatedByRows (tcpRows tcp) input.state.ifaceState input.state.sockets control joined
  mediumMatch :
    (input.isIp = true → input.state.ifaceState.stack.link.medium = .Ip) ∧
    (input.isIp = false → input.state.ifaceState.stack.link.medium = .Ethernet)
  nowEq : input.state.ifaceState.now = input.now
  lastNowLeMax : input.state.ifaceState.stack.last_now ≤ facade.MAX_INSTANT_MS
  clockMicros : fictionet_core.clock.micros_to_ms input.now.micros = ok input.state.ifaceState.stack.last_now
  changedFalse : input.state.ifaceState.changed = false
  linkDueSynced :
    input.state.ifaceState.stack.link_due.val =
      min input.state.ifaceState.stack.link.due.val input.state.ifaceState.stack.link.arp_due.val
  tooBigQuiet :
    input.state.sockets.tcp.host.too_big = none ∧ input.state.sockets.udp.udp.too_big = none
  tcpReportsQuiet : input.state.sockets.tcp.host.reports_owed = false
  udpEmptySpec : input.udpEmpty = true →
    input.state.sockets.udp.udp.send_error = none ∧
    sockets.udp.UdpSockets.waiting udp input.state.sockets.udp = ok false
  pendingKept :
    control.networkPending = controlStart.networkPending ∧
    control.transportPending = controlStart.transportPending
  live : Live input.state.ifaceState input.state.sockets control joined

/-- Read the native IP-medium flag as a fact about the link medium. -/
theorem is_ip_medium_spec {st : Stack R MB} {isIp : Bool}
    (h : Stack.is_ip_medium st = ok isIp) :
    (isIp = true → st.link.medium = .Ip) ∧ (isIp = false → st.link.medium = .Ethernet) := by
  simp only [StackEffect.is_ip_medium_eq] at h
  cases hm : st.link.medium with
  | Ip =>
    simp only [hm, ok.injEq] at h
    subst isIp
    exact ⟨fun _ => rfl, (fun hc => by cases hc)⟩
  | Ethernet =>
    simp only [hm, ok.injEq] at h
    subst isIp
    exact ⟨(fun hc => by cases hc), fun _ => rfl⟩

end StackGlue.Poll
