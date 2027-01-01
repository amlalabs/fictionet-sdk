import StackProofs.Top.Glue.PollTransportChoice
import StackProofs.Top.Glue.PollUdpRetryClock
import StackProofs.Top.Glue.PollTcpFallbackPrep

/-! Replay the addressed UDP step when the native scheduler skips TCP. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open fictionet_interface_datagrams (IpSend)
open fictionet_interface_packets (Frame)
open Machines.Calls Machines.Storage
open StackDriven.Prepare (networkTakes)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : fictionet_core.Time}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState lm im D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint lm im D TM UM TE UE B G C O U P Rows Addr
local notation "Layers" => Joined lm im TM UM B G C O U P Rows Addr
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "TransportOps" => StackDriven.Prepare.transportsTakes
  tcp.fictionet_layer_tcpmemoryMemoryInst udp.fictionet_layer_udpmemoryMemoryInst
local notation "TcpRows" => tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- An actual UDP offer selects the UDP turn before any lower-layer action. -/
theorem udp_step_with_preferred_turn (isIp : Bool) {ready : State}
    {offer : layer.Header (IpSend U32 fictionet_interface_datagrams.Leading)} {next : fictionet_layer_udp.Udp UM U P Rows Addr}
    (prepared : (udpLayer Udp).prepare ready.sockets.udp.udp ready.ifaceState.stack.last_now =
      ok (some offer, next)) :
    iface.egress.InterfaceOf.udp_step isIp lm.mem im.mem driver tcp udp
      (ready.chooseTransport .Second).ifaceState now ready.dev ready.sockets =
    iface.egress.InterfaceOf.udp_step isIp lm.mem im.mem driver tcp udp ready.ifaceState now ready.dev ready.sockets := by
  have read : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare
      Udp ready.sockets.udp.udp ready.ifaceState.stack.last_now = ok (some offer, next) := prepared
  have ip : tx.Stack.prepare_udp_ip lm.mem im.mem Udp { ready.ifaceState.stack with turn := .Second } ready.sockets.udp.udp =
      tx.Stack.prepare_udp_ip lm.mem im.mem Udp ready.ifaceState.stack ready.sockets.udp.udp := by
    unfold tx.Stack.prepare_udp_ip
    dsimp only
    simp only [read, bind_ok, uncurry_apply_pair]
  have eth : tx.Stack.prepare_udp_eth lm.mem im.mem Udp { ready.ifaceState.stack with turn := .Second } ready.sockets.udp.udp =
      tx.Stack.prepare_udp_eth lm.mem im.mem Udp ready.ifaceState.stack ready.sockets.udp.udp := by
    unfold tx.Stack.prepare_udp_eth
    dsimp only
    simp only [read, bind_ok, uncurry_apply_pair]
  cases ready
  cases isIp <;> simp only [EgressState.chooseTransport, iface.egress.InterfaceOf.udp_step,
    Bool.false_eq_true, ↓reduceIte, ip, eth]

#print axioms udp_step_with_preferred_turn

end StackGlue.Poll
