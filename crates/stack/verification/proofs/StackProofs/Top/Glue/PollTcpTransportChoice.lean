import StackProofs.Top.Glue.PollTransportChoice
import StackProofs.Top.Glue.PollTcpEgressSpecCore
import StackProofs.Effect.Tx.PrepareTcpIp
import StackProofs.Effect.Tx.PrepareTcpEth

/-! A prepared TCP segment fixes its turn before any network action. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open fictionet_interface_datagrams (IpSend)
open fictionet_interface_packets (Frame)
open StackDriven.Prepare (networkTakes)
open StackGlue (tcpLayer udp_after_preference)
open Machines.Calls

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D} {now : fictionet_core.Time}
variable {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst

/-- When TCP has an offer, its step has the same output with TCP already selected. -/
theorem tcp_step_with_preferred_turn (isIp : Bool) (driver : device.Device D)
    (s : ifaceOn! lm im) (now : fictionet_core.Time) (dev : D)
    (set : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr)
    {offer : layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
    {next : fictionet_layer_tcp.Tcp TM B G C O}
    (ready : (StackGlue.tcpLayer Tcp).prepare set.tcp.host s.stack.last_now =
      ok (some offer, next)) :
    iface.egress.InterfaceOf.tcp_step isIp lm.mem im.mem driver tcp udp
      { s with stack := { s.stack with turn := .First } } now dev set =
    iface.egress.InterfaceOf.tcp_step isIp lm.mem im.mem driver tcp udp s now dev set := by
  have read : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare
      Tcp set.tcp.host s.stack.last_now = ok (some offer, next) := ready
  have ip : tx.Stack.prepare_tcp_ip lm.mem im.mem Tcp { s.stack with turn := .First } set.tcp.host =
      tx.Stack.prepare_tcp_ip lm.mem im.mem Tcp s.stack set.tcp.host :=
    StackEffect.Tx.prepare_tcp_ip_turn .First read
  have eth : tx.Stack.prepare_tcp_eth lm.mem im.mem Tcp { s.stack with turn := .First } set.tcp.host =
      tx.Stack.prepare_tcp_eth lm.mem im.mem Tcp s.stack set.tcp.host :=
    StackEffect.Tx.prepare_tcp_eth_turn .First read
  cases s
  cases isIp <;> simp only [iface.egress.InterfaceOf.tcp_step, Bool.false_eq_true, ↓reduceIte, ip, eth]

#print axioms tcp_step_with_preferred_turn

end StackGlue.Poll
