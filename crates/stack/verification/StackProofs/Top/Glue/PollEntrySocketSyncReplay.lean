import StackProofs.Top.Glue.PollEntryMaintenance
import TcpLayer.Top.Calls.SetDeviceMtu
import StackProofs.Top.Glue.PollEntrySync
import StackProofs.Top.Glue.SocketSync

/-! `InterfaceOf.sync_sockets_slow` as calls on the transports, and its replay on the joined layers,
feeding `PrefixOperations.syncSocketsSlow` and `PrefixLive.of_operations`.

The calls are UDP's new sources and addresses, its new sizes (`Udp.set_sizes`), its check of the
sources (`Udp.check_sources`), `Tcp.set_device_mtu` (skipped when `s.cx.device_ip_mtu =
ss.tcp.host.device_mtu`), and `SocketSet.unblocked_cold` (replayed by `ChainScheduleCall.unblock`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Calls Machines.Storage
open StackDriven.Prepare (transportsTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}

local notation "TcpState" => fictionet_layer_tcp.Tcp TM B G C O
local notation "UdpState" => fictionet_layer_udp.Udp UM U P Rows Addr
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr

/-- One sync as calls on the transports: UDP is told the sources, the addresses and the sizes and
checks its sockets' sources, TCP is told the link's MTU, and both may send again. -/
structure SyncSocketsSlowSteps
    (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (s : iface.InterfaceOf R MB) (ss ss' : Socks)
    (addrs' : Addr) (uChecked : UdpState) (tMtu : TcpState) : Prop where
  setAddresses : udp.set_addresses ss.udp.udp.addresses s.stack.addresses = ok addrs'
  checkSources : fictionet_layer_udp.Udp.check_sources udp.fictionet_layer_udpmemoryMemoryInst
    (syncedUdp s ss.udp.udp addrs') = ok uChecked
  setDeviceMtu : fictionet_layer_tcp.Tcp.set_device_mtu tcp.fictionet_layer_tcpmemoryMemoryInst
    ss.tcp.host s.cx.device_ip_mtu = ok tMtu
  unblocked : ∀ turn holder,
    (transportsTakes tcp.fictionet_layer_tcpmemoryMemoryInst
      udp.fictionet_layer_udpmemoryMemoryInst).LayerInst.unblocked
      ⟨tMtu, fictionet_layer_tcp.PROTOCOL, uChecked, fictionet_layer_udp.PROTOCOL, turn, holder⟩ =
      ok ⟨ss'.tcp.host, fictionet_layer_tcp.PROTOCOL, ss'.udp.udp, fictionet_layer_udp.PROTOCOL,
        turn, holder⟩

/-- Every sync is those calls. -/
theorem sync_sockets_slow_factor
    {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : iface.InterfaceOf R MB} {ss ss' : Socks}
    (run : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss') :
    ∃ addrs' uChecked tMtu, SyncSocketsSlowSteps tcp udp s ss ss' addrs' uChecked tMtu := by
  obtain ⟨addrs', uChecked, _, _, sync⟩ := sync_sockets_slow_iff.1 run
  exact ⟨addrs', uChecked, _, sync.stored, sync.checks, rfl, fun turn holder =>
    (pair_unblocked_socket_eq tcp udp turn holder (show (socketUpper tcp udp).unblocked _ = ok ss' from sync.unblocked)).1⟩

#print axioms sync_sockets_slow_factor

end StackGlue.Poll
