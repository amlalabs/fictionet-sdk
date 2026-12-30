import StackProofs.Top.Glue.PollBuilderOrderInit
import TcpLayer.Top.Calls.DialsStand

/-! The TCP comparison host at the actual builder return. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory} {arenas : lm.Arenas}

namespace StackGlue.Poll

/-- The bound comes from the Link actually constructed for the interface. -/
theorem initial_iface_device_mtu_range {im : IpMemory} {ipArenas : im.Arenas} {D : Type}
    {driver : device.Device D} {address : Option (Std.Array U8 6#usize)}
    {sources : fictionet_layer_link.Sources} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey} {dev dev' : D}
    {now : time.Instant} {fresh : ifaceOn! lm im}
    (initial : InitialIfaceFacts arenas ipArenas driver address sources ipv4Ids dev now fresh dev') :
    68 ≤ fresh.cx.device_ip_mtu.val ∧ fresh.cx.device_ip_mtu.val ≤ 65535 := by
  obtain ⟨_, medium, linkAddr, _, link, _, _, _, _, _, newLink, _⟩ := initial.readback
  exact ⟨LinkEffect.link_new_device_mtu_min lm.mem _ arenas medium linkAddr sources
      fresh.cx.device_ip_mtu link newLink,
    (LinkEffect.link_new_device_mtu lm.mem _ arenas medium linkAddr sources
      fresh.cx.device_ip_mtu link newLink).2⟩

section

variable {TM TE UM UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Mem" => tcp.fictionet_layer_tcpmemoryMemoryInst

/-- The real TCP host is still at MTU zero. Its comparison at the interface MTU
already satisfies the empty open-resolution history. -/
theorem initial_socket_set_tcp_at_mtu
    (laws : TcpLayerTopInv.TcpStorageLaws Mem)
    {cfg : fictionet_layer_tcp.memory.Config}
    {arenas : fictionet_layer_tcp.memory.Arenas TM B G C O}
    {key : Std.Array U8 32#usize} {cookie : Option TcpCookieKey}
    {tcpFresh tcpHost : fictionet_layer_tcp.Tcp TM B G C O} {tcpEntries : TE}
    {udpHost : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {id mtu : U32} {caps : sockets.Capacities}
    {ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (newTcp : fictionet_layer_tcp.Tcp.new Mem cfg arenas key = ok (some tcpFresh))
    (install : TcpLayerTopStart.InstallsCookieKey Mem tcpFresh tcpHost cookie)
    (newSockets : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpHost, udpEntries) caps =
      ok (.Ok ss))
    (mtuRange : 68 ≤ mtu.val ∧ mtu.val ≤ 65535) :
    ss.tcp.host.device_mtu = 0#u32 ∧
      TcpLayerTopJoin.OpenResolutionRelWithSettle Mem laws (TcpProtoSpec.HostCalls.tcpHostConfig Mem cfg arenas.rows) key cookie mtu
        { ss.tcp.host with device_mtu := mtu } [] [] ∧
      TcpTop.DialsStand Mem laws (TcpProtoSpec.HostCalls.tcpHostConfig Mem cfg arenas.rows) key cookie mtu
        { ss.tcp.host with device_mtu := mtu } [] [] := by
  rw [(socket_set_new_fields newSockets).tcpHostEq]
  have zero := (tcp_new_device_mtu_zero newTcp).1
  have hostZero := (installs_cookie_key_keeps_device_mtu_zero zero install).1
  have normalized : fictionet_layer_tcp.Tcp.set_device_mtu Mem tcpHost mtu =
      ok { tcpHost with device_mtu := mtu } := rfl
  have live := (tcp_new_open_resolution_with_settle_start laws.buf laws.runs laws.rows
    laws.owed newTcp install normalized (Or.inr mtuRange)).2.2
  exact ⟨hostZero, live, .start live (.of_installed laws newTcp install)⟩

end

#print axioms initial_iface_device_mtu_range
#print axioms initial_socket_set_tcp_at_mtu

end StackGlue.Poll
