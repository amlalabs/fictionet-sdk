import StackProofs.Acceptance.OnMemory
import Library
import FictionetStack.Groups.iface_InterfaceOf_sync_sockets_slow
import FictionetStack.Groups.sockets_upper_SocketSet_has_ipv4_bootstrap
import StackProofs.Effect.Stack.Addresses
import StackProofs.Effect.Stack.ConfigGen
import StackProofs.Effect.Stack.Sources
import TcpLayer.Top.DeviceMtu.Write

/-! # One sync of the sockets

`sync_sockets_slow` gives the transports what the interface learned: UDP its source addresses and its
address list, TCP the link's MTU. UDP then checks its sockets' sources, and
both transports may send again. It pulls nothing: what UDP owes stays owed. UDP's part, `copy_to_udp`, is also what
a UDP bind does first, with IP's addresses read again. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue

variable {im : IpMemory} {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpState" => fictionet_layer_udp.Udp UM U P Rows Addr

/-- `u` told the interface's sources and its address list `addrs`. -/
abbrev syncedUdp (s : ifaceOn! lm im) (u : UdpState) (addrs : Addr) : UdpState :=
  { u with source4 := s.stack.sources.1, source6 := s.stack.sources.2, addresses := addrs }

/-- No socket acquires an address when the flag says so, whatever the memory allows. -/
theorem has_ipv4_bootstrap_unflagged {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {ss : Socks} {allowed : fictionet_layer_udp.Bootstrap}
    (allows : udp.fictionet_layer_udpmemoryMemoryInst.BOOTSTRAP = ok allowed)
    (off : facade.has_aux_flag ss.config_gen = ok false) :
    sockets.upper.SocketSet.has_ipv4_bootstrap tcp udp ss = ok false := by
  unfold sockets.upper.SocketSet.has_ipv4_bootstrap
  cases allowed <;> simp [allows, off]

/-- One sync from `ss` to `next`: the address list it stored, UDP after its check of the sources,
whether a socket still acquires an address, and the generation that keeps that flag. -/
structure SocketsSync (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (s : ifaceOn! lm im) (ss next : Socks) (addrs : Addr) (checked : UdpState)
    (acquiring : Bool) (generation : U64) : Prop where
  stored : udp.set_addresses ss.udp.udp.addresses s.stack.addresses = ok addrs
  checks : fictionet_layer_udp.Udp.check_sources udp.fictionet_layer_udpmemoryMemoryInst
    (syncedUdp s ss.udp.udp addrs) = ok checked
  flag : sockets.upper.SocketSet.has_ipv4_bootstrap tcp udp ss = ok acquiring
  keeps : facade.aux_gen_set s.stack.config_gen acquiring = ok generation
  unblocked : sockets.upper.SocketSet.unblocked_cold tcp udp
    { ss with
      tcp := { ss.tcp with host := { ss.tcp.host with device_mtu := s.cx.device_ip_mtu } }
      udp := { ss.udp with udp := checked }
      config_gen := generation } = ok next

/-- The copy to UDP is the call with its parts named. Only this file unfolds `copy_to_udp`. -/
theorem copy_to_udp_iff {udp : sockets.UdpMemory UM UE U P Rows Addr} {s : ifaceOn! lm im}
    {before after : sockets.udp.UdpSockets UM UE U P Rows Addr} :
    iface.InterfaceOf.copy_to_udp lm.mem im.mem udp before s.stack.sources s.stack.addresses = ok after ↔
      ∃ addrs checked, udp.set_addresses before.udp.addresses s.stack.addresses = ok addrs ∧
        fictionet_layer_udp.Udp.check_sources udp.fictionet_layer_udpmemoryMemoryInst
          (syncedUdp s before.udp addrs) = ok checked ∧
        after = { before with udp := checked } := by
  constructor
  · intro run
    unfold iface.InterfaceOf.copy_to_udp at run
    obtain ⟨addrs, addresses, run⟩ := Library.bind_ok_inv run
    obtain ⟨checked, check, run⟩ := Library.bind_ok_inv run
    exact ⟨addrs, checked, addresses, check, (Library.ok_inj run).symm⟩
  · rintro ⟨addrs, checked, stored, checks, rfl⟩
    unfold iface.InterfaceOf.copy_to_udp
    rw [show s.stack.sources = (s.stack.sources.1, s.stack.sources.2) from rfl]
    simp only [uncurry_apply_pair, stored, checks, Std.bind_ok]

/-- UDP's part of a sync is the copy alone. -/
theorem SocketsSync.copied {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : ifaceOn! lm im} {ss next : Socks} {addrs : Addr} {checked : UdpState} {acquiring : Bool}
    {generation : U64} (sync : SocketsSync tcp udp s ss next addrs checked acquiring generation) :
    iface.InterfaceOf.copy_to_udp lm.mem im.mem udp ss.udp s.stack.sources s.stack.addresses = ok { ss.udp with udp := checked } :=
  copy_to_udp_iff.2 ⟨addrs, checked, sync.stored, sync.checks, rfl⟩

/-- The sync is the call with its parts named. Only this file unfolds `sync_sockets_slow`. -/
theorem sync_sockets_slow_iff {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : ifaceOn! lm im} {ss next : Socks} :
    iface.InterfaceOf.sync_sockets_slow lm.mem im.mem tcp udp s ss = ok next ↔
      ∃ addrs checked acquiring generation,
        SocketsSync tcp udp s ss next addrs checked acquiring generation := by
  constructor
  · intro run
    unfold iface.InterfaceOf.sync_sockets_slow at run
    rw [StackEffect.sources_eq, Std.bind_ok, StackEffect.addresses_eq, Std.bind_ok] at run
    obtain ⟨_, copy, run⟩ := Library.bind_ok_inv run
    obtain ⟨addrs, checked, addresses, check, rfl⟩ := copy_to_udp_iff.1 copy
    obtain ⟨_, mtu, run⟩ := Library.bind_ok_inv run
    obtain rfl := TcpDeviceMtu.tcp_set_device_mtu_eq.mp mtu
    obtain ⟨acquiring, flag, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, gen, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj ((StackEffect.config_gen_eq s.stack).symm.trans gen)
    obtain ⟨generation, set, run⟩ := Library.bind_ok_inv run
    exact ⟨addrs, checked, acquiring, generation, addresses, check, flag, set, run⟩
  · rintro ⟨addrs, checked, acquiring, generation, sync⟩
    have flag := sync.flag
    unfold sockets.upper.SocketSet.has_ipv4_bootstrap at flag
    unfold iface.InterfaceOf.sync_sockets_slow sockets.upper.SocketSet.has_ipv4_bootstrap
    rw [StackEffect.sources_eq, Std.bind_ok, StackEffect.addresses_eq, Std.bind_ok, sync.copied, Std.bind_ok,
      TcpDeviceMtu.tcp_set_device_mtu_eq.mpr rfl, Std.bind_ok, flag, Std.bind_ok, StackEffect.config_gen_eq,
      Std.bind_ok, sync.keeps, Std.bind_ok]
    exact sync.unblocked

#print axioms has_ipv4_bootstrap_unflagged
#print axioms copy_to_udp_iff
#print axioms sync_sockets_slow_iff

end StackGlue
