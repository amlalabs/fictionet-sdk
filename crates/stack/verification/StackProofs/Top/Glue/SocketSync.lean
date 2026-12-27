import Library
import FictionetStack.Groups.iface_InterfaceOf_sync_sockets_slow
import StackProofs.Effect.Stack.Addresses
import StackProofs.Effect.Stack.ConfigGen
import StackProofs.Effect.Stack.Sizes
import StackProofs.Effect.Stack.Sources
import StackProofs.Top.Glue.SocketUdpSizes
import TcpLayer.Top.DeviceMtu.Write

/-! # One sync of the sockets

`sync_sockets_slow` gives the transports what the interface learned: UDP its source addresses, its
address list and the sizes IP takes, TCP the link's MTU. UDP then checks its sockets' sources, and
both transports may send again. It pulls nothing: what UDP owes stays owed. UDP's part, `copy_to_udp`, is also what
a UDP bind does first, with IP's addresses read again. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpState" => fictionet_layer_udp.Udp UM U P Rows Addr

/-- `u` told the interface's sources, its address list `addrs` and its sizes. -/
abbrev syncedUdp (s : iface.InterfaceOf R MB) (u : UdpState) (addrs : Addr) : UdpState :=
  { u with
    source4 := s.stack.sources.1, source6 := s.stack.sources.2, addresses := addrs
    size4_max := s.stack.sizes.1, size6_max := s.stack.sizes.2 }

/-- One sync from `ss` to `next`: the address list it stored, UDP after its check of the sources,
whether a socket still acquires an address, and the generation that keeps that flag. -/
structure SocketsSync (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (s : iface.InterfaceOf R MB) (ss next : Socks) (addrs : Addr) (checked : UdpState)
    (acquiring : Bool) (generation : U64) : Prop where
  stored : udp.set_addresses ss.udp.udp.addresses s.stack.addresses = ok addrs
  checks : fictionet_layer_udp.Udp.check_sources udp.fictionet_layer_udpmemoryMemoryInst
    (syncedUdp s ss.udp.udp addrs) = ok checked
  flag : facade.has_aux_flag ss.config_gen = ok acquiring
  keeps : facade.aux_gen_set s.stack.config_gen acquiring = ok generation
  unblocked : sockets.upper.SocketSet.unblocked_cold tcp udp
    { ss with
      tcp := { ss.tcp with host := { ss.tcp.host with device_mtu := s.cx.device_ip_mtu } }
      udp := { ss.udp with udp := checked }
      config_gen := generation } = ok next

/-- The copy to UDP is the call with its parts named. Only this file unfolds `copy_to_udp`. -/
theorem copy_to_udp_iff {udp : sockets.UdpMemory UM UE U P Rows Addr} {s : iface.InterfaceOf R MB}
    {before after : sockets.udp.UdpSockets UM UE U P Rows Addr} :
    iface.InterfaceOf.copy_to_udp udp s before s.stack.sources s.stack.addresses = ok after ↔
      ∃ addrs checked, udp.set_addresses before.udp.addresses s.stack.addresses = ok addrs ∧
        fictionet_layer_udp.Udp.check_sources udp.fictionet_layer_udpmemoryMemoryInst
          (syncedUdp s before.udp addrs) = ok checked ∧
        after = { before with udp := checked } := by
  constructor
  · intro run
    unfold iface.InterfaceOf.copy_to_udp at run
    obtain ⟨_, sizes, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj ((StackEffect.sizes_eq s.stack).symm.trans sizes)
    obtain ⟨addrs, addresses, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, resize, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj ((udp_set_sizes_run _ _ _ _).symm.trans resize)
    obtain ⟨checked, check, run⟩ := Library.bind_ok_inv run
    exact ⟨addrs, checked, addresses, check, (Library.ok_inj run).symm⟩
  · rintro ⟨addrs, checked, stored, checks, rfl⟩
    unfold iface.InterfaceOf.copy_to_udp
    simp only [StackEffect.sizes_eq]
    rw [show s.stack.sources = (s.stack.sources.1, s.stack.sources.2) from rfl,
      show s.stack.sizes = (s.stack.sizes.1, s.stack.sizes.2) from rfl]
    simp only [Std.bind_ok, uncurry_apply_pair, stored]
    rw [udp_set_sizes_run, Std.bind_ok, checks, Std.bind_ok]

/-- UDP's part of a sync is the copy alone. -/
theorem SocketsSync.copied {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : iface.InterfaceOf R MB} {ss next : Socks} {addrs : Addr} {checked : UdpState} {acquiring : Bool}
    {generation : U64} (sync : SocketsSync tcp udp s ss next addrs checked acquiring generation) :
    iface.InterfaceOf.copy_to_udp udp s ss.udp s.stack.sources s.stack.addresses = ok { ss.udp with udp := checked } :=
  copy_to_udp_iff.2 ⟨addrs, checked, sync.stored, sync.checks, rfl⟩

/-- The sync is the call with its parts named. Only this file unfolds `sync_sockets_slow`. -/
theorem sync_sockets_slow_iff {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : iface.InterfaceOf R MB} {ss next : Socks} :
    iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok next ↔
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
    unfold iface.InterfaceOf.sync_sockets_slow sockets.upper.SocketSet.has_ipv4_bootstrap
    rw [StackEffect.sources_eq, Std.bind_ok, StackEffect.addresses_eq, Std.bind_ok, sync.copied, Std.bind_ok,
      TcpDeviceMtu.tcp_set_device_mtu_eq.mpr rfl, Std.bind_ok, sync.flag, Std.bind_ok, StackEffect.config_gen_eq,
      Std.bind_ok, sync.keeps, Std.bind_ok]
    exact sync.unblocked

/-- The sync writes TCP's device MTU without reading the old one. -/
theorem sync_sockets_slow_reads_no_mtu (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) (s : iface.InterfaceOf R MB) (ss : Socks) (mtu : U32) :
    iface.InterfaceOf.sync_sockets_slow tcp udp s ss =
      iface.InterfaceOf.sync_sockets_slow tcp udp s
        { ss with tcp := { ss.tcp with host := { ss.tcp.host with device_mtu := mtu } } } := by
  have written := fun host : fictionet_layer_tcp.Tcp TM B G C O =>
    TcpDeviceMtu.tcp_set_device_mtu_eq (mem := tcp.fictionet_layer_tcpmemoryMemoryInst) (s := host)
      (newMtu := s.cx.device_ip_mtu).mpr rfl
  unfold iface.InterfaceOf.sync_sockets_slow
  simp only [written]

#print axioms copy_to_udp_iff
#print axioms sync_sockets_slow_iff

end StackGlue
