import StackProofs.Acceptance.PublicCall
import StackProofs.Effect.BindUdp
import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeTable
import UdpLayer.Top.BoundAddresses

/-! # The table a public bind works on

A public bind first gives UDP the settings of the interface, with the addresses IP holds (`UdpBindTable`), and then
binds on the table that leaves. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {read : p.Iface} {copied : p.UdpTable} {handle : sockets.UdpHandle}
  {endpoint : sockets.ListenEndpoint} {answer : core.result.Result Unit sockets.udp.BindError} {next : p.Sockets}

/-- `copied` is UDP's table with the settings of `read`, the interface with IP's addresses read again. -/
def UdpBindTable (before : p.State) (read : p.Iface) (copied : p.UdpTable) : Prop :=
  StackEffect.AddressesReread before.ifaceState read ∧
    iface.InterfaceOf.copy_to_udp p.link.mem p.ip.mem p.udp read before.sockets.udp read.stack.sources read.stack.addresses = ok copied

/-- There is one such table. -/
theorem UdpBindTable.unique {read' : p.Iface} {copied' : p.UdpTable} (one : UdpBindTable before read copied)
    (two : UdpBindTable before read' copied') : copied = copied' := by
  obtain ⟨⟨_, _, first, all, rfl⟩, copy⟩ := one
  obtain ⟨⟨_, _, first', all', rfl⟩, copy'⟩ := two
  cases Library.ok_inj (first.symm.trans first')
  cases Library.ok_inj (all.symm.trans all')
  exact Library.ok_inj (copy.symm.trans copy')

theorem UdpBindTable.aged (table : UdpBindTable before read copied) :
    UdpTableAged p.udp before.sockets.udp copied := udpCopy_aged p.storage.udpLayer table.2

theorem UdpBindTable.entries (table : UdpBindTable before read copied) :
    copied.entries = before.sockets.udp.entries := by
  obtain ⟨_, _, _, _, rfl⟩ := copy_to_udp_iff.1 table.2; rfl

/-- A handle names the row it named. -/
theorem UdpBindTable.row_of (table : UdpBindTable before read copied) (handle : sockets.UdpHandle) :
    sockets.udp.UdpSockets.row_of p.udp copied handle =
      sockets.udp.UdpSockets.row_of p.udp before.sockets.udp handle := by
  obtain ⟨_, _, _, _, rfl⟩ := copy_to_udp_iff.1 table.2; rfl

/-- The addresses in the table are the ones read. -/
theorem UdpBindTable.reads (table : UdpBindTable before read copied) :
    UdpEffect.ReadsAs p.udp.fictionet_layer_udpmemoryMemoryInst.AddressListInst copied.udp.addresses
      ⟨read.stack.addresses.v4.to_slice, read.stack.addresses.v6.to_slice, read.stack.addresses.any_ip⟩ := by
  obtain ⟨_, _, stored, checks, rfl⟩ := copy_to_udp_iff.1 table.2
  exact (UdpLayerTop.check_sources_keeps_addresses checks) ▸ p.storage.setAddresses _ _ _ stored

/-- A public bind is a bind on that table, and leaves the rest of the sockets. -/
theorem public_bind_of_run
    (ran : iface.InterfaceOf.bind_udp p.link.mem p.ip.mem p.tcp p.udp before.ifaceState before.sockets handle endpoint = ok (answer, next)) :
    ∃ read copied table, UdpBindTable before read copied ∧
      sockets.udp_calls.UdpSockets.bind p.udp copied handle endpoint = ok (answer, table) ∧
      next = { before.sockets with udp := table } :=
  let ⟨read, copied, table, reread, copy, bound, is_⟩ := StackEffect.bind_udp_iff.mp ran
  ⟨read, copied, table, ⟨reread, copy⟩, bound, is_⟩

/-- A bind of a UDP socket leaves TCP. -/
theorem public_bind_tcp
    (ran : iface.InterfaceOf.bind_udp p.link.mem p.ip.mem p.tcp p.udp before.ifaceState before.sockets handle endpoint = ok (answer, next)) :
    next.tcp = before.sockets.tcp := by
  obtain ⟨_, _, _, _, _, rfl⟩ := public_bind_of_run ran; rfl

theorem public_bind_steady (minted : handle.tag ≠ 0#u64)
    (ran : iface.InterfaceOf.bind_udp p.link.mem p.ip.mem p.tcp p.udp before.ifaceState before.sockets handle endpoint = ok (answer, next)) :
    UdpTableSteady p.udp before.sockets.udp next.udp := by
  obtain ⟨_, _, _, table, bound, rfl⟩ := public_bind_of_run ran
  exact table.aged.steady.trans (udpSockets_bind_steady p.storage.udpLayer minted bound)

#print axioms public_bind_of_run
#print axioms public_bind_steady

end StackGlue.Poll
