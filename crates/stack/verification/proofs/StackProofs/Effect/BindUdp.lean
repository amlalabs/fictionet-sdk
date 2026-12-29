import StackProofs.Acceptance.OnMemory
import FictionetStack.Groups.iface_InterfaceOf_bind_udp
import Library

/-! `InterfaceOf.bind_udp`, the one place proofs read it: a copy of the interface's settings to
the UDP table, with the addresses IP holds now, then a bind on that table. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackEffect

variable {TM TE B G C O UM UE U P Rows Addr : Type} {im : IpMemory} {tcp : sockets.TcpMemory TM TE B G C O}
  {udp : sockets.UdpMemory UM UE U P Rows Addr} {self : ifaceOn! lm im}
  {set after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {handle : sockets.UdpHandle}
  {endpoint : sockets.ListenEndpoint} {answer : core.result.Result Unit sockets.udp.BindError}

/-- `read` is the interface `self` with IP's addresses read again. -/
def AddressesReread (self read : ifaceOn! lm im) : Prop :=
  ∃ sources addresses, Stack.first_addresses lm.mem im.mem self.stack = ok sources ∧ Stack.all_addresses lm.mem im.mem self.stack = ok addresses ∧
    read = { self with stack := { self.stack with sources, addresses } }

theorem bind_udp_iff :
    iface.InterfaceOf.bind_udp lm.mem im.mem tcp udp self set handle endpoint = ok (answer, after) ↔
      ∃ read copied table, AddressesReread self read ∧
        iface.InterfaceOf.copy_to_udp lm.mem im.mem udp read set.udp read.stack.sources read.stack.addresses = ok copied ∧
        sockets.udp_calls.UdpSockets.bind udp copied handle endpoint = ok (answer, table) ∧
        after = { set with udp := table } := by
  unfold iface.InterfaceOf.bind_udp
  constructor
  · intro run
    obtain ⟨sources, first, run⟩ := Library.bind_ok_inv run
    obtain ⟨addresses, all, run⟩ := Library.bind_ok_inv run
    obtain ⟨copied, copy, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, table⟩, bind, run⟩ := Library.bind_ok_inv run
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact ⟨_, copied, table, ⟨sources, addresses, first, all, rfl⟩, copy, bind, rfl⟩
  · rintro ⟨_, copied, table, ⟨sources, addresses, first, all, rfl⟩, copy, bind, rfl⟩
    have copy : iface.InterfaceOf.copy_to_udp lm.mem im.mem udp self set.udp sources addresses = ok copied := copy
    simp [first, all, copy, bind]

#print axioms bind_udp_iff

end StackEffect
