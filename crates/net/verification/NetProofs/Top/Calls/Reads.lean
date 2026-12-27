import NetProofs.Lemmas.Calls.GivenList
import NetProofs.Lemmas.Calls.ShownList
import StackProofs.Effect.InterfaceContextRef
import StackProofs.Effect.InterfaceStack

/-! # What a user reads of an interface is the stack's answer -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll

set_option autoImplicit false

namespace NetCalls

variable {p : PublicProfile} {n : NetOf p} {dev : p.D}

/-- `Net::any_ip` is one `any_ip` of the stack, whose answer the user gets. -/
theorem any_ip {answer : Bool} (ran : fictionet_net.net.Net.any_ip p.tcp p.udp n = ok answer) :
    ∃ below, Leaves (before := stateOf n dev) (one (.readAnyIp answer below)) (stateOf n dev) := by
  simp only [fictionet_net.net.Net.any_ip, fictionet_net.iface.InterfaceOf.any_ip, StackEffect.interface_stack_eq, Std.bind_ok] at ran
  exact ⟨ran, rfl⟩

/-- `Net::receive_limit` is one `receive_limit` of the stack, whose answer the user gets. -/
theorem receive_limit {answer : Usize} (ran : fictionet_net.net.Net.receive_limit p.tcp p.udp n = ok answer) :
    ∃ below, Leaves (before := stateOf n dev) (one (.readReceiveLimit answer below)) (stateOf n dev) := by
  simp only [fictionet_net.net.Net.receive_limit, fictionet_net.iface.InterfaceOf.receive_limit, StackEffect.interface_stack_eq, Std.bind_ok] at ran
  exact ⟨ran, rfl⟩

/-- `Net::reassembly_timeout` is one `reassembly_timeout` of the stack, whose answer the user gets. -/
theorem reassembly_timeout {answer : time.Duration} (ran : fictionet_net.net.Net.reassembly_timeout p.tcp p.udp n = ok answer) :
    ∃ below, Leaves (before := stateOf n dev) (one (.readReassemblyTimeout answer below)) (stateOf n dev) := by
  simp only [fictionet_net.net.Net.reassembly_timeout, fictionet_net.iface.InterfaceOf.reassembly_timeout, StackEffect.interface_stack_eq, Std.bind_ok] at ran
  exact ⟨ran, rfl⟩

/-- The hardware address a user reads: Ethernet's, or bare IP. -/
def shownHardware : Option (Std.Array U8 6#usize) → fictionet_net.wire.HardwareAddress
  | some address => .Ethernet address
  | none => .Ip

/-- `Net::hardware_addr` is one `hardware_addr` of the stack, whose answer the user gets. -/
theorem hardware_addr {answer} (ran : fictionet_net.net.Net.hardware_addr p.tcp p.udp n = ok answer) :
    ∃ held below, answer = shownHardware held ∧
      Leaves (before := stateOf n dev) (one (.readHardwareAddr held below)) (stateOf n dev) := by
  simp only [fictionet_net.net.Net.hardware_addr, fictionet_net.iface.InterfaceOf.hardware_addr, StackEffect.interface_stack_eq,
    Std.bind_ok] at ran
  obtain ⟨held, below, rest⟩ := Counted.bind_ok_inv ran
  refine ⟨held, below, ?_, rfl⟩
  cases held <;> exact (Library.ok_inj rest).symm

/-- `Net::udp_max_sizes` is one `udp_max_sizes` of the stack on the two addresses, whose answer the user gets. -/
theorem udp_max_sizes {source remote : fictionet_net.wire.IpAddress} {tos : U8} {answer : Usize × Usize}
    (ran : fictionet_net.net.Net.udp_max_sizes p.tcp p.udp n source remote tos = ok answer) :
    ∃ below, Leaves (before := stateOf n dev)
      (one (.udpMaxSizes (givenAddress source) (givenAddress remote) tos answer below)) (stateOf n dev) := by
  simp only [fictionet_net.net.Net.udp_max_sizes, fictionet_net.iface.InterfaceOf.udp_max_sizes, StackEffect.interface_stack_eq,
    address_of_eq, Std.bind_ok] at ran
  exact ⟨ran, rfl⟩

/-- `Net::source_address` is one `source_for` of the stack, whose answer the user gets. -/
theorem source_address {destination : fictionet_net.wire.IpAddress} {answer}
    (ran : fictionet_net.net.Net.source_address p.tcp p.udp n destination = ok answer) :
    ∃ source below, answer = source.map shownAddress ∧
      Leaves (before := stateOf n dev) (one (.sourceFor (givenAddress destination) source below)) (stateOf n dev) := by
  simp only [fictionet_net.net.Net.source_address, fictionet_net.iface.InterfaceOf.get_source_address, StackEffect.interface_context_ref_eq,
    address_of_eq, Std.bind_ok] at ran
  obtain ⟨source, below, rest⟩ := Counted.bind_ok_inv ran
  refine ⟨source, below, ?_, rfl⟩
  match source with
  | none => exact (Library.ok_inj rest).symm
  | some found =>
    simpa [core.option.Option.map, fictionet_net.P.Insts.CoreOpsFunctionFnOnceTupleAddressIpAddress.call_once,
      ip_of_eq] using rest.symm

end NetCalls
