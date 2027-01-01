import NetProofs.Acceptance.NetworkCalls

/-! # The settings of an interface are the stack's calls -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetAccept

set_option autoImplicit false

namespace NetCalls

variable {p : PublicProfile} {n n' : NetOf p} {dev : p.D}

/-- `Net::set_any_ip` is one `set_any_ip` of the stack. -/
theorem set_any_ip {on : Bool} (ran : fictionet_net.net.Net.set_any_ip p.tcp p.udp p.link.mem p.ip.mem n on = ok n') :
    ∃ next told below, Leaves (before := stateOf n dev) (one (.setAnyIp on next told below)) (stateOf n' dev) := by
  simp only [fictionet_net.net.Net.set_any_ip, fictionet_net.iface.InterfaceOf.set_any_ip] at ran
  obtain ⟨⟨_, told⟩, inner, rest⟩ := Counted.bind_ok_inv ran
  obtain rfl := Library.ok_inj rest
  obtain ⟨⟨next, _⟩, run, rest⟩ := Counted.bind_ok_inv inner
  cases Library.ok_inj rest
  exact ⟨next, told, run, rfl⟩

/-- `Net::set_receive_limit` is one `set_receive_limit` of the stack. -/
theorem set_receive_limit {limit : Usize} (ran : fictionet_net.net.Net.set_receive_limit p.tcp p.udp p.link.mem p.ip.mem n limit = ok n') :
    ∃ next below, Leaves (before := stateOf n dev) (one (.setReceiveLimit limit next below)) (stateOf n' dev) := by
  simp only [fictionet_net.net.Net.set_receive_limit, fictionet_net.iface.InterfaceOf.set_receive_limit] at ran
  obtain ⟨_, inner, rest⟩ := Counted.bind_ok_inv ran
  obtain rfl := Library.ok_inj rest
  obtain ⟨next, run, rest⟩ := Counted.bind_ok_inv inner
  obtain rfl := Library.ok_inj rest
  exact ⟨next, run, rfl⟩

/-- `Net::set_reassembly_timeout` is one `set_reassembly_timeout` of the stack, whose answer the user gets. -/
theorem set_reassembly_timeout {timeout : core.time.Duration} {answer}
    (ran : fictionet_net.net.Net.set_reassembly_timeout p.tcp p.udp p.link.mem p.ip.mem n timeout = ok (answer, n')) :
    ∃ took next below, answer = accepted took ∧
      Leaves (before := stateOf n dev) (one (.setReassemblyTimeout timeout took next below)) (stateOf n' dev) := by
  simp only [fictionet_net.net.Net.set_reassembly_timeout, fictionet_net.iface.InterfaceOf.set_reassembly_timeout] at ran
  obtain ⟨_, inner, rest⟩ := Counted.bind_ok_inv ran
  obtain ⟨⟨took, next⟩, run, told⟩ := Counted.bind_ok_inv inner
  refine ⟨took, next, run, ?_⟩
  cases took <;>
  · cases Library.ok_inj told
    cases Library.ok_inj rest
    exact ⟨rfl, rfl⟩

/-- A hardware address for the stack: the Ethernet address, or none on bare IP. -/
def givenHardware : fictionet_net.address.HardwareAddress → Option (Std.Array U8 6#usize)
  | .Ethernet address => some address
  | .Ip => none

/-- `Net::set_hardware_addr` is one `set_hardware_addr` of the stack, whose answer the user gets. -/
theorem set_hardware_addr {addr : fictionet_net.address.HardwareAddress} {answer}
    (ran : fictionet_net.net.Net.set_hardware_addr p.tcp p.udp p.link.mem p.ip.mem n addr = ok (answer, n')) :
    ∃ took next below, answer = accepted took ∧
      Leaves (before := stateOf n dev) (one (.setHardwareAddr (givenHardware addr) took next below)) (stateOf n' dev) := by
  simp only [fictionet_net.net.Net.set_hardware_addr, fictionet_net.iface.InterfaceOf.set_hardware_addr] at ran
  obtain ⟨⟨r, on⟩, inner, rest⟩ := Counted.bind_ok_inv ran
  have set : (do
      let r ← iface.settings.InterfaceOf.set_hardware_addr p.link.mem p.ip.mem n.iface.core (givenHardware addr)
      if r.1 then ok (core.result.Result.Ok (), { core := r.2 })
      else ok (core.result.Result.Err (), { core := r.2 })) = ok (r, on) := by
    cases addr <;> simp only [Std.bind_ok] at inner <;> exact inner
  obtain ⟨⟨took, next⟩, below, stored⟩ := Counted.bind_ok_inv set
  refine ⟨took, next, below, ?_⟩
  have last : ok (accepted took, ({ n with iface := { core := next } } : NetOf p)) =
      ok (answer, n') := by
    cases took <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj stored) <;>
      simpa [accepted] using rest
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj last)
  exact ⟨rfl, rfl⟩

end NetCalls
