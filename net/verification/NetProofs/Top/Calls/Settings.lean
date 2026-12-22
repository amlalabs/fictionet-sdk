import NetProofs.Lemmas.Calls.Base
import StackProofs.Effect.InterfaceStack

/-! # The settings of an interface are the stack's calls -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll

set_option autoImplicit false

namespace NetCalls

variable {p : PublicProfile} {n n' : NetOf p} {dev : p.D}

/-- `Net::set_any_ip` is one `set_any_ip` of the stack. -/
theorem set_any_ip {on : Bool} (ran : fictionet_net.net.Net.set_any_ip p.tcp p.udp n on = ok n') :
    ∃ next below, Leaves (before := stateOf n dev) (one (.setAnyIp on next below)) (stateOf n' dev) := by
  simp only [fictionet_net.net.Net.set_any_ip, fictionet_net.iface.InterfaceOf.set_any_ip, StackEffect.interface_stack_mut_eq, Std.bind_ok] at ran
  obtain ⟨_, inner, rest⟩ := Counted.bind_ok_inv ran
  obtain rfl := Library.ok_inj rest
  obtain ⟨next, run, rest⟩ := Counted.bind_ok_inv inner
  obtain rfl := Library.ok_inj rest
  exact ⟨next, run, rfl⟩

/-- `Net::set_receive_limit` is one `set_receive_limit` of the stack. -/
theorem set_receive_limit {limit : Usize} (ran : fictionet_net.net.Net.set_receive_limit p.tcp p.udp n limit = ok n') :
    ∃ next below, Leaves (before := stateOf n dev) (one (.setReceiveLimit limit next below)) (stateOf n' dev) := by
  simp only [fictionet_net.net.Net.set_receive_limit, fictionet_net.iface.InterfaceOf.set_receive_limit, StackEffect.interface_stack_mut_eq, Std.bind_ok] at ran
  obtain ⟨_, inner, rest⟩ := Counted.bind_ok_inv ran
  obtain rfl := Library.ok_inj rest
  obtain ⟨next, run, rest⟩ := Counted.bind_ok_inv inner
  obtain rfl := Library.ok_inj rest
  exact ⟨next, run, rfl⟩

/-- `Net::set_reassembly_timeout` is one `set_reassembly_timeout` of the stack. The stack's own answer, whether it took the value, does not reach the user. -/
theorem set_reassembly_timeout {timeout : time.Duration} (ran : fictionet_net.net.Net.set_reassembly_timeout p.tcp p.udp n timeout = ok n') :
    ∃ took next below, Leaves (before := stateOf n dev) (one (.setReassemblyTimeout timeout took next below)) (stateOf n' dev) := by
  simp only [fictionet_net.net.Net.set_reassembly_timeout, fictionet_net.iface.InterfaceOf.set_reassembly_timeout, StackEffect.interface_stack_mut_eq, Std.bind_ok] at ran
  obtain ⟨_, inner, rest⟩ := Counted.bind_ok_inv ran
  obtain rfl := Library.ok_inj rest
  obtain ⟨⟨took, next⟩, run, rest⟩ := Counted.bind_ok_inv inner
  obtain rfl := Library.ok_inj rest
  exact ⟨took, next, run, rfl⟩

/-- A hardware address for the stack: the Ethernet address, or none on bare IP. -/
def givenHardware : fictionet_net.wire.HardwareAddress → Option (Std.Array U8 6#usize)
  | .Ethernet address => some address
  | .Ip => none

/-- The user's answer: `Ok` when the stack took the address. -/
def hardwareAnswer : Bool → core.result.Result Unit fictionet_net.net.error.Error
  | true => .Ok ()
  | false => .Err .HardwareAddress

/-- `Net::set_hardware_addr` is one `set_hardware_addr` of the stack, whose answer the user gets. -/
theorem set_hardware_addr {addr : fictionet_net.wire.HardwareAddress} {answer}
    (ran : fictionet_net.net.Net.set_hardware_addr p.tcp p.udp n addr = ok (answer, n')) :
    ∃ took next below, answer = hardwareAnswer took ∧
      Leaves (before := stateOf n dev) (one (.setHardwareAddr (givenHardware addr) took next below)) (stateOf n' dev) := by
  simp only [fictionet_net.net.Net.set_hardware_addr, fictionet_net.iface.InterfaceOf.set_hardware_addr,
    StackEffect.interface_stack_mut_eq, Std.bind_ok] at ran
  obtain ⟨⟨r, on⟩, inner, rest⟩ := Counted.bind_ok_inv ran
  have set : (do
      let r ← Stack.set_hardware_addr n.iface.core.stack (givenHardware addr)
      if r.1 then ok (core.result.Result.Ok (), { core := { n.iface.core with stack := r.2 } })
      else ok (core.result.Result.Err (), { core := { n.iface.core with stack := r.2 } })) = ok (r, on) := by
    cases addr <;> simp only [Std.bind_ok] at inner <;> exact inner
  obtain ⟨⟨took, next⟩, below, stored⟩ := Counted.bind_ok_inv set
  refine ⟨took, next, below, ?_⟩
  have last : ok (hardwareAnswer took, ({ n with iface := { core := { n.iface.core with stack := next } } } : NetOf p)) =
      ok (answer, n') := by
    cases took <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj stored) <;>
      simpa [hardwareAnswer, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        fictionet_net.net.error.Error.Insts.CoreConvertFromHardwareAddrRefused.from] using rest
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj last)
  exact ⟨rfl, rfl⟩

end NetCalls
