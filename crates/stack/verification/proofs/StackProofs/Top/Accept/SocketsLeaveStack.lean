import StackProofs.Acceptance.Program
import StackProofs.Effect.Sockets.TcpConnect
import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Accept.TellsNames

/-! # A call that leaves IP as it is

`LeavesIp` names the calls that make IP owe nothing. The stack stays as it was, and no UDP socket that had a port loses it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {before after : p.State} {o : Offsets} {s : Settings} {r more : Records} {g told : Program} {step : Step}

theorem stack_of_leaves (call : PublicCall p before after) (shown : StepOf call step) (leaves : LeavesIp g step) :
    after.ifaceState.stack = before.ifaceState.stack := by
  unfold LeavesIp at leaves
  rw [shown.said] at leaves
  cases call
  case connect ran => exact congrArg (·.stack) (StackEffect.tcpSockets_connect_frame (StackEffect.tcp_view_connect _ ▸ ran))
  all_goals first | rfl | cases leaves

theorem TellsOne.ports_stay (tells : TellsOne o s r more g told step) (leaves : LeavesIp g step) {h : sockets.UdpHandle}
    (mine : h ∈ g.udps) {at_ : Usize × U16} (port : g.port h = some at_) : h ∈ told.udps ∧ told.port h = some at_ := by
  cases renamed : renames step.call with
  | false =>
    obtain ⟨udps, ports, -⟩ := tells.sameUdpNames renamed
    exact ⟨udps ▸ mine, ports ▸ port⟩
  | true =>
    have udp := tells.2.1
    unfold LeavesIp at leaves
    rcases renames_cases renamed with ⟨_, k, is⟩ | ⟨b, _, is⟩ | ⟨k, is⟩ <;> rw [is] at udp leaves
    · obtain ⟨-, -, new, -, -, _, -, rfl⟩ := udp
      have other : h ≠ k := fun same => new (same ▸ mine)
      simpa [Program.withoutUdp, put, other] using ⟨mine, port⟩
    · obtain ⟨-, -, none_, _, _, -, -, -, -, -, rfl⟩ := udp
      have other : h ≠ b := by rintro rfl; cases port.symm.trans none_
      simpa [put, other] using ⟨mine, port⟩
    · exact leaves.elim

#print axioms stack_of_leaves
#print axioms TellsOne.ports_stay

end StackAccept
