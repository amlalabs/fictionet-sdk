import StackProofs.Acceptance.PublicProfile
import StackProofs.Effect.Iface.Full

/-! # How a phase of the egress loop ends -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- The device took no frame, or there is nothing more to send now: then `resume` says whether the egress goes on. -/
inductive EgressEnd where
  | full
  | quiet (resume : Bool)

/-- The bit that asks for another phase. -/
def EgressEnd.resumes : EgressEnd → Bool
  | .full => false
  | .quiet resume => resume

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}

/-- What the phase does last: with the device full, the text TCP holds back waits from the clock of the stack. -/
def EgressEnd.settle (tcp : sockets.TcpMemory TM TE B G C O) (s : EgressState R MB D TM UM TE UE B G C O U P Rows Addr) :
    EgressEnd → Result (EgressState R MB D TM UM TE UE B G C O U P Rows Addr)
  | .full => do
    let sockets ← StackEffect.heldTextWaits tcp s.ifaceState.stack.last_now s.sockets
    ok { s with sockets }
  | .quiet _ => ok s

variable {tcp : sockets.TcpMemory TM TE B G C O} {s out : EgressState R MB D TM UM TE UE B G C O U P Rows Addr}

/-- The state stays, before TCP's deadline when the device was full, or TCP's deadline was over, its two calls ran on its host, and the table is marked touched. -/
theorem EgressEnd.settle_cases {ended : EgressEnd} (run : ended.settle tcp s = ok out) :
    (ended = .full → s.ifaceState.stack.last_now < s.sockets.tcp.due_at) ∧ s = out ∨
      s.sockets.tcp.due_at ≤ s.ifaceState.stack.last_now ∧ ∃ held host,
        fictionet_layer_tcp.Tcp.held_text_waits tcp.fictionet_layer_tcpmemoryMemoryInst
          s.sockets.tcp.host s.ifaceState.stack.last_now = ok held ∧
        fictionet_layer_tcp.Tcp.run_timers tcp.fictionet_layer_tcpmemoryMemoryInst
          held s.ifaceState.stack.last_now = ok host ∧
      { s with sockets := { s.sockets with tcp := { s.sockets.tcp with host, touched := true } } } = out := by
  cases ended with
  | quiet => exact .inl ⟨nofun, Library.ok_inj run⟩
  | full =>
    obtain ⟨sockets, waits, run⟩ := Library.bind_ok_inv run
    obtain rfl := Library.ok_inj run
    obtain ⟨early, rfl⟩ | ⟨over, held, host, called, timers, rfl⟩ := StackEffect.heldTextWaits_cases waits
    · exact .inl ⟨fun _ => early, rfl⟩
    · exact .inr ⟨over, held, host, called, timers, rfl⟩

/-- The device is the one the rounds left. -/
theorem EgressEnd.settle_dev {ended : EgressEnd} (run : ended.settle tcp s = ok out) : out.dev = s.dev := by
  obtain ⟨-, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ := settle_cases run <;> rfl

/-- So is the interface. -/
theorem EgressEnd.settle_iface {ended : EgressEnd} (run : ended.settle tcp s = ok out) : out.ifaceState = s.ifaceState := by
  obtain ⟨-, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ := settle_cases run <;> rfl

end StackGlue.Poll
