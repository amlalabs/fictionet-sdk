import StackProofs.Top.Accept.ListenerMemory
import StackProofs.Top.Accept.ListenerParts
import StackProofs.Top.Accept.ListenerPlaces

/-! # What the calls on sockets of a listener call keep, for the whole of them

Each part keeps `ListenerPlaces`, a part that takes a socket keeps `ListenerMemory`, and one that gives a socket up keeps
`TellsMemory`. So a run of such parts does. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

variable {s : Settings} {r more later : Records} {kind : ProgramCall → Prop} {began g told : Program} {call : ProgramCall}
  {listener : sockets.listener.Listening} {asked : Option sockets.layout.TcpBuffers}

theorem ListenerParts.places (parts : ListenerParts s r kind g more told later) (places : ListenerPlaces s r began more g) :
    ListenerPlaces s r began later told := by
  induction parts with
  | start => exact places
  | call _ tells _ ih => exact ih.step tells.rows tells.places
  | linked _ _ ih =>
    obtain ⟨new, gives, all⟩ := ih
    exact ⟨new, ⟨gives.rows, gives.taken⟩, all⟩

theorem TakesPart.keeps (is : TakesPart listener call) :
    call.goneTcp = none ∧ ∀ buffers ∈ tcpBuffersAsked call, buffers ∈ some listener.buffers := by
  rcases is with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [ProgramCall.goneTcp, tcpBuffersAsked]

/-- Calls that give no socket up, and add sockets with the buffers `asked` alone. -/
theorem ListenerParts.memory (parts : ListenerParts s r kind g more told later)
    (all : ∀ call, kind call → call.goneTcp = none ∧ ∀ buffers ∈ tcpBuffersAsked call, buffers ∈ asked)
    (memory : ListenerMemory s asked began more g) : ListenerMemory s asked began later told := by
  induction parts with
  | start => exact memory
  | linked _ _ ih => exact ih
  | call _ tells is ih => exact ih.step tells tells.one (all _ is).1 (all _ is).2

theorem ListenerParts.gone (parts : ListenerParts s r GivesPart g more told later) (memory : TellsMemory s more.tcpLog began g call) :
    TellsMemory s later.tcpLog began told call := by
  induction parts with
  | start => exact memory
  | linked _ _ ih => exact ih
  | call _ tells is ih =>
    have gone := tells.tells
    obtain ⟨_, is | is⟩ := is <;> rw [is] at gone
    · obtain rfl := gone.2.1
      exact ih.gives_up tells (by rw [is]; rfl)
    · obtain rfl := gone.2.2
      exact ih.gives_up tells (by rw [is]; rfl)

end StackAccept
