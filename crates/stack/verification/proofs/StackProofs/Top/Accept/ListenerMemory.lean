import StackProofs.Top.Accept.ListenerAlong

/-! # The memory that a call on a listener told of

A call on a listener takes sockets first, and gives sockets up only after that. While it takes them, new memory on record is only
for the rows it was given, with the size it asks for (`ListenerMemory`): no row loses its memory, which a later socket of the call
could take. So `TellsMemory` holds of the whole (`ListenerMemory.tells`), and each socket given up keeps it
(`TellsMemory.gives_up`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect.StorageSliceVec (memoryPlaces)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {s : Settings} {r more later : Records} {asked : Option sockets.layout.TcpBuffers} {g now told : Program}
  {call : ProgramCall} {part : Step} {h : sockets.TcpHandle}

/-- In a call so far, `more` came and the program `g` became `now`: new memory is for a row given in it, of the size `asked`. -/
def ListenerMemory (s : Settings) (asked : Option sockets.layout.TcpBuffers) (g : Program) (more : Records) (now : Program) :
    Prop :=
  ∃ given, now.tcpRows = given ++ g.tcpRows ∧ ∀ e ∈ more.tcpLog, ∀ row memory, e.fitted row = some memory →
    s.tcpAtOpen = true ∧ (∃ new ∈ given, new.val = row) ∧
      ∃ buffers places, asked = some buffers ∧ sockets.layout.TcpPlaces.at_open buffers = ok places ∧ memory = memoryPlaces places

theorem ListenerMemory.start : ListenerMemory s asked g {} g := ⟨[], rfl, fun _ here => absurd here List.not_mem_nil⟩

/-- One call on a socket more, which gives none up. -/
theorem ListenerMemory.step (memory : ListenerMemory s asked g more now) (tells : ListenerTells s r more later part now told)
    (one : ofListener part.call = true) (stays : part.call.goneTcp = none)
    (size : ∀ buffers ∈ tcpBuffersAsked part.call, buffers ∈ asked) : ListenerMemory s asked g (more.and later) told := by
  obtain ⟨old, before, all⟩ := memory
  obtain ⟨new, rows, -⟩ := tells.rows
  refine ⟨new ++ old, by rw [rows, before, List.append_assoc], fun e member row memory fitted => ?_⟩
  rcases List.mem_append.mp member with here | here
  · exact (all e here row memory fitted).imp_right (And.imp_left fun ⟨_, given, is⟩ => ⟨_, List.mem_append_right _ given, is⟩)
  · obtain ⟨atOpen, ⟨-, -, left⟩ | ⟨⟨_, made, is⟩, _, _, wanted, places⟩⟩ := tells.memory e here row memory fitted
    · have := left stays
      generalize part.call = call at one this
      cases call <;> first | (cases one; done) | cases this
    · obtain rfl := List.append_cancel_right (rows.symm.trans (tells.tells.new_row made))
      exact ⟨atOpen, ⟨_, by simp, is⟩, _, _, size _ wanted, places⟩

/-- **`TellsMemory` for a call on a listener** that gave no socket up so far. -/
theorem ListenerMemory.tells (memory : ListenerMemory s (tcpBuffersAsked call) g more now) :
    TellsMemory s more.tcpLog g now call :=
  let ⟨given, rows, all⟩ := memory
  fun e member row memory fitted => (all e member row memory fitted).imp_right fun new => .inr ⟨⟨given, rows, new.1⟩, new.2⟩

/-- One socket more that the call gave up. -/
theorem TellsMemory.gives_up (memory : TellsMemory s more.tcpLog g now call)
    (tells : ListenerTells s r more later part now (now.withoutTcp h)) (opens : part.call.newTcp = none) :
    TellsMemory s (more.and later).tcpLog g (now.withoutTcp h) call := by
  intro e member row memory' fitted
  rcases List.mem_append.mp member with here | here
  · exact (memory e here row memory' fitted).imp_right
      (Or.imp_left (And.imp_right fun off k has => off k (List.mem_filter.mp has).1))
  · refine (tells.memory e here row memory' fitted).imp_right fun from_ => ?_
    obtain ⟨none_, off, -⟩ | ⟨⟨_, made, -⟩, -⟩ := from_
    · exact .inl ⟨none_, off⟩
    · cases opens.symm.trans made

end StackAccept
