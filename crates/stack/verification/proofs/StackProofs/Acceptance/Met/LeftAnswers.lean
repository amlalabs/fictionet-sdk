import StackProofs.Acceptance.HeldBack.Host
import StackProofs.Acceptance.WrongLeftAnswers
import StackProofs.Effect.Iface.Asked

/-! # Polls that leave an answer behind

Each example applies a theorem of `WrongLeftAnswers` to concrete polls, so its premises hold together. The polls are written by hand:
they are no runs of our code. -/

open Aeneas Aeneas.Std fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept.Met

open HeldBack (settings)

private def addressing : iface.Addressing :=
  { StackEffect.noAddressing with
    v4 := Array.make 8#usize (⟨0xC0000201#u32, 24#u8⟩ :: List.replicate 7 ⟨0#u32, 0#u8⟩)
    n4 := 1#usize }

/-- A poll on 192.0.2.1/24. -/
private def poll (read wrote : List (List U8)) (refused : List Nat) : Step :=
  { call := .poll ⟨0#u64⟩ .SocketStateChanged, now := 0, read, wrote, refused, addressing }

private theorem polls (read wrote : List (List U8)) (refused : List Nat) :
    PollsWith (poll read wrote refused) read wrote refused := ⟨rfl, rfl, rfl, rfl⟩

/-- A program with a TCP socket, and the polls since the host owed nothing. -/
private def program (before : List Step) : Program := { limit := 1500#usize, now := 0, tcpRows := [0#u32], since := some before }

private theorem knows (before : List Step) : KnowsSince settings (program before) before :=
  ⟨rfl, show min 1500 1500 = 1500 from rfl, rfl, rfl, rfl, List.forall_mem_nil _, List.cons_ne_nil _ _⟩

/-- The requests come, the first reply goes and a SYN is refused. -/
private def first : Step := poll [asks₁, asks₂] [reply₁] [52]

/-- The reply never goes. -/
example : ¬ MessagesAnswered settings (program [first]) (poll [] [segment₁] []) :=
  loses_refuted (knows _) (polls _ _ _) (polls _ _ _)

/-- Three segments go and it still waits. -/
example : ¬ MessagesAnswered settings (program [first]) (poll [] [segment₁, segment₁, segment₁] [28]) :=
  passes_by_refuted (knows _) (polls _ _ _) (polls _ _ _)

/-- The reply stays though the device refused nothing. -/
example : ¬ MessagesAnswered settings (program []) (poll [asks₁, asks₂] [reply₁] []) := leaves_refuted (knows _) (polls _ _ _)

end StackAccept.Met
