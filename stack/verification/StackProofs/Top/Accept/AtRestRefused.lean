import StackProofs.Top.Accept.ReadsStored

/-! # What is left after a poll in which the device refused a frame

`left_of_refused` is the whole clause `PollDoes.left` for a poll in which the device refused a frame: the
text then asks only that Link's and IP's records have a run, and they have one.

NOT PROVED here: the clause for a poll in which the device took every frame. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackAcceptJoin

/-- In a poll in which the device refused a frame, only Link's and IP's records are asked for a run. -/
theorem NothingLeft.of_refused {o : Offsets} {s : Settings} {r : Records} {g : Program} {noRoom : Prop}
    {addressing : iface.Addressing} {clock : Int} (refused : noRoom) (link : LinkNow s r fun _ => True)
    (ip : IpNow s r fun _ => True) : NothingLeft o s r g noRoom addressing clock where
  syns _ _ := ⟨.inr (.unsent (.refused refused)), fun _ _ _ _ => .inr (.unsent (.refused refused))⟩
  stream _ _ _ _ _ _ _ := .inr (.inr (.refused refused))
  connections _ := fun ⟨_, _, _, _, _, _, _, _, _, _, free⟩ => free (.refused refused)
  resets _ _ _ _ _ := .refused refused
  datagrams _ _ _ _ := .inr (.inl refused)
  messages := by
    obtain ⟨st, run, -⟩ := ip
    exact ⟨st, run, fun _ _ _ => by simp only [refused, or_true]⟩
  answers := by
    obtain ⟨q, run, -⟩ := link
    exact ⟨q, run, .inr refused, .inr refused⟩

/-- The clause `PollDoes.left` for a call in which the device refused a frame. -/
theorem left_of_refused {o : Offsets} {s : Settings} {r : Records} {step : Step} (hold : RecordsHold o s r)
    (refused : step.refused ≠ []) (g : Program) : NothingLeft o s r g step.noRoom step.addressing step.now :=
  .of_refused refused (linkNow_of_holds hold) hold.control

#print axioms left_of_refused

end StackAccept
