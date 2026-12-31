import StackProofs.Top.Accept.ReadsStored

/-! # What is left after a poll in which the device refused a frame

`left_of_refused` is the whole clause `PollDoes.left` for a poll in which the device refused a frame: the
text then asks only that Link's and IP's records have a run, and they have one.

NOT PROVED here: the clause for a poll in which the device took every frame. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackAcceptJoin

/-- In a poll in which the device refused a frame, or which sent all it has to inside the host, nothing is asked of the
transports. -/
theorem NothingLeft.of_excused {o : Offsets} {s : Settings} {r : Records} {g : Program} {noRoom full : Prop}
    {addressing : iface.Addressing} {clock : Int} (refused : noRoom ∨ full)
    (messages : IpNow s r fun st => ∀ f rest, st.q.owed = f :: rest →
      ((∀ address ∈ frameDestinations f, ¬ st.Keeps s.ip (s.medium = .Ip) (msOf clock) address) ∧
        (LinkWaits s r f.nextHop ∨ NoRequestYet s r (msOf clock) f.nextHop)) ∨ noRoom)
    (reports : IpNow s r fun st => st.due = [] ∨ noRoom)
    (answers : LinkNow s r fun q => (q.state.arp.owed = [] ∨ noRoom) ∧ (q.state.nd.owedNa = [] ∨ noRoom)) :
    NothingLeft o s r g noRoom full addressing clock where
  syns _ _ := ⟨.inr (.unsent (.refused refused)), fun _ _ _ _ _ => .inr (.inr (.unsent (.refused refused)))⟩
  stream _ _ _ _ _ _ _ _ := .inr (.inr (.inr (.refused refused)))
  connections _ := fun ⟨_, _, _, _, _, _, _, _, _, _, free⟩ => free (.refused refused)
  resets _ _ _ _ _ := .refused refused
  datagrams _ _ _ _ := .inr (.inl refused)
  messages
  reports
  answers

/-- The clause `PollDoes.left` for a call in which the device refused a frame. -/
theorem left_of_refused {o : Offsets} {s : Settings} {r : Records} {step : Step} (hold : RecordsHold o s r)
    (refused : step.refused ≠ []) (g : Program) {full : Prop} :
    NothingLeft o s r g step.noRoom full step.addressing step.now := by
  obtain ⟨st, control, -⟩ := hold.control
  obtain ⟨q, runs, -⟩ := linkNow_of_holds hold
  exact .of_excused (.inl refused) ⟨st, control, fun _ _ _ => .inr refused⟩ ⟨st, control, .inr refused⟩
    ⟨q, runs, .inr refused, .inr refused⟩

end StackAccept
