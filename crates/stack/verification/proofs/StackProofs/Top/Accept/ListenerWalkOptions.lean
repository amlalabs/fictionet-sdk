import StackProofs.Top.Accept.ListenerPartsKept
import StackProofs.Top.Accept.ListenerSetsOptions
import StackProofs.Top.Accept.ListenerShows

/-! # What `set_listener_options` told the program -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {s : Settings} {n : Nat} {i : p.Iface} {before : p.Sockets} {after : p.TcpTable} {g : Program}
  {r : Records} {step : Step} {D : Type} {driver : device.Device D} {device : D}

theorem Stands.listener_options_walk (stands : Stands codeOffsets s n i before g r)
    {listener kept : sockets.listener.Listening} (minted : ListenerMinted listener) {options : sockets.tcp.TcpOptions} {answer}
    (ran : sockets.calls.TcpCallsMutATcpSockets.set_listener_options p.tcp before.tcp listener options =
      ok (answer, after, kept))
    (shown : StepOf (PublicCall.setListenerOptions (p := p.on driver) (before := ⟨i, device, before⟩)
      listener minted options answer after kept ran) step) :
    ∃ told more, ListenerTold s n i g r step before { before with tcp := after } told more := by
  have at_ : AtInterface i step := ⟨shown.atInterface.now, shown.atInterface.addressing⟩
  obtain ⟨⟨_, _, _⟩, view, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj ran
  obtain ⟨⟨_, _, now⟩, loop, ran⟩ := Library.bind_ok_inv view
  cases Library.ok_inj ran
  obtain ⟨run, rfl⟩ := set_listener_options_run loop
  obtain ⟨told, more, done⟩ := (ListenerAlong.start stands at_).sets_options at_ run minted.first
  have said := shown.said
  refine ⟨told, more, done.stands, ?_, ListenerMemory.tells (done.parts.memory ?_ .start),
    .inl ((done.parts.same_places ?_).trans (congrArg _ (Records.and_nothing r))), _, _,
    Records.and_nothing r ▸ done.onward⟩
  · rw [said]
    exact ⟨done.sets, by cases answer <;> simp⟩
  · rintro _ ⟨_, _, rfl⟩
    exact ⟨rfl, nofun⟩
  · rintro _ _ ⟨_, _, is⟩
    cases is

end StackAccept
