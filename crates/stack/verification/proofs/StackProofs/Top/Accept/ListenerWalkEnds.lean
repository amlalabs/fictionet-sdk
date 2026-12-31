import StackProofs.Top.Accept.ListenerOpens
import StackProofs.Top.Accept.ListenerPartsKept
import StackProofs.Top.Accept.ListenerShows

/-! # What the calls that open a listener, close it and abort it told

Each starts where the program stands (`ListenerAlong.start`). Its law is `ListenerAlong.opens` or `ListenerAlong.gives_up`, and its
memory and places come from the calls on sockets that it was made of (`ListenerPartsKept.lean`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {s : Settings} {n : Nat} {i : p.Iface} {before after : p.Sockets} {g : Program} {r : Records}
  {step : Step} {D : Type} {driver : device.Device D} {device : D}

theorem Stands.open_listener_walk (stands : Stands codeOffsets s n i before g r) {at_ : sockets.ListenEndpoint} {backlog : Usize}
    {buffers : sockets.layout.TcpBuffers} {options : sockets.tcp.TcpOptions} {answer}
    (ran : sockets.listener.SocketSet.listen p.tcp p.udp before at_ backlog buffers options = ok (answer, after))
    (shown : StepOf (PublicCall.openListener (p := p.on driver) (before := ⟨i, device, before⟩) at_ backlog buffers options answer after ran) step) :
    ∃ told more, ListenerTold s n i g r step before after told more := by
  have here : AtInterface i step := ⟨shown.atInterface.now, shown.atInterface.addressing⟩
  obtain ⟨told, more, opened⟩ := (ListenerAlong.start stands here).opens (listen_run ran) here fun asked left what alone no =>
    (congrFun shown.denied what).mpr ⟨asked, left, alone, no.on driver⟩
  obtain ⟨_, _, onward⟩ := opened.onward
  obtain ⟨_, _, taken, gone⟩ := opened.parts
  rw [Records.and_nothing] at onward
  exact ⟨told, more, {
    along := opened.stands
    user := by rw [shown.said]; exact opened.opens
    memory := by rw [shown.said]; exact gone.gone (taken.memory (fun _ => TakesPart.keeps) .start).tells
    places := (gone.places (taken.places .start)).makes (.inr ⟨_, _, _, _, _, shown.said⟩)
    onward := ⟨_, _, onward⟩ }⟩

/-- Both calls that end a listener. -/
private theorem Stands.end_listener_walk (stands : Stands codeOffsets s n i before g r) (here : AtInterface i step)
    {listener : sockets.listener.Listening} (minted : ListenerMinted listener) {gently : Bool} {answer}
    (ran : sockets.listener.SocketSet.give_up p.tcp p.udp before listener gently = ok (answer, after))
    (said : step.call = .listenerClose gently listener answer) :
    ∃ told more, ListenerTold s n i g r step before after told more := by
  obtain ⟨_, _, stood⟩ := id stands
  obtain ⟨told, more, gone⟩ := (ListenerAlong.start stands here).gives_up (before := g) (now := r) (give_up_run ran) here minted.first
    { state := fun _ h has _ _ at_ => (stood.with_.state_now ((stood.with_.program.tcps h).mp has).choose_spec.1 at_).2
      follows := fun _ has => ⟨has, rfl⟩ }
  have onward := gone.onward
  rw [Records.and_nothing] at onward
  exact ⟨told, more, {
    along := gone.stands
    user := by rw [said]; exact gone.gives
    memory := gone.parts.gone (fun _ here => nomatch here)
    places := .inl (gone.parts.no_place.trans (congrArg _ (Records.and_nothing r)))
    onward := ⟨_, _, onward⟩ }⟩

theorem Stands.close_listener_walk (stands : Stands codeOffsets s n i before g r) {listener : sockets.listener.Listening}
    (minted : ListenerMinted listener) {answer}
    (ran : sockets.listener.SocketSet.close_listener p.tcp p.udp before listener = ok (answer, after))
    (shown : StepOf (PublicCall.closeListener (p := p.on driver) (before := ⟨i, device, before⟩) listener minted answer after ran) step) :
    ∃ told more, ListenerTold s n i g r step before after told more :=
  stands.end_listener_walk ⟨shown.atInterface.now, shown.atInterface.addressing⟩ minted ran shown.said

theorem Stands.abort_listener_walk (stands : Stands codeOffsets s n i before g r) {listener : sockets.listener.Listening}
    (minted : ListenerMinted listener) {answer}
    (ran : sockets.listener.SocketSet.abort_listener p.tcp p.udp before listener = ok (answer, after))
    (shown : StepOf (PublicCall.abortListener (p := p.on driver) (before := ⟨i, device, before⟩) listener minted answer after ran) step) :
    ∃ told more, ListenerTold s n i g r step before after told more :=
  stands.end_listener_walk ⟨shown.atInterface.now, shown.atInterface.addressing⟩ minted ran shown.said

end StackAccept
