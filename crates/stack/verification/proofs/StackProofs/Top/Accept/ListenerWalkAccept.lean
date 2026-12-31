import StackProofs.Top.Accept.ListenerAccepts
import StackProofs.Top.Accept.ListenerPartsKept
import StackProofs.Top.Accept.ListenerShows

/-! # What `accept` told the program -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {s : Settings} {n : Nat} {i : p.Iface} {before after : p.Sockets} {g : Program} {r : Records}
  {step : Step} {D : Type} {driver : device.Device D} {device : D}

theorem Stands.accept_walk (stands : Stands codeOffsets s n i before g r) {listener kept : sockets.listener.Listening}
    (minted : ListenerMinted listener) {answer}
    (ran : sockets.listener.SocketSet.accept p.tcp p.udp before listener = ok (answer, after, kept))
    (shown : StepOf (PublicCall.accept (p := p.on driver) (before := ⟨i, device, before⟩) listener minted answer after kept ran)
      step) :
    ∃ told more, ListenerTold s n i g r step before after told more := by
  have at_ : AtInterface i step := ⟨shown.atInterface.now, shown.atInterface.addressing⟩
  obtain ⟨told, more, done⟩ := (ListenerAlong.start stands at_).accepts at_ (accept_run ran) minted.first minted.port minted.hop
    fun asked _ no => shown.denied ▸ ⟨asked, no.on driver⟩
  have said : step.call = .tcpAccept listener answer kept := shown.said
  refine ⟨told, more, done.stands, said ▸ done.accepts, ListenerMemory.tells (done.parts.memory ?_ .start),
    (done.parts.places .start).makes (.inl ⟨_, _, _, said⟩), _, _, done.onward⟩
  rw [said]
  exact fun _ is => is.elim TakesPart.keeps fun ⟨_, _, is⟩ => by subst is; exact ⟨rfl, nofun⟩

end StackAccept
