import StackProofs.Top.Accept.MessagesStep
import StackProofs.Top.Accept.UdpNamesHeld

/-! # A port that no socket of the program has is free in UDP's rows -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {state : p.State} {g : Program}

theorem UdpNamesHeld.port_free (names : UdpNamesHeld state g) {port : Nat} (none_ : NoSocket g port) :
    PortFree p.udp.fictionet_layer_udpmemoryMemoryInst state.sockets.udp.udp.rows port := by
  intro i row read bound is
  have named : udpNames state i = ok (row.address, row.port) := by
    unfold udpNames udpNameAt; rw [read]; simp
  by_cases mine : ∃ h ∈ g.udps, i.val = h.row.val
  · obtain ⟨h, has, at_⟩ := mine
    have own := congrArg Prod.snd (Library.ok_inj (named.symm.trans (names.held h has i at_)))
    cases known : g.port h with
    | none => exact bound (by simpa [known] using own)
    | some q =>
      rw [known] at own
      exact none_ h has q.1 q.2 known ((congrArg UScalar.val own).symm.trans is)
  · push Not at mine
    exact bound (congrArg Prod.snd (Library.ok_inj (named.symm.trans (names.free i mine))))

#print axioms UdpNamesHeld.port_free

end StackAccept
