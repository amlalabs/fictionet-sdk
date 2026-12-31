import StackProofs.Effect.Sockets.UdpTableReused
import StackProofs.Top.Accept.ProgramOfUdpFrame

/-! # The UDP table after rows that no handle names were left or made

An open and the end of a poll free the rows of closed sockets and may make new ones (`UdpTableReused`). The entry of a socket stays
as it was, so what the program knows of its UDP sockets stays true.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackEffect

variable {p : PublicProfile} {set set' : p.Sockets} {g : Program} {r : Records}

/-- The entry of a socket is the one it was. -/
theorem UdpEntryAt.reused {row : U32} {e : sockets.UdpEntry} (at_ : UdpEntryAt set row e)
    (reused : UdpTableReused p.udp set.udp set'.udp) (state : e.state = .Named) : UdpEntryAt set' row e := by
  obtain ⟨old, read, here⟩ := at_
  obtain ⟨new, now, each⟩ := reused.entries old read
  have one := each row.val
  rw [here] at one
  generalize is : new.val[row.val]? = e' at one
  cases one with
  | same => exact ⟨new, now, is⟩
  | left leaving => cases state.symm.trans leaving

theorem SameUdpRows.of_reused (reused : UdpTableReused p.udp set.udp set'.udp) : SameUdpRows set set' := by
  obtain ⟨old, _, read, _, _⟩ := p.storage.udpEntries set.udp.entries
  obtain ⟨new, now, each⟩ := reused.entries old read
  refine ⟨fun row e' at' => ?_, fun row e at_ => ?_, fun row e at_ state slot was place held => ?_⟩
  · obtain ⟨_, read', at'⟩ := at'
    cases Library.ok_inj (now.symm.trans read')
    have one := each row.val
    rw [at'] at one
    generalize was : old.val[row.val]? = e at one
    cases one with
    | same => exact .inl ⟨_, ⟨old, read, was⟩, rfl, rfl⟩
    | left => exact .inl ⟨_, ⟨old, read, was⟩, rfl, rfl⟩
    | new =>
      refine .inr ⟨rfl, ?_⟩
      rintro e ⟨_, read', at_⟩
      cases Library.ok_inj (read.symm.trans read')
      cases was.symm.trans at_
  · obtain ⟨_, read', at_⟩ := at_
    cases Library.ok_inj (read.symm.trans read')
    have one := each row.val
    rw [at_] at one
    generalize is : new.val[row.val]? = e' at one
    cases one <;> exact ⟨_, ⟨new, now, is⟩, rfl, rfl⟩
  · obtain ⟨_, read', at_⟩ := at_
    exact ⟨was, (reused.named _ read' slot e (by rw [slice_getElem?_eq_val, place]; exact at_) state).trans held, .refl _⟩

/-- Leaving and making rows that no handle names changes nothing of the ledger. -/
theorem UdpTableOf.reused (table : UdpTableOf set g r) (reused : UdpTableReused p.udp set.udp set'.udp) :
    UdpTableOf set' g r := by
  have rows := SameUdpRows.of_reused reused
  refine table.same_rows rows (.set g _ _ _ _) (fun h e' named => ?_) table.drafted
  obtain ⟨e, was⟩ := rows.named named
  have socket := table.udp h e was
  obtain ⟨_, now, read⟩ := was.2.1.reused reused socket.named
  obtain ⟨_, now', read'⟩ := named.2.1
  cases Library.ok_inj (now.symm.trans now')
  cases Option.some.inj (read.symm.trans read')
  exact socket

end StackAccept
