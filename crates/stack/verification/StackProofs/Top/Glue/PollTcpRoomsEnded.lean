import StackProofs.Effect.Sockets.RoomsEnded
import StackProofs.Effect.Sockets.TcpLeaving
import StackProofs.Top.Glue.PollTcpEntriesMetaEq

/-! # The end of a poll changes an entry's room only

It may forget the rooms. The state, the tag and the generation of every entry stay. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

/-- No socket starts to leave. -/
theorem TcpEntriesMetaEq.leaving {before after : TcpSocks} (same : TcpEntriesMetaEq tcp before after) {i : Usize}
    (stays : sockets.tcp.TcpSockets.leaving tcp before i = ok false) :
    sockets.tcp.TcpSockets.leaving tcp after i = ok false := by
  obtain ⟨es, read, none_⟩ := StackEffect.tcpSockets_leaving_iff.mp stays
  obtain ⟨es', read', length, at_⟩ := same es read
  refine StackEffect.tcpSockets_leaving_iff.mpr ⟨es', read', ?_⟩
  cases here' : es'[i]? with
  | none => rfl
  | some e' =>
    have inside : i.val < es.val.length := Nat.lt_of_lt_of_eq (List.getElem?_eq_some_iff.mp here').1 length
    have here : es[i]? = some es.val[i.val] := List.getElem?_eq_getElem inside
    rw [here] at none_
    simpa [StackEffect.isLeaving, (at_ i _ e' here here').1] using none_

variable (tcpEntries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
  tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
include tcpEntries

theorem roomsForgot_metaEq {before after : TcpSocks} (forgot : StackEffect.RoomsForgot tcp before after) :
    TcpEntriesMetaEq tcp before after := by
  obtain ⟨old, new, read, read', length, forgot⟩ := forgot.read tcpEntries
  intro es reads
  obtain rfl := Library.ok_inj (read.symm.trans reads)
  refine ⟨new, read', length, fun i e e' here here' => ?_⟩
  obtain ⟨was, at_, rfl⟩ := forgot i.val e' here'
  obtain rfl := Option.some.inj (at_.symm.trans here)
  exact ⟨rfl, rfl, rfl⟩

theorem roomsEnded_metaEq {before : TcpSocks} {entries : TE} {epoch : U64} {mark : Bool}
    (ended : StackEffect.RoomsEnded tcp before entries epoch mark) :
    TcpEntriesMetaEq tcp before { before with entries } := by
  have left := ended.left
  split at left
  · exact roomsForgot_metaEq tcpEntries left
  · subst left
    exact .refl tcp before

#print axioms roomsEnded_metaEq

end StackGlue.Poll
