import FictionetStack.Groups.sockets_ListenEndpoint
import FictionetStack.Groups.sockets_layout_TcpPlaces
import Library
import StackProofs.Lemmas.SliceWritten

/-! # What names a socket in the TCP entries: the state, the tag and the generation -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type}

local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

/-- Entry-table metadata preservation on `TcpSockets`: `as_ref` preserves slice
length and per-slot `(state, tag, generation)`. -/
def TcpEntriesMetaEq (tcp : sockets.TcpMemory TM TE B G C O) (ts ts' : TcpSocks) : Prop :=
  ∀ es, tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts.entries = ok es →
    ∃ es', tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ts'.entries = ok es' ∧
      es'.length = es.length ∧
      ∀ (i : Usize) (e e' : sockets.TcpEntry), es[i]? = some e → es'[i]? = some e' →
        e'.state = e.state ∧ e'.tag = e.tag ∧ e'.generation = e.generation

theorem TcpEntriesMetaEq.refl (tcp : sockets.TcpMemory TM TE B G C O) (ts : TcpSocks) :
    TcpEntriesMetaEq tcp ts ts :=
  fun es hRef => ⟨es, hRef, rfl, fun _ _ _ h1 h2 => by
    cases Option.some.inj (h1.symm.trans h2); exact ⟨rfl, rfl, rfl⟩⟩

theorem TcpEntriesMetaEq.trans {tcp : sockets.TcpMemory TM TE B G C O} {a b c : TcpSocks}
    (h1 : TcpEntriesMetaEq tcp a b) (h2 : TcpEntriesMetaEq tcp b c) :
    TcpEntriesMetaEq tcp a c := by
  intro esA hRefA
  obtain ⟨esB, hRefB, hLen1, hAt1⟩ := h1 esA hRefA
  obtain ⟨esC, hRefC, hLen2, hAt2⟩ := h2 esB hRefB
  refine ⟨esC, hRefC, hLen2.trans hLen1, fun i eA eC hA hC => ?_⟩
  have hiB : i.val < esB.val.length := by
    have hiA : i.val < esA.val.length := (List.getElem?_eq_some_iff.mp hA).1
    have hL : esB.val.length = esA.val.length := hLen1
    omega
  have hB : esB[i]? = some (esB.val[i.val]'hiB) := by
    rw [slice_getElem?_eq_val]; exact List.getElem?_eq_getElem hiB
  have p1 := hAt1 i eA (esB.val[i.val]'hiB) hA hB
  have p2 := hAt2 i (esB.val[i.val]'hiB) eC hB hC
  exact ⟨p2.1.trans p1.1, p2.2.1.trans p1.2.1, p2.2.2.trans p1.2.2⟩

end StackGlue.Poll
