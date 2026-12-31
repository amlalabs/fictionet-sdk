import StackProofs.Acceptance.TcpTableMemory

/-! # The memory of a table of TCP sockets that never gets more -/

open Aeneas Aeneas.Std Result fictionet_stack
open Machines.Storage
open StackEffect.StorageSliceVec (TcpGrown TcpMemoryLaws)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}

theorem TcpGrown.refused
    (lawful : RowsLawful tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (rows : C) (entries : TE) : TcpGrown tcp rows entries false rows entries where
  rows := ⟨[], rfl, .none lawful rows, fun _ mem => nomatch mem⟩
  entries old read := ⟨old, read, by simp⟩

/-- Rows that keep what they had from the start: no request for more is granted. -/
theorem tcpMemoryLaws_refused
    (lawful : RowsLawful tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (atStart : tcp.AT_OPEN = ok false) (rowMemory : ∀ rows places, tcp.row_memory rows places = ok (none, rows))
    (grow : ∀ rows entries, tcp.grow rows entries = ok (false, rows, entries)) : TcpMemoryLaws tcp where
  atOpen := ⟨false, atStart⟩
  grow rows entries := ⟨false, rows, entries, grow rows entries, TcpGrown.refused lawful rows entries⟩
  rowMemory rows places := ⟨none, rows, rowMemory rows places, .refl _ _, nofun,
    fun atOpen => nomatch Library.ok_inj (atStart.symm.trans atOpen)⟩

end StackGlue.Poll
