import StackProofs.Acceptance.UdpTableMemory

/-! # The memory of a table of UDP sockets that never gets more -/

open Aeneas Aeneas.Std Result fictionet_stack
open Machines.Storage
open StackEffect.StorageSliceVec (UdpGrown UdpMemoryLaws)

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}

theorem UdpGrown.refused (lawful : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (rows : Rows) (entries : UE) : UdpGrown udp rows entries false rows entries where
  rows := ⟨[], rfl, .none lawful rows, fun _ mem => nomatch mem⟩
  entries old read := ⟨old, read, by simp⟩

/-- Rows that keep what they had from the start: no request for more is granted. -/
theorem udpMemoryLaws_refused
    (lawful : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (atStart : udp.AT_OPEN = ok false) (rowMemory : ∀ rows sizes, udp.row_memory rows sizes = ok (none, rows))
    (grow : ∀ rows entries, udp.grow rows entries = ok (false, rows, entries)) : UdpMemoryLaws udp where
  atOpen := ⟨false, atStart⟩
  grow rows entries := ⟨false, rows, entries, grow rows entries, UdpGrown.refused lawful rows entries⟩
  rowMemory rows sizes := ⟨none, rows, rowMemory rows sizes, .refl _ _, nofun,
    fun atOpen => nomatch Library.ok_inj (atStart.symm.trans atOpen)⟩

end StackGlue.Poll
