import StackProofs.Acceptance.PublicProfile

/-! # A table of UDP sockets that got no more memory is the table it was -/

open Aeneas Aeneas.Std Result fictionet_stack
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}

theorem UdpGrown.refused (lawful : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (config : fictionet_layer_udp.memory.Config) (rows : Rows) (entries : UE) :
    UdpGrown udp config rows entries false rows entries where
  rows := ⟨[], rfl, .none lawful rows, fun _ mem => nomatch mem⟩
  entries old read := ⟨old, read, by simp⟩

end StackGlue.Poll
