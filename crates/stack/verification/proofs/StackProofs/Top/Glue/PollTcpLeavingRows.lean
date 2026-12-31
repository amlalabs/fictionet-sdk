import StackProofs.Top.Glue.PollTcpLeavingKept
import StackProofs.Top.Glue.PollTcpRowsFrame
import TcpLayer.Top.Join.NumbersKept

/-! # The rows that sockets left, through a poll

`TcpTablePolled.leaving_rows`: a row that still leaves after a poll left before it, and is held for the connection it
had. The settlement that lets a row go makes its entry free. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage
open TcpLayerTopInv (SlotSome TcpStorageLaws)
open TcpLayerTopJoin (HeldAs settle_held)

open StackEffect.StorageSliceVec (TcpMemoryLaws)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {one two three : sockets.tcp.TcpSockets TM TE B G C O}

local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

def TcpLeavingRowsKept (tcp : sockets.TcpMemory TM TE B G C O) (one two : TcpSocks) : Prop :=
  ∀ i, sockets.tcp.TcpSockets.leaving tcp two i = ok true → sockets.tcp.TcpSockets.leaving tcp one i = ok true ∧
    ∀ row, SlotSome tcp.fictionet_layer_tcpmemoryMemoryInst two.host i row →
      ∃ old, SlotSome tcp.fictionet_layer_tcpmemoryMemoryInst one.host i old ∧ HeldAs old row

theorem TcpLeavingRowsKept.trans (first : TcpLeavingRowsKept tcp one two) (second : TcpLeavingRowsKept tcp two three) :
    TcpLeavingRowsKept tcp one three := fun i leaves => by
  obtain ⟨mid, late⟩ := second i leaves
  obtain ⟨was, early⟩ := first i mid
  refine ⟨was, fun row slot => ?_⟩
  obtain ⟨old, held, same⟩ := late row slot
  obtain ⟨older, there, equal⟩ := early old held
  exact ⟨older, there, equal.trans same⟩

/-- What a poll does to the rows that sockets left. -/
theorem TcpTablePolled.leaving_rows {after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {reads : U64}
    (moved : TcpTablePolled tcp udp reads one after)
    (tcpEntries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (laws : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst) (memory : TcpMemoryLaws tcp) :
    TcpLeavingRowsKept tcp one after.tcp := by
  have frame : TcpRowsFrame tcp (Machines.callTime reads) (TcpLeavingRowsKept tcp one) :=
    { phase := fun held _ entries kept =>
        kept.trans fun i leaves => ⟨leaving_of_meta tcpEntries entries leaves, held.holders.back i⟩
      settled := by
        rintro a b at_ ⟨_, ⟨_, _, _, _, settle⟩, ⟨rfl, entries⟩ | ⟨rfl, _, _, lent, wrote⟩⟩ kept
        · exact kept.trans fun i leaves => ⟨leaving_of_meta tcpEntries (.of_entries entries) leaves,
            fun row slot => (settle_held laws settle).1 i row slot nofun⟩
        · exact kept.trans fun i leaves =>
            have ⟨ne, was⟩ := leaving_freed tcpEntries lent wrote leaves
            ⟨was, fun row slot => (settle_held laws settle).1 i row slot fun asked => ne asked.2⟩ }
  exact frame.polled laws tcpEntries memory moved fun _ leaves => ⟨leaves, fun row slot => ⟨row, slot, .refl _⟩⟩

#print axioms TcpTablePolled.leaving_rows

end StackGlue.Poll
