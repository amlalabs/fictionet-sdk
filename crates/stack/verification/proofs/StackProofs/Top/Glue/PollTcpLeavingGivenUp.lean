import StackProofs.Top.Glue.PollTcpLeavingRows
import StackProofs.Top.Glue.PollTcpLeft

/-! # No program holds a row that its socket left

`TcpLeavingGivenUp`: TCP was told to let the connection go, or the row is CLOSED. A poll keeps it, and so do the calls, those
that let a socket go (`TcpLeft`) and those that let none go (`TcpLeavingStays`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpLayerTopInv (SlotSome)
open TcpTop (GivenUp)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {one two : sockets.tcp.TcpSockets TM TE B G C O} {at_ : Usize}

def TcpLeavingGivenUp (tcp : sockets.TcpMemory TM TE B G C O) (table : sockets.tcp.TcpSockets TM TE B G C O) : Prop :=
  ∀ i row, sockets.tcp.TcpSockets.leaving tcp table i = ok true →
    SlotSome tcp.fictionet_layer_tcpmemoryMemoryInst table.host i row → GivenUp row

theorem TcpLeavingGivenUp.rows (given : TcpLeavingGivenUp tcp one) (kept : TcpLeavingRowsKept tcp one two) :
    TcpLeavingGivenUp tcp two := fun i row leaves slot =>
  have ⟨was, rows⟩ := kept i leaves
  have ⟨old, held, same⟩ := rows row slot
  (given i old was held).held_as same

theorem TcpLeavingGivenUp.stays (given : TcpLeavingGivenUp tcp one) (stays : TcpLeavingStays tcp one two) :
    TcpLeavingGivenUp tcp two := fun i row leaves slot =>
  have was := stays.leaves i leaves
  have ⟨old, held, stands, _⟩ := stays.rows i row was slot
  (given i old was held).stands stands

theorem TcpLeavingGivenUp.left (given : TcpLeavingGivenUp tcp one) (left : TcpLeft tcp at_ one two) :
    TcpLeavingGivenUp tcp two := by
  intro i row leaves slot
  by_cases own : i = at_
  · subst own
    exact left.given row slot
  · obtain ⟨was, old, held, same⟩ := left.others i row own leaves slot
    exact same ▸ given i old was held

end StackGlue.Poll
