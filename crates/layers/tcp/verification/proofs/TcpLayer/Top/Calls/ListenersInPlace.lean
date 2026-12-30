import TcpLayer.Top.Calls.ListenersKept
import TcpLayer.Top.Calls.PutOffOnlyKept
import TcpLayer.Top.Join.HoldersInPlace
import TcpLayer.Top.Join.RowsKeptSendHeld

/-! # Writes on the table itself take no SYN

A table that is stored another way, octets written in the free room of a send ring, and a SEND or a receive made on the row
itself keep the connections of listeners (`ListenersKept`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines.Storage (RowsAgree)
open TcpLayerTopInv TcpLayerTopJoin TcpLayerNoHangs TcpLayerStepClock TcpRowKept

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {s : Tcp M Bf Rn Rw Ow}
  {now : U64} {rows : Rw} {row row' : conn.Conn Bf Rn} {i count : Usize} {back : Option (conn.Conn Bf Rn) → Rw} {untimed : Bool}

theorem ListenersKept.of_rows_agree (same : RowsAgree mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst rows s.rows) :
    ListenersKept mem s { s with rows } :=
  .of_numbers ⟨⟨rfl, rfl, rfl, le_rfl⟩, same.count, fun i row read => ⟨row, (same.row i).symm.trans read, .same rfl⟩⟩
    (RowsKept.of_reads same.count fun i => .inl (same.row i)).holders

theorem ListenersKept.of_rows_held (held : TcpLayerTopFrameSendHeld.RowsHeld mem laws s rows) : ListenersKept mem s { s with rows } :=
  .of_numbers (.of_kept ((HostKept.refl s).of_frame (.of_rowsHeld laws held))) (RowsKept.of_rowsHeld held).holders

/-- The row written back. -/
private theorem ListenersKept.written (laws : TcpStorageLaws mem)
    (place : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows i = ok (some row, back))
    (kept : RowKept mem.coreconvertAsMutSelf_RunsSliceRunInst (callSeat Untaking s { s with clock := effNow s now }) row' row)
    (held : HoldersKept mem s { s with text_untimed := untimed, clock := effNow s now, rows := back (some row') }) :
    ListenersKept mem s { s with text_untimed := untimed, clock := effNow s now, rows := back (some row') } :=
  .of_numbers (.of_kept ((HostKept.refl s).of_frame (.some laws place kept))) held

theorem ListenersKept.of_send_in_place (laws : TcpStorageLaws mem) {urgent : Bool} {answer}
    (place : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows i = ok (some row, back))
    (ran : user.Conn.send_written_urgent
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row count urgent = ok (answer, row')) :
    ListenersKept mem s { s with text_untimed := untimed, clock := effNow s now, rows := back (some row') } :=
  .written laws place (TcpRowKept.«fictionet_layer_tcp.user.Conn.send_written_urgent» ran)
    (RunsKept.of_send_written laws place ran rfl).holders

theorem ListenersKept.of_consume_in_place (laws : TcpStorageLaws mem)
    (place : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows i = ok (some row, back))
    (ran : user.Conn.consume
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row count = ok row') :
    ListenersKept mem s { s with clock := effNow s now, rows := back (some row') } :=
  .written laws place (untimed := s.text_untimed) (TcpRowKept.«fictionet_layer_tcp.user.Conn.consume» ran)
    (.of_consume laws place ran rfl)

end TcpTop
