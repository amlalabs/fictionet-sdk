import TcpLayer.Top.Join.HoldersSteps
import TcpLayer.Top.Join.ResolutionHost.ConnWaiter

/-! # Whoever held each row holds it after a SEND and a RECEIVE made on the row itself -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {before after : Tcp M Bf Rn Rw Ow}
  {at_ count : Usize} {row next : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}

theorem HoldersKept.of_send_written (laws : TcpStorageLaws mem) {urgent : Bool} {answer}
    (select : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut before.rows at_ = ok (some row, back))
    (sent : user.Conn.send_written_urgent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row count urgent = ok (answer, next))
    (written : after.rows = back (some next)) : HoldersKept mem before after :=
  .of_write laws select written (SameHolder.of_waiter (TcpEffect.send_written_urgent_keeps_waiter sent)).toHeldAs

theorem HoldersKept.of_consume (laws : TcpStorageLaws mem)
    (select : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut before.rows at_ = ok (some row, back))
    (consumed : user.Conn.consume mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row count = ok next)
    (written : after.rows = back (some next)) : HoldersKept mem before after :=
  .of_write laws select written (SameHolder.of_waiter (TcpEffect.consume_keeps_waiter consumed)).toHeldAs

end TcpLayerTopJoin
