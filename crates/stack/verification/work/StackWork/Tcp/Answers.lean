import FictionetLayerTcpCounted.Tcp_Insts_Fictionet_coreLayerHoldsTuple_release
import FictionetLayerTcpCounted.Tcp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal_header
import FictionetLayerTcpCounted.Tcp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal_want
import FictionetLayerTcpCounted.Tcp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal_wrap
import FictionetLayerTcpCounted.Tcp_Insts_Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASlic_978df7def8c14da0
import FictionetLayerTcpCounted.Tcp_Insts_Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASlic_f6599ea8d4a2199b
import FictionetLayerTcpCounted.Tcp_Insts_Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASlic_64849c572c331dc5
import StackWork.Tcp.Bounds
import TcpWork.Calls.TcpDeferred
import TcpWork.Loops.TcpIdleWakeLoop

/-! # The work of TCP's calls that only answer, or take few steps

`header`, `want`, `wrap`, `release`, `held`, `held_refused` and `refused`
answer in one step; `Tcp.idle_wake` takes at most `idleWakeBound` steps,
and `deferred` at most `deferredBound`; for any state. -/

open Aeneas Aeneas.Std Result Counted fictionet_layer_tcp

set_option autoImplicit false

namespace StackWork.Tcp

variable {M Bf Rn Rw Ow : Type}

/-- `header` answers `Later` in one step. -/
theorem tcp_header_work (mem : memory.Memory M Bf Rn Rw Ow) (self : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow) (request : fictionet_core.layer.NoUnit) :
    Bounded (fictionet_layer_tcp.Counted.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.header mem self request) answerBound :=
  (fictionet_layer_tcp.Counted.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.header.bounded mem self request).mono (by unfold answerBound; bound_le)

/-- `want` answers in one step. -/
theorem tcp_want_work (mem : memory.Memory M Bf Rn Rw Ow) (self : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow) (now : Std.U64) (request : fictionet_core.layer.NoUnit) :
    Bounded (fictionet_layer_tcp.Counted.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.want mem self now request) answerBound :=
  (fictionet_layer_tcp.Counted.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.want.bounded mem self now request).mono (by unfold answerBound; bound_le)

/-- `wrap` answers in one step. -/
theorem tcp_wrap_work (mem : memory.Memory M Bf Rn Rw Ow) (self : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow) (now : Std.U64) (request : fictionet_core.layer.NoUnit) (out : Slice Std.U8) :
    Bounded (fictionet_layer_tcp.Counted.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.wrap mem self now request out) answerBound :=
  (fictionet_layer_tcp.Counted.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.wrap.bounded mem self now request out).mono (by unfold answerBound; bound_le)

/-- `release` answers in one step. -/
theorem tcp_release_work (mem : memory.Memory M Bf Rn Rw Ow) (self : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow) (now : Std.U64) (refused : Option Unit) :
    Bounded (fictionet_layer_tcp.Counted.Tcp.Insts.Fictionet_coreLayerHoldsTuple.release mem self now refused) answerBound :=
  (fictionet_layer_tcp.Counted.Tcp.Insts.Fictionet_coreLayerHoldsTuple.release.bounded mem self now refused).mono (by unfold answerBound; bound_le)

/-- `held` answers in one step. -/
theorem tcp_held_work (mem : memory.Memory M Bf Rn Rw Ow) (self : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow) :
    Bounded (fictionet_layer_tcp.Counted.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32LeadingSendRefusalTuple.held mem self) answerBound :=
  (fictionet_layer_tcp.Counted.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32LeadingSendRefusalTuple.held.bounded mem self).mono (by unfold answerBound; bound_le)

/-- `held_refused` answers in one step. -/
theorem tcp_held_refused_work (mem : memory.Memory M Bf Rn Rw Ow) (self : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow) (why : fictionet_interface_streams.tcp.TcpError) :
    Bounded (fictionet_layer_tcp.Counted.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32LeadingSendRefusalTuple.held_refused mem self why) answerBound :=
  (fictionet_layer_tcp.Counted.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32LeadingSendRefusalTuple.held_refused.bounded mem self why).mono (by unfold answerBound; bound_le)

/-- `refused` answers in one step. -/
theorem tcp_refused_work (mem : memory.Memory M Bf Rn Rw Ow) (self : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow) (now : Std.U64) (why : fictionet_interface_streams.tcp.TcpError) :
    Bounded (fictionet_layer_tcp.Counted.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32LeadingSendRefusalTuple.refused mem self now why) answerBound :=
  (fictionet_layer_tcp.Counted.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32LeadingSendRefusalTuple.refused.bounded mem self now why).mono (by unfold answerBound; bound_le)

/-- `deferred` steps the clock and marks what was chosen deferred, or takes an owed reset from the ring. -/
theorem tcp_deferred_work (mem : memory.Memory M Bf Rn Rw Ow) (self : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow) {O : Nat}
    (places : ∀ owed back, mem.coreconvertAsMutSelf_OwedSliceOwedInst.as_mut self.owed = ok (owed, back) → owed.length ≤ O)
    (now : Std.U64) :
    Bounded (fictionet_layer_tcp.Counted.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.deferred mem self now) (deferredBound O) :=
  fictionet_layer_tcp.Counted.Tcp.deferred.work mem self places now

/-- `Tcp.idle_wake` reads the count, and each of the `n` rows at most once. -/
theorem tcp_idle_wake_work (mem : memory.Memory M Bf Rn Rw Ow) (self : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow) {n : Usize}
    (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count self.rows = ok n) :
    Bounded (fictionet_layer_tcp.Counted.Tcp.idle_wake mem self) (idleWakeBound n.val) := by
  have walk := fictionet_layer_tcp.Counted.Tcp.idle_wake_loop_rounds_le mem self.rows n
  unfold fictionet_layer_tcp.Counted.Tcp.idle_wake idleWakeBound
  bound_done

end StackWork.Tcp
