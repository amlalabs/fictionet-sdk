import FictionetLayerTcpCounted.Tcp_Insts_Fictionet_coreLayerHoldsTuple_release
import FictionetLayerTcpCounted.Tcp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal_deferred
import FictionetLayerTcpCounted.Tcp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal_header
import FictionetLayerTcpCounted.Tcp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal_want
import FictionetLayerTcpCounted.Tcp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal_wrap
import FictionetLayerTcpCounted.Tcp_Insts_Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASlic_0a5c66b231e1e6e8
import FictionetLayerTcpCounted.Tcp_Insts_Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASlic_d96a66bc64f86d93
import FictionetLayerTcpCounted.Tcp_Insts_Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASlic_fc8f0cf608e4307d
import FictionetLayerTcpCounted.Tcp_single_row_idle_wake
import StackWork.Tcp.Bounds

/-! # The work of TCP's calls that only answer, or take a fixed number of steps

`header`, `want`, `wrap`, `release`, `held`, `held_refused` and `refused`
answer in one step; `deferred` and `Tcp.single_row_idle_wake` take a fixed
number of steps; for any state. -/

open Aeneas Aeneas.Std Result Counted fictionet_layer_tcp

set_option autoImplicit false

namespace StackWork.Tcp

variable {M Bf Rn Rw Ow : Type}

/-- `header` answers `Later` in one step. -/
theorem tcp_header_work (mem : memory.Memory M Bf Rn Rw Ow) (self : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow) (request : fictionet_core.layer.NoUnit) :
    Bounded (fictionet_layer_tcp.Counted.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.header mem self request) answerBound :=
  (fictionet_layer_tcp.Counted.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.header.bounded mem self request).mono (by unfold answerBound; bound_le)

/-- `want` answers in one step. -/
theorem tcp_want_work (mem : memory.Memory M Bf Rn Rw Ow) (self : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow) (now : Std.U64) (request : fictionet_core.layer.NoUnit) :
    Bounded (fictionet_layer_tcp.Counted.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.want mem self now request) answerBound :=
  (fictionet_layer_tcp.Counted.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.want.bounded mem self now request).mono (by unfold answerBound; bound_le)

/-- `wrap` answers in one step. -/
theorem tcp_wrap_work (mem : memory.Memory M Bf Rn Rw Ow) (self : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow) (now : Std.U64) (request : fictionet_core.layer.NoUnit) (out : Slice Std.U8) :
    Bounded (fictionet_layer_tcp.Counted.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wrap mem self now request out) answerBound :=
  (fictionet_layer_tcp.Counted.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wrap.bounded mem self now request out).mono (by unfold answerBound; bound_le)

/-- `release` answers in one step. -/
theorem tcp_release_work (mem : memory.Memory M Bf Rn Rw Ow) (self : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow) (now : Std.U64) (refused : Option Unit) :
    Bounded (fictionet_layer_tcp.Counted.Tcp.Insts.Fictionet_coreLayerHoldsTuple.release mem self now refused) answerBound :=
  (fictionet_layer_tcp.Counted.Tcp.Insts.Fictionet_coreLayerHoldsTuple.release.bounded mem self now refused).mono (by unfold answerBound; bound_le)

/-- `held` answers in one step. -/
theorem tcp_held_work (mem : memory.Memory M Bf Rn Rw Ow) (self : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow) :
    Bounded (fictionet_layer_tcp.Counted.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.held mem self) answerBound :=
  (fictionet_layer_tcp.Counted.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.held.bounded mem self).mono (by unfold answerBound; bound_le)

/-- `held_refused` answers in one step. -/
theorem tcp_held_refused_work (mem : memory.Memory M Bf Rn Rw Ow) (self : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow) (why : fictionet_interface_streams.tcp.TcpError) :
    Bounded (fictionet_layer_tcp.Counted.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.held_refused mem self why) answerBound :=
  (fictionet_layer_tcp.Counted.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.held_refused.bounded mem self why).mono (by unfold answerBound; bound_le)

/-- `refused` answers in one step. -/
theorem tcp_refused_work (mem : memory.Memory M Bf Rn Rw Ow) (self : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow) (now : Std.U64) (why : fictionet_interface_streams.tcp.TcpError) :
    Bounded (fictionet_layer_tcp.Counted.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.refused mem self now why) answerBound :=
  (fictionet_layer_tcp.Counted.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.refused.bounded mem self now why).mono (by unfold answerBound; bound_le)

/-- `deferred` steps the clock and marks the chosen row deferred, in a fixed number of steps. -/
theorem tcp_deferred_work (mem : memory.Memory M Bf Rn Rw Ow) (self : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow) (now : Std.U64) :
    Bounded (fictionet_layer_tcp.Counted.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred mem self now) deferredBound :=
  (fictionet_layer_tcp.Counted.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred.bounded mem self now).mono (by unfold deferredBound; bound_le)

/-- `Tcp.single_row_idle_wake` reads the count and the one row. -/
theorem tcp_single_row_idle_wake_work (mem : memory.Memory M Bf Rn Rw Ow) (self : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow) :
    Bounded (fictionet_layer_tcp.Counted.Tcp.single_row_idle_wake mem self) singleRowIdleWakeBound :=
  (fictionet_layer_tcp.Counted.Tcp.single_row_idle_wake.bounded mem self).mono (by unfold singleRowIdleWakeBound; bound_le)

end StackWork.Tcp
