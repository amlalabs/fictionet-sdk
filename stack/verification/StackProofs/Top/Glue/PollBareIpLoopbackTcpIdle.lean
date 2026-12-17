import StackProofs.Top.Glue.PollStandardOwnedSocketConstructor
import TcpLayer.Effect.Tcp.Earliest
import TcpLayer.Effect.Tcp.LayerWake
import TcpLayer.Top.CallForm.OwedEncodes

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev rowsOf := vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

private theorem idle_closed_rows {tcp : AppVecTcpHost} (idle : OwnedTcpIdle tcp) :
    TcpLayerTop.ClosedRows rowsOf 1#usize tcp.rows := by
  obtain ⟨row, _, closed, noOwed, far, first⟩ := idle.row
  refine ⟨idle.count, ?_⟩
  intro index actual bound read
  have zero : index = 0#usize := by
    apply UScalar.eq_of_val_eq
    scalar_tac
  rw [zero, first] at read
  obtain rfl := Option.some.inj (Result.ok_injective read.symm)
  exact ⟨closed, noOwed, far⟩

/-- A closed owned TCP row with no queued work has the native distant wake time. -/
theorem OwnedTcpIdle.wake {tcp : AppVecTcpHost} (idle : OwnedTcpIdle tcp) :
    Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake vecTcpMemory tcp =
      ok seq.FAR := by
  have closed := idle_closed_rows idle
  simp only [TcpEffect.Tcp.layer_wake_eq, TcpEffect.Tcp.earliest_eq, idle.owed, idle.deferred,
    lift, Std.bind_ok, lt_irrefl, decide_false, Bool.false_and, bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte, closed.1]
  simpa only [TcpLayerHostWalks.walk, idle.owed, idle.deferred] using
    TcpLayerTop.earliest_loop_closed vecTcpStorageLaws.rows tcp 1#usize closed 1 0#usize (by decide)

/-- After processing pending input, an idle TCP turn installs the native wake
time on the owned socket facade. -/
theorem OwnedTcpIdle.egress_done {ss : AppVecSockets} (idle : OwnedTcpIdle ss.tcp.host)
    (input : ss.tcp.input = false) :
    sockets.tcp.TcpSockets.egress_done vecTcpSocketsMemory ss.tcp false =
      ok { ss.tcp with due_at := seq.FAR, input := false, touched := true } := by
  have count := (idle_closed_rows idle).1
  have rows : sockets.tcp.TcpSockets.rows vecTcpSocketsMemory ss.tcp = ok 1#usize := by
    exact owned_tcp_rows ss.tcp count
  simp only [sockets.tcp.TcpSockets.egress_done, input, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    sockets.tcp.TcpSockets.quiet_wake, rows, Std.bind_ok, le_refl]
  have wake : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
      vecTcpSocketsMemory.fictionet_layer_tcpmemoryMemoryInst ss.tcp.host = ok seq.FAR := idle.wake
  rw [wake, Std.bind_ok]

end StackGlue.Poll
