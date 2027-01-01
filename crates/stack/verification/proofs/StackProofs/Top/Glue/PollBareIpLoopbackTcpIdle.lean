import TcpLayer.Top.Calls.IdleWake
import TcpLayer.Top.CallForm.PrepareClosed
import FictionetStack.Groups.sockets_tcp_TcpSockets_egress_done
import StackProofs.Top.Glue.PollStandardOwnedSocketConstructor

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev rowsOf := vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

private theorem idle_closed_rows {tcp : AppVecTcpHost} (idle : OwnedTcpIdle tcp) :
    TcpLayerTop.ClosedRows rowsOf 1#usize tcp.rows := by
  obtain ⟨row, _, closed, noOwed, far, noReset, first⟩ := idle.row
  refine ⟨idle.count, ?_⟩
  intro index actual bound read
  have zero : index = 0#usize := by
    apply UScalar.eq_of_val_eq
    scalar_tac
  rw [zero, first] at read
  obtain rfl := Option.some.inj (Result.ok_injective read.symm)
  exact ⟨closed, noOwed, far, noReset⟩

/-- A closed owned TCP row with no queued work has the native distant wake time. -/
theorem OwnedTcpIdle.wake {tcp : AppVecTcpHost} (idle : OwnedTcpIdle tcp) :
    Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.wake vecTcpMemory tcp =
      ok seq.FAR :=
  TcpLayerTop.wake_closed_idle vecTcpStorageLaws.rows tcp 1#usize (idle_closed_rows idle) idle.owed idle.deferred

/-- An idle TCP turn without input changes the deadline and the marks alone. -/
theorem OwnedTcpIdle.egress_done {ss : AppVecSockets} (idle : OwnedTcpIdle ss.tcp.host)
    (input : ss.tcp.input = false) :
    ∃ due, sockets.tcp.TcpSockets.egress_done vecTcpSocketsMemory ss.tcp false =
      ok { ss.tcp with due_at := due, input := false, touched := true } := by
  obtain ⟨due, run, -⟩ := TcpTop.idle_wake_eq_wake (mem := vecTcpSocketsMemory.fictionet_layer_tcpmemoryMemoryInst)
    vecTcpStorageLaws.rows idle.count
  exact ⟨due, by simp only [sockets.tcp.TcpSockets.egress_done, input, Bool.or_self, Bool.false_eq_true, ↓reduceIte, run,
    Std.bind_ok]⟩

end StackGlue.Poll
