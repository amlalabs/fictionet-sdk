import StackProofs.Top.Glue.PollNetTraceReached
import StackWork.Tcp.Answers
import TcpLayer.Top.Calls.IdleWake

/-! # The work of `Tcp::idle_wake` in every state a program can reach

A new net is in a reached state, and every public call leaves one (`run_step`), whatever memory its sockets have
and however many rows a call added. There the table has a count `n`, and the walk is within `idleWakeBound n`. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace StackWork.Tcp

theorem tcp_idle_wake_work_reached {p : StackGlue.Poll.PublicProfile} {state : p.State} {m : StackGlue.Poll.PublicModel p}
    (reached : StackGlue.Poll.PublicReached p state m) :
    ∃ n, p.tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count
        state.sockets.tcp.host.rows = ok n ∧
      Bounded (fictionet_layer_tcp.Counted.Tcp.idle_wake p.tcp.fictionet_layer_tcpmemoryMemoryInst state.sockets.tcp.host)
        (idleWakeBound n.val) := by
  obtain ⟨_, n, _, counted, _⟩ := TcpTop.idleWake reached.tcp.1
  exact ⟨n, counted, tcp_idle_wake_work _ _ counted⟩

end StackWork.Tcp
