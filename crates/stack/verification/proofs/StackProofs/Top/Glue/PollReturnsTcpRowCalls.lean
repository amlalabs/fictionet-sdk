import StackProofs.Top.Glue.PollReturnsTcpHost
import StackProofs.Top.Glue.PollTcpHostIgnoresMtu
import StackProofs.Top.Glue.PollPublicTcpLifecycleStreamRows
import TcpLayer.Top.Calls.PlaceCloses

/-! # CLOSE and ABORT of a row by its place return

The socket table names a row by its place alone. TCP answers such a call on every reached host
(`TcpTop.close_at_returns`, `TcpTop.abort_at_returns`), and the table is live after it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {m : PublicModel p} {one : p.TcpTable}

theorem TcpTableLive.close_at (live : TcpTableLive p m one) (at_ : Usize) :
    ∃ answer next, stream.Tcp.close_at p.tcp.fictionet_layer_tcpmemoryMemoryInst one.host one.now at_ = ok (answer, next) ∧
      TcpTableLive p m { one with host := next } := by
  obtain ⟨_, _, rel⟩ := id live
  obtain ⟨_, _, ran⟩ := TcpTop.close_at_returns rel one.now at_
  obtain ⟨answer, next, ran⟩ := returns_at_own_mtu (tcp_close_at_ignores_mtu one.now at_) ⟨_, ran⟩
  exact ⟨answer, next, ran, live.ran (opens := fun _ => True) (.of_close_at p.storage.tcpLayer.rows ran)⟩

theorem TcpTableLive.abort_at (live : TcpTableLive p m one) (at_ : Usize) :
    ∃ answer next, stream.Tcp.abort_at p.tcp.fictionet_layer_tcpmemoryMemoryInst one.host one.now at_ = ok (answer, next) ∧
      TcpTableLive p m { one with host := next } := by
  obtain ⟨_, _, rel⟩ := id live
  obtain ⟨_, _, ran⟩ := TcpTop.abort_at_returns rel one.now at_
  obtain ⟨answer, next, ran⟩ := returns_at_own_mtu (tcp_abort_at_ignores_mtu one.now at_) ⟨_, ran⟩
  exact ⟨answer, next, ran, live.ran (opens := fun _ => True) (.of_abort_at p.storage.tcpLayer.rows ran)⟩

end StackGlue.Poll
