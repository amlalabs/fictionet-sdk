import TcpLayer.Inv.TopInv.RowDefs.ProbePast
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle

/-! # The time of a probe over the first part of a tick

`idle_due` changes nothing that says when a probe goes. So a main step that otherwise keeps the row, and stops the
persist timer or leaves it, keeps `ProbePast`. -/

open Aeneas Aeneas.Std
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopInv

variable {Bf Rn : Type} {at_ now : U64} {row idle main : conn.Conn Bf Rn}

theorem ProbePast.idle_kept (past : ProbePast at_ row)
    (kept : TcpLayerTopTimersTickCalmIdle.IdleKept { row with now := now, owes := true } idle now)
    (persists : main.timers.persist = seq.FAR ∨ main.timers.persist = idle.timers.persist)
    (state : main.state = idle.state := by rfl) (send : main.send = idle.send := by rfl)
    (buffer : main.send_buffer = idle.send_buffer := by rfl) (retrans : main.retrans = idle.retrans := by rfl)
    (rtt : main.rtt = idle.rtt := by rfl) : ProbePast at_ main := by
  have same := TcpLayerTopTimersTickCalmIdle.idleKept_fields kept
  rcases persists with far | stays
  · exact .of_far far
  · exact past.frame (state.trans same.state)
      (TcpEffect.probing_frame (send.trans same.send) (congrArg (·.len) (buffer.trans same.send_buffer))).symm.trans
      (congrArg (·.probe_ms) (retrans.trans same.retrans)) (congrArg (·.una_since) (retrans.trans same.retrans))
      (TcpEffect.rtoMs_congr (rtt.trans same.rtt)) (.inl (stays.trans same.timers_persist))

end TcpLayerTopInv
