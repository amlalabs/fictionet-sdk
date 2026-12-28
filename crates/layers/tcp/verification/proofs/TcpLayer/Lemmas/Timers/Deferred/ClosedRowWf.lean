import TcpLayer.Effect.Conn.TimersNone
import TcpLayer.Lemmas.Timers.Deferred.UnblockedStep

/-! # A row that closes stays well-formed for the burst measure -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersBurstRows

set_option autoImplicit false

namespace TcpLayerTopTimersBurstHost

/-- The closed row keeps its settings and its clock, and has no timer. -/
theorem BurstRowWf.of_closed {Bf Rn : Type} {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)} {lwE : PoolProofs.Lawful eR eM} {clk : U64}
    {row left : conn.Conn Bf Rn} (wf : BurstRowWf lwE clk row) (state : left.incarnation.state = .Closed)
    (settings : left.settings = row.settings) (idle : left.incarnation.idle = row.incarnation.idle)
    (keepAlive : left.incarnation.keep_alive_at = seq.FAR) (userTimeout : left.incarnation.user_timeout_at = seq.FAR)
    (timers : left.incarnation.timers = conn.Timers.NONE) (now : left.now = row.now) : BurstRowWf lwE clk left := by
  have untupled : ¬ HasFourTuple left.incarnation.state := by rw [state]; exact id
  refine ⟨fun tuple _ => absurd tuple untupled, fun tuple _ => absurd tuple untupled, ?_, fun _ => keepAlive,
    fun _ => ?_, fun listens => (nomatch state.symm.trans listens),
    ⟨?_, fun _ => ⟨keepAlive, userTimeout⟩, fun _ => ⟨?_, ?_⟩⟩, fun tuple => absurd tuple untupled, now ▸ wf.now_le,
    fun tuple => absurd tuple untupled, fun syn => (nomatch state.symm.trans syn), fun syn => (nomatch state.symm.trans syn)⟩
  · change left.incarnation.idle = .Off ↔ left.settings.keep_alive_ms = seq.FAR ∧ left.settings.user_timeout_ms = seq.FAR
    rw [idle, settings]
    exact wf.idle_off_iff
  · change left.incarnation.timers.wake = seq.FAR
    rw [timers, conn.Timers.NONE_eq]
  · change left.incarnation.timers.idle.val =
      min left.incarnation.keep_alive_at.val left.incarnation.user_timeout_at.val
    rw [timers, keepAlive, userTimeout, conn.Timers.NONE_eq, min_self]
  · change left.incarnation.keep_alive_at.val = _
    rw [keepAlive]; unfold keepAliveDeadline; simp [state]
  · change left.incarnation.user_timeout_at.val = _
    rw [userTimeout]; unfold userTimeoutDeadline; simp [state]

end TcpLayerTopTimersBurstHost
