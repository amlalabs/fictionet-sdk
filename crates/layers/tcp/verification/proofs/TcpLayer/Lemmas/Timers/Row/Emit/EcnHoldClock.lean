import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Facts.SentCursorTimeout
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections

/-! # The clock of an ECN-Echo's hold across a send -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerTopTimersBurstSent (sent_retransmit_timer)

set_option autoImplicit false

namespace TcpLayerTopTimersRowEmit

/-- A send keeps the hold and its end, and keeps the timer or sets it from the clock of the
send. -/
theorem SentCorePreserved.ecnHoldClock {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {row row' : conn.Conn Bf Rn} {b : output.Built} {beforeClock now afterClock : U64}
    (core : SentCorePreserved row row')
    (run : output.Conn.sent bR bM eR eM row b now = ok row')
    (rtoLower : 1000 ≤ row.rtt.rto.val) (rtoUpper : row.rtt.rto.val ≤ 60000)
    (prior : EcnHoldClock row beforeClock) (clockMono : beforeClock.val ≤ afterClock.val)
    (sendClock : now.val ≤ afterClock.val) :
    EcnHoldClock row' afterClock := by
  obtain ⟨_, _, timer, _, _⟩ := sent_retransmit_timer bR bM eR eM now row row' b rtoLower run
  intro four live held
  have beforeFour := core.hasFourTuple_iff.mp four
  have beforeLive : row.state ≠ .TimeWait := by
    intro waiting
    change row.incarnation.state = .TimeWait at waiting
    rcases core.state_step with same | ⟨transition, _⟩ | ⟨transition, _⟩ | ⟨transition, _⟩
    · exact live (same.trans waiting)
    · rw [waiting] at transition; cases transition
    · rw [waiting] at transition; cases transition
    · rw [waiting] at transition; cases transition
  obtain ⟨saturated, span, opened⟩ := prior beforeFour beforeLive (core.ecn_hold_eq.symm.trans held)
  refine ⟨fun far => ?_, ?_, fun syn => ?_⟩
  · rcases timer with retained | allocated | stops
    · exact (saturated (retained.symm.trans far)).trans clockMono
    · change row'.timers.retransmit.val =
        min (now.val + min row.rtt.rto.val seq.FAR.val) U64.max at allocated
      rw [far] at allocated
      refine (rto_clock_near_max (clock := now.val) rtoUpper ?_).trans sendClock
      omega
    · cases stops.unheld.symm.trans (core.ecn_hold_eq.symm.trans held)
  · rw [show row'.ecn.hold_end = row.ecn.hold_end from core.ecn_hold_end_eq]
    exact span.clock_mono (Nat.le_of_eq (congrArg UScalar.val core.now_eq.symm))
  · rcases core.state_step with same | ⟨-, went⟩ | ⟨-, went⟩ | ⟨-, went⟩
    · exact opened (same.symm.trans syn)
    all_goals exact absurd (went.symm.trans syn) (by nofun)

end TcpLayerTopTimersRowEmit
