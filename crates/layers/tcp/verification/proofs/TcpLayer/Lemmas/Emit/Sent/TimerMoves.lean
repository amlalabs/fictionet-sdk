import TcpLayer.Lemmas.Emit.Sent.SentClocks
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Walk.Cursor

/-! # What a send does to the retransmission timer

`Conn::sent` moves the timer only for a segment that takes sequence space, and only when the timer
was stopped, when nothing was outstanding before, or when the segment is the first one again. The first
probe of a closed window stops it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopEmitSentClocks
open TcpLayerTopTimersBurstSent (SentStopsTimer)

set_option autoImplicit false

namespace TcpLayerTopRowEmitRecords

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- **`Conn::sent` on the retransmission timer.** It keeps the timer; or the segment takes sequence
space and the timer was stopped, nothing was outstanding, or the segment is the first one; or the
segment is the first probe of a closed window and the timer stops. -/
theorem sent_timer_cases (now : U64) (old sent : conn.Conn B E) (built : output.Built)
    (run : output.Conn.sent iR iM eR eM old built now = ok sent) :
    sent.incarnation.timers.retransmit = old.incarnation.timers.retransmit ∨
      ((0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) ∧
        (old.incarnation.timers.retransmit = seq.FAR ∨
          old.incarnation.send.max = old.incarnation.send.una ∨
          built.plan.seq = old.incarnation.send.una)) ∨
      SentStopsTimer old built.plan sent := by
  obtain ⟨end1, mid, clocks⟩ := sent_clocks run
  rcases clocks.timer with kept | ⟨atUna, window, below, first, unheld, stopped⟩
  · rw [kept]
    refine clocks.deadline.imp_right fun moves => .inl ?_
    rcases moves with ⟨takes, off | idle⟩ | ⟨takes, atHead, _⟩
    · exact ⟨clocks.end_ne.mp takes, .inl off⟩
    · exact ⟨clocks.end_ne.mp takes, .inr (.inl idle)⟩
    · exact ⟨clocks.end_ne.mp takes, .inr (.inr atHead)⟩
  · refine .inr (.inr ⟨?_, clocks.window.symm.trans window, clocks.una ▸ below, clocks.probe_ms.symm.trans first,
      clocks.hold.symm.trans unheld, stopped⟩)
    rw [clocks.send, atUna, clocks.una]

end TcpLayerTopRowEmitRecords
