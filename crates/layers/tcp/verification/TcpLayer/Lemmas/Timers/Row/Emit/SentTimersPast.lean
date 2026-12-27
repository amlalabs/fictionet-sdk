import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Lemmas.Emit.Sent.Handoff
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Facts.SentCursorTimeout
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections

/-! # The timers of a row that sent run out after the send

A send keeps the retransmission timer or starts it again from its own clock, and keeps the closing timer. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerTopTimersBurstHost (PreparedRowReady)
open TcpLayerTopTimersBurstSent (sent_retransmit_timer)

set_option autoImplicit false

namespace TcpLayerTopTimersRowEmit

theorem SentCorePreserved.timersPast {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {row row' : conn.Conn Bf Rn} {built : output.Built} {len : Usize} {now : U64} (core : SentCorePreserved row row')
    (run : output.Conn.sent bR bM eR eM row built now = ok row') (ready : PreparedRowReady bR bM eR eM row built len)
    (starts : 0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8 →
      row.send.una.val ≤ built.plan.seq.val)
    (before : now.val < seq.FAR.val) (past : TimersPast now row) : TimersPast now row' := by
  obtain ⟨_, cursor, timer, _, _, _, again⟩ := sent_retransmit_timer bR bM eR eM now row row' built ready.rto_ge run
  refine ⟨fun runs => ?_, fun waiting =>
    past.closing.frame ((core.closing_state.2.mp waiting) ▸ waiting) core.time_wait_eq core.tw_at_far_eq waiting⟩
  have rto : 1000 ≤ row.incarnation.rtt.rto.val := ready.rto_ge
  have far := seq.FAR_val
  have room := U64.max_eq
  change now.val < row'.incarnation.timers.retransmit.val
  by_cases ran : row.send.una.val < row.send.max.val ∨ row.retrans.first_handoff = .Deferred
  · have old : now.val < row.incarnation.timers.retransmit.val := past.retransmit ran
    rcases timer with same | again
    · rwa [same]
    · omega
  have idle : row.incarnation.send.max.val ≤ row.incarnation.send.una.val := Nat.not_lt.mp (ran ∘ .inl)
  have most : built.plan.seq.val ≤ row.incarnation.send.max.val := ready.plan_facts.seq_le_max
  have least : row.incarnation.send.una.val ≤ row.incarnation.send.max.val := ready.una_max
  by_cases takes : 0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8
  · have first : row.incarnation.send.una.val ≤ built.plan.seq.val := starts takes
    by_cases stopped : row'.incarnation.timers.retransmit = seq.FAR
    · rwa [stopped]
    have := again (cursor.end_ne.mpr takes) (UScalar.eq_of_val_eq (by omega)) least
      (fun _ put => absurd (.inr put) ran) stopped
    omega
  · have text : built.plan.text = 0#u64 := UScalar.eq_of_val_eq (Nat.eq_zero_of_not_pos (takes ∘ .inl))
    have kept := TcpLayerTopRowEmitRecords.sent_quiet_retrans bR bM eR eM now row row' built run text
      (not_not.mp (takes ∘ .inr))
    have same := cursor.max_val
    rw [not_not.mp (mt cursor.end_ne.mp takes)] at same
    refine absurd (runs.imp (fun flight => ?_) fun put => ?_) ran
    · change row'.incarnation.send.una.val < row'.incarnation.send.max.val at flight
      change row.incarnation.send.una.val < row.incarnation.send.max.val
      rw [cursor.una] at flight
      omega
    · exact (congrArg conn.RetransLimits.first_handoff kept).symm.trans put

end TcpLayerTopTimersRowEmit
