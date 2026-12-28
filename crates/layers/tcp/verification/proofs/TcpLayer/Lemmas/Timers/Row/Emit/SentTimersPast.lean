import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Facts.SentCursorTimeout
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.PersistDue
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.SentEmpty

/-! # The timers of a row that sent run out after the send

A send keeps the retransmission timer or starts it again from its own clock, and keeps the closing timer. A row that
probes a closed window after a send sent no sequence space (`EmptySent`), and its persist timer goes on, starts, or
waits for the probe after the one that went. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerTopTimersBurstHost (PreparedRowReady)
open TcpLayerTopTimersBurstSent (sent_retransmit_timer sentProbeMs_pos)
open TcpLayerTopTimersWaits (EmptySent sent_empty)

set_option autoImplicit false

namespace TcpLayerTopTimersRowEmit

/-- The persist timer of a row that sent no sequence space and probes. -/
private theorem probePast_of_empty {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {at_ now : U64}
    (sent : EmptySent row row' at_ now) (send : row'.send = row.send) (buffer : row'.send_buffer = row.send_buffer)
    (rtt : row'.rtt = row.rtt) (live : HasFourTuple row.state) (open_ : row'.state ≠ .TimeWait → row.state ≠ .TimeWait)
    (rto : 1000 ≤ row.rtt.rto.val)
    (cap : ∀ cap, (RttProofs.config row.rtt_config).maximum = some cap → row.rtt.rto.val ≤ cap)
    (before : now.val < seq.FAR.val) (past : ProbePast now row) : ProbePast now row' := by
  cases sent with
  | probe _ _ _ persist =>
    have wait := sentProbeMs_pos rto cap
    refine .of_later ?_
    rw [show row'.timers.persist = _ from persist, Library.u64_saturating_add_val, ← seq.FAR_val_max]
    omega
  | kept _ _ retrans persist =>
    rcases persist with same | ⟨-, starts⟩
    · intro _ closing on
      have ms : row'.retrans.probe_ms = row.retrans.probe_ms := congrArg (·.probe_ms) retrans
      rw [show row'.timers.persist = row.timers.persist from same, TcpEffect.probeAt_congr
        ms (congrArg (·.una_since) retrans) (TcpEffect.rtoMs_congr rtt) same, ms]
      exact past live (open_ closing) ((TcpEffect.probing_frame send (congrArg (·.len) buffer)).symm.trans on)
    · refine .of_later ?_
      have wait : 0 < (TcpEffect.persistMsOf row (TcpEffect.rtoMs row)).val := by
        unfold TcpEffect.persistMsOf
        split
        · rw [output.SWS_OVERRIDE_MS_val]; decide
        · rw [TcpEffect.rtoMs_val, seq.FAR_val]; exact Nat.lt_min.mpr ⟨Nat.zero_lt_of_lt rto, by decide⟩
      rw [show row'.timers.persist = _ from starts, Library.u64_saturating_add_val, ← seq.FAR_val_max]
      omega
  | over _ persist _ => exact .of_far persist

theorem SentCorePreserved.timersPast {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {row row' : conn.Conn Bf Rn} {built : output.Built} {len : Usize} {now : U64} (core : SentCorePreserved row row')
    (run : output.Conn.sent bR bM eR eM row built now = ok row') (ready : PreparedRowReady bR bM eR eM row built len)
    (starts : 0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8 →
      row.send.una.val ≤ built.plan.seq.val)
    (cap : ∀ cap, (RttProofs.config row.rtt_config).maximum = some cap → row.rtt.rto.val ≤ cap)
    (before : now.val < seq.FAR.val) (past : TimersPast now row) : TimersPast now row' := by
  obtain ⟨_, cursor, timer, _, _, _, again⟩ := sent_retransmit_timer bR bM eR eM now row row' built ready.rto_ge run
  have rto : 1000 ≤ row.incarnation.rtt.rto.val := ready.rto_ge
  have far := seq.FAR_val
  have room := U64.max_eq
  have most : built.plan.seq.val ≤ row.incarnation.send.max.val := ready.plan_facts.seq_le_max
  have least : row.incarnation.send.una.val ≤ row.incarnation.send.max.val := ready.una_max
  have empty (none_ : ¬ (0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8)) :=
    sent_empty run (UScalar.eq_of_val_eq (Nat.eq_zero_of_not_pos (none_ ∘ .inl))) (not_not.mp (none_ ∘ .inr)) most
  refine ⟨fun runs => ?_, fun waiting =>
    past.closing.frame ((core.closing_state.2.mp waiting) ▸ waiting) core.time_wait_eq core.tw_at_far_eq waiting, ?_⟩
  · change now.val < row'.incarnation.timers.retransmit.val
    by_cases stopped : row'.incarnation.timers.retransmit = seq.FAR
    · rwa [stopped]
    by_cases ran : row.send.una.val < row.send.max.val ∨ row.retrans.first_handoff = .Deferred
    · have old : now.val < row.incarnation.timers.retransmit.val := past.retransmit ran
      rcases timer with same | again | stops
      · rwa [same]
      · omega
      · exact absurd stops.stopped stopped
    by_cases takes : 0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8
    · have first : row.incarnation.send.una.val ≤ built.plan.seq.val := starts takes
      have idle : row.incarnation.send.max.val ≤ row.incarnation.send.una.val := Nat.not_lt.mp (ran ∘ .inl)
      have := again (cursor.end_ne.mpr takes) (UScalar.eq_of_val_eq (by omega)) least
        (fun _ put => absurd (.inr put) ran) stopped
      omega
    · obtain ⟨sent, send, -⟩ := empty takes
      exact absurd (runs.imp (fun flight => (congrArg (fun vars => vars.una.val < vars.max.val) send).mp flight)
        sent.origins.2.2) ran
  · by_cases takes : 0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8
    · intro _ _ on
      have first : row.incarnation.send.una.val ≤ built.plan.seq.val := starts takes
      have flat := congrArg UScalar.val (TcpEffect.probing_iff.mp on).2.1
      have := congrArg UScalar.val cursor.una
      have := cursor.max_val
      have := cursor.end_val
      exact absurd (UScalar.eq_of_val_eq (by omega)) (cursor.end_ne.mpr takes)
    · obtain ⟨sent, send, buffer, -⟩ := empty takes
      exact probePast_of_empty sent send buffer core.rtt_eq ready.live
        (fun open_ is => open_ (core.closing_state.2.mpr is)) rto cap before past.probe

end TcpLayerTopTimersRowEmit
