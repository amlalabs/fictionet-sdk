import RfcFormTcpHeldReadings
import FictionetLayerTcp
import RfcFormTcpReading
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Lemmas.Handshake.Conn.Specs.OpenPassiveSpec
import TcpLayer.Lemmas.Handshake.Conn.Specs.UserTimeoutDeadlineSpec
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Fin.PlanResendFinSpan
import TcpLayer.Lemmas.Timers.Burst.Host.PrepareRowPayloadBound
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.Facts
import TcpLayer.Lemmas.Timers.Emit.Row.HoldSpecWithTimestampWake
import TcpLayer.Lemmas.Timers.Emit.Sent.ResentSpec
import TcpLayer.Lemmas.Timers.Plan.SendablePickTotal
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.PairMemStateOfTcbsOfFourTuple
import TcpLayer.Lemmas.Timers.Row.Emit.SentColdCore
import TcpLayer.Effect.Alive.IdleOn
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Conn.TimersSettle
import TcpLayer.Effect.Conn.RtoMs

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersEmitRow (PreparedPlanRuns)
open TcpLayerTopFrame
open TcpLayerTopFrameHost TcpLayerTopFrameHostRows
open TcpLayerStepClock (stepped effNow step_clock_eq effNow_val stepped_clock)
open TcpLayerTopTimersBurst (rowAtClock_result_same write_chosen_row_spec)
open TcpLayerTopTimersBurstHost (PreparedRowReady build_header_and_len write_ok_of_built prepare_some_spec)
open TcpLayerTopTimersBurstSent (SentCursor sent_cursor sent_retransmit_timer sent_starts_wire_retry
  sent_keeps_armed_retry)
open TcpLayerTopTimersAuxRfc (TimerAuxEntry TimerAuxCond NotInRxOrLossReaction
  notInRxOrLossReaction_snoc_barrier endpointTraceUntimed_and_noPending_snoc_aux)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmit

section WriteSentEmitTotal

local macro "sent_core_rfl" : tactic =>
  `(tactic| refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, rfl, rfl, rfl, rfl,
     fun _ => rfl⟩)

private theorem sent_finish_after_cold {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c self6 : conn.Conn B E) (now : U64) (idle tc1 : Bool)
    (hp6 : SentCorePreserved c self6) :
    ∃ c1 : conn.Conn B E,
      (do
        let unsent ← conn.Conn.unsent bR bM eR eM self6
        let (i27, tc2) ←
          if (unsent = 0#u64) || (self6.incarnation.send.max != self6.incarnation.send.una) then
            if self6.incarnation.timers.persist != seq.FAR then ok (seq.FAR, true)
            else ok (self6.incarnation.timers.persist, tc1)
          else
            if self6.incarnation.timers.persist = seq.FAR then do
              let i28 ← output.Conn.persist_ms bR bM eR eM self6
              ok (core.num.U64.saturating_add now i28, true)
            else ok (self6.incarnation.timers.persist, tc1)
        let self7 ←
          if idle then
            alive.Conn.arm_idle bR bM eR eM
              { self6 with incarnation := { self6.incarnation with timers := { self6.incarnation.timers with persist := i27 } } }
          else
            ok { self6 with incarnation := { self6.incarnation with timers := { self6.incarnation.timers with persist := i27 } } }
        let self8 ←
          if tc2 then do
            let t1 ← conn.Timers.settle self7.incarnation.timers
            ok { self7 with incarnation := { self7.incarnation with timers := t1 } }
          else ok self7
        let (self9, more_text) ←
          if unsent > 0#u64 then do
            let (n, b8) ← match self8.settings.nagle with
              | conn.Nagle.On => ok (conn.Nagle.On, false)
              | conn.Nagle.Off => ok (conn.Nagle.Off, true)
            let b9 ← seq.reached self8.incarnation.timers.persist self8.now
            ok ({ self8 with settings := { self8.settings with nagle := n } },
              (((unsent >= self8.incarnation.agreed.send_mss) || b8) ||
                (self8.incarnation.send.next = self8.incarnation.send.una)) || b9)
          else ok (self8, false)
        let (f, b8) ← match self9.incarnation.send.fin with
          | conn.Fin.None => ok (conn.Fin.None, true)
          | conn.Fin.Queued => ok (conn.Fin.Queued, false)
          | conn.Fin.Sent _ => ok (self9.incarnation.send.fin, false)
        let (r9, b9) ← match self9.incarnation.resend with
          | conn.Resend.No => ok (conn.Resend.No, true)
          | conn.Resend.First => ok (conn.Resend.First, false)
          | conn.Resend.Lost => ok (conn.Resend.Lost, false)
        let (ka1, b10) ← match self9.incarnation.keep_alive_owed with
          | conn.KeepAlive.No => ok (conn.KeepAlive.No, false)
          | conn.KeepAlive.Owed => ok (conn.KeepAlive.Owed, true)
        let (r10, b11) ← match self9.reset with
          | conn.Reset.None => ok (conn.Reset.None, true)
          | conn.Reset.Owed _ _ _ _ _ _ _ => ok (self9.reset, false)
        if ((((((¬ self9.incarnation.ack_owed) && (¬ more_text)) && b8) && b9) && (¬ b10)) && b11) &&
            (self9.incarnation.send.next != self9.incarnation.send.iss) then
          ok { self9 with
            incarnation := { self9.incarnation with
              resend := r9,
              keep_alive_owed := ka1,
              send := { self9.incarnation.send with fin := f } },
            owes := false,
            reset := r10 }
        else
          ok { self9 with
            incarnation := { self9.incarnation with
              resend := r9,
              keep_alive_owed := ka1,
              send := { self9.incarnation.send with fin := f } },
            reset := r10 }) = ok c1 ∧
      SentCorePreserved c c1 := by
  obtain ⟨u, hu, _⟩ := TcpLayerTopTimersPlan.unsent_total bR bM eR eM self6
  rw [hu, bind_ok]
  have hpers : ∃ (pers1 : U64) (tc2 : Bool),
      (if (u = 0#u64) || (self6.incarnation.send.max != self6.incarnation.send.una) then
        if self6.incarnation.timers.persist != seq.FAR then ok (seq.FAR, true)
        else ok (self6.incarnation.timers.persist, tc1)
       else
        if self6.incarnation.timers.persist = seq.FAR then do
          let i28 ← output.Conn.persist_ms bR bM eR eM self6
          ok (core.num.U64.saturating_add now i28, true)
        else ok (self6.incarnation.timers.persist, tc1)) = ok (pers1, tc2) := by
    split
    · split <;> exact ⟨_, _, rfl⟩
    · split
      · obtain ⟨d, hd, _⟩ := TcpLayerTopTimersEmitRow.persist_ms_spec bR bM eR eM self6
        rw [hd, bind_ok]; exact ⟨_, _, rfl⟩
      · exact ⟨_, _, rfl⟩
  obtain ⟨pers1, tc2, hpers_eq⟩ := hpers
  rw [hpers_eq, bind_ok]; simp only [uncurry_apply_pair]
  let pre7 : conn.Conn B E :=
    { self6 with incarnation := { self6.incarnation with timers := { self6.incarnation.timers with persist := pers1 } } }
  have hp_pre7 : SentCorePreserved c pre7 := hp6.trans (by sent_core_rfl)
  have hs7_ex : ∃ self7 : conn.Conn B E,
      (if idle then alive.Conn.arm_idle bR bM eR eM pre7 else ok pre7) = ok self7 ∧
      SentCorePreserved c self7 := by
    cases idle with
    | false => exact ⟨pre7, rfl, hp_pre7⟩
    | true =>
      simp only [↓reduceIte]
      obtain ⟨_, _, _, _, harm, _⟩ := TcpLayerTopHandshakeConnSpecs.arm_idle_spec bR bM eR eM pre7
      exact ⟨_, harm, hp_pre7.trans (by sent_core_rfl)⟩
  obtain ⟨self7, hs7, hp7⟩ := hs7_ex
  apply exists_bind_step hs7 rfl
  have hs8_ex : ∃ self8 : conn.Conn B E,
      (if tc2 then do
          let t1 ← conn.Timers.settle self7.incarnation.timers
          ok { self7 with incarnation := { self7.incarnation with timers := t1 } }
        else ok self7) = ok self8 ∧
      SentCorePreserved c self8 := by
    cases tc2 with
    | false => exact ⟨self7, rfl, hp7⟩
    | true =>
      simp only [↓reduceIte]
      obtain ⟨_, hsettle, _⟩ := TcpEffect.settle_exists self7.incarnation.timers
      rw [hsettle, bind_ok]
      exact ⟨_, rfl, hp7.trans (by sent_core_rfl)⟩
  obtain ⟨self8, hs8, hp8⟩ := hs8_ex
  apply exists_bind_step hs8 rfl
  have hs9_ex : ∃ (self9 : conn.Conn B E) (more_text : Bool),
      (if u > 0#u64 then do
          let (n, b8) ← match self8.settings.nagle with
            | conn.Nagle.On => ok (conn.Nagle.On, false)
            | conn.Nagle.Off => ok (conn.Nagle.Off, true)
          let b9 ← seq.reached self8.incarnation.timers.persist self8.now
          ok ({ self8 with settings := { self8.settings with nagle := n } },
            (((u >= self8.incarnation.agreed.send_mss) || b8) ||
              (self8.incarnation.send.next = self8.incarnation.send.una)) || b9)
        else ok (self8, false)) = ok (self9, more_text) ∧
      SentCorePreserved c self9 := by
    split
    · obtain ⟨b9, hb9, _⟩ := TcpLayerTopTimersPlan.reached_exists self8.incarnation.timers.persist self8.now
      cases hnag : self8.settings.nagle
      · simp only [bind_ok, uncurry_apply_pair, hb9]
        rw [conn_nagle_id self8 .On hnag]; exact ⟨self8, _, rfl, hp8⟩
      · simp only [bind_ok, uncurry_apply_pair, hb9]
        rw [conn_nagle_id self8 .Off hnag]; exact ⟨self8, _, rfl, hp8⟩
    · exact ⟨self8, false, rfl, hp8⟩
  obtain ⟨self9, more_text, hs9, hp9⟩ := hs9_ex
  apply exists_bind_step hs9 rfl; simp only [uncurry_apply_pair]
  have htail_r (f : conn.Fin) (r9 : conn.Resend) (ka1 : conn.KeepAlive) (r10 : conn.Reset)
      (hr10 : r10 = self9.reset) (ow_new : Bool) :
      SentCorePreserved c
        { self9 with
          incarnation := { self9.incarnation with
            resend := r9,
            keep_alive_owed := ka1,
            send := { self9.incarnation.send with fin := f } },
          owes := ow_new,
          reset := r10 } :=
    hp9.trans { SentCorePreserved.refl self9 with reset_eq := hr10 }
  cases hf9 : self9.incarnation.send.fin <;>
    cases hr9 : self9.incarnation.resend <;>
    cases hka9 : self9.incarnation.keep_alive_owed <;>
    cases hrst9 : self9.reset <;>
    (simp only [bind_ok, uncurry_apply_pair]
     split
     · exact ⟨_, rfl, htail_r _ _ _ _ (by simp [hrst9]) false⟩
     · exact ⟨_, rfl, htail_r _ _ _ _ (by simp [hrst9]) self9.owes⟩)

private theorem sent_finish_syn_fin_cold {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c_tup : conn.Conn B E) (pl : output.Plan) (now : U64) (syn_fin : U8) (end1 : U64)
    (idle tc1 : Bool)
    (hp_tup : SentCorePreserved c c_tup)
    (hcms_tup : pl.text = 0#u64 → ColdMaskSound c_tup) :
    ∃ c1 : conn.Conn B E,
      (do
        let self6 ←
          if syn_fin != 0#u8 then
            if pl.text = 0#u64 then
              if (c_tup.incarnation.cold_mask &&& conn.COLD_TX) != 0#u8 then
                output.Conn.sent_cold bR bM eR eM c_tup pl c.incarnation.send.max end1 now
              else ok c_tup
            else ok c_tup
          else ok c_tup
        let unsent ← conn.Conn.unsent bR bM eR eM self6
        let (i27, tc2) ←
          if (unsent = 0#u64) || (self6.incarnation.send.max != self6.incarnation.send.una) then
            if self6.incarnation.timers.persist != seq.FAR then ok (seq.FAR, true)
            else ok (self6.incarnation.timers.persist, tc1)
          else
            if self6.incarnation.timers.persist = seq.FAR then do
              let i28 ← output.Conn.persist_ms bR bM eR eM self6
              ok (core.num.U64.saturating_add now i28, true)
            else ok (self6.incarnation.timers.persist, tc1)
        let self7 ←
          if idle then
            alive.Conn.arm_idle bR bM eR eM
              { self6 with incarnation := { self6.incarnation with timers := { self6.incarnation.timers with persist := i27 } } }
          else
            ok { self6 with incarnation := { self6.incarnation with timers := { self6.incarnation.timers with persist := i27 } } }
        let self8 ←
          if tc2 then do
            let t1 ← conn.Timers.settle self7.incarnation.timers
            ok { self7 with incarnation := { self7.incarnation with timers := t1 } }
          else ok self7
        let (self9, more_text) ←
          if unsent > 0#u64 then do
            let (n, b8) ← match self8.settings.nagle with
              | conn.Nagle.On => ok (conn.Nagle.On, false)
              | conn.Nagle.Off => ok (conn.Nagle.Off, true)
            let b9 ← seq.reached self8.incarnation.timers.persist self8.now
            ok ({ self8 with settings := { self8.settings with nagle := n } },
              (((unsent >= self8.incarnation.agreed.send_mss) || b8) ||
                (self8.incarnation.send.next = self8.incarnation.send.una)) || b9)
          else ok (self8, false)
        let (f, b8) ← match self9.incarnation.send.fin with
          | conn.Fin.None => ok (conn.Fin.None, true)
          | conn.Fin.Queued => ok (conn.Fin.Queued, false)
          | conn.Fin.Sent _ => ok (self9.incarnation.send.fin, false)
        let (r9, b9) ← match self9.incarnation.resend with
          | conn.Resend.No => ok (conn.Resend.No, true)
          | conn.Resend.First => ok (conn.Resend.First, false)
          | conn.Resend.Lost => ok (conn.Resend.Lost, false)
        let (ka1, b10) ← match self9.incarnation.keep_alive_owed with
          | conn.KeepAlive.No => ok (conn.KeepAlive.No, false)
          | conn.KeepAlive.Owed => ok (conn.KeepAlive.Owed, true)
        let (r10, b11) ← match self9.reset with
          | conn.Reset.None => ok (conn.Reset.None, true)
          | conn.Reset.Owed _ _ _ _ _ _ _ => ok (self9.reset, false)
        if ((((((¬ self9.incarnation.ack_owed) && (¬ more_text)) && b8) && b9) && (¬ b10)) && b11) &&
            (self9.incarnation.send.next != self9.incarnation.send.iss) then
          ok { self9 with
            incarnation := { self9.incarnation with
              resend := r9,
              keep_alive_owed := ka1,
              send := { self9.incarnation.send with fin := f } },
            owes := false,
            reset := r10 }
        else
          ok { self9 with
            incarnation := { self9.incarnation with
              resend := r9,
              keep_alive_owed := ka1,
              send := { self9.incarnation.send with fin := f } },
            reset := r10 }) = ok c1 ∧
      SentCorePreserved c c1 := by
  have hs6_ex : ∃ self6 : conn.Conn B E,
      (if syn_fin != 0#u8 then
        if pl.text = 0#u64 then
          if (c_tup.incarnation.cold_mask &&& conn.COLD_TX) != 0#u8 then
            output.Conn.sent_cold bR bM eR eM c_tup pl c.incarnation.send.max end1 now
          else ok c_tup
        else ok c_tup
       else ok c_tup) = ok self6 ∧
      SentCorePreserved c self6 := by
    split
    · split
      · rename_i ht0
        split
        · obtain ⟨sc0, hsc0, hp_sc0, _⟩ := sent_cold_core bR bM eR eM c_tup pl c.incarnation.send.max end1 now (hcms_tup ht0)
          exact ⟨sc0, hsc0, hp_tup.trans hp_sc0⟩
        · exact ⟨c_tup, rfl, hp_tup⟩
      · exact ⟨c_tup, rfl, hp_tup⟩
    · exact ⟨c_tup, rfl, hp_tup⟩
  obtain ⟨self6, hs6, hp6⟩ := hs6_ex
  rw [hs6, bind_ok]
  exact sent_finish_after_cold bR bM eR eM c self6 now idle tc1 hp6

private theorem sent_close_arm {B E : Type}
    (c self5 s7 : conn.Conn B E) (pl : output.Plan) (end1 now rto pers0 : U64) (tc2 : Bool)
    (hcms7 : pl.text = 0#u64 → ColdMaskSound s7) :
    ∃ (i49 : U64) (rl2 : conn.RetransLimits) (es2 : conn.EcnState) (b14 : Bool),
      (if (end1 != pl.seq) && ((self5.incarnation.timers.retransmit = seq.FAR) ||
          (c.incarnation.send.max = self5.incarnation.send.una)) then do
        let (fh, first_deferred) ← match s7.incarnation.retrans.first_handoff with
          | conn.FirstHandoff.None => ok (conn.FirstHandoff.None, false)
          | conn.FirstHandoff.Deferred => ok (conn.FirstHandoff.Deferred, true)
        let wireSince ←
          if c.incarnation.send.max = s7.incarnation.send.una then
            if end1 > c.incarnation.send.max then ok now else ok s7.incarnation.retrans.una_since
          else ok s7.incarnation.retrans.una_since
        let (i50, i51, fh1, b15, es3) ←
          if first_deferred then do
            let fh2 ← if end1 > c.incarnation.send.max then ok conn.FirstHandoff.None else ok fh
            ok (s7.incarnation.retrans.retry_since, s7.incarnation.retrans.retransmissions,
              fh2, s7.incarnation.retrans.r1_advised, s7.incarnation.ecn)
          else do
            let (i52, i53, b16) ←
              if ((s7.incarnation.timers.retransmit = seq.FAR) || s7.incarnation.ecn.timer_hold) &&
                  (c.incarnation.send.max = s7.incarnation.send.una) then
                ok (now, 0#u8, false)
              else
                ok (s7.incarnation.retrans.retry_since, s7.incarnation.retrans.retransmissions,
                  s7.incarnation.retrans.r1_advised)
            ok (i52, i53, fh, b16, s7.incarnation.ecn)
        let (es4, at1) ←
          if first_deferred then do
            let i52 ← if es3.timer_hold then ok s7.incarnation.timers.retransmit
              else ok (core.num.U64.saturating_add now rto)
            ok (es3, i52)
          else
            ok (es3, core.num.U64.saturating_add now rto)
        let (i52, b16) ←
          if ((s7.incarnation.timers.retransmit = seq.FAR) && (¬ es4.timer_hold)) || (at1 > s7.incarnation.timers.retransmit) then
            ok (at1, true)
          else ok (s7.incarnation.timers.retransmit, tc2)
        ok (i52, s7.incarnation.send,
          { s7.incarnation.retrans with
            una_since := wireSince,
            retry_since := i50,
            retransmissions := i51,
            first_handoff := fh1,
            r1_advised := b15 },
          es4, b16)
      else do
        let (i50, b16) ←
          if ((end1 != pl.seq) && (pl.seq = self5.incarnation.send.una)) &&
            (pl.seq < c.incarnation.send.max)
          then
            if core.num.U64.saturating_add now rto > s7.incarnation.timers.retransmit then
              ok (core.num.U64.saturating_add now rto, true)
            else ok (s7.incarnation.timers.retransmit, tc2)
          else ok (s7.incarnation.timers.retransmit, tc2)
        ok (i50, s7.incarnation.send, s7.incarnation.retrans, s7.incarnation.ecn, b16)) =
        ok (i49, s7.incarnation.send, rl2, es2, b14) ∧
      es2.enabled = s7.incarnation.ecn.enabled ∧
      es2.timer_hold = s7.incarnation.ecn.timer_hold ∧
      rl2.negative_advice_owed = s7.incarnation.retrans.negative_advice_owed ∧
      (pl.text = 0#u64 →
        ColdMaskSound { s7 with
          incarnation := { s7.incarnation with
            timers := { s7.incarnation.timers with retransmit := i49, persist := pers0 },
            retrans := rl2,
            ecn := es2 } }) := by
  split
  · let wireClock : U64 :=
      if c.incarnation.send.max = s7.incarnation.send.una then
        if end1 > c.incarnation.send.max then now else s7.incarnation.retrans.una_since
      else s7.incarnation.retrans.una_since
    have wireRun : (if c.incarnation.send.max = s7.incarnation.send.una then
        if end1 > c.incarnation.send.max then ok now else ok s7.incarnation.retrans.una_since
      else ok s7.incarnation.retrans.una_since) = ok wireClock := by
      dsimp only [wireClock]
      split
      · split <;> rfl
      · rfl
    cases hfh : s7.incarnation.retrans.first_handoff <;>
      simp only [bind_ok, uncurry_apply_pair, ↓reduceIte, Bool.false_eq_true, wireRun]
    · let arm_rst : Bool := ((s7.incarnation.timers.retransmit = seq.FAR) || s7.incarnation.ecn.timer_hold) &&
        (c.incarnation.send.max = s7.incarnation.send.una)
      set i52_arm : U64 := if arm_rst then now else s7.incarnation.retrans.retry_since
      set i53_arm : U8 := if arm_rst then 0#u8 else s7.incarnation.retrans.retransmissions
      set b16_arm : Bool := if arm_rst then false else s7.incarnation.retrans.r1_advised
      have hp_arm : (if ((s7.incarnation.timers.retransmit = seq.FAR) || s7.incarnation.ecn.timer_hold) &&
            (c.incarnation.send.max = s7.incarnation.send.una)
          then ok (now, 0#u8, false)
          else ok (s7.incarnation.retrans.retry_since, s7.incarnation.retrans.retransmissions,
            s7.incarnation.retrans.r1_advised)) = ok (i52_arm, i53_arm, b16_arm) := by
        dsimp only [i52_arm, i53_arm, b16_arm, arm_rst]; split <;> rfl
      rw [hp_arm]; simp only [bind_ok, uncurry_apply_pair]
      set at2 := core.num.U64.saturating_add now rto
      set i52 : U64 := if ((s7.incarnation.timers.retransmit = seq.FAR) && (¬ s7.incarnation.ecn.timer_hold)) || (at2 > s7.incarnation.timers.retransmit) then at2 else s7.incarnation.timers.retransmit
      set b16 : Bool := if ((s7.incarnation.timers.retransmit = seq.FAR) && (¬ s7.incarnation.ecn.timer_hold)) || (at2 > s7.incarnation.timers.retransmit) then true else tc2
      have hi52 : (if ((s7.incarnation.timers.retransmit = seq.FAR) && (¬ s7.incarnation.ecn.timer_hold)) || (at2 > s7.incarnation.timers.retransmit)
          then ok (at2, true) else ok (s7.incarnation.timers.retransmit, tc2)) = ok (i52, b16) := by
        dsimp only [i52, b16]; split <;> rfl
      rw [hi52, bind_ok]; simp only [uncurry_apply_pair]
      refine ⟨i52, _, s7.incarnation.ecn, b16, rfl, rfl, rfl, rfl, fun ht0 => ?_⟩
      have hc7 := hcms7 ht0
      refine ⟨hc7.1, fun hcr => hc7.2 ?_⟩
      dsimp only [b16_arm] at hcr
      split at hcr
      · cases hr1 : s7.retrans.r1_advised
        · unfold coldRx
          rw [hr1]
          exact hcr
        · unfold coldRx
          simp only [hr1, Bool.true_or, Bool.or_true]
      · exact hcr
    · set fh2 : conn.FirstHandoff := if end1 > c.incarnation.send.max then .None else .Deferred
      have hfh2 : (if end1 > c.incarnation.send.max then ok conn.FirstHandoff.None else ok conn.FirstHandoff.Deferred) = ok fh2 := by
        dsimp only [fh2]; split <;> rfl
      set at1 : U64 := if s7.incarnation.ecn.timer_hold then s7.incarnation.timers.retransmit else core.num.U64.saturating_add now rto
      have hat1 : (if s7.incarnation.ecn.timer_hold then ok s7.incarnation.timers.retransmit else ok (core.num.U64.saturating_add now rto)) = ok at1 := by
        dsimp only [at1]; split <;> rfl
      set i52 : U64 := if ((s7.incarnation.timers.retransmit = seq.FAR) && (¬ s7.incarnation.ecn.timer_hold)) || (at1 > s7.incarnation.timers.retransmit) then at1 else s7.incarnation.timers.retransmit
      set b16 : Bool := if ((s7.incarnation.timers.retransmit = seq.FAR) && (¬ s7.incarnation.ecn.timer_hold)) || (at1 > s7.incarnation.timers.retransmit) then true else tc2
      have hi52 : (if ((s7.incarnation.timers.retransmit = seq.FAR) && (¬ s7.incarnation.ecn.timer_hold)) || (at1 > s7.incarnation.timers.retransmit)
          then ok (at1, true) else ok (s7.incarnation.timers.retransmit, tc2)) = ok (i52, b16) := by
        dsimp only [i52, b16]; split <;> rfl
      rw [hfh2, bind_ok, bind_ok]; simp only [uncurry_apply_pair]
      rw [hat1, bind_ok, bind_ok]; simp only [uncurry_apply_pair]
      rw [hi52, bind_ok]; simp only [uncurry_apply_pair]
      exact ⟨i52, _, s7.incarnation.ecn, b16, rfl, rfl, rfl, rfl, fun ht0 => hcms7 ht0⟩
  · -- the fast-retransmit rearm (N14) moves only the retransmit deadline
    split
    · split <;> simp only [bind_ok, uncurry_apply_pair] <;>
        exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, fun ht0 => hcms7 ht0⟩
    · simp only [bind_ok, uncurry_apply_pair]
      exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, fun ht0 => hcms7 ht0⟩

/-- Combined totality and `SentCorePreserved` of `output.Conn.sent` on a prepared row. -/
theorem sent_total_and_core {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (b : output.Built) (len : Usize) (now : U64)
    (ready : PreparedRowReady bR bM eR eM c b len)
    (hcms : ColdMaskSound c)
    (hsack : TcpLayerSackInv.SackBoardInv lwE c)
    (hspan_max : c.incarnation.send.max.val - c.incarnation.send.una.val ≤ 1073741826)
    (hspan_txt : TcpLayerSegmentFin.PlanTextSpan c b.plan)
    (hrx_sh : c.incarnation.agreed.receive_shift.val ≤ 14)
    (hrx_edge_lt : c.incarnation.recv.edge.val < seq.LIMIT.val - 1)
    (hrx_nxt_le : c.incarnation.recv.next.val ≤ c.incarnation.recv.edge.val)
    (hmss : c.incarnation.congestion.mss.val ≤ 65535) :
    ∃ c1 : conn.Conn B E,
      output.Conn.sent bR bM eR eM c b now = ok c1 ∧
      SentCorePreserved c c1 := by
  have hlim_val : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  have hu64_max : UScalar.max .U64 = 18446744073709551615 := by rw [UScalar.max_def]; decide
  obtain ⟨_, htot_le, hmax_le, _, _⟩ :=
    build_header_and_len bR bM eR eM c b.plan b ready.cold_tx_sound ready.tx_ok ready.built_ok
  have htxt65 : b.plan.text.val ≤ 65535 := by
    by_cases h0 : b.plan.text.val = 0
    · omega
    · have hp := Nat.pos_of_ne_zero h0
      have htv : (UScalar.cast .Usize b.plan.text).val = b.plan.text.val := by
        rw [UScalar.cast_val_eq]
        have h1 := (hspan_txt hp).1
        have h2 := (hspan_txt hp).2.1
        have h3 := c.send_buffer.len.hBounds
        exact Nat.mod_eq_of_lt (by omega)
      omega
  have hseq_le : b.plan.seq.val ≤ c.incarnation.send.max.val := ready.plan_facts.seq_le_max
  have hmax_lt : c.incarnation.send.max.val < seq.LIMIT.val := ready.max_lt
  unfold output.Conn.sent
  -- Step 1: `resent` / `resend_waits`
  have hrb : ∃ (r : conn.Resend) (b0 : Bool),
      (match c.incarnation.resend with
        | conn.Resend.No => ok (conn.Resend.No, true)
        | conn.Resend.First => ok (conn.Resend.First, false)
        | conn.Resend.Lost => ok (conn.Resend.Lost, false)) = ok (r, b0) ∧
      r = c.incarnation.resend := by
    cases c.incarnation.resend <;> exact ⟨_, _, rfl, rfl⟩
  obtain ⟨r_init, b0_init, hrb_eq, hr_init_eq⟩ := hrb
  apply exists_bind_step hrb_eq rfl; simp only [uncurry_apply_pair]
  have hstep1 : ∃ self1 : conn.Conn B E,
      (if b0_init then
        ok ({ c with incarnation := { c.incarnation with resend := r_init } }, b.plan)
      else do
        let c0 ←
          if b.plan.text > 0#u64 then
            output.Conn.resent bR bM eR eM
              { c with incarnation := { c.incarnation with resend := r_init } }
              b.plan.seq b.plan.text c.incarnation.send.max
          else do
            let b1 ←
              output.Conn.resend_waits bR bM eR eM
                { c with incarnation := { c.incarnation with resend := r_init } } b.plan
            if b1 then
              ok { c with incarnation := { c.incarnation with resend := r_init } }
            else
              output.Conn.resent bR bM eR eM
                { c with incarnation := { c.incarnation with resend := r_init } }
                b.plan.seq b.plan.text c.incarnation.send.max
        ok (c0, b.plan)) = ok (self1, b.plan) ∧
      SentCorePreserved c self1 ∧ ColdMaskSound self1 ∧
      self1.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
      self1.incarnation.recv = c.incarnation.recv := by
    have hc_id := conn_resend_id c r_init hr_init_eq
    rw [hc_id]
    have hres_tot : ∃ c0, output.Conn.resent bR bM eR eM c
          b.plan.seq b.plan.text c.incarnation.send.max = ok c0 ∧
        SentCorePreserved c c0 ∧ ColdMaskSound c0 ∧
        c0.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
        c0.incarnation.recv = c.incarnation.recv := by
      obtain ⟨c0, hc0, h1, h2⟩ := TcpLayerTopTimersEmitSent.resent_spec bR bM eR eM c
        b.plan.seq b.plan.text c.incarnation.send.max
        (fun _ _ => by
          have hm : c.incarnation.send.max.val < seq.LIMIT.val := hmax_lt
          simp [U64.max, U64.numBits] at *
          omega)
      refine ⟨c0, hc0, ?_⟩
      by_cases hsk : c.incarnation.send.max.val ≤ b.plan.seq.val ∨ b.plan.text = 0#u64
      · rw [h1 hsk]; exact ⟨by sent_core_rfl, hcms, rfl, rfl⟩
      · have hnsk : b.plan.seq.val < c.incarnation.send.max.val ∧ b.plan.text ≠ 0#u64 :=
          ⟨by omega, fun he => hsk (Or.inr he)⟩
        obtain ⟨_, _, _, _, hrf, hrnf⟩ := h2 hnsk
        by_cases hrf_c : c.incarnation.resend = .First
        · rw [hrf hrf_c]; exact ⟨by sent_core_rfl, hcms, rfl, rfl⟩
        · rw [hrnf hrf_c]; exact ⟨by sent_core_rfl, hcms, rfl, rfl⟩
    cases b0_init with
    | true =>
      simp only [↓reduceIte]
      exact ⟨c, rfl, SentCorePreserved.refl c, hcms, rfl, rfl⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · obtain ⟨c0, hc0, hp⟩ := hres_tot
        rw [hc0, bind_ok]; exact ⟨c0, rfl, hp⟩
      · obtain ⟨w, hw⟩ := resend_waits_total bR bM eR eM lwE c b.plan hsack hmss ready.una_max hmax_lt hspan_max
        rw [hw, bind_ok]
        cases w with
        | true => simp only [↓reduceIte, bind_ok]; exact ⟨c, rfl, SentCorePreserved.refl c, hcms, rfl, rfl⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          obtain ⟨c0, hc0, hp⟩ := hres_tot
          rw [hc0, bind_ok]; exact ⟨c0, rfl, hp⟩
  obtain ⟨self1, hs1, hp1, hcms1, hmss1, hrecv1⟩ := hstep1
  rw [hs1, bind_ok]; simp only [uncurry_apply_pair, lift, bind_ok]
  -- Step 2: `idle_on` + `idle_sent`
  have hidle_ex : ∃ idle : Bool, alive.Conn.idle_on bR bM eR eM self1 = ok idle := by
    exact ⟨_, TcpLayerIdleOn.idle_on_eq _ _ _ _ _⟩
  obtain ⟨idle, hidle_on⟩ := hidle_ex
  rw [hidle_on, bind_ok]
  have hs2_ex : ∃ self2 : conn.Conn B E,
      (if idle then alive.Conn.idle_sent bR bM eR eM self1 b.plan now else ok self1) = ok self2 ∧
      SentCorePreserved c self2 ∧ ColdMaskSound self2 ∧
      self2.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
      self2.incarnation.recv = c.incarnation.recv := by
    cases idle with
    | false => exact ⟨self1, rfl, hp1, hcms1, hmss1, hrecv1⟩
    | true =>
      simp only [↓reduceIte, TcpLayerTopTimersEmitSent.idle_sent_spec]
      exact ⟨_, rfl, hp1.trans (by sent_core_rfl), ⟨fun h => hcms1.1 h, fun h => hcms1.2 h⟩, hmss1, hrecv1⟩
  obtain ⟨self2, hs2, hp2, hcms2, hmss2, hrecv2⟩ := hs2_ex
  rw [hs2, bind_ok]
  -- Step 3: `end` + `after_fin_sent`
  obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (UScalar.add_spec (x := b.plan.seq) (y := b.plan.text) (by omega))
  set syn_fin := b.plan.flags &&& (arrive.SYN ||| arrive.FIN)
  set fin_u64 : U64 := core.convert.num.FromU64Bool.from ((syn_fin &&& arrive.FIN) != 0#u8)
  set syn_u64 : U64 := core.convert.num.FromU64Bool.from ((syn_fin &&& arrive.SYN) != 0#u8)
  have hs3_ex : ∃ (self3 : conn.Conn B E) (end1 : U64),
      (if syn_fin = 0#u8 then do
          let end1 ← b.plan.seq + b.plan.text
          ok (self2, end1)
        else do
          let self4 ←
            if fin_u64 != 0#u64 then do
              let i3' ← b.plan.seq + b.plan.text
              output.Conn.after_fin_sent bR bM eR eM
                { self2 with incarnation := { self2.incarnation with send := { self2.incarnation.send with fin := conn.Fin.Sent i3' } } }
            else ok self2
          let i3' ← b.plan.seq + b.plan.text
          let i4 ← i3' + syn_u64
          let end1 ← i4 + fin_u64
          ok (self4, end1)) = ok (self3, end1) ∧
      SentCorePreserved c self3 ∧ ColdMaskSound self3 ∧
      self3.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
      self3.incarnation.recv = c.incarnation.recv := by
    split
    · rw [hi3, bind_ok]; exact ⟨self2, i3, rfl, hp2, hcms2, hmss2, hrecv2⟩
    · have hsyn_le : syn_u64.val ≤ 1 := by dsimp only [syn_u64]; cases ((syn_fin &&& arrive.SYN) != 0#u8) <;> decide
      have hfin_le : fin_u64.val ≤ 1 := by dsimp only [fin_u64]; cases ((syn_fin &&& arrive.FIN) != 0#u8) <;> decide
      obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec (UScalar.add_spec (x := i3) (y := syn_u64) (by omega))
      obtain ⟨end1, hend1, _⟩ := ok_of_spec (UScalar.add_spec (x := i4) (y := fin_u64) (by omega))
      split
      · rw [hi3, bind_ok, TcpLayerTopTimersEmitSent.after_fin_sent_spec, bind_ok, bind_ok, hi4, bind_ok, hend1, bind_ok]
        refine ⟨_, end1, rfl, ?_, ?_, hmss2, hrecv2⟩
        · refine hp2.trans { SentCorePreserved.refl self2 with state_step := ?_, fresh_back := ?_ }
          · cases self2.incarnation.state <;> simp
          · intro hs
            revert hs
            cases self2.incarnation.state <;> simp
        · constructor
          · intro hct; apply hcms2.1
            unfold coldTx conn.Conn.state at hct ⊢
            dsimp only at hct ⊢
            cases hst : self2.incarnation.state <;> simp only [hst] at hct ⊢ <;> exact hct
          · intro hcr; apply hcms2.2
            cases htw : self2.reopen.from_tw
            · unfold coldRx at hcr ⊢
              dsimp only at hcr ⊢
              cases hst : self2.incarnation.state <;>
                simp only [hst, htw, Bool.false_eq_true, ↓reduceIte] at hcr ⊢ <;> exact hcr
            · unfold coldRx; simp [htw]
      · rw [hi3, bind_ok, bind_ok, hi4, bind_ok, hend1, bind_ok]
        exact ⟨self2, end1, rfl, hp2, hcms2, hmss2, hrecv2⟩
  obtain ⟨self3, end1, hs3, hp3, hcms3, hmss3, hrecv3⟩ := hs3_ex
  apply exists_bind_step hs3 rfl; simp only [uncurry_apply_pair]
  -- Step 4: `sent_karn`
  have hsb1 : ∃ (s_st : conn.Stamps) (b1 : Bool),
      (match self3.incarnation.agreed.stamps with
        | conn.Stamps.Off => ok (conn.Stamps.Off, true)
        | conn.Stamps.On => ok (conn.Stamps.On, false)) = ok (s_st, b1) ∧
      self3.incarnation.agreed.stamps = s_st := by
    cases self3.incarnation.agreed.stamps <;> exact ⟨_, _, rfl, rfl⟩
  obtain ⟨s_st, b1_st, hsb1_eq, hs_st_eq⟩ := hsb1
  apply exists_bind_step hsb1_eq rfl; simp only [uncurry_apply_pair]
  have hs4_ex : ∃ self4 : conn.Conn B E,
      (if (end1 != b.plan.seq) && b1_st then
        output.Conn.sent_karn bR bM eR eM
          { self3 with incarnation := { self3.incarnation with agreed := { self3.incarnation.agreed with stamps := s_st } } }
          b.plan.seq end1 c.incarnation.send.max now
      else
        ok { self3 with incarnation := { self3.incarnation with agreed := { self3.incarnation.agreed with stamps := s_st } } }) = ok self4 ∧
      SentCorePreserved c self4 ∧ ColdMaskSound self4 ∧
      self4.incarnation.congestion.mss = c.incarnation.congestion.mss ∧
      self4.incarnation.recv = c.incarnation.recv := by
    rw [conn_agreed_stamps_id self3 s_st hs_st_eq]
    split
    · rw [TcpLayerTopTimersEmitSent.sent_karn_spec]
      refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
      · split <;> [exact hp3.trans (by sent_core_rfl); (split <;> exact hp3.trans (by sent_core_rfl))]
      · split <;> [exact hcms3; (split <;> exact hcms3)]
      · split <;> [exact hmss3; (split <;> exact hmss3)]
      · split <;> [exact hrecv3; (split <;> exact hrecv3)]
    · exact ⟨self3, rfl, hp3, hcms3, hmss3, hrecv3⟩
  obtain ⟨self4, hs4, hp4, hcms4, hmss4, hrecv4⟩ := hs4_ex
  rw [hs4, bind_ok]
  -- Step 5: `next`, `max`, `offer_window` / `offered`
  set next1 : U64 := if (end1 != b.plan.seq) && (end1 > self4.incarnation.send.next) then end1 else self4.incarnation.send.next
  set max1 : U64 := if end1 > self4.incarnation.send.max then end1 else self4.incarnation.send.max
  have hnext_ok : (if (end1 != b.plan.seq) && (end1 > self4.incarnation.send.next) then ok end1 else ok self4.incarnation.send.next) = ok next1 := by
    dsimp only [next1]; split <;> rfl
  have hmax_ok : (if end1 > self4.incarnation.send.max then ok end1 else ok self4.incarnation.send.max) = ok max1 := by
    dsimp only [max1]; split <;> rfl
  rw [hnext_ok, bind_ok, hmax_ok, bind_ok]
  have hs5_ex : ∃ (self5 : conn.Conn B E) (tc0 : Bool),
      (if (b.plan.flags &&& arrive.ACK) != 0#u8 then do
          let (i4, tc1) ←
            if self4.incarnation.timers.ack != seq.FAR then ok (seq.FAR, true)
            else ok (self4.incarnation.timers.ack, idle)
          let c0 ←
            if (syn_fin &&& arrive.SYN) != 0#u8 then
              arrive.Conn.offered_syn bR bM eR eM
                { self4 with
                  incarnation := { self4.incarnation with
                    ack_owed := false,
                    last_ack_sent := self4.incarnation.recv.next,
                    timers := { self4.incarnation.timers with ack := i4 },
                    send := { self4.incarnation.send with next := next1, max := max1 },
                    recv := { self4.incarnation.recv with unacknowledged := 0#u8 },
                    send_cold := { self4.incarnation.send_cold with
                      first_syn_ack := conn.FirstSynAck.Gone } } } b.window
            else
              arrive.Conn.offered bR bM eR eM
                { self4 with
                  incarnation := { self4.incarnation with
                    ack_owed := false,
                    last_ack_sent := self4.incarnation.recv.next,
                    timers := { self4.incarnation.timers with ack := i4 },
                    send := { self4.incarnation.send with next := next1, max := max1 },
                    recv := { self4.incarnation.recv with unacknowledged := 0#u8 } } } b.window
          ok (c0, tc1)
        else
          ok ({ self4 with
              incarnation := { self4.incarnation with
                send := { self4.incarnation.send with next := next1, max := max1 } } }, idle)) =
        ok (self5, tc0) ∧
      SentCorePreserved c self5 ∧ ColdMaskSound self5 ∧
      self5.incarnation.congestion.mss = c.incarnation.congestion.mss := by
    split
    · rename_i hack_b
      set i4_ack : U64 := if self4.incarnation.timers.ack != seq.FAR then seq.FAR else self4.incarnation.timers.ack
      set tc1 : Bool := if self4.incarnation.timers.ack != seq.FAR then true else idle
      have hack_t : (if self4.incarnation.timers.ack != seq.FAR then ok (seq.FAR, true)
          else ok (self4.incarnation.timers.ack, idle)) = ok (i4_ack, tc1) := by
        dsimp only [i4_ack, tc1]; split <;> rfl
      rw [hack_t, bind_ok]; simp only [uncurry_apply_pair]
      let base5 : conn.Conn B E :=
        { self4 with
          incarnation := { self4.incarnation with
            ack_owed := false,
            last_ack_sent := self4.incarnation.recv.next,
            timers := { self4.incarnation.timers with ack := i4_ack },
            send := { self4.incarnation.send with next := next1, max := max1 },
            recv := { self4.incarnation.recv with unacknowledged := 0#u8 } } }
      let base5syn : conn.Conn B E :=
        { base5 with
          incarnation.send_cold := { self4.incarnation.send_cold with
            first_syn_ack := conn.FirstSynAck.Gone } }
      have hp_b5 : SentCorePreserved c base5 := hp4.trans (by sent_core_rfl)
      have hcms_b5 : ColdMaskSound base5 := hcms4
      have hp_b5syn : SentCorePreserved c base5syn := hp4.trans (by sent_core_rfl)
      have hcms_b5syn : ColdMaskSound base5syn := hcms4
      split
      · obtain ⟨_, how, _⟩ := TcpLayerTopTimersEmitSent.offered_syn_spec bR bM eR eM base5syn b.window
          (by change self4.incarnation.recv.next.val < seq.LIMIT.val - 1; rw [hrecv4]; omega)
        rw [how, bind_ok]
        exact ⟨_, tc1, rfl, hp_b5syn.trans (by sent_core_rfl), hcms_b5syn, hmss4⟩
      · obtain ⟨_, hof, _⟩ := TcpLayerTopTimersEmitSent.offered_spec bR bM eR eM base5 b.window
          (by change self4.incarnation.agreed.receive_shift.val ≤ 14; rw [hp4.agreed_eq]; exact hrx_sh)
          (by change self4.incarnation.recv.next.val < seq.LIMIT.val - 1; rw [hrecv4]; omega)
        rw [hof, bind_ok]
        exact ⟨_, tc1, rfl, hp_b5.trans (by sent_core_rfl), hcms_b5, hmss4⟩
    · exact ⟨_, idle, rfl, hp4.trans (by sent_core_rfl), hcms4, hmss4⟩
  obtain ⟨self5, tc0, hs5, hp5, hcms5, _⟩ := hs5_ex
  apply exists_bind_step hs5 rfl; simp only [uncurry_apply_pair]
  -- Step 6: tuple block + `sent_finish_syn_fin_cold`, zero `simp` on 57-tuples!
  split
  · obtain ⟨rto, hrto, _⟩ := TcpEffect.rto_ms_exists bR bM eR eM self5
    apply exists_bind_bind_step hrto rfl
    split
    · -- `b.plan.text > 0#u64` (`b.plan.text = 0#u64` is vacuously false!)
      rename_i htxt_gt
      have hnot_zero : ∀ h0 : b.plan.text = 0#u64, False := fun h0 => by
        have : 0 < b.plan.text.val := htxt_gt
        rw [h0] at this; exact Nat.lt_irrefl 0 this
      obtain ⟨i49, hi49, _⟩ := TcpEffect.max64_exists
        self5.incarnation.send_cold.largest_flight_segment b.plan.text
      apply exists_bind3_step hi49 rfl
      let s5_lfs : conn.Conn B E :=
        { self5 with
          incarnation := { self5.incarnation with
            send_cold := { self5.incarnation.send_cold with largest_flight_segment := i49 } } }
      have hs6_txt : ∃ self6 : conn.Conn B E,
          (if (self5.incarnation.cold_mask &&& ((conn.COLD_TX ||| conn.COLD_IW) ||| conn.COLD_LIMITED)) != 0#u8 then
            output.Conn.sent_cold bR bM eR eM s5_lfs b.plan c.incarnation.send.max end1 now
           else ok s5_lfs) = ok self6 ∧
          SentCorePreserved c self6 := by
        split
        · obtain ⟨sc0, hsc0, hp_sc0, _⟩ := sent_cold_core bR bM eR eM s5_lfs b.plan
            c.incarnation.send.max end1 now hcms5
          exact ⟨sc0, hsc0, (hp5.trans (by sent_core_rfl)).trans hp_sc0⟩
        · exact ⟨s5_lfs, rfl, hp5.trans (by sent_core_rfl)⟩
      obtain ⟨self6, hs6_t, hp6_t⟩ := hs6_txt
      apply exists_bind3_step hs6_t rfl
      set pers0 : U64 := if self6.incarnation.timers.persist != seq.FAR then seq.FAR else self6.incarnation.timers.persist
      set b14 : Bool := if self6.incarnation.timers.persist != seq.FAR then true else tc0
      have hp_eq : (if self6.incarnation.timers.persist != seq.FAR then ok (seq.FAR, true)
          else ok (self6.incarnation.timers.persist, tc0)) = ok (pers0, b14) := by
        dsimp only [pers0, b14]; split <;> rfl
      apply exists_bind3_step hp_eq rfl
      apply exists_bind_bind_ok_step rfl
      let s6_ls : conn.Conn B E := { self6 with incarnation := { self6.incarnation with last_send := now } }
      have hp6_ls : SentCorePreserved c s6_ls := hp6_t.trans (by sent_core_rfl)
      obtain ⟨i49', rl2, es2, b14', harm_eq, hes_en, held, hrl_neg, hcms_arm⟩ :=
        sent_close_arm c self5 s6_ls b.plan end1 now rto pers0 b14 (fun h0 => (hnot_zero h0).elim)
      apply exists_bind_bind_step harm_eq rfl
      apply exists_bind_ok_step rfl
      exact sent_finish_syn_fin_cold bR bM eR eM c
        { s6_ls with
          incarnation := { s6_ls.incarnation with
            timers := { s6_ls.incarnation.timers with retransmit := i49', persist := pers0 },
            retrans := rl2,
            ecn := es2 } }
        b.plan now syn_fin end1 idle b14'
        (hp6_ls.trans { SentCorePreserved.refl s6_ls with ecn_enabled_eq := hes_en, ecn_hold_eq := held, neg_advice_eq := hrl_neg })
        hcms_arm
    · -- `¬ (b.plan.text > 0#u64)`
      apply exists_bind_bind_ok_step rfl
      obtain ⟨i49', rl2, es2, b14', harm_eq, hes_en, held, hrl_neg, hcms_arm⟩ :=
        sent_close_arm c self5 self5 b.plan end1 now rto self5.incarnation.timers.persist tc0 (fun _ => hcms5)
      apply exists_bind_bind_step harm_eq rfl
      apply exists_bind_ok_step rfl
      exact sent_finish_syn_fin_cold bR bM eR eM c
        { self5 with
          incarnation := { self5.incarnation with
            timers := { self5.incarnation.timers with retransmit := i49', persist := self5.incarnation.timers.persist },
            retrans := rl2,
            ecn := es2 } }
        b.plan now syn_fin end1 idle b14'
        (hp5.trans { SentCorePreserved.refl self5 with ecn_enabled_eq := hes_en, ecn_hold_eq := held, neg_advice_eq := hrl_neg })
        hcms_arm
  · apply exists_bind_ok_step rfl
    exact sent_finish_syn_fin_cold bR bM eR eM c self5 b.plan now syn_fin end1 idle tc0 hp5 (fun _ => hcms5)

end WriteSentEmitTotal

#print axioms sent_total_and_core
end TcpLayerTopTimersRowEmit
