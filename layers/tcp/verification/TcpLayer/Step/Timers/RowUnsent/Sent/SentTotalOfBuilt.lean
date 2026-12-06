import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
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
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.Facts
import TcpLayer.Lemmas.Timers.Emit.Row.HoldSpecWithTimestampWake
import TcpLayer.Lemmas.Timers.Emit.Sent.ResentSpec
import TcpLayer.Lemmas.Timers.Emit.Sent.SentColdTimerEnd
import TcpLayer.Lemmas.Timers.RowUnsent.Sent.SentStep3Total
import TcpLayer.Lemmas.Timers.RowUnsent.Sent.SentStep6ColdTotal
import TcpLayer.Lemmas.Timers.Rto.Specs
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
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
open TcpLayerStepClock (stepped effNow step_clock_eq effNow_val stepped_clock)
open TcpLayerTopTimersBurstHost (PreparedRowReady)
open TcpLayerTopTimersBurst (planOccupies rowAtClock_same rowAtClock_result_same)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option quotPrecheck false

namespace TcpLayerTopTimersRowUnsent

section Section4A_SentTotal

private theorem idle_on_total {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) :
    alive.Conn.idle_on bR bM eR eM row =
      ok (match row.incarnation.idle with | .Off => false | .On => true) := by
  rw [TcpLayerIdleOn.idle_on_eq]; rfl

variable {M Bf Rn Rw Ow : Type}

private theorem sent_tail_total
    (mem : memory.Memory M Bf Rn Rw Ow) (row : conn.Conn Bf Rn) (b : output.Built)
    (now : U64) (self1 : conn.Conn Bf Rn) (syn_fin : U8) (end1 : U64)
    (hiss_una : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val) :
    ∀ (self5b : conn.Conn Bf Rn) (tc2 : Bool),
    HasFourTuple self5b.incarnation.state →
    self5b.incarnation.send.iss = row.incarnation.send.iss →
    self5b.incarnation.send.una = row.incarnation.send.una →
    self5b.incarnation.idle = row.incarnation.idle →
    self5b.incarnation.agreed = row.incarnation.agreed →
    (b.plan.text = 0#u64 → ColdMaskSound self5b) →
    ∃ (after : conn.Conn Bf Rn), (do
      let self6 : conn.Conn Bf Rn ←
        if syn_fin != 0#u8 then
          if b.plan.text = 0#u64 then
            if (self5b.incarnation.cold_mask &&& conn.COLD_TX != 0#u8) = true then
              output.Conn.sent_cold mem.coreconvertAsRefSelf_BufferSliceU8Inst
                mem.coreconvertAsMutSelf_BufferSliceU8Inst
                mem.coreconvertAsRefSelf_RunsSliceRunInst
                mem.coreconvertAsMutSelf_RunsSliceRunInst self5b b.plan
                row.incarnation.send.max end1 now
            else ok self5b
          else ok self5b
        else ok self5b
      let unsent : U64 ← conn.Conn.unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst self6
      let (i27, timer_changed2) ←
        if (unsent = 0#u64) || (self6.incarnation.send.max != self6.incarnation.send.una) then
          if self6.incarnation.timers.persist != seq.FAR then ok (seq.FAR, true)
          else ok (self6.incarnation.timers.persist, tc2)
        else
          if self6.incarnation.timers.persist = seq.FAR then do
            let i28 : U64 ← output.Conn.persist_ms mem.coreconvertAsRefSelf_BufferSliceU8Inst
              mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst
              mem.coreconvertAsMutSelf_RunsSliceRunInst self6
            ok (core.num.U64.saturating_add now i28, true)
          else ok (self6.incarnation.timers.persist, tc2)
      let self7 : conn.Conn Bf Rn ←
        if (match self1.incarnation.idle with | conn.Idle.Off => false | conn.Idle.On => true) = true then
          alive.Conn.arm_idle mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst
            { self6 with incarnation := { self6.incarnation with
              timers := { self6.incarnation.timers with persist := i27 } } }
        else
          ok { self6 with incarnation := { self6.incarnation with
            timers := { self6.incarnation.timers with persist := i27 } } }
      let self8 : conn.Conn Bf Rn ←
        if timer_changed2 then do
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
      let (r9, b9) ← @conn.Resend.rec
        (fun _ => Result (conn.Resend × Bool)) (ok (conn.Resend.No, true))
        (ok (conn.Resend.First, false)) (ok (conn.Resend.Lost, false))
        self9.incarnation.resend
      let (ka1, b10) ← match self9.incarnation.keep_alive_owed with
        | conn.KeepAlive.No => ok (conn.KeepAlive.No, false)
        | conn.KeepAlive.Owed => ok (conn.KeepAlive.Owed, true)
      let (r10, b11) ← match self9.reset with
        | conn.Reset.None => ok (conn.Reset.None, true)
        | conn.Reset.Owed _ _ _ _ _ _ _ => ok (self9.reset, false)
      if ((((((¬ self9.incarnation.ack_owed) && (¬ more_text)) && b8) && b9) &&
        (¬ b10)) && b11) && (self9.incarnation.send.next != self9.incarnation.send.iss) then
        ok { self9 with
          incarnation := { self9.incarnation with
            resend := r9, keep_alive_owed := ka1,
            send := { self9.incarnation.send with fin := f } },
          owes := false, reset := r10 }
      else
        ok { self9 with
          incarnation := { self9.incarnation with
            resend := r9, keep_alive_owed := ka1,
            send := { self9.incarnation.send with fin := f } },
          reset := r10 }) = ok after := by
  let bR := mem.coreconvertAsRefSelf_BufferSliceU8Inst
  let bM := mem.coreconvertAsMutSelf_BufferSliceU8Inst
  let eR := mem.coreconvertAsRefSelf_RunsSliceRunInst
  let eM := mem.coreconvertAsMutSelf_RunsSliceRunInst
  set idle : Bool := match self1.incarnation.idle with | .Off => false | .On => true
  intro self5b tc2 hs6_ft hs6_iss hs6_una hs6_id hs6_ag hcm6_zero
  have hstep7 : ∃ self6, (if syn_fin != 0#u8 then
        if b.plan.text = 0#u64 then
          if (self5b.incarnation.cold_mask &&& conn.COLD_TX != 0#u8) = true then
            output.Conn.sent_cold mem.coreconvertAsRefSelf_BufferSliceU8Inst
              mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst
              mem.coreconvertAsMutSelf_RunsSliceRunInst self5b b.plan row.incarnation.send.max end1 now
          else ok self5b
        else ok self5b
      else ok self5b) = ok self6 ∧
      HasFourTuple self6.incarnation.state ∧
      self6.incarnation.send.iss = row.incarnation.send.iss ∧
      self6.incarnation.send.una = row.incarnation.send.una ∧
      self6.incarnation.idle = row.incarnation.idle ∧
      self6.incarnation.agreed = row.incarnation.agreed := by
    by_cases hsf_nz : (syn_fin != 0#u8) = true
    · simp only [hsf_nz, ↓reduceIte]
      by_cases htxt0 : b.plan.text = 0#u64
      · simp only [htxt0, ↓reduceIte]
        by_cases hm_nz : ((self5b.incarnation.cold_mask &&& conn.COLD_TX) != 0#u8) = true
        · obtain ⟨self6, hsc6, _, hsc_st, _, _, _, hsc_snd, _, _, _, hsc_ag, _, _, _, _, _, _,
            _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
            TcpLayerTopTimersEmitSent.sent_cold_spec bR bM eR eM self5b b.plan row.incarnation.send.max end1 now (hcm6_zero htxt0)
          change output.Conn.sent_cold mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst self5b b.plan row.incarnation.send.max end1 now = ok self6 at hsc6
          simp only [hm_nz, ↓reduceIte, hsc6]
          refine ⟨self6, rfl, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hsc_st]; exact hs6_ft
          · rw [hsc_snd]; exact hs6_iss
          · rw [hsc_snd]; exact hs6_una
          · exact (sent_cold_preserves_idle bR bM eR eM hsc6).trans hs6_id
          · rw [hsc_ag]; exact hs6_ag
        · simp only [hm_nz, Bool.false_eq_true, ↓reduceIte]
          exact ⟨self5b, rfl, hs6_ft, hs6_iss, hs6_una, hs6_id, hs6_ag⟩
      · simp only [htxt0, ↓reduceIte]
        exact ⟨self5b, rfl, hs6_ft, hs6_iss, hs6_una, hs6_id, hs6_ag⟩
    · simp only [hsf_nz, Bool.false_eq_true, ↓reduceIte]
      exact ⟨self5b, rfl, hs6_ft, hs6_iss, hs6_una, hs6_id, hs6_ag⟩
  obtain ⟨self6, hs7_eq, hs7_ft, hs7_iss, hs7_una, hs7_id, hs7_ag⟩ := hstep7
  rw [hs7_eq, bind_ok]
  obtain ⟨unsent_v, huns_eq, _⟩ := TcpLayerTopTimersTickRto.conn_unsent_spec bR bM eR eM self6
  change conn.Conn.unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst self6 = ok unsent_v at huns_eq
  rw [huns_eq, bind_ok]
  have hpers_ex : ∃ p_t tc3, (if (unsent_v = 0#u64) || (self6.incarnation.send.max != self6.incarnation.send.una) then
        if self6.incarnation.timers.persist != seq.FAR then ok (seq.FAR, true)
        else ok (self6.incarnation.timers.persist, tc2)
      else
        if self6.incarnation.timers.persist = seq.FAR then do
          let i28 ← output.Conn.persist_ms mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst self6
          ok (core.num.U64.saturating_add now i28, true)
        else ok (self6.incarnation.timers.persist, tc2)) = ok (p_t, tc3) := by
    by_cases hu : ((unsent_v = 0#u64) || (self6.incarnation.send.max != self6.incarnation.send.una)) = true
    · simp only [hu, ↓reduceIte]; split <;> exact ⟨_, _, rfl⟩
    · simp only [hu, Bool.false_eq_true, ↓reduceIte]
      by_cases hpf : self6.incarnation.timers.persist = seq.FAR
      · obtain ⟨d, hd, _⟩ := TcpLayerTopTimersEmitRow.persist_ms_spec bR bM eR eM self6
        change output.Conn.persist_ms mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst self6 = ok d at hd
        simp only [hpf, ↓reduceIte, hd, bind_ok]
        exact ⟨_, _, rfl⟩
      · simp only [hpf, ↓reduceIte]; exact ⟨_, _, rfl⟩
  obtain ⟨p_t, tc3, hpers_eq⟩ := hpers_ex
  rw [hpers_eq, bind_ok]; dsimp only [uncurry_apply_pair]
  set pre7 : conn.Conn Bf Rn := { self6 with
    incarnation := { self6.incarnation with
      timers := { self6.incarnation.timers with persist := p_t } } }
  have hstep8 : ∃ self7, (if idle then alive.Conn.arm_idle bR bM eR eM pre7 else ok pre7) = ok self7 := by
    cases idle
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨pre7, rfl⟩
    · obtain ⟨ka, ut, idle_t, wake_t, harm, _⟩ := TcpLayerTopTimersTickRow.arm_idle_spec bR bM eR eM pre7
        (fun _ => by rw [hs7_iss, hs7_una]; exact hiss_una)
      simp only [↓reduceIte, harm]; exact ⟨_, rfl⟩
  obtain ⟨self7, hs8_eq⟩ := hstep8
  dsimp only [bR, bM, eR, eM, pre7, idle] at hs8_eq
  simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only
    [uncurry_apply_pair]
  rw [hs8_eq, bind_ok]
  have hstep9 : ∃ self8, (if tc3 then do
      let t1 ← conn.Timers.settle self7.incarnation.timers
      ok { self7 with incarnation := { self7.incarnation with timers := t1 } }
    else ok self7) = ok self8 := by
    cases tc3
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨self7, rfl⟩
    · obtain ⟨w, hw, _⟩ := TcpEffect.settle_exists self7.incarnation.timers
      simp only [↓reduceIte, hw, bind_ok]; exact ⟨_, rfl⟩
  obtain ⟨self8, hs9_eq⟩ := hstep9
  rw [hs9_eq, bind_ok]
  have hstep10 : ∃ self9 more_text, (if unsent_v > 0#u64 then do
        let (n, b8) ← match self8.settings.nagle with
          | conn.Nagle.On => ok (conn.Nagle.On, false)
          | conn.Nagle.Off => ok (conn.Nagle.Off, true)
        let b9 ← seq.reached self8.incarnation.timers.persist self8.now
        ok ({ self8 with settings := { self8.settings with nagle := n } },
          (((unsent_v >= self8.incarnation.agreed.send_mss) || b8) ||
          (self8.incarnation.send.next = self8.incarnation.send.una)) || b9)
      else ok (self8, false)) = ok (self9, more_text) := by
    by_cases hu : unsent_v > 0#u64
    · simp only [hu, ↓reduceIte]
      have hn : ∃ n b8, (match self8.settings.nagle with
          | conn.Nagle.On => ok (conn.Nagle.On, false)
          | conn.Nagle.Off => ok (conn.Nagle.Off, true)) = ok (n, b8) := by
        cases self8.settings.nagle <;> exact ⟨_, _, rfl⟩
      obtain ⟨n, b8, hn⟩ := hn
      rw [hn, bind_ok]
      simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only [uncurry_apply_pair]
      have hrc : ∃ b9, seq.reached self8.incarnation.timers.persist self8.now = ok b9 := by
        unfold seq.reached; exact ⟨_, rfl⟩
      obtain ⟨b9, hrc⟩ := hrc
      rw [hrc, bind_ok]
      exact ⟨_, _, rfl⟩
    · simp only [hu, ↓reduceIte]; exact ⟨self8, false, rfl⟩
  obtain ⟨self9, more_text, hs10_eq⟩ := hstep10
  rw [hs10_eq, bind_ok]
  simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only [uncurry_apply_pair]
  have hf_ex : ∃ f b8, (match self9.incarnation.send.fin with
      | conn.Fin.None => ok (conn.Fin.None, true)
      | conn.Fin.Queued => ok (conn.Fin.Queued, false)
      | conn.Fin.Sent _ => ok (self9.incarnation.send.fin, false)) = ok (f, b8) := by
    cases self9.incarnation.send.fin <;> exact ⟨_, _, rfl⟩
  obtain ⟨f, b8, hf_ex⟩ := hf_ex
  have hr9_ex : ∃ r9 b9, (conn.Resend.rec (ok (conn.Resend.No, true))
      (ok (conn.Resend.First, false)) (ok (conn.Resend.Lost, false))
      self9.incarnation.resend) = ok (r9, b9) := by
    cases self9.incarnation.resend <;> exact ⟨_, _, rfl⟩
  obtain ⟨r9, b9, hr9_ex⟩ := hr9_ex
  have hka1_ex : ∃ ka1 b10, (match self9.incarnation.keep_alive_owed with
      | conn.KeepAlive.No => ok (conn.KeepAlive.No, false)
      | conn.KeepAlive.Owed => ok (conn.KeepAlive.Owed, true)) = ok (ka1, b10) := by
    cases self9.incarnation.keep_alive_owed <;> exact ⟨_, _, rfl⟩
  obtain ⟨ka1, b10, hka1_ex⟩ := hka1_ex
  have hr10_ex : ∃ r10 b11, (match self9.reset with
      | conn.Reset.None => ok (conn.Reset.None, true)
      | conn.Reset.Owed _ _ _ _ _ _ _ => ok (self9.reset, false)) = ok (r10, b11) := by
    cases self9.reset <;> exact ⟨_, _, rfl⟩
  obtain ⟨r10, b11, hr10_ex⟩ := hr10_ex
  rw [hf_ex, bind_ok]
  simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only [uncurry_apply_pair]
  rw [hr9_ex, bind_ok]
  simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only [uncurry_apply_pair]
  rw [hka1_ex, bind_ok]
  simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only [uncurry_apply_pair]
  rw [hr10_ex, bind_ok]
  simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only [uncurry_apply_pair]
  split <;> exact ⟨_, rfl⟩

private theorem sent_rearm_total
    (mem : memory.Memory M Bf Rn Rw Ow) (row : conn.Conn Bf Rn) (b : output.Built)
    (now : U64) (self1 : conn.Conn Bf Rn) (syn_fin : U8) (end1 : U64)
    (hiss_una : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val) :
    ∀ (self5 self5a : conn.Conn Bf Rn) (tc2a : Bool) (rto : U64),
    ColdMaskSound self5 →
    HasFourTuple self5a.incarnation.state →
    self5a.incarnation.send.iss = row.incarnation.send.iss →
    self5a.incarnation.send.una = row.incarnation.send.una →
    self5a.incarnation.idle = row.incarnation.idle →
    self5a.incarnation.agreed = row.incarnation.agreed →
    (b.plan.text = 0#u64 → self5a = self5) →
    ∃ (after : conn.Conn Bf Rn), (do
      let (s1, b2, i4, r1, ka, i5, i6, b3, i7, i8, i9, e, i10, i11, a, i12, i13,
        i14, i15, i16, i17, s2, r2, c, t, minRtt, tc_v, o, i18, i19, a1, b4, i20, i21, lka, i22, i23,
        i24, o1, rl, kr, cl, es, sc, rc, c1, ica, rexA, s3, b5, b6, i25, b7, r3, i26, r4,
        rs, r5, r6, r7, r8, timer_changed1) ← do
        let (i49, s7, rl2, es2, b14) ←
          if (end1 != b.plan.seq) &&
              ((self5.incarnation.timers.retransmit = seq.FAR) ||
               (row.incarnation.send.max = self5.incarnation.send.una)) then do
            let (fh, first_deferred) ←
              match self5a.incarnation.retrans.first_handoff with
              | conn.FirstHandoff.None => ok (conn.FirstHandoff.None, false)
              | conn.FirstHandoff.Deferred => ok (conn.FirstHandoff.Deferred, true)
            let wireSince ←
              if row.incarnation.send.max = self5a.incarnation.send.una then
                if end1 > row.incarnation.send.max then ok now else ok self5a.incarnation.retrans.una_since
              else ok self5a.incarnation.retrans.una_since
            let (i50, i51, fh1, b15, es3) ←
              if first_deferred then do
                let fh2 : conn.FirstHandoff ← if end1 > row.incarnation.send.max
                  then ok conn.FirstHandoff.None else ok fh
                ok (self5a.incarnation.retrans.retry_since, self5a.incarnation.retrans.retransmissions,
                  fh2, self5a.incarnation.retrans.r1_advised, self5a.incarnation.ecn)
              else do
                let (i52, i53, b16) ←
                  if ((self5a.incarnation.timers.retransmit = seq.FAR) ||
                    self5a.incarnation.ecn.timer_hold) &&
                    (row.incarnation.send.max = self5a.incarnation.send.una)
                  then ok (now, 0#u8, false)
                  else ok (self5a.incarnation.retrans.retry_since, self5a.incarnation.retrans.retransmissions,
                    self5a.incarnation.retrans.r1_advised)
                ok (i52, i53, fh, b16, self5a.incarnation.ecn)
            let (es4, at1) ← if first_deferred then do
                let i52 : U64 ← if es3.timer_hold then ok self5a.incarnation.timers.retransmit
                  else ok (core.num.U64.saturating_add now rto)
                ok (es3, i52)
              else ok (es3, core.num.U64.saturating_add now rto)
            let (i52, b16) ← if ((self5a.incarnation.timers.retransmit = seq.FAR) && (¬ es4.timer_hold)) ||
                (at1 > self5a.incarnation.timers.retransmit) then ok (at1, true)
              else ok (self5a.incarnation.timers.retransmit, tc2a)
            ok (i52, self5a.incarnation.send,
              { self5a.incarnation.retrans with
                una_since := wireSince, retry_since := i50,
                retransmissions := i51,
                first_handoff := fh1,
                r1_advised := b15 }, es4, b16)
          else do
            let (i50, b16) ←
              if ((end1 != b.plan.seq) && (b.plan.seq = self5.incarnation.send.una)) &&
                (b.plan.seq < row.incarnation.send.max)
              then
                if core.num.U64.saturating_add now rto > self5a.incarnation.timers.retransmit
                then ok (core.num.U64.saturating_add now rto, true)
                else ok (self5a.incarnation.timers.retransmit, tc2a)
              else ok (self5a.incarnation.timers.retransmit, tc2a)
            ok (i50, self5a.incarnation.send, self5a.incarnation.retrans, self5a.incarnation.ecn, b16)
        ok (self5a.incarnation.state, self5a.incarnation.ack_owed,
          self5a.incarnation.idle, self5a.incarnation.resend,
          self5a.incarnation.keep_alive_owed, self5a.incarnation.ts_recent,
          self5a.incarnation.cold_mask, self5a.incarnation.has_rx_ack_window,
          self5a.incarnation.last_rx_ack_window, self5a.incarnation.last_ack_sent,
          self5a.incarnation.last_send, self5a.incarnation.ends,
          self5a.incarnation.tx_base_sum, self5a.incarnation.tx_max_len,
          self5a.incarnation.agreed, i49,
          self5a.incarnation.timers.persist, self5a.incarnation.timers.time_wait,
          self5a.incarnation.timers.ack, self5a.incarnation.timers.idle,
          self5a.incarnation.timers.wake, s7,
          self5a.incarnation.recv, self5a.incarnation.congestion,
          self5a.incarnation.rtt, self5a.incarnation.min_rtt_sample, self5a.incarnation.rtt_config,
          self5a.incarnation.opened, self5a.incarnation.isn,
          self5a.incarnation.probes_unanswered, self5a.incarnation.probe_answered, self5a.incarnation.tw_at_far,
          self5a.incarnation.last_heard, self5a.incarnation.keep_alive_from,
          self5a.incarnation.last_keep_alive,
          self5a.incarnation.outstanding_since, self5a.incarnation.keep_alive_at,
          self5a.incarnation.user_timeout_at, self5a.incarnation.soft_error,
          rl2, self5a.incarnation.karn, self5a.incarnation.challenge,
          es2, self5a.incarnation.send_cold,
          self5a.incarnation.recv_cold, self5a.incarnation.cc,
          self5a.incarnation.isn_chosen_at, self5a.recovery_exit, self5a.settings,
          self5a.owes, self5a.changed, self5a.now, self5a.bound, self5a.reset,
          self5a.generation, self5a.reports, self5a.reopen, self5a.sacked,
          self5a.send_buffer, self5a.recv_buffer, self5a.early, b14)
      let self6 : conn.Conn Bf Rn ←
        if syn_fin != 0#u8 then
          if b.plan.text = 0#u64 then
            if (i6 &&& conn.COLD_TX != 0#u8) = true then
              output.Conn.sent_cold mem.coreconvertAsRefSelf_BufferSliceU8Inst
                mem.coreconvertAsMutSelf_BufferSliceU8Inst
                mem.coreconvertAsRefSelf_RunsSliceRunInst
                mem.coreconvertAsMutSelf_RunsSliceRunInst
                {
                  incarnation := {
                    state := s1, ack_owed := b2, idle := i4, resend := r1,
                    keep_alive_owed := ka, ts_recent := i5, cold_mask := i6,
                    has_rx_ack_window := b3, last_rx_ack_window := i7,
                    last_ack_sent := i8, last_send := i9, ends := e,
                    tx_base_sum := i10, tx_max_len := i11, agreed := a,
                    timers := {
                      retransmit := i12, persist := i13,
                      time_wait := i14, ack := i15, idle := i16, wake := i17
                    },
                    send := s2, recv := r2, congestion := c, rtt := t,
                    min_rtt_sample := minRtt,
                    rtt_config := tc_v, opened := o, isn := i18,
                    probes_unanswered := i19, probe_answered := a1,
                    last_heard := i20, keep_alive_from := i21, last_keep_alive := lka,
                    outstanding_since := i22, keep_alive_at := i23,
                    user_timeout_at := i24, soft_error := o1, retrans := rl,
                    karn := kr, challenge := cl, ecn := es, send_cold := sc,
                    recv_cold := rc, cc := c1, tw_at_far := b4, isn_chosen_at := ica
                  },
                  recovery_exit := rexA,
                  settings := s3, owes := b5, changed := b6, now := i25,
                  bound := b7, reset := r3, generation := i26, reports := r4,
                  reopen := rs, sacked := r5, send_buffer := r6,
                  recv_buffer := r7, early := r8
                }
                b.plan row.incarnation.send.max end1 now
            else
              ok ({
                  incarnation := {
                    state := s1, ack_owed := b2, idle := i4, resend := r1,
                    keep_alive_owed := ka, ts_recent := i5, cold_mask := i6,
                    has_rx_ack_window := b3, last_rx_ack_window := i7,
                    last_ack_sent := i8, last_send := i9, ends := e,
                    tx_base_sum := i10, tx_max_len := i11, agreed := a,
                    timers := {
                      retransmit := i12, persist := i13,
                      time_wait := i14, ack := i15, idle := i16, wake := i17
                    },
                    send := s2, recv := r2, congestion := c, rtt := t,
                    min_rtt_sample := minRtt,
                    rtt_config := tc_v, opened := o, isn := i18,
                    probes_unanswered := i19, probe_answered := a1,
                    last_heard := i20, keep_alive_from := i21, last_keep_alive := lka,
                    outstanding_since := i22, keep_alive_at := i23,
                    user_timeout_at := i24, soft_error := o1, retrans := rl,
                    karn := kr, challenge := cl, ecn := es, send_cold := sc,
                    recv_cold := rc, cc := c1, tw_at_far := b4, isn_chosen_at := ica
                  },
                  recovery_exit := rexA,
                  settings := s3, owes := b5, changed := b6, now := i25,
                  bound := b7, reset := r3, generation := i26, reports := r4,
                  reopen := rs, sacked := r5, send_buffer := r6,
                  recv_buffer := r7, early := r8
                } : conn.Conn Bf Rn)
          else
            ok ({
                incarnation := {
                  state := s1, ack_owed := b2, idle := i4, resend := r1,
                  keep_alive_owed := ka, ts_recent := i5, cold_mask := i6,
                  has_rx_ack_window := b3, last_rx_ack_window := i7,
                  last_ack_sent := i8, last_send := i9, ends := e,
                  tx_base_sum := i10, tx_max_len := i11, agreed := a,
                  timers := {
                    retransmit := i12, persist := i13,
                    time_wait := i14, ack := i15, idle := i16, wake := i17
                  },
                  send := s2, recv := r2, congestion := c, rtt := t,
                  min_rtt_sample := minRtt,
                  rtt_config := tc_v, opened := o, isn := i18,
                  probes_unanswered := i19, probe_answered := a1,
                  last_heard := i20, keep_alive_from := i21, last_keep_alive := lka,
                  outstanding_since := i22, keep_alive_at := i23,
                  user_timeout_at := i24, soft_error := o1, retrans := rl,
                  karn := kr, challenge := cl, ecn := es, send_cold := sc,
                  recv_cold := rc, cc := c1, tw_at_far := b4, isn_chosen_at := ica
                },
                recovery_exit := rexA,
                settings := s3, owes := b5, changed := b6, now := i25,
                bound := b7, reset := r3, generation := i26, reports := r4,
                reopen := rs, sacked := r5, send_buffer := r6,
                recv_buffer := r7, early := r8
              } : conn.Conn Bf Rn)
        else
          ok ({
              incarnation := {
                state := s1, ack_owed := b2, idle := i4, resend := r1,
                keep_alive_owed := ka, ts_recent := i5, cold_mask := i6,
                has_rx_ack_window := b3, last_rx_ack_window := i7,
                last_ack_sent := i8, last_send := i9, ends := e,
                tx_base_sum := i10, tx_max_len := i11, agreed := a,
                timers := {
                  retransmit := i12, persist := i13,
                  time_wait := i14, ack := i15, idle := i16, wake := i17
                },
                send := s2, recv := r2, congestion := c, rtt := t,
                min_rtt_sample := minRtt,
                rtt_config := tc_v, opened := o, isn := i18,
                probes_unanswered := i19, probe_answered := a1,
                last_heard := i20, keep_alive_from := i21, last_keep_alive := lka,
                outstanding_since := i22, keep_alive_at := i23,
                user_timeout_at := i24, soft_error := o1, retrans := rl,
                karn := kr, challenge := cl, ecn := es, send_cold := sc,
                recv_cold := rc, cc := c1, tw_at_far := b4, isn_chosen_at := ica
              },
              recovery_exit := rexA,
              settings := s3, owes := b5, changed := b6, now := i25,
              bound := b7, reset := r3, generation := i26, reports := r4,
              reopen := rs, sacked := r5, send_buffer := r6,
              recv_buffer := r7, early := r8
            } : conn.Conn Bf Rn)
      let unsent : U64 ← conn.Conn.unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst self6
      let (i27, timer_changed2) ←
        if (unsent = 0#u64) || (self6.incarnation.send.max != self6.incarnation.send.una) then
          if self6.incarnation.timers.persist != seq.FAR then ok (seq.FAR, true)
          else ok (self6.incarnation.timers.persist, timer_changed1)
        else
          if self6.incarnation.timers.persist = seq.FAR then do
            let i28 : U64 ← output.Conn.persist_ms mem.coreconvertAsRefSelf_BufferSliceU8Inst
              mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst
              mem.coreconvertAsMutSelf_RunsSliceRunInst self6
            ok (core.num.U64.saturating_add now i28, true)
          else ok (self6.incarnation.timers.persist, timer_changed1)
      let self7 : conn.Conn Bf Rn ←
        if (match self1.incarnation.idle with | conn.Idle.Off => false | conn.Idle.On => true) = true then
          alive.Conn.arm_idle mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst
            { self6 with incarnation := { self6.incarnation with
              timers := { self6.incarnation.timers with persist := i27 } } }
        else
          ok { self6 with incarnation := { self6.incarnation with
            timers := { self6.incarnation.timers with persist := i27 } } }
      let self8 : conn.Conn Bf Rn ←
        if timer_changed2 then do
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
      let (r9, b9) ← @conn.Resend.rec
        (fun _ => Result (conn.Resend × Bool)) (ok (conn.Resend.No, true))
        (ok (conn.Resend.First, false)) (ok (conn.Resend.Lost, false))
        self9.incarnation.resend
      let (ka1, b10) ← match self9.incarnation.keep_alive_owed with
        | conn.KeepAlive.No => ok (conn.KeepAlive.No, false)
        | conn.KeepAlive.Owed => ok (conn.KeepAlive.Owed, true)
      let (r10, b11) ← match self9.reset with
        | conn.Reset.None => ok (conn.Reset.None, true)
        | conn.Reset.Owed _ _ _ _ _ _ _ => ok (self9.reset, false)
      if ((((((¬ self9.incarnation.ack_owed) && (¬ more_text)) && b8) && b9) &&
        (¬ b10)) && b11) && (self9.incarnation.send.next != self9.incarnation.send.iss) then
        ok { self9 with
          incarnation := { self9.incarnation with
            resend := r9, keep_alive_owed := ka1,
            send := { self9.incarnation.send with fin := f } },
          owes := false, reset := r10 }
      else
        ok { self9 with
          incarnation := { self9.incarnation with
            resend := r9, keep_alive_owed := ka1,
            send := { self9.incarnation.send with fin := f } },
          reset := r10 }) = ok after := by
  let htail := sent_tail_total mem row b now self1 syn_fin end1 hiss_una
  intro self5 self5a tc2a rto hcold5 h5a_ft h5a_iss h5a_una h5a_id h5a_ag h5a_zero
  by_cases hrearm : ((end1 != b.plan.seq) && ((self5.incarnation.timers.retransmit = seq.FAR) ||
      (row.incarnation.send.max = self5.incarnation.send.una))) = true
  · simp only [hrearm, ↓reduceIte]
    have hfh_ex : ∃ fh fd, (match self5a.incarnation.retrans.first_handoff with
        | conn.FirstHandoff.None => ok (conn.FirstHandoff.None, false)
        | conn.FirstHandoff.Deferred => ok (conn.FirstHandoff.Deferred, true)) = ok (fh, fd) := by
      cases self5a.incarnation.retrans.first_handoff <;> exact ⟨_, _, rfl⟩
    obtain ⟨fh, fd, hfh_ex⟩ := hfh_ex
    simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only
      [hfh_ex, bind_ok, uncurry_apply_pair]
    let wireSince : U64 :=
      if row.incarnation.send.max = self5a.incarnation.send.una then
        if end1 > row.incarnation.send.max then now else self5a.incarnation.retrans.una_since
      else self5a.incarnation.retrans.una_since
    have wireRun : (if row.incarnation.send.max = self5a.incarnation.send.una then
        if end1 > row.incarnation.send.max then ok now else ok self5a.incarnation.retrans.una_since
      else ok self5a.incarnation.retrans.una_since) = ok wireSince := by
      dsimp only [wireSince]
      split
      · split <;> rfl
      · rfl
    simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only [wireRun, bind_ok]
    have hm1_ex : ∃ i50 i51 fh1 b15 es3, (if fd then do
          let fh2 ← if end1 > row.incarnation.send.max
            then ok conn.FirstHandoff.None else ok fh
          ok (self5a.incarnation.retrans.retry_since, self5a.incarnation.retrans.retransmissions,
            fh2, self5a.incarnation.retrans.r1_advised, self5a.incarnation.ecn)
        else do
          let (i52, i53, b16) ← if ((self5a.incarnation.timers.retransmit = seq.FAR) ||
              self5a.incarnation.ecn.timer_hold) &&
              (row.incarnation.send.max = self5a.incarnation.send.una)
            then ok (now, 0#u8, false)
            else ok (self5a.incarnation.retrans.retry_since, self5a.incarnation.retrans.retransmissions,
              self5a.incarnation.retrans.r1_advised)
          ok (i52, i53, fh, b16, self5a.incarnation.ecn)) = ok (i50, i51, fh1, b15, es3) ∧
        (b15 = true → self5a.incarnation.retrans.r1_advised = true) ∧
        es3 = self5a.incarnation.ecn := by
      cases fd
      · simp only [Bool.false_eq_true, ↓reduceIte]
        split <;> simp only [bind_ok, uncurry_apply_pair]
        · exact ⟨_, _, _, _, _, rfl, (fun h => by cases h), rfl⟩
        · exact ⟨_, _, _, _, _, rfl, id, rfl⟩
      · simp only [↓reduceIte]
        split <;> simp only [bind_ok, uncurry_apply_pair] <;> exact ⟨_, _, _, _, _, rfl, id, rfl⟩
    obtain ⟨i50, i51, fh1, b15, es3, hm1_eq, hb15, hes3⟩ := hm1_ex
    simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only
      [hm1_eq, bind_ok, uncurry_apply_pair]
    have hm2_ex : ∃ es4 at1, (if fd then do
          let i52 ← if es3.timer_hold then ok self5a.incarnation.timers.retransmit
            else ok (core.num.U64.saturating_add now rto)
          ok (es3, i52)
        else ok (es3, core.num.U64.saturating_add now rto)) = ok (es4, at1) ∧
        es4 = self5a.incarnation.ecn := by
      cases fd
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨es3, _, rfl, hes3⟩
      · simp only [↓reduceIte]; split <;> simp only [bind_ok] <;> exact ⟨es3, _, rfl, hes3⟩
    obtain ⟨es4, at1, hm2_eq, hes4⟩ := hm2_ex
    simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only
      [hm2_eq, bind_ok, uncurry_apply_pair]
    have hm3_ex : ∃ i52 b16, (if ((self5a.incarnation.timers.retransmit = seq.FAR) && (¬ es4.timer_hold)) ||
        (at1 > self5a.incarnation.timers.retransmit) then ok (at1, true)
        else ok (self5a.incarnation.timers.retransmit, tc2a)) = ok (i52, b16) := by
      split <;> exact ⟨_, _, rfl⟩
    obtain ⟨i52, b16, hm3_eq⟩ := hm3_ex
    simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only
      [hm3_eq, bind_ok, uncurry_apply_pair]
    have h5b_ex : ∃ (self5b : conn.Conn Bf Rn),
        (self5a.incarnation.state, self5a.incarnation.ack_owed,
          self5a.incarnation.idle, self5a.incarnation.resend,
          self5a.incarnation.keep_alive_owed, self5a.incarnation.ts_recent,
          self5a.incarnation.cold_mask, self5a.incarnation.has_rx_ack_window,
          self5a.incarnation.last_rx_ack_window, self5a.incarnation.last_ack_sent,
          self5a.incarnation.last_send, self5a.incarnation.ends,
          self5a.incarnation.tx_base_sum, self5a.incarnation.tx_max_len,
          self5a.incarnation.agreed, i52,
          self5a.incarnation.timers.persist, self5a.incarnation.timers.time_wait,
          self5a.incarnation.timers.ack, self5a.incarnation.timers.idle,
          self5a.incarnation.timers.wake, self5a.incarnation.send,
          self5a.incarnation.recv, self5a.incarnation.congestion,
          self5a.incarnation.rtt, self5a.incarnation.min_rtt_sample, self5a.incarnation.rtt_config,
          self5a.incarnation.opened, self5a.incarnation.isn,
          self5a.incarnation.probes_unanswered, self5a.incarnation.probe_answered, self5a.incarnation.tw_at_far,
          self5a.incarnation.last_heard, self5a.incarnation.keep_alive_from,
          self5a.incarnation.last_keep_alive,
          self5a.incarnation.outstanding_since, self5a.incarnation.keep_alive_at,
          self5a.incarnation.user_timeout_at, self5a.incarnation.soft_error,
          { self5a.incarnation.retrans with
            una_since := wireSince, retry_since := i50, retransmissions := i51,
            first_handoff := fh1, r1_advised := b15 },
          self5a.incarnation.karn, self5a.incarnation.challenge,
          es4, self5a.incarnation.send_cold,
          self5a.incarnation.recv_cold, self5a.incarnation.cc,
          self5a.incarnation.isn_chosen_at, self5a.recovery_exit, self5a.settings,
          self5a.owes, self5a.changed, self5a.now, self5a.bound, self5a.reset,
          self5a.generation, self5a.reports, self5a.reopen, self5a.sacked,
          self5a.send_buffer, self5a.recv_buffer, self5a.early, b16) =
        (self5b.incarnation.state, self5b.incarnation.ack_owed,
          self5b.incarnation.idle, self5b.incarnation.resend,
          self5b.incarnation.keep_alive_owed, self5b.incarnation.ts_recent,
          self5b.incarnation.cold_mask, self5b.incarnation.has_rx_ack_window,
          self5b.incarnation.last_rx_ack_window, self5b.incarnation.last_ack_sent,
          self5b.incarnation.last_send, self5b.incarnation.ends,
          self5b.incarnation.tx_base_sum, self5b.incarnation.tx_max_len,
          self5b.incarnation.agreed, self5b.incarnation.timers.retransmit,
          self5b.incarnation.timers.persist, self5b.incarnation.timers.time_wait,
          self5b.incarnation.timers.ack, self5b.incarnation.timers.idle,
          self5b.incarnation.timers.wake, self5b.incarnation.send,
          self5b.incarnation.recv, self5b.incarnation.congestion,
          self5b.incarnation.rtt, self5b.incarnation.min_rtt_sample, self5b.incarnation.rtt_config,
          self5b.incarnation.opened, self5b.incarnation.isn,
          self5b.incarnation.probes_unanswered, self5b.incarnation.probe_answered, self5b.incarnation.tw_at_far,
          self5b.incarnation.last_heard, self5b.incarnation.keep_alive_from,
          self5b.incarnation.last_keep_alive,
          self5b.incarnation.outstanding_since, self5b.incarnation.keep_alive_at,
          self5b.incarnation.user_timeout_at, self5b.incarnation.soft_error,
          self5b.incarnation.retrans, self5b.incarnation.karn,
          self5b.incarnation.challenge, self5b.incarnation.ecn,
          self5b.incarnation.send_cold, self5b.incarnation.recv_cold,
          self5b.incarnation.cc, self5b.incarnation.isn_chosen_at, self5b.recovery_exit, self5b.settings,
          self5b.owes, self5b.changed, self5b.now, self5b.bound, self5b.reset,
          self5b.generation, self5b.reports, self5b.reopen, self5b.sacked,
          self5b.send_buffer, self5b.recv_buffer, self5b.early, b16) ∧
        HasFourTuple self5b.incarnation.state ∧
        self5b.incarnation.send.iss = row.incarnation.send.iss ∧
        self5b.incarnation.send.una = row.incarnation.send.una ∧
        self5b.incarnation.idle = row.incarnation.idle ∧
        self5b.incarnation.agreed = row.incarnation.agreed ∧
        (b.plan.text = 0#u64 → ColdMaskSound self5b) := by
      refine ⟨{ self5a with incarnation := { self5a.incarnation with
          timers := { self5a.incarnation.timers with retransmit := i52 },
          retrans := { self5a.incarnation.retrans with
            una_since := wireSince, retry_since := i50, retransmissions := i51,
            first_handoff := fh1, r1_advised := b15 },
          ecn := es4 } }, rfl, h5a_ft, h5a_iss, h5a_una, h5a_id, h5a_ag, fun h0 => ?_⟩
      have h5a_eq5 : self5a = self5 := h5a_zero h0
      apply coldMaskSound_of hcold5 (by simp [h5a_eq5])
      · unfold coldTx; simp [h5a_eq5, hes4]
      · intro hrx
        unfold coldRx at hrx ⊢
        simp only [h5a_eq5, hes4, Bool.or_eq_true] at hrx ⊢
        rcases hrx with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h5a_eq5 ▸ hb15 h)))))
        · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
    obtain ⟨self5b, h5b_tup, h5b_ft, h5b_iss, h5b_una, h5b_id, h5b_ag, h5b_cm⟩ := h5b_ex
    have h5b_conn :
        ({
          incarnation := {
            state := self5a.incarnation.state, ack_owed := self5a.incarnation.ack_owed,
            idle := self5a.incarnation.idle, resend := self5a.incarnation.resend,
            keep_alive_owed := self5a.incarnation.keep_alive_owed,
            ts_recent := self5a.incarnation.ts_recent, cold_mask := self5a.incarnation.cold_mask,
            has_rx_ack_window := self5a.incarnation.has_rx_ack_window,
            last_rx_ack_window := self5a.incarnation.last_rx_ack_window,
            last_ack_sent := self5a.incarnation.last_ack_sent,
            last_send := self5a.incarnation.last_send, ends := self5a.incarnation.ends,
            tx_base_sum := self5a.incarnation.tx_base_sum,
            tx_max_len := self5a.incarnation.tx_max_len, agreed := self5a.incarnation.agreed,
            timers := {
              retransmit := i52, persist := self5a.incarnation.timers.persist,
              time_wait := self5a.incarnation.timers.time_wait,
              ack := self5a.incarnation.timers.ack, idle := self5a.incarnation.timers.idle,
              wake := self5a.incarnation.timers.wake },
            send := self5a.incarnation.send, recv := self5a.incarnation.recv,
            congestion := self5a.incarnation.congestion, rtt := self5a.incarnation.rtt,
            min_rtt_sample := self5a.incarnation.min_rtt_sample,
            rtt_config := self5a.incarnation.rtt_config, opened := self5a.incarnation.opened,
            isn := self5a.incarnation.isn,
            probes_unanswered := self5a.incarnation.probes_unanswered,
            probe_answered := self5a.incarnation.probe_answered,
            last_heard := self5a.incarnation.last_heard,
            keep_alive_from := self5a.incarnation.keep_alive_from,
            last_keep_alive := self5a.incarnation.last_keep_alive,
            outstanding_since := self5a.incarnation.outstanding_since,
            keep_alive_at := self5a.incarnation.keep_alive_at,
            user_timeout_at := self5a.incarnation.user_timeout_at,
            soft_error := self5a.incarnation.soft_error,
            retrans := {
              r2_syn_ms := self5a.incarnation.retrans.r2_syn_ms, una_since := wireSince, retry_since := i50,
              probe_since := self5a.incarnation.retrans.probe_since, retransmissions := i51,
              first_handoff := fh1, r1_advised := b15,
              probe_seen := self5a.incarnation.retrans.probe_seen,
              probe_at := self5a.incarnation.retrans.probe_at,
              negative_advice_owed := self5a.incarnation.retrans.negative_advice_owed },
            karn := self5a.incarnation.karn, challenge := self5a.incarnation.challenge,
            ecn := es4, send_cold := self5a.incarnation.send_cold,
            recv_cold := self5a.incarnation.recv_cold, cc := self5a.incarnation.cc,
            tw_at_far := self5a.incarnation.tw_at_far,
            isn_chosen_at := self5a.incarnation.isn_chosen_at },
          recovery_exit := self5a.recovery_exit,
          settings := self5a.settings, owes := self5a.owes, changed := self5a.changed,
          now := self5a.now, bound := self5a.bound, reset := self5a.reset,
          generation := self5a.generation, reports := self5a.reports, reopen := self5a.reopen,
          sacked := self5a.sacked, send_buffer := self5a.send_buffer,
          recv_buffer := self5a.recv_buffer, early := self5a.early } : conn.Conn Bf Rn) = self5b :=
      (congrArg (fun (s1, b2, i4, r1, ka, i5, i6, b3, i7, i8, i9, e, i10, i11, a,
          i12, i13, i14, i15, i16, i17, s2, r2, c, t, minRtt, tc_v, o, i18, i19, a1, b4,
          i20, i21, lka, i22, i23, i24, o1, rl, kr, cl, es, sc, rc, c1, ica, rexA,
          s3, b5, b6, i25, b7, r3, i26, r4, rs, r5, r6, r7, r8, _b) =>
        ({
          incarnation := {
            state := s1, ack_owed := b2, idle := i4, resend := r1, keep_alive_owed := ka,
            ts_recent := i5, cold_mask := i6, has_rx_ack_window := b3,
            last_rx_ack_window := i7, last_ack_sent := i8, last_send := i9, ends := e,
            tx_base_sum := i10, tx_max_len := i11, agreed := a,
            timers := { retransmit := i12, persist := i13, time_wait := i14, ack := i15, idle := i16, wake := i17 },
            send := s2, recv := r2, congestion := c, rtt := t, min_rtt_sample := minRtt, rtt_config := tc_v, opened := o,
            isn := i18, probes_unanswered := i19, probe_answered := a1, last_heard := i20,
            keep_alive_from := i21, last_keep_alive := lka, outstanding_since := i22, keep_alive_at := i23,
            user_timeout_at := i24, soft_error := o1, retrans := rl, karn := kr, challenge := cl,
            ecn := es, send_cold := sc, recv_cold := rc, cc := c1, tw_at_far := b4, isn_chosen_at := ica },
          recovery_exit := rexA,
          settings := s3, owes := b5, changed := b6, now := i25, bound := b7, reset := r3,
          generation := i26, reports := r4, reopen := rs, sacked := r5, send_buffer := r6,
          recv_buffer := r7, early := r8 } : conn.Conn Bf Rn)) h5b_tup).trans (conn_mk_eta self5b)
    have h5b_cm_eq : self5a.incarnation.cold_mask = self5b.incarnation.cold_mask :=
      congrArg (fun p => p.2.2.2.2.2.2.1) h5b_tup
    rw [h5b_conn, h5b_cm_eq]
    exact htail self5b b16 h5b_ft h5b_iss h5b_una h5b_id h5b_ag h5b_cm
  · simp only [hrearm, Bool.false_eq_true, ↓reduceIte]
    -- no first rearm: the fast-retransmit rearm (N14) may move only the retransmit deadline
    have hm4_ex : ∃ i50 b16, (if ((end1 != b.plan.seq) && (b.plan.seq = self5.incarnation.send.una)) &&
          (b.plan.seq < row.incarnation.send.max)
        then
          if core.num.U64.saturating_add now rto > self5a.incarnation.timers.retransmit
          then ok (core.num.U64.saturating_add now rto, true)
          else ok (self5a.incarnation.timers.retransmit, tc2a)
        else ok (self5a.incarnation.timers.retransmit, tc2a)) = ok (i50, b16) := by
      split
      · split <;> exact ⟨_, _, rfl⟩
      · exact ⟨_, _, rfl⟩
    obtain ⟨i50, b16, hm4_eq⟩ := hm4_ex
    simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only
      [hm4_eq, bind_ok, uncurry_apply_pair]
    exact htail { self5a with incarnation := { self5a.incarnation with
        timers := { self5a.incarnation.timers with retransmit := i50 } } } b16
      h5a_ft h5a_iss h5a_una h5a_id h5a_ag
      (fun h0 => coldMaskSound_of (by rw [← h5a_zero h0] at hcold5; exact hcold5) rfl rfl id)

private theorem sent_step1_total
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (row : conn.Conn Bf Rn) (b : output.Built)
    (hsack : TcpLayerSackInv.SackBoardInv (runsLaw laws) row)
    (huna_max : row.incarnation.send.una.val ≤ row.incarnation.send.max.val)
    (hmax_lt : row.incarnation.send.max.val < seq.LIMIT.val)
    (hmss : row.incarnation.congestion.mss.val ≤ 65535)
    (hspan : row.incarnation.send.max.val - row.incarnation.send.una.val ≤ 1073741826)
    (hp_add_le : b.plan.seq.val + b.plan.text.val + 2 ≤ U64.max)
    (br_b : Bool)
    (hbr_b_eq : br_b = (match row.incarnation.resend with | .No => true | _ => false)) :
    ∃ self1,
    (if br_b then ok (row, b.plan)
    else do
      let c ← if b.plan.text > 0#u64 then
          output.Conn.resent mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst row
            b.plan.seq b.plan.text row.incarnation.send.max
        else do
          let b1 ← output.Conn.resend_waits mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst row b.plan
          if b1 then ok row
          else (output.Conn.resent mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst row
            b.plan.seq b.plan.text row.incarnation.send.max)
      ok (c, b.plan)) = ok (self1, b.plan) ∧
    self1.incarnation.state = row.incarnation.state ∧
    self1.incarnation.send = row.incarnation.send ∧
    self1.incarnation.agreed = row.incarnation.agreed ∧
    self1.incarnation.congestion.mss = row.incarnation.congestion.mss ∧
    self1.incarnation.congestion.recovery = row.incarnation.congestion.recovery ∧
    self1.incarnation.rtt = row.incarnation.rtt ∧
    self1.incarnation.recv = row.incarnation.recv ∧
    self1.incarnation.cold_mask = row.incarnation.cold_mask ∧
    self1.settings = row.settings ∧
    self1.incarnation.idle = row.incarnation.idle ∧
    self1.incarnation.last_send = row.incarnation.last_send ∧
    self1.incarnation.timers = row.incarnation.timers ∧
    self1.incarnation.retrans = row.incarnation.retrans ∧
    self1.incarnation.ecn = row.incarnation.ecn ∧
    self1.incarnation.send_cold.urgent_active = row.incarnation.send_cold.urgent_active ∧
    self1.incarnation.send_cold.prev_loss_end = row.incarnation.send_cold.prev_loss_end ∧
    self1.incarnation.recv_cold = row.incarnation.recv_cold ∧
    self1.send_buffer = row.send_buffer ∧
    self1.recv_buffer = row.recv_buffer ∧
    self1.early = row.early ∧
    self1.sacked = row.sacked ∧
    self1.reopen = row.reopen ∧
    self1.now = row.now := by
  let bR := mem.coreconvertAsRefSelf_BufferSliceU8Inst
  let bM := mem.coreconvertAsMutSelf_BufferSliceU8Inst
  let eR := mem.coreconvertAsRefSelf_RunsSliceRunInst
  let eM := mem.coreconvertAsMutSelf_RunsSliceRunInst
  have hlim_lt : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  have hu64max : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
  cases hres : row.incarnation.resend
  · have hbr_t : br_b = true := by rw [hbr_b_eq, hres]
    simp only [hbr_t, ↓reduceIte]
    refine ⟨row, rfl, ?_⟩; repeat (first | exact rfl | constructor)
  all_goals
    have hbr_f : br_b = false := by rw [hbr_b_eq, hres]
    simp only [hbr_f, Bool.false_eq_true, ↓reduceIte]
    by_cases htxt : b.plan.text > 0#u64
    · obtain ⟨c1, hc1, h1, h2, h3, _, _, h6, h7, h8, h9, h10, h11, h12, h13, h14, _, _, _, _, _, _,
        h21, h22, _, _, _, h26, h27, _, _, _, _, h32, h33, h34, h35, h36, _, h38, _, h40⟩ :=
        resent_total bR bM eR eM row b.plan.seq b.plan.text row.incarnation.send.max (fun _ => by omega)
      dsimp only [bR, bM, eR, eM] at hc1
      simp only [htxt, ↓reduceIte, hc1, bind_ok]
      exact ⟨c1, rfl, h1, h2, h3, h6, h7, h8, h9, h10, h11, h12, h13, h14, h21, h22, h26, h27,
        h32, h33, h34, h35, h36, h38, h40⟩
    · obtain ⟨b1, hb1⟩ := resend_waits_total hsack hmss hmax_lt huna_max hspan b.plan
      simp only [htxt, Bool.false_eq_true, ↓reduceIte, hb1, bind_ok]
      cases b1
      · obtain ⟨c1, hc1, h1, h2, h3, _, _, h6, h7, h8, h9, h10, h11, h12, h13, h14, _, _, _, _, _, _,
          h21, h22, _, _, _, h26, h27, _, _, _, _, h32, h33, h34, h35, h36, _, h38, _, h40⟩ :=
          resent_total bR bM eR eM row b.plan.seq b.plan.text row.incarnation.send.max (fun _ => by omega)
        dsimp only [bR, bM, eR, eM] at hc1
        simp only [Bool.false_eq_true, ↓reduceIte, hc1, bind_ok]
        exact ⟨c1, rfl, h1, h2, h3, h6, h7, h8, h9, h10, h11, h12, h13, h14, h21, h22, h26, h27,
          h32, h33, h34, h35, h36, h38, h40⟩
      · simp only [↓reduceIte, bind_ok]
        refine ⟨row, rfl, ?_⟩; repeat (first | exact rfl | constructor)

private theorem sent_step4_total {Bf Rn : Type}
    (bR : core.convert.AsRef Bf (Slice U8)) (bM : core.convert.AsMut Bf (Slice U8))
    (eR : core.convert.AsRef Rn (Slice assemble.Run)) (eM : core.convert.AsMut Rn (Slice assemble.Run))
    (row : conn.Conn Bf Rn) (b : output.Built) (now end1 : U64) (self3 : conn.Conn Bf Rn)
    (h3_rest :
      HasFourTuple self3.incarnation.state ∧
      self3.incarnation.send.iss = row.incarnation.send.iss ∧
      self3.incarnation.send.una = row.incarnation.send.una ∧
      self3.incarnation.send.next = row.incarnation.send.next ∧
      self3.incarnation.send.max = row.incarnation.send.max ∧
      self3.incarnation.send.window = row.incarnation.send.window ∧
      self3.incarnation.agreed = row.incarnation.agreed ∧
      self3.incarnation.congestion.mss = row.incarnation.congestion.mss ∧
      self3.incarnation.congestion.recovery = row.incarnation.congestion.recovery ∧
      self3.incarnation.rtt = row.incarnation.rtt ∧
      self3.incarnation.recv = row.incarnation.recv ∧
      self3.incarnation.cold_mask = row.incarnation.cold_mask ∧
      self3.settings = row.settings ∧
      self3.incarnation.idle = row.incarnation.idle ∧
      self3.incarnation.last_send = row.incarnation.last_send ∧
      self3.incarnation.timers = row.incarnation.timers ∧
      self3.incarnation.retrans = row.incarnation.retrans ∧
      self3.incarnation.ecn = row.incarnation.ecn ∧
      self3.incarnation.send_cold.urgent_active = row.incarnation.send_cold.urgent_active ∧
      self3.incarnation.send_cold.prev_loss_end = row.incarnation.send_cold.prev_loss_end ∧
      self3.incarnation.recv_cold = row.incarnation.recv_cold ∧
      self3.send_buffer = row.send_buffer ∧
      self3.recv_buffer = row.recv_buffer ∧
      self3.early = row.early ∧
      self3.sacked = row.sacked ∧
      self3.now = row.now ∧
      ColdMaskSound self3) :
  ∃ self4, (do
    let (s, b1) ← match self3.incarnation.agreed.stamps with
      | conn.Stamps.Off => ok (conn.Stamps.Off, true)
      | conn.Stamps.On => ok (conn.Stamps.On, false)
    if (end1 != b.plan.seq) && b1 then
      output.Conn.sent_karn bR bM eR eM { self3 with
        incarnation := { self3.incarnation with
          agreed := { self3.incarnation.agreed with stamps := s } } }
        b.plan.seq end1 row.incarnation.send.max now
    else ok { self3 with
        incarnation := { self3.incarnation with
          agreed := { self3.incarnation.agreed with stamps := s } } }) = ok self4 ∧
    HasFourTuple self4.incarnation.state ∧
    self4.incarnation.send.iss = row.incarnation.send.iss ∧
    self4.incarnation.send.una = row.incarnation.send.una ∧
    self4.incarnation.send.next = row.incarnation.send.next ∧
    self4.incarnation.send.max = row.incarnation.send.max ∧
    self4.incarnation.send.window = row.incarnation.send.window ∧
    self4.incarnation.agreed = row.incarnation.agreed ∧
    self4.incarnation.congestion.mss = row.incarnation.congestion.mss ∧
    self4.incarnation.congestion.recovery = row.incarnation.congestion.recovery ∧
    self4.incarnation.rtt = row.incarnation.rtt ∧
    self4.incarnation.recv = row.incarnation.recv ∧
    self4.incarnation.cold_mask = row.incarnation.cold_mask ∧
    self4.settings = row.settings ∧
    self4.incarnation.idle = row.incarnation.idle ∧
    self4.incarnation.last_send = row.incarnation.last_send ∧
    self4.incarnation.timers = row.incarnation.timers ∧
    self4.incarnation.retrans = row.incarnation.retrans ∧
    self4.incarnation.ecn = row.incarnation.ecn ∧
    self4.incarnation.send_cold.urgent_active = row.incarnation.send_cold.urgent_active ∧
    self4.incarnation.send_cold.prev_loss_end = row.incarnation.send_cold.prev_loss_end ∧
    self4.incarnation.recv_cold = row.incarnation.recv_cold ∧
    self4.send_buffer = row.send_buffer ∧
    self4.recv_buffer = row.recv_buffer ∧
    self4.early = row.early ∧
    self4.sacked = row.sacked ∧
    self4.now = row.now ∧
    ColdMaskSound self4 := by
  rcases h3_rest with ⟨hs3_ft, hs3_iss, hs3_una, hs3_nxt, hs3_max, hs3_wnd, hs3_ag, hs3_mss,
    hs3_rec, hs3_rtt, hs3_rcv, hs3_cm, hs3_set, hs3_id, hs3_ls, hs3_tm, hs3_rt, hs3_ecn,
    hs3_ua, hs3_pl, hs3_rc, hs3_sb, hs3_rb, hs3_ea, hs3_sk, hs3_now, hcm3⟩
  have hag_id : ∀ s, s = self3.incarnation.agreed.stamps →
      ({ self3 with incarnation := { self3.incarnation with
        agreed := { self3.incarnation.agreed with stamps := s } } } : conn.Conn Bf Rn) = self3 := by
    intro s hs; cases self3; simp [hs]
  cases hst_s : self3.incarnation.agreed.stamps
  · simp only [hst_s, bind_ok, uncurry_apply_pair, hag_id _ hst_s.symm]
    by_cases hk : (end1 != b.plan.seq) = true
    · simp only [hk, Bool.and_true, ↓reduceIte,
        TcpLayerTopTimersEmitSent.sent_karn_spec bR bM eR eM self3 b.plan.seq end1 row.incarnation.send.max now]
      split
      · exact ⟨_, rfl, hs3_ft, hs3_iss, hs3_una, hs3_nxt, hs3_max, hs3_wnd, hs3_ag, hs3_mss,
          hs3_rec, hs3_rtt, hs3_rcv, hs3_cm, hs3_set, hs3_id, hs3_ls, hs3_tm, hs3_rt, hs3_ecn,
          hs3_ua, hs3_pl, hs3_rc, hs3_sb, hs3_rb, hs3_ea, hs3_sk, hs3_now,
          coldMaskSound_of hcm3 rfl (by unfold coldTx; rfl) (fun h => h)⟩
      · split
        · exact ⟨_, rfl, hs3_ft, hs3_iss, hs3_una, hs3_nxt, hs3_max, hs3_wnd, hs3_ag, hs3_mss,
            hs3_rec, hs3_rtt, hs3_rcv, hs3_cm, hs3_set, hs3_id, hs3_ls, hs3_tm, hs3_rt, hs3_ecn,
            hs3_ua, hs3_pl, hs3_rc, hs3_sb, hs3_rb, hs3_ea, hs3_sk, hs3_now,
            coldMaskSound_of hcm3 rfl (by unfold coldTx; rfl) (fun h => h)⟩
        · exact ⟨_, rfl, hs3_ft, hs3_iss, hs3_una, hs3_nxt, hs3_max, hs3_wnd, hs3_ag, hs3_mss,
            hs3_rec, hs3_rtt, hs3_rcv, hs3_cm, hs3_set, hs3_id, hs3_ls, hs3_tm, hs3_rt, hs3_ecn,
            hs3_ua, hs3_pl, hs3_rc, hs3_sb, hs3_rb, hs3_ea, hs3_sk, hs3_now, hcm3⟩
    · simp only [hk, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact ⟨self3, rfl, hs3_ft, hs3_iss, hs3_una, hs3_nxt, hs3_max, hs3_wnd, hs3_ag, hs3_mss,
        hs3_rec, hs3_rtt, hs3_rcv, hs3_cm, hs3_set, hs3_id, hs3_ls, hs3_tm, hs3_rt, hs3_ecn,
        hs3_ua, hs3_pl, hs3_rc, hs3_sb, hs3_rb, hs3_ea, hs3_sk, hs3_now, hcm3⟩
  · simp only [hst_s, bind_ok, uncurry_apply_pair, hag_id _ hst_s.symm, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte]
    exact ⟨self3, rfl, hs3_ft, hs3_iss, hs3_una, hs3_nxt, hs3_max, hs3_wnd, hs3_ag, hs3_mss,
      hs3_rec, hs3_rtt, hs3_rcv, hs3_cm, hs3_set, hs3_id, hs3_ls, hs3_tm, hs3_rt, hs3_ecn,
      hs3_ua, hs3_pl, hs3_rc, hs3_sb, hs3_rb, hs3_ea, hs3_sk, hs3_now, hcm3⟩

/-- `output.Conn.sent` always succeeds on a `PreparedRowReady` row satisfying
`RowsInv.slot_wf` bounds. -/
theorem sent_total_of_built {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {row : conn.Conn Bf Rn} {b : output.Built} {len : Usize}
    (now : U64)
    (hready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row b len)
    (_hft : HasFourTuple row.state)
    (hcold : ColdMaskSound row)
    (hsack : TcpLayerSackInv.SackBoardInv (runsLaw laws) row)
    (htxt_le : b.plan.text.val ≤ 65535)
    (hmss : row.incarnation.congestion.mss.val ≤ 65535)
    (hspan : row.incarnation.send.max.val - row.incarnation.send.una.val ≤ 1073741826)
    (hrsh : row.agreed.receive_shift.val ≤ 14)
    (hnxt_lt : row.recv.next.val < seq.LIMIT.val - 1) :
    ∃ after, output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row b now = ok after := by
  let bR := mem.coreconvertAsRefSelf_BufferSliceU8Inst
  let bM := mem.coreconvertAsMutSelf_BufferSliceU8Inst
  let eR := mem.coreconvertAsRefSelf_RunsSliceRunInst
  let eM := mem.coreconvertAsMutSelf_RunsSliceRunInst
  have hiss_una : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val := hready.iss_una
  have huna_max : row.incarnation.send.una.val ≤ row.incarnation.send.max.val := hready.una_max
  have hmax_lt : row.incarnation.send.max.val < seq.LIMIT.val := hready.max_lt
  have hlim_lt : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  have hu64max : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
  have hp_seq_le : b.plan.seq.val ≤ row.incarnation.send.max.val := hready.plan_facts.seq_le_max
  have hp_add_le : b.plan.seq.val + b.plan.text.val + 2 ≤ U64.max := by omega
  unfold output.Conn.sent
  dsimp only [bR, bM, eR, eM]
  -- Step 1: `resent` / `resend_waits`
  have hrow_res : ∀ r, r = row.incarnation.resend →
      ({ row with incarnation := { row.incarnation with resend := r } } : conn.Conn Bf Rn) = row := by
    intro r hr; cases row; simp [hr]
  have hbr_bind : ∀ (m : Result (conn.Resend × Bool))
      (k : conn.Resend → Bool → Result (conn.Conn Bf Rn)),
      (∃ r br, m = ok (r, br) ∧ r = row.incarnation.resend ∧
        br = (match row.incarnation.resend with | .No => true | _ => false)) →
      (∀ r br, r = row.incarnation.resend →
        br = (match row.incarnation.resend with | .No => true | _ => false) →
        ∃ after, k r br = ok after) →
      ∃ after, Std.bind m (Std.uncurry k) = ok after := by
    rintro m k ⟨r, br, hm, hr, hbr⟩ hk
    rw [hm, bind_ok, uncurry_apply_pair]
    exact hk r br hr hbr
  apply hbr_bind
  · cases row.incarnation.resend <;> exact ⟨_, _, rfl, rfl, rfl⟩
  intro r_b br_b hr_b_eq hbr_b_eq
  rw [hrow_res r_b hr_b_eq]
  have hstep1 := sent_step1_total mem laws row b hsack huna_max hmax_lt hmss hspan hp_add_le br_b hbr_b_eq
  obtain ⟨self1, hs1_eq, h1_rest⟩ := hstep1
  rw [hs1_eq, bind_ok]
  simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only [uncurry_apply_pair]
  -- Step 2: `idle_on` + `idle_sent`
  set idle : Bool := match self1.incarnation.idle with | .Off => false | .On => true
  rw [idle_on_total _ _ _ _ self1]
  simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only [lift, bind_ok]
  have hstep2 := sent_step2_total bR bM eR eM row b now self1 idle hcold h1_rest
  obtain ⟨self2, hs2_eq, h2_rest⟩ := hstep2
  dsimp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only [bR, bM, eR, eM] at hs2_eq
  rw [hs2_eq, bind_ok]
  -- Step 3: `end1` + `after_fin_sent`
  set syn_fin : U8 := b.plan.flags &&& (arrive.SYN ||| arrive.FIN)
  have hstep3 := sent_step3_total bR bM eR eM row b syn_fin self2 _hft hp_add_le h2_rest
  obtain ⟨self3, end1, hs3_eq, _hend1_le, h3_rest⟩ := hstep3
  simp only [lift, bind_ok] at hs3_eq
  rw [hs3_eq]
  simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only [bind_ok, uncurry_apply_pair]
  -- Step 4: `sent_karn`
  have hstep4 := sent_step4_total bR bM eR eM row b now end1 self3 h3_rest
  obtain ⟨self4, hs4_eq, h4_rest⟩ := hstep4
  have hr_bind_assoc_uncurry : ∀ {α₁ α₂ β γ : Type} (x : Result (α₁ × α₂))
      (f : α₁ → α₂ → Result β) (g : β → Result γ),
      Std.bind x (Std.uncurry fun a b => Std.bind (f a b) g) =
      Std.bind (Std.bind x (Std.uncurry fun a b => f a b)) g := fun x f g =>
    (Std.bind_assoc x (Std.uncurry fun a b => f a b) g).symm ▸
      congrArg (Std.bind x) (funext fun ⟨_a, _b⟩ => rfl)
  have hstep4_bind : ∀ (m : Result (conn.Conn Bf Rn)) (k : conn.Conn Bf Rn → Result (conn.Conn Bf Rn)),
      m = ok self4 → (∃ after, k self4 = ok after) → ∃ after, Std.bind m k = ok after := by
    intro m k hm hk; rw [hm, bind_ok]; exact hk
  rw [hr_bind_assoc_uncurry]
  apply hstep4_bind
  · cases hst_s : self3.incarnation.agreed.stamps
    all_goals {
    simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only
      [hst_s, uncurry_apply_pair] at hs4_eq ⊢
    rw [bind_ok] at hs4_eq ⊢
    simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only
      [uncurry_apply_pair, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hs4_eq ⊢
    have hs4_eq' := hs4_eq
    try dsimp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only [bR, bM, eR, eM] at hs4_eq'
    rw [hs4_eq']
    }
  -- Step 5: `send.{next, max}`, `ack` / `offer_window` / `offered`
  set i1_s5 : U64 := if (end1 != b.plan.seq) && (end1 > self4.incarnation.send.next)
    then end1 else self4.incarnation.send.next
  set i2_s5 : U64 := if end1 > self4.incarnation.send.max
    then end1 else self4.incarnation.send.max
  have hi1_ok : (if (end1 != b.plan.seq) && (end1 > self4.incarnation.send.next)
      then ok end1 else ok self4.incarnation.send.next) = ok i1_s5 := by
    by_cases hc : ((end1 != b.plan.seq) && (end1 > self4.incarnation.send.next)) = true <;>
      simp only [i1_s5, hc, ↓reduceIte, Bool.false_eq_true]
  have hi2_ok : (if end1 > self4.incarnation.send.max
      then ok end1 else ok self4.incarnation.send.max) = ok i2_s5 := by
    by_cases hc : end1 > self4.incarnation.send.max <;>
      simp only [i2_s5, hc, ↓reduceIte]
  rw [hi1_ok, bind_ok, hi2_ok, bind_ok]
  have hstep5 := sent_step5_total (mem := mem) row b syn_fin idle i1_s5 i2_s5 self4
    hrsh hnxt_lt h4_rest
  obtain ⟨self5, tc1, hs5_eq, hs5_ft, hs5_iss, hs5_una, _, hs5_ag, hs5_mss, _, _, _, _,
    hs5_id, _, _, _, _, _, _, _, _, _, _, hcm5⟩ := hstep5
  have hs5_eq' := hs5_eq
  simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only [lift, bind_ok] at hs5_eq'
  dsimp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only [bR, bM, eR, eM, idle] at hs5_eq'
  rw [hs5_eq', bind_ok]
  simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only [uncurry_apply_pair]
  -- Step 6: text RTO / `sent_cold` / retransmit timer arming
  have hidle_eq : idle = (match self1.incarnation.idle with | conn.Idle.Off => false | conn.Idle.On => true) := rfl
  have hc_unc : ∀ {α β γ : Type} {f g : α → β → γ},
      (∀ a b, f a b = g a b) → Std.uncurry f = Std.uncurry g := by
    intro α β γ f g h; funext ⟨a, b⟩; exact h a b
  have hc_bind : ∀ {α β : Type} {x y : Result α} {k₁ k₂ : α → Result β},
      x = y → (∀ a, k₁ a = k₂ a) → Std.bind x k₁ = Std.bind y k₂ := by
    intro α β x y k₁ k₂ hx hk; subst hx; exact congrArg (Std.bind x) (funext hk)
  by_cases hcond6 : (((b.plan.text > 0#u64) || ((end1 != b.plan.seq) &&
      ((self5.incarnation.timers.retransmit = seq.FAR) ||
      (row.incarnation.send.max = self5.incarnation.send.una)))) ||
      (((end1 != b.plan.seq) && (b.plan.seq = self5.incarnation.send.una)) &&
      (b.plan.seq < row.incarnation.send.max))) = true
  · rw [ite_eq_left hcond6]
    obtain ⟨rto, hrto, _⟩ := TcpEffect.rto_ms_exists bR bM eR eM self5
    dsimp only [bR, bM, eR, eM] at hrto
    rw [hrto, bind_ok]
    have hbind_eq : ∀ {α β : Type} {x₁ x₂ : Result α} {k₁ k₂ : α → Result β},
        x₁ = x₂ → k₁ = k₂ → Std.bind x₁ k₁ = Std.bind x₂ k₂ := by
      intro α β x₁ x₂ k₁ k₂ hx hk; subst hx; subst hk; rfl
    by_cases htxt0 : b.plan.text > 0#u64
    · rw [ite_eq_left htxt0]
      obtain ⟨i49, hi49, _⟩ := TcpEffect.max64_exists
        self5.incarnation.send_cold.largest_flight_segment b.plan.text
      rw [hi49, bind_ok]
      have hs6_ex := sent_step6_cold_total mem row b now end1 i49 self5 hcm5 hs5_ft hs5_iss hs5_una hs5_id hs5_ag hs5_mss
      obtain ⟨self6, hs6_eq, hs6_ft, hs6_iss, hs6_una, hs6_id, hs6_ag, _⟩ := hs6_ex
      rw [hs6_eq, bind_ok]
      by_cases hpf : (self6.incarnation.timers.persist != seq.FAR) = true
      · simp only [hpf, ↓reduceIte, bind_ok, uncurry_apply_pair]
        obtain ⟨after, hafter⟩ := sent_rearm_total mem row b now self1 syn_fin end1 hiss_una self5
          { self6 with incarnation := { self6.incarnation with
              last_send := now, timers := { self6.incarnation.timers with persist := seq.FAR } } }
          true rto hcm5 hs6_ft hs6_iss hs6_una hs6_id hs6_ag fun h0 => by
            have : 0#u64 < b.plan.text := htxt0
            rw [h0] at this; exact absurd this (by decide)
        refine ⟨after, Eq.trans ?_ hafter⟩
        refine hbind_eq ?_ ?_
        · rfl
        · simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only [lift, bind_ok, hidle_eq]
          repeat (apply hc_unc; intro _ _)
          apply hc_bind rfl; intro _
          apply hc_bind rfl; intro _
          apply hc_bind rfl; rintro ⟨_, _⟩
          apply hc_bind rfl; intro _
          apply hc_bind rfl; intro _
          apply hc_bind rfl; rintro ⟨self9, _⟩
          apply hc_bind rfl; rintro ⟨_, _⟩
          apply hc_bind (by cases self9.incarnation.resend <;> rfl)
          rintro ⟨_, _⟩; rfl
      · simp only [hpf, Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair]
        obtain ⟨after, hafter⟩ := sent_rearm_total mem row b now self1 syn_fin end1 hiss_una self5
          { self6 with incarnation := { self6.incarnation with
              last_send := now,
              timers := { self6.incarnation.timers with persist := self6.incarnation.timers.persist } } }
          tc1 rto hcm5 hs6_ft hs6_iss hs6_una hs6_id hs6_ag fun h0 => by
            have : 0#u64 < b.plan.text := htxt0
            rw [h0] at this; exact absurd this (by decide)
        refine ⟨after, Eq.trans ?_ hafter⟩
        refine hbind_eq ?_ ?_
        · rfl
        · simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only [lift, bind_ok, hidle_eq]
          repeat (apply hc_unc; intro _ _)
          apply hc_bind rfl; intro _
          apply hc_bind rfl; intro _
          apply hc_bind rfl; rintro ⟨_, _⟩
          apply hc_bind rfl; intro _
          apply hc_bind rfl; intro _
          apply hc_bind rfl; rintro ⟨self9, _⟩
          apply hc_bind rfl; rintro ⟨_, _⟩
          apply hc_bind (by cases self9.incarnation.resend <;> rfl)
          rintro ⟨_, _⟩; rfl
    · rw [ite_eq_right htxt0, bind_ok]
      simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only [uncurry_apply_pair]
      obtain ⟨after, hafter⟩ := sent_rearm_total mem row b now self1 syn_fin end1 hiss_una self5 self5 tc1 rto hcm5 hs5_ft hs5_iss hs5_una hs5_id hs5_ag (fun _ => rfl)
      refine ⟨after, Eq.trans ?_ hafter⟩
      refine hbind_eq ?_ ?_
      · rfl
      · simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only [lift, bind_ok, hidle_eq]
        repeat (apply hc_unc; intro _ _)
        apply hc_bind rfl; intro _
        apply hc_bind rfl; intro _
        apply hc_bind rfl; rintro ⟨_, _⟩
        apply hc_bind rfl; intro _
        apply hc_bind rfl; intro _
        apply hc_bind rfl; rintro ⟨self9, _⟩
        apply hc_bind rfl; rintro ⟨_, _⟩
        apply hc_bind (by cases self9.incarnation.resend <;> rfl)
        rintro ⟨_, _⟩; rfl
  · rw [ite_eq_right hcond6, bind_ok]
    simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only [uncurry_apply_pair]
    rw [conn_mk_eta self5]
    obtain ⟨after, hafter⟩ := sent_tail_total mem row b now self1 syn_fin end1 hiss_una self5 tc1 hs5_ft hs5_iss hs5_una hs5_id hs5_ag (fun _ => hcm5)
    refine ⟨after, Eq.trans ?_ hafter⟩
    simp (config := { zeta := true, zetaHave := true, zetaDelta := false }) only [lift, bind_ok, hidle_eq]
    apply hc_bind rfl; intro _
    apply hc_bind rfl; intro _
    apply hc_bind rfl; rintro ⟨_, _⟩
    apply hc_bind rfl; intro _
    apply hc_bind rfl; intro _
    apply hc_bind rfl; rintro ⟨self9, _⟩
    apply hc_bind rfl; rintro ⟨_, _⟩
    apply hc_bind (by cases self9.incarnation.resend <;> rfl)
    rintro ⟨_, _⟩; rfl

end Section4A_SentTotal

#print axioms sent_total_of_built

end TcpLayerTopTimersRowUnsent
