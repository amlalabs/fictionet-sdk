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
import TcpLayer.Effect.Seq.Reached
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Output.Sent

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
        exact TcpLayerTier1.reached_ok _ _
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
  -- Stage 1: `resent` / `resend_waits`
  set br_b : Bool := match row.incarnation.resend with | .No => true | _ => false
  obtain ⟨self1, hs1_eq, h1_rest⟩ :=
    sent_step1_total mem laws row b hsack huna_max hmax_lt hmss hspan hp_add_le br_b rfl
  have hres_run : TcpEffect.SentResendRun bR bM eR eM row b.plan self1 := by
    cases hres : row.incarnation.resend with
    | No =>
      have hbr : br_b = true := by simp [br_b, hres]
      simp only [hbr, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at hs1_eq
      obtain ⟨hself1, _⟩ := hs1_eq
      rw [← hself1]
      exact .no_resend hres
    | First | Lost =>
      have hne : row.incarnation.resend ≠ .No := by rw [hres]; intro e; cases e
      have hbr : br_b = false := by simp [br_b, hres]
      simp only [hbr, Bool.false_eq_true, ↓reduceIte] at hs1_eq
      obtain ⟨c, hc, hpair⟩ := bind_ok_inv hs1_eq
      have ⟨hceq, _⟩ := Prod.mk.inj (ok_inj hpair)
      rw [← hceq]
      by_cases htxt : b.plan.text > 0#u64
      · simp only [htxt, ↓reduceIte] at hc
        exact .resent_text hne htxt hc
      · simp only [htxt, Bool.false_eq_true, ↓reduceIte] at hc
        obtain ⟨b1, hb1, hcb⟩ := bind_ok_inv hc
        cases b1 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hcb
          exact .resent_empty hne htxt hb1 hcb
        | true =>
          simp only [↓reduceIte, Result.ok.injEq] at hcb
          rw [← hcb]
          exact .waits hne htxt hb1
  -- Stage 2: `idle_on` + `idle_sent`
  set idle : Bool := match self1.incarnation.idle with | .Off => false | .On => true
  have hidle_on : alive.Conn.idle_on bR bM eR eM self1 = ok idle := idle_on_total bR bM eR eM self1
  obtain ⟨self2, hs2_eq, h2_rest⟩ := sent_step2_total bR bM eR eM row b now self1 idle hcold h1_rest
  have hidle_run : TcpEffect.SentIdleRun bR bM eR eM self1 b.plan now idle self2 := by
    cases hi : idle with
    | false =>
      rw [hi] at hidle_on
      simp only [hi, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hs2_eq
      rw [← hs2_eq]
      exact .off hidle_on
    | true =>
      rw [hi] at hidle_on
      simp only [hi, ↓reduceIte] at hs2_eq
      exact .on hidle_on hs2_eq
  -- Stage 3: `end1` + `after_fin_sent`
  set syn_fin : U8 := TcpEffect.sentSynFin b.plan
  obtain ⟨self3, end1, hs3_eq, _hend1_le, h3_rest⟩ :=
    sent_step3_total bR bM eR eM row b syn_fin self2 _hft hp_add_le h2_rest
  have hend_run : TcpEffect.SentEndRun bR bM eR eM self2 b.plan self3 end1 := by
    by_cases hsf : TcpEffect.sentSynFin b.plan = 0#u8
    · have hsf' : syn_fin = 0#u8 := hsf
      simp only [hsf', ↓reduceIte] at hs3_eq
      obtain ⟨end1', hend1', hpair⟩ := bind_ok_inv hs3_eq
      have ⟨hself3, hend_eq⟩ : self2 = self3 ∧ end1' = end1 := by
        simpa only [Result.ok.injEq, Prod.mk.injEq] using hpair
      rw [← hself3, ← hend_eq]
      exact .plain hsf hend1'
    · have hsf' : syn_fin ≠ 0#u8 := hsf
      simp only [hsf', ↓reduceIte, lift, bind_ok] at hs3_eq
      obtain ⟨self4, hfin_step, hs3_eq⟩ := bind_ok_inv hs3_eq
      obtain ⟨textEnd, htextEnd, hs3_eq⟩ := bind_ok_inv hs3_eq
      obtain ⟨synEnd, hsynEnd, hs3_eq⟩ := bind_ok_inv hs3_eq
      obtain ⟨end1', hend1', hpair⟩ := bind_ok_inv hs3_eq
      have ⟨hself4, hend_eq⟩ : self4 = self3 ∧ end1' = end1 := by
        simpa only [Result.ok.injEq, Prod.mk.injEq] using hpair
      by_cases hfin : TcpEffect.sentHasFin b.plan = 0#u64
      · have hbne : (core.convert.num.FromU64Bool.from ((syn_fin &&& arrive.FIN) != 0#u8) != 0#u64) = false :=
          bne_eq_false_iff_eq.mpr hfin
        simp only [hbne, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hfin_step
        rw [← hself4, ← hfin_step, ← hend_eq]
        exact .syn_only hsf hfin htextEnd hsynEnd hend1'
      · have hbne : (core.convert.num.FromU64Bool.from ((syn_fin &&& arrive.FIN) != 0#u8) != 0#u64) = true :=
          bne_iff_ne.mpr hfin
        simp only [hbne, ↓reduceIte] at hfin_step
        obtain ⟨textEnd', htextEnd', haf⟩ := bind_ok_inv hfin_step
        have hte_eq : textEnd' = textEnd := ok_inj (htextEnd'.symm.trans htextEnd)
        rw [hte_eq] at haf
        rw [← hself4, ← hend_eq]
        exact .with_fin hsf hfin htextEnd haf hsynEnd hend1'
  -- Stage 4: `sent_karn`
  obtain ⟨self4, hs4_eq, h4_rest⟩ := sent_step4_total bR bM eR eM row b now end1 self3 h3_rest
  have hkarn_run : TcpEffect.SentKarnRun bR bM eR eM self3 b.plan end1 row.incarnation.send.max now self4 := by
    have hag_id : ∀ s, s = self3.incarnation.agreed.stamps →
        ({ self3 with incarnation := { self3.incarnation with
          agreed := { self3.incarnation.agreed with stamps := s } } } : conn.Conn Bf Rn) = self3 := by
      intro s hs; cases self3; simp [hs]
    cases hst : self3.incarnation.agreed.stamps with
    | Off =>
      simp only [hst, bind_ok, uncurry_apply_pair, hag_id _ hst.symm] at hs4_eq
      by_cases hadv : end1 = b.plan.seq
      · simp only [hadv, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hs4_eq
        rw [← hs4_eq]
        exact .skip (Or.inl hadv)
      · simp only [bne_iff_ne.mpr hadv, Bool.and_true, ↓reduceIte] at hs4_eq
        exact .karn hadv hst hs4_eq
    | On =>
      simp only [hst, bind_ok, uncurry_apply_pair, hag_id _ hst.symm, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hs4_eq
      rw [← hs4_eq]
      exact .skip (Or.inr hst)
  -- Stage 5: `send.{next, max}`, `ack` / `offered_syn` / `offered`
  set i1_s5 : U64 := TcpEffect.sentNextSeq self4 b.plan end1
  set i2_s5 : U64 := TcpEffect.sentMaxSeq self4 end1
  have hstep5 := sent_step5_total (mem := mem) row b syn_fin idle i1_s5 i2_s5 self4 hrsh hnxt_lt h4_rest
  obtain ⟨self5, tc1, hs5_eq, hs5_ft, hs5_iss, hs5_una, _, hs5_ag, hs5_mss, _, _, _, _,
    hs5_id, _, _, _, _, _, _, _, _, _, _, hcm5⟩ := hstep5
  have hack_run : TcpEffect.SentAckRun bR bM eR eM self4 b.plan b.window end1 idle self5 tc1 := by
    by_cases hack : (b.plan.flags &&& arrive.ACK) = 0#u8
    · have hbne := bne_eq_false_iff_eq.mpr hack
      simp only [lift, bind_ok, hbne, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at hs5_eq
      obtain ⟨hself5, htc1⟩ := hs5_eq
      rw [← hself5, ← htc1]
      exact .no_ack hack
    · have hbne := bne_iff_ne.mpr hack
      have htm : (if self4.incarnation.timers.ack != seq.FAR then ok (seq.FAR, true)
          else ok (self4.incarnation.timers.ack, idle)) = ok (seq.FAR, TcpEffect.sentAckTimerChanged self4 idle) := by
        by_cases h : self4.incarnation.timers.ack = seq.FAR <;> simp [TcpEffect.sentAckTimerChanged, h, bne_iff_ne]
      simp only [lift, bind_ok, hbne, ↓reduceIte, htm, uncurry_apply_pair] at hs5_eq
      obtain ⟨c, hc, hpair⟩ := bind_ok_inv hs5_eq
      have ⟨hself5, htc1⟩ : c = self5 ∧ TcpEffect.sentAckTimerChanged self4 idle = tc1 := by
        simpa only [Result.ok.injEq, Prod.mk.injEq] using hpair
      rw [← hself5, ← htc1]
      by_cases hsyn : (TcpEffect.sentSynFin b.plan &&& arrive.SYN) = 0#u8
      · have hsb : (syn_fin &&& arrive.SYN != 0#u8) = false := bne_eq_false_iff_eq.mpr hsyn
        simp only [hsb, Bool.false_eq_true, ↓reduceIte] at hc
        exact .ack hack hsyn hc
      · have hsb : (syn_fin &&& arrive.SYN != 0#u8) = true := bne_iff_ne.mpr hsyn
        simp only [hsb, ↓reduceIte] at hc
        exact .ack_syn hack hsyn hc
  -- Stage 6: text RTO / `sent_cold` / retransmit timer arming
  have hstep6 : ∃ self6 tc2,
      TcpEffect.SentRetransRun bR bM eR eM row self5 b.plan end1 now tc1 self6 tc2 ∧
      HasFourTuple self6.incarnation.state ∧
      self6.incarnation.send.iss = row.incarnation.send.iss ∧
      self6.incarnation.send.una = row.incarnation.send.una ∧
      self6.incarnation.idle = row.incarnation.idle ∧
      self6.incarnation.agreed = row.incarnation.agreed ∧
      (b.plan.text = 0#u64 → ColdMaskSound self6) := by
    by_cases hneed : TcpEffect.sentNeedsRetrans row self5 b.plan end1 = false
    · exact ⟨self5, tc1, .skip hneed, hs5_ft, hs5_iss, hs5_una, hs5_id, hs5_ag, fun _ => hcm5⟩
    · have hneed_t : TcpEffect.sentNeedsRetrans row self5 b.plan end1 = true :=
        Bool.eq_true_of_not_eq_false hneed
      obtain ⟨rto, hrto, _⟩ := TcpEffect.rto_ms_exists bR bM eR eM self5
      by_cases htxt0 : b.plan.text > 0#u64
      · obtain ⟨i49, hi49, _⟩ := TcpEffect.max64_exists
          self5.incarnation.send_cold.largest_flight_segment b.plan.text
        have hs6_ex := sent_step6_cold_total mem row b now end1 i49 self5 hcm5 hs5_ft hs5_iss hs5_una hs5_id hs5_ag hs5_mss
        obtain ⟨selfCold, hs6_eq, hs6_ft, hs6_iss, hs6_una, hs6_id, hs6_ag, _⟩ := hs6_ex
        by_cases hc : (self5.incarnation.cold_mask &&& TcpEffect.sentColdPayloadMask) = 0#u8
        · have hm_f : ((self5.incarnation.cold_mask &&&
              ((conn.COLD_TX ||| conn.COLD_IW) ||| conn.COLD_LIMITED)) != 0#u8) = false := by
            simpa [TcpEffect.sentColdPayloadMask] using bne_eq_false_iff_eq.mpr hc
          simp only [hm_f, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hs6_eq
          rw [← hs6_eq] at hs6_ft hs6_iss hs6_una hs6_id hs6_ag
          refine ⟨_, _, .text_hot htxt0 hrto hi49 hc, hs6_ft, hs6_iss, hs6_una, hs6_id, hs6_ag, fun h0 => ?_⟩
          have hgt : 0#u64 < b.plan.text := htxt0
          rw [h0] at hgt; exact absurd hgt (by decide)
        · have hm_t : ((self5.incarnation.cold_mask &&&
              ((conn.COLD_TX ||| conn.COLD_IW) ||| conn.COLD_LIMITED)) != 0#u8) = true := by
            simpa [TcpEffect.sentColdPayloadMask] using bne_iff_ne.mpr hc
          simp only [hm_t, ↓reduceIte] at hs6_eq
          refine ⟨_, _, .text_cold htxt0 hrto hi49 hc hs6_eq, hs6_ft, hs6_iss, hs6_una, hs6_id, hs6_ag, fun h0 => ?_⟩
          have hgt : 0#u64 < b.plan.text := htxt0
          rw [h0] at hgt; exact absurd hgt (by decide)
      · exact ⟨_, _, .empty hneed_t htxt0 hrto, hs5_ft, hs5_iss, hs5_una, hs5_id, hs5_ag,
          fun _ => sent_arm_preserves_cold_mask row self5 self5 b.plan end1 now rto tc1 hcm5⟩
  obtain ⟨self6, tc2, hretrans_run, h6_ft, h6_iss, h6_una, h6_id, h6_ag, h6_cm⟩ := hstep6
  -- Stage 7 & 8: control cold + tail
  obtain ⟨after, hafter⟩ := sent_tail_total mem row b now self1 syn_fin end1 hiss_una self6 tc2
    h6_ft h6_iss h6_una h6_id h6_ag h6_cm
  obtain ⟨self7, hsf_cold, hafter⟩ := bind_ok_inv hafter
  have hsf_cold_run :
      TcpEffect.SentSynFinColdRun bR bM eR eM self6 b.plan row.incarnation.send.max end1 now self7 := by
    by_cases hsf : TcpEffect.sentSynFin b.plan = 0#u8
    · have hbne : (syn_fin != 0#u8) = false := bne_eq_false_iff_eq.mpr hsf
      simp only [hbne, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hsf_cold
      rw [← hsf_cold]
      exact .skip (Or.inl hsf)
    · have hbne : (syn_fin != 0#u8) = true := bne_iff_ne.mpr hsf
      simp only [hbne, ↓reduceIte] at hsf_cold
      by_cases htxt0 : b.plan.text = 0#u64
      · simp only [htxt0, ↓reduceIte] at hsf_cold
        by_cases hctx : (self6.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8
        · have hm_f : ((self6.incarnation.cold_mask &&& conn.COLD_TX) != 0#u8) = false :=
            bne_eq_false_iff_eq.mpr hctx
          simp only [hm_f, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hsf_cold
          rw [← hsf_cold]
          exact .skip (Or.inr (Or.inr hctx))
        · have hm_t : ((self6.incarnation.cold_mask &&& conn.COLD_TX) != 0#u8) = true :=
            bne_iff_ne.mpr hctx
          simp only [hm_t, ↓reduceIte] at hsf_cold
          exact .cold hsf htxt0 hctx hsf_cold
      · simp only [htxt0, ↓reduceIte, Result.ok.injEq] at hsf_cold
        rw [← hsf_cold]
        exact .skip (Or.inr (Or.inl htxt0))
  obtain ⟨unsent, hunsent, hafter⟩ := bind_ok_inv hafter
  obtain ⟨⟨persistTimer, tc3⟩, hpersist, hafter⟩ := bind_ok_inv hafter
  simp only [uncurry_apply_pair] at hafter
  have hpersist_run :
      TcpEffect.SentPersistRun bR bM eR eM self7 unsent now tc2 persistTimer tc3 := by
    cases hpa : TcpEffect.sentNeedsPersistArm self7 unsent with
    | true =>
      have hpa' := hpa
      simp only [TcpEffect.sentNeedsPersistArm, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hpa
      obtain ⟨hc1, hc2⟩ := hpa
      simp only [hc1, Bool.false_eq_true, ↓reduceIte, hc2] at hpersist
      obtain ⟨pMs, hpMs, hpair⟩ := bind_ok_inv hpersist
      have ⟨hp_eq, htc_eq⟩ : core.num.U64.saturating_add now pMs = persistTimer ∧ true = tc3 := by
        simpa only [Result.ok.injEq, Prod.mk.injEq] using hpair
      rw [← hp_eq, ← htc_eq]
      exact .arm hpa' hpMs
    | false =>
      have hpna : (if (unsent = 0#u64) || (self7.incarnation.send.max != self7.incarnation.send.una) then
            if self7.incarnation.timers.persist != seq.FAR then ok (seq.FAR, true)
            else ok (self7.incarnation.timers.persist, tc2)
          else
            if self7.incarnation.timers.persist = seq.FAR then do
              let i28 ← output.Conn.persist_ms bR bM eR eM self7
              ok (core.num.U64.saturating_add now i28, true)
            else ok (self7.incarnation.timers.persist, tc2)) =
          ok (TcpEffect.sentPersistNoArm self7 unsent, TcpEffect.sentPersistNoArmChanged self7 unsent tc2) := by
        cases hc1 : decide (unsent = 0#u64) || (self7.incarnation.send.max != self7.incarnation.send.una) with
        | true =>
          by_cases hpf : self7.incarnation.timers.persist = seq.FAR
          · simp [hc1, hpf, TcpEffect.sentPersistNoArm, TcpEffect.sentPersistNoArmChanged]
          · simp [hc1, bne_iff_ne.mpr hpf, TcpEffect.sentPersistNoArm, TcpEffect.sentPersistNoArmChanged]
        | false =>
          have hpf : self7.incarnation.timers.persist ≠ seq.FAR := by
            intro he; simp [TcpEffect.sentNeedsPersistArm, hc1, he] at hpa
          simp [hc1, hpf, TcpEffect.sentPersistNoArm, TcpEffect.sentPersistNoArmChanged]
      rw [hpna, Result.ok.injEq, Prod.mk.injEq] at hpersist
      obtain ⟨hp_eq, htc_eq⟩ := hpersist
      rw [← hp_eq, ← htc_eq]
      exact .no_arm hpa
  obtain ⟨self8, harm, hafter⟩ := bind_ok_inv hafter
  have harm_run : TcpEffect.SentIdleArmRun bR bM eR eM
      { self7 with incarnation := { self7.incarnation with
          timers := { self7.incarnation.timers with persist := persistTimer } } } idle self8 := by
    cases hi : idle with
    | false =>
      change (if idle = true then _ else _) = ok self8 at harm
      simp only [hi, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at harm
      rw [← harm]
      exact .off rfl
    | true =>
      change (if idle = true then _ else _) = ok self8 at harm
      simp only [hi, ↓reduceIte] at harm
      exact .on rfl harm
  obtain ⟨self9, hsettle, hafter⟩ := bind_ok_inv hafter
  have hsettle_run : TcpEffect.SentSettleRun self8 tc3 self9 := by
    cases htc3 : tc3 with
    | false =>
      simp only [htc3, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hsettle
      rw [← hsettle]
      exact .unchanged rfl
    | true =>
      simp only [htc3, ↓reduceIte] at hsettle
      obtain ⟨t1, ht1, hok⟩ := bind_ok_inv hsettle
      rw [← ok_inj hok]
      exact .settle rfl ht1
  obtain ⟨⟨self9', moreText⟩, hmore, hafter⟩ := bind_ok_inv hafter
  simp only [uncurry_apply_pair] at hafter
  have ⟨hmore_run, hself9'⟩ : TcpEffect.SentMoreTextRun self9 unsent moreText ∧ self9' = self9 := by
    by_cases hpos : unsent > 0#u64
    · simp only [hpos, ↓reduceIte] at hmore
      obtain ⟨⟨nag, bnag⟩, hnag_eq, hmore⟩ := bind_ok_inv hmore
      simp only [uncurry_apply_pair] at hmore
      have ⟨hnag, hbnag⟩ : nag = self9.settings.nagle ∧
          bnag = (match self9.settings.nagle with | .On => false | .Off => true) := by
        cases hnv : self9.settings.nagle <;>
          · rw [hnv] at hnag_eq; simpa only [Result.ok.injEq, Prod.mk.injEq] using hnag_eq.symm
      obtain ⟨b9, hb9, hpair⟩ := bind_ok_inv hmore
      rw [hnag, hbnag] at hpair
      have hwn : ({ self9 with settings := { self9.settings with nagle := self9.settings.nagle } } :
          conn.Conn Bf Rn) = self9 := rfl
      rw [hwn, Result.ok.injEq, Prod.mk.injEq] at hpair
      obtain ⟨hs9', hmt⟩ := hpair
      exact ⟨by rw [← hmt]; exact .has_unsent hpos hb9, hs9'.symm⟩
    · simp only [hpos, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at hmore
      obtain ⟨hs9', hmt⟩ := hmore
      exact ⟨by rw [← hmt]; exact .no_unsent hpos, hs9'.symm⟩
  rw [hself9'] at hafter
  obtain ⟨⟨f9, b8⟩, hfm, hafter⟩ := bind_ok_inv hafter
  have ⟨hf9, hb8⟩ : f9 = self9.incarnation.send.fin ∧
      b8 = (match self9.incarnation.send.fin with | .None => true | _ => false) := by
    cases hf_v : self9.incarnation.send.fin <;>
      · rw [hf_v] at hfm; simpa only [Result.ok.injEq, Prod.mk.injEq] using hfm.symm
  obtain ⟨⟨r9, b9'⟩, hrm, hafter⟩ := bind_ok_inv hafter
  have ⟨hr9, hb9'⟩ : r9 = self9.incarnation.resend ∧
      b9' = (match self9.incarnation.resend with | .No => true | _ => false) := by
    cases hr_v : self9.incarnation.resend <;>
      · rw [hr_v] at hrm; simpa only [Result.ok.injEq, Prod.mk.injEq] using hrm.symm
  obtain ⟨⟨ka1, b10⟩, hkam, hafter⟩ := bind_ok_inv hafter
  have ⟨hka1, hb10⟩ : ka1 = self9.incarnation.keep_alive_owed ∧
      b10 = (match self9.incarnation.keep_alive_owed with | .No => false | .Owed => true) := by
    cases hka_v : self9.incarnation.keep_alive_owed <;>
      · rw [hka_v] at hkam; simpa only [Result.ok.injEq, Prod.mk.injEq] using hkam.symm
  obtain ⟨⟨r10, b11⟩, hrsm, hafter⟩ := bind_ok_inv hafter
  have ⟨hr10, hb11⟩ : r10 = self9.reset ∧
      b11 = (match self9.reset with | .None => true | _ => false) := by
    cases hrs_v : self9.reset <;>
      · rw [hrs_v] at hrsm; simpa only [Result.ok.injEq, Prod.mk.injEq] using hrsm.symm
  simp only [uncurry_apply_pair] at hafter
  rw [hf9, hr9, hka1, hr10] at hafter
  have hfin_ite : (if ((((((¬ self9.incarnation.ack_owed) && (¬ moreText)) && b8) && b9') &&
        (¬ b10)) && b11) && (self9.incarnation.send.next != self9.incarnation.send.iss)
      then ok { self9 with
          incarnation := { self9.incarnation with
            resend := self9.incarnation.resend, keep_alive_owed := self9.incarnation.keep_alive_owed,
            send := { self9.incarnation.send with fin := self9.incarnation.send.fin } },
          owes := false, reset := self9.reset }
      else ok { self9 with
          incarnation := { self9.incarnation with
            resend := self9.incarnation.resend, keep_alive_owed := self9.incarnation.keep_alive_owed,
            send := { self9.incarnation.send with fin := self9.incarnation.send.fin } },
          reset := self9.reset }) = ok (TcpEffect.sentFinalRow self9 moreText) := by
    rw [hb8, hb9', hb10, hb11]
    simp only [TcpEffect.sentFinalRow, TcpEffect.sentClearsOwes, decide_not, Bool.decide_eq_true]
    exact (apply_ite ok _ _ _).symm
  rw [hfin_ite] at hafter
  have hafter_eq : TcpEffect.sentFinalRow self9 moreText = after := ok_inj hafter
  refine ⟨after, (TcpEffect.sent_effect bR bM eR eM row b now after).mpr ?_⟩
  rw [← hafter_eq]
  exact .mk hres_run hidle_run hend_run hkarn_run hack_run hretrans_run hsf_cold_run
    (.mk hunsent hpersist_run harm_run hsettle_run hmore_run)

end Section4A_SentTotal

#print axioms sent_total_of_built

end TcpLayerTopTimersRowUnsent
