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
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Lemmas.Handshake.Conn.Specs.OpenPassiveSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Burst.Sent.CursorSteps.SentIdleFacts
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Fields
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Retrans.Facts
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Tail
import TcpLayer.Lemmas.Timers.Emit.Sent.ResentSpec
import TcpLayer.Lemmas.Timers.Emit.Sent.SentColdRetryFields
import TcpLayer.Effect.Alive.IdleOn
import TcpLayer.Effect.Output.Sent

/-! # TcpLayerTopTimersBurstSent: the walk prefix of sent: last send and retry fields -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersBurst TcpLayerTopTimersBurstRows
open TcpLayerStepClock

open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersBurstSent

/-- The row after the native ACK stage, with its chosen send cursor and committed handshake fields. -/
abbrev sentWalkAckRow {B E : Type} (before after : conn.Conn B E) (plan : output.Plan)
    (prevMax next max : U64) : conn.Conn B E :=
  let fields := TcpEffect.sentHandshakeFields before plan prevMax after.incarnation.send
  { before with
    incarnation.ack_owed := after.incarnation.ack_owed
    incarnation.last_ack_sent := after.incarnation.last_ack_sent
    incarnation.timers.ack := after.incarnation.timers.ack
    incarnation.send.next := next
    incarnation.send.max := max
    incarnation.recv := after.incarnation.recv
    incarnation.congestion.cwnd := fields.1
    incarnation.ecn.reduced_until := fields.2
    incarnation.send_cold.first_syn_ack := after.incarnation.send_cold.first_syn_ack }

/-- A SYN,ACK's committed fields never raise cwnd: the cap is one SMSS. -/
private theorem sentSynAckFields_cwnd_le {B E : Type} (row : conn.Conn B E) (seqNo prevMax : U64) :
    (TcpEffect.sentSynAckFields row seqNo prevMax).1.val ≤ row.incarnation.congestion.cwnd.val := by
  unfold TcpEffect.sentSynAckFields
  dsimp only
  split
  · rw [TcpEffect.lesser_val]; exact Nat.min_le_left _ _
  · exact Nat.le_refl _

open Classical in
theorem sent_walk_prefix_karn {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (c c1 : conn.Conn B E) (built : output.Built)
    (h : output.Conn.sent iR iM eR eM c built now = ok c1) {P : Prop}
    (finish : ∀ (self1 self2 self3 self4 self5 self6 self7 : conn.Conn B E)
      (idle tc1 tc2 : Bool) (end1 next1 max1 : U64)
    (_hs1_eq : self1 =
      { c with
        incarnation.resend := self1.incarnation.resend, incarnation.congestion := self1.incarnation.congestion,
        incarnation.wait_v6 := 0#u128, incarnation.send_cold := self1.incarnation.send_cold, flight := self1.flight })
    (_hs2_eq : self2 = { self1 with
        incarnation.keep_alive_owed := self2.incarnation.keep_alive_owed, incarnation.probes_unanswered := self2.incarnation.probes_unanswered,
        incarnation.keep_alive_from := self2.incarnation.keep_alive_from,
        incarnation.last_keep_alive := self2.incarnation.last_keep_alive })
    (_hs3_eq : self3 = { self2 with
        incarnation.state := self3.incarnation.state, reopen := self3.reopen, incarnation.send := { self2.incarnation.send with fin := self3.incarnation.send.fin }, flight := self3.flight })
    (_hs4_eq : self4 = { self3 with incarnation.karn := self4.incarnation.karn })
    (_hs5_eq : self5 = { self4 with
        incarnation.ack_owed := self5.incarnation.ack_owed, incarnation.last_ack_sent := self5.incarnation.last_ack_sent,
        incarnation.timers := { self4.incarnation.timers with ack := self5.incarnation.timers.ack },
        incarnation.send := { self4.incarnation.send with next := next1, max := max1 }, incarnation.recv := self5.incarnation.recv,
        incarnation.congestion := { self4.incarnation.congestion with cwnd := self5.incarnation.congestion.cwnd },
        incarnation.ecn := { self4.incarnation.ecn with reduced_until := self5.incarnation.ecn.reduced_until },
        incarnation.send_cold := { self4.incarnation.send_cold with
          first_syn_ack := self5.incarnation.send_cold.first_syn_ack }, flight := self5.flight })
    (_hs1_keeps :
      (c.incarnation.resend = .No → self1.incarnation.resend = .No) ∧
      (built.plan.text = 0#u64 → output.Conn.resend_waits iR iM eR eM c built.plan = ok true →
        c.incarnation.resend = .First → self1.incarnation.resend = .First))
    (_hs1_resend : SendResendFrame c self1 built.plan)
    (_hs1_cur : self1.incarnation.congestion.recovery = c.incarnation.congestion.recovery ∧
      self1.incarnation.send_cold.timer_resent = c.incarnation.send_cold.timer_resent ∧
      self1.incarnation.send_cold.iw_sent = c.incarnation.send_cold.iw_sent ∧
      self1.incarnation.send_cold.ts_bytes = c.incarnation.send_cold.ts_bytes ∧
      self1.incarnation.send_cold.ts_bytes_at = c.incarnation.send_cold.ts_bytes_at ∧
      self1.incarnation.send_cold.prev_loss_end = c.incarnation.send_cold.prev_loss_end)
    (_hidle_iff : idle = true ↔ c.incarnation.idle = .On)
    (_hs2_ka : self2.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed ∨
      (c.incarnation.keep_alive_owed = .Owed ∧ self2.incarnation.keep_alive_owed = .No))
    (_hs2_idle : c.incarnation.idle = .On →
      (((built.plan.seq.val < c.incarnation.send.una.val ∧ built.plan.text = 0#u64 ∧ (built.plan.flags &&& arrive.FIN) = 0#u8 ∧
        TcpEffect.probing c = false) →
        self2.incarnation.keep_alive_owed = .No ∧ self2.incarnation.keep_alive_from = now ∧ 0 < self2.incarnation.probes_unanswered.val) ∧
       (¬ (built.plan.seq.val < c.incarnation.send.una.val ∧ built.plan.text = 0#u64 ∧ (built.plan.flags &&& arrive.FIN) = 0#u8 ∧
        TcpEffect.probing c = false) →
        self2.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed ∧ self2.incarnation.keep_alive_from = c.incarnation.keep_alive_from ∧
        self2.incarnation.probes_unanswered = c.incarnation.probes_unanswered ∧
        self2.incarnation.last_keep_alive = c.incarnation.last_keep_alive)) ∧
      self2.incarnation.retrans.retry_since = c.incarnation.retrans.retry_since)
    (_hs2_lka : self2.incarnation.last_keep_alive =
      if c.incarnation.idle = .On ∧ (built.plan.seq.val < c.incarnation.send.una.val ∧ built.plan.text = 0#u64 ∧
        (built.plan.flags &&& arrive.FIN) = 0#u8 ∧
        TcpEffect.probing c = false) then now
      else c.incarnation.last_keep_alive)
    (_hs3_st : self3.incarnation.state = c.incarnation.state ∨
      (c.incarnation.state = .SynReceived ∧ self3.incarnation.state = .FinWait1) ∨
      (c.incarnation.state = .Established ∧ self3.incarnation.state = .FinWait1) ∨
      (c.incarnation.state = .CloseWait ∧ self3.incarnation.state = .LastAck))
    (_hs3_reopen : self3.reopen = c.reopen ∨
      (c.reopen.from_tw = true ∧ self3.reopen.from_tw = false))
    (_hs3_established : self3.incarnation.state = .Established →
      c.incarnation.state = .Established ∧ self3.incarnation.send.fin = c.incarnation.send.fin)
    (_hs3_fin : (((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true →
      c.incarnation.state = .SynReceived → self3.incarnation.state = .FinWait1)
    (_hend1_v : end1.val = built.plan.seq.val + built.plan.text.val +
      (if ((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8 then 1 else 0) +
      (if ((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8 then 1 else 0))
    (_hend1_ne : end1 ≠ built.plan.seq ↔
      0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8)
    (_hnext1_v : next1.val = if end1 = built.plan.seq then c.incarnation.send.next.val
      else max end1.val c.incarnation.send.next.val)
    (_hmax1_v : max1.val = max end1.val c.incarnation.send.max.val)
    (_hs5_ack_t : (built.plan.flags &&& arrive.ACK) ≠ 0#u8 →
      self5.incarnation.ack_owed = false ∧ self5.incarnation.timers.ack = seq.FAR)
    (_hs5_ack_f : (built.plan.flags &&& arrive.ACK) = 0#u8 →
      self5.incarnation.ack_owed = c.incarnation.ack_owed ∧ self5.incarnation.timers.ack = c.incarnation.timers.ack ∧
        self5.incarnation.recv = c.incarnation.recv)
    (_retransRun : TcpEffect.SentRetransRun iR iM eR eM c self5 built.plan end1 now tc1 self6 tc2)
    (_controlRun : TcpEffect.SentSynFinColdRun iR iM eR eM self6 built.plan
      c.incarnation.send.max end1 now self7)
    (_tailRun : TcpEffect.SentTailRun iR iM eR eM self7 built.plan now idle tc2 c1)
    (_hs1_cold : self1.incarnation.send_cold.largest_flight_segment =
        c.incarnation.send_cold.largest_flight_segment ∧
      self1.incarnation.send_cold.limited_sent = c.incarnation.send_cold.limited_sent ∧
      self1.incarnation.send_cold.limited_credit = c.incarnation.send_cold.limited_credit ∧
      self1.incarnation.congestion.cwnd = c.incarnation.congestion.cwnd)
    (_hs4_karn : self4.incarnation.karn =
      if end1 ≠ built.plan.seq then
        if built.plan.seq.val < c.incarnation.send.max.val then
          { c.incarnation.karn with active := false }
        else if c.incarnation.karn.active = false then
          { c.incarnation.karn with seq := end1, sent_at := now, active := true }
        else c.incarnation.karn
      else c.incarnation.karn)
    (_hs1_cong : ResentCongKeep c self1)
    (_hs5_cwnd : self5.incarnation.congestion.cwnd.val ≤ self4.incarnation.congestion.cwnd.val),
    P) : P := by
  match (TcpEffect.sent_effect iR iM eR eM c built now c1).mp h with
  | .mk (f0 := f0) (self1 := self1) (self2 := self2) (self3 := self3) (self4 := self4) (self5 := self5)
      (self6 := self6) (self7 := self7) (dataEnd := dataEnd) (endSeq := end1) (idle := idle)
      (timerChanged1 := tc1) (timerChanged2 := tc2)
      repairRun hres_run hidle_run hend_run hkarn_run _ hack_run hretrans_run hsf_cold_run htail_run =>
    -- Step 1: resend bookkeeping on the row with the flight repair applied
    let c0 : conn.Conn B E := { c with flight := f0, incarnation.wait_v6 := 0#u128 }
    obtain ⟨resendFacts, waits⟩ := sent_resent_facts iR iM eR eM hres_run
    have hs1_eq : self1 = { c with
        incarnation.resend := self1.incarnation.resend,
        incarnation.congestion := self1.incarnation.congestion,
        incarnation.wait_v6 := 0#u128,
        incarnation.send_cold := self1.incarnation.send_cold,
        flight := self1.flight } := by
      rw [resendFacts.row]
    have hs1_cold := resendFacts.cold
    have hs1_cong := resendFacts.congestion
    have hs1_resend := resendFacts.resend
    have hs1_cur := resendFacts.cursor
    have hs1_keeps :
        (c.incarnation.resend = .No → self1.incarnation.resend = .No) ∧
        (built.plan.text = 0#u64 → output.Conn.resend_waits iR iM eR eM c built.plan = ok true →
          c.incarnation.resend = .First → self1.incarnation.resend = .First) := by
      refine ⟨resendFacts.noResend, fun empty held first => ?_⟩
      have flightKept : c0 = { c with incarnation.wait_v6 := 0#u128 } := by
        cases repairRun with
        | repaired cond _ _ => simp [TcpEffect.sentRepairCond, empty] at cond
        | retransmitted _ text _ _ _ _ => rw [empty] at text; cases text
        | skip => rfl
      exact waits empty (by
        change output.Conn.resend_waits iR iM eR eM c0 built.plan = ok true
        rw [flightKept]
        exact held) first
    -- Step 2: `idle_on` + `idle_sent`
    have hidle_on : alive.Conn.idle_on iR iM eR eM self1 = ok idle := by
      cases hidle_run with | on hi _ => exact hi | off hi => exact hi
    have hidle_iff : idle = true ↔ c.incarnation.idle = conn.Idle.On := by
      simp only [TcpLayerIdleOn.idle_on_eq, TcpLayerIdleOn.idleOn] at hidle_on
      rw [hs1_eq] at hidle_on
      cases hi : c.incarnation.idle <;> rw [hi] at hidle_on <;> obtain rfl := ok_inj hidle_on <;> simp
    have hs2 : (if idle = true then alive.Conn.idle_sent iR iM eR eM self1 built.plan now
        else ok self1) = ok self2 := by
      cases hidle_run with
      | on _ hsent => simpa using hsent
      | off _ => rfl
    have hs2_facts := sent_idle_facts iR iM eR eM c0 self1 self2 built now idle resendFacts.row hidle_iff hs2
    obtain ⟨hs2_eq, hs2_ka, hs2_idle, hs2_lka⟩ := hs2_facts
    -- Step 3: sequence bounds and the actual FIN write
    have hs3_facts := sent_end_facts iR iM eR eM c self2 self3 built dataEnd end1 _ _
      (by rw [hs2_eq, hs1_eq]) (by rw [hs2_eq, hs1_eq]) (by rw [hs2_eq, hs1_eq]) hend_run
    obtain ⟨hs3_eq, hs3_st, hs3_reopen, hend1_v, hend1_ne, hs3_established, hs3_fin⟩ := hs3_facts
    -- Step 4: `sent_karn`
    have hs4_eq : self4 = { self3 with incarnation.karn := self4.incarnation.karn } := by
      cases hkarn_run with
      | karn _ hk => exact sent_karn_fields iR iM eR eM self3 self4 _ _ _ _ hk
      | skip _ => rfl
    have hs4_karn : self4.incarnation.karn =
        if end1 ≠ built.plan.seq then
          if built.plan.seq.val < c.incarnation.send.max.val then
            { c.incarnation.karn with active := false }
          else if c.incarnation.karn.active = false then
            { c.incarnation.karn with seq := end1, sent_at := now, active := true }
          else c.incarnation.karn
        else c.incarnation.karn := by
      have hk3 : self3.incarnation.karn = c.incarnation.karn := by rw [hs3_eq, hs2_eq, hs1_eq]
      cases hkarn_run with
      | karn hadv hk =>
        rw [TcpLayerTopTimersEmitSent.sent_karn_spec] at hk
        obtain rfl := ok_inj hk
        simp only [hadv, ne_eq, not_false_eq_true, ↓reduceIte]
        by_cases hlt : built.plan.seq.val < c.incarnation.send.max.val
        · simp only [hlt, ↓reduceIte, hk3]
        · simp only [hlt, ↓reduceIte]
          by_cases ha : c.incarnation.karn.active = false
          · simp only [hk3, ha, ↓reduceIte]
          · simp only [hk3, ha, Bool.true_eq_false, ↓reduceIte]
      | skip heq =>
        simp only [heq, ne_eq, not_true_eq_false, ↓reduceIte, hk3]
    -- Step 5: `next` / `max` + `ACK` / `offer_window` / `offered`
    set next1 : U64 := TcpEffect.sentNextSeq self4 built.plan end1
    set max1 : U64 := TcpEffect.sentMaxSeq self4 end1
    have hnext1_v : next1.val =
        if end1 = built.plan.seq then c.incarnation.send.next.val else max end1.val c.incarnation.send.next.val := by
      have hsn : self4.incarnation.send.next = c.incarnation.send.next := by rw [hs4_eq, hs3_eq, hs2_eq, hs1_eq]
      dsimp only [next1, TcpEffect.sentNextSeq]; rw [hsn]
      by_cases advances : ((end1 != built.plan.seq) && decide (end1 > c.incarnation.send.next)) = true
      · simp only [advances, ↓reduceIte]
        obtain ⟨used, ahead⟩ := (Bool.and_eq_true _ _).mp advances
        rw [ite_eq_right (bne_iff_ne.mp used)]
        have : c.incarnation.send.next.val < end1.val := of_decide_eq_true ahead
        exact (Nat.max_eq_left (Nat.le_of_lt this)).symm
      · have advances_f : ((end1 != built.plan.seq) && decide (end1 > c.incarnation.send.next)) = false :=
          Bool.eq_false_iff.mpr advances
        simp only [advances_f, Bool.false_eq_true, ↓reduceIte]
        by_cases empty : end1 = built.plan.seq
        · rw [ite_eq_left empty]
        · rw [ite_eq_right empty]
          have ahead : ¬ c.incarnation.send.next < end1 := by
            intro greater
            apply advances
            exact (Bool.and_eq_true _ _).mpr ⟨bne_iff_ne.mpr empty, decide_eq_true greater⟩
          exact (Nat.max_eq_right (Nat.le_of_not_gt ahead)).symm
    have hmax1_v : max1.val = max end1.val c.incarnation.send.max.val := by
      have hsm : self4.incarnation.send.max = c.incarnation.send.max := by rw [hs4_eq, hs3_eq, hs2_eq, hs1_eq]
      dsimp only [max1, TcpEffect.sentMaxSeq]; rw [hsm]
      by_cases hgt : end1 > c.incarnation.send.max
      · simp only [hgt, ↓reduceIte]; have : c.incarnation.send.max.val < end1.val := hgt; omega
      · simp only [hgt, ↓reduceIte]; have : ¬ c.incarnation.send.max.val < end1.val := hgt; omega
    have hs5_facts : self5 = { self4 with
          incarnation.ack_owed := self5.incarnation.ack_owed
          incarnation.last_ack_sent := self5.incarnation.last_ack_sent
          incarnation.timers.ack := self5.incarnation.timers.ack
          incarnation.send.next := next1
          incarnation.send.max := max1
          incarnation.recv := self5.incarnation.recv
          incarnation.congestion.cwnd := self5.incarnation.congestion.cwnd
          incarnation.ecn.reduced_until := self5.incarnation.ecn.reduced_until
          incarnation.send_cold.first_syn_ack := self5.incarnation.send_cold.first_syn_ack
          flight := self5.flight } ∧
        ((built.plan.flags &&& arrive.ACK) ≠ 0#u8 → self5.incarnation.ack_owed = false ∧ self5.incarnation.timers.ack = seq.FAR) ∧
        ((built.plan.flags &&& arrive.ACK) = 0#u8 → self5.incarnation.ack_owed = c.incarnation.ack_owed ∧ self5.incarnation.timers.ack = c.incarnation.timers.ack ∧
          self5.incarnation.recv = c.incarnation.recv) := by
      cases hack_run with
      | no_ack hack_0 =>
        exact ⟨by cases self4; simp [sentWalkAckRow, TcpEffect.sentHandshakeFields, hack_0, next1, max1], fun hne => absurd hack_0 hne,
          fun _ => ⟨by rw [hs4_eq, hs3_eq, hs2_eq, hs1_eq], by rw [hs4_eq, hs3_eq, hs2_eq, hs1_eq],
            by rw [hs4_eq, hs3_eq, hs2_eq, hs1_eq]⟩⟩
      | ack_syn hack_ne hsyn hc_ack =>
        have hf := offered_syn_fields iR iM eR eM _ self5 _ hc_ack
        refine ⟨by rw [hf], fun _ => ⟨by rw [hf], by rw [hf]⟩, fun h0 => absurd h0 hack_ne⟩
      | ack hack_ne hsyn hc_ack =>
        have hf := offered_fields iR iM eR eM _ self5 _ hc_ack
        refine ⟨by rw [hf], fun _ => ⟨by rw [hf], by rw [hf]⟩, fun h0 => absurd h0 hack_ne⟩
    obtain ⟨hs5_eq, hs5_ack_t, hs5_ack_f⟩ := hs5_facts
    have hs5_cwnd : self5.incarnation.congestion.cwnd.val ≤ self4.incarnation.congestion.cwnd.val := by
      cases hack_run with
      | no_ack _ => exact Nat.le_refl _
      | ack_syn _ _ hc_ack =>
        rw [offered_syn_fields iR iM eR eM _ self5 _ hc_ack]
        exact Nat.le_trans (sentSynAckFields_cwnd_le _ _ _) (Nat.le_refl _)
      | ack _ _ hc_ack =>
        rw [offered_fields iR iM eR eM _ self5 _ hc_ack]
    exact finish self1 self2 self3 self4 self5 self6 self7 idle tc1 tc2 end1 next1 max1
      hs1_eq hs2_eq hs3_eq hs4_eq hs5_eq hs1_keeps hs1_resend hs1_cur hidle_iff hs2_ka hs2_idle hs2_lka
      hs3_st hs3_reopen hs3_established hs3_fin hend1_v hend1_ne hnext1_v hmax1_v hs5_ack_t hs5_ack_f
      hretrans_run hsf_cold_run htail_run hs1_cold hs4_karn hs1_cong hs5_cwnd

open Classical in
theorem sent_walk_prefix {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (c c1 : conn.Conn B E) (built : output.Built)
    (h : output.Conn.sent iR iM eR eM c built now = ok c1) {P : Prop}
    (finish : ∀ (self1 self2 self3 self4 self5 self6 self7 : conn.Conn B E)
      (idle tc1 tc2 : Bool) (end1 next1 max1 : U64)
    (_hs1_eq : self1 =
      { c with
        incarnation.resend := self1.incarnation.resend, incarnation.congestion := self1.incarnation.congestion,
        incarnation.wait_v6 := 0#u128, incarnation.send_cold := self1.incarnation.send_cold, flight := self1.flight })
    (_hs2_eq : self2 = { self1 with
        incarnation.keep_alive_owed := self2.incarnation.keep_alive_owed, incarnation.probes_unanswered := self2.incarnation.probes_unanswered,
        incarnation.keep_alive_from := self2.incarnation.keep_alive_from,
        incarnation.last_keep_alive := self2.incarnation.last_keep_alive })
    (_hs3_eq : self3 = { self2 with
        incarnation.state := self3.incarnation.state, reopen := self3.reopen, incarnation.send := { self2.incarnation.send with fin := self3.incarnation.send.fin }, flight := self3.flight })
    (_hs4_eq : self4 = { self3 with incarnation.karn := self4.incarnation.karn })
    (_hs5_eq : self5 = { self4 with
        incarnation.ack_owed := self5.incarnation.ack_owed, incarnation.last_ack_sent := self5.incarnation.last_ack_sent,
        incarnation.timers := { self4.incarnation.timers with ack := self5.incarnation.timers.ack },
        incarnation.send := { self4.incarnation.send with next := next1, max := max1 }, incarnation.recv := self5.incarnation.recv,
        incarnation.congestion := { self4.incarnation.congestion with cwnd := self5.incarnation.congestion.cwnd },
        incarnation.ecn := { self4.incarnation.ecn with reduced_until := self5.incarnation.ecn.reduced_until },
        incarnation.send_cold := { self4.incarnation.send_cold with
          first_syn_ack := self5.incarnation.send_cold.first_syn_ack }, flight := self5.flight })
    (_hs1_keeps :
      (c.incarnation.resend = .No → self1.incarnation.resend = .No) ∧
      (built.plan.text = 0#u64 → output.Conn.resend_waits iR iM eR eM c built.plan = ok true →
        c.incarnation.resend = .First → self1.incarnation.resend = .First))
    (_hs1_resend : SendResendFrame c self1 built.plan)
    (_hs1_cur : self1.incarnation.congestion.recovery = c.incarnation.congestion.recovery ∧
      self1.incarnation.send_cold.timer_resent = c.incarnation.send_cold.timer_resent ∧
      self1.incarnation.send_cold.iw_sent = c.incarnation.send_cold.iw_sent ∧
      self1.incarnation.send_cold.ts_bytes = c.incarnation.send_cold.ts_bytes ∧
      self1.incarnation.send_cold.ts_bytes_at = c.incarnation.send_cold.ts_bytes_at ∧
      self1.incarnation.send_cold.prev_loss_end = c.incarnation.send_cold.prev_loss_end)
    (_hidle_iff : idle = true ↔ c.incarnation.idle = .On)
    (_hs2_ka : self2.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed ∨
      (c.incarnation.keep_alive_owed = .Owed ∧ self2.incarnation.keep_alive_owed = .No))
    (_hs2_idle : c.incarnation.idle = .On →
      (((built.plan.seq.val < c.incarnation.send.una.val ∧ built.plan.text = 0#u64 ∧ (built.plan.flags &&& arrive.FIN) = 0#u8 ∧
        TcpEffect.probing c = false) →
        self2.incarnation.keep_alive_owed = .No ∧ self2.incarnation.keep_alive_from = now ∧ 0 < self2.incarnation.probes_unanswered.val) ∧
       (¬ (built.plan.seq.val < c.incarnation.send.una.val ∧ built.plan.text = 0#u64 ∧ (built.plan.flags &&& arrive.FIN) = 0#u8 ∧
        TcpEffect.probing c = false) →
        self2.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed ∧ self2.incarnation.keep_alive_from = c.incarnation.keep_alive_from ∧
        self2.incarnation.probes_unanswered = c.incarnation.probes_unanswered ∧
        self2.incarnation.last_keep_alive = c.incarnation.last_keep_alive)) ∧
      self2.incarnation.retrans.retry_since = c.incarnation.retrans.retry_since)
    (_hs2_lka : self2.incarnation.last_keep_alive =
      if c.incarnation.idle = .On ∧ (built.plan.seq.val < c.incarnation.send.una.val ∧ built.plan.text = 0#u64 ∧
        (built.plan.flags &&& arrive.FIN) = 0#u8 ∧
        TcpEffect.probing c = false) then now
      else c.incarnation.last_keep_alive)
    (_hs3_st : self3.incarnation.state = c.incarnation.state ∨
      (c.incarnation.state = .SynReceived ∧ self3.incarnation.state = .FinWait1) ∨
      (c.incarnation.state = .Established ∧ self3.incarnation.state = .FinWait1) ∨
      (c.incarnation.state = .CloseWait ∧ self3.incarnation.state = .LastAck))
    (_hs3_reopen : self3.reopen = c.reopen ∨
      (c.reopen.from_tw = true ∧ self3.reopen.from_tw = false))
    (_hs3_established : self3.incarnation.state = .Established →
      c.incarnation.state = .Established ∧ self3.incarnation.send.fin = c.incarnation.send.fin)
    (_hs3_fin : (((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8) = true →
      c.incarnation.state = .SynReceived → self3.incarnation.state = .FinWait1)
    (_hend1_v : end1.val = built.plan.seq.val + built.plan.text.val +
      (if ((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8 then 1 else 0) +
      (if ((built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.FIN) != 0#u8 then 1 else 0))
    (_hend1_ne : end1 ≠ built.plan.seq ↔
      0 < built.plan.text.val ∨ (built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8)
    (_hnext1_v : next1.val = if end1 = built.plan.seq then c.incarnation.send.next.val
      else max end1.val c.incarnation.send.next.val)
    (_hmax1_v : max1.val = max end1.val c.incarnation.send.max.val)
    (_hs5_ack_t : (built.plan.flags &&& arrive.ACK) ≠ 0#u8 →
      self5.incarnation.ack_owed = false ∧ self5.incarnation.timers.ack = seq.FAR)
    (_hs5_ack_f : (built.plan.flags &&& arrive.ACK) = 0#u8 →
      self5.incarnation.ack_owed = c.incarnation.ack_owed ∧ self5.incarnation.timers.ack = c.incarnation.timers.ack ∧
        self5.incarnation.recv = c.incarnation.recv)
    (_retransRun : TcpEffect.SentRetransRun iR iM eR eM c self5 built.plan end1 now tc1 self6 tc2)
    (_controlRun : TcpEffect.SentSynFinColdRun iR iM eR eM self6 built.plan
      c.incarnation.send.max end1 now self7)
    (_tailRun : TcpEffect.SentTailRun iR iM eR eM self7 built.plan now idle tc2 c1)
    (_hs1_cold : self1.incarnation.send_cold.largest_flight_segment =
        c.incarnation.send_cold.largest_flight_segment ∧
      self1.incarnation.send_cold.limited_sent = c.incarnation.send_cold.limited_sent ∧
      self1.incarnation.send_cold.limited_credit = c.incarnation.send_cold.limited_credit ∧
      self1.incarnation.congestion.cwnd = c.incarnation.congestion.cwnd), P) : P := by
  apply sent_walk_prefix_karn iR iM eR eM now c c1 built h
  intro self1 self2 self3 self4 self5 self6 self7 idle tc1 tc2 end1 next1 max1
    a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 _ _ _
  exact finish self1 self2 self3 self4 self5 self6 self7 idle tc1 tc2 end1 next1 max1
    a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26

/-- A completed positive-text send records the handoff clock. A control-only
send retains the previous text-send clock. -/
theorem sent_last_send {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (old sent : conn.Conn B E) (built : output.Built)
    (run : output.Conn.sent iR iM eR eM old built now = ok sent) :
    sent.incarnation.last_send =
      if built.plan.text > 0#u64 then now else old.incarnation.last_send := by
  apply sent_walk_prefix iR iM eR eM now old sent built run
  intro self1 self2 self3 self4 self5 self6 self7 idle tc1 tc2 end1 next1 max1
    shape1 shape2 shape3 shape4 shape5 _resendNo _resendFrame _cursor _idle _probe _idleFields _lka
    _newState _reopen _established _finState _end _occupied _next _max _acked _unacked
    retransRun controlRun tailRun _hs1cold
  rw [sent_tail_frame tailRun, sent_control_frame controlRun, sent_retrans_last_send retransRun,
    shape5, shape4, shape3, shape2, shape1]

#print axioms sent_last_send

end TcpLayerTopTimersBurstSent
