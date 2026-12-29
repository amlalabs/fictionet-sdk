import FictionetLayerTcp
import TcpLayer.Effect.Output.Sent
import TcpLayer.Effect.Seq.Sub0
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
import TcpLayer.Effect.Alive.IdleSent
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Emit.Sent.ResentSpec
import TcpLayer.Lemmas.Timers.Emit.Sent.SentColdTimerEnd
import TcpLayer.Lemmas.Timers.Row.Emit.PairMemStateOfTcbsOfFourTuple
import TcpLayer.Lemmas.Timers.Tick.Calm.Mask
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Output.Resent

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerStepClock (stepped effNow step_clock_eq effNow_val stepped_clock)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option quotPrecheck false

namespace TcpLayerTopTimersRowUnsent

section Section4A_SentTotal

/-! # TcpLayerTopTimersRowUnsent: output.Conn.sent total from a built segment: resend_waits, resent, the tail, the rearm and every step (one module: the steps restate each other's matches) -/

variable {M Bf Rn Rw Ow : Type}

theorem resend_waits_total {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {row : conn.Conn Bf Rn}
    (hsack : TcpLayerSackInv.SackBoardInv (runsLaw laws) row)
    (hmss : row.incarnation.congestion.mss.val ≤ 65535)
    (hmax_lt : row.incarnation.send.max.val < seq.LIMIT.val)
    (huna_le : row.incarnation.send.una.val ≤ row.incarnation.send.max.val)
    (hspan : row.incarnation.send.max.val - row.incarnation.send.una.val ≤ 1073741826)
    (pl : output.Plan) :
    ∃ b : Bool, output.Conn.resend_waits mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row pl = ok b :=
  TcpLayerTopTimersRowEmit.resend_waits_total
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    (runsLaw laws) row pl hsack hmss huna_le hmax_lt hspan

private theorem u64_add_exists {a b : U64} (hle : a.val + b.val ≤ U64.max) :
    ∃ c : U64, a + b = ok c ∧ c.val = a.val + b.val := by
  obtain ⟨c, hc, hcv⟩ := ok_of_spec (UScalar.add_spec (x := a) (y := b) (by simpa using hle))
  exact ⟨c, hc, hcv⟩

theorem resent_total {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (start text prev_max : U64)
    (hadd : start.val < prev_max.val → start.val + text.val ≤ U64.max) :
    ∃ c1, output.Conn.resent bR bM eR eM row start text prev_max = ok c1 ∧
      c1.incarnation.state = row.incarnation.state ∧
      c1.incarnation.send = row.incarnation.send ∧
      c1.incarnation.agreed = row.incarnation.agreed ∧
      c1.incarnation.congestion.cwnd = row.incarnation.congestion.cwnd ∧
      c1.incarnation.congestion.ssthresh = row.incarnation.congestion.ssthresh ∧
      c1.incarnation.congestion.mss = row.incarnation.congestion.mss ∧
      c1.incarnation.congestion.recovery = row.incarnation.congestion.recovery ∧
      c1.incarnation.rtt = row.incarnation.rtt ∧
      c1.incarnation.recv = row.incarnation.recv ∧
      c1.incarnation.cold_mask = row.incarnation.cold_mask ∧
      c1.settings = row.settings ∧
      c1.incarnation.idle = row.incarnation.idle ∧
      c1.incarnation.last_send = row.incarnation.last_send ∧
      c1.incarnation.timers = row.incarnation.timers ∧
      c1.incarnation.keep_alive_from = row.incarnation.keep_alive_from ∧
      c1.incarnation.retrans.retry_since = row.incarnation.retrans.retry_since ∧
      c1.incarnation.keep_alive_at = row.incarnation.keep_alive_at ∧
      c1.incarnation.user_timeout_at = row.incarnation.user_timeout_at ∧
      c1.incarnation.probes_unanswered = row.incarnation.probes_unanswered ∧
      c1.incarnation.probe_answered = row.incarnation.probe_answered ∧
      c1.incarnation.retrans = row.incarnation.retrans ∧
      c1.incarnation.ecn = row.incarnation.ecn ∧
      c1.incarnation.send_cold.ts_bytes = row.incarnation.send_cold.ts_bytes ∧
      c1.incarnation.send_cold.ts_bytes_at = row.incarnation.send_cold.ts_bytes_at ∧
      c1.incarnation.send_cold.ts_offset = row.incarnation.send_cold.ts_offset ∧
      c1.incarnation.send_cold.urgent_active = row.incarnation.send_cold.urgent_active ∧
      c1.incarnation.send_cold.prev_loss_end = row.incarnation.send_cold.prev_loss_end ∧
      c1.incarnation.send_cold.limited_credit = row.incarnation.send_cold.limited_credit ∧
      c1.incarnation.send_cold.limited_sent = row.incarnation.send_cold.limited_sent ∧
      c1.incarnation.send_cold.iw_sent = row.incarnation.send_cold.iw_sent ∧
      c1.incarnation.send_cold.largest_flight_segment = row.incarnation.send_cold.largest_flight_segment ∧
      c1.incarnation.recv_cold = row.incarnation.recv_cold ∧
      c1.send_buffer = row.send_buffer ∧
      c1.recv_buffer = row.recv_buffer ∧
      c1.early = row.early ∧
      c1.sacked = row.sacked ∧
      c1.reset = row.reset ∧
      c1.reopen = row.reopen ∧
      c1.reports = row.reports ∧
      c1.now = row.now := by
  by_cases hskip : (decide (start ≥ prev_max) || decide (text = 0#u64)) = true
  · refine ⟨_, (TcpEffect.resent_effect bR bM eR eM row start text prev_max _).mpr
      (.not_resend hskip), ?_⟩
    repeat (first | exact rfl | constructor)
  · have hnskip : (decide (start ≥ prev_max) || decide (text = 0#u64)) = false :=
      Bool.eq_false_iff.mpr hskip
    have hlt : start.val < prev_max.val := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hskip
      have h1 : ¬ (prev_max.val ≤ start.val) := hskip.1
      omega
    obtain ⟨i, hi, _⟩ := u64_add_exists (hadd hlt)
    cases hres : row.incarnation.resend
    · have hnf : row.incarnation.resend ≠ .First := by rw [hres]; intro e; cases e
      have hroom : seq.sub0 row.incarnation.send_cold.room text =
          ok (core.num.U64.saturating_sub row.incarnation.send_cold.room text) := rfl
      refine ⟨_, (TcpEffect.resent_effect bR bM eR eM row start text prev_max _).mpr
        (.other hnskip hi hnf hroom), ?_⟩
      repeat (first | exact rfl | constructor)
    · refine ⟨_, (TcpEffect.resent_effect bR bM eR eM row start text prev_max _).mpr
        (.first hnskip hi hres), ?_⟩
      repeat (first | exact rfl | constructor)
    · have hnf : row.incarnation.resend ≠ .First := by rw [hres]; intro e; cases e
      have hroom : seq.sub0 row.incarnation.send_cold.room text =
          ok (core.num.U64.saturating_sub row.incarnation.send_cold.room text) := rfl
      refine ⟨_, (TcpEffect.resent_effect bR bM eR eM row start text prev_max _).mpr
        (.other hnskip hi hnf hroom), ?_⟩
      repeat (first | exact rfl | constructor)

theorem coldMaskSound_of {Bf Rn : Type} {r r' : conn.Conn Bf Rn}
    (hcm : ColdMaskSound r)
    (hmask : r'.incarnation.cold_mask = r.incarnation.cold_mask)
    (htx : coldTx r' = coldTx r)
    (hrx : coldRx r' = true → coldRx r = true) :
    ColdMaskSound r' := by
  constructor
  · intro h
    change (r'.incarnation.cold_mask.val &&& conn.COLD_TX.val) ≠ 0
    rw [hmask]; exact hcm.1 (by rwa [← htx])
  · intro h
    change (r'.incarnation.cold_mask.val &&& conn.COLD_RX.val) ≠ 0
    rw [hmask]; exact hcm.2 (hrx h)

/-- Arming retransmission can clear receive cold reasons and keeps the mask sound. -/
theorem sent_arm_preserves_cold_mask {B E : Type}
    (c self5 selfMid : conn.Conn B E) (plan : output.Plan)
    (endSeq now rto : U64) (timerMid : Bool)
    (hcmsM : ColdMaskSound selfMid) :
    ColdMaskSound (TcpEffect.sentArmRow c self5 selfMid plan endSeq now rto timerMid) := by
  refine ⟨hcmsM.1, fun hcr => hcmsM.2 ?_⟩
  have hr1_le : (TcpEffect.sentArmFields c self5 selfMid plan endSeq now rto timerMid).retrans.r1_advised = true →
      selfMid.incarnation.retrans.r1_advised = true := by
    unfold TcpEffect.sentArmFields
    by_cases hc1 : ((endSeq != plan.seq) && (decide (self5.incarnation.timers.retransmit = seq.FAR) ||
        decide (c.incarnation.send.max = self5.incarnation.send.una))) = true
    · simp only [hc1, ↓reduceIte]
      cases hfh : selfMid.incarnation.retrans.first_handoff with
      | None =>
        dsimp only
        by_cases hc2 : ((decide (selfMid.incarnation.timers.retransmit = seq.FAR) ||
            selfMid.incarnation.ecn.timer_hold) &&
            decide (c.incarnation.send.max = selfMid.incarnation.send.una)) = true
        · simp only [hc2, ↓reduceIte]; intro h; cases h
        · simp only [hc2, Bool.false_eq_true, ↓reduceIte]; exact id
      | Deferred => dsimp only; exact id
    · simp only [hc1, Bool.false_eq_true, ↓reduceIte]
      by_cases hc3 : (((endSeq != plan.seq) && decide (plan.seq = self5.incarnation.send.una)) &&
          decide (plan.seq < c.incarnation.send.max)) = true
      · simp only [hc3, ↓reduceIte]
        by_cases hc4 : core.num.U64.saturating_add now rto > selfMid.incarnation.timers.retransmit <;>
          simp [hc4]
      · simp only [hc3, Bool.false_eq_true, ↓reduceIte]; exact id
  unfold coldRx at hcr ⊢
  dsimp only [TcpEffect.sentArmRow] at hcr
  cases hr1 : (TcpEffect.sentArmFields c self5 selfMid plan endSeq now rto timerMid).retrans.r1_advised
  · rw [hr1] at hcr
    cases selfMid.incarnation.retrans.r1_advised
    · exact hcr
    · simp only [Bool.true_or, Bool.or_true]
  · simp only [hr1_le hr1, Bool.true_or, Bool.or_true]

private theorem syn_of_syn_fin_syn (flags : U8)
    (h : ((flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) ≠ 0#u8) :
    (flags &&& arrive.SYN) ≠ 0#u8 := by
  intro hz
  apply h
  have h1 : arrive.SYN = 2#u8 := by simp [arrive.SYN_eq]
  have h2 : arrive.FIN = 1#u8 := by simp [arrive.FIN_eq]
  rw [h1] at hz
  rw [h1, h2]
  apply UScalar.eq_of_val_eq
  have hzv : (flags &&& 2#u8).val = 0 := congrArg UScalar.val hz
  have hband : (flags &&& 2#u8).val = flags.val &&& 2 := rfl
  have hband2 : ((flags &&& (2#u8 ||| 1#u8)) &&& 2#u8).val = (flags.val &&& (2 ||| 1)) &&& 2 := rfl
  rw [hband] at hzv
  rw [hband2]
  rw [Nat.and_assoc, show (2 ||| 1) &&& 2 = 2 from by decide]
  exact hzv

private theorem fromU64Bool_val (b : Bool) :
    (core.convert.num.FromU64Bool.from b).val = if b then 1 else 0 := by
  cases b <;> rfl

theorem sent_cold_preserves_idle {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {row row' : conn.Conn B E} {pl : output.Plan} {prev_max endSeq now : U64}
    (h : output.Conn.sent_cold bR bM eR eM row pl prev_max endSeq now = ok row') :
    row'.incarnation.idle = row.incarnation.idle := by
  have htail : ∀ {r0 r1 : conn.Conn B E},
      TcpLayerTopTimersEmitSent.sentColdTail bR bM eR eM r0 pl prev_max endSeq now = ok r1 →
      r0.incarnation.idle = row.incarnation.idle →
      r1.incarnation.idle = row.incarnation.idle := by
    intro r0 r1 ht hr0
    unfold TcpLayerTopTimersEmitSent.sentColdTail at ht
    obtain ⟨s1, hs1, ht⟩ := bind_ok_inv ht
    have hs1_id : s1.incarnation.idle = r0.incarnation.idle := by
      split at hs1
      · rw [TcpLayerTopTimersEmitSent.sent_zwp_spec] at hs1
        obtain rfl := ok_inj hs1
        split
        · rfl
        · dsimp only; split <;> rfl
      · obtain rfl := ok_inj hs1; rfl
    obtain ⟨⟨_, _⟩, _, ht⟩ := bind_ok_inv ht; simp only [uncurry_apply_pair] at ht
    obtain ⟨_, _, ht⟩ := bind_ok_inv ht
    obtain ⟨_, _, ht⟩ := bind_ok_inv ht
    obtain ⟨s2, hs2, ht⟩ := bind_ok_inv ht
    have hs2_id : s2.incarnation.idle = s1.incarnation.idle := by
      split at hs2
      · obtain ⟨hs2_eq, _⟩ := TcpLayerTopTimersTickCalmMask.refresh_cold_mask_sound bR bM eR eM _ _ hs2
        rw [hs2_eq]
      · obtain rfl := ok_inj hs2; rfl
    obtain ⟨⟨_, _⟩, _, ht⟩ := bind_ok_inv ht; simp only [uncurry_apply_pair] at ht
    obtain ⟨_, _, ht⟩ := bind_ok_inv ht
    obtain ⟨_, _, ht⟩ := bind_ok_inv ht
    obtain ⟨_, _, ht⟩ := bind_ok_inv ht
    obtain ⟨_, _, ht⟩ := bind_ok_inv ht
    obtain ⟨_, _, ht⟩ := bind_ok_inv ht
    obtain ⟨_, _, ht⟩ := bind_ok_inv ht
    obtain ⟨⟨_, _⟩, _, ht⟩ := bind_ok_inv ht; simp only [uncurry_apply_pair] at ht
    split at ht
    · obtain ⟨_, _, ht⟩ := bind_ok_inv ht
      split at ht
      · obtain rfl := ok_inj ht; exact hs2_id.trans (hs1_id.trans hr0)
      · obtain ⟨_, _, ht⟩ := bind_ok_inv ht; obtain rfl := ok_inj ht; exact hs2_id.trans (hs1_id.trans hr0)
    · obtain rfl := ok_inj ht; exact hs2_id.trans (hs1_id.trans hr0)
  obtain ⟨_, hcnt⟩ := TcpLayerTopTimersEmitSent.sent_cold_counted bR bM eR eM h
  rw [TcpLayerTopTimersEmitSent.sent_cold_eq bR bM eR eM row pl prev_max endSeq now hcnt] at h
  split at h
  · split at h
    · obtain rfl := ok_inj h; rfl
    · exact htail h rfl
  · exact htail h rfl

theorem conn_mk_eta {Bf Rn : Type} (c : conn.Conn Bf Rn) :
    ({
      incarnation := {
        state := c.incarnation.state,
        ack_owed := c.incarnation.ack_owed,
        idle := c.incarnation.idle,
        resend := c.incarnation.resend,
        keep_alive_owed := c.incarnation.keep_alive_owed,
        ts_recent := c.incarnation.ts_recent,
        cold_mask := c.incarnation.cold_mask,
        has_rx_ack_window := c.incarnation.has_rx_ack_window,
        last_rx_ack_window := c.incarnation.last_rx_ack_window,
        last_ack_sent := c.incarnation.last_ack_sent,
        last_send := c.incarnation.last_send,
        ends := c.incarnation.ends,
        tx_base_sum := c.incarnation.tx_base_sum,
        tx_max_len := c.incarnation.tx_max_len,
        agreed := c.incarnation.agreed,
        timers := {
          retransmit := c.incarnation.timers.retransmit,
          persist := c.incarnation.timers.persist,
          time_wait := c.incarnation.timers.time_wait,
          ack := c.incarnation.timers.ack,
          idle := c.incarnation.timers.idle,
          wake := c.incarnation.timers.wake
        },
        send := c.incarnation.send,
        recv := c.incarnation.recv,
        congestion := c.incarnation.congestion,
        wait_v6 := c.incarnation.wait_v6,
        rtt := c.incarnation.rtt,
        min_rtt_sample := c.incarnation.min_rtt_sample,
        rtt_config := c.incarnation.rtt_config,
        opened := c.incarnation.opened,
        isn := c.incarnation.isn,
        probes_unanswered := c.incarnation.probes_unanswered,
        probe_answered := c.incarnation.probe_answered,
        last_heard := c.incarnation.last_heard,
        idle_timeout_from := c.incarnation.idle_timeout_from,
        keep_alive_from := c.incarnation.keep_alive_from,
        last_keep_alive := c.incarnation.last_keep_alive,
        keep_alive_at := c.incarnation.keep_alive_at,
        user_timeout_at := c.incarnation.user_timeout_at,
        ended := c.incarnation.ended,
        soft_error := c.incarnation.soft_error,
        retrans := c.incarnation.retrans,
        karn := c.incarnation.karn,
        challenge := c.incarnation.challenge,
        ecn := c.incarnation.ecn,
        send_cold := c.incarnation.send_cold,
        recv_cold := c.incarnation.recv_cold,
        cc := c.incarnation.cc,
        tw_at_far := c.incarnation.tw_at_far,
        isn_chosen_at := c.incarnation.isn_chosen_at
      },
      recovery_exit := c.recovery_exit,
      settings := c.settings,
      next_rtt_config := c.next_rtt_config,
      orphaned := c.orphaned,
      owes := c.owes,
      changed := c.changed,
      now := c.now,
      bound := c.bound,
      listener_port := c.listener_port,
      reset := c.reset,
      generation := c.generation,
      reports := c.reports,
      reopen := c.reopen,
      sacked := c.sacked,
      flight := c.flight,
      send_buffer := c.send_buffer,
      recv_buffer := c.recv_buffer,
      early := c.early
    } : conn.Conn Bf Rn) = c := rfl

theorem sent_step2_total {Bf Rn : Type}
    (bR : core.convert.AsRef Bf (Slice U8)) (bM : core.convert.AsMut Bf (Slice U8))
    (eR : core.convert.AsRef Rn (Slice assemble.Run)) (eM : core.convert.AsMut Rn (Slice assemble.Run))
    (row : conn.Conn Bf Rn) (b : output.Built) (now : U64) (self1 : conn.Conn Bf Rn)
    (idle : Bool)
    (hcold : ColdMaskSound row)
    (h1_rest :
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
      self1.incarnation.send_cold.sack_dups = row.incarnation.send_cold.sack_dups ∧
      self1.incarnation.recv_cold = row.incarnation.recv_cold ∧
      self1.send_buffer = row.send_buffer ∧
      self1.recv_buffer = row.recv_buffer ∧
      self1.early = row.early ∧
      self1.sacked = row.sacked ∧
      self1.reopen = row.reopen ∧
      self1.now = row.now) :
  ∃ self2, (if idle then alive.Conn.idle_sent bR bM eR eM self1 b.plan now else ok self1) = ok self2 ∧
    self2.incarnation.state = row.incarnation.state ∧
    self2.incarnation.send = row.incarnation.send ∧
    self2.incarnation.agreed = row.incarnation.agreed ∧
    self2.incarnation.congestion.mss = row.incarnation.congestion.mss ∧
    self2.incarnation.congestion.recovery = row.incarnation.congestion.recovery ∧
    self2.incarnation.rtt = row.incarnation.rtt ∧
    self2.incarnation.recv = row.incarnation.recv ∧
    self2.incarnation.cold_mask = row.incarnation.cold_mask ∧
    self2.settings = row.settings ∧
    self2.incarnation.idle = row.incarnation.idle ∧
    self2.incarnation.last_send = row.incarnation.last_send ∧
    self2.incarnation.timers = row.incarnation.timers ∧
    self2.incarnation.retrans = row.incarnation.retrans ∧
    self2.incarnation.ecn = row.incarnation.ecn ∧
    self2.incarnation.send_cold.urgent_active = row.incarnation.send_cold.urgent_active ∧
    self2.incarnation.send_cold.prev_loss_end = row.incarnation.send_cold.prev_loss_end ∧
    self2.incarnation.send_cold.sack_dups = row.incarnation.send_cold.sack_dups ∧
    self2.incarnation.recv_cold = row.incarnation.recv_cold ∧
    self2.send_buffer = row.send_buffer ∧
    self2.recv_buffer = row.recv_buffer ∧
    self2.early = row.early ∧
    self2.sacked = row.sacked ∧
    self2.reopen = row.reopen ∧
    self2.now = row.now ∧
    ColdMaskSound self2 := by
  rcases h1_rest with ⟨hs1_st, hs1_snd, hs1_ag, hs1_mss, hs1_rec, hs1_rtt, hs1_rcv,
    hs1_cm, hs1_set, hs1_id, hs1_ls, hs1_tm, hs1_rt, hs1_ecn, hs1_ua, hs1_pl, hs1_sd, hs1_rc,
    hs1_sb, hs1_rb, hs1_ea, hs1_sk, hs1_reo, hs1_now⟩
  have hcm1 : ColdMaskSound self1 := coldMaskSound_of hcold hs1_cm
    (by unfold coldTx conn.Conn.tos conn.Conn.hop_limit; simp [hs1_set, hs1_ag, hs1_ecn, hs1_ua, hs1_pl, hs1_rec, hs1_st, hs1_snd, hs1_ea, hs1_sk])
    (fun h => by unfold coldRx at h ⊢; simpa [hs1_ua, hs1_pl, hs1_sd, hs1_rec, hs1_sk, hs1_reo, hs1_rt, hs1_ecn, hs1_ag, hs1_set, hs1_rc] using h)
  cases hi : idle
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨self1, rfl, hs1_st, hs1_snd, hs1_ag, hs1_mss, hs1_rec, hs1_rtt, hs1_rcv, hs1_cm,
      hs1_set, hs1_id, hs1_ls, hs1_tm, hs1_rt, hs1_ecn, hs1_ua, hs1_pl, hs1_sd, hs1_rc, hs1_sb,
      hs1_rb, hs1_ea, hs1_sk, hs1_reo, hs1_now, hcm1⟩
  · simp only [↓reduceIte, TcpEffect.idle_sent_eq bR bM eR eM self1 b.plan now]
    refine ⟨_, rfl, hs1_st, hs1_snd, hs1_ag, hs1_mss, hs1_rec, hs1_rtt, hs1_rcv, hs1_cm,
      hs1_set, hs1_id, hs1_ls, hs1_tm, hs1_rt, hs1_ecn, hs1_ua, hs1_pl, hs1_sd, hs1_rc, hs1_sb,
      hs1_rb, hs1_ea, hs1_sk, hs1_reo, hs1_now, coldMaskSound_of hcm1 rfl ?_ ?_⟩
    · unfold coldTx conn.Conn.tos conn.Conn.hop_limit conn.Conn.ecn conn.Conn.agreed
        conn.Conn.send_cold conn.Conn.congestion conn.Conn.state conn.Conn.send conn.Conn.early
      simp [hs1_set, hs1_ag, hs1_ecn, hs1_ua, hs1_pl, hs1_rec, hs1_st, hs1_snd, hs1_ea, hs1_sk]
    · intro h
      unfold coldRx conn.Conn.send_cold conn.Conn.congestion conn.Conn.sacked conn.Conn.reopen
        conn.Conn.retrans conn.Conn.ecn conn.Conn.agreed conn.Conn.recv_cold at h ⊢
      simpa [hs1_ua, hs1_pl, hs1_rec, hs1_sk, hs1_reo, hs1_rt, hs1_ecn, hs1_ag, hs1_set, hs1_rc] using h

theorem sent_step3_total {Bf Rn : Type}
    (bR : core.convert.AsRef Bf (Slice U8)) (bM : core.convert.AsMut Bf (Slice U8))
    (eR : core.convert.AsRef Rn (Slice assemble.Run)) (eM : core.convert.AsMut Rn (Slice assemble.Run))
    (row : conn.Conn Bf Rn) (b : output.Built) (syn_fin : U8) (self2 : conn.Conn Bf Rn)
    (hft : HasFourTuple row.state)
    (hp_add_le : b.plan.seq.val + b.plan.text.val + 2 ≤ U64.max)
    (h2_rest :
      self2.incarnation.state = row.incarnation.state ∧
      self2.incarnation.send = row.incarnation.send ∧
      self2.incarnation.agreed = row.incarnation.agreed ∧
      self2.incarnation.congestion.mss = row.incarnation.congestion.mss ∧
      self2.incarnation.congestion.recovery = row.incarnation.congestion.recovery ∧
      self2.incarnation.rtt = row.incarnation.rtt ∧
      self2.incarnation.recv = row.incarnation.recv ∧
      self2.incarnation.cold_mask = row.incarnation.cold_mask ∧
      self2.settings = row.settings ∧
      self2.incarnation.idle = row.incarnation.idle ∧
      self2.incarnation.last_send = row.incarnation.last_send ∧
      self2.incarnation.timers = row.incarnation.timers ∧
      self2.incarnation.retrans = row.incarnation.retrans ∧
      self2.incarnation.ecn = row.incarnation.ecn ∧
      self2.incarnation.send_cold.urgent_active = row.incarnation.send_cold.urgent_active ∧
      self2.incarnation.send_cold.prev_loss_end = row.incarnation.send_cold.prev_loss_end ∧
      self2.incarnation.recv_cold = row.incarnation.recv_cold ∧
      self2.send_buffer = row.send_buffer ∧
      self2.recv_buffer = row.recv_buffer ∧
      self2.early = row.early ∧
      self2.sacked = row.sacked ∧
      self2.reopen = row.reopen ∧
      self2.now = row.now ∧
      ColdMaskSound self2) :
  ∃ (self3 : conn.Conn Bf Rn) (end1 : U64), (if syn_fin = 0#u8 then do
      let end1 ← b.plan.seq + b.plan.text
      ok (self2, end1)
    else do
      let i1 ← lift (syn_fin &&& arrive.FIN)
      let fin ← lift (core.convert.num.FromU64Bool.from (i1 != 0#u8))
      let i2 ← lift (syn_fin &&& arrive.SYN)
      let syn ← lift (core.convert.num.FromU64Bool.from (i2 != 0#u8))
      let self4 ← if fin != 0#u64 then do
          let i3 ← b.plan.seq + b.plan.text
          output.Conn.after_fin_sent bR bM eR eM { self2 with
            incarnation := { self2.incarnation with
              send := { self2.incarnation.send with fin := conn.Fin.Sent i3 } } }
        else ok self2
      let i3 ← b.plan.seq + b.plan.text
      let i4 ← i3 + syn
      let end1 ← i4 + fin
      ok (self4, end1)) = ok (self3, end1) ∧
    end1.val ≤ b.plan.seq.val + b.plan.text.val + 2 ∧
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
    ColdMaskSound self3 := by
  rcases h2_rest with ⟨hs2_st, hs2_snd, hs2_ag, hs2_mss, hs2_rec, hs2_rtt, hs2_rcv, hs2_cm,
    hs2_set, hs2_id, hs2_ls, hs2_tm, hs2_rt, hs2_ecn, hs2_ua, hs2_pl, hs2_rc, hs2_sb, hs2_rb,
    hs2_ea, hs2_sk, _hs2_reo, hs2_now, hcm2⟩
  obtain ⟨baseEnd, hbase, hbase_v⟩ := u64_add_exists (by omega : b.plan.seq.val + b.plan.text.val ≤ U64.max)
  by_cases hsf0 : syn_fin = 0#u8
  · simp only [hsf0, ↓reduceIte, hbase, bind_ok]
    refine ⟨self2, baseEnd, rfl, by omega, by rwa [hs2_st], ?_, ?_, ?_, ?_, ?_, hs2_ag, hs2_mss,
      hs2_rec, hs2_rtt, hs2_rcv, hs2_cm, hs2_set, hs2_id, hs2_ls, hs2_tm, hs2_rt, hs2_ecn, hs2_ua,
      hs2_pl, hs2_rc, hs2_sb, hs2_rb, hs2_ea, hs2_sk, hs2_now, hcm2⟩ <;> simp [hs2_snd]
  · set fin : U64 := core.convert.num.FromU64Bool.from ((syn_fin &&& arrive.FIN) != 0#u8)
    set syn : U64 := core.convert.num.FromU64Bool.from ((syn_fin &&& arrive.SYN) != 0#u8)
    have hfin_le : fin.val ≤ 1 := by simp [fin, fromU64Bool_val]; split <;> omega
    have hsyn_le : syn.val ≤ 1 := by simp [syn, fromU64Bool_val]; split <;> omega
    obtain ⟨i4, hi4, hi4_v⟩ := u64_add_exists (by omega : baseEnd.val + syn.val ≤ U64.max)
    obtain ⟨end1, hend1, hend1_v⟩ := u64_add_exists (by omega : i4.val + fin.val ≤ U64.max)
    have hs4_ex : ∃ self4, (if fin != 0#u64 then do
          let i3 ← b.plan.seq + b.plan.text
          output.Conn.after_fin_sent bR bM eR eM { self2 with
            incarnation := { self2.incarnation with
              send := { self2.incarnation.send with fin := conn.Fin.Sent i3 } } }
        else ok self2) = ok self4 ∧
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
      by_cases hfin0 : (fin != 0#u64) = true
      · simp only [hfin0, ↓reduceIte, hbase, bind_ok,
          TcpLayerTopTimersEmitSent.after_fin_sent_spec]
        have hft_after : HasFourTuple (match self2.incarnation.state with
            | .SynReceived | .Established => conn.State.FinWait1
            | .CloseWait => conn.State.LastAck
            | s => s) := by
          have hst2 : HasFourTuple self2.incarnation.state := by rwa [hs2_st]
          cases hst : self2.incarnation.state <;> simp [HasFourTuple, hst] at hst2 ⊢
        refine ⟨_, rfl, hft_after, ?_, ?_, ?_, ?_, ?_, hs2_ag, hs2_mss, hs2_rec, hs2_rtt,
          hs2_rcv, hs2_cm, hs2_set, hs2_id, hs2_ls, hs2_tm, hs2_rt, hs2_ecn, hs2_ua, hs2_pl,
          hs2_rc, hs2_sb, hs2_rb, hs2_ea, hs2_sk, hs2_now, coldMaskSound_of hcm2 rfl ?_ ?_⟩
        · simp [hs2_snd]
        · simp [hs2_snd]
        · simp [hs2_snd]
        · simp [hs2_snd]
        · simp [hs2_snd]
        · unfold coldTx
          cases hst : self2.incarnation.state <;> simp [hst, hs2_st]
        · intro h
          unfold coldRx at h ⊢
          have hreo : (match self2.incarnation.state with
              | .SynReceived => { self2.reopen with from_tw := false }
              | _ => self2.reopen).from_tw = true → self2.reopen.from_tw = true := by
            cases self2.incarnation.state <;> simp
          simpa [Bool.or_eq_true] using by
            rcases by simpa [Bool.or_eq_true] using h with
              ((((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h0))))))))
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h1))))))))
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h2)))))))
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h3))))))
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hreo h4))))))
            · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h5))))
            · exact Or.inl (Or.inl (Or.inl (Or.inr h6)))
            · exact Or.inl (Or.inl (Or.inr h7))
            · exact Or.inl (Or.inr h8)
            · exact Or.inr h9
      · simp only [hfin0, Bool.false_eq_true, ↓reduceIte]
        refine ⟨self2, rfl, by rwa [hs2_st], ?_, ?_, ?_, ?_, ?_, hs2_ag, hs2_mss, hs2_rec,
          hs2_rtt, hs2_rcv, hs2_cm, hs2_set, hs2_id, hs2_ls, hs2_tm, hs2_rt, hs2_ecn, hs2_ua,
          hs2_pl, hs2_rc, hs2_sb, hs2_rb, hs2_ea, hs2_sk, hs2_now, hcm2⟩ <;> simp [hs2_snd]
    obtain ⟨self4, hs4_eq, hs4_rest⟩ := hs4_ex
    dsimp only [fin] at hs4_eq hend1
    dsimp only [syn] at hi4
    simp only [hsf0, Bool.false_eq_true, ↓reduceIte, lift, bind_ok]
    rw [hs4_eq, bind_ok, hbase, bind_ok, hi4, bind_ok, hend1, bind_ok]
    exact ⟨self4, end1, rfl, by omega, hs4_rest⟩

theorem sent_step5_offered_syn_total {mem : memory.Memory M Bf Rn Rw Ow}
    (row : conn.Conn Bf Rn) (b : output.Built)
    (i1_s5 i2_s5 i4 : U64) (self4 : conn.Conn Bf Rn)
    (hnxt_lt : row.recv.next.val < seq.LIMIT.val - 1)
    (hs4_rcv : self4.incarnation.recv = row.incarnation.recv)
    (hcm_b5 : ColdMaskSound { self4 with
      incarnation := { self4.incarnation with
        ack_owed := false,
        last_ack_sent := self4.incarnation.recv.next,
        timers := { self4.incarnation.timers with ack := i4 },
        send := { self4.incarnation.send with next := i1_s5, max := i2_s5 },
        recv := { self4.incarnation.recv with unacknowledged := 0#u8 } } }) :
    ∃ edge' : U64, arrive.Conn.offered_syn mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { self4 with
        incarnation := { self4.incarnation with
          ack_owed := false,
          last_ack_sent := self4.incarnation.recv.next,
          timers := { self4.incarnation.timers with ack := i4 },
          send := { self4.incarnation.send with next := i1_s5, max := i2_s5 },
          recv := { self4.incarnation.recv with unacknowledged := 0#u8 },
          send_cold := { self4.incarnation.send_cold with first_syn_ack := conn.FirstSynAck.Gone } } } b.window =
      ok { self4 with
        incarnation := { self4.incarnation with
          ack_owed := false,
          last_ack_sent := self4.incarnation.recv.next,
          timers := { self4.incarnation.timers with ack := i4 },
          send := { self4.incarnation.send with next := i1_s5, max := i2_s5 },
          recv := { self4.incarnation.recv with unacknowledged := 0#u8, edge := edge' },
          send_cold := { self4.incarnation.send_cold with first_syn_ack := conn.FirstSynAck.Gone } } } ∧
      ColdMaskSound { self4 with
        incarnation := { self4.incarnation with
          ack_owed := false,
          last_ack_sent := self4.incarnation.recv.next,
          timers := { self4.incarnation.timers with ack := i4 },
          send := { self4.incarnation.send with next := i1_s5, max := i2_s5 },
          recv := { self4.incarnation.recv with unacknowledged := 0#u8, edge := edge' },
          send_cold := { self4.incarnation.send_cold with first_syn_ack := conn.FirstSynAck.Gone } } } := by
  let bR := mem.coreconvertAsRefSelf_BufferSliceU8Inst
  let bM := mem.coreconvertAsMutSelf_BufferSliceU8Inst
  let eR := mem.coreconvertAsRefSelf_RunsSliceRunInst
  let eM := mem.coreconvertAsMutSelf_RunsSliceRunInst
  set base5 : conn.Conn Bf Rn := { self4 with
    incarnation := { self4.incarnation with
      ack_owed := false,
      last_ack_sent := self4.incarnation.recv.next,
      timers := { self4.incarnation.timers with ack := i4 },
      send := { self4.incarnation.send with next := i1_s5, max := i2_s5 },
      recv := { self4.incarnation.recv with unacknowledged := 0#u8 },
      send_cold := { self4.incarnation.send_cold with first_syn_ack := conn.FirstSynAck.Gone } } }
  obtain ⟨edge', hoff, -⟩ := TcpLayerTopTimersEmitSent.offered_syn_spec bR bM eR eM
    base5 b.window (by simpa [base5, hs4_rcv] using hnxt_lt)
  dsimp only [bR, bM, eR, eM] at hoff
  exact ⟨edge', hoff, coldMaskSound_of hcm_b5 rfl (by unfold coldTx; rfl) (fun h => by unfold coldRx at h ⊢; exact h)⟩

theorem sent_step5_offered_total {mem : memory.Memory M Bf Rn Rw Ow}
    (row : conn.Conn Bf Rn) (b : output.Built)
    (i1_s5 i2_s5 i4 : U64) (self4 : conn.Conn Bf Rn)
    (hrsh : row.agreed.receive_shift.val ≤ 14)
    (hnxt_lt : row.recv.next.val < seq.LIMIT.val - 1)
    (hs4_ag : self4.incarnation.agreed = row.incarnation.agreed)
    (hs4_rcv : self4.incarnation.recv = row.incarnation.recv)
    (hcm_b5 : ColdMaskSound { self4 with
      incarnation := { self4.incarnation with
        ack_owed := false,
        last_ack_sent := self4.incarnation.recv.next,
        timers := { self4.incarnation.timers with ack := i4 },
        send := { self4.incarnation.send with next := i1_s5, max := i2_s5 },
        recv := { self4.incarnation.recv with unacknowledged := 0#u8 } } }) :
    ∃ edge' : U64, arrive.Conn.offered mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { self4 with
        incarnation := { self4.incarnation with
          ack_owed := false,
          last_ack_sent := self4.incarnation.recv.next,
          timers := { self4.incarnation.timers with ack := i4 },
          send := { self4.incarnation.send with next := i1_s5, max := i2_s5 },
          recv := { self4.incarnation.recv with unacknowledged := 0#u8 } } } b.window =
      ok { self4 with
        incarnation := { self4.incarnation with
          ack_owed := false,
          last_ack_sent := self4.incarnation.recv.next,
          timers := { self4.incarnation.timers with ack := i4 },
          send := { self4.incarnation.send with next := i1_s5, max := i2_s5 },
          recv := { self4.incarnation.recv with unacknowledged := 0#u8, edge := edge' } } } ∧
      ColdMaskSound { self4 with
        incarnation := { self4.incarnation with
          ack_owed := false,
          last_ack_sent := self4.incarnation.recv.next,
          timers := { self4.incarnation.timers with ack := i4 },
          send := { self4.incarnation.send with next := i1_s5, max := i2_s5 },
          recv := { self4.incarnation.recv with unacknowledged := 0#u8, edge := edge' } } } := by
  let bR := mem.coreconvertAsRefSelf_BufferSliceU8Inst
  let bM := mem.coreconvertAsMutSelf_BufferSliceU8Inst
  let eR := mem.coreconvertAsRefSelf_RunsSliceRunInst
  let eM := mem.coreconvertAsMutSelf_RunsSliceRunInst
  set base5 : conn.Conn Bf Rn := { self4 with
    incarnation := { self4.incarnation with
      ack_owed := false,
      last_ack_sent := self4.incarnation.recv.next,
      timers := { self4.incarnation.timers with ack := i4 },
      send := { self4.incarnation.send with next := i1_s5, max := i2_s5 },
      recv := { self4.incarnation.recv with unacknowledged := 0#u8 } } }
  obtain ⟨edge', hoff, -⟩ := TcpLayerTopTimersEmitSent.offered_spec bR bM eR eM
    base5 b.window (by simpa [base5, hs4_ag] using hrsh) (by simpa [base5, hs4_rcv] using hnxt_lt)
  dsimp only [bR, bM, eR, eM] at hoff
  exact ⟨edge', hoff, coldMaskSound_of hcm_b5 rfl (by unfold coldTx; rfl) (fun h => by unfold coldRx at h ⊢; exact h)⟩

end Section4A_SentTotal
end TcpLayerTopTimersRowUnsent
