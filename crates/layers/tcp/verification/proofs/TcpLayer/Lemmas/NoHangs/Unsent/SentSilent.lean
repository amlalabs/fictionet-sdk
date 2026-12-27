import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Walk
import TcpLayer.Lemmas.NoHangs.Unsent.SentTupBuffer

/-! # What one `Conn::sent` does to the row parts `nhSilent` reads

`sent_silent`: from a run of `output.Conn.sent` on a row `c` at `now`
(`crates/layers/tcp/src/output.rs`, `Conn::sent`), the row `c1` it leaves owes
again only if `c` owed; an ACK sent clears the ACK owed and its timer; the
reopen mark and the probe answer only clear; the retransmission timer and
(with the probe answer kept) the idle timer reached at `now` do not rise;
the TIME-WAIT timer, the state's step, the deferral bit, the reset, the
ISN and ISS are kept; a keep-alive owed only clears, and clears when the
segment is the keep-alive; the resend obligation and HighRxt move as
`SendResendFrame` says. Read off the same walk as `sent_walk`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopTimersBurst TcpLayerTopTimersBurstRows TcpLayerTopTimersBurstSent
open TcpLayerStepClock

open TcpLayerScoreboard (ok_inj bind_ok_inv)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerNoHangs

/-- The `owes` a tuple of `sent` carries. -/
def tupOwes {B E : Type} : SentTup B E → Bool
  | (_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, owes, _, _, _, _, _, _, _, _, _, _, _, _, _, _) => owes

/-- `tupOwes` reads the `owes` place. -/
theorem tupOwes_mk {B E : Type} (t : SentTup B E) :
    tupOwes t = t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 := by
  rcases t with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rfl

/-- The row a tuple answers has the tuple's `owes`. -/
theorem tupToConn_owes {B E : Type} (t : SentTup B E) :
    (tupToConn t).owes = tupOwes t := by
  rcases t with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rfl

/-- The tuple step of `sent` keeps `owes`. -/
theorem sent_tup_owes {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (self5 : conn.Conn B E) (plan : output.Plan) (end1 prev_max now : U64) (tc_in : Bool)
    (tup : SentTup B E)
    (htup : sentTupStep iR iM eR eM self5 plan end1 prev_max now tc_in = ok tup) :
    (tupToConn tup).owes = self5.owes := by
  unfold sentTupStep at htup
  split at htup
  · obtain ⟨_, _, htup⟩ := bind_ok_inv htup
    obtain ⟨tup2, htup2, htup⟩ := bind_ok_inv htup
    have h2 : (tupToConn tup2).owes = self5.owes := by
      split at htup2
      · obtain ⟨largest, _, htup2⟩ := bind_ok_inv htup2
        simp only [lift, bind_ok] at htup2
        obtain ⟨self6_t, hs6_t, htup2⟩ := bind_ok_inv htup2
        have h6s : self6_t.owes = self5.owes := by
          split at hs6_t
          · rw [(sent_cold_fields iR iM eR eM
              { self5 with incarnation.send_cold.largest_flight_segment := largest }
              self6_t plan prev_max end1 now hs6_t).1]
          · rw [← ok_inj hs6_t]
        obtain ⟨⟨_, _⟩, _, htup2⟩ := bind_ok_inv htup2; simp only [uncurry_apply_pair] at htup2
        rw [← ok_inj htup2]
        exact h6s
      · rw [← ok_inj htup2]; rfl
    rcases tup2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    simp only [uncurry_apply_pair] at htup
    obtain ⟨⟨_, _, _, _, _⟩, _, htup⟩ := bind_ok_inv htup; simp only [uncurry_apply_pair] at htup
    rw [← ok_inj htup, tupToConn_owes, tupOwes_mk]
    rw [tupToConn_owes, tupOwes_mk] at h2
    dsimp only at h2 ⊢
    rw [h2]
  · rw [← ok_inj htup]; rfl

/-- What one `Conn::sent` of `plan` at `now` does to the parts of the row
`nhSilent` reads, besides the send positions (`SentCursor`) and the flight. -/
structure SentSilent {B E : Type} (now : U64) (c c1 : conn.Conn B E) (plan : output.Plan) :
    Prop where
  owes : c1.owes = true → c.owes = true
  ack_on : (plan.flags &&& arrive.ACK) ≠ 0#u8 →
    c1.incarnation.ack_owed = false ∧ c1.incarnation.timers.ack = seq.FAR
  ack_off : (plan.flags &&& arrive.ACK) = 0#u8 →
    c1.incarnation.ack_owed = c.incarnation.ack_owed ∧
      c1.incarnation.timers.ack = c.incarnation.timers.ack
  from_tw : c1.reopen.from_tw = c.reopen.from_tw ∨
    (c.reopen.from_tw = true ∧ c1.reopen.from_tw = false)
  probe : c1.incarnation.probe_answered = c.incarnation.probe_answered ∨
    (c.incarnation.probe_answered = .Yes ∧ c1.incarnation.probe_answered = .No)
  idle : c1.incarnation.probe_answered = c.incarnation.probe_answered →
    timerReached c1.incarnation.timers.idle now ≤ timerReached c.incarnation.timers.idle now ∨
      ResentHalfOpen c c1
  retransmit : timerReached c1.incarnation.timers.retransmit now ≤
    timerReached c.incarnation.timers.retransmit now
  time_wait : c1.incarnation.timers.time_wait = c.incarnation.timers.time_wait
  tw_at_far : c1.incarnation.tw_at_far = c.incarnation.tw_at_far
  state : c1.incarnation.state = c.incarnation.state ∨
    (c.incarnation.state = .SynReceived ∧ c1.incarnation.state = .FinWait1) ∨
    (c.incarnation.state = .Established ∧ c1.incarnation.state = .FinWait1) ∨
    (c.incarnation.state = .CloseWait ∧ c1.incarnation.state = .LastAck)
  cold : (c1.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) =
    (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val)
  reset : c1.reset = c.reset
  isn : c1.incarnation.isn = c.incarnation.isn
  iss : c1.incarnation.send.iss = c.incarnation.send.iss
  ka : c1.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed ∨
    (c.incarnation.keep_alive_owed = .Owed ∧ c1.incarnation.keep_alive_owed = .No)
  ka_clear : c.incarnation.idle = .On →
    (plan.seq.val < c.incarnation.send.una.val ∧ plan.text = 0#u64 ∧
      (plan.flags &&& arrive.FIN) = 0#u8) →
    c1.incarnation.keep_alive_owed = .No
  resend : SendResendFrame c c1 plan
  send_buffer : c1.send_buffer = c.send_buffer

theorem sent_silent {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (now : U64) (c c1 : conn.Conn B E) (built : output.Built)
    (h : output.Conn.sent iR iM eR eM c built now = ok c1)
    (huna_max : c.incarnation.send.una.val ≤ c.incarnation.send.max.val)
    (hrto : 1000 ≤ c.incarnation.rtt.rto.val)
    (hka_ms : c.incarnation.state ≠ .TimeWait → c.settings.keep_alive_ms = seq.FAR ∨ 1 ≤ c.settings.keep_alive_ms.val)
    (hut_ms : c.incarnation.state ≠ .TimeWait → c.settings.user_timeout_ms = seq.FAR ∨ 1 ≤ c.settings.user_timeout_ms.val)
    (hidle : IdleDeadlineOk c)
    (armed : QuietClocks c)
    (hpf : PlanFacts c built.plan)
    (hno_fin : c.incarnation.state = .SynReceived → c.incarnation.send.fin = .None → (built.plan.flags &&& arrive.FIN) = 0#u8) :
    SentSilent now c c1 built.plan := by
  have hsent_run := h
  apply sent_walk_prefix iR iM eR eM now c c1 built h
  intro self1 self2 self3 self4 self5 idle tc1 end1 next1 max1 tup
    hs1_eq hs2_eq hs3_eq hs4_eq hs5_eq _hs1_no hs1_resend _hs1_cur hidle_iff hs2_ka hs2_idle _hs2_lka
    hs3_st hs3_reopen _hs3_established _hs3_fin _hend1_v _hend1_ne _hnext1_v hmax1_v hs5_ack_t hs5_ack_f tupleRun remainder _hs1cold
  let syn_fin := built.plan.flags &&& (arrive.SYN ||| arrive.FIN)
  have htup_cur := sent_tup_cursor iR iM eR eM self5 built.plan end1 c.incarnation.send.max now tc1 tup tupleRun
  have hrto5 : 1000 ≤ self5.incarnation.rtt.rto.val := by
    rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]; exact hrto
  have htup_all :=
    sent_tup_facts_with_timer iR iM eR eM self5 built.plan end1 c.incarnation.send.max now tc1 hrto5 tup tupleRun
  have tupOwes := sent_tup_owes iR iM eR eM self5 built.plan end1 c.incarnation.send.max now tc1 tup tupleRun
  unfold sentAfterTuple at remainder
  obtain ⟨self6_cold, hs6_cold, h⟩ := bind_ok_inv remainder
  obtain ⟨unsent_v, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨pers1, tc2⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  obtain ⟨self6, hs6, h⟩ := bind_ok_inv h
  obtain ⟨self7, hs7, h⟩ := bind_ok_inv h
  obtain ⟨⟨self8, b_mt⟩, hs8, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
  let c_tup := tupToConn tup
  have ⟨coldRetry, coldHandoff⟩ :
      self6_cold.incarnation.retrans.retry_since = c_tup.incarnation.retrans.retry_since ∧
      self6_cold.incarnation.retrans.first_handoff = c_tup.incarnation.retrans.first_handoff := by
    split at hs6_cold
    · split at hs6_cold
      · split at hs6_cold
        · exact ⟨(TcpLayerTopTimersEmitSent.sent_cold_history_fields iR iM eR eM c_tup self6_cold
            built.plan c.incarnation.send.max end1 now hs6_cold).1,
            (sent_cold_fields iR iM eR eM c_tup self6_cold
              built.plan c.incarnation.send.max end1 now hs6_cold).2.2.2.2.1⟩
        · obtain rfl := ok_inj hs6_cold; exact ⟨rfl, rfl⟩
      · obtain rfl := ok_inj hs6_cold; exact ⟨rfl, rfl⟩
    · obtain rfl := ok_inj hs6_cold; exact ⟨rfl, rfl⟩
  have hs6_cold_f : self6_cold = { c_tup with
        incarnation.cold_mask := self6_cold.incarnation.cold_mask,
        incarnation.probe_answered := self6_cold.incarnation.probe_answered, incarnation.retrans := self6_cold.incarnation.retrans,
        incarnation.ecn := self6_cold.incarnation.ecn, incarnation.send_cold := self6_cold.incarnation.send_cold } ∧
      self6_cold.incarnation.send_cold.rxt = c_tup.incarnation.send_cold.rxt ∧
      (self6_cold.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c_tup.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      (self6_cold.incarnation.probe_answered = c_tup.incarnation.probe_answered ∨
        (c_tup.incarnation.probe_answered = conn.Answered.Yes ∧ self6_cold.incarnation.probe_answered = conn.Answered.No)) := by
    split at hs6_cold
    · split at hs6_cold
      · split at hs6_cold
        · obtain ⟨shape, rxt, mask, probe, _, _⟩ := sent_cold_fields iR iM eR eM c_tup
            self6_cold built.plan c.incarnation.send.max end1 now hs6_cold
          exact ⟨shape, rxt, mask, probe⟩
        · obtain rfl := ok_inj hs6_cold; exact ⟨rfl, rfl, rfl, Or.inl rfl⟩
      · obtain rfl := ok_inj hs6_cold; exact ⟨rfl, rfl, rfl, Or.inl rfl⟩
    · obtain rfl := ok_inj hs6_cold; exact ⟨rfl, rfl, rfl, Or.inl rfl⟩
  let c_pre6 : conn.Conn B E := { self6_cold with incarnation.timers := { self6_cold.incarnation.timers with persist := pers1 } }
  have hs6_op : (if idle = true then alive.Conn.arm_idle iR iM eR eM c_pre6 else ok c_pre6) = ok self6 := hs6
  have hs5_core := sent_selected_fields c self1 self2 self3 self4 self5 next1 max1 _ _
    hs1_eq hs2_eq hs3_eq hs4_eq hs5_eq
  obtain ⟨s5_st, s5_res, s5_rxt, s5_kao, s5_kaf, s5_os, s5_pr, s5_iss, s5_una, _s5_nxt, s5_max, s5_win,
    s5_rtt, s5_isn, s5_pa, s5_rst, s5_kms, s5_ums, s5_lh, s5_reo3, s5_tw, s5_ret, s5_id, s5_cm, s5_lka⟩ := hs5_core
  obtain ⟨cp_st, cp_ao, cp_res, cp_kao, cp_snd, cp_rtt, cp_isn, cp_pr, cp_pa, cp_rst,
    cp_kms, cp_ums, cp_lh, cp_kaf, cp_os, cp_reo, cp_rxt, cp_tw, cp_ack, cp_id, cp_cm, cp_ret, cp_lka⟩ :=
    sent_pre6_bridge now pers1 end1 c.incarnation.send.max built.plan c_tup self6_cold self5 htup_all.1 coldRetry hs6_cold_f
  -- The idle arm changes only the idle timers.
  have arm : ∃ (t : conn.Timers) (ka ut : U64), self6 = { c_pre6 with
      incarnation.timers := t, incarnation.keep_alive_at := ka, incarnation.user_timeout_at := ut } ∧
      t.retransmit = c_pre6.incarnation.timers.retransmit ∧ t.ack = c_pre6.incarnation.timers.ack ∧
      t.time_wait = c_pre6.incarnation.timers.time_wait := by
    cases idle with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs6_op
      obtain rfl := ok_inj hs6_op
      exact ⟨c_pre6.incarnation.timers, c_pre6.incarnation.keep_alive_at,
        c_pre6.incarnation.user_timeout_at, rfl, rfl, rfl, rfl⟩
    | true =>
      simp only [↓reduceIte] at hs6_op
      rw [TcpEffect.arm_idle_eq] at hs6_op
      obtain rfl := ok_inj hs6_op
      exact ⟨_, _, _, rfl, rfl, rfl, rfl⟩
  obtain ⟨t6, ka6, ut6, h6, t6_ret, t6_ack, t6_tw⟩ := arm
  -- The tail changes only `owes` and the timers.
  have hs8_eq : self8 = self7 := by
    split at hs8
    · obtain ⟨⟨n1, _⟩, hn1, hs8⟩ := bind_ok_inv hs8; simp only [uncurry_apply_pair] at hs8
      have hn1_eq : n1 = self7.settings.nagle := by
        cases hn : self7.settings.nagle <;> rw [hn] at hn1 <;> exact (Prod.mk.inj (ok_inj hn1)).1.symm
      obtain ⟨_, _, hs8⟩ := bind_ok_inv hs8
      obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hs8); rw [hn1_eq]
    · exact (Prod.mk.inj (ok_inj hs8)).1.symm
  have c1_owes : c1.owes = true → self7.owes = true := by
    intro owed
    have hc : TcpEffect.sentFinalRow self8 b_mt = c1 := ok_inj h
    rw [← hc, hs8_eq] at owed
    unfold TcpEffect.sentFinalRow at owed
    split at owed
    · cases owed
    · exact owed
  obtain ⟨hc1_shape, hs7_shape, t7_tw, t7_id, t7_ret, t7_ack⟩ :=
    sent_tail_shape self6 self7 self8 c1 tc2 b_mt unsent_v hs7 hs8 h
  have hcp_tw_far : c_pre6.incarnation.tw_at_far = c.incarnation.tw_at_far := by
    change self6_cold.incarnation.tw_at_far = c.incarnation.tw_at_far
    rw [hs6_cold_f.1]
    change c_tup.incarnation.tw_at_far = c.incarnation.tw_at_far
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, tupleFar⟩, _⟩ := htup_all.1
    rw [tupleFar, hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]
  have hcp_owes : c_pre6.owes = c.owes := by
    change self6_cold.owes = c.owes
    rw [hs6_cold_f.1]
    change c_tup.owes = c.owes
    rw [tupOwes, hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]
  -- The fields of `c1` read back to `c_pre6`.
  have e_st : c1.incarnation.state = c_pre6.incarnation.state := by
    rw [hc1_shape, hs7_shape, h6]
  have e_ao : c1.incarnation.ack_owed = c_pre6.incarnation.ack_owed := by
    rw [hc1_shape, hs7_shape, h6]
  have e_kao : c1.incarnation.keep_alive_owed = c_pre6.incarnation.keep_alive_owed := by
    rw [hc1_shape, hs7_shape, h6]
  have e_snd : c1.incarnation.send = c_pre6.incarnation.send := by
    rw [hc1_shape, hs7_shape, h6]
  have e_isn : c1.incarnation.isn = c_pre6.incarnation.isn := by
    rw [hc1_shape, hs7_shape, h6]
  have e_pa : c1.incarnation.probe_answered = c_pre6.incarnation.probe_answered := by
    rw [hc1_shape, hs7_shape, h6]
  have e_rst : c1.reset = c_pre6.reset := by
    rw [hc1_shape, hs7_shape, h6]
  have e_reo : c1.reopen = c_pre6.reopen := by
    rw [hc1_shape, hs7_shape, h6]
  have e_cm : c1.incarnation.cold_mask = c_pre6.incarnation.cold_mask := by
    rw [hc1_shape, hs7_shape, h6]
  have e_far : c1.incarnation.tw_at_far = c_pre6.incarnation.tw_at_far := by
    rw [hc1_shape, hs7_shape, h6]
  have e_res : c1.incarnation.resend = c_pre6.incarnation.resend := by
    rw [hc1_shape, hs7_shape, h6]
  have e_rxt : c1.incarnation.send_cold.rxt = c_pre6.incarnation.send_cold.rxt := by
    rw [hc1_shape, hs7_shape, h6]
  have e_ret : c1.incarnation.timers.retransmit = c_pre6.incarnation.timers.retransmit := by
    rw [hc1_shape]
    change self7.incarnation.timers.retransmit = _
    rw [t7_ret, h6]
    exact t6_ret
  have e_ack : c1.incarnation.timers.ack = c_pre6.incarnation.timers.ack := by
    rw [hc1_shape]
    change self7.incarnation.timers.ack = _
    rw [t7_ack, h6]
    exact t6_ack
  have e_tw : c1.incarnation.timers.time_wait = c_pre6.incarnation.timers.time_wait := by
    rw [hc1_shape]
    change self7.incarnation.timers.time_wait = _
    rw [t7_tw, h6]
    exact t6_tw
  have e_owes : c1.owes = true → c_pre6.owes = true := by
    intro o
    have o7 := c1_owes o
    rw [hs7_shape, h6] at o7
    exact o7
  have s5_reo : self5.reopen.from_tw = c.reopen.from_tw ∨
      (c.reopen.from_tw = true ∧ self5.reopen.from_tw = false) := by
    rw [s5_reo3]
    rcases hs3_reopen with same | cleared
    · exact Or.inl (by rw [same])
    · exact Or.inr cleared
  have resendFrame : SendResendFrame c c1 built.plan := by
    have r1 : c1.incarnation.resend = self1.incarnation.resend := by
      rw [e_res, cp_res, s5_res]
    have x1 : c1.incarnation.send_cold.rxt = self1.incarnation.send_cold.rxt := by
      rw [e_rxt, cp_rxt, s5_rxt]
    unfold SendResendFrame at hs1_resend ⊢
    rw [r1, x1]
    exact hs1_resend
  have probe : c1.incarnation.probe_answered = c.incarnation.probe_answered ∨
      (c.incarnation.probe_answered = .Yes ∧ c1.incarnation.probe_answered = .No) := by
    rw [e_pa]
    rcases cp_pa with same | ⟨yes, no⟩
    · exact Or.inl (same.trans s5_pa)
    · exact Or.inr ⟨s5_pa.symm.trans yes, no⟩
  refine
    { owes := fun o => hcp_owes ▸ e_owes o
      ack_on := fun hne => ⟨by rw [e_ao, cp_ao]; exact (hs5_ack_t hne).1,
        by rw [e_ack, cp_ack]; exact (hs5_ack_t hne).2⟩
      ack_off := fun h0 => ⟨by rw [e_ao, cp_ao]; exact (hs5_ack_f h0).1,
        by rw [e_ack, cp_ack]; exact (hs5_ack_f h0).2.1⟩
      from_tw := by rw [e_reo, cp_reo]; exact s5_reo
      probe := probe
      idle := ?_
      retransmit := by
        rw [e_ret, ← s5_ret]; exact cp_ret
      time_wait := by rw [e_tw, cp_tw, s5_tw]
      tw_at_far := e_far.trans hcp_tw_far
      state := by rw [e_st, cp_st, s5_st]; exact hs3_st
      cold := by rw [e_cm, cp_cm, s5_cm]
      reset := by rw [e_rst, cp_rst, s5_rst]
      isn := by rw [e_isn, cp_isn, s5_isn]
      iss := by rw [e_snd, cp_snd, s5_iss]
      ka := by rw [e_kao, cp_kao, s5_kao]; exact hs2_ka
      ka_clear := fun hon hka => by
        rw [e_kao, cp_kao, s5_kao]; exact ((hs2_idle hon).1.1 hka).1
      resend := resendFrame
      send_buffer := by
        have e_buf : c1.send_buffer = c_pre6.send_buffer := by
          rw [hc1_shape, hs7_shape, h6]
        rw [e_buf]
        change self6_cold.send_buffer = c.send_buffer
        rw [hs6_cold_f.1]
        change (tupToConn tup).send_buffer = c.send_buffer
        rw [sent_tup_send_buffer iR iM eR eM self5 built.plan end1 c.incarnation.send.max now tc1 tup
          tupleRun, hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq] }
  intro paSame
  have hpa_eq : c_pre6.incarnation.probe_answered = c.incarnation.probe_answered := by
    rw [← e_pa]; exact paSame
  have marker5 : self5.retrans.first_handoff = c.retrans.first_handoff := by
    rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]
  have hold5 : self5.ecn.timer_hold = c.ecn.timer_hold := by
    rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]
  have tupleHandoff := TcpLayerTopRowEmitRecords.tup_handoff iR iM eR eM self5 built.plan
    end1 c.incarnation.send.max now tc1 tup tupleRun
  have cp_snd' : c_pre6.incarnation.send = self5.incarnation.send := cp_snd
  have e_rt : c1.incarnation.retrans = c_pre6.incarnation.retrans := by
    rw [hc1_shape, hs7_shape, h6]
  have probeClock := (TcpLayerTopRowEmitRecords.sent_probe_cases iR iM eR eM now c c1 built hsent_run).1
  rw [e_rt] at probeClock
  have userClock : SentUserClock c c_pre6 now :=
    sent_user_clock armed huna_max hpf.seq_le_max
      (by change c_pre6.incarnation.send.una = c.incarnation.send.una; rw [cp_snd', s5_una])
      ((congrArg conn.Sending.iss cp_snd').trans s5_iss)
      ((congrArg conn.Sending.window cp_snd').trans s5_win) probeClock
      (by change c_pre6.incarnation.send.max.val = max end1.val c.incarnation.send.max.val; rw [cp_snd', s5_max, hmax1_v])
      s5_una s5_ret hold5 marker5
      (s5_os.trans (by rw [hs2_eq, hs1_eq]))
      (fun deferred => marker5.symm.trans (tupleHandoff.1 (coldHandoff.symm.trans deferred)))
      (fun noGrowth => coldHandoff.trans ((tupleHandoff.2.2 noGrowth).trans marker5)) cp_os
  obtain ⟨_, _, _, _, f_snd, _, _, _, _, _, _, _, _, _, f_id⟩ :=
    sent_step6_idle iR iM eR eM now idle c self2 self3 self5 c_pre6 self6 built
      huna_max (by rw [cp_snd', s5_max, hmax1_v]; exact Nat.le_max_right _ _)
      hrto hka_ms hut_ms hidle hidle_iff hs2_idle hs3_st hpa_eq
      cp_st cp_ao cp_res cp_kao cp_snd cp_rtt cp_isn cp_pr cp_rst cp_kms cp_ums cp_lh cp_kaf userClock cp_reo
      cp_rxt cp_tw cp_ack cp_id cp_cm cp_ret cp_lka s5_st s5_kao s5_kaf s5_pr s5_iss s5_una
      s5_win s5_rtt s5_kms s5_ums s5_lh s5_ret s5_id s5_cm s5_lka hs6_op
      (by
        change self6_cold.settings.keep_alive_intvl_ms = c.settings.keep_alive_intvl_ms
        rw [hs6_cold_f.1]
        have kept : self5.settings = c.settings := by rw [hs5_eq, hs4_eq, hs3_eq, hs2_eq, hs1_eq]
        exact congrArg (·.keep_alive_intvl_ms)
          ((sent_tup_settings iR iM eR eM self5 built.plan end1 c.incarnation.send.max now tc1 tup tupleRun).trans kept))
      (by
        obtain ⟨hho_c1, _⟩ := sent_halfOpen_retrans iR iM eR eM c c1 built now hsent_run hno_fin
        have hc1_ho : TcpEffect.halfOpenPassive c1 = TcpEffect.halfOpenPassive c_pre6 := by
          unfold TcpEffect.halfOpenPassive TcpEffect.inSynReceived
            TcpLayerReturnsToListen.returnsToListen TcpLayerReturnsToListen.openedPassive
            TcpLayerReturnsToListen.noFin
          have e_op : c1.incarnation.opened = c_pre6.incarnation.opened := by rw [hc1_shape, hs7_shape, h6]
          rw [e_st, e_op, e_snd]
        exact hc1_ho.symm.trans hho_c1)
      (by
        obtain ⟨_, hrt_c1⟩ := sent_halfOpen_retrans iR iM eR eM c c1 built now hsent_run hno_fin
        rwa [e_rt] at hrt_c1)
      (by
        have htm_tup := htup_all.2.1.1
        have hpre_tm : c_pre6.incarnation.timers.retransmit = c_tup.incarnation.timers.retransmit := by
          change self6_cold.incarnation.timers.retransmit = _
          rw [hs6_cold_f.1]
        rw [hpre_tm]
        rw [s5_ret, s5_rtt] at htm_tup
        exact htm_tup)
  have e_id : c1.incarnation.timers.idle = self6.incarnation.timers.idle := by
    rw [hc1_shape]
    change self7.incarnation.timers.idle = _
    exact t7_id
  rw [e_id]
  refine f_id.imp id fun ⟨syn, clear, back, again⟩ => ⟨syn, clear, back, ?_⟩
  rw [e_snd]
  rwa [f_snd, ← cp_snd] at again

end TcpLayerNoHangs
